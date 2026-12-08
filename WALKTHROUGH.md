# NetSec code walkthrough

This document follows the structure of the code, one module after another. For each definition it says what it does, and for each theorem it says what the theorem states and why the proof works. A Chinese version is in `WALKTHROUGH.zh-TW.md`.

- To install and run the project, see `README.md`.
- For the goal and approach of each milestone, see `PLAN.md`.
- This document was written on 2026-12-08 and matches the Lean code at commit `38353be`.

## Contents

0. The big picture
1. Part 1: a single firewall
   - 1.1 `PacketFilter.lean`: packets, match conditions, three semantics (milestones 1.1–1.3)
   - 1.2 The rest of `PacketFilter.lean`: DNAT (the base for milestone 2.4)
   - 1.3 `Shadowing.lean`: shadowed rules (milestone 1.4)
   - 1.4 `Iptables.lean` and its scripts: reading `iptables-save` (milestone 1.5)
   - 1.5 `Examples/HomeConfig.lean`: the generated rules
2. Part 2: networks
   - 2.1 `Topology.lean`: networks, reachability and isolation (milestones 2.1–2.4, 2.6)
   - 2.2 `Examples/Home.lean`: a complete home-router example
   - 2.3 `scripts/Batfish.lean`: the cross-check with Batfish (milestone 2.5)
3. How the main theorems depend on each other
4. What you have to trust

---

## 0. The big picture

### 0.1 Module structure

An arrow means "is imported by":

```
CSLib
├─ Cslib.Logics.Kleene.Basic              three-valued logic, Value
└─ Cslib.Foundations.Semantics.LTS.Basic  labelled transition systems, LTS

Kleene.Basic → NetSec/PacketFilter.lean   the core of Part 1
                ├→ NetSec/Shadowing.lean           shadowed rules
                ├→ NetSec/Iptables.lean            reads iptables-save (outside the trusted base)
                ├→ NetSec/Examples/HomeConfig.lean generated from examples/home.rules
                └→ NetSec/Topology.lean            the core of Part 2 (also imports LTS.Basic)
                     └→ NetSec/Examples/Home.lean  (also imports HomeConfig)

scripts/ (not part of the library; run with lake env lean --run)
├─ GenConfig.lean     uses Iptables to generate HomeConfig.lean
├─ TestIptables.lean  regression tests for the reader
├─ CheckRules.lean    runs the reader and shadowed on real rule sets
└─ Batfish.lean       together with batfish_check.py, the cross-check with Batfish
```

`NetSec.lean` only imports the six modules, so that `lake build` compiles all of them.

### 0.2 Three ideas that run through everything

1. **A condition the model does not understand counts as "unknown".** iptables has many conditions that the model does not interpret, such as `-m limit`. The model writes them as `Match.opaque`, and the three-valued semantics evaluates them to `unknown`. From there the model approximates in two directions:
   - The upper approximation accepts every packet that the real firewall *might* accept. It is used to prove isolation.
   - The lower approximation accepts only packets that the real firewall *surely* accepts. It is used to prove that a service is available.
2. **A network is a transition system.** A state is "where the packet is and what it looks like", and each step is one hop. Isolation means "cannot get there".
3. **Prove on the approximation, then carry the result over to the real network.** Every isolation theorem in Part 2 is first proved on the upper approximation. `Net.isolated_of_upper` then carries it over to the real network.

### 0.3 Lean notation used below

- `BitVec 32`: a 32-bit number, used for IPv4 addresses. `0xC0A8010A#32` is 192.168.1.10.
- `Fin n`: a number from 0 to n−1, used to number the locations in a network.
- `Option α`: a value that may be missing. `none` means missing, and `some x` means present.
- `Value`: CSLib's three truth values, `true`, `false` and `unknown`.
- `⊓`, `⊔`, `ᶜ`: three-valued "and", "or" and "not". For example, `false ⊓ anything = false`, `true ⊔ anything = true`, and the complement of `unknown` is `unknown`.
- `a ⊑ b` (the information order): `a` is `unknown`, or `a = b`. Read it as "`a` is not wrong": if `a` gives a definite answer, that answer is `b`.
- `decide`: lets Lean compute whether a statement is true. It works only when the question is finite and computable.
- `example`: a theorem without a name. `lake build` checks every one of them again, so the `example`s in a file also serve as tests.

---

## 1. Part 1: a single firewall

### 1.1 `PacketFilter.lean`: packets, match conditions, three semantics

#### Data types

| Name | What it is |
|---|---|
| `CtState` | The connection-tracking state, one of five: `new`, `established`, `related`, `invalid` and `untracked`. The model treats it as a packet field, so a theorem about `ct = .new` packets is a theorem about new connections. |
| `Packet` | The five fields the model tracks: source address `src` and destination address `dst` (32 bits each), protocol `proto` (8 bits), destination port `dport` (16 bits), and the connection state `ct`. |
| `Ifaces` | The interfaces of one hop: the input interface `iif` (as in `-i`) and the output interface `oif` (as in `-o`), or `none` if there is none. Interfaces are not packet fields, because the same packet crosses different interfaces at different hops. |
| `Action` | `accept` or `drop`. |
| `Match` | A match condition; see below. |
| `Rule` | One rule: a condition `m` and an action `action`. |

`CtState.beq_eq` is a lemma for `simp`: when the connection state is known, `simp` can compute the result of a `ct` test.

`Match` has twelve forms:

- Basic conditions:
  - `any`: always matches.
  - `srcPrefix` and `dstPrefix`: the address lies in a prefix.
  - `proto`: the protocol number is equal.
  - `dportRange lo hi`: the destination port lies between `lo` and `hi`, both ends included.
  - `ct`: the connection state is equal.
  - `iif` and `oif`: the name of the input or output interface is equal.
- Combinations: `not`, `and` and `or`.
- `opaque i`: the `i`-th condition that the model does not interpret.

Two helper functions:

- `ipv4 a b c d` turns `a.b.c.d` into a 32-bit number. It takes one more argument, which requires each part to be below 256, and `decide` fills it in by default. So a typo such as `ipv4 1 2 3 300` fails to compile, instead of silently becoming another address.
- `inPrefix addr len ip` shifts both addresses right by `32 − len` bits and compares what is left. When `len` is above 32, `32 − len` is 0 in the natural numbers, which gives the same result as `/32`.

#### Three semantics

The same rules can be read in three ways.

**The concrete semantics: the real firewall**

- `Match.eval m oracle io p` returns a `Bool`. It computes basic conditions directly and asks `oracle i p` to decide `opaque i`. The `oracle` stands for everything the model does not know, such as the time or the counter of a rate limit.
- `eval oracle default rs io p` is first-match: going down from the first rule, the first rule whose condition holds decides the action. When no condition holds, the result is `default`, the policy of the chain.

**The three-valued semantics**

- `Match.eval3 m io p` returns a `Value` and needs no oracle:
  - A basic condition becomes `true` or `false` through `Value.ofBool`.
  - `opaque` is always `unknown`.
  - `not`, `and` and `or` use the three-valued `ᶜ`, `⊓` and `⊔`.

**The approximate semantics**

- `evalApprox dir default rs io p` is first-match too. When a rule's condition is `unknown`, the direction `dir` decides what happens:

  | Value of the rule's condition | upper | lower |
  |---|---|---|
  | `true` | the rule's action | the rule's action |
  | `unknown`, rule accepts | accept | skip to the next rule |
  | `unknown`, rule drops | skip to the next rule | drop |
  | `false` | skip | skip |

  At every uncertain point, the upper approximation guesses "accept", so it accepts the most packets. The lower approximation always guesses "drop", so it accepts the fewest.

#### Theorems

**`Match.eval3_infoLE` (milestone 1.1)**

- Statement: `m.eval3 io p ⊑ Value.ofBool (m.eval oracle io p)` for every oracle. In plain words: whenever the three-valued semantics gives a definite answer, the answer agrees with the real one.
- Proof: induction on the structure of `m`.
  - Basic conditions: both sides compute the same `Bool`, so they are equal.
  - `opaque`: the left side is `unknown`, and `unknown ⊑` any value.
  - `not`, `and` and `or`: CSLib proves that `ᶜ`, `⊓` and `⊔` are monotone in the information order (`InfoLE.compl`, `InfoLE.inf`, `InfoLE.sup`), and that `ofBool` maps `!`, `&&` and `||` to them (`ofBool_not`, `ofBool_and`, `ofBool_or`). Together, these lift the induction hypotheses one level up.

**`Match.isKnown` and `Match.eval3_of_isKnown`**

- `isKnown` checks that a condition contains no `opaque`.
- `eval3_of_isKnown`: for a condition without `opaque`, `eval3` is always definite and equals `ofBool (eval …)`. The proof is again by induction on the structure. In the `opaque` case, `isKnown` is `false`, so the premise fails.

**`upper_sound` and `lower_sound` (milestone 1.2)**

- `upper_sound`: if the real firewall accepts, the upper approximation accepts.
- `lower_sound`: if the lower approximation accepts, the real firewall accepts, whatever the oracle.
- Proof: induction on the list of rules. At the first rule, `eval3_infoLE` leaves only two possibilities for the three-valued answer and the real answer: the three-valued one is `unknown`, or the two are the same. The proof then lists every combination of three-valued answer, real answer and action (`cases … <;> simp_all`). Each combination either holds directly or follows from the induction hypothesis.

**`evalApprox_of_isKnown` (milestone 1.3)**

- Statement: when every rule `isKnown`, both approximations equal the real firewall, whatever the oracle.
- Meaning: the approximations lose precision only on `opaque` conditions. When no rule has a condition the model cannot read, the model's answer is exact.
- Proof: `eval3_of_isKnown` replaces each rule's three-valued answer with the real `Bool`, so the `unknown` branches never occur. The rest is induction on the list.

### 1.2 The rest of `PacketFilter.lean`: DNAT

DNAT is defined in this file because it uses the same `Match` as the filter rules. `Topology.lean` then connects it to the network.

- `Dnat`: a condition `m`, a new destination address `toAddr` and a new destination port `toPort`. When `toPort` is `none`, the port stays the same.
- `Dnat.apply` changes only `dst` and `dport`.
- `dnatEval` is the concrete semantics. The first rule whose condition holds rewrites the packet; if no condition holds, the packet stays as it is.
- `dnatUpper` is the upper approximation. It returns the list of possible rewrites:
  - Condition `true`: one result, this rule applied.
  - Condition `false`: go on to the next rule.
  - Condition `unknown`: both are possible, so the list holds the result of this rule and the results of the rules after it.

Theorems:

- `dnat_upper_sound`: the real rewrite is always in the list that `dnatUpper` returns, whatever the oracle. The proof follows the same pattern as `upper_sound`.
- `mem_dnatUpper`: every packet in the list is either the original packet or the result of applying one of the DNAT rules.
- `mem_dnatUpper_fields`: so DNAT never changes `src`, `proto` or `ct`. The invariant proofs of Part 2 rely on this: a packet with `ct = .new` still has `ct = .new` after DNAT.

A `ponytail:` comment in the code states one simplification: the reply direction and the translations that conntrack remembers are not modelled. This matters only for packets that are not NEW.

#### Examples at the end of the file

`guestRules` has two rules. The first drops packets from the guest LAN to the NAS. The second accepts whatever an `opaque 0` condition (say `-m recent`) lets through.

- `guestToNas` is a guest opening SMB on the NAS. The first rule surely matches, so both approximations drop it.
- `lanToNas` is a main-LAN host opening SMB on the NAS. Only the `opaque` rule can decide it, so the upper approximation accepts and the lower one drops. This is where the two directions differ.
- Other `example`s check boundaries:
  - The first and last addresses of a prefix are inside it, and their neighbours are outside.
  - Both ends of a port range are inside it.
  - Where there is no output interface, `-o` never matches.
  - `ipv4 192 168 1 10` equals `0xC0A8010A#32`.

### 1.3 `Shadowing.lean`: shadowed rules (milestone 1.4)

A rule `r` is shadowed when the rules before it, taken together, match every packet that `r` matches, on every hop and however the `opaque` conditions are decided. First-match then never reaches `r`, so deleting it changes no result. A rule that matches nothing at all is the special case that needs no rule before it.

The difficulty is that there are far too many packets to try one by one: the addresses alone give 2³² × 2³² combinations. Instead, the packets are cut into "boxes".

#### Boxes

- `InItv (lo, hi) x` means `lo ≤ x ≤ hi`.
- `Dom α` is a set of values of one field, in one of two shapes: `only v` (just `v`) or `except vs` (everything except `vs`). `except []` is everything.
- `Box` has seven fields:
  - `src`, `dst` and `dport` are intervals of numbers.
  - `proto`, `ct`, `iif` and `oif` are `Dom`s.
  - The default box, written `{}`, holds every packet and every pair of interfaces.
- `Box.Mem B io p` says that packet `p`, with interfaces `io`, lies in box `B`.
- `Box.mem_univ`: every packet lies in `{}`.

Why these two shapes: address prefixes and port ranges are intervals of numbers. Protocols, connection states and interface names are separate values, and after a cut, "this one value" or "everything except these" describes each part.

#### Evaluating on a box

- `prefixItv addr len` writes a prefix as an interval of numbers. `inPrefix_eq` proves that "in the prefix" is the same as "in this interval".
- `itvTest b c` compares interval `b` with interval `c`:
  - `b` lies entirely inside `c`: `true`.
  - The two do not overlap: `false`.
  - They overlap partly: `unknown`.
- `Dom.test d v`:
  - `only a`: compare `a` with `v`.
  - `except vs`: if `v` is in the excluded list, the answer is `false`. Otherwise the box holds values equal to `v` and values that are not, so the answer is `unknown`.
- `Match.evalBox m B` returns a three-valued answer like `eval3`, but for the whole box:
  - `true`: every packet in the box matches.
  - `false`: no packet in the box matches.
  - `unknown`: some match and some do not, or the condition reaches an `opaque`.
- For `and` and `or`, `infLazy` and `supLazy` compute the right operand first. When it is already `false` (for `and`) or `true` (for `or`), the left operand is not computed. The reason is that the reader builds rules of the form `and guard rule`, and the guard can grow long when a chain has many `RETURN`s. Looking at the rule itself first often makes the guard unnecessary. `infLazy_eq` and `supLazy_eq` prove that the results are the same as with plain `⊓` and `⊔`.
- `Box.noCt`: when all five `ct` states have been excluded, the box is empty. `Box.not_mem_of_noCt` proves that such a box holds no packet. Other fields are not checked for emptiness; missing an empty box only makes `covers` answer `false`, which is never wrong.

**`Match.evalBox_infoLE`** is the base of this section: a definite answer on a box holds for every packet in the box and every oracle. Like `eval3_infoLE`, it is proved by induction on the structure. The basic conditions use `itvTest_infoLE`, `Dom.test_infoLE` and `infoLE_ofBool`.

#### Cutting a box

- `Cut` says where to cut. An interval field is cut at a number, which becomes the first number of the upper part; a `Dom` field is cut at a value.
- `itvCut` cuts an interval into `[lo, c−1]` and `[c, hi]`. It does not cut when `c` is not inside the interval.
- `Dom.cut` cuts `except vs` into `only v` and `except (v :: vs)`.
- `Box.split B c` cuts the box in two at `c`.
- `itvCut_mem` and `Dom.cut_mem`: after an interval or a `Dom` is cut, every original value lies in one of the halves.
- `Box.split_mem` follows from these two: together, the two halves hold every packet of the original box. So cutting never loses a packet.
- `Match.cutsVal` goes through a condition once and computes two things: the value of `evalBox`, and the edges of the conditions that are still undecided, with the rule's own conditions first. It only suggests where to cut. Correctness does not depend on it, so it has no proof. Its helper `ifUnknown` hands out cut points only when the value is `unknown`, because a decided condition needs no further cutting.
- `Match.split?` takes the first suggested cut that actually splits the box. `Match.split?_mem` again guarantees that no packet is lost.
- `Match.atoms` counts the basic conditions in a match. Each one gives at most two cut points.

#### Covering

`coversBox r fuel pre B` checks that, inside box `B`, every packet that `r` matches is also matched by some rule in `pre`. It works in these steps:

1. `fuel` has run out: answer `false`.
2. `r` is surely `false` on `B`, or the box is empty: answer `true`.
3. `r`'s own conditions can still split the box: cut it in two, and both halves must be covered.
4. `r`'s conditions cannot split it any further: first drop the rules of `pre` that are surely `false` on `B`. If one of the remaining rules is surely `true` on `B`, answer `true`.
5. Otherwise cut with the conditions of the remaining rules, and both halves must be covered. If even they cannot split the box, answer `false`.

Cutting with `r`'s own conditions first means that `pre` is only looked at inside the region that `r` matches. `pre` can be long, so this is faster. `fuel` bounds the depth of the cutting, not the number of boxes.

**`coversBox_sound`**: if `coversBox` answers `true` and `r` matches a packet `p` in the box, then some rule in `pre` also matches `p`. The proof is by induction on `fuel`, with one case for each step above:

- The first case of step 2: `evalBox_infoLE` says that `r` is `false` on `p`, which contradicts "`r` matches `p`".
- The second case of step 2: `not_mem_of_noCt` says that the box holds no packet, again a contradiction.
- Steps 3 and 5: `split_mem` says that `p` lies in one of the halves, and the induction hypothesis applies there.
- Step 4: the rule is `true` on `B`, so `evalBox_infoLE` says it is `true` on `p` as well.

**`covers` and `covers_sound`**: `covers` runs `coversBox` starting from the box `{}` that holds everything. `covers_sound` says that when the answer is `true`, every packet that `r` matches is also matched by some rule in `pre`.

Only `true` is proved. `false` does not mean that the rule ever takes effect, for two reasons:

- `opaque` conditions are always `unknown`.
- Three-valued logic cannot see that "`c` or not `c`" always holds.

**`eval_erase_of_covers` (milestone 1.4)**: when `covers fuel pre r = true`, then for every oracle, every default policy and every list `post` of later rules,

```
eval … (pre ++ r :: post) = eval … (pre ++ post)
```

The proof is by induction on `pre`:

- `pre` is empty: `covers_sound` says that `r` matches nothing, because an empty `pre` matches no packet. So `r` is always skipped.
- `pre = q :: pre'`: if `q` matches, `q` decides on both sides and the results agree. If `q` does not match, "`r` is covered" narrows down to `pre'`, and the induction hypothesis applies.

#### Finding every shadowed rule at once

- `shadowed rs` looks at the rules from first to last:
  - If the rules kept so far cover the rule, it is flagged `true` and not kept.
  - Otherwise it is flagged `false` and added to the kept rules.
- The argument `edges` of `shadowed.go` counts how many cut points the kept rules can make, two for each basic condition. When checking `r`, `fuel` is the number of cut points of the kept rules and `r` together, plus one. A `ponytail:` comment in the code states that this should be enough but is not proved. Running out of fuel only gives `false`, which means a few rules are missed, never wrongly flagged.
- `unflagged rs flags` keeps the rules whose flag is `false`. `unflagged_cons_true` and `unflagged_cons_false` are unfolding lemmas for `simp`.
- **`eval_unflagged_shadowed` (milestone 1.4)**: after deleting every flagged rule, every packet gets the same result as before, whatever the oracle. The proof is by induction on the list of rules, with a stronger statement that holds for any list `kept` placed in front:
  - A flagged rule is deleted with `eval_erase_of_covers`.
  - An unflagged rule moves into `kept`.

Why go one rule at a time instead of checking each rule on its own: two rules can cover each other, for example two identical rules. Checked separately, both would be flagged, and deleting both would be wrong. `shadowed` uses only the kept rules as `pre`, so a deleted rule never serves as the reason to delete another.

The module header adds one warning. The model treats an `opaque` condition as a property of the packet at that hop. A module with side effects (`-m recent --set`, `quota`, `statistic --mode nth`, `hashlimit`) also updates its state for packets that reach the rule without matching it. If a flagged rule uses such a module, check it by hand before deleting it.

#### Examples at the end of the file

- `halves`: the first two rules accept the lower and upper halves of `192.168.1.0/24`, and the third drops the whole `/24`. Neither of the first two covers the third on its own, but together they do. The result is `[false, false, true]`.
- `mixed`: seven rules that cover four situations:
  - A rule that matches nothing.
  - TCP split in two by port.
  - A rule that is still covered after the rule before it is deleted.
  - A rule that needs the oracle is not flagged.
- The other fields get one example each: destination addresses, the five `ct` states, and interfaces. Without the rule for `untracked`, the last rule is not covered.
- `never`: `10.0.0.0/8` and not `10.0.0.0/8`. It matches nothing, but this only shows after cutting at the edges of the `/8`. The last example checks that when the right operand is already decided, it does not hide the cut points that the left operand needs.

### 1.4 `Iptables.lean` and its scripts: reading `iptables-save` (milestone 1.5)

**This file is outside the trusted base**, and it contains no theorem. It reads `iptables-save` output into lists of `Rule`s and prints them as a Lean file, `HomeConfig.lean`. The theorems are about the printed file, so that file has to be compared with the original rules.

The reader has one rule it must keep: **never make a rule match more definitely than iptables does.**

- Adding an `opaque` condition is always safe. The approximations treat it as `unknown`, and the real semantics may decide it as `true`. So every condition the reader does not understand becomes a fresh `opaque`.
- Dropping a condition, dropping a rule or misreading a rule is not safe. So everything else the reader does not understand is an error with a line number.

#### The pipeline

```
text ── parse ──┬─ tokenize each line; sort out *table, :chain declarations and -A rules (Raw)
                ├─ flatten: start from INPUT, FORWARD and PREROUTING, inline the user chains
                │    └─ each rule goes through parseRule → groups → cond (conditions), target
                ├─ toRules: the filter table's results become Rules
                ├─ toDnat: the nat table's results become Dnats
                └─ the result is a Config
Config ── render ── Lean source
```

#### The main functions

- `tokenize` splits on whitespace but keeps double-quoted strings whole, `\"` included. An unbalanced quote is an error.
- `groups` cuts the words into groups of the form `[!] -option argument…`. `!` may only stand before an option; the old form `--opt ! x` is an error.
- `cond line mod o args` turns one condition into a `Match`. `mod` is the current `-m` module.
  - `-s` and `-d`: address prefixes, read by `parsePrefix` and `parseIPv4`. Numbers are read by `nat?`, which accepts plain decimal digits only; Lean's own `String.toNat?` also accepts `1_000`, which is why `nat?` exists. Older dotted netmasks such as `/255.255.255.0` are accepted; a mask that is not contiguous is an error.
  - `-p`: a protocol name or number; `protoNumbers` maps names to numbers. `all` and `0` mean every protocol.
  - `--dport`: read only inside the modules listed in `portModules`, the ones that have a destination port, such as `tcp` and `udp`. The same option in another module becomes `opaque`.
  - Port ranges are read by `parsePorts`, and each port by `parsePort`, which accepts numbers only; a service name such as `ssh` is an error. A reversed range such as `2000:1000` is not an error: it matches no port, as in the Linux kernel.
  - `--dports`: read only inside `multiport`, where it becomes an `or` of port ranges.
  - `--ctstate` and `--state`: `ctOf` reads the five states, and `mkOr` joins several states with `or`. Any other state name becomes `opaque`.
  - `--comment`: does not restrict packets, so it is skipped.
  - `-i` and `-o`: `+` means any interface; a prefix such as `eth+` becomes `opaque`; a name may contain only letters, digits and `._-`, and anything else is an error.
  - Any other option starting with `--`, and `-f`, becomes `opaque`. Any other single-dash option is an error.
- `opaqueOf` creates a fresh `opaque` number and records the text and line number. **Each occurrence gets its own number, even for the same text**, because the same text can give different results at different rules. For example, two `-m limit` rules each have their own counter.
- `target` reads a target name into a `Target`:
  - `ACCEPT` accepts; `DROP` and `REJECT` both drop; `RETURN` is handled separately.
  - The name of a user chain is a jump.
  - Targets that only log or mark and decide nothing (`LOG`, `MARK` and the others listed in `nonTerminating`) are skipped.
  - `DNAT` needs exactly one `--to-destination`, which `parseDnat` reads into an address and a port.
  - Any other target is an error.
- `parseRule` goes through the groups in order, joins the conditions with `mkAnd`, and uses `mkNot` for `!`. `-g` (goto) accepts only a user chain with no other options.
- `flatten` inlines each user chain where it is called.
  - `-j CHAIN`: every rule of the called chain gets the condition of the calling rule as a guard.
  - `RETURN`: every later rule gets "not (the condition of the `RETURN`)" as a guard.
  - `-g CHAIN`: inlined like `-j`. But after a goto, processing does not come back to the calling chain, so the later rules of the calling chain also get "not (the condition of this goto)".
  - `fuel` is the number of declared chains plus one. Running out means the chains call each other in a loop, which is an error.
  - Every generated rule remembers the path it came from. For example, `l.22 > l.35` means a jump at line 22, then the rule at line 35.
- `toDnat`: in the `nat` table, `ACCEPT` ends DNAT processing, so it becomes a guard on the DNAT rules after it.
- `parse` reads the whole file.
  - The same table appearing twice is an error, because `iptables-restore` would replace the first block with the second.
  - It reads only the three chains listed in `modelled`: `INPUT` and `FORWARD` of the `filter` table and `PREROUTING` of the `nat` table.
  - For other tables and other built-in chains (whose names are listed in `builtins`), the number of rules goes into `ignored`, and the generated file lists them.
- `render`, `showMatch`, `showAddr`, `showCt` and `showAction` write the Lean source. Rule text and `opaque` text only ever land in `--` comments. Everything outside the comments is built from numbers, fixed constructors and restricted interface names. So even a rules file written to be malicious cannot insert Lean code.

#### The scripts

- `scripts/GenConfig.lean` calls `parse` and `render` to generate `HomeConfig.lean`.
- `scripts/TestIptables.lean` holds the regression tests for the reader. Each case is a piece of rules text, together with the `INPUT` rules it must produce or the expectation that it is refused.
- `scripts/CheckRules.lean` runs `parse` and `shadowed` on many real rule sets. It counts which conditions became `opaque` and lists the paths of shadowed rules. When a user chain is called from several places, each inlined copy is checked on its own. So line `b` can be deleted only when every path to it is listed.

### 1.5 `Examples/HomeConfig.lean`: the generated rules

`GenConfig.lean` generates this file from `examples/home.rules`; do not edit it by hand. It contains:

- `inputPolicy` and `input`: the `INPUT` chain, 8 rules, default drop.
- `forwardPolicy` and `forward`: the `FORWARD` chain, 8 rules, default drop.
- `dnat`: 1 rule, which forwards TCP 443 arriving on `wan0` to the NAS at `192.168.1.10:443`.
- One `opaque` condition: `-m limit --limit 5/sec` on line 25.
- Before each rule, a comment with the source line it came from.

The theorems of Part 2 are about these definitions, not about the original `home.rules`.

---

## 2. Part 2: networks

### 2.1 `Topology.lean`: networks, reachability and isolation

#### Networks and semantics

`Net n` is a network with `n` locations:

- `link a b`: whether there is a link from `a` to `b`.
- `filter c` and `policy c`: the rules a packet must pass to enter `c`, and the default policy.
- `dnat c`: the DNAT rules applied when a packet arrives at `c`, as in `nat PREROUTING`; none by default. They see only the input interface, because PREROUTING happens before the output interface is chosen.
- `ifaces a c`: the interfaces that hop `a → c` crosses. This field has **no default**. With a default of "no interface", a network that forgot to set it would decide every `-i` and `-o` test wrongly, so every network must spell it out.

Note the order: at `c`, the model filters first and applies DNAT second, the reverse of Linux. So DNAT belongs only on locations whose filter accepts everything. `Home.lean` is set up that way.

`Semantics n` describes how a hop treats packets:

- `accepts a c p`: whether hop `a → c` accepts `p`.
- `rewrite a c p`: the packets that `p` may be rewritten to.

There are three network semantics:

- `Net.concrete net oracle`: the real network with one oracle. Acceptance uses `eval`, and rewriting uses `dnatEval`, so the list has exactly one result.
- `Net.upper net`: the upper approximation, which needs no oracle. Acceptance uses `evalApprox .upper`, and rewriting uses `dnatUpper`.
- `Net.real net`: every hop may use a **different** oracle. State the model does not track, such as time and rate limits, can give different results at different hops, and `real` allows for that. The main theorems are about `real`.

`Net.lts net sem` writes the network as a CSLib labelled transition system (`LTS`):

- A state is `(location, packet)`.
- A label is the hop `(a, c)`.
- A step `(a, p) → (c, q)` exists when there is a link from `a` to `c`, the hop accepts `p`, and `q` is one of the possible rewrites of `p`.

The benefit of using `LTS` is that CSLib already defines multi-step transitions `MTr`, reachability `CanReach` and invariants `TrInv`. It also proves that an invariant kept by every step is kept by every run (`mtrInv_of_trInv`).

#### Isolation

`Isolated lts pre post src dst` means: a packet that satisfies `pre` and starts at `src` never arrives at `dst` in a form that satisfies `post`.

`post` is needed because routing is not modelled: a packet may take any link its filters allow. So "guests cannot reach the main LAN" has to be written as "no guest packet arrives there addressed to a main-LAN host", not as "no packet arrives at all".

A `ponytail:` comment in the code states the consequence: leaving out routing only adds paths, so isolation proofs stay sound, but a path that the model finds may not exist in the real network.

#### Carrying results from the approximation to the real network

- `canReach_of_tr`: if every step of one LTS is also a step of another, then wherever the first can get, the second can get too. The proof is by induction on the run.
- **`Net.isolated_of_upper` (milestones 2.1 and 2.4)**: isolation proved on the upper approximation also holds in `real`. The idea of the proof: every step of `real` is a step of the concrete semantics of some oracle. That step is also a step of the upper approximation, because:
  - acceptance carries over by `upper_sound`;
  - rewriting carries over by `dnat_upper_sound`.

  So wherever `real` can get, the upper approximation can get too (`canReach_of_tr`). Turned around: where the upper approximation cannot get, `real` cannot get either.
- `Net.real_of_concrete`: a run that uses one oracle is also a run of `real`. It is used to prove that a packet *can* get somewhere.

#### Executable search with `reachK` (milestone 2.2)

`reachK sem k a p b` answers whether `(a, p)` can reach `b` within `k` hops. It is a function that returns a `Bool`, so `decide` can let Lean compute the answer.

- `reachK_succ`, `reachK_self` and `reachK_mono`: the one-level unfolding, the fact that the start always reaches itself, and the fact that one more hop never loses a destination.
- **`Net.reachK_sound`**: when `reachK` answers `true`, a real path exists (`CanReach`). The proof is by induction on `k`. This theorem is used to prove that a packet can get somewhere, as in `guest_reaches_internet`.
- **`Net.reachK_complete`**: in a semantics that never rewrites packets (every hop's `rewrite` is `[p]`), `reachK` finds every existing path within `n` hops.

The completeness proof is in the `Completeness` section. Its idea:

1. While the packet stays the same, "the locations that reach `b` within `k` hops" is a set. This set only grows as `k` grows (`reachK_mono`). Without rewriting, `reachK_succ_of_id` simplifies the one-level unfolding so that it looks at locations only.
2. As soon as one more hop adds no location, no later hop adds any either (`reachK_stable_succ`, `reachK_stable_add`).
3. If the set kept growing, it would hold at least `k + 1` locations after `k` hops (`reachK_card`). But there are only `n` locations.
4. So by `n` hops, the set has stopped growing (`reachK_stable`).
5. For any path, going back from its end one step at a time, every location on it is in the "within `n` hops" set (`reachK_complete`).

With DNAT, the packet changes, the set in step 1 is no longer fixed, and the argument fails. That is why completeness is proved only for semantics without rewriting.

#### Proving isolation with an invariant

- **`Net.isolated_of_invariant` (milestones 2.3, 2.4 and 2.6)**: to prove isolation, choose an invariant `inv c p`, meaning "packet `p` may be at location `c`", and prove three things:
  1. Start: a packet that satisfies `pre` and is at `src` satisfies `inv`.
  2. Each step: if `inv a p` holds, there is a link from `a` to `c`, the hop accepts `p`, and `q` is a rewrite of `p`, then `inv c q` holds.
  3. End: if `inv dst q` holds, `q` does not satisfy `post`.

  The proof applies CSLib's `mtrInv_of_trInv` directly. The method needs no search and no `bv_decide`, so the size of the packet space does not matter.
- **`Net.isolated_of_guard` (milestone 2.3)**: the simple version for semantics without rewriting. If every hop into `dst` drops the packets that satisfy `pre`, and `src ≠ dst`, isolation holds. It applies `isolated_of_invariant` with the invariant "`pre p` holds and `c ≠ dst`".

#### Examples at the end of the file

- `homeNet`: four locations, the internet (0), the router (1), the guest LAN (2) and the NAS (3). Only packets entering the NAS go through `guestRules`.
- A `reachK` example: even under the upper approximation, the guest packet cannot reach the NAS.
- `dnatOifNet`: a DNAT rule tests `-o eth0`. PREROUTING has no output interface yet, so the rule never matches. The example confirms that `concrete` and `upper` set `oif` to `none` for DNAT.
- **`homeNet_guest_isolated`**: however the `opaque` condition is decided, no guest packet addressed to the NAS ever arrives at the NAS. `guestNasTraffic` defines "guest packet addressed to the NAS": exactly the packets that the first rule of `guestRules` targets. The proof has three layers:
  1. `isolated_of_upper` carries the result to the real network.
  2. `isolated_of_guard` reduces the question to "the hop into the NAS drops it".
  3. `simp` computes that the first rule of `guestRules` surely matches.

### 2.2 `Examples/Home.lean`: a complete home-router example

This file puts `HomeConfig` into a network with 13 locations and proves properties of the real configuration.

#### Locations

| Location | What | Interface |
|---|---|---|
| 0, 1 | the internet: sends, receives | `wan0` |
| 2, 3 | the guest LAN: sends, receives | `guest0` |
| 4, 5 | the main LAN: sends, receives | `lan0` |
| 6, 7, 8 | the router, packet arrived on `wan0`, `guest0` or `lan0` | |
| 9 | the router's own services | |
| 10, 11 | VPN clients: send, receive | `wg0` |
| 12 | the router, packet arrived on `wg0` | |

- `router c`: locations 6, 7, 8 and 12.
- `side c`: the interface a location sits behind. The router's own services (9) have none.
- `net`:
  - Links: each sending location links to its router location; each router location links to every receiving location and to 9.
  - Entering 9 goes through `INPUT`; entering a router location accepts everything; entering a receiving location goes through `FORWARD`.
  - DNAT sits on the router locations. Their filters accept everything, so filtering before DNAT changes nothing there.
  - Interfaces: a hop from the router is `(side a, side c)`; a hop into the router is `(side c, none)`.

Why sending and receiving are separate: receiving locations are dead ends with no outgoing links. This assumption removes some paths. For example, the internet could otherwise receive a guest's packet, send it back to the router, and get it into the main LAN through DNAT. Whatever a location sends after receiving something counts as a new packet. It starts at a sending location and needs a theorem of its own. A `ponytail:` comment in the code states that this split stands in for routing tables and for the dead-end assumption; a model of hosts that forward packets would merge the locations.

#### The proof pattern

Every isolation theorem follows the same pattern:

1. **A region lemma** (`guest_region`, `wan_region`, `vpn_region`, `to_vpn_region`): links from one group of locations lead only to the same group, except for a few "exits". This is a finite check, which `decide` runs over all 13 × 13 pairs.
2. **An invariant**: "the location is in the group, and the packet is still a new connection (plus whatever else is needed)".
3. **Each step**: ordinary links are handled by the region lemma. For each exit, `simp` unfolds the `HomeConfig` rules and computes that the upper approximation drops the packet.
4. **Rewriting**: `mem_dnatUpper_fields` guarantees that DNAT does not change `ct` or `proto`.
5. **Back to the real network**: `isolated_of_upper`.

Interfaces are decided conditions, not `opaque` ones, so none of these theorems relies on source addresses. Whatever source address a packet carries, the conclusion is the same.

#### Isolation theorems

| Theorem | What it says | Invariant region | Exits |
|---|---|---|---|
| `guest_lan_isolated` | Guests cannot open new connections into the main LAN, neither with forged main-LAN addresses nor by connecting to the router's public address to be forwarded by DNAT. | `[2, 7, 1, 3, 9, 11]` | 7 → 5 |
| `wan_router_isolated` | The internet cannot open new TCP connections to the router's own services. | `[0, 6, 1, 3, 5, 11]` | 6 → 9 |
| `vpn_lan_least_privilege` | Every new connection from a VPN client that arrives in the main LAN goes to the NAS's web interface or file share (TCP 443 or 445). | `vpnInv` | 12 → 3, 5, 9 |
| `vpn_router_isolated` | VPN clients cannot open TCP connections to the router itself. | `vpnInv` | as above |
| `vpn_guest_isolated` | VPN clients cannot open connections into the guest LAN. | `vpnInv` | as above |
| `vpn_clients_isolated` | The internet, the guests and the main LAN cannot open connections to VPN clients. | `[0, 2, 4, 6, 7, 8, 1, 3, 5, 9]` | 6, 7, 8 → 11 |

The three VPN theorems share one invariant and one step lemma:

- `nasFiles q`: `q` is addressed to the NAS and is TCP 443 or 445.
- `vpnInv c p`: `p` is a new connection, and one of these holds:
  - the location is in `[10, 12, 1, 11]`;
  - the location is 5 and `nasFiles p`;
  - the location is 9 and `p` is not TCP.
- `dead_ends`: 5 and 9 have no outgoing links, so a packet that arrives there has no next step to consider.
- `vpn_step`: every step keeps `vpnInv`. Each of the three exits is handled on its own:
  - 12 → 3 (guest LAN): `FORWARD` always drops.
  - 12 → 5 (main LAN): the proof must show more than "it is dropped"; it must show "if it is accepted, it is `nasFiles`". `simp` turns the rule's three-valued `⊓` and `⊔` into `min` and `max`. The proof uses two small lemmas to fold them back into one `ofBool`, and then reads off from "this `ofBool` is `true`" which tests passed.
  - 12 → 9 (the router itself): `INPUT` drops all TCP.
- The three theorems differ only in the final step: at 5, `vpnInv` gives `nasFiles`; at 9, it gives "not TCP"; at 3, it cannot hold at all.

#### The theorems are not vacuous

An isolation theorem could also hold because there is no link at all, and then it would mean nothing. So the file also proves the following.

The links exist (checked with `decide`):

- 2 → 7 → 5 and 0 → 6 → 9.
- 10 → 12 → 3, 5 and 9, and 6, 7 and 8 → 11.

What should get through does get through (`reachK_sound` finds the path, and `real_of_concrete` carries it to `real`):

- `guest_reaches_internet`: a guest's HTTPS packet, `guestToWeb`, reaches the internet.
- `port_forward_reaches`: an HTTPS connection from the internet, `wanHttps`, reaches the NAS through DNAT.
- `vpn_reaches_nas`: VPN clients can use the NAS's file share (`vpnToSmb`).
- `vpn_reaches_dns`: VPN clients can use the router's DNS (`vpnDns`), so `vpn_router_isolated` keeps out TCP only.

Broken configurations are caught:

- `leakyNet`: with one common mistake added, `-I FORWARD -o lan0 -j ACCEPT`, a guest reaches the NAS.
- `leakyVpnNet`: many WireGuard guides put `-I FORWARD -i wg0 -j ACCEPT` in `PostUp`. With that line, a VPN client reaches every host in the main LAN, for example SSH on another host with `vpnToSsh`.
- `guideNet`: another form common in guides, with two `-A` lines appended at the end:
  - The first, `-i wg0 -j ACCEPT`, never takes effect, because the `VPN` chain already ends in `DROP`.
  - The second, `-o wg0 -j ACCEPT`, lets the main LAN connect to VPN clients (the example is `lanToVpn`), which `vpn_clients_isolated` rules out.

#### A finding: DNS is open to the whole internet

`dns_open_to_wan`: however the `opaque` condition is decided, the router accepts DNS queries (UDP 53, the example is `wanDns`) that arrive on `wan0`. The proof uses `lower_sound`: the lower approximation already accepts, so the real firewall surely accepts. The cause is that line 23 does not restrict the input interface. The fix is to add `-i lan0` to line 23 and a second rule for `-i guest0`.

### 2.3 `scripts/Batfish.lean`: the cross-check with Batfish (milestone 2.5)

Batfish cannot read most of `home.rules`, so the comparison uses a translation instead. This layer is a cross-check, not a proof; the results are in section 12 of the README.

- `Batfish.lean junos` generates a Juniper SRX configuration from `HomeConfig`, the same definitions that the theorems use.
  - `plan` records what `iptables-save` does not: each interface's Junos name, the router's address on each side, and the matching locations of the model. An `example` checks with `decide` that `plan` agrees with `Home.side`.
  - `terms` assumes that the interfaces are known, that the packet is a new connection and that the `opaque` condition holds. Under these assumptions it expands a condition into "an or of terms, each an and of tests". Interface and connection-state tests are decided at this point. Whatever it cannot translate, such as a negated packet test or another `opaque` condition, is an error instead of a guess.
  - `fields` turns a term into at most one test per field. Testing the same field twice, or ports without a protocol, is an error.
  - `INPUT` becomes an input filter on every interface, `FORWARD` becomes a security policy for each pair of zones, and DNAT becomes a destination-NAT rule.
- `Batfish.lean flows` lists test flows, one for each side × target × service, with the answers that the model computes with `reachK`.
- `batfish_check.py` has Batfish trace every flow and compares the results with the model's answers. It also has Batfish search all packets for the isolation theorems.

---

## 3. How the main theorems depend on each other

```
guest_lan_isolated, wan_router_isolated, vpn_lan_least_privilege,
vpn_router_isolated, vpn_guest_isolated, vpn_clients_isolated
├─ Net.isolated_of_upper
│   ├─ upper_sound       ← Match.eval3_infoLE ← CSLib's InfoLE.compl, inf, sup
│   ├─ dnat_upper_sound  ← Match.eval3_infoLE
│   └─ canReach_of_tr
├─ Net.isolated_of_invariant ← CSLib's LTS.mtrInv_of_trInv
├─ region lemmas and dead_ends (decide)
└─ mem_dnatUpper_fields ← mem_dnatUpper

homeNet_guest_isolated ← Net.isolated_of_upper, Net.isolated_of_guard ← Net.isolated_of_invariant

dns_open_to_wan ← lower_sound ← Match.eval3_infoLE

guest_reaches_internet, port_forward_reaches, vpn_reaches_nas, vpn_reaches_dns
└─ Net.reachK_sound, Net.real_of_concrete

eval_unflagged_shadowed ← eval_erase_of_covers ← covers_sound ← coversBox_sound
└─ Match.evalBox_infoLE, Box.split_mem, Match.split?_mem, Box.not_mem_of_noCt

evalApprox_of_isKnown ← Match.eval3_of_isKnown

Net.reachK_complete ← Net.reachK_stable ← Net.reachK_card, Net.reachK_stable_add
```

## 4. What you have to trust

Once a theorem is proved, its conclusion is reliable as long as the following are. Section 8 of the README covers this in full, and section 10 lists the known limitations.

- The Lean kernel, and the CSLib theorems that are used.
- The theorem statement says what you mean, especially `pre`, `post` and the start and end locations.
- `HomeConfig.lean` matches the original rules. The reader is outside the trusted base, so this needs a manual comparison.
- The topology in `Home.lean` matches the real wiring, and you accept the assumption that receiving locations are dead ends.
- The model's simplifications are acceptable: no routing, filtering before DNAT, IPv4 only, and no model of the connection-tracking table itself.
