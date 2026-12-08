# NetSec: proving firewall isolation in Lean

This project reads an `iptables-save` firewall configuration and proves security properties of it in Lean, such as "the guest network cannot open connections into the main LAN". The Lean kernel checks each proof step by step. Nothing rests on testing or sampling.

It builds on [CSLib](https://github.com/leanprover/cslib) and uses its labelled transition systems (`LTS`) and its three-valued logic (`Kleene.Value`). The milestones ahead are planned in `PLAN.md`, and `WALKTHROUGH.md` explains the Lean code module by module. `README.zh-TW.md` is the Chinese version of this document.

## Contents

1. What it can and cannot do
2. Quick start
3. How the pieces fit
4. Layer 1: packet filter semantics (`PacketFilter.lean`)
5. Layer 2: network reachability and isolation (`Topology.lean`)
6. Layer 3: reading `iptables-save` (`Iptables.lean`)
7. Example: a home router (`Examples/Home.lean`)
8. What you have to trust
9. Review record (2026-11-24, 2026-12-06, 2026-12-07)
10. Known limitations
11. How to add a theorem
12. Cross-check with Batfish (milestone 2.5)

---

## 1. What it can and cannot do

**It can:**

- **Prove isolation.** For example: a new connection that a guest opens never reaches the main LAN, whatever addresses the guest writes into the packet. The result covers every packet, not only the ones that were tested.
- **Prove the scope of a permission.** For example: in the main LAN, a new connection that a VPN user opens reaches only the NAS's web interface and file share, not other hosts and not the router's admin page.
- **Prove availability.** For example: the router always accepts a DNS query from the internet. This is how the example configuration turned out to run an open DNS resolver.
- **Model network interfaces.** Conditions such as `-i wan0` and `-o lan0` are decided by the interfaces that the packet actually crosses. A theorem can therefore tell guests from the internet by interface, without trusting the source address in the packet.
- **Stay correct with unsupported conditions.** When a rule uses a condition that the model does not cover (rate limits, ipsets, interface wildcards such as `eth+`), the proofs still hold. The conclusions only become more conservative.
- **Cover port forwarding (DNAT).** Isolation proofs still hold after a packet's destination has been rewritten.

**It cannot:**

- Prove that the model equals the real iptables. The gap between the model and the real system needs human review; section 8 lists every assumption.
- Handle routing, SNAT, the `mangle` table or a full connection-tracking table. See section 10.

## 2. Quick start

```powershell
git clone https://github.com/royfu1231/netsec-lean
cd netsec-lean
lake exe cache get      # first time only: download the Mathlib build cache
lake build              # build and check every proof
```

Generate the Lean model from a firewall configuration:

```powershell
lake env lean --run scripts/GenConfig.lean examples/home.rules NetSec.HomeConfig NetSec/Examples/HomeConfig.lean
```

With only the rules file as an argument, it prints a summary and writes nothing. Regenerate the model every time the rules file changes; otherwise the theorems are still about the old configuration.

After changing the reader, run its regression check:

```powershell
lake env lean --run scripts/TestIptables.lean
```

Test the reader on real rule sets and list their shadowed rules (download the data first; see section 6.6):

```powershell
lake env lean --run scripts/CheckRules.lean <rules>...
```

Compare the model with Batfish's answers (needs Docker and pybatfish; see section 12.5):

```powershell
python scripts/batfish_check.py
```

List the axioms that a theorem uses:

```powershell
lake env lean <a file containing #print axioms>
```

Recheck the proofs with two independent checkers (section 9.1). The first one replays every declaration in the Lean kernel and takes 3 to 4 minutes:

```powershell
lake env leanchecker NetSec.PacketFilter NetSec.Shadowing NetSec.Topology NetSec.Iptables NetSec.Examples.HomeConfig NetSec.Examples.Home
```

The second one exports the theorems and hands them to `nanoda`, a separate implementation of the type checker. The command runs through `cmd /c`, because in Windows PowerShell 5.1 the `>` operator writes UTF-16, and `nanoda` cannot read UTF-16:

```powershell
cmd /c "lake env leanexport NetSec -- NetSec.Home.guest_lan_isolated NetSec.Home.wan_router_isolated NetSec.Home.port_forward_reaches NetSec.Home.guest_reaches_internet NetSec.Home.dns_open_to_wan NetSec.Home.vpn_lan_least_privilege NetSec.Home.vpn_router_isolated NetSec.Home.vpn_guest_isolated NetSec.Home.vpn_clients_isolated NetSec.Home.vpn_reaches_nas NetSec.Home.vpn_reaches_dns NetSec.homeNet_guest_isolated NetSec.Net.reachK_complete NetSec.lower_sound NetSec.evalApprox_of_isKnown NetSec.eval_unflagged_shadowed > netsec.export"
```

Write `nanoda.json` as below, then run `nanoda_bin.exe nanoda.json` from the toolchain's `bin` folder:

```json
{
  "export_file_path": "netsec.export",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
```

With `unpermitted_axiom_hard_error` set to `false`, another axiom that merely appears in the export file (such as Lean's built-in `sorryAx`) is not an error by itself. The check still fails if a theorem actually uses such an axiom. To see which axioms a theorem uses, add `"pp_declars": ["NetSec.Home.guest_lan_isolated"]` and `"pp_to_stdout": true`. `nanoda` then prints the theorem together with the axioms that it depends on.

## 3. How the pieces fit

```
iptables-save rules file
   │  Iptables.lean (the reader, outside the trusted base)
   ▼
generated Lean file (HomeConfig.lean, reviewed against the rules)
   │
   ▼
packet filter semantics PacketFilter.lean ──► network semantics Topology.lean
   │                                              │
   └──────────────► theorems Examples/Home.lean
                         │
                         ▼
                 Lean kernel (rechecked with leanchecker and nanoda)
```

| File | Contents |
|---|---|
| `NetSec/PacketFilter.lean` | Packets, the interfaces of a hop, match conditions, three-valued semantics, upper and lower approximations, DNAT |
| `NetSec/Shadowing.lean` | Finds rules that never get a turn, and proves that deleting them changes nothing (section 4.7) |
| `NetSec/Topology.lean` | Network structure, transition semantics, the definition of isolation and the ways to prove it, executable search |
| `NetSec/Iptables.lean` | The `iptables-save` reader and the Lean source printer |
| `scripts/GenConfig.lean` | Command-line entry point |
| `scripts/TestIptables.lean` | Regression check for the reader: every problem fixed in section 9.2, plus how interfaces are read |
| `scripts/CheckRules.lean` | Runs the reader over a batch of real rule sets and lists their shadowed rules (section 6.6) |
| `scripts/Batfish.lean`, `scripts/batfish_check.py` | Translate the model into a Juniper SRX configuration and compare with Batfish's answers (section 12) |
| `examples/home.rules` | Example configuration |
| `NetSec/Examples/HomeConfig.lean` | The model generated from the example configuration; do not edit it by hand |
| `NetSec/Examples/Home.lean` | The example network and its theorems |

## 4. Layer 1: packet filter semantics (`PacketFilter.lean`)

### 4.1 Packets and interfaces

A packet has only five fields: source address, destination address, protocol, destination port and connection state (`ct`).

**Why so few:** every extra field multiplies the cases that a proof has to handle. A field is added only when a property needs it.

**Why the connection state is a packet field:** the real state lives in the kernel's connection table, not in the packet. Following Diekmann et al., the model treats it as a field. A theorem then talks about whether a new connection (`ct = .new`) can be opened, which is exactly what isolation cares about. The price is that the connection table itself is not modelled.

**Interfaces are not a packet field.** Besides the packet, a rule also sees the interfaces of the current hop, `Ifaces`: the interface that the packet came in on (`iif`, for `-i`) and the one that it leaves on (`oif`, for `-o`). A missing interface is `none`; the INPUT chain, for example, has no output interface. **Reason:** the same packet crosses different interfaces at different hops, so an interface belongs to the hop, not to the packet.

### 4.2 Match conditions and `opaque`

Match conditions (`Match`) come in two kinds:

- **Supported by the model:** address prefixes, protocol, port ranges, connection state, input and output interfaces (`iif`, `oif`), and their `not`, `and` and `or`.
- **Not supported:** always written as `opaque i`, for example `-m limit` or an interface prefix such as `eth+`.

**Why `opaque` is needed:** iptables has hundreds of match modules, and modelling them all is not realistic. Marking a condition as "unknown" is far safer than pretending to understand it or dropping it (see 4.4).

### 4.3 Three semantics

| Semantics | How `opaque` is handled | Use |
|---|---|---|
| `Match.eval` / `eval` | An oracle (any function) decides it | The real behaviour; the oracle is the part of the world that the model does not know |
| `Match.eval3` | Always `unknown` | Three-valued logic, with CSLib's `Kleene.Value` |
| `evalApprox .upper` / `.lower` | `unknown` is resolved in one direction | The upper approximation proves isolation; the lower one proves availability |

When a rule's condition is unknown, the approximations treat it like this:

| | Unknown ACCEPT rule | Unknown DROP rule |
|---|---|---|
| Upper (`upper`) | Treated as accepting | Treated as not matching; evaluation continues |
| Lower (`lower`) | Treated as not matching; evaluation continues | Treated as dropping |

So the upper approximation accepts the most packets, the lower one accepts the fewest, and the real result lies between them. An interface condition with an exact name (such as `-i wan0`) is compared directly in all three semantics, so it never becomes `unknown`; only prefixes such as `eth+` are `opaque`.

### 4.4 Theorems of this layer

- `Match.eval3_infoLE`: when the three-valued semantics gives a definite answer (true or false), every oracle gives the same answer.
- `upper_sound`: every packet that the real firewall accepts is also accepted by the upper approximation. So "the upper approximation drops it" implies "the real firewall drops it".
- `lower_sound`: every packet that the lower approximation accepts is accepted by the real firewall, whatever the oracle is.

These two theorems also show why an extra `opaque` condition is always safe: it can only widen the upper approximation and narrow the lower one. The conclusions become more conservative, never wrong.

Conversely, `evalApprox_of_isKnown` shows that the approximations lose precision only at `opaque` conditions. When no rule has one (`Match.isKnown` checks this), the upper approximation, the lower approximation and the real firewall give the same result, whatever the oracle is.

### 4.5 DNAT (port forwarding)

- `dnatEval`: the real semantics; the first matching rule rewrites the destination address and port.
- `dnatUpper`: the upper semantics; it returns a list of possible results. When a condition is unknown, the list keeps both the rewritten and the original packet.
- `dnat_upper_sound`: the real result is always in the upper list.
- `mem_dnatUpper_fields`: DNAT changes only the destination address and port, so the source, protocol and connection state stay the same. Many proofs use this to step over DNAT.

**Why a list:** when a condition is unknown, the model cannot decide whether the rewrite happens. Keeping both outcomes in a list means that the upper approximation still covers the real behaviour.

### 4.6 A guard on `ipv4`

`ipv4 a b c d` uses `decide` to check that all four numbers are below 256 where the address is written. Without that check, `BitVec.ofNat` would silently turn `1.2.3.300` into `1.2.4.44`, and the theorem would be about a different address.

### 4.7 Shadowed rules (`Shadowing.lean`, milestone 1.4)

When the earlier rules together already match every packet that a rule can match, that rule never gets a turn, and deleting it changes nothing. This is what Batfish's `filterLineReachability` looks for. A rule that matches no packet at all (one that requires both TCP and UDP, say) counts too.

- `covers fuel pre r`: checks whether `pre` covers `r`, cutting the box at most `fuel` levels deep (boxes are explained below).
- `eval_erase_of_covers`: when `covers fuel pre r` holds, deleting `r` from `pre ++ r :: post` changes the result for no packet and no oracle.
- `shadowed rs`: goes through the rules in order and flags the ones that the rules kept before them cover.
- `eval_unflagged_shadowed`: after deleting every flagged rule, the remaining rules give the same result as the original list.

**How coverage is checked:** a set of packets is treated as a "box", with one range per field. Addresses and the port lie in an interval of numbers. The protocol, the connection state and the interfaces are either one value, or any value except a few listed ones. `Match.evalBox` judges a rule on a box in three-valued logic: `true` if every packet in the box matches, `false` if none does, and `unknown` if the box has both kinds. A box is done in two cases: `r` surely misses all of it, or one earlier rule surely matches all of it. Otherwise the box is cut in two at an edge of a condition that is still undecided, and each half is checked again.

**The order of the cuts decides the speed.** Three choices keep the checking fast:

1. The box is first cut only by `r`'s own conditions, until they split it no further. Only then are the earlier rules looked at, and the ones that surely miss the box are dropped first.
2. `evalBox` computes the right operand of `and` and `or` first. The reader puts the preconditions left by `RETURN` on the left, and the rule's own condition on the right. The preconditions can run to over two thousand conditions, and they need no work when the right operand already decides the result.
3. `shadowed` limits how deep the cutting for each rule may go: twice the number of conditions in the kept rules and `r`, plus one. When the limit runs out, the answer is `false`.

The limit is on the depth, not on the number of boxes, so large files are still slow. With these three changes, the first 800 rules of the TUM 2015-05-13 file take 3.5 seconds instead of 31 minutes, and exactly the same 210 rules are flagged as before. A whole file of 4,400 to 5,200 rules still takes 3 to 50 minutes (section 6.6).

**Why only the "covered" answer is proved:** a `true` from `covers` comes with a proof (`covers_sound`); a `false` does not. `opaque` conditions are always `unknown` on a box, and three-valued logic cannot see that "`c` or not `c`" always holds, so some rules that are in fact covered are missed. A miss only makes the result conservative; it never leads anyone to delete the wrong rule.

**Things to watch:**

- The model treats an `opaque` condition as a property of the packet at that hop. But modules such as `-m recent --set`, `quota`, `statistic --mode nth` and `hashlimit` have side effects: a packet passing a rule can update their state even if the rule does not match in the end. If a flagged rule uses such a module, check it yourself before deleting it.
- A user chain is copied into every place that jumps to it, and each copy is checked on its own, so the report for real rule sets is by path (section 6.6).

## 5. Layer 2: network reachability and isolation (`Topology.lean`)

### 5.1 The network model

A `Net n` has `n` locations. Each location has:

- `link`: the locations it can reach directly.
- `filter` and `policy`: the rule chain that a packet passes when it enters the location.
- `dnat`: the DNAT table applied when a packet enters the location.

In addition, `ifaces a c` records the interfaces that a hop from `a` to `c` crosses. The field has no default, so forgetting it is a compile error. A default of "no interfaces" would decide every `-i` and `-o` condition wrongly, and isolation theorems would claim too much.

A packet hops from `a` to `c` when there is a link and `c`'s filter accepts it under the interfaces `ifaces a c`; then `c`'s DNAT table is applied. DNAT sees only the input interface, because in PREROUTING Linux has not chosen an output interface yet.

**Order of filtering and DNAT:** at one location the model filters first and applies DNAT second, the reverse of Linux, which applies DNAT in PREROUTING before FORWARD or INPUT. So DNAT belongs only on locations whose filter accepts everything, as locations 6, 7, 8 and 12 of the home example do.

**Routing is not modelled.** A packet may take any link that the filters allow. This only adds paths, so isolation proofs stay sound; a path that the search finds, however, may not exist in the real network. "Only adds paths" is relative to the links that `link` gives. How those links are drawn is an assumption about the topology, such as the split of sending and receiving locations in section 7.

### 5.2 Written as a CSLib `LTS`

`Net.lts` turns the network into a CSLib transition system whose states are (location, packet) pairs. This lets the proofs use CSLib's `CanReach` (reachability) and `TrInv` / `mtrInv_of_trInv` (transition invariants) directly.

A `Semantics` decides two things: whether the hop from `a` to `c` accepts a packet, and what the packet may be rewritten to. The decision depends on the hop, not only on the location, because the interfaces depend on where the packet comes from. The same network can therefore be read in three ways:

| Reading | Meaning |
|---|---|
| `net.lts (net.concrete oracle)` | One oracle for the whole run |
| `net.lts net.upper` | The upper approximation; no oracle needed |
| `net.real` | **Each hop may use a different oracle.** The main theorems are about this one |

**Why `net.real` is needed:** in the real world, the same condition can be true at one hop and false at the next. `-m limit`, `-m time` and `-m recent` change with time and traffic. A semantics with one oracle for the whole run cannot express that, so the theorems are stated about `net.real`. Interfaces no longer need the oracle, because `ifaces` decides them hop by hop.

### 5.3 What isolation means

```lean
def Isolated (lts) (pre post : Packet → Prop) (src dst : Fin n) : Prop :=
  ∀ p q, pre p → post q → ¬ lts.CanReach (src, p) (dst, q)
```

In words: a packet that starts at `src` and satisfies `pre` never arrives at `dst` in a form that satisfies `post`.

**Why `post` is there:** routing is not modelled, so in the model a packet may go to places that it would never go to in the real network. `post` limits the theorem to the packets you care about, for example "packets that arrive addressed to a host in the main LAN". When only arrival matters, `post` is `fun _ => True`. The home example separates sending and receiving locations (section 7), so both of its isolation theorems use `fun _ => True`.

### 5.4 Ways to prove isolation

**`isolated_of_upper`:** isolation proved on the upper approximation also holds in the real network (`net.real`), because every step of the upper approximation covers every step of any oracle.

**`isolated_of_invariant`:** the main tool. You supply an invariant over a location and a packet, `inv c p`, meaning "packet `p` may be at location `c`", and prove three things:

1. It holds at the start: every packet that satisfies `pre` satisfies `inv` at `src`.
2. It survives every hop: if `inv a p` holds, a link from `a` to `c` exists, the hop accepts `p` and `q` is a possible rewrite, then `inv c q` holds.
3. A packet that satisfies `inv` at `dst` does not satisfy `post`.

In practice, `inv` usually says "the location is inside some region, and the packet has some properties that DNAT does not change". A `decide` checks that the region is closed under the links. Only the hop that leaves the region needs a proof that the filter drops the packet.

**Why the invariant looks at the location:** once interfaces are modelled, the same packet meets different rules at different locations. An invariant over packets alone cannot say "the packet is still on the guest side".

**Why an invariant instead of exhaustive search:** searching all packets needs `bv_decide`, which adds trust in Lean's compiler (the axiom `Lean.ofReduceBool`). An invariant proof uses only the three standard axioms, so less has to be trusted.

`isolated_of_guard` is a special case: there is no rewriting, and every hop into `dst` drops the packets that satisfy `pre`.

### 5.5 Executable search with `reachK`

`reachK` computes, for a concrete packet, whether a location can be reached within `k` hops. `decide` can evaluate it.

- `reachK_sound`: every path it finds is real.
- `reachK_complete`: without rewriting, `n` hops find every path. The proof counts locations: the set of locations that can reach the target grows with every extra hop until it stops growing for good, and it has at most `n` elements, so `n` hops are enough.
- With DNAT, completeness is not proved yet, so isolation with DNAT is always proved with an invariant.

## 6. Layer 3: reading `iptables-save` (`Iptables.lean`)

### 6.1 Why the reader is outside the trusted base

The reader itself is not proved correct. Its output is readable Lean source, and the theorems depend only on that output. What you have to trust is therefore not the reader but the claim that the output matches the original rules, and that can be checked by hand. Every generated rule is preceded by its source line number and text. `l.25 > l.30` means "line 25 jumps to a user chain, and line 30 decides".

### 6.2 The one safety rule

> Never make a rule match more definitely than iptables does.

The reader follows this rule in two ways:

- **Turned into `opaque` (safe):** conditions that it does not support, such as interface prefixes like `eth+`, `-f`, `--sport`, other module options, and options used with the wrong module (for example `-m state --dport`). Section 4.4 explains why this is safe.
- **Refused with a line number (no guessing):** unknown targets, unknown single-dash options, the old `--dport ! 22` negation syntax, DNAT ranges, non-contiguous netmasks (such as `/255.0.255.0`), unbalanced quotes, a table that appears twice, rules outside a table block, and interface names with special characters.

### 6.3 What is supported

- The INPUT and FORWARD chains of the `filter` table, and the PREROUTING chain of the `nat` table.
- User chains are inlined. A `RETURN` becomes a guard `¬m` on the rules after it; an ACCEPT in the `nat` table does the same, because it means "no more DNAT".
- Both `-j` and `-g` (goto) are inlined. They differ in what happens when the called chain ends or hits `RETURN`: after `-j` the packet continues with the next rule of the calling chain; after `-g` it goes back one level further, so the rest of the calling chain never sees it. The model expresses this with a guard `¬m`.
- Conditions: `-s`, `-d` (both `/24` and the older `/255.255.255.0` form), `-p` (`-p 0` and `-p all` mean every protocol), `-i`, `-o` (`-i +` means any interface), `--dport`, `multiport --dports`, `conntrack --ctstate` and `state --state`.
- A reversed port range such as `60000:29` becomes an empty range: like the Linux kernel, it matches no port.
- Targets: ACCEPT, DROP, REJECT (treated as dropping), RETURN, user chains and DNAT. Targets that only log or mark packets, such as LOG and MARK, are skipped.
- Other built-in chains and tables (for example MASQUERADE in `nat POSTROUTING`) are not modelled; the generated file lists how many rules were skipped.

### 6.4 A fresh `opaque` number for every occurrence

When the same text appears twice (for example, two rules that both use `-m statistic --probability 0.5`), each occurrence gets its own number. **Reason:** such conditions are decided separately at each rule. Sharing one number would assume that both are always true or false together, and real systems do not work that way.

### 6.5 No code injection

The text of the rules and of the `opaque` conditions appears only in `--` line comments. The code itself is built only from numbers, fixed constructors and interface names. Interface names may contain only letters, digits and `._-`, and `String.quote` wraps them in string literals. So even someone who writes a malicious rules file cannot insert Lean code into the generated file.

### 6.6 Testing on real rule sets (milestone 1.5)

The data is Diekmann's published [`net-network`](https://github.com/diekmann/net-network) collection at commit `0fb55c5`: 63 IPv4 `iptables-save` files. 55 of them come from home routers, servers and company firewalls; the other 8 are rule sets of one department at the Technical University of Munich (TUM), taken on different dates, with about 4,400 to 5,200 rules each. The files are licensed under CC BY-NC-SA 3.0 or the GPL, which is not compatible with this project's Apache 2.0 licence, so they are not in this repository and have to be downloaded separately.

| Item | Result |
|---|---|
| Read | 59 of 63 |
| Not read | 4, none of them clean `iptables-save` output. Three contain copy-and-paste leftovers: prose, a shell prompt, a line broken by the terminal, and `ip addr` output appended at the end. One has its addresses replaced by the anonymisation placeholder `<private_ip>`. The reader reports each at the offending line |
| Rules after inlining user chains | INPUT 1,745, FORWARD 40,520, DNAT 28 |
| Largest file | 445 KB, 5,230 FORWARD rules, read in 0.41 s |

Before the fixes, only 55 files could be read. Testing found four gaps in the reader. All are fixed and have cases in `scripts/TestIptables.lean`:

- **`-g` (goto):** used to be refused; 2 files use it. It is now inlined with the iptables semantics (section 6.3).
- **Old-style netmasks such as `/255.255.255.0`:** used to be refused; now read as `/24`. Non-contiguous masks are still refused.
- **Reversed port ranges such as `60000:29`:** used to be refused. The Linux kernel checks `min ≤ port ≤ max` (`port_match` in `net/netfilter/xt_tcpudp.c`, and the same in `xt_multiport.c`), so a reversed range matches no port, and it is now read as an empty range. The TUM rule set of 2015-05-13 has one such rule; the version two days later no longer does, so it looks like a typo.
- **Protocol names `igmp` and `ipv6`:** used to be unknown and became `opaque`; now read as protocols 2 and 41.

31,461 conditions became `opaque`. The most common:

| Condition | Count | What modelling it would take |
|---|---|---|
| `-m tcp --tcp-flags` | 15,430 | TCP flags in the packet |
| `-m mac --mac-source` | 13,372 | The source MAC address in the packet |
| `-m limit --limit` | 892 | Nothing: a rate limit can differ at every hop, so `opaque` is the right reading |
| `-m addrtype` | 527 | A table of local addresses for every location |
| `--sport` (tcp, udp) | 246 | The source port in the packet |
| `-m icmp --icmp-type` | 213 | The ICMP type in the packet |
| Interface prefixes `-i eth+`, `-o eth+` | 95 | Diekmann's interface algebra |

This test shows that the reader reads real configurations and that whatever it does not understand is either refused or made `opaque`. It does not check that the meaning it reads is right. The plan was to let Batfish read the same files and compare (milestone 2.5 in `PLAN.md`), but Batfish cannot read rules like these (section 12.1), so there is still no independent tool to compare the reader with.

**Shadowed rules (milestone 1.4):** `CheckRules.lean` also runs `shadowed` (section 4.7) on the INPUT and FORWARD rules of each file, and lists the rules that it flags. A user chain is copied into every chain that jumps to it, and each copy is checked on its own. So the results are paths: `l.15 > l.44` is the rule at line 44, reached through the jump at line 15. One line can have several paths. Deleting a line leaves the result unchanged only when both of these hold:

- every one of its paths is flagged;
- no chain that is not modelled (`OUTPUT`, say) jumps to its chain.

| Item | 55 ordinary files | 8 TUM files |
|---|---|---|
| Read | 51 | 8 |
| Files with a flagged rule | 16 | 8 |
| Flagged paths | 957 | 9,155 |
| Lines on those paths | 84 | 8,116 |
| Lines with every path flagged, safe to delete | 53 (in 13 files) | 285 |
| Checking time | 5.8 seconds in all | 3 to 50 minutes per file, 2.7 hours in all |

Deleting all the flagged paths leaves the result unchanged; `eval_unflagged_shadowed` guarantees this, provided the reader expanded the chains correctly (section 6.1). The "safe to delete" row is not proved: a separate script grouped the paths into lines and checked the jumps.

- **psa 2016-07-07:** lines 21 and 25 are identical to lines 13 and 14 (`--dport 22`, `--dport 80`), so the copies are never reached.
- **memphis:** line 44 is an ACCEPT after the `-j filter_DEFAULT` on line 43. The last rule of `filter_DEFAULT` is `-j DROP` (line 26), so no packet comes back from it to line 44.
- **TUM:** most flagged paths are rules that cannot match on that path. For example, FORWARD line 162 sends packets with a multicast destination (`224.0.0.0/4`) into `filter_96`. Of the 157 rules in `filter_96`, 136 accept only unicast destinations, so all of them are flagged on the path through line 162. The same rules still matter on the path through line 161, so they cannot be deleted. That is why only 285 of the 8,116 lines can go. The lines that can go are of two kinds:
  - Repeated source ranges. In the 2015-05-13 file, line 302 is the same as line 296. The tcp rules for that range repeat too, but they carry `--tcp-flags`, and each occurrence is a different `opaque` (section 6.4), so they are not flagged.
  - Rules after a chain that never returns, as in memphis. `filter_108` jumps to `filter_DEFAULT` on line 893, so lines 894 to 909 are never reached.

To rerun it, download the 63 files into any folder and pass their paths to `scripts/CheckRules.lean`.

## 7. Example: a home router (`Examples/Home.lean`)

Each network is split into a sending and a receiving location. The router has one location per interface, plus one for the router itself:

```
 0 internet (sends)  ──► 6 router, arrived on wan0   ──┬──► 1 internet (receives)
 2 guests (send)     ──► 7 router, arrived on guest0 ──┼──► 3 guests (receive)
 4 main LAN (sends)  ──► 8 router, arrived on lan0   ──┼──► 5 main LAN (receives)
10 VPN users (send)  ──► 12 router, arrived on wg0   ──┼──► 11 VPN users (receive)
                                                       └──► 9 the router's own services
```

Each of 6, 7, 8 and 12 links to 1, 3, 5, 9 and 11. The chains that each hop passes:

- 0 → 6, 2 → 7, 4 → 8, 10 → 12: `nat PREROUTING` (DNAT), which sees the input interface.
- 6, 7, 8, 12 → 1, 3, 5, 11: the FORWARD chain, which sees both interfaces.
- 6, 7, 8, 12 → 9: the INPUT chain, which sees only the input interface.

The configuration is in `examples/home.rules`. The guest rules read `! -i guest0 -j RETURN`, `-o wan0 -j ACCEPT`, `-j DROP`: a packet that comes in on guest0 may only leave on wan0.

The VPN rules are in the `VPN` chain (lines 37 to 39). A packet that comes in on wg0 may go to the NAS on TCP 443 (web interface) or 445 (file share), or leave on wan0 for the internet; everything else is dropped. WireGuard itself runs on UDP 51820, which reaches the router through wan0 (line 24). The model is IPv4 only; if the tunnel also carries IPv6, `ip6tables` needs the same policy.

| Theorem | Meaning |
|---|---|
| `guest_lan_isolated` | A new connection (`ct = .new`) that a guest opens never reaches the main LAN (location 5). This holds whatever addresses the guest writes into the packet, including a forged main-LAN source address, and including a connection to the router's public address that DNAT forwards to the NAS. A guest who goes through a relay host on the internet reaches NAS:443 like any internet host; that falls under the dead-end assumption below. |
| `wan_router_isolated` | A new TCP connection from the internet never reaches the router's own services (SSH, the admin page), whatever source address it claims. |
| `port_forward_reaches` | The port forward works: an HTTPS connection from the internet to the router's public address reaches the main LAN, where the NAS is. |
| `guest_reaches_internet` | Guests can use the internet. |
| `dns_open_to_wan` | **Finding:** the router accepts DNS queries from the internet: INPUT accepts a query from an internet host whatever the opaque condition, and the rule restricts neither source nor interface. It is an open resolver, which can be abused for amplification attacks. Fix: add `-i lan0` to line 23, and add a second rule with `-i guest0` if guests need DNS too. |
| `vpn_lan_least_privilege` | **The VPN grants no more than intended:** every new connection that a VPN user opens and that arrives in the main LAN goes to the NAS on TCP 443 or 445. Other hosts in the main LAN and other ports on the NAS are out of reach. This holds whatever addresses the VPN user writes into the packet. |
| `vpn_router_isolated` | A new TCP connection from a VPN user never reaches the router's own services (SSH, the admin page). DNS queries use UDP and still work (`vpn_reaches_dns`). |
| `vpn_guest_isolated` | A new connection from a VPN user never reaches the guest LAN. |
| `vpn_clients_isolated` | The other direction: neither the internet, the guests nor the main LAN can open a new connection to a VPN user. |
| `vpn_reaches_nas` | The VPN works: a VPN user reaches the NAS's file share. |

`guest_region` and `wan_region` use `decide` to check that the regions are closed under the links. A guest packet can leave the region `[2, 7, 1, 3, 9, 11]` only through hop 7 → 5, and an internet packet can leave the region `[0, 6, 1, 3, 5, 11]` only through hop 6 → 9. The two isolation theorems then only need to show that this one hop drops the packet.

The three VPN theorems share one invariant, `vpnInv`. The region of a VPN packet is `[10, 12, 1, 11]`, and it has three exits (`vpn_region`):

- 12 → 3: always dropped.
- 12 → 5: lets through only the NAS's ports 443 and 445, so the invariant records that a packet at 5 satisfies `nasFiles`.
- 12 → 9: lets through only packets that are not TCP, so the invariant records that a packet at 9 is not TCP.

All three theorems follow directly from this invariant, and the proof for each hop is written once (`vpn_step`). The other direction, `vpn_clients_isolated`, uses another region, `[0, 2, 4, 6, 7, 8, 1, 3, 5, 9]`, whose exits are the three hops 6, 7, 8 → 11, all of which drop the packet (`to_vpn_region`).

**Checks that the theorems are not vacuous:**

- An `example` confirms that the links 2 → 7 → 5 and 0 → 6 → 9 exist, so the filter rules, not the topology, keep the packets out.
- `guest_reaches_internet` and `port_forward_reaches` confirm that packets from the starting locations do get somewhere.
- `leakyNet` is the same router with one common mistake added, `-I FORWARD -o lan0 -j ACCEPT`. In that network a guest packet does reach the NAS, so `guest_lan_isolated` would be false there. The result does depend on the rules.
- Another `example` confirms that the links 10 → 12 → 3, 5, 9 and 6, 7, 8 → 11 exist.
- `vpn_reaches_nas` confirms that a VPN user does reach the NAS, so `vpn_lan_least_privilege` does not hold merely because the VPN reaches nothing; `vpn_reaches_dns` confirms that a VPN user reaches the router's DNS.
- `leakyVpnNet` is the router with `-I FORWARD -i wg0 -j ACCEPT` inserted at the top of FORWARD, a line that many WireGuard guides put in `PostUp`. In that network a VPN user reaches SSH on another host in the main LAN, so `vpn_lan_least_privilege` would be false there.
- `guideNet` is the router with the two lines that most guides append: `-A FORWARD -i wg0 -j ACCEPT` and `-A FORWARD -o wg0 -j ACCEPT`. The first never takes effect, because the final `-j DROP` of the `VPN` chain already stops every packet that comes in on wg0. The second lets the main LAN reach the VPN users, which breaks `vpn_clients_isolated`. Appending these two lines as the guides say is therefore not harmless.

**Assumption of the example: receiving locations are dead ends.** A host or network that receives a packet does not re-send it unchanged. Whatever it sends afterwards (a reply, a relayed copy) is a new packet that starts again at 0, 2, 4 or 10 and needs its own theorem.

This assumption rules out some paths:

- If the internet's two locations were merged, a guest packet could go 2 → 7 → 1 → 6, and through DNAT to 5.
- If the main LAN's two locations were merged, an internet packet could go 0 → 6 → 5 → 8 → 9 and be accepted by LAN_SERVICES.
- With the same merge, a VPN user's packet could go 10 → 12 → 5 → 8 → 9 through the NAS. So `vpn_router_isolated` relies on this assumption too.

In the real network, each of these paths needs a host in the middle that forwards the packet on purpose.

## 8. What you have to trust

When a theorem is proved, its conclusion is reliable as long as all of the following are reliable:

1. **The Lean kernel.** Two independent implementations recheck it (section 9).
2. **The three standard axioms:** `propext`, `Classical.choice` and `Quot.sound`. `#print axioms` confirms that no other axiom is used, `Lean.ofReduceBool` included.
3. **The theorem statement says what you mean.** Look closely at `pre`, `post` and the start and end locations.
4. **The generated model matches the original rules.** This needs a manual comparison (section 6.1).
5. **The topology matches the real wiring.** `link` and `ifaces` in `net` are written by hand; check that each location sits behind the right interface, and accept the dead-end assumption of section 7.
6. **The gap between the model and the real iptables is acceptable.** Section 10 lists the known gaps.

## 9. Review record (2026-11-24, 2026-12-06, 2026-12-07)

The project was reviewed five times:

1. **First review:** Lean-level loopholes, the theorem statements and the reader, one by one.
2. **After interface modelling** (milestone 2.6 in `PLAN.md`): a reviewer that had not seen the development reviewed it independently. After the fixes, every check in 9.1 was run again.
3. **After the test on 63 real rule sets** (section 6.6): another independent review.
4. **After the Batfish cross-check** (section 12): another independent review. Its fixes are described in sections 12.2 to 12.4.
5. **After milestones 1.3 and 1.4:** a reviewer that had not seen the development reviewed both. After the fixes, every check in 9.1 was run again.

Section 9.2 lists the problems that each review found, except the fourth.

### 9.1 Lean level: checked, no problems

- The project contains no `sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `set_option`, or custom `macro`, `notation` or `instance`.
- `#print axioms` shows only the three standard axioms for every theorem; `canReach_of_tr` uses no axiom at all.
- `lake env leanchecker` replays every NetSec declaration in the Lean kernel.
- `leanexport` exports the main theorems with all their dependencies, and `nanoda`, an independent type checker written in Rust that shares no code with the Lean kernel, accepts all 5015 declarations.
- Every `==` used in a match is a lawful equality test (`LawfulBEq`). Interface names are compared with `decide`, which the kernel evaluates directly.
- Seven deliberate breakages were each caught and then undone, after which everything passed again:
  - `-o` reading the input interface: `Home.lean` fails to compile.
  - The guest rule allowing `lan0` instead of `wan0`: `Home.lean` fails to compile.
  - The reader swapping `-i` and `-o`: the reader check fails.
  - The upper approximation ignoring interfaces: the proof of `isolated_of_upper` breaks.
  - DNAT seeing the output interface: the proof of `isolated_of_upper` breaks.
  - The VPN rule without the NAS address `-d 192.168.1.10/32`: `Home.lean` fails to compile.
  - FORWARD with `-o wg0 -j ACCEPT` added: `Home.lean` fails to compile.
- The Batfish cross-check (section 12) was broken in four places, one at a time. Each was caught, and after each was undone it was back to 0 disagreements:
  - The translation's input filters no longer pass DNAT packets: TCP 443 from `wan0` to the router's four addresses disagrees (4).
  - The model counts `-m limit` as over the limit: ICMP from all four sides to the router's four addresses disagrees (16).
  - The translation lets the internet reach VPN clients: 7 flows disagree, and so does the search "the internet delivers nothing to VPN clients" (8 in all).
  - The opaque condition is pinned to the wrong rule: `Batfish.lean` fails to compile, and the script stops after printing Lean's error.
- Milestones 1.3 and 1.4 were broken in 21 places, one at a time. Each was caught, and after each was undone everything passed again. Sixteen break a proof: for example `isKnown` treating `opaque` as known, the upper end of an address interval one too high, `noCt` forgetting `untracked`, and `shadowed` dropping a rule that is not covered from the kept rules. The other five only change where boxes are cut, so the proofs still hold, but a `decide` example fails: for example a cut one off, or a limit of one cut.

### 9.2 Problems found and fixed

The problems are grouped by the review that found them. The fixes from the fourth review (Batfish) are in section 12.

#### First review

| Area | Problem | Effect | Fix |
|---|---|---|---|
| Lean | `autoImplicit` was on by default, so a misspelled name in a theorem silently became a universally quantified variable | A theorem could state something else | Turned off `autoImplicit` and `relaxedAutoImplicit` |
| Lean | `BitVec.ofNat` silently wraps, so `ipv4 1 2 3 300` became `1.2.4.44` | A typo in a hand-written address went unnoticed | `ipv4` takes an argument that `decide` checks automatically |
| Lean | `String.toNat?` accepts underscores, so `"1_0"` became 10 | The reader accepted malformed addresses | Replaced by `nat?`, which accepts digits only |
| Semantics | One oracle was used for the whole run | Conditions that differ per hop, such as time and rate limits, could not be expressed, so the theorems were weaker than claimed | Added `Net.real`, where each hop may use a different oracle |
| Semantics | Identical `opaque` text shared one number | Random or rate-limit conditions at two rules were forced to agree | A fresh number for every occurrence |
| Semantics | `Isolated` had no `post`, and the guest theorem covered only packets addressed to a private host from the start | It missed the path "connect to the public address, get forwarded in by DNAT" | Added `post` to `Isolated`; the guest theorem now covers every destination address |
| Semantics | Interface conditions were `opaque`, so `-i lo -j ACCEPT` made the upper approximation of INPUT accept every packet | Rules had to match on addresses instead, so the theorems assumed unforged source addresses | Interface modelling (2.6): every hop carries its interfaces, and `-i` and `-o` are decided hop by hop |
| Reader | Old-style negation `--dport ! 22` was read as `--dport 22` | The rule meant the opposite | Refused; `!` must come before the option |
| Reader | An escaped quote `\"` in a comment confused the tokenizer and swallowed `-j ACCEPT` into the comment | The whole rule disappeared | The tokenizer handles escapes and refuses unbalanced quotes |
| Reader | `-p 0` was read as "protocol 0" | It actually means "every protocol", so the rule was too narrow | Treated as every protocol |
| Reader | A reversed port range `2000:1000` became an empty range | The rule never matched | Refused. The premise later turned out wrong and this was undone; see the first row under "Test on real rule sets" |
| Reader | A table that appeared twice had its rules merged | `iptables-restore` lets the later block replace the earlier one, but the model used both | Refused |
| Reader | `--dport`, `--state` and `--comment` ignored the module they belong to | Same-named options of other modules were misread | Read only inside the right module; elsewhere they become `opaque` |
| Reader | Several `--to-destination` options, `! -j` and rules outside a table were silently accepted | Parts of rules were ignored | All refused |
| Script | `GenConfig` did not complain about a wrong number of arguments | It looked as if a file had been written when none was | Prints usage and returns an error code |

#### Review after interface modelling (milestone 2.6)

| Area | Problem | Effect | Fix |
|---|---|---|---|
| Semantics | `ifaces` defaulted to "no interfaces" | A network that forgot to set it would decide `-i x -j ACCEPT` as never matching, so isolation theorems would claim too much | Removed the default; it must be written out |
| Semantics | DNAT saw the output interface | A `-o` condition in PREROUTING could be decided as matching, so the model could miss the real rewrite | DNAT sees only the input interface |
| Docs | The send/receive split was described only as "a packet sent out does not come back", and `guest_lan_isolated` claimed to cover port forwarding without mentioning relay hosts | Readers would underestimate the assumption | Restated as "receiving locations are dead ends", with the paths it excludes |
| Docs | Interface conditions were said to "never become unknown" | This contradicted `eth+` being `opaque` | Now says "an interface condition with an exact name" |

#### Test on real rule sets, and the review after it

| Area | Problem | Effect | Fix |
|---|---|---|---|
| Reader | Reversed port ranges were refused, although the kernel already treats them as matching nothing | Real files with such a rule could not be read at all | Back to an empty range, as in the kernel (section 6.6) |
| Reader | `-g` and old-style netmasks were refused; `igmp` and `ipv6` were unknown | Real files could not be read, or conditions became `opaque` | Supported with the iptables semantics (section 6.6) |
| Reader | A rule with two targets (`-j A -g B`) silently ignored the second one | Part of the rule was ignored | Refused |
| Docs | The quick start used a local path | Following it elsewhere failed | Now `git clone`, then `cd netsec-lean` |

#### Review after milestones 1.3 and 1.4

| Area | Problem | Effect | Fix |
|---|---|---|---|
| Semantics | Only four connection states; UNTRACKED (packets marked with `-j NOTRACK` in the `raw` table) was missing | After rules for all four states, the final DROP was judged never to get a turn, and deleting it lets untracked packets through. Line 49 of the real rule set sargon was flagged because of this, although it still takes effect for untracked packets | `CtState` gained `untracked`, and the reader knows `--ctstate UNTRACKED` |
| 1.4 | The shadowing report printed a list of positions that no theorem constrained; with wrong positions every proof still went through | The report could point at another rule | One flag per rule; the deletion theorem `eval_unflagged_shadowed` speaks about those flags directly |
| 1.4 | A user chain is checked once per copy, but the report gave only the source line | Deleting a line that is shadowed on one path only would change the other paths | The report lists whole paths; a line can go only when every path to it is flagged (section 6.6) |
| Docs | "Deleting it changes nothing" did not mention modules with side effects | Deleting a rule with `-m recent --set` changes what later rules match | Described in section 4.7 |
| Speed | Every cut of a box filtered all the earlier rules again and recomputed the cuts | The TUM rule sets could not be checked: the first 200 rules alone took 200 seconds | The order of the cuts changed (section 4.7); the first 800 rules now take 3.5 seconds instead of 31 minutes, with the same rules flagged as before, and a whole file 3 to 50 minutes |

Each reader problem was first reproduced with a small file and then rerun after the fix, to confirm that the reader now either translates the input correctly or refuses it. These cases, the six ways of writing interfaces (a plain name, `-i +`, `eth+`, `! -i +`, `! -i eth+`, and a name containing a quote) and the gaps found with real rule sets are collected in `scripts/TestIptables.lean`; all 28 currently pass. Removing the `¬m` guard that `-g` adds makes the matching case fail.

## 10. Known limitations

- **Routing:** not modelled; relative to the given links it only adds paths (section 5.1). The home example uses separate sending and receiving locations in place of a routing table, at the cost of assuming that receiving locations are dead ends (section 7).
- **DNAT after filtering:** at one location the model filters before DNAT, the reverse of Linux, so DNAT belongs only on locations whose filter accepts everything (section 5.1).
- **Interface prefixes such as `eth+`:** still `opaque`. Diekmann's interface algebra would decide them exactly.
- **SNAT, MASQUERADE, `mangle`, `raw`:** not modelled. A DROP in the `mangle` table would make availability (lower approximation) results too optimistic.
- **Connection tracking:** the connection table itself is not modelled. DNAT is applied to every packet afresh and the reply direction is not modelled; this only matters for packets that are not NEW.
- **Forged source addresses:** the home example's theorems tell sources apart by interface and do not depend on source addresses. If the rules themselves match sources with `-s`, however, a theorem about them is only meaningful when sources are not forged.
- **Completeness of `reachK`:** not proved yet when DNAT is present.
- **VPN encryption and keys:** not modelled. The theorems assume that only users with a key can send on wg0; that is WireGuard's job.
- **IPv4 only.** If the WireGuard tunnel also carries IPv6, `ip6tables` needs the same policy for the VPN theorems to mean anything.
- **Literals such as `443#16` silently wrap when out of range.** Files generated by the reader never do this; take care when writing them by hand.
- **The reader has only been checked to read real files:** 59 of 63 real rule sets are read (section 6.6), but the meaning it reads has not been compared with an independent tool. Batfish cannot read rules like these, so only the model's semantics could be compared with it (section 12).
- **Shadowing detection proves only what it finds:** a flagged rule can surely be deleted, but a rule that is not flagged may still never take effect (section 4.7). If a rule uses a module with side effects, check it yourself before deleting it. The report is by path, and a line can go only when it is flagged on every path (section 6.6).
- **Common conditions that are not modelled:** TCP flags, source MAC addresses, source ports and ICMP types are all `opaque`, and they make up most of the conditions in real rule sets (section 6.6).

## 11. How to add a theorem

1. Write down `pre` (what the starting packets satisfy) and `post` (what you do not want to see on arrival).
2. Mark out the region that the packets can reach, and pick the packet properties that DNAT does not change (source, protocol, connection state). `inv c p` is then "`c` is in the region and `p` has these properties".
3. Write a region lemma such as `guest_region`: one step along a link from inside the region either stays inside or is the one exit hop. Prove it with `revert a c; decide`.
4. Put it together with `net.isolated_of_upper (net.isolated_of_invariant _ inv ...)`. The remaining goals are:
   - The packet properties are preserved: usually `mem_dnatUpper_fields`.
   - The exit hop drops the packet: usually `simp [Net.upper, net, router, side, <chain>, evalApprox, Match.eval3, <hypotheses>]`.
   - If the exit hop lets some packets through (such as the VPN's 12 → 5), also put what arriving packets satisfy into `inv` and make `post` its negation, as `vpnInv` does.
5. Check that the theorem is not vacuous: add an `example` showing that links from start to end exist, and use `reachK_sound` to show that packets from the start do get somewhere.
6. Run `#print axioms` and confirm that only the three standard axioms appear.

## 12. Cross-check with Batfish (milestone 2.5)

[Batfish](https://github.com/batfish/batfish) is a widely used tool for analysing network configurations. It can trace a single packet and search all packets. If its answer differs from the model's, at least one of them is wrong. The versions used were Batfish 2026.08.27 and pybatfish 2026.09.17.

### 12.1 Batfish cannot read `home.rules`

Batfish reads iptables as the configuration of a host. Given `examples/home.rules` directly:

- **Every rule with `-m` is dropped whole**, with only the warning "Do not support complicated iptables rules yet". This includes conntrack, multiport, comment and limit, and even the `-m tcp` and `-m udp` that `iptables-save` adds by itself.
- **Jumps to user chains and `-j RETURN` are skipped**, each with a warning.
- **The remaining rules ignore interfaces.** `-i` and `-o` are not part of the match condition, so in the INPUT chain on its own, `-i lo -j ACCEPT` accepts every packet.
- **No rule is attached to any interface.** In the test, all four interfaces had no incoming or outgoing filter. Judging by the Batfish source (`IptablesVendorConfiguration.applyAsOverlay`), it attaches only the `mangle` table's PREROUTING and POSTROUTING to interfaces.

So in Batfish's view, the internet reaches the router's SSH and every host in the main LAN. It cannot check these rules directly.

### 12.2 Comparing a translation instead

`scripts/Batfish.lean` translates `HomeConfig` (the definitions that the theorems are about) into a Juniper SRX configuration. SRX is one of the firewall formats that Batfish supports most fully:

- Every interface is a security zone.
- The FORWARD chain becomes a security policy for every pair of zones, including traffic that leaves through the interface it came in on.
- The INPUT chain becomes an input filter on every interface. Packets addressed to the router itself go through the INPUT rules; other packets pass on to NAT and the security policies. Packets that DNAT will rewrite pass first, because Linux applies DNAT before it chooses between INPUT and FORWARD.
- DNAT becomes a destination-NAT rule.

During the translation, the interface tests and the connection state are already decided for each hop (new connections only). The remaining conditions are spread over several Junos terms. What cannot be translated is refused rather than guessed:

- an opaque condition other than the one below;
- a negated packet test;
- one field tested twice;
- ports without a protocol;
- DNAT to one of the router's own addresses: the input filter lets DNAT packets pass, so such packets would skip INPUT;
- an INPUT rule for none of the router's addresses (a broadcast address, say).

The file's one opaque condition is `-m limit` on ICMP to the router. Both sides count it as under the limit, and the script checks that it is still the last INPUT rule.

The rules file has no interface addresses, so the script's `plan` supplies them: wan0 is 198.51.100.1/24 with the default route via 198.51.100.254, guest0 is 192.168.50.1/24, lan0 is 192.168.1.1/24 and wg0 is 10.8.0.1/24. The script checks with `decide` that `plan` matches the interfaces of `Home.net`.

`scripts/batfish_check.py` compares in two ways:

1. **288 flows, one at a time.** They start at the 4 interfaces, go to 9 destination addresses and use 8 services (TCP 22, 80, 443, 445, UDP 53, 67, 51820 and ICMP), all as new connections. The model computes with `reachK` where each flow can arrive. Batfish traces each flow twice: with filters off, routing shows which side the packet is meant for; with filters on, it shows whether the packet gets there. At the side routing aims at, the two must agree: whatever Batfish delivers there, the model delivers there too, and whatever Batfish drops, the model does not deliver there. A flow that routing sends nowhere stops the script.
2. **Searches over all packets.** Batfish's `reachability` searches every packet from any source address, against the six isolation theorems.
   - Batfish constrains a packet's address before DNAT, and says only "delivered", not where. So for each side, the script makes a copy of the translation that keeps only the security policies into that side. Batfish applies those after DNAT, so in that copy "delivered" means delivered at that side.
   - A few searches must find something (the port forward, DNS, VPN to the NAS). This shows that the search conditions are not wrong.
   - The searches that name the NAS address start at wg0, which has no DNAT. The script stops if that changes.

### 12.3 Results

- **288 flows, 0 disagreements.**
- **16 searches, all agreeing with the theorems.** For example, Batfish finds no packet from the guest network that is delivered into the main LAN, as `guest_lan_isolated` says, and it does find internet DNS queries that the router accepts, as `dns_open_to_wan` says.
- The model has no routing, so a flow often also "arrives" at a side that routing would not send it to, 252 times in total. This is the "only adds paths" of section 10 and does not affect the isolation theorems.

The first version of the searches looked for packets "delivered" anywhere, and excluded the internet side's subnet (198.51.100.0/24) by address, because Batfish also counts deliveries there. An independent reviewer pointed out two problems. First, Batfish checks that address before DNAT, so the exclusion also hid the router's public address, which is the very address that DNAT forwards from. Second, one search from wan0 left out TCP 443 entirely. The per-side copies above replaced the exclusion.

### 12.4 What the comparison confirms

- **Confirmed:** for the side that routing picks, the model and Batfish judge the same rules the same way:
  - first match wins;
  - NAT comes before the forwarding policies;
  - INPUT and FORWARD split the traffic in the same way.
- **Not checked independently:** interface tests and connection state are decided in Lean before Batfish sees the rules, and "DNAT packets pass the input filter first" is written into the translation. Batfish only confirms the result.
- **The reader is not confirmed.** The translation starts from the reader's output, so both sides use the same parse, and Batfish cannot read the file itself (12.1). Whether the reader reads correctly still rests on manual review and `scripts/TestIptables.lean`.
- **The translation itself could be wrong.** A wrong translation would make the two sides disagree, though. Four deliberate breakages of the translation and the model were all caught (section 9.1).
- The 288 flows are a sample with 8 fixed services; a port outside them is covered only by the searches. Only the 16 searches are exhaustive, and they follow Batfish's routing.

### 12.5 Running it again

It needs Docker (on Windows, Docker inside WSL works) and Python 3.10 or later:

```powershell
docker run -d -p 127.0.0.1:9996:9996 batfish/batfish
pip install pybatfish
python scripts/batfish_check.py
```

Batfish has no login, so `127.0.0.1` keeps it off the local network.

It takes about 2 minutes. If anything disagrees, the script prints each disagreement and exits with code 1.
