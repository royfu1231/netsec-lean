# NetSec implementation plan: packet filter semantics and network isolation proofs

A Chinese version of this plan is in `PLAN.zh-TW.md`.

## Where this project comes from

This project builds the minimum viable project (MVP) that a research report proposes:

- **Report:** *From Lean to Formal Verification in Information Security: Integrating Mathematical Proof, System Security and AI-Assisted Verification* (original Chinese title: 從 Lean 到資訊安全形式化驗證：數學證明、系統安全與 AI 輔助驗證的整合方向). Technical research report, dated 2026-11-24, written in Chinese.
- **Section:** 07, "Technical limitations and starting points for research", subsection "Suggested research direction: formal verification of network security".
- The report is not included in this repository.

That section proposes firewall and VPN isolation as the first project, because the rules and the packet fields are finite, so the questions are decidable. The three scenarios that milestone 2.3 proves come from that section, and so does the comparison with Batfish in milestone 2.5.

## Goals

The project builds on CSLib and has two goals:

1. Prove that the approximate firewall model is safe with respect to the real firewall (Part 1).
2. Use the approximate model to prove isolation properties of real network configurations (Part 2).

## Environment

- Lean `v4.37.0-rc1` and CSLib commit `7c65eec` (2026-11-23). Both are pinned in `lean-toolchain` and `lakefile.toml`.
- Build: run `lake build` in the project folder. The first time, run `lake exe cache get` before it to download the Mathlib cache.
- Read a firewall configuration: `lake env lean --run scripts/GenConfig.lean <rules file> <namespace> <output.lean>`. For example, `examples/home.rules` produces `NetSec/Examples/HomeConfig.lean`. With only the rules file as an argument, it prints statistics and writes nothing.
- Test the reader on real rule sets: `lake env lean --run scripts/CheckRules.lean <rules file>...` reads many files at once. It gives the reason for every file that cannot be read, and it lists the conditions that most often became `opaque` and the shadowed rules that it finds.
- When you upgrade CSLib, also switch `lean-toolchain` to the Lean version that CSLib uses.

## Acceptance criteria for every milestone

- No file contains `sorry`.
- `#print axioms <theorem>` shows only `propext`, `Classical.choice` and `Quot.sound`. A theorem that uses `bv_decide` also shows `Lean.ofReduceBool`, which means trusting the Lean compiler. The doc string of such a theorem must say so.
- Every new definition comes with at least one `example ... := by decide`. The example checks that the definition computes the expected result on a concrete packet.
- Every isolation theorem comes with a check that it does not hold vacuously: a concrete packet satisfies the precondition, and a path does exist between the source and the destination.
- `lakefile.toml` turns off `autoImplicit`. A misspelled name in a theorem is then an error, instead of silently becoming an arbitrary variable.
- After a major change, rerun the two independent checkers: `lake env leanchecker <module>`, and `nanoda_bin` on the output of `leanexport`. `README.md` explains how.

## Part 1: packet filter semantics (`NetSec/PacketFilter.lean`)

Already in place:

- packets, including the connection-state field `ct`;
- the interfaces of each hop (`Ifaces`, for `-i` and `-o`);
- rules and first-match semantics (`eval`);
- three-valued semantics (`Match.eval3`);
- upper and lower approximations (`evalApprox`);
- DNAT (`Dnat`, `dnatEval`, `dnatUpper`);
- the guest-network example.

### 1.1 Definite answers agree with every oracle (done, small)

**Goal:** `Match.eval3_infoLE`. When the three-valued semantics gives a definite answer, every oracle gives the same answer.

**Approach:** induction on `Match`. The `not` case uses CSLib's `Value.InfoLE.compl` and `Value.ofBool_not`; the `and` case uses `Value.InfoLE.inf` and `Value.ofBool_and`.

### 1.2 Soundness of the approximations (done, small)

**Goal:** `upper_sound` and `lower_sound`. The upper approximation accepts every packet that the real firewall accepts. The lower approximation accepts only packets that the real firewall surely accepts.

**Approach:** induction on the rule list, with one case for each of the three values of `eval3`, using 1.1.

### 1.3 Exactness without `opaque` conditions (done, small)

**Goal:** when no rule has an `opaque` condition, the upper approximation, the lower approximation and the real semantics give the same result.

**Approach:** first define `Match.isKnown`, and prove that when it holds, `eval3` equals `Value.ofBool (eval ..)`. Induction on the rules then gives `evalApprox_of_isKnown`.

### 1.4 Shadowed-rule detection (done, medium)

**Goal:** find the rules that can never take effect, and prove that deleting them does not change the result. Batfish's `filterLineReachability` does the same job.

**Approach:**

- Treat a set of packets as a box, and use three-valued logic to decide what a rule does on the box. Keep cutting the box until every piece has an answer (`covers`).
- Prove that when `covers` answers `true`, deleting the rule does not change `eval` (`eval_erase_of_covers`).
- Extend this to the flags for a whole rule list (`eval_unflagged_shadowed`).

### 1.5 Reading `iptables-save` (done, medium)

**Goal:** read a subset of `iptables-save` into a `List Rule`.

**Approach:**

- `NetSec/Iptables.lean` reads the INPUT and FORWARD chains of the `filter` table and the PREROUTING chain of the `nat` table.
- User chains are expanded in place, for both `-j` and `-g`. A `RETURN` becomes a precondition on the rules after it.
- `scripts/GenConfig.lean` prints the result as Lean source. Above each rule it writes the source line number and the original text.
- The theorems depend only on this generated file, so the parser is outside the trusted base. The price is that someone has to compare the generated file with the original rules by hand.
- `-i` and `-o` become interface matches (2.6).
- Conditions that the reader does not support become `opaque`: interface prefixes such as `eth+`, `--sport`, and other module options.
- Syntax that would change the result but cannot be modelled is always rejected with its line number, never silently dropped. Examples are unknown targets, DNAT ranges and non-contiguous netmasks.
- Other built-in chains and tables, such as MASQUERADE in `nat POSTROUTING` and the `mangle` table, are listed in the generated file under "not modelled".

**Real rule sets:** Diekmann's public `net-network` collection has 63 IPv4 rule sets. The reader reads all 59 clean ones. The other 4 contain pasted text or anonymisation placeholders, and the reader rejects each of them at the line that is wrong. Along the way, support was added for `-g`, old-style netmasks, reversed port ranges (read as empty ranges, as the kernel does), and the protocols `igmp` and `ipv6`. The results are in `README.md` section 6.6.

This only shows that the files can be read. Whether the reader gets the meaning right was left to the comparison in 2.5, which in the end could not check the reader either.

## Part 2: network reachability and isolation (`NetSec/Topology.lean`)

Already in place:

- the network structure (`Net`, with a DNAT table at each location and the interfaces of each hop);
- the semantics as a CSLib `LTS` (`Net.lts`), where a `Semantics` decides what each hop `a → c` accepts and how it rewrites;
- the real and the upper semantics;
- the definition of isolation (`Isolated`);
- an executable bounded search (`Net.reachK`);
- `isolated_of_invariant`, which proves isolation from an invariant on locations and packets;
- two examples: a toy network with four nodes (`Topology.lean`), and a home router read from `iptables-save` (`Examples/Home.lean`, 13 locations).

Routing is not modelled: a packet may take any link that the filters allow. This only adds paths, so the isolation theorems still hold. But a path that the search finds may not exist in the real network.

Instead of a routing table, the home router example splits every subnet into a "sending" location and a "receiving" location. The price is an assumption: a receiving location is an end point, so a host that receives a packet does not forward it unchanged. This assumption rules out some paths, such as relaying through a host on the internet and coming back in through a port forward. See `README.md` section 7 for details.

### 2.1 Isolation carries over to the real network (done, small)

**Goal:** `canReach_of_tr` and `isolated_of_upper`. Isolation proved on the upper approximation also holds in the real network `Net.real`. In `Net.real`, the same opaque condition may be true at one hop and false at another. This covers conditions such as time and rate limits, which may differ from hop to hop.

**Approach:** induction on CSLib's `LTS.MTr` gives monotonicity; then apply `upper_sound` from 1.2.

### 2.2 Executable search (done, medium to large)

**Goal:** `reachK_sound` and `reachK_complete`. Every path that the executable search finds is real. When packets are not rewritten, `n` steps find every path.

**Approach:** soundness is by induction on `k`. Completeness is the hardest part of Part 2. First prove that a shortest path never visits the same location twice. Then the bound on the number of steps follows from the pigeonhole principle (Mathlib's `Fintype.exists_ne_map_eq_of_card_lt`).

### 2.3 The three scenarios of the report (done, medium)

**Goal:** the three scenarios in section 07 of the report. Can the guest network reach the NAS? Can the outside reach the admin interface? Does the VPN give more access than it should?

**Approach:** use `isolated_of_invariant`.

- Mark out the locations that a packet may reach (a "region").
- Prove that the packet stays in the region after every hop and every rewrite, and check that the destination is outside the region. This needs no search and no `bv_decide`.
- A `decide` checks that the region is closed under the links. For the hop that leaves the region, the proof shows that the filter drops the packet, or lets through only allowed packets.
- `reachK` with `bv_decide` is the fallback for cases where several paths go through different filters and no simple invariant can be found.

**Results:** `Examples/Home.lean` reads its configuration from `examples/home.rules` and proves five things:

1. New connections from guests never reach the main LAN (`guest_lan_isolated`). This includes port forwards, and it holds whatever source address the guest uses.
2. New TCP connections from outside never reach the router itself (`wan_router_isolated`), also whatever the source address.
3. The port forward does reach the NAS (`port_forward_reaches`).
4. A finding: the router serves DNS to the whole internet (`dns_open_to_wan`). It is proved with the lower approximation, so it holds however the opaque conditions turn out.
5. The VPN gives no extra access. When a new connection from a VPN user reaches the main LAN, it always goes to port 443 or 445 on the NAS (`vpn_lan_least_privilege`). VPN users cannot reach the router's TCP services or the guest network (`vpn_router_isolated`, `vpn_guest_isolated`). In the other direction, the internet, guests and the main LAN cannot open new connections to VPN users (`vpn_clients_isolated`).

The VPN's exit hop lets only certain packets through. So besides the region, the invariant also records what the packets that reach the main LAN look like. The three VPN theorems share this invariant (`vpnInv`).

### 2.4 DNAT and port forwarding (done, large)

**Approach:**

- A rewrite now returns a list of possible results. The real semantics has exactly one result. When a condition is unknown, the upper approximation keeps the packet both before and after the rewrite.
- `dnat_upper_sound` proves that the upper approximation contains the real result, so `isolated_of_upper` still holds with DNAT.
- Isolation is proved with `isolated_of_invariant`, which needs no bound on the number of steps.

**Not done yet:** completeness of `reachK` with rewriting. `reachK_complete` only covers the case without rewriting.

### 2.5 Comparison with Batfish (done with reduced scope, medium)

**The plan:** give Batfish the same rules.

**What happened:** Batfish 2026.08.27 cannot read them. It drops every rule with `-m`, skips jumps and `RETURN`, and attaches the `filter` table to no interface (`README.md` section 12.1).

**What was done instead:** the semantics are compared.

- `scripts/Batfish.lean` translates `HomeConfig` into a Juniper SRX configuration:
  - one zone per interface;
  - FORWARD becomes security policies between zones;
  - INPUT becomes an input filter on each interface;
  - DNAT becomes destination NAT.
- `scripts/batfish_check.py` compares 288 flows one by one. It then uses Batfish's search over all packets to check the six isolation theorems.
- Everything agrees.

**Limit:** the reader still has no independent tool to compare with, because both sides use the same parse result.

### 2.6 Interface modelling: `-i` and `-o` (done, medium)

**Approach:**

- `Net.ifaces a c` labels each hop `a → c` with its input and output interfaces, and `Match.iif` and `Match.oif` are checked hop by hop. So what a `Semantics` accepts, and how it rewrites, depends on the hop rather than on the location.
- The parser turns `-i x` and `-o x` into interface matches, and reads `-i +` as any interface. Prefixes such as `eth+` are still `opaque`. The upgrade path is Diekmann's interface algebra.
- The home example now writes its rules with `-i lo`, `-i lan0` and `! -i guest0`. So the isolation theorems no longer assume that source addresses can be trusted.
- `ifaces` has no default value, and DNAT uses only the input interface.

## Order

The quickest route to the first isolation theorem about a real configuration is 1.1 → 1.2 → 2.1 → 2.2 → 2.3. After that route, 1.3, 1.4, 1.5, 2.4 and 2.5 can be done in any order, because they do not depend on each other.

Progress: 1.1, 1.2, 1.3, 1.4, 1.5, 2.1, 2.2, 2.3, 2.4, 2.5 and 2.6 are done. No theorem uses `sorry`, and `#print axioms` shows only the three standard axioms. What remains is completeness of `reachK` with DNAT.

## Deliberately left out of both parts

- **Connection tracking (conntrack):** as in Diekmann's work, the connection state is a packet field, `ct`. The theorems are therefore about whether a new connection (`ct = .new`) can be opened. The connection table itself is not modelled. Modelling it exactly would put the table into the LTS state, which is left for a later stage. DNAT applies its rules to every packet afresh: neither the reply direction nor the translations that the connection table remembers are modelled. This only matters for packets that are not NEW.
- **SNAT, MASQUERADE, `mangle` and `raw`:** not modelled. The parser writes into the generated file how many rules it skipped.
- **Routing:** not modelled; see the start of Part 2.
- **Hyperproperties such as information flow** (for example, whether a guest can tell if the NAS is online): these compare two runs, which `CanReach` cannot express. They are a separate topic.

## Contributing back to CSLib

Now that 1.2 and 2.1 are done, a new networking directory can be proposed in the CSLib channel on the Lean Zulip. The files already use CSLib's module style, and their dependencies are compatible with Apache 2.0, so moving them is cheap. Do not bring in GPL-licensed packages (such as `lean-relational-algebra`); otherwise the code cannot be merged into CSLib.
