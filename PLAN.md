# NetSec implementation plan: packet filter semantics and network isolation proofs

This project builds the MVP described in section 07 of the research report, on top of CSLib. It has two goals:

1. Prove that the approximate firewall model is safe with respect to the real firewall (Part 1).
2. Use the approximate model to prove isolation properties of real network configurations (Part 2).

A Chinese version of this plan is in `PLAN.zh-TW.md`.

## Environment

- Lean `v4.37.0-rc1` and CSLib commit `7c65eec` (2026-11-23), both pinned in `lean-toolchain` and `lakefile.toml`.
- Build: run `lake build` in the `netsec` folder. The first time, run `lake exe cache get` to download the Mathlib cache.
- Read a firewall configuration: `lake env lean --run scripts/GenConfig.lean <rules file> <namespace> <output.lean>`. For example, `examples/home.rules` produces `NetSec/Examples/HomeConfig.lean`. Given only the rules file, it prints statistics and writes nothing.
- Test the reader on real rule sets: `lake env lean --run scripts/CheckRules.lean <rules file>...` reads many files at once. It lists why a file could not be read and which conditions most often became `opaque`.
- When upgrading CSLib, switch `lean-toolchain` to CSLib's version at the same time.

## Acceptance criteria for every milestone

- No file contains `sorry`.
- `#print axioms <theorem>` shows only `propext`, `Classical.choice` and `Quot.sound`. A theorem that uses `bv_decide` also shows `Lean.ofReduceBool`, which means trusting the Lean compiler; the theorem's doc string must say so.
- Every new definition comes with at least one `example ... := by decide` that checks it computes the expected result on a concrete packet.
- Every isolation theorem comes with a check that it does not hold vacuously: a concrete packet satisfies the precondition, and a path does exist between the source and the destination.
- `lakefile.toml` turns off `autoImplicit`, so a misspelled name in a theorem is an error instead of silently becoming an arbitrary variable.
- After a major change, rerun the two independent checkers: `lake env leanchecker <module>`, and `nanoda_bin` on the output of `leanexport` (see `README.md` for how).

## Part 1: packet filter semantics (`NetSec/PacketFilter.lean`)

Already in place: packets (including the connection-state field `ct`), the interfaces of each hop (`Ifaces`, for `-i` and `-o`), rules, first-match semantics (`eval`), three-valued semantics (`Match.eval3`), upper and lower approximations (`evalApprox`), DNAT (`Dnat`, `dnatEval`, `dnatUpper`), and the guest-network example.

| Milestone | Content | Approach | Size |
|---|---|---|---|
| 1.1 (done) | `Match.eval3_infoLE`: when the three-valued semantics gives a definite answer, it agrees with every oracle | Induction on `Match`. `not` uses CSLib's `Value.InfoLE.compl` and `Value.ofBool_not`; `and` uses `Value.InfoLE.inf` and `Value.ofBool_and` | Small |
| 1.2 (done) | `upper_sound`, `lower_sound`: the upper approximation accepts every packet that the real firewall accepts, and the lower approximation accepts only packets that the real firewall surely accepts | Induction on the rule list, by cases on the three values of `eval3`, using 1.1 | Small |
| 1.3 (done) | Exactness: when no rule has an `opaque` condition, the upper approximation, the lower approximation and the real semantics are the same | First define `Match.isKnown`, and prove that when it holds, `eval3` equals `Value.ofBool (eval ..)`. Induction on the rules then gives `evalApprox_of_isKnown` | Small |
| 1.4 (done) | Shadowed-rule detection: find the rules that can never take effect, and prove that deleting them does not change the result | Treat sets of packets as boxes, use three-valued logic to decide what a rule does on a box, and keep cutting until every piece has an answer (`covers`). Prove that when `covers` answers `true`, deleting the rule does not change `eval` (`eval_erase_of_covers`). Then extend this to the flags for a whole rule list (`eval_unflagged_shadowed`). Batfish's `filterLineReachability` does the same job | Medium |
| 1.5 (done) | Read a subset of `iptables-save` into a `List Rule` | `NetSec/Iptables.lean` reads the INPUT and FORWARD chains of `filter` and PREROUTING of `nat`. User chains are expanded in place (for both `-j` and `-g`), and `RETURN` becomes a precondition on the rules after it. `scripts/GenConfig.lean` prints the result as Lean source, with the source line number and the original text above each rule. The theorems depend only on this generated file, so the parser is outside the trusted base, but the generated file has to be compared with the original rules by hand. `-i` and `-o` become interface matches (2.6). Conditions that the reader does not understand (interface prefixes such as `eth+`, `--sport`, other module options) become `opaque`. Syntax that would change the result but cannot be modelled (unknown targets, DNAT ranges, non-contiguous netmasks) is always rejected with its line number, never silently dropped. Other built-in chains and tables (such as MASQUERADE in `nat POSTROUTING`, and `mangle`) are listed in the generated file's "not modelled" list. Real rule sets: Diekmann's public `net-network` collection has 63 IPv4 rule sets, and all 59 clean ones are read. The other 4 contain pasted text or anonymisation placeholders, and each is rejected at the line that is wrong. Along the way, support was added for `-g`, old-style netmasks, reversed port ranges (read as empty ranges, as the kernel does), `igmp` and `ipv6`. The results are in `README.md` section 6.6. This only shows that the files can be read; whether the reader gets the meaning right is left to the comparison in 2.5 | Medium |

## Part 2: network reachability and isolation (`NetSec/Topology.lean`)

Already in place:

- the network structure (`Net`, with a DNAT table at each location and the interfaces of each hop);
- the semantics as a CSLib `LTS` (`Net.lts`, where a `Semantics` decides what each hop `a → c` accepts and how it rewrites);
- the real and the upper semantics;
- the definition of isolation (`Isolated`);
- an executable bounded search (`Net.reachK`);
- `isolated_of_invariant`, which proves isolation from an invariant on locations and packets;
- two examples: a toy network with four nodes (`Topology.lean`), and a home router read from `iptables-save` (`Examples/Home.lean`, 13 locations).

Routing is not modelled: a packet may take any link that the filters allow. This only adds paths, so the isolation theorems still hold, but a path that the search finds may not exist in the real network. Instead of a routing table, the home router example splits every subnet into a "sending" location and a "receiving" location. The price is assuming that a receiving location is an end point: a host that receives a packet does not forward it unchanged. This assumption rules out some paths, such as relaying through a host on the internet and coming back in through a port forward; see `README.md` section 7 for details.

| Milestone | Content | Approach | Size |
|---|---|---|---|
| 2.1 (done) | `canReach_of_tr`, `isolated_of_upper`: isolation proved on the upper approximation also holds in the real network `Net.real`. In `Net.real`, every hop decides for itself whether each opaque condition holds. This covers conditions such as time and rate limits, which may differ from hop to hop | Induction on CSLib's `LTS.MTr` gives monotonicity; then apply `upper_sound` from 1.2 | Small |
| 2.2 (done) | `reachK_sound`, `reachK_complete`: every path that the executable search finds is real, and when packets are not rewritten, `n` steps find every path | Soundness is by induction on `k`. Completeness is the hardest part of Part 2: first prove that a shortest path never visits the same location twice, then get the bound on the number of steps from the pigeonhole principle (Mathlib's `Fintype.exists_ne_map_eq_of_card_lt`) | Medium to large |
| 2.3 (done) | The three scenarios in the report: can the guest network reach the NAS, can the outside reach the admin interface, and does the VPN give more access than it should | Use `isolated_of_invariant`. Mark out the locations that a packet may reach (a "region"), prove that the packet stays in the region after every hop and every rewrite, and check that the destination is outside the region. This needs no search and no `bv_decide`. A `decide` checks that the region is closed under the links. For the hop that leaves the region, the proof shows that the filter drops the packet, or lets through only allowed packets. `Examples/Home.lean` reads its configuration from `examples/home.rules` and proves five things. (1) New connections from guests never reach the main LAN (`guest_lan_isolated`), port forwards included and whatever source address the guest uses. (2) New TCP connections from outside never reach the router itself (`wan_router_isolated`), also whatever the source address. (3) The port forward does reach the NAS (`port_forward_reaches`). (4) A finding: the router serves DNS to the whole internet (`dns_open_to_wan`). It is proved with the lower approximation, so it holds however the opaque conditions turn out. (5) The VPN gives no extra access. A new connection from a VPN user that reaches the main LAN always goes to port 443 or 445 on the NAS (`vpn_lan_least_privilege`). VPN users cannot reach the router's TCP services or the guest network (`vpn_router_isolated`, `vpn_guest_isolated`). In the other direction, the internet, guests and the main LAN cannot open new connections to VPN users (`vpn_clients_isolated`). The VPN's exit hop lets only certain packets through, so besides the region, the invariant also records what the packets that reach the main LAN look like. The three VPN theorems share this invariant (`vpnInv`). `reachK` with `bv_decide` is the fallback for when several paths go through different filters and no simple invariant can be found | Medium |
| 2.4 (done) | DNAT and port forwarding | A rewrite now returns a list of possible results. The real semantics has exactly one; when a condition is unknown, the upper approximation keeps the packet both before and after the rewrite. `dnat_upper_sound` proves that the upper approximation contains the real result, so `isolated_of_upper` still holds with DNAT. Isolation is proved with `isolated_of_invariant`, which needs no bound on the number of steps. Not done yet: completeness of `reachK` with rewriting (`reachK_complete` only covers the case without rewriting) | Large |
| 2.5 (done, reduced scope) | Comparison with Batfish | The plan was to give Batfish the same rules. In practice Batfish 2026.08.27 cannot read them: it drops every rule with `-m`, skips jumps and `RETURN`, and attaches the `filter` table to no interface (`README.md` section 12.1). So the semantics are compared instead. `scripts/Batfish.lean` translates `HomeConfig` into a Juniper SRX configuration: one zone per interface, FORWARD becomes security policies between zones, INPUT becomes an input filter on each interface, and DNAT becomes destination NAT. `scripts/batfish_check.py` compares 288 flows one by one. It then uses Batfish's search over all packets to check the six isolation theorems. Everything agrees. The reader still has no independent tool to compare with, because both sides use the same parse result | Medium |
| 2.6 (done) | Interface modelling (`-i`, `-o`) | `Net.ifaces a c` labels each hop `a → c` with its input and output interfaces, and `Match.iif` and `Match.oif` are checked hop by hop. What a `Semantics` accepts, and how it rewrites, therefore depends on the hop rather than on the location. The parser turns `-i x` and `-o x` into interface matches and reads `-i +` as any interface. Prefixes such as `eth+` are still `opaque` (upgrade path: Diekmann's interface algebra). The home example now writes its rules with `-i lo`, `-i lan0` and `! -i guest0`, so the isolation theorems no longer assume that source addresses can be trusted. `ifaces` has no default value, and DNAT looks only at the input interface | Medium |

## Order

The quickest route to the first isolation theorem about a real configuration is 1.1 → 1.2 → 2.1 → 2.2 → 2.3. After that route, 1.3, 1.4, 1.5, 2.4 and 2.5 can be done in any order; they do not depend on each other.

Progress: 1.1, 1.2, 1.3, 1.4, 1.5, 2.1, 2.2, 2.3, 2.4, 2.5 and 2.6 are done. No theorem uses `sorry`, and `#print axioms` shows only the three standard axioms. What remains is completeness of `reachK` with DNAT.

## Deliberately left out of both parts

- Connection tracking (conntrack): the connection state is a packet field, `ct`, as in Diekmann's work. The theorems are therefore about whether a new connection (`ct = .new`) can be opened. The connection table itself is not modelled. Modelling it exactly would put the table into the LTS state, which is left for after Part 3. DNAT applies its rules to every packet afresh: neither the reply direction nor the translations that the connection table remembers are modelled. This only matters for packets that are not NEW.
- SNAT, MASQUERADE, `mangle` and `raw`: not modelled. The parser lists in the generated file how many rules it skipped.
- Routing: not modelled; see the start of Part 2.
- Hyperproperties such as information flow (for example, whether a guest can tell if the NAS is online): these compare two runs, which `CanReach` cannot express. They are a separate topic.

## Contributing back to CSLib

After 1.2 and 2.1 are done, a new networking directory can be proposed in the CSLib channel on the Lean Zulip. The files already use CSLib's module style, and their dependencies are compatible with Apache 2.0, so moving them is cheap. Do not bring in GPL-licensed packages (such as `lean-relational-algebra`); otherwise the code cannot be merged into CSLib.
