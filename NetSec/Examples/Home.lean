module

public import NetSec.Topology
public import NetSec.Examples.HomeConfig

/-!
# Worked example: a home router read from `iptables-save` (milestones 1.5, 2.3, 2.4, 2.6)

`HomeConfig` is generated from `examples/home.rules`. Every network gets one location that sends
and one that receives, and the router gets one location per interface plus one for itself:

| location | what                                             | interface |
|----------|--------------------------------------------------|-----------|
| 0, 1     | internet: sends, receives                        | `wan0`    |
| 2, 3     | guest LAN: sends, receives                       | `guest0`  |
| 4, 5     | main LAN: sends, receives                        | `lan0`    |
| 6, 7, 8  | router, packet arrived on `wan0`/`guest0`/`lan0` |           |
| 9        | the router's own services                        |           |

A packet enters the router at 6, 7 or 8, where `nat PREROUTING` (DNAT) sees the input interface.
It leaves through `filter FORWARD` to 1, 3 or 5, which sees both interfaces, or through
`filter INPUT` to 9. Receiving locations are dead ends: no host or network re-sends a packet it
received. Whatever it sends afterwards (a reply, a relayed copy) is a new packet that starts at
0, 2 or 4 and needs its own theorem. This assumption removes paths: merged with 0, the internet
could relay 2 → 7 → 1 → 6 → 5 through DNAT; merged with 4, the main LAN could relay
0 → 6 → 5 → 8 → 9.
ponytail: the split stands in for routing tables and for this dead-end assumption; a model of
hosts that forward packets would merge the locations.

The theorems are about `net.real`, where every hop may resolve the opaque condition (here
`-m limit`) differently. Interfaces are decided, so no theorem trusts source addresses.
-/

@[expose] public section

namespace NetSec.Home

/-- Locations 6, 7 and 8. -/
def router (c : Fin 10) : Bool := 6 ≤ c.val && c.val ≤ 8

/-- The interface a location sits behind; the router's own services have none. -/
def side (c : Fin 10) : Option String :=
  if c.val ∈ [0, 1, 6] then some "wan0"
  else if c.val ∈ [2, 3, 7] then some "guest0"
  else if c.val ∈ [4, 5, 8] then some "lan0"
  else none

def net : Net 10 where
  link a c := (a.val, c.val) ∈ [(0, 6), (2, 7), (4, 8)] || (router a && c.val ∈ [1, 3, 5, 9])
  filter c := if c.val = 9 then HomeConfig.input else if router c then [] else HomeConfig.forward
  policy c :=
    if c.val = 9 then HomeConfig.inputPolicy else if router c then .accept
    else HomeConfig.forwardPolicy
  dnat c := if router c then HomeConfig.dnat else []
  ifaces a c := if router a then ⟨side a, side c⟩ else ⟨side c, none⟩

/-- A guest packet stays in `[2, 7, 1, 3, 9]` unless it takes hop 7 → 5. -/
theorem guest_region (a c : Fin 10) :
    a.val ∈ [2, 7, 1, 3, 9] → net.link a c = true → c.val ∈ [2, 7, 1, 3, 9] ∨ (a = 7 ∧ c = 5) := by
  revert a c; decide

/-- Guests cannot open connections into the main LAN, whatever addresses they write into the
packet (spoofed LAN addresses included), and also not by connecting to the router's public
address to be forwarded by DNAT. Through a relay host on the internet a guest reaches the
forwarded port like anyone else; that is the dead-end assumption in the module header. -/
theorem guest_lan_isolated : Isolated net.real (fun p => p.ct = .new) (fun _ => True) 2 5 := by
  refine net.isolated_of_upper (net.isolated_of_invariant _
    (fun c p => c.val ∈ [2, 7, 1, 3, 9] ∧ p.ct = .new) (fun _ h => ⟨by decide, h⟩) ?_
    (fun _ ⟨h, _⟩ _ => absurd h (by decide)))
  rintro a c p q ⟨ha, hct⟩ hl hacc hq
  refine ⟨?_, (mem_dnatUpper_fields hq).2.2.trans hct⟩
  rcases guest_region a c ha hl with h | ⟨rfl, rfl⟩
  · exact h
  · simp [Net.upper, net, router, side, HomeConfig.forward, HomeConfig.forwardPolicy, evalApprox,
      Match.eval3, hct] at hacc

/-- An outside packet stays in `[0, 6, 1, 3, 5]` unless it takes hop 6 → 9. -/
theorem wan_region (a c : Fin 10) :
    a.val ∈ [0, 6, 1, 3, 5] → net.link a c = true → c.val ∈ [0, 6, 1, 3, 5] ∨ (a = 6 ∧ c = 9) := by
  revert a c; decide

/-- The router's own TCP services (SSH, web admin) accept no new connection from the internet,
whatever source address it claims. -/
theorem wan_router_isolated :
    Isolated net.real (fun p => p.proto = 6#8 ∧ p.ct = .new) (fun _ => True) 0 9 := by
  refine net.isolated_of_upper (net.isolated_of_invariant _
    (fun c p => c.val ∈ [0, 6, 1, 3, 5] ∧ p.proto = 6#8 ∧ p.ct = .new)
    (fun _ h => ⟨by decide, h⟩) ?_ (fun _ ⟨h, _⟩ _ => absurd h (by decide)))
  rintro a c p q ⟨ha, hp, hct⟩ hl hacc hq
  obtain ⟨-, hp', hct'⟩ := mem_dnatUpper_fields hq
  refine ⟨?_, hp'.trans hp, hct'.trans hct⟩
  rcases wan_region a c ha hl with h | ⟨rfl, rfl⟩
  · exact h
  · simp [Net.upper, net, router, side, HomeConfig.input, HomeConfig.inputPolicy, evalApprox,
      Match.eval3, hp, hct] at hacc

/-! ### The theorems are not vacuous -/

/-- The links exist (guest LAN 2 → 7 → main LAN 5, internet 0 → 6 → router 9), so the filters,
not the topology, keep the packets out. -/
example : net.link 2 7 = true ∧ net.link 7 5 = true ∧ net.link 0 6 = true ∧ net.link 6 9 = true :=
  by decide

/-- The router after a common mistake, `-I FORWARD -o lan0 -j ACCEPT`. -/
def leakyNet : Net 10 :=
  { net with
    filter := fun c => if c.val = 5 then ⟨.oif "lan0", .accept⟩ :: HomeConfig.forward
      else net.filter c }

/-- With that rule a guest does reach the NAS, so the model tells the two routers apart. -/
example : leakyNet.reachK (leakyNet.concrete fun _ _ => false) 2 2 guestToNas 5 = true := by
  decide

/-- A guest browsing the web. -/
def guestToWeb : Packet := ⟨ipv4 192 168 50 5, ipv4 93 184 216 34, 6#8, 443#16, .new⟩

/-- Guests do reach the internet. -/
theorem guest_reaches_internet : ∃ q, net.real.CanReach (2, guestToWeb) (1, q) := by
  obtain ⟨q, h⟩ := net.reachK_sound (net.concrete fun _ _ => false) (k := 2) (a := 2) (b := 1)
    (p := guestToWeb) (by decide)
  exact ⟨q, net.real_of_concrete h⟩

/-- A new HTTPS connection from the internet to the router's public address; it satisfies the
premise of `wan_router_isolated`. -/
def wanHttps : Packet := ⟨ipv4 203 0 113 7, ipv4 198 51 100 1, 6#8, 443#16, .new⟩

/-- The port forward works: the connection reaches the NAS in the main LAN. -/
theorem port_forward_reaches : ∃ q, net.real.CanReach (0, wanHttps) (5, q) := by
  obtain ⟨q, h⟩ := net.reachK_sound (net.concrete fun _ _ => false) (k := 2) (a := 0) (b := 5)
    (p := wanHttps) (by decide)
  exact ⟨q, net.real_of_concrete h⟩

/-- A DNS query from the internet to the router. -/
def wanDns : Packet := ⟨ipv4 203 0 113 7, ipv4 198 51 100 1, 17#8, 53#16, .new⟩

/-- Finding: the router answers DNS from the whole internet (an open resolver), whatever the
opaque condition is. Fix: add `-i lan0` to line 21 (and a second rule for `-i guest0`). -/
theorem dns_open_to_wan (oracle : Nat → Packet → Bool) :
    eval oracle (net.policy 9) (net.filter 9) (net.ifaces 6 9) wanDns = .accept :=
  lower_sound _ _ _ _ (by decide) oracle

end NetSec.Home
