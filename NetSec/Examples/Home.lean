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
| 10, 11   | VPN clients: send, receive                       | `wg0`     |
| 12       | router, packet arrived on `wg0`                  |           |

A packet enters the router at 6, 7, 8 or 12, where `nat PREROUTING` (DNAT) sees the input
interface. It leaves through `filter FORWARD` to 1, 3, 5 or 11, which sees both interfaces, or
through `filter INPUT` to 9. Receiving locations are dead ends: no host or network re-sends a
packet it received. Whatever it sends afterwards (a reply, a relayed copy) is a new packet that
starts at 0, 2, 4 or 10 and needs its own theorem. This assumption removes paths: merged with
0, the internet could relay 2 → 7 → 1 → 6 → 5 through DNAT; merged with 4, the main LAN could
relay 0 → 6 → 5 → 8 → 9, and the NAS could relay a VPN client's 10 → 12 → 5 → 8 → 9.
ponytail: the split stands in for routing tables and for this dead-end assumption; a model of
hosts that forward packets would merge the locations.

The theorems are about `net.real`, where every hop may resolve the opaque condition (here
`-m limit`) differently. Interfaces are decided, so no theorem trusts source addresses.
-/

@[expose] public section

namespace NetSec.Home

/-- Locations 6, 7, 8 and 12. -/
def router (c : Fin 13) : Bool := (6 ≤ c.val && c.val ≤ 8) || c.val == 12

/-- The interface a location sits behind; the router's own services have none. -/
def side (c : Fin 13) : Option String :=
  if c.val ∈ [0, 1, 6] then some "wan0"
  else if c.val ∈ [2, 3, 7] then some "guest0"
  else if c.val ∈ [4, 5, 8] then some "lan0"
  else if c.val ∈ [10, 11, 12] then some "wg0"
  else none

def net : Net 13 where
  link a c := (a.val, c.val) ∈ [(0, 6), (2, 7), (4, 8), (10, 12)] ||
    (router a && c.val ∈ [1, 3, 5, 9, 11])
  filter c := if c.val = 9 then HomeConfig.input else if router c then [] else HomeConfig.forward
  policy c :=
    if c.val = 9 then HomeConfig.inputPolicy else if router c then .accept
    else HomeConfig.forwardPolicy
  dnat c := if router c then HomeConfig.dnat else []
  ifaces a c := if router a then ⟨side a, side c⟩ else ⟨side c, none⟩

/-- A guest packet stays in `[2, 7, 1, 3, 9, 11]` unless it takes hop 7 → 5. -/
theorem guest_region (a c : Fin 13) :
    a.val ∈ [2, 7, 1, 3, 9, 11] → net.link a c = true →
      c.val ∈ [2, 7, 1, 3, 9, 11] ∨ (a = 7 ∧ c = 5) := by
  revert a c; decide

/-- Guests cannot open connections into the main LAN, whatever addresses they write into the
packet (spoofed LAN addresses included), and also not by connecting to the router's public
address to be forwarded by DNAT. Through a relay host on the internet a guest reaches the
forwarded port like anyone else; that is the dead-end assumption in the module header. -/
theorem guest_lan_isolated : Isolated net.real (fun p => p.ct = .new) (fun _ => True) 2 5 := by
  refine net.isolated_of_upper (net.isolated_of_invariant _
    (fun c p => c.val ∈ [2, 7, 1, 3, 9, 11] ∧ p.ct = .new) (fun _ h => ⟨by decide, h⟩) ?_
    (fun _ ⟨h, _⟩ _ => absurd h (by decide)))
  rintro a c p q ⟨ha, hct⟩ hl hacc hq
  refine ⟨?_, (mem_dnatUpper_fields hq).2.2.trans hct⟩
  rcases guest_region a c ha hl with h | ⟨rfl, rfl⟩
  · exact h
  · simp [Net.upper, net, router, side, HomeConfig.forward, HomeConfig.forwardPolicy, evalApprox,
      Match.eval3, hct] at hacc

/-- An outside packet stays in `[0, 6, 1, 3, 5, 11]` unless it takes hop 6 → 9. -/
theorem wan_region (a c : Fin 13) :
    a.val ∈ [0, 6, 1, 3, 5, 11] → net.link a c = true →
      c.val ∈ [0, 6, 1, 3, 5, 11] ∨ (a = 6 ∧ c = 9) := by
  revert a c; decide

/-- The router's own TCP services (SSH, web admin) accept no new connection from the internet,
whatever source address it claims. -/
theorem wan_router_isolated :
    Isolated net.real (fun p => p.proto = 6#8 ∧ p.ct = .new) (fun _ => True) 0 9 := by
  refine net.isolated_of_upper (net.isolated_of_invariant _
    (fun c p => c.val ∈ [0, 6, 1, 3, 5, 11] ∧ p.proto = 6#8 ∧ p.ct = .new)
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
def leakyNet : Net 13 :=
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
opaque condition is. Fix: add `-i lan0` to line 23 (and a second rule for `-i guest0`). -/
theorem dns_open_to_wan (oracle : Nat → Packet → Bool) :
    eval oracle (net.policy 9) (net.filter 9) (net.ifaces 6 9) wanDns = .accept :=
  lower_sound _ _ _ _ (by decide) oracle

/-! ### VPN clients: does the VPN grant more than it should?

`wg0` carries the decrypted traffic of the WireGuard peers. The `VPN` chain (lines 37 to 39)
lets a VPN client use the NAS's web interface and file share (TCP 443 and 445) and the
internet. It may not open anything else in the main LAN, anything in the guest LAN, or any of
the router's TCP services. Only peers with a valid key can send on `wg0`; that is WireGuard's
job and is not modelled. The theorems below do not trust the source address a peer writes.
The model is IPv4 only: a tunnel that also carries IPv6 needs the same policy in `ip6tables`.
-/

/-- What a VPN client may open in the main LAN. -/
def nasFiles (q : Packet) : Prop :=
  q.dst = ipv4 192 168 1 10 ∧ q.proto = 6#8 ∧ (q.dport = 443#16 ∨ q.dport = 445#16)

/-- A VPN packet stays in `[10, 12, 1, 11]` unless it leaves 12 for the guest LAN, the main LAN
or the router's services. -/
theorem vpn_region (a c : Fin 13) :
    a.val ∈ [10, 12, 1, 11] → net.link a c = true →
      c.val ∈ [10, 12, 1, 11] ∨ (a = 12 ∧ (c = 3 ∨ c = 5 ∨ c = 9)) := by
  revert a c; decide

/-- The main LAN and the router's services send nothing on. -/
theorem dead_ends (c : Fin 13) : net.link 5 c = false ∧ net.link 9 c = false := by
  revert c; decide

/-- Where a new connection from a VPN client can be, and as what. -/
def vpnInv (c : Fin 13) (p : Packet) : Prop :=
  p.ct = .new ∧
    (c.val ∈ [10, 12, 1, 11] ∨ (c = 5 ∧ nasFiles p) ∨ (c = 9 ∧ p.proto ≠ 6#8))

open Cslib.Logic.Kleene in
/-- Every hop keeps `vpnInv`: the three ways out of the region are filtered as the `VPN` chain
and `INPUT` say. -/
theorem vpn_step (a c : Fin 13) (p q : Packet) (h : vpnInv a p) (hl : net.link a c = true)
    (hacc : net.upper.accepts a c p = true) (hq : q ∈ net.upper.rewrite a c p) :
    vpnInv c q := by
  obtain ⟨hct, ha | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · obtain ⟨-, hp', hct'⟩ := mem_dnatUpper_fields hq
    rcases vpn_region a c ha hl with h | ⟨rfl, rfl | rfl | rfl⟩
    · exact ⟨hct'.trans hct, .inl h⟩
    · simp [Net.upper, net, router, side, HomeConfig.forward, HomeConfig.forwardPolicy,
        evalApprox, Match.eval3, hct] at hacc
    · have hqp : q = p := by simpa [Net.upper, net, router, dnatUpper] using hq
      subst hqp
      refine ⟨hct, .inr (.inl ⟨rfl, ?_⟩)⟩
      -- `simp` turns the `⊓`, `⊔` of the rule's tests into `min`, `max`; fold them back into
      -- one `ofBool` so that the accepted case says which tests passed.
      have hmin (a b : Bool) : min (Value.ofBool a) (Value.ofBool b) = Value.ofBool (a && b) := by
        revert a b; decide
      have hmax (a b : Bool) : max (Value.ofBool a) (Value.ofBool b) = Value.ofBool (a || b) := by
        revert a b; decide
      simp [Net.upper, net, router, side, HomeConfig.forward, HomeConfig.forwardPolicy,
        evalApprox, Match.eval3, hct] at hacc
      simp only [hmin, hmax] at hacc
      clear hmin hmax
      split at hacc
      · rename_i h
        rw [← Value.ofBool_true, Value.ofBool_inj] at h
        simp [inPrefix, BitVec.ule_eq_decide_le] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        exact ⟨h1.symm, h2.symm,
          h3.imp (fun ⟨a, b⟩ => BitVec.le_antisymm b a)
            (fun ⟨a, b⟩ => BitVec.le_antisymm b a)⟩
      · rename_i h _ _
        exact absurd h (Value.ofBool_ne_unknown _)
      all_goals simp_all
    · refine ⟨hct'.trans hct, .inr (.inr ⟨rfl, fun h6 => ?_⟩)⟩
      simp [Net.upper, net, router, side, HomeConfig.input, HomeConfig.inputPolicy, evalApprox,
        Match.eval3, hct, hp' ▸ h6] at hacc
  · simp [(dead_ends c).1] at hl
  · simp [(dead_ends c).2] at hl

/-- The VPN grants what the `VPN` chain says and no more: every new connection from a VPN client
that arrives in the main LAN goes to the NAS's web interface or file share. -/
theorem vpn_lan_least_privilege :
    Isolated net.real (fun p => p.ct = .new) (fun q => ¬ nasFiles q) 10 5 :=
  net.isolated_of_upper (net.isolated_of_invariant _ vpnInv (fun _ h => ⟨h, .inl (by decide)⟩)
    vpn_step fun _ ⟨_, h⟩ hn => by
      rcases h with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact hn h
      · exact absurd h (by decide))

/-- VPN clients open no TCP connection to the router itself (SSH, web admin). -/
theorem vpn_router_isolated :
    Isolated net.real (fun p => p.ct = .new) (fun q => q.proto = 6#8) 10 9 :=
  net.isolated_of_upper (net.isolated_of_invariant _ vpnInv (fun _ h => ⟨h, .inl (by decide)⟩)
    vpn_step fun _ ⟨_, h⟩ h6 => by
      rcases h with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h h6)

/-- VPN clients open no connection into the guest LAN. -/
theorem vpn_guest_isolated :
    Isolated net.real (fun p => p.ct = .new) (fun _ => True) 10 3 :=
  net.isolated_of_upper (net.isolated_of_invariant _ vpnInv (fun _ h => ⟨h, .inl (by decide)⟩)
    vpn_step fun _ ⟨_, h⟩ _ => by
      rcases h with h | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide))

/-- A packet from the internet, the guests or the main LAN stays in
`[0, 2, 4, 6, 7, 8, 1, 3, 5, 9]` unless it leaves the router for the VPN clients. -/
theorem to_vpn_region (a c : Fin 13) :
    a.val ∈ [0, 2, 4, 6, 7, 8, 1, 3, 5, 9] → net.link a c = true →
      c.val ∈ [0, 2, 4, 6, 7, 8, 1, 3, 5, 9] ∨ ((a = 6 ∨ a = 7 ∨ a = 8) ∧ c = 11) := by
  revert a c; decide

/-- The other direction: nobody opens a connection to a VPN client, not the internet, not the
guests and not the main LAN. -/
theorem vpn_clients_isolated (src : Fin 13) (hs : src.val ∈ [0, 2, 4]) :
    Isolated net.real (fun p => p.ct = .new) (fun _ => True) src 11 := by
  refine net.isolated_of_upper (net.isolated_of_invariant _
    (fun c p => c.val ∈ [0, 2, 4, 6, 7, 8, 1, 3, 5, 9] ∧ p.ct = .new)
    (fun _ h => ⟨by revert hs; revert src; decide, h⟩) ?_
    (fun _ ⟨h, _⟩ _ => absurd h (by decide)))
  rintro a c p q ⟨ha, hct⟩ hl hacc hq
  refine ⟨?_, (mem_dnatUpper_fields hq).2.2.trans hct⟩
  rcases to_vpn_region a c ha hl with h | ⟨rfl | rfl | rfl, rfl⟩
  · exact h
  all_goals simp [Net.upper, net, router, side, HomeConfig.forward, HomeConfig.forwardPolicy,
    evalApprox, Match.eval3, hct] at hacc

/-- The VPN's links exist: 10 → 12 → guest LAN 3, main LAN 5 and router 9, and every other
router location → VPN clients 11. So the filters keep the packets out, not the topology. -/
example : net.link 10 12 = true ∧ net.link 12 3 = true ∧ net.link 12 5 = true ∧
    net.link 12 9 = true ∧ net.link 6 11 = true ∧ net.link 7 11 = true ∧ net.link 8 11 = true :=
  by decide

/-- A VPN client opening the NAS's file share. -/
def vpnToSmb : Packet := ⟨ipv4 10 8 0 2, ipv4 192 168 1 10, 6#8, 445#16, .new⟩

/-- The VPN works: the file share is reachable, so `vpn_lan_least_privilege` is not vacuous. -/
theorem vpn_reaches_nas : ∃ q, net.real.CanReach (10, vpnToSmb) (5, q) := by
  obtain ⟨q, h⟩ := net.reachK_sound (net.concrete fun _ _ => false) (k := 2) (a := 10) (b := 5)
    (p := vpnToSmb) (by decide)
  exact ⟨q, net.real_of_concrete h⟩

/-- A VPN client asking the router's DNS. -/
def vpnDns : Packet := ⟨ipv4 10 8 0 2, ipv4 10 8 0 1, 17#8, 53#16, .new⟩

/-- VPN clients can use the router's DNS, so `vpn_router_isolated` keeps out TCP only. -/
theorem vpn_reaches_dns : ∃ q, net.real.CanReach (10, vpnDns) (9, q) := by
  obtain ⟨q, h⟩ := net.reachK_sound (net.concrete fun _ _ => false) (k := 2) (a := 10) (b := 9)
    (p := vpnDns) (by decide)
  exact ⟨q, net.real_of_concrete h⟩

/-- The router after a line many WireGuard guides put in `PostUp`, inserted at the top:
`-I FORWARD -i wg0 -j ACCEPT`. -/
def leakyVpnNet : Net 13 :=
  { net with
    filter := fun c => if c.val = 9 ∨ router c then net.filter c
      else ⟨.iif "wg0", .accept⟩ :: HomeConfig.forward }

/-- A VPN client opening SSH on another LAN host; not `nasFiles`. -/
def vpnToSsh : Packet := ⟨ipv4 10 8 0 2, ipv4 192 168 1 20, 6#8, 22#16, .new⟩

/-- With that line the VPN client reaches every host in the main LAN, so the model tells the
two routers apart. -/
example : leakyVpnNet.reachK (leakyVpnNet.concrete fun _ _ => false) 2 10 vpnToSsh 5 = true ∧
    ¬ nasFiles vpnToSsh :=
  ⟨by decide, fun h => absurd h.1 (by decide)⟩

/-- The router after the two lines most WireGuard guides append in `PostUp`:
`-A FORWARD -i wg0 -j ACCEPT` and `-A FORWARD -o wg0 -j ACCEPT`. -/
def guideNet : Net 13 :=
  { net with
    filter := fun c => if c.val = 9 ∨ router c then net.filter c
      else HomeConfig.forward ++ [⟨.iif "wg0", .accept⟩, ⟨.oif "wg0", .accept⟩] }

/-- A main-LAN host opening SSH on a VPN client. -/
def lanToVpn : Packet := ⟨ipv4 192 168 1 5, ipv4 10 8 0 2, 6#8, 22#16, .new⟩

/-- The first appended line never takes effect, as the `VPN` chain already ends in `DROP`. The
second opens the VPN clients to the main LAN, which `vpn_clients_isolated` rules out. -/
example : guideNet.reachK (guideNet.concrete fun _ _ => false) 2 10 vpnToSsh 5 = false ∧
    guideNet.reachK (guideNet.concrete fun _ _ => false) 2 4 lanToVpn 11 = true := by
  decide

end NetSec.Home
