module

public import Cslib.Foundations.Semantics.LTS.Basic
public import NetSec.PacketFilter

/-!
# Network reachability and isolation (Step 2)

A network has `n` locations. A packet hops from `a` to `b` when a link exists and the filter
guarding `b` accepts it; `b`'s DNAT table then rewrites it. Both see the interfaces of the hop,
`net.ifaces a b` (milestone 2.6), so `-i` and `-o` are decided, not opaque. The semantics is a
CSLib `LTS` over `(location, packet)` states, so isolation is `¬ CanReach` and can be proved with
`LTS.MTrInv`.

`Net.lts` is parametrised by a `Semantics` (acceptance test plus possible rewrites), which lets
the same network be read with the concrete semantics of one oracle or with the upper
approximation of Step 1. `Net.real` lets every hop pick its own oracle, which is what time,
rate limits and other untracked state amount to; the main theorems are about it.
ponytail: routing is not modelled; a packet may take any link its filters allow. That only adds
paths, so isolation proofs stay sound, but a found path may not exist in the real network.
See `PLAN.md`, milestones 2.x.
-/

@[expose] public section

namespace NetSec

universe u v

variable {n : Nat}

structure Net (n : Nat) where
  link : Fin n → Fin n → Bool
  filter : Fin n → List Rule
  policy : Fin n → Action
  /-- DNAT applied to packets arriving at each location (`nat PREROUTING`). It sees only the
  input interface, as PREROUTING has no output interface yet. A hop applies `c`'s filter before
  `c`'s DNAT, the reverse of Linux, so give DNAT only to locations whose filter accepts everything
  (`Examples/Home.lean` does). -/
  dnat : Fin n → List Dnat := fun _ => []
  /-- The interfaces hop `a → c` crosses, as `c`'s filter and DNAT table see them. No default:
  a forgotten `ifaces` would decide every `-i` and `-o` test as if no interface existed. -/
  ifaces : Fin n → Fin n → Ifaces

/-- How hops treat packets: whether hop `a → c` accepts one, and what it may be rewritten to. -/
structure Semantics (n : Nat) where
  accepts : Fin n → Fin n → Packet → Bool
  rewrite : Fin n → Fin n → Packet → List Packet

/-- Network semantics. The label is the hop taken. -/
def Net.lts (net : Net n) (sem : Semantics n) :
    Cslib.LTS (Fin n × Packet) (Fin n × Fin n) where
  Tr s μ s' := μ = (s.1, s'.1) ∧ net.link s.1 s'.1 = true ∧ sem.accepts s.1 s'.1 s.2 = true ∧
    s'.2 ∈ sem.rewrite s.1 s'.1 s.2

/-- The real network, with `oracle` deciding opaque conditions. -/
def Net.concrete (net : Net n) (oracle : Nat → Packet → Bool) : Semantics n where
  accepts a c p := eval oracle (net.policy c) (net.filter c) (net.ifaces a c) p == .accept
  rewrite a c p := [dnatEval oracle (net.dnat c) { net.ifaces a c with oif := none } p]

/-- The upper approximation; independent of any oracle. -/
def Net.upper (net : Net n) : Semantics n where
  accepts a c p := evalApprox .upper (net.policy c) (net.filter c) (net.ifaces a c) p == .accept
  rewrite a c p := dnatUpper (net.dnat c) { net.ifaces a c with oif := none } p

/-- The real network as far as the model can tell: every hop may resolve the opaque conditions
differently, as time, rate limits and other untracked state do. -/
def Net.real (net : Net n) : Cslib.LTS (Fin n × Packet) (Fin n × Fin n) where
  Tr s μ s' := ∃ oracle, (net.lts (net.concrete oracle)).Tr s μ s'

/-- No packet satisfying `pre` that starts at `src` ever arrives at `dst` satisfying `post`.
`post` matters because routing is not modelled: "guests never reach the LAN" means no guest
packet arrives there addressed to a LAN host, not that no packet arrives at all. -/
def Isolated (lts : Cslib.LTS (Fin n × Packet) (Fin n × Fin n)) (pre post : Packet → Prop)
    (src dst : Fin n) : Prop :=
  ∀ p q, pre p → post q → ¬ lts.CanReach (src, p) (dst, q)

/-- More transitions reach at least as much. -/
theorem canReach_of_tr {S : Type u} {L : Type v} {lts₁ lts₂ : Cslib.LTS S L}
    (h : ∀ s μ s', lts₁.Tr s μ s' → lts₂.Tr s μ s') {s t : S} (hr : lts₁.CanReach s t) :
    lts₂.CanReach s t := by
  obtain ⟨μs, hm⟩ := hr
  refine ⟨μs, ?_⟩
  induction hm with
  | refl => exact .refl
  | stepL htr _ ih => exact .stepL (h _ _ _ htr) ih

/-- Milestones 2.1 and 2.4: isolation proved on the upper approximation holds in the real
network, however each hop resolves the opaque conditions, DNAT included. -/
theorem Net.isolated_of_upper (net : Net n) {pre post : Packet → Prop} {src dst : Fin n}
    (h : Isolated (net.lts net.upper) pre post src dst) : Isolated net.real pre post src dst := by
  intro p q hp hq hr
  refine h p q hp hq (canReach_of_tr (lts₁ := net.real) (lts₂ := net.lts net.upper)
    (fun s μ s' ⟨oracle, h1, h2, h3, h4⟩ => ⟨h1, h2, ?_, ?_⟩) hr)
  · simp only [Net.concrete, Net.upper, beq_iff_eq] at h3 ⊢
    exact upper_sound oracle _ _ _ _ h3
  · simp only [Net.concrete, List.mem_singleton] at h4
    exact h4 ▸ dnat_upper_sound oracle _ _ _

/-- A run of one oracle is a run of the real network. -/
theorem Net.real_of_concrete (net : Net n) {oracle : Nat → Packet → Bool} {s t : Fin n × Packet}
    (h : (net.lts (net.concrete oracle)).CanReach s t) : net.real.CanReach s t :=
  canReach_of_tr (lts₂ := net.real) (fun _ _ _ h => ⟨oracle, h⟩) h

/-- Executable reachability within `k` hops, for `decide` and `bv_decide`. -/
def Net.reachK (net : Net n) (sem : Semantics n) : Nat → Fin n → Packet → Fin n → Bool
  | 0, a, _, b => a == b
  | k + 1, a, p, b => a == b || (List.finRange n).any fun c =>
      net.link a c && sem.accepts a c p && (sem.rewrite a c p).any fun q => net.reachK sem k c q b

theorem Net.reachK_succ (net : Net n) (sem : Semantics n) (k : Nat) (a : Fin n)
    (p : Packet) (b : Fin n) :
    net.reachK sem (k + 1) a p b = (a == b || (List.finRange n).any fun c =>
      net.link a c && sem.accepts a c p && (sem.rewrite a c p).any fun q =>
        net.reachK sem k c q b) := rfl

theorem Net.reachK_self (net : Net n) (sem : Semantics n) (k : Nat) (a : Fin n)
    (p : Packet) : net.reachK sem k a p a = true := by
  cases k with
  | zero => exact beq_self_eq_true a
  | succ k => rw [Net.reachK_succ]; simp

/-- More hops never lose a destination. -/
theorem Net.reachK_mono (net : Net n) (sem : Semantics n) {k : Nat} {a b : Fin n}
    {p : Packet} (h : net.reachK sem k a p b = true) :
    net.reachK sem (k + 1) a p b = true := by
  induction k generalizing a p with
  | zero => rw [Net.reachK_succ]; simp only [Bool.or_eq_true]; exact .inl h
  | succ k ih =>
    rw [Net.reachK_succ] at h ⊢
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨c, hc, hca, q, hq, hr⟩
    · exact .inl h
    · exact .inr ⟨c, hc, hca, q, hq, ih hr⟩

/-- Milestone 2.2: the executable check only reports real paths. -/
theorem Net.reachK_sound (net : Net n) (sem : Semantics n) {k : Nat}
    {a b : Fin n} {p : Packet} (h : net.reachK sem k a p b = true) :
    ∃ q, (net.lts sem).CanReach (a, p) (b, q) := by
  induction k generalizing a p with
  | zero =>
    have hab : a = b := beq_iff_eq.mp h
    subst hab
    exact ⟨p, [], .refl⟩
  | succ k ih =>
    rw [Net.reachK_succ] at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true] at h
    rcases h with rfl | ⟨c, ⟨hl, ha⟩, p', hp', hr⟩
    · exact ⟨p, [], .refl⟩
    · obtain ⟨q, μs, hm⟩ := ih hr
      exact ⟨q, _, .stepL ⟨rfl, hl, ha, hp'⟩ hm⟩

/-! ### Completeness: with fixed packets, the backward-reachable sets stop growing by `n` hops -/

section Completeness

variable (net : Net n) (sem : Semantics n) (hid : ∀ a c p, sem.rewrite a c p = [p])
include hid

theorem Net.reachK_succ_of_id (k : Nat) (a : Fin n) (p : Packet) (b : Fin n) :
    net.reachK sem (k + 1) a p b = (a == b || (List.finRange n).any fun c =>
      net.link a c && sem.accepts a c p && net.reachK sem k c p b) := by
  rw [Net.reachK_succ]; simp only [hid, List.any_cons, List.any_nil, Bool.or_false]

/-- Once one more hop adds nothing, the next hop adds nothing either. -/
theorem Net.reachK_stable_succ {k : Nat} {p : Packet} {b : Fin n}
    (H : ∀ a, net.reachK sem (k + 1) a p b = net.reachK sem k a p b) (a : Fin n) :
    net.reachK sem (k + 1 + 1) a p b = net.reachK sem (k + 1) a p b := by
  rw [net.reachK_succ_of_id sem hid (k + 1) a p b, net.reachK_succ_of_id sem hid k a p b]
  simp only [H]

theorem Net.reachK_stable_add {k : Nat} {p : Packet} {b : Fin n}
    (H : ∀ a, net.reachK sem (k + 1) a p b = net.reachK sem k a p b) :
    ∀ j a, net.reachK sem (k + j) a p b = net.reachK sem k a p b := by
  have hs : ∀ j a, net.reachK sem (k + j + 1) a p b = net.reachK sem (k + j) a p b := by
    intro j
    induction j with
    | zero => exact H
    | succ j ih => exact net.reachK_stable_succ sem hid ih
  intro j
  induction j with
  | zero => intro a; rfl
  | succ j ih => intro a; rw [← ih a]; exact hs j a

omit hid in
/-- Either the sets stopped growing before `k` hops, or after `k` hops they hold `k + 1` places. -/
theorem Net.reachK_card {p : Packet} {b : Fin n} (k : Nat) :
    (∃ j < k, ∀ a, net.reachK sem (j + 1) a p b = net.reachK sem j a p b) ∨
      k + 1 ≤ (Finset.univ.filter fun a => net.reachK sem k a p b = true).card := by
  induction k with
  | zero => exact .inr (Finset.card_pos.mpr ⟨b, by simp [Net.reachK_self]⟩)
  | succ k ih =>
    rcases ih with ⟨j, hj, hs⟩ | hcard
    · exact .inl ⟨j, by omega, hs⟩
    by_cases H : ∀ a, net.reachK sem (k + 1) a p b = net.reachK sem k a p b
    · exact .inl ⟨k, by omega, H⟩
    obtain ⟨a, ha⟩ := not_forall.mp H
    have hk : net.reachK sem k a p b = false := by
      by_contra hk
      simp only [Bool.not_eq_false] at hk
      exact ha ((net.reachK_mono sem hk).trans hk.symm)
    have hk1 : net.reachK sem (k + 1) a p b = true := by
      rw [hk] at ha; simpa using ha
    have hsub : (Finset.univ.filter fun a => net.reachK sem k a p b = true) ⊆
        Finset.univ.filter fun a => net.reachK sem (k + 1) a p b = true := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact net.reachK_mono sem hc
    have hlt := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hsub).mpr ⟨a, by simp [hk1], by simp [hk]⟩)
    exact .inr (by omega)

/-- `n` hops are enough: one more hop never reaches anything new. -/
theorem Net.reachK_stable (p : Packet) (b a : Fin n) :
    net.reachK sem (n + 1) a p b = net.reachK sem n a p b := by
  rcases net.reachK_card sem (p := p) (b := b) n with ⟨j, hj, hs⟩ | hcard
  · have h1 := net.reachK_stable_add sem hid hs (n + 1 - j) a
    have h2 := net.reachK_stable_add sem hid hs (n - j) a
    rw [show j + (n + 1 - j) = n + 1 by omega] at h1
    rw [show j + (n - j) = n by omega] at h2
    rw [h1, h2]
  · have hle := Finset.card_le_univ
      (Finset.univ.filter fun a => net.reachK sem n a p b = true)
    rw [Fintype.card_fin] at hle
    exfalso
    omega

/-- Milestone 2.2: without rewriting, `n` hops find every path. -/
theorem Net.reachK_complete {a b : Fin n} {p q : Packet}
    (h : (net.lts sem).CanReach (a, p) (b, q)) : net.reachK sem n a p b = true := by
  obtain ⟨μs, hm⟩ := h
  suffices ∀ s t μs, (net.lts sem).MTr s μs t → net.reachK sem n s.1 s.2 t.1 = true from
    this _ _ _ hm
  intro s t μs hm
  induction hm with
  | refl => exact net.reachK_self sem n _ _
  | @stepL s1 μ s2 μs s3 htr _ ih =>
    obtain ⟨-, hl, ha, hr⟩ := htr
    rw [hid, List.mem_singleton] at hr
    rw [← net.reachK_stable sem hid s1.2 s3.1 s1.1, net.reachK_succ_of_id sem hid]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    rw [hr] at ih
    exact .inr ⟨s2.1, ⟨hl, ha⟩, ih⟩

end Completeness

/-- Milestones 2.3, 2.4 and 2.6: a location-aware invariant proves isolation. `inv c p` says
"packet `p` may be at `c`". It must hold at the start, survive every accepted hop and its
rewrites, and rule out `post` at `dst`. A CSLib transition invariant: no search, no
`bv_decide`. -/
theorem Net.isolated_of_invariant (net : Net n) (sem : Semantics n) {pre post : Packet → Prop}
    {src dst : Fin n} (inv : Fin n → Packet → Prop) (hinit : ∀ p, pre p → inv src p)
    (hstep : ∀ a c p q, inv a p → net.link a c = true → sem.accepts a c p = true →
      q ∈ sem.rewrite a c p → inv c q)
    (hdst : ∀ q, inv dst q → ¬ post q) :
    Isolated (net.lts sem) pre post src dst := by
  intro p q hp hq ⟨μs, hm⟩
  have hinv : (net.lts sem).TrInv fun s => inv s.1 s.2 := by
    rintro s μ s' ⟨-, hl, ha, hr⟩ hs
    exact hstep _ _ _ _ hs hl ha hr
  exact hdst q ((Cslib.LTS.mtrInv_of_trInv hinv) _ _ _ hm (hinit _ hp)) hq

/-- Milestone 2.3: without rewriting, it is enough that every hop into `dst` drops `pre`. -/
theorem Net.isolated_of_guard (net : Net n) (sem : Semantics n)
    (hid : ∀ a c p, sem.rewrite a c p = [p]) {pre : Packet → Prop} {src dst : Fin n}
    (hsd : src ≠ dst) (hdrop : ∀ a p, pre p → sem.accepts a dst p = false) :
    Isolated (net.lts sem) pre (fun _ => True) src dst :=
  net.isolated_of_invariant sem (fun c p => pre p ∧ c ≠ dst) (fun _ h => ⟨h, hsd⟩)
    (fun a c p q ⟨hp, _⟩ _ ha hq => by
      rw [hid, List.mem_singleton] at hq
      subst hq
      refine ⟨hp, fun h => ?_⟩
      subst h
      rw [hdrop a _ hp] at ha
      exact Bool.false_ne_true ha)
    (fun _ h _ => h.2 rfl)

/-! ## Running example: WAN (0), router (1), guest LAN (2), NAS (3) -/

/-- Guests reach the router; the NAS sits behind a filter that drops guest traffic. -/
def homeNet : Net 4 where
  link a b := (a.val, b.val) ∈ [(0, 1), (1, 0), (2, 1), (1, 2), (1, 3), (3, 1)]
  filter c := if c = 3 then guestRules else []
  policy c := if c = 3 then .drop else .accept
  -- `guestRules` tests no interface.
  ifaces _ _ := {}

-- The guest packet cannot get from the guest LAN to the NAS, even under the upper approximation.
example : homeNet.reachK homeNet.upper 4 2 guestToNas 3 = false := by decide

/-- A DNAT rule that tests `-o eth0`, on a hop that leaves through eth0. -/
def dnatOifNet : Net 2 where
  link _ _ := true
  filter _ := []
  policy _ := .accept
  dnat _ := [⟨.oif "eth0", ipv4 10 0 0 1, none⟩]
  ifaces _ _ := ⟨some "eth1", some "eth0"⟩

-- `nat PREROUTING` has no output interface yet, so the `-o` test never matches there.
example : dnatOifNet.upper.rewrite 0 1 guestToNas = [guestToNas] := by decide

/-- Guest-to-NAS traffic: exactly the packets the first rule of `guestRules` targets. -/
def guestNasTraffic (p : Packet) : Prop :=
  inPrefix 0xC0A83200#32 24 p.src = true ∧ inPrefix 0xC0A8010A#32 32 p.dst = true

/-- Milestone 2.3, running example: however the opaque condition is resolved, no guest
packet addressed to the NAS ever arrives at the NAS. -/
theorem homeNet_guest_isolated :
    Isolated homeNet.real guestNasTraffic (fun _ => True) 2 3 := by
  refine homeNet.isolated_of_upper
    (homeNet.isolated_of_guard _ (fun _ _ _ => rfl) (by decide) ?_)
  rintro - p ⟨hs, hd⟩
  simp [Net.upper, homeNet, guestRules, evalApprox, Match.eval3, hs, hd]

end NetSec
