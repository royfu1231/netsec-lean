module

public import Cslib.Logics.Kleene.Basic

/-!
# Packet filters with three-valued approximation (Step 1)

A ruleset is evaluated first-match against a packet and the interfaces of the hop it is taking
(`Ifaces`, milestone 2.6). Match conditions the model does not interpret (extension modules,
interface wildcards, ...) are `Match.opaque`: the concrete semantics asks an oracle, the
approximate semantics treats them as Kleene `unknown`.

* `Approx.upper` accepts every packet the real firewall might accept. Use it to prove
  isolation ("never accepted").
* `Approx.lower` accepts only packets the real firewall surely accepts. Use it to prove
  availability ("always accepted").

The approach follows Diekmann et al.'s Isabelle iptables semantics (ternary embedding).
See `PLAN.md`, milestones 1.x.
-/

@[expose] public section

namespace NetSec

open Cslib.Logic.Kleene
open scoped Cslib.Logic.Kleene.Value

/-- Connection-tracking state, modelled as a packet field as in Diekmann et al.: a theorem about
`ct = .new` packets is a theorem about connection attempts. The five states are the ones
`-m conntrack --ctstate` tests; every packet is in exactly one of them. `untracked` packets are
the ones the `raw` table exempts from tracking (`-j NOTRACK`, `-j CT --notrack`). -/
inductive CtState where
  | new
  | established
  | related
  | invalid
  | untracked
  deriving DecidableEq, Repr

/-- Lets `simp` decide `ct` tests on known states. -/
@[simp] theorem CtState.beq_eq (a b : CtState) : (a == b) = decide (a = b) := rfl

/-- The header fields the model tracks. Every extra field enlarges the `bv_decide` problems of
Step 2, so add fields only when a property needs them. -/
structure Packet where
  src : BitVec 32
  dst : BitVec 32
  proto : BitVec 8
  dport : BitVec 16
  ct : CtState
  deriving DecidableEq, Repr

/-- The interfaces of one hop as iptables sees them: where the packet came in (`-i`) and where
it leaves (`-o`). `none` when the chain has no such interface, as `-o` in `INPUT`. Not a packet
field, because the same packet crosses different interfaces at different hops. -/
structure Ifaces where
  iif : Option String := none
  oif : Option String := none
  deriving DecidableEq, Repr

inductive Action where
  | accept
  | drop
  deriving DecidableEq, Repr

/-- Match conditions. `iif x` and `oif x` test the hop's interfaces; `opaque i` is a condition
the model does not interpret. -/
inductive Match where
  | any
  | srcPrefix (addr : BitVec 32) (len : Nat)
  | dstPrefix (addr : BitVec 32) (len : Nat)
  | proto (p : BitVec 8)
  | dportRange (lo hi : BitVec 16)
  | ct (s : CtState)
  | iif (name : String)
  | oif (name : String)
  | not (m : Match)
  | and (m₁ m₂ : Match)
  | or (m₁ m₂ : Match)
  | opaque (id : Nat)
  deriving Repr

/-- `a.b.c.d` as a 32-bit address. The octet bound is checked where the address is written,
because `BitVec.ofNat` would silently wrap `1.2.3.300` to `1.2.4.44`. -/
def ipv4 (a b c d : Nat) (_h : a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 := by decide) :
    BitVec 32 :=
  BitVec.ofNat 32 (((a * 256 + b) * 256 + c) * 256 + d)

/-- `addr/len` contains `ip`. A length above 32 behaves as `/32`. -/
def inPrefix (addr : BitVec 32) (len : Nat) (ip : BitVec 32) : Bool :=
  addr >>> (32 - len) == ip >>> (32 - len)

/-- Concrete semantics: `oracle i p` decides opaque condition `i` for packet `p`. -/
def Match.eval (m : Match) (oracle : Nat → Packet → Bool) (io : Ifaces) (p : Packet) : Bool :=
  match m with
  | .any => true
  | .srcPrefix a n => inPrefix a n p.src
  | .dstPrefix a n => inPrefix a n p.dst
  | .proto q => q == p.proto
  | .dportRange lo hi => lo.ule p.dport && p.dport.ule hi
  | .ct s => p.ct == s
  | .iif x => decide (io.iif = some x)
  | .oif x => decide (io.oif = some x)
  | .not m => !m.eval oracle io p
  | .and m₁ m₂ => m₁.eval oracle io p && m₂.eval oracle io p
  | .or m₁ m₂ => m₁.eval oracle io p || m₂.eval oracle io p
  | .opaque i => oracle i p

/-- Three-valued semantics: opaque conditions are `unknown`. -/
def Match.eval3 (m : Match) (io : Ifaces) (p : Packet) : Value :=
  match m with
  | .any => .true
  | .srcPrefix a n => Value.ofBool (inPrefix a n p.src)
  | .dstPrefix a n => Value.ofBool (inPrefix a n p.dst)
  | .proto q => Value.ofBool (q == p.proto)
  | .dportRange lo hi => Value.ofBool (lo.ule p.dport && p.dport.ule hi)
  | .ct s => Value.ofBool (p.ct == s)
  | .iif x => Value.ofBool (decide (io.iif = some x))
  | .oif x => Value.ofBool (decide (io.oif = some x))
  | .not m => (m.eval3 io p)ᶜ
  | .and m₁ m₂ => m₁.eval3 io p ⊓ m₂.eval3 io p
  | .or m₁ m₂ => m₁.eval3 io p ⊔ m₂.eval3 io p
  | .opaque _ => .unknown

/-- Milestone 1.1: a definite three-valued answer agrees with every oracle. -/
theorem Match.eval3_infoLE (m : Match) (oracle : Nat → Packet → Bool) (io : Ifaces) (p : Packet) :
    m.eval3 io p ⊑ Value.ofBool (m.eval oracle io p) := by
  induction m with
  | not m ih => simpa [Match.eval3, Match.eval, Value.ofBool_not] using ih.compl
  | and m₁ m₂ ih₁ ih₂ => simpa [Match.eval3, Match.eval, Value.ofBool_and] using ih₁.inf ih₂
  | or m₁ m₂ ih₁ ih₂ => simpa [Match.eval3, Match.eval, Value.ofBool_or] using ih₁.sup ih₂
  | «opaque» => exact Or.inl rfl
  | _ => exact Value.InfoLE.refl _

/-- The match has no opaque condition, so the model interprets all of it. -/
def Match.isKnown : Match → Bool
  | .not m => m.isKnown
  | .and m₁ m₂ | .or m₁ m₂ => m₁.isKnown && m₂.isKnown
  | .opaque _ => false
  | _ => true

/-- A known match has a definite three-valued answer, and it is the concrete one. -/
theorem Match.eval3_of_isKnown {m : Match} (h : m.isKnown) (oracle : Nat → Packet → Bool)
    (io : Ifaces) (p : Packet) : m.eval3 io p = Value.ofBool (m.eval oracle io p) := by
  induction m with
  | not m ih => simp [isKnown, eval3, eval, ih h, Value.ofBool_not] at h ⊢
  | and m₁ m₂ ih₁ ih₂ =>
    simp only [isKnown, Bool.and_eq_true] at h
    simp [eval3, eval, ih₁ h.1, ih₂ h.2, Value.ofBool_and]
  | or m₁ m₂ ih₁ ih₂ =>
    simp only [isKnown, Bool.and_eq_true] at h
    simp [eval3, eval, ih₁ h.1, ih₂ h.2, Value.ofBool_or]
  | «opaque» => simp [isKnown] at h
  | _ => rfl

structure Rule where
  m : Match
  action : Action
  deriving Repr

/-- First-match semantics; `default` is the chain policy. -/
def eval (oracle : Nat → Packet → Bool) (default : Action) : List Rule → Ifaces → Packet → Action
  | [], _, _ => default
  | r :: rs, io, p => if r.m.eval oracle io p then r.action else eval oracle default rs io p

/-- Direction in which an `unknown` match is resolved. -/
inductive Approx where
  | upper
  | lower
  deriving DecidableEq, Repr

/-- Approximate first-match semantics. `upper` lets an unknown accept rule fire and skips an
unknown drop rule; `lower` does the opposite. -/
def evalApprox (dir : Approx) (default : Action) : List Rule → Ifaces → Packet → Action
  | [], _, _ => default
  | r :: rs, io, p =>
    match r.m.eval3 io p, dir, r.action with
    | .true, _, a => a
    | .unknown, .upper, .accept => .accept
    | .unknown, .lower, .drop => .drop
    | _, _, _ => evalApprox dir default rs io p

/-- Milestone 1.2: the upper approximation accepts everything the real firewall accepts. -/
theorem upper_sound (oracle : Nat → Packet → Bool) (default : Action) (rs : List Rule)
    (io : Ifaces) (p : Packet) (h : eval oracle default rs io p = .accept) :
    evalApprox .upper default rs io p = .accept := by
  induction rs with
  | nil => simpa [eval, evalApprox] using h
  | cons r rs ih =>
    have hi := Value.infoLE_def.mp (r.m.eval3_infoLE oracle io p)
    simp only [eval] at h
    simp only [evalApprox]
    cases h3 : r.m.eval3 io p <;> cases hb : r.m.eval oracle io p <;> cases ha : r.action <;>
      simp_all

/-- Milestone 1.2: whatever the lower approximation accepts, the real firewall accepts. -/
theorem lower_sound (default : Action) (rs : List Rule) (io : Ifaces) (p : Packet)
    (h : evalApprox .lower default rs io p = .accept) (oracle : Nat → Packet → Bool) :
    eval oracle default rs io p = .accept := by
  induction rs with
  | nil => simpa [eval, evalApprox] using h
  | cons r rs ih =>
    have hi := Value.infoLE_def.mp (r.m.eval3_infoLE oracle io p)
    simp only [evalApprox] at h
    simp only [eval]
    cases h3 : r.m.eval3 io p <;> cases hb : r.m.eval oracle io p <;> cases ha : r.action <;>
      simp_all

/-- Milestone 1.3: with no opaque condition in the rules, both approximations are the real
firewall, for every oracle. -/
theorem evalApprox_of_isKnown (dir : Approx) (oracle : Nat → Packet → Bool) (default : Action)
    (rs : List Rule) (h : ∀ r ∈ rs, r.m.isKnown) (io : Ifaces) (p : Packet) :
    evalApprox dir default rs io p = eval oracle default rs io p := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [evalApprox, eval, r.m.eval3_of_isKnown h.1 oracle io p]
    cases r.m.eval oracle io p <;> cases dir <;> cases r.action <;> simp [ih h.2]

/-! ## Destination NAT (milestone 2.4)

A DNAT table is a first-match list. The concrete semantics rewrites with the first rule whose
condition holds. The upper approximation returns every packet the rewrite might produce: a rule
with an unknown condition both fires and is skipped.
ponytail: rules are applied to every packet; the reply direction and conntrack-remembered
translations are not modelled, which only matters for non-NEW packets. -/

structure Dnat where
  m : Match
  toAddr : BitVec 32
  toPort : Option (BitVec 16) := none
  deriving Repr

def Dnat.apply (d : Dnat) (p : Packet) : Packet :=
  { p with dst := d.toAddr, dport := d.toPort.getD p.dport }

def dnatEval (oracle : Nat → Packet → Bool) : List Dnat → Ifaces → Packet → Packet
  | [], _, p => p
  | d :: ds, io, p => if d.m.eval oracle io p then d.apply p else dnatEval oracle ds io p

def dnatUpper : List Dnat → Ifaces → Packet → List Packet
  | [], _, p => [p]
  | d :: ds, io, p =>
    match d.m.eval3 io p with
    | .true => [d.apply p]
    | .false => dnatUpper ds io p
    | .unknown => d.apply p :: dnatUpper ds io p

/-- Milestone 2.4: the upper approximation contains the real rewrite, for every oracle. -/
theorem dnat_upper_sound (oracle : Nat → Packet → Bool) (ds : List Dnat) (io : Ifaces)
    (p : Packet) : dnatEval oracle ds io p ∈ dnatUpper ds io p := by
  induction ds with
  | nil => simp [dnatEval, dnatUpper]
  | cons d ds ih =>
    have hi := Value.infoLE_def.mp (d.m.eval3_infoLE oracle io p)
    simp only [dnatEval, dnatUpper]
    cases h3 : d.m.eval3 io p <;> cases hb : d.m.eval oracle io p <;> simp_all

/-- A possible rewrite is the packet itself or one of the DNAT rules applied to it. -/
theorem mem_dnatUpper {ds : List Dnat} {io : Ifaces} {p q : Packet} (h : q ∈ dnatUpper ds io p) :
    q = p ∨ ∃ d ∈ ds, q = d.apply p := by
  induction ds with
  | nil => simpa [dnatUpper] using h
  | cons d ds ih =>
    simp only [dnatUpper] at h
    cases h3 : d.m.eval3 io p <;> simp only [h3, List.mem_cons, List.not_mem_nil, or_false] at h
    · exact .inr ⟨d, List.mem_cons_self .., h⟩
    · rcases ih h with h | ⟨d', hd', h⟩
      · exact .inl h
      · exact .inr ⟨d', List.mem_cons_of_mem _ hd', h⟩
    · rcases h with h | h
      · exact .inr ⟨d, List.mem_cons_self .., h⟩
      · rcases ih h with h | ⟨d', hd', h⟩
        · exact .inl h
        · exact .inr ⟨d', List.mem_cons_of_mem _ hd', h⟩

/-- DNAT changes only the destination address and port. -/
theorem mem_dnatUpper_fields {ds : List Dnat} {io : Ifaces} {p q : Packet}
    (h : q ∈ dnatUpper ds io p) : q.src = p.src ∧ q.proto = p.proto ∧ q.ct = p.ct := by
  rcases mem_dnatUpper h with rfl | ⟨d, -, rfl⟩ <;> simp [Dnat.apply]

/-! ## Running example: guest network 192.168.50.0/24 and a NAS at 192.168.1.10 -/

/-- Drop guest-to-NAS, then accept whatever an extension match the model does not interpret
lets through (opaque condition 0, say `-m recent`). -/
def guestRules : List Rule :=
  [ ⟨.and (.srcPrefix 0xC0A83200#32 24) (.dstPrefix 0xC0A8010A#32 32), .drop⟩,
    ⟨.opaque 0, .accept⟩ ]

/-- A guest host opening SMB on the NAS. -/
def guestToNas : Packet := ⟨0xC0A83205#32, 0xC0A8010A#32, 6#8, 445#16, .new⟩

/-- A LAN host opening SMB on the NAS. -/
def lanToNas : Packet := ⟨0xC0A80105#32, 0xC0A8010A#32, 6#8, 445#16, .new⟩

-- The drop rule matches definitely, so both approximations drop guest traffic to the NAS.
example : evalApprox .upper .drop guestRules {} guestToNas = .drop := by decide
example : evalApprox .lower .drop guestRules {} guestToNas = .drop := by decide
-- For LAN traffic only the opaque rule decides, so the approximations disagree.
example : evalApprox .upper .drop guestRules {} lanToNas = .accept := by decide
example : evalApprox .lower .drop guestRules {} lanToNas = .drop := by decide
-- That disagreement needs the opaque rule: the drop rule alone is known, so 1.3 applies to it.
example : ¬ ∀ r ∈ guestRules, r.m.isKnown := by decide
example (oracle : Nat → Packet → Bool) :
    evalApprox .lower .drop (guestRules.take 1) {} lanToNas =
      eval oracle .drop (guestRules.take 1) {} lanToNas :=
  evalApprox_of_isKnown _ _ _ _ (by decide) _ _
-- Every interpreted condition is known, so `isKnown` is not too strict for 1.3 to apply.
example : (Match.not (.or .any (.and (.ct .new) (.and (.iif "a") (.and (.oif "b")
    (.and (.proto 6#8) (.dportRange 1#16 2#16))))))).isKnown := by decide
-- Interface matches compare names exactly; `-o` never matches where there is no output interface.
example : (Match.iif "lan0").eval3 { iif := some "lan0" } lanToNas = .true := by decide
example : (Match.iif "lan0").eval3 { iif := some "lan1" } lanToNas = .false := by decide
example : (Match.oif "wan0").eval3 { iif := some "lan0" } lanToNas = .false := by decide
-- `ipv4` spells the same addresses.
example : ipv4 192 168 1 10 = 0xC0A8010A#32 := by decide
-- Prefix and port-range boundaries: both ends are inside, the neighbours outside.
example : inPrefix (ipv4 192 168 1 0) 24 (ipv4 192 168 1 0) = true := by decide
example : inPrefix (ipv4 192 168 1 0) 24 (ipv4 192 168 1 255) = true := by decide
example : inPrefix (ipv4 192 168 1 0) 24 (ipv4 192 168 0 255) = false := by decide
example : inPrefix (ipv4 192 168 1 0) 24 (ipv4 192 168 2 0) = false := by decide
example : inPrefix (ipv4 10 0 0 0) 0 (ipv4 1 2 3 4) = true := by decide
example : inPrefix (ipv4 1 2 3 4) 32 (ipv4 1 2 3 5) = false := by decide
example : (Match.dportRange 22#16 25#16).eval3 {} { lanToNas with dport := 22#16 } = .true := by
  decide
example : (Match.dportRange 22#16 25#16).eval3 {} { lanToNas with dport := 26#16 } = .false := by
  decide
-- A DNAT rule with an unknown condition may or may not fire.
example : dnatUpper [⟨.opaque 0, ipv4 192 168 1 10, some 443#16⟩] {} guestToNas =
    [{ guestToNas with dport := 443#16 }, guestToNas] := by decide

end NetSec
