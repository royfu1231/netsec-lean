module

public import NetSec.PacketFilter

/-!
# Shadowed rules (milestone 1.4)

A rule is shadowed when the rules before it match every packet it matches, on every hop and
however the opaque conditions resolve. First match then never reaches it, so deleting it changes
nothing (`eval_erase_of_covers`). A rule that matches no packet at all is the special case that
needs nothing before it. Batfish reports the same thing as `filterLineReachability`.

`covers fuel pre r` checks this by cutting the header space into boxes. In a box, each address
and the port lie in an interval of numbers, and every other field is either one value or any
value except a few listed ones. On a box, `Match.evalBox` answers like `eval3`: `unknown` when
the box holds packets both ways. A box is settled when `r` surely misses it or one earlier rule
surely matches all of it. Otherwise it is cut in two at an edge of an undecided condition.

Only a `true` answer is proved (`covers_sound`). A `false` does not mean the rule ever fires:
opaque conditions stay `unknown`, and Kleene logic cannot see that "`c` or not `c`" always holds.

`shadowed` goes through the rules in order and flags every rule that the rules kept before it
cover. `eval_unflagged_shadowed` says that the rules left after deleting the flagged ones decide
every packet as all the rules do.

The model treats an opaque condition as a property of the packet at that hop. A module with side
effects (`-m recent --set`, `quota`, `statistic --mode nth`, `hashlimit`) also updates its state
for packets that reach the rule without matching it, so check a flagged rule that has one before
deleting it.
-/

@[expose] public section

namespace NetSec

open Cslib.Logic.Kleene
open scoped Cslib.Logic.Kleene.Value

/-- A definite three-valued answer must agree with `P`. -/
theorem infoLE_ofBool {v : Value} {P : Prop} [Decidable P] (ht : v = .true → P)
    (hf : v = .false → ¬P) : v ⊑ Value.ofBool (decide P) := by
  cases v <;> by_cases hP : P <;> simp_all [Value.infoLE_def]

/-! ## Boxes of packets -/

/-- `lo ≤ x ≤ hi`, for the interval `(lo, hi)`. -/
abbrev InItv (i : Nat × Nat) (x : Nat) : Prop := i.1 ≤ x ∧ x ≤ i.2

/-- Whether every, no or some number in the interval `b` lies in the interval `c`. -/
def itvTest (b c : Nat × Nat) : Value :=
  if c.1 ≤ b.1 ∧ b.2 ≤ c.2 then .true else if b.2 < c.1 ∨ c.2 < b.1 then .false else .unknown

theorem itvTest_infoLE {b : Nat × Nat} {x : Nat} (hx : InItv b x) (c : Nat × Nat) :
    itvTest b c ⊑ Value.ofBool (decide (InItv c x)) := by
  unfold InItv at *
  apply infoLE_ofBool <;> intro h <;> unfold itvTest at h <;> split at h <;>
    (try split at h) <;> simp_all <;> omega

/-- The addresses in `addr/len`, as an interval of numbers. -/
def prefixItv (addr : BitVec 32) (len : Nat) : Nat × Nat :=
  (addr.toNat / 2 ^ (32 - len) * 2 ^ (32 - len),
    addr.toNat / 2 ^ (32 - len) * 2 ^ (32 - len) + 2 ^ (32 - len) - 1)

theorem inPrefix_eq (addr : BitVec 32) (len : Nat) (ip : BitVec 32) :
    inPrefix addr len ip = decide (InItv (prefixItv addr len) ip.toNat) := by
  unfold inPrefix
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  unfold InItv prefixItv
  dsimp only
  rw [← Nat.div_eq_iff (Nat.two_pow_pos (32 - len)), BitVec.toNat_eq, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, eq_comm]

/-- A set of values of one field: one value, or any value except the listed ones. -/
inductive Dom (α : Type) where
  | only (v : α)
  | except (vs : List α)
  deriving Repr

def Dom.Mem {α : Type} : Dom α → α → Prop
  | .only v, a => a = v
  | .except vs, a => a ∉ vs

/-- Whether every, no or some member is `v`. -/
def Dom.test {α : Type} [DecidableEq α] : Dom α → α → Value
  | .only a, v => Value.ofBool (decide (a = v))
  | .except vs, v => if v ∈ vs then .false else .unknown

theorem Dom.test_infoLE {α : Type} [DecidableEq α] {d : Dom α} {a : α} (h : d.Mem a) (v : α) :
    d.test v ⊑ Value.ofBool (decide (a = v)) := by
  cases d with
  | only b => cases h; exact Value.InfoLE.refl _
  | except vs =>
    apply infoLE_ofBool <;> intro ht <;> simp only [Dom.test] at ht <;> split at ht <;>
      simp_all [Dom.Mem]
    rintro rfl
    contradiction

/-- A box of packets and hop interfaces. `{}` holds them all. -/
structure Box where
  src : Nat × Nat := (0, 2 ^ 32 - 1)
  dst : Nat × Nat := (0, 2 ^ 32 - 1)
  dport : Nat × Nat := (0, 2 ^ 16 - 1)
  proto : Dom (BitVec 8) := .except []
  ct : Dom CtState := .except []
  iif : Dom (Option String) := .except []
  oif : Dom (Option String) := .except []
  deriving Repr

def Box.Mem (B : Box) (io : Ifaces) (p : Packet) : Prop :=
  InItv B.src p.src.toNat ∧ InItv B.dst p.dst.toNat ∧ InItv B.dport p.dport.toNat ∧
    B.proto.Mem p.proto ∧ B.ct.Mem p.ct ∧ B.iif.Mem io.iif ∧ B.oif.Mem io.oif

theorem Box.mem_univ (io : Ifaces) (p : Packet) : ({} : Box).Mem io p := by
  have := p.src.isLt
  have := p.dst.isLt
  have := p.dport.isLt
  simp only [Box.Mem, InItv, Dom.Mem, List.not_mem_nil, not_false_eq_true, and_true]
  omega

/-- Every connection state has been cut off, so the box is empty. The other fields are not
checked: cuts stay inside intervals, `iif` and `oif` take any string, and a `proto` box is empty
only when all 256 values are listed. A missed empty box only makes `covers` answer `false`. -/
def Box.noCt (B : Box) : Bool :=
  match B.ct with
  | .except vs => [CtState.new, .established, .related, .invalid, .untracked].all (· ∈ vs)
  | .only _ => false

theorem Box.not_mem_of_noCt {B : Box} {io : Ifaces} {p : Packet} (h : B.noCt = true) :
    ¬ B.Mem io p := by
  rintro ⟨-, -, -, -, hct, -⟩
  unfold Box.noCt at h
  split at h
  · rename_i vs hv
    rw [hv] at hct
    simp only [List.all_cons, List.all_nil, decide_eq_true_eq, Bool.and_eq_true] at h
    cases hc : p.ct <;> simp_all [Dom.Mem]
  · contradiction

/-- `a ⊓ b`, computing `a` only when `b` is not `false`. -/
def infLazy (a : Unit → Value) (b : Value) : Value := if b = .false then .false else a () ⊓ b

/-- `a ⊔ b`, computing `a` only when `b` is not `true`. -/
def supLazy (a : Unit → Value) (b : Value) : Value := if b = .true then .true else a () ⊔ b

@[simp] theorem infLazy_eq (a b : Value) : infLazy (fun _ => a) b = a ⊓ b := by
  unfold infLazy
  split <;> simp_all

@[simp] theorem supLazy_eq (a b : Value) : supLazy (fun _ => a) b = a ⊔ b := by
  unfold supLazy
  split <;> simp_all

/-- Three-valued semantics on a box: `true` or `false` when every packet in it agrees. The
right operand of `and` and `or` comes first: the reader builds `and guard m`, and a `false` for
the rule's own `m` skips a guard that many `RETURN`s can make long. -/
def Match.evalBox (m : Match) (B : Box) : Value :=
  match m with
  | .any => .true
  | .srcPrefix a n => itvTest B.src (prefixItv a n)
  | .dstPrefix a n => itvTest B.dst (prefixItv a n)
  | .proto q => B.proto.test q
  | .dportRange lo hi => itvTest B.dport (lo.toNat, hi.toNat)
  | .ct s => B.ct.test s
  | .iif x => B.iif.test (some x)
  | .oif x => B.oif.test (some x)
  | .not m => (m.evalBox B)ᶜ
  | .and m₁ m₂ => infLazy (fun _ => m₁.evalBox B) (m₂.evalBox B)
  | .or m₁ m₂ => supLazy (fun _ => m₁.evalBox B) (m₂.evalBox B)
  | .opaque _ => .unknown

/-- A definite answer on a box holds for every packet in it, whatever the oracle. -/
theorem Match.evalBox_infoLE (m : Match) {B : Box} {io : Ifaces} {p : Packet} (h : B.Mem io p)
    (oracle : Nat → Packet → Bool) : m.evalBox B ⊑ Value.ofBool (m.eval oracle io p) := by
  obtain ⟨hs, hd, hp, hpr, hct, hi, ho⟩ := h
  induction m with
  | any => exact Value.InfoLE.refl _
  | srcPrefix a n => simpa [evalBox, eval, inPrefix_eq] using itvTest_infoLE hs (prefixItv a n)
  | dstPrefix a n => simpa [evalBox, eval, inPrefix_eq] using itvTest_infoLE hd (prefixItv a n)
  | proto q =>
    have : (q == p.proto) = decide (p.proto = q) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, eq_comm]
    simpa [evalBox, eval, this] using Dom.test_infoLE hpr q
  | dportRange lo hi =>
    have : (lo.ule p.dport && p.dport.ule hi) =
        decide (InItv (lo.toNat, hi.toNat) p.dport.toNat) := by
      rw [Bool.eq_iff_iff]
      simp [BitVec.ule]
    rw [evalBox, eval, this]
    exact itvTest_infoLE hp (lo.toNat, hi.toNat)
  | ct s => simpa [evalBox, eval] using Dom.test_infoLE hct s
  | iif x => simpa [evalBox, eval] using Dom.test_infoLE hi (some x)
  | oif x => simpa [evalBox, eval] using Dom.test_infoLE ho (some x)
  | not m ih => simpa [evalBox, eval, Value.ofBool_not] using ih.compl
  | and m₁ m₂ ih₁ ih₂ => simpa [evalBox, eval, Value.ofBool_and] using ih₁.inf ih₂
  | or m₁ m₂ ih₁ ih₂ => simpa [evalBox, eval, Value.ofBool_or] using ih₁.sup ih₂
  | «opaque» => exact Or.inl rfl

/-! ## Cutting a box in two -/

/-- Where to cut: an interval at a number, which starts the upper part, or a `Dom` at a value. -/
inductive Cut where
  | src (c : Nat)
  | dst (c : Nat)
  | dport (c : Nat)
  | proto (v : BitVec 8)
  | ct (v : CtState)
  | iif (v : Option String)
  | oif (v : Option String)
  deriving Repr

/-- Cut an interval at `c`, if `c` is inside it and not its first number. -/
def itvCut (i : Nat × Nat) (c : Nat) : Option ((Nat × Nat) × (Nat × Nat)) :=
  if i.1 < c ∧ c ≤ i.2 then some ((i.1, c - 1), (c, i.2)) else none

theorem itvCut_mem {i j k : Nat × Nat} {c x : Nat} (h : itvCut i c = some (j, k))
    (hx : InItv i x) : InItv j x ∨ InItv k x := by
  unfold itvCut at h
  split at h
  · cases h
    simp only [InItv] at *
    omega
  · contradiction

/-- Cut `except vs` into `v` and the rest, if `v` is still in it. -/
def Dom.cut {α : Type} [DecidableEq α] : Dom α → α → Option (Dom α × Dom α)
  | .except vs, v => if v ∈ vs then none else some (.only v, .except (v :: vs))
  | .only _, _ => none

theorem Dom.cut_mem {α : Type} [DecidableEq α] {d e f : Dom α} {v a : α}
    (h : d.cut v = some (e, f)) (ha : d.Mem a) : e.Mem a ∨ f.Mem a := by
  cases d with
  | only => contradiction
  | except vs =>
    simp only [Dom.cut] at h
    split at h
    · contradiction
    · cases h
      by_cases hv : a = v
      · exact .inl hv
      · exact .inr (by simp_all [Dom.Mem])

def Box.split (B : Box) : Cut → Option (Box × Box)
  | .src c => (itvCut B.src c).map fun (i, j) => ({ B with src := i }, { B with src := j })
  | .dst c => (itvCut B.dst c).map fun (i, j) => ({ B with dst := i }, { B with dst := j })
  | .dport c => (itvCut B.dport c).map fun (i, j) => ({ B with dport := i }, { B with dport := j })
  | .proto v => (B.proto.cut v).map fun (d, e) => ({ B with proto := d }, { B with proto := e })
  | .ct v => (B.ct.cut v).map fun (d, e) => ({ B with ct := d }, { B with ct := e })
  | .iif v => (B.iif.cut v).map fun (d, e) => ({ B with iif := d }, { B with iif := e })
  | .oif v => (B.oif.cut v).map fun (d, e) => ({ B with oif := d }, { B with oif := e })

/-- The two halves of a cut hold everything the box holds. -/
theorem Box.split_mem {B B₁ B₂ : Box} {c : Cut} {io : Ifaces} {p : Packet}
    (h : B.split c = some (B₁, B₂)) (hB : B.Mem io p) : B₁.Mem io p ∨ B₂.Mem io p := by
  obtain ⟨hs, hd, hp, hpr, hct, hi, ho⟩ := hB
  cases c <;> simp only [Box.split, Option.map_eq_some_iff] at h <;>
    obtain ⟨⟨d, e⟩, hc, he⟩ := h <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
  · rcases itvCut_mem hc hs with h | h <;> [left; right] <;> exact ⟨h, hd, hp, hpr, hct, hi, ho⟩
  · rcases itvCut_mem hc hd with h | h <;> [left; right] <;> exact ⟨hs, h, hp, hpr, hct, hi, ho⟩
  · rcases itvCut_mem hc hp with h | h <;> [left; right] <;> exact ⟨hs, hd, h, hpr, hct, hi, ho⟩
  · rcases Dom.cut_mem hc hpr with h | h <;> [left; right] <;> exact ⟨hs, hd, hp, h, hct, hi, ho⟩
  · rcases Dom.cut_mem hc hct with h | h <;> [left; right] <;> exact ⟨hs, hd, hp, hpr, h, hi, ho⟩
  · rcases Dom.cut_mem hc hi with h | h <;> [left; right] <;> exact ⟨hs, hd, hp, hpr, hct, h, ho⟩
  · rcases Dom.cut_mem hc ho with h | h <;> [left; right] <;> exact ⟨hs, hd, hp, hpr, hct, hi, h⟩

/-- `cs` if `v` is `unknown`, else nothing. -/
def ifUnknown (v : Value) (cs : List Cut) : Value × List Cut := (v, if v = .unknown then cs else [])

/-- The value of `m` on `B` as `evalBox` computes it, with cuts at the edges of the conditions
that are undecided on `B`, the rule's own conditions first. One pass, so it stays linear in the
size of `m`. Only a guide for where to cut: nothing about it is proved or needed. -/
def Match.cutsVal (B : Box) (m : Match) : Value × List Cut :=
  match m with
  | .srcPrefix a n =>
    ifUnknown (m.evalBox B) [.src (prefixItv a n).1, .src ((prefixItv a n).2 + 1)]
  | .dstPrefix a n =>
    ifUnknown (m.evalBox B) [.dst (prefixItv a n).1, .dst ((prefixItv a n).2 + 1)]
  | .proto q => ifUnknown (m.evalBox B) [.proto q]
  | .dportRange lo hi => ifUnknown (m.evalBox B) [.dport lo.toNat, .dport (hi.toNat + 1)]
  | .ct s => ifUnknown (m.evalBox B) [.ct s]
  | .iif x => ifUnknown (m.evalBox B) [.iif (some x)]
  | .oif x => ifUnknown (m.evalBox B) [.oif (some x)]
  | .not m => let (v, cs) := m.cutsVal B; (vᶜ, cs)
  | .and m₁ m₂ =>
    let (v₂, c₂) := m₂.cutsVal B
    if v₂ = .false then (.false, []) else
      let (v₁, c₁) := m₁.cutsVal B
      ifUnknown (v₁ ⊓ v₂) (c₂ ++ c₁)
  | .or m₁ m₂ =>
    let (v₂, c₂) := m₂.cutsVal B
    if v₂ = .true then (.true, []) else
      let (v₁, c₁) := m₁.cutsVal B
      ifUnknown (v₁ ⊔ v₂) (c₂ ++ c₁)
  | .any | .opaque _ => (m.evalBox B, [])

/-- Where to cut `B` next for `m`: the first cut that splits it. -/
def Match.split? (m : Match) (B : Box) : Option (Box × Box) :=
  (m.cutsVal B).2.findSome? B.split

theorem Match.split?_mem {m : Match} {B B₁ B₂ : Box} {io : Ifaces} {p : Packet}
    (h : m.split? B = some (B₁, B₂)) (hB : B.Mem io p) : B₁.Mem io p ∨ B₂.Mem io p := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  exact B.split_mem hc hB

/-- How many conditions `m` has. Each gives at most two cuts. -/
def Match.atoms : Match → Nat
  | .not m => m.atoms
  | .and m₁ m₂ | .or m₁ m₂ => m₁.atoms + m₂.atoms
  | _ => 1

/-! ## Covering a rule -/

/-- On the box `B`, one of `pre` matches every packet that `r` matches. The box is first cut
by `r`'s own conditions until they split it no further, so the long list `pre` is only looked at
inside `r`'s own region; there, matches that surely miss the box are dropped. `fuel` bounds the
depth of the cutting, not the number of boxes. -/
def coversBox (r : Match) : Nat → List Match → Box → Bool
  | 0, _, _ => false
  | fuel + 1, pre, B =>
    r.evalBox B == .false || B.noCt ||
      match r.split? B with
      | some (B₁, B₂) => coversBox r fuel pre B₁ && coversBox r fuel pre B₂
      | none =>
        let vals := (pre.map fun m => (m, m.evalBox B)).filter (·.2 != .false)
        vals.any (·.2 == .true) ||
          let pre := vals.map (·.1)
          match pre.findSome? (·.split? B) with
          | some (B₁, B₂) => coversBox r fuel pre B₁ && coversBox r fuel pre B₂
          | none => false

theorem coversBox_sound {r : Match} {fuel : Nat} {pre : List Match} {B : Box}
    (h : coversBox r fuel pre B = true) {oracle : Nat → Packet → Bool} {io : Ifaces}
    {p : Packet} (hB : B.Mem io p) (hr : r.eval oracle io p = true) :
    ∃ m ∈ pre, m.eval oracle io p = true := by
  induction fuel generalizing pre B with
  | zero => simp [coversBox] at h
  | succ fuel ih =>
    simp only [coversBox, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · have := r.evalBox_infoLE hB oracle
      rw [h, hr] at this
      contradiction
    · exact absurd hB (Box.not_mem_of_noCt h)
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at h
      exact (r.split?_mem hs hB).elim (ih h.1) (ih h.2)
    -- Every match left in `vals` comes from `pre`.
    have hpre : ∀ m v, (m, v) ∈ (pre.map fun m => (m, m.evalBox B)).filter (·.2 != .false) →
        m ∈ pre ∧ v = m.evalBox B := by
      intro m v hmv
      obtain ⟨⟨m', hm', he⟩, -⟩ := List.mem_filter.mp hmv |>.imp List.mem_map.mp id
      cases he
      exact ⟨hm', rfl⟩
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨m, v⟩, hmv, hv⟩ | h
    · obtain ⟨hm, rfl⟩ := hpre m v hmv
      have := m.evalBox_infoLE hB oracle
      rw [show m.evalBox B = .true from hv] at this
      refine ⟨m, hm, ?_⟩
      cases he : m.eval oracle io p <;> simp_all
    · split at h
      · rename_i hs
        obtain ⟨m', -, hm'⟩ := List.exists_of_findSome?_eq_some hs
        simp only [Bool.and_eq_true] at h
        obtain ⟨m, hm, he⟩ := (m'.split?_mem hm' hB).elim (ih h.1) (ih h.2)
        obtain ⟨⟨m'', v⟩, hmv, rfl⟩ := List.mem_map.mp hm
        exact ⟨m'', (hpre m'' v hmv).1, he⟩
      · contradiction

/-- The rules `pre` cover the rule `r`: one of them matches every packet that `r` matches.
`fuel` bounds how often a box is cut; running out answers `false`. -/
def covers (fuel : Nat) (pre : List Rule) (r : Rule) : Bool :=
  coversBox r.m fuel (pre.map (·.m)) {}

theorem covers_sound {fuel : Nat} {pre : List Rule} {r : Rule} (h : covers fuel pre r = true)
    {oracle : Nat → Packet → Bool} {io : Ifaces} {p : Packet}
    (hr : r.m.eval oracle io p = true) : ∃ r' ∈ pre, r'.m.eval oracle io p = true := by
  obtain ⟨m, hm, he⟩ := coversBox_sound h (Box.mem_univ io p) hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hm
  exact ⟨r', hr', he⟩

/-- Milestone 1.4: a covered rule never decides a packet, so deleting it changes nothing. -/
theorem eval_erase_of_covers {fuel : Nat} {pre : List Rule} {r : Rule}
    (h : covers fuel pre r = true)
    (oracle : Nat → Packet → Bool) (default : Action) (post : List Rule) (io : Ifaces)
    (p : Packet) :
    eval oracle default (pre ++ r :: post) io p = eval oracle default (pre ++ post) io p := by
  have hc : r.m.eval oracle io p = true → ∃ r' ∈ pre, r'.m.eval oracle io p = true :=
    covers_sound h
  clear h
  induction pre with
  | nil =>
    cases hr : r.m.eval oracle io p
    · simp [eval, hr]
    · simpa using hc hr
  | cons q pre ih =>
    simp only [List.cons_append, eval]
    cases hq : q.m.eval oracle io p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih fun hr => ?_
      obtain ⟨r', hr', he⟩ := hc hr
      rcases List.mem_cons.mp hr' with rfl | hr'
      · simp_all
      · exact ⟨r', hr', he⟩
    · rfl

/-- Milestone 1.4: go through the rules in order and flag each one that the rules kept before
it cover. One flag per rule, in order; a flagged rule is not kept. -/
def shadowed (rs : List Rule) : List Bool :=
  go 0 [] rs
where
  /-- `edges` counts the cuts that the kept rules can make, two per condition. -/
  go (edges : Nat) (kept : List Rule) : List Rule → List Bool
    | [] => []
    | r :: rs =>
      let edges' := edges + 2 * r.m.atoms
      -- ponytail: a path cuts at each edge at most once, so `edges' + 1` should be enough fuel,
      -- but that is not proved; running out only answers `false`. To prove it, show that every
      -- cut is at an edge of one of these conditions and that no path cuts at an edge twice.
      if covers (edges' + 1) kept r then true :: go edges kept rs
      else false :: go edges' (kept ++ [r]) rs

/-- The rules whose flag is `false`. -/
def unflagged (rs : List Rule) (flags : List Bool) : List Rule :=
  (rs.zip flags).filterMap fun (r, dead) => if dead then none else some r

@[simp] theorem unflagged_cons_true (r : Rule) (rs : List Rule) (fs : List Bool) :
    unflagged (r :: rs) (true :: fs) = unflagged rs fs := rfl

@[simp] theorem unflagged_cons_false (r : Rule) (rs : List Rule) (fs : List Bool) :
    unflagged (r :: rs) (false :: fs) = r :: unflagged rs fs := rfl

/-- Milestone 1.4: deleting every rule that `shadowed` flags changes no decision, whatever the
oracle. -/
theorem eval_unflagged_shadowed (oracle : Nat → Packet → Bool) (default : Action)
    (rs : List Rule) (io : Ifaces) (p : Packet) :
    eval oracle default (unflagged rs (shadowed rs)) io p = eval oracle default rs io p := by
  suffices ∀ edges kept,
      eval oracle default (kept ++ unflagged rs (shadowed.go edges kept rs)) io p =
        eval oracle default (kept ++ rs) io p from this 0 []
  induction rs with
  | nil => simp [shadowed.go, unflagged]
  | cons r rs ih =>
    intro edges kept
    unfold shadowed.go
    dsimp only
    split
    · rw [unflagged_cons_true, ih, eval_erase_of_covers ‹_›]
    · simpa using ih _ (kept ++ [r])

/-! ## Examples -/

/-- The two halves of `192.168.1.0/24` are accepted, so the drop for the whole `/24` never
fires, though neither half covers it alone. -/
def halves : List Rule :=
  [ ⟨.srcPrefix (ipv4 192 168 1 0) 25, .accept⟩,
    ⟨.srcPrefix (ipv4 192 168 1 128) 25, .accept⟩,
    ⟨.srcPrefix (ipv4 192 168 1 0) 24, .drop⟩ ]

example : shadowed halves = [false, false, true] := by decide

/-- Rule 0 matches nothing. Rules 1 and 2 split TCP by port, so rules 3 and 4 never fire; rule 4
is still covered after rule 3 is dropped. Rule 5 needs the oracle, and rule 6 comes after it. -/
def mixed : List Rule :=
  [ ⟨.and (.proto 17#8) (.proto 6#8), .accept⟩,
    ⟨.and (.proto 6#8) (.dportRange 0#16 1023#16), .accept⟩,
    ⟨.and (.proto 6#8) (.dportRange 1024#16 65535#16), .drop⟩,
    ⟨.proto 6#8, .accept⟩,
    ⟨.and (.proto 6#8) (.opaque 0), .drop⟩,
    ⟨.opaque 0, .accept⟩,
    ⟨.not (.proto 6#8), .drop⟩ ]

example : shadowed mixed = [true, false, false, true, true, false, false] := by decide

-- The other fields: in each list, the earlier rules together cover the last one.
example : shadowed [⟨.dstPrefix (ipv4 10 0 0 0) 9, .accept⟩,
    ⟨.dstPrefix (ipv4 10 128 0 0) 9, .drop⟩, ⟨.dstPrefix (ipv4 10 0 0 0) 8, .accept⟩] =
    [false, false, true] := by decide
example : shadowed [⟨.ct .new, .accept⟩, ⟨.ct .established, .accept⟩, ⟨.ct .related, .accept⟩,
    ⟨.ct .invalid, .drop⟩, ⟨.ct .untracked, .drop⟩, ⟨.any, .drop⟩] =
    [false, false, false, false, false, true] := by decide
example : shadowed [⟨.and (.iif "lan0") (.oif "wan0"), .accept⟩,
    ⟨.not (.iif "lan0"), .drop⟩, ⟨.not (.oif "wan0"), .drop⟩, ⟨.any, .accept⟩] =
    [false, false, false, true] := by decide
-- Without a rule for untracked packets, the last rule still decides them.
example : shadowed [⟨.ct .new, .accept⟩, ⟨.ct .established, .accept⟩, ⟨.ct .related, .accept⟩,
    ⟨.ct .invalid, .drop⟩, ⟨.any, .drop⟩] = [false, false, false, false, false] := by decide
/-- Matches nothing, but only cutting at the edges of `10.0.0.0/8` shows that. -/
def never : Match :=
  .and (.srcPrefix (ipv4 10 0 0 0) 8) (.not (.srcPrefix (ipv4 10 0 0 0) 8))

-- Each rule matches nothing. Its right half is decided everywhere and must not hide the edges
-- of its left half.
example : shadowed [⟨.or never (.and .any (.not .any)), .accept⟩,
    ⟨.and never (.or .any .any), .accept⟩] = [true, true] := by decide

end NetSec
