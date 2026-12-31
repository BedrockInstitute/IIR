module

public import IIR.Recursion.Semantics

@[expose] public section

set_option autoImplicit false

/-! Distinguish linearity on standard numbers from decomposition of predecessors in an
arbitrary number domain. A bounded test at each accepted point certifies unique
decoding, so comparisons recover the same coordinates in every number domain. -/
namespace SetLogic.Line
open Test
variable {N : Type}

structure Strict (r : N → N → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  total : ∀ {x y}, x ≠ y → r x y ∨ r y x

def args4 (i j k l : N) : Fin 4 → N := cons i (cons j (PR.args k l))

variable (H : B 2) (E : B 4) (a : Ops N)

def header (k t : N) := H.eval a (PR.args k t)
def edge (k b y x : N) := E.eval a (args4 k b y x)

/-- A direction between distinct numbers wins if it has a hit and the reverse has no
earlier hit. Numerical order breaks a tie at the same stage. -/
def wins (k b y x : N) : Prop :=
  y ≠ x ∧ edge E a k b y x ∧ (a.less y x ∨ ¬ edge E a k b x y) ∧
    ∀ d, a.less d b → ¬ edge E a k d x y

def seen (k t y x : N) := ∃ b, a.less b t ∧ wins E a k b y x

def square (k n t : N) : Prop :=
  (∀ x, a.less x (a.succ n) → ∀ y, a.less y (a.succ n) →
    x ≠ y → seen E a k t x y ∨ seen E a k t y x) ∧
  (∀ x, a.less x (a.succ n) → ∀ y, a.less y (a.succ n) → ∀ z, a.less z (a.succ n) →
    seen E a k t x y → seen E a k t y z → seen E a k t x z)

def unique (k n t u : N) : Prop :=
  ∀ i, a.less i u → ∀ j, a.less j u → ∀ s, a.less s u →
    u = a.join i (a.join j s) → i = k ∧ j = n ∧ s = t

structure g (k n t u : N) : Prop where
  nonzero : u ≠ a.zero
  code : u = a.join k (a.join n t)
  key : a.less k u
  pos : a.less n u
  cost : a.less t u
  only : unique a k n t u
  permit : header H a k t
  block : square E a k n t

def valid (u : N) := ∃ k n t, g H E a k n t u

def before (k m s u l n t v : N) : Prop :=
  a.less k l ∨ k = l ∧ ((m = n ∧ a.less u v) ∨ seen E a k s m n ∨ seen E a k t m n)

def r (u v : N) : Prop :=
  u ≠ a.zero ∧ (v = a.zero ∨
    (v ≠ a.zero ∧ ¬ valid H E a v) ∧ (valid H E a u ∨ a.less u v) ∨
    ∃ k m s l n t, g H E a k m s u ∧ g H E a l n t v ∧ before E a k m s u l n t v)

end SetLogic.Line

/-! Represent order types by strict well-orders on small carriers. Strict order
preservation suffices for monotonicity and gives an order isomorphism when the map is
surjective. -/
namespace SetLogic.Ordinal

structure WO where
  carrier : Type
  lt : carrier → carrier → Prop
  law : Line.Strict lt
  wf : WellFounded lt

universe u v
variable {X : Type u} {Y : Type v} {s : X → X → Prop} {r : Y → Y → Prop}

theorem pull_wf (h : WellFounded r) (f : X → Y)
    (step : ∀ {x x'}, s x x' → r (f x) (f x')) : WellFounded s := by
  have acc (y : Y) : ∀ x, f x = y → Acc s x := by
    induction y using h.induction with
    | h y ih =>
      rintro x rfl
      exact Acc.intro x fun z a => ih _ (step a) z rfl
  exact ⟨fun x => acc _ x rfl⟩

namespace WO
variable {A B C : WO}

def seg (A : WO) (x : A.carrier) : WO where
  carrier := {y // A.lt y x}
  lt a b := A.lt a.val b.val
  law :=
    ⟨fun a => A.law.irrefl a.val, fun p q => A.law.trans p q,
      fun ne => A.law.total (fun e => ne (Subtype.ext e))⟩
  wf := pull_wf A.wf Subtype.val fun r => r

theorem cases (A : WO) (x y : A.carrier) : A.lt x y ∨ x = y ∨ A.lt y x := by
  by_cases h : x = y
  · exact .inr (.inl h)
  exact (A.law.total h).imp id Or.inr

theorem asym (A : WO) {x y : A.carrier} (p : A.lt x y) (q : A.lt y x) : False :=
  A.law.irrefl _ (A.law.trans p q)

theorem first (A : WO) (P : A.carrier → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, A.lt y x → ¬P y := by
  obtain ⟨x, p⟩ := h
  induction x using A.wf.induction with
  | h x ih =>
    by_cases earlier : ∃ y, A.lt y x ∧ P y
    · obtain ⟨y, l, py⟩ := earlier
      exact ih y l py
    exact ⟨x, p, fun y l py => earlier ⟨y, l, py⟩⟩

def Rises (A B : WO) (f : A.carrier → B.carrier) : Prop :=
  ∀ {x y}, A.lt x y → B.lt (f x) (f y)

def Onto (A B : WO) (f : A.carrier → B.carrier) : Prop :=
  ∀ y, ∃ x, f x = y

def Embeds (A B : WO) : Prop := ∃ f, Rises A B f
def Same (A B : WO) : Prop := ∃ f, Rises A B f ∧ Onto A B f
def Below (A B : WO) : Prop := ∃ y, Same A (B.seg y)

theorem Rises.reflect {f : A.carrier → B.carrier} (h : Rises A B f)
    {x y : A.carrier} (p : B.lt (f x) (f y)) : A.lt x y := by
  rcases A.cases x y with l | rfl | l
  · exact l
  · exact (B.law.irrefl _ p).elim
  · exact (B.asym p (h l)).elim

theorem Rises.inject {f : A.carrier → B.carrier} (h : Rises A B f)
    {x y : A.carrier} (e : f x = f y) : x = y := by
  rcases A.cases x y with l | rfl | l
  · exact (B.law.irrefl _ (e ▸ h l)).elim
  · rfl
  · have r := h l
    rw [e] at r
    exact (B.law.irrefl _ r).elim

theorem Rises.nodrop {f : A.carrier → A.carrier} (h : Rises A A f) (x : A.carrier) :
    ¬ A.lt (f x) x := by
  induction x using A.wf.induction with
  | h x ih => exact fun p => ih (f x) p (h p)

theorem Embeds.refl (A : WO) : Embeds A A := ⟨id, fun r => r⟩

theorem Embeds.trans (h : Embeds A B) (k : Embeds B C) : Embeds A C := by
  obtain ⟨f,p⟩ := h
  obtain ⟨g,q⟩ := k
  exact ⟨g ∘ f, fun r => q (p r)⟩

theorem Same.embeds (h : Same A B) : Embeds A B := by
  obtain ⟨f, p, _⟩ := h
  exact ⟨f, p⟩

theorem Same.refl (A : WO) : Same A A := ⟨id, fun r => r, fun y => ⟨y, rfl⟩⟩

theorem Same.symm (h : Same A B) : Same B A := by
  obtain ⟨f, p, q⟩ := h
  let g := fun y => (q y).choose
  have r (y) : f (g y) = y := (q y).choose_spec
  refine ⟨g, ?_, fun x => ⟨f x, p.inject (r (f x))⟩⟩
  intro x y l
  exact p.reflect (by rw [r, r]; exact l)

theorem Same.trans (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨f, p, q⟩ := h
  obtain ⟨g, r, s⟩ := k
  refine ⟨g ∘ f, fun u => r (p u), ?_⟩
  intro z
  obtain ⟨y, rfl⟩ := s z
  obtain ⟨x, rfl⟩ := q y
  exact ⟨x, rfl⟩

end WO
end SetLogic.Ordinal

/-! Compare isomorphisms onto proper initial segments with arbitrary strictly
increasing maps. Strictness follows because a self-embedding of a well-order cannot
lower any point. -/
namespace SetLogic.Ordinal.WO
variable {A B C : WO} {f : A.carrier → B.carrier}

def Down (A B : WO) (f : A.carrier → B.carrier) : Prop :=
  ∀ x y, B.lt y (f x) → ∃ z, f z = y

theorem restrict_iso (h : Rises A B f) (d : Down A B f) (x : A.carrier) :
    Same (A.seg x) (B.seg (f x)) := by
  refine ⟨fun z => ⟨f z.val, h z.property⟩, fun e => h e, ?_⟩
  intro y
  obtain ⟨z,t⟩ := d x y.val y.property
  exact ⟨⟨z, h.reflect (t.symm ▸ y.property)⟩, Subtype.ext t⟩

theorem Same.cut (h : Same A B) (x : A.carrier) : ∃ y, Same (A.seg x) (B.seg y) := by
  obtain ⟨f, p, q⟩ := h
  exact ⟨f x, restrict_iso p (fun _ y _ => q y) x⟩

theorem nested (A : WO) {x : A.carrier} (y : (A.seg x).carrier) :
    Same ((A.seg x).seg y) (A.seg y.val) := by
  refine ⟨fun u => ⟨u.val.val, u.property⟩, fun e => e, ?_⟩
  intro z
  exact ⟨⟨⟨z.val, A.law.trans z.property y.property⟩, z.property⟩, rfl⟩

theorem Below.embeds (p : Below A B) : Embeds A B := by
  obtain ⟨y, h⟩ := p
  exact h.embeds.trans ⟨Subtype.val, fun u => u⟩

theorem Below.no_back (p : Below A B) (h : Embeds B A) : False := by
  obtain ⟨y, t⟩ := p
  obtain ⟨g, k⟩ := h.trans t.embeds
  have r : Rises B B (fun x => (g x).val) := fun e => k e
  exact r.nodrop y (g y).property

theorem Below.left (p : Below B C) (h : Same A B) : Below A C := by
  obtain ⟨z, t⟩ := p
  exact ⟨z, h.trans t⟩

theorem Below.right (p : Below A B) (h : Same B C) : Below A C := by
  obtain ⟨y, t⟩ := p
  obtain ⟨z, q⟩ := h.cut y
  exact ⟨z, t.trans q⟩

theorem lt_seg {x y : A.carrier} (p : A.lt x y) : Below (A.seg x) (A.seg y) :=
  ⟨⟨x,p⟩, (A.nested (x := y) ⟨x,p⟩).symm⟩

theorem seg_lt {x y : A.carrier} (p : Below (A.seg x) (A.seg y)) : A.lt x y := by
  rcases A.cases x y with h | rfl | h
  · exact h
  · exact (p.no_back (.refl _)).elim
  · exact (p.no_back (lt_seg h).embeds).elim

theorem seg_eq {x y : A.carrier} (h : Same (A.seg x) (A.seg y)) : x = y := by
  apply Classical.byContradiction
  intro e
  rcases A.law.total e with p | p
  · exact (lt_seg p).no_back h.symm.embeds
  · exact (lt_seg p).no_back h.embeds

theorem initial (h : Rises A B f) (d : Down A B f) : Same A B ∨ Below A B := by
  by_cases q : Onto A B f
  · exact .inl ⟨f, h, q⟩
  have miss : ∃ y, ¬∃ x, f x = y := Classical.not_forall.mp q
  obtain ⟨y, m, earlier⟩ := B.first _ miss
  have bound (x) : B.lt (f x) y := by
    rcases B.cases (f x) y with p | e | p
    · exact p
    · exact (m ⟨x,e⟩).elim
    · exact (m (d x y p)).elim
  refine .inr ⟨y, fun x => ⟨f x, bound x⟩, fun l => h l, ?_⟩
  intro z
  obtain ⟨x, e⟩ := Classical.byContradiction (earlier z.val z.property)
  exact ⟨x, Subtype.ext e⟩

end SetLogic.Ordinal.WO

/-! Match the strict initial segments below successive points. At a first unmatched
point the other order is isomorphic to the entire segment below that point. -/
namespace SetLogic.Ordinal.WO
variable {A B C : WO}

def Covered (A B : WO) : Prop := ∀ x, ∃ y, Same (A.seg x) (B.seg y)

theorem Covered.compare (p : Covered A B) : Same A B ∨ Below A B := by
  let f := fun x => (p x).choose
  have e (x) : Same (A.seg x) (B.seg (f x)) := (p x).choose_spec
  refine initial (f := f) ?_ ?_
  · intro x y h
    exact seg_lt (((lt_seg h).left (e x).symm).right (e y))
  · intro x y h
    obtain ⟨z, t⟩ := (e x).symm.cut ⟨y,h⟩
    have m : Same (B.seg y) (A.seg z.val) :=
      ((B.nested (x := f x) ⟨y,h⟩).symm.trans t).trans (A.nested z)
    exact ⟨z.val, (seg_eq (m.trans (e z.val))).symm⟩

theorem compare (A B : WO) : Same A B ∨ Below A B ∨ Below B A := by
  by_cases p : Covered A B
  · exact p.compare.imp id Or.inl
  have fail : ∃ x, ¬∃ y, Same (A.seg x) (B.seg y) := Classical.not_forall.mp p
  obtain ⟨x, m, below⟩ := A.first _ fail
  have c : Covered (A.seg x) B := by
    intro u
    obtain ⟨y, e⟩ := Classical.byContradiction (below u.val u.property)
    exact ⟨y, (A.nested u).trans e⟩
  rcases c.compare with h | h
  · exact .inr (.inr ⟨x,h.symm⟩)
  · exact (m h).elim

theorem Embeds.cases (h : Embeds A B) : Same A B ∨ Below A B := by
  rcases compare A B with p | p | p
  · exact .inl p
  · exact .inr p
  · exact (p.no_back h).elim

theorem mutual_iso (h : Embeds A B) (k : Embeds B A) : Same A B :=
  h.cases.resolve_right fun p => p.no_back k

theorem Below.iff (A B : WO) : Below A B ↔ ¬ Embeds B A := by
  refine ⟨fun p => p.no_back, fun h => ?_⟩
  rcases compare A B with p | p | p
  · exact (h p.symm.embeds).elim
  · exact p
  · exact (h p.embeds).elim

end SetLogic.Ordinal.WO

/-! Quotient well-orders by isomorphism. A strictly increasing map witnesses ≤ and an
isomorphism onto a proper initial segment witnesses <. -/
namespace SetLogic.Ordinal

def eqv : Setoid WO where
  r := WO.Same
  iseqv := ⟨WO.Same.refl, fun p => p.symm, fun p q => p.trans q⟩

def Ord : Type 1 := Quotient eqv

def typeOf (A : WO) : Ord := Quotient.mk eqv A

theorem eq_type {A B : WO} : typeOf A = typeOf B ↔ WO.Same A B :=
  ⟨Quotient.exact (s := eqv), Quotient.sound (s := eqv)⟩

theorem exists_type (α : Ord) : ∃ A, typeOf A = α := Quotient.exists_rep (s := eqv) α

noncomputable def representative (α : Ord) : WO := (exists_type α).choose

theorem represented (α : Ord) : typeOf (representative α) = α :=
  (exists_type α).choose_spec

instance : LE Ord where
  le x y := Quotient.liftOn₂ (s₁ := eqv) (s₂ := eqv) x y WO.Embeds (by
    intro A B C D p q
    change WO.Same A C at p
    change WO.Same B D at q
    exact propext ⟨fun u => (p.symm.embeds.trans u).trans q.embeds,
      fun v => (p.embeds.trans v).trans q.symm.embeds⟩)

instance : LT Ord where
  lt x y := Quotient.liftOn₂ (s₁ := eqv) (s₂ := eqv) x y WO.Below (by
    intro A B C D p q
    change WO.Same A C at p
    change WO.Same B D at q
    exact propext ⟨fun u => (u.left p.symm).right q, fun v => (v.left p).right q.symm⟩)

theorem le_type {A B : WO} : typeOf A ≤ typeOf B ↔ WO.Embeds A B := Iff.rfl
theorem lt_type {A B : WO} : typeOf A < typeOf B ↔ WO.Below A B := Iff.rfl

variable {α β γ : Ord}

theorem le_refl (α : Ord) : α ≤ α := by
  obtain ⟨A, rfl⟩ := exists_type α
  exact WO.Embeds.refl A

theorem le_trans (a : α ≤ β) (b : β ≤ γ) : α ≤ γ := by
  obtain ⟨A,rfl⟩ := exists_type α
  obtain ⟨B,rfl⟩ := exists_type β
  obtain ⟨C,rfl⟩ := exists_type γ
  exact (le_type.mp a).trans (le_type.mp b)

theorem le_antisymm (a : α ≤ β) (b : β ≤ α) : α = β := by
  obtain ⟨A,rfl⟩ := exists_type α
  obtain ⟨B,rfl⟩ := exists_type β
  exact eq_type.mpr (WO.mutual_iso a b)

theorem trichotomy (α β : Ord) : α < β ∨ α = β ∨ β < α := by
  obtain ⟨A,rfl⟩ := exists_type α
  obtain ⟨B,rfl⟩ := exists_type β
  rcases WO.compare A B with e | t | u
  · exact .inr (.inl (eq_type.mpr e))
  · exact .inl t
  · exact .inr (.inr u)

theorem lt_not_ge : α < β ↔ ¬ β ≤ α := by
  obtain ⟨A,rfl⟩ := exists_type α
  obtain ⟨B,rfl⟩ := exists_type β
  exact WO.Below.iff A B

theorem lt_le (a : α < β) : α ≤ β := by
  obtain ⟨A,rfl⟩ := exists_type α
  obtain ⟨B,rfl⟩ := exists_type β
  exact (lt_type.mp a).embeds

theorem le_of_not_gt (a : ¬β < α) : α ≤ β :=
  Classical.byContradiction (fun n => a (lt_not_ge.mpr n))

theorem le_lt (a : α ≤ β) (b : β < γ) : α < γ :=
  lt_not_ge.mpr fun p => lt_not_ge.mp b (le_trans p a)

theorem lt_of_le (a : α < β) (b : β ≤ γ) : α < γ :=
  lt_not_ge.mpr fun p => lt_not_ge.mp a (le_trans b p)

theorem lt_trans (a : α < β) (b : β < γ) : α < γ := le_lt (lt_le a) b

theorem irrefl (α : Ord) : ¬α < α := fun n => lt_not_ge.mp n (le_refl _)

end SetLogic.Ordinal
