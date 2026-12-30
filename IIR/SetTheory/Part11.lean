import IIR.SetTheory.Part10

set_option autoImplicit false

section
/-! 将标准侧线性与任意数域上的前驱分解分开。
    每个通过的点自带唯一解码的有界核验，故任意数域均可沿比较取回同一组坐标。 -/
namespace SetLogic.Line
open Test
variable {N : Type}

structure Strict (r : N → N → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  total : ∀ {x y}, x ≠ y → r x y ∨ r y x

end SetLogic.Line

end

section
/-! 用小载体上的严格良序表示序型。单调性只要求严格保序，满射时即得顺序同构。 -/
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

end

section
/-! 真初段比较与一般严格保序映射。严格性来自自嵌入不能压低任何点。 -/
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

end

section
/-! 匹配每个点之前的真初段。初次失配若发生，另一序恰同构于此处的真初段。 -/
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

end

section
/-! 良序模同构。小于等于由任意严格保序映射给出，小于由真初段同构给出。 -/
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

end

section
/-! 良序上的每个点对应它之前的段。点与严格较小的序型一一对应，整个序型类的严格关系也良基。 -/
namespace SetLogic.Ordinal

def rank (A : WO) (x : A.carrier) : Ord := typeOf (A.seg x)

variable {A : WO} {x y : A.carrier} {α : Ord}

theorem rank_lt_rank : rank A x < rank A y ↔ A.lt x y :=
  ⟨WO.seg_lt, WO.lt_seg⟩

theorem rank_lt (A : WO) (x : A.carrier) : rank A x < typeOf A :=
  lt_type.mpr ⟨x, WO.Same.refl _⟩

theorem realize (p : α < typeOf A) : ∃ x, α = rank A x := by
  obtain ⟨B, rfl⟩ := exists_type α
  obtain ⟨x, e⟩ := lt_type.mp p
  exact ⟨x, eq_type.mpr e⟩

theorem rank_rank (z : (A.seg x).carrier) : rank (A.seg x) z = rank A z.val :=
  eq_type.mpr (A.nested z)

theorem rank_acc (A : WO) (x : A.carrier) : Acc (fun α β : Ord => α < β) (rank A x) := by
  induction x using A.wf.induction with
  | h x ih =>
    apply Acc.intro
    intro β p
    obtain ⟨y, e⟩ := realize (A := A.seg x) p
    rw [e, rank_rank]
    exact ih y.val y.property

theorem wellFounded : WellFounded (fun α β : Ord => α < β) := by
  constructor
  intro α
  obtain ⟨A, rfl⟩ := exists_type α
  apply Acc.intro
  intro β p
  obtain ⟨x, rfl⟩ := realize p
  exact rank_acc A x

end SetLogic.Ordinal

end

section
/-! 小族的全部有点初段按同构去重。商的载体仍在原宇宙，用前段的序型比较，保留每一项的全部早段。 -/
namespace SetLogic.Ordinal.Merge

variable {I : Type} (W : I → WO)
abbrev Occurrence := Σ i, (W i).carrier

def key (p : Occurrence W) : Ord := rank (W p.1) p.2

def alike : Setoid (Occurrence W) where
  r p q := key W p = key W q
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def Point : Type := Quotient (alike W)

def put (i : I) (x : (W i).carrier) : Point W :=
  Quotient.mk (alike W) ⟨i,x⟩

def val : Point W → Ord :=
  Quotient.lift (s := alike W) (key W) (fun _ _ h => h)

theorem value (i : I) (x : (W i).carrier) : val W (put W i x) = rank (W i) x := rfl

theorem inj {p q : Point W} (e : val W p = val W q) : p = q := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := alike W) p
  obtain ⟨y,rfl⟩ := Quotient.exists_rep (s := alike W) q
  exact Quotient.sound (s := alike W) e

theorem origin (p : Point W) : ∃ i x, p = put W i x := by
  obtain ⟨⟨i,x⟩,rfl⟩ := Quotient.exists_rep (s := alike W) p
  exact ⟨i,x,rfl⟩

def order : WO where
  carrier := Point W
  lt x y := val W x < val W y
  law := by
    refine ⟨fun x => irrefl _, fun h k => lt_trans h k, ?_⟩
    intro x y ne
    rcases trichotomy (val W x) (val W y) with l | e | l
    · exact .inl l
    · exact (ne (inj W e)).elim
    · exact .inr l
  wf := pull_wf wellFounded (val W) (fun h => h)

theorem rising (i : I) : WO.Rises (W i) (order W) (put W i) :=
  fun h => rank_lt_rank.mpr h

theorem initial (i : I) : WO.Down (W i) (order W) (put W i) := by
  intro x y p
  change val W y < typeOf ((W i).seg x) at p
  obtain ⟨z,e⟩ := realize p
  rw [rank_rank] at e
  exact ⟨z.val, inj W e.symm⟩

theorem rank_eq (p : Point W) : rank (order W) p = val W p := by
  obtain ⟨i,x,rfl⟩ := origin W p
  exact eq_type.mpr (WO.restrict_iso (rising W i) (initial W i) x).symm

theorem earlier (α : Ord) : α < typeOf (order W) ↔ ∃ i, α < typeOf (W i) := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := realize h
    obtain ⟨i,x,rfl⟩ := origin W p
    rw [rank_eq, value]
    exact ⟨i,rank_lt _ _⟩
  · rintro ⟨i,h⟩
    exact lt_of_le h (le_type.mpr ⟨_, rising W i⟩)

end SetLogic.Ordinal.Merge

end

section
/-! 任意小族的上确界，含空族。严格前段是原各严格前段的并，因此满足最小上界泛性质。 -/
namespace SetLogic.Ordinal

variable {I : Type} {α β γ : Ord}

noncomputable def sup (F : I → Ord) : Ord :=
  typeOf (Merge.order (fun i => representative (F i)))

theorem lt_sup {F : I → Ord} : α < sup F ↔ ∃ i, α < F i := by
  unfold sup
  rw [Merge.earlier]
  simp only [represented]

theorem le_sup (F : I → Ord) (i : I) : F i ≤ sup F :=
  le_of_not_gt (fun p => irrefl _ (lt_sup.mpr ⟨i,p⟩))

theorem sup_le {F : I → Ord} (h : ∀ i, F i ≤ α) : sup F ≤ α := by
  apply le_of_not_gt
  intro p
  obtain ⟨i, e⟩ := lt_sup.mp p
  exact lt_not_ge.mp e (h i)

end SetLogic.Ordinal

end

section
/-! 对固定的基例和步函数，核验内部递归记录。用实际的集合行作见证，不假定数域标准。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

variable {r : (Fin n → Digits M w) → Digits M w}
  {g : (Fin (n+2) → Digits M w) → Digits M w}

def TraceLine (r : (Fin n → Digits M w) → Digits M w)
    (g : (Fin (n+2) → Digits M w) → Digits M w) (R : D)
    (i : Digits M w) (v : Fin n → Digits M w) (a : Digits M w) :=
  (i = f.zero ∧ r v = a) ∨ ∃ j b, f.succ j = i ∧ f.At R (cons j v) b ∧ g (cons j (cons b v)) = a

def Trace (r : (Fin n → Digits M w) → Digits M w)
    (g : (Fin (n+2) → Digits M w) → Digits M w) (R : D) :=
  ∀ i v a, f.At R (cons i v) a → f.TraceLine r g R i v a

def Computes (r : (Fin n → Digits M w) → Digits M w)
    (g : (Fin (n+2) → Digits M w) → Digits M w)
    (i : Digits M w) (v : Fin n → Digits M w) (a : Digits M w) :=
  ∃ R, f.Trace r g R ∧ f.At R (cons i v) a

omit f in
theorem cons_avail {i : X → Digits M w} {v : X → Fin n → Digits M w}
    (hi : s.available (fun x => (i x).val)) (hv : ∀ j, s.available (fun x => (v x j).val)) :
    ∀ j, s.available (fun x => (cons (i x) (v x) j).val) := by
  intro j
  cases j using Fin.cases with
  | zero => exact hi
  | succ j => simp only [cons_succ]; exact hv _

theorem atCons {R : X → D} {i a : X → Digits M w} {v : X → Fin n → Digits M w}
    (p : s.available R) (hi : s.available (fun x => (i x).val))
    (hv : ∀ j, s.available (fun x => (v x j).val)) (ha : s.available (fun x => (a x).val)) :
    Express M c s (fun x => f.At (R x) (cons (i x) (v x)) (a x)) :=
  f.at_def (v := fun x => cons (i x) (v x)) (b := a) p (cons_avail hi hv) ha

theorem line_exp (hr : Numeric M w r) (hg : Numeric M w g)
    {R : X → D} {i a : X → Digits M w} {v : X → Fin n → Digits M w}
    (p : s.available R) (hi : s.available (fun x => (i x).val))
    (hv : ∀ j, s.available (fun x => (v x j).val)) (ha : s.available (fun x => (a x).val)) :
    Express M .bounded s (fun x => f.TraceLine r g (R x) (i x) (v x) (a x)) := by
  unfold TraceLine
  apply Express.or
  · exact (f.zero_expr (v := i) hi).and (hr v a hv ha)
  · apply Express.bex
    apply Express.bex
    apply Express.and
    · apply f.succ_expr
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Scope.extend_prev _ (Scope.extend_prev _ hi)
    apply Express.and
    · apply f.atCons
      · exact Scope.extend_prev _ (Scope.extend_prev _ p)
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact fun j => Scope.extend_prev _ (Scope.extend_prev _ (hv j))
      · exact Scope.extend_last _ _
    · apply hg
      · apply cons_avail
        · exact Scope.extend_prev _ (Scope.extend_last _ _)
        · apply cons_avail
          · exact Scope.extend_last _ _
          · exact fun j => Scope.extend_prev _ (Scope.extend_prev _ (hv j))
      · exact Scope.extend_prev _ (Scope.extend_prev _ ha)

theorem trace_exp (hr : Numeric M w r) (hg : Numeric M w g)
    {R : X → D} (p : s.available R) :
    Express M .bounded s (fun x => f.Trace r g (R x)) := by
  unfold Trace
  apply Express.ball
  apply Express.everyVec
  apply Express.ball
  apply Express.imp
  · apply f.atCons
    · exact Scope.extend_prev _ ((Scope.before _ _ _ n) (Scope.extend_prev _ p))
    · exact Scope.extend_prev _ ((Scope.before _ _ _ n) (Scope.extend_last _ _))
    · exact fun j => Scope.extend_prev _ (Scope.coordinate _ j)
    · exact Scope.extend_last _ _
  · apply f.line_exp hr hg
    · exact Scope.extend_prev _ ((Scope.before _ _ _ n) (Scope.extend_prev _ p))
    · exact Scope.extend_prev _ ((Scope.before _ _ _ n) (Scope.extend_last _ _))
    · exact fun j => Scope.extend_prev _ (Scope.coordinate _ j)
    · exact Scope.extend_last _ _

theorem computes_exp (hr : Numeric M w r) (hg : Numeric M w g)
    {i a : X → Digits M w} {v : X → Fin n → Digits M w}
    (hi : s.available (fun x => (i x).val))
    (hv : ∀ j, s.available (fun x => (v x j).val)) (ha : s.available (fun x => (a x).val)) :
    Express M .unbounded s (fun x => f.Computes r g (i x) (v x) (a x)) := by
  letI := f.kp.nonempty
  unfold Computes
  apply Express.ex
  apply Express.and
  · exact (f.trace_exp hr hg (Scope.extend_last _ _)).pure
  · apply f.atCons
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ hi
    · exact fun j => Scope.extend_prev _ (hv j)
    · exact Scope.extend_prev _ ha

variable {i j a b : Digits M w} {v : Fin n → Digits M w} {R S : D}

theorem insert_line (hr : f.Trace r g R) (u : f.TraceLine r g R i v a) :
    f.Computes r g i v a := by
  obtain ⟨S,t⟩ := f.plus (f.pack (cons i v) a) R
  have larger {k : Digits M w} {x : Fin n → Digits M w} {y : Digits M w}
      (h : f.TraceLine r g R k x y) : f.TraceLine r g S k x y := by
    rcases h with p|⟨l,z,e,h,q⟩
    · exact .inl p
    · exact .inr ⟨l,z,e,(t _).mpr (.inl h),q⟩
  refine ⟨S,?_,(t _).mpr (.inr rfl)⟩
  intro k x y h
  rcases (t _).mp h with p|p
  · exact larger (hr _ _ _ p)
  · obtain ⟨e,rfl⟩ := f.pack_unique (x := cons k x) (y := y) p
    have ki : k = i := congrFun e 0
    have xv : x = v := funext fun l => by simpa only [cons_succ] using congrFun e l.succ
    rw [ki,xv]
    exact larger u

theorem computes_zero (r : (Fin n → Digits M w) → Digits M w)
    (g : (Fin (n+2) → Digits M w) → Digits M w) (x : Fin n → Digits M w) :
    f.Computes r g f.zero x (r x) :=
  f.insert_line (R := f.zero.val) (fun _ _ _ h => (f.emp _ h).elim) (.inl ⟨rfl,rfl⟩)

theorem computes_step (p : f.Computes r g i v a) :
    f.Computes r g (f.succ i) v (g (cons i (cons a v))) := by
  obtain ⟨R,t,u⟩ := p
  exact f.insert_line t (.inr ⟨_,_,rfl,u,rfl⟩)

theorem computes_total (hr : Numeric M w r) (hg : Numeric M w g)
    (v : Fin n → Digits M w) (i : Digits M w) : ∃ a, f.Computes r g i v a := by
  let P (j : Digits M w) := ∃ a, f.Computes r g j v a
  have d : Express M .unbounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.bex
    apply f.computes_exp hr hg
    · exact Scope.extend_prev _ (Scope.only _)
    · exact fun _ => Scope.const _ _
    · exact Scope.extend_last _ _
  exact f.induction d ⟨_,f.computes_zero r g v⟩
    (fun _ ⟨_,u⟩ => ⟨_,f.computes_step u⟩) i

theorem computes_unique (hr : Numeric M w r) (hg : Numeric M w g)
    (p : f.Computes r g i v a) (q : f.Computes r g i v b) : a = b := by
  let P (j : Digits M w) :=
    ∀ a b, f.Computes r g j v a → f.Computes r g j v b → a = b
  have d : Express M .unbounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.ball
    apply Express.ball
    apply Express.imp
    · apply f.computes_exp hr hg
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
      · exact fun _ => Scope.const _ _
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
    apply Express.imp
    · apply f.computes_exp hr hg
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
      · exact fun _ => Scope.const _ _
      · exact Scope.extend_last _ _
    · simp only [Subtype.ext_iff]
      exact Express.eq f.ext (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
  suffices ∀ j, P j from this i a b p q
  apply f.induction d
  · rintro x y ⟨R,r,l⟩ ⟨S,s,j⟩
    rcases r _ _ _ l with ⟨_,u⟩|⟨t,_,e,_⟩
    · rcases s _ _ _ j with ⟨_,k⟩|⟨t,_,e,_⟩
      · exact u.symm.trans k
      · exact (f.succ_ne_zero _ e).elim
    · exact (f.succ_ne_zero _ e).elim
  · rintro j ih x y ⟨R,t,l⟩ ⟨S,s,u⟩
    rcases t _ _ _ l with ⟨e,_⟩|⟨k,p,e,kp,vp⟩
    · exact (f.succ_ne_zero _ e).elim
    rcases s _ _ _ u with ⟨e,_⟩|⟨m,q,e',mq,vq⟩
    · exact (f.succ_ne_zero _ e).elim
    obtain rfl := f.succ_inj e
    obtain rfl := f.succ_inj e'
    have eq := ih p q ⟨_,t,kp⟩ ⟨_,s,mq⟩
    exact vp.symm.trans (eq.symm ▸ vq)

end
end Frame
end SetLogic.PR

end
