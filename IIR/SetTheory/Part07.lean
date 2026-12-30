import IIR.SetTheory.Part06

set_option autoImplicit false

section
/-! 内部自然数的集合归纳只准用于可定义公式，包括给出的非标准模型和带参数情形。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w B : D} {s : Scope D X} {t : Scope D Y} {u : X → D}

theorem Scope.only (z : X → D) : (Scope.one z).available z := .inl rfl

theorem Scope.chain {r : Scope D Z} {i : Y → X} {j : Z → Y}
    (a : s.map t i) (b : t.map r j) : s.map r (i ∘ j) := fun {_} v => b (a v)

theorem Express.finite {P : Fin n → X → Prop} (d : ∀ i, Express M c s (P i)) (b : D) :
    Express M c s (fun x => ∀ i, P i x) := by
  induction n with
  | zero =>
    exact ((Express.mem (M := M) (c := c) (s.const b) (s.const b)).imp
      (.mem (s.const b) (s.const b))).transport fun _ => ⟨fun _ i => Fin.elim0 i,fun _ h => h⟩
  | succ n ih =>
    refine ((d 0).and (ih (fun i => d i.succ))).transport ?_
    intro x
    constructor
    · rintro ⟨a,f⟩ i
      cases i using Fin.cases with
      | zero => exact a
      | succ i => exact f i
    · exact fun h => ⟨h _,fun _ => h _⟩

theorem Express.apply {P : Formula.Rel n} (p : Defines c P)
    (e : Extensional M) (ρ : Fin n → X → D) (r : ∀ i, s.available (ρ i)) :
    Express M c s (fun x => P D M (fun i => ρ i x)) :=
  ⟨n,ρ,r,p.form,p.valid,fun _ => p.spec M e _⟩

theorem Express.ord {v r : X → D} (e : Extensional M)
    (a : s.available u) (b : s.available v) (d : s.available r) :
    Express M c s (fun x => ordered M.mem (u x) (v x) (r x)) := by
  apply Express.apply (Formula.dPair c) e (cons u (args v r))
  intro i
  cases i using Fin.cases with
  | zero => exact a
  | succ i =>
    cases i using Fin.cases with
    | zero => exact b
    | succ i =>
      cases i using Fin.cases with
      | zero => exact d
      | succ j => exact Fin.elim0 j

theorem Express.on_digits {p : Digits M B → Prop}
    (a : Express M c (Scope.one Subtype.val) p) (k : KPRules M) :
    (∀ x : Digits M B, (∀ y : Digits M B, M.mem y.val x.val → p y) → p x) → ∀ x, p x := by
  obtain ⟨n,ρ,A,b,f⟩ := a.expose B
  intro step x
  have ind := k.induction (SetLogic.imp (.mem 0 1) (ren (up Fin.succ) A))
    (Pure.imp .pos (b.isPure.rename _)) (cons B ρ)
  have e (x : Digits M B) :
      Sat M (cons x.val (cons B ρ)) (ren (up Fin.succ) A) ↔ p x := by
    rw [sat_ren]
    have h : cons x.val (cons B ρ) ∘ up Fin.succ = cons x.val ρ := by
      funext i
      cases i using Fin.cases <;> simp [up]
    rw [h]
    exact f _
  apply (e x).mp
  suffices r : ∀ t, M.mem t B → Sat M (cons t (cons B ρ)) (ren (up Fin.succ) A) from r _ x.property
  simp only [SetInd,sat_imp,Sat] at ind
  apply ind
  intro t ih ht
  apply (e ⟨t,ht⟩).mpr
  exact step ⟨t,ht⟩ fun y hy => (e y).mp (ih y.val hy y.property)

namespace Frame
variable (f : Frame M w)
noncomputable section
include f
def zero : Digits M w := ⟨f.nat.first.choose,f.nat.first.choose_spec.1⟩
def succ (i : Digits M w) : Digits M w :=
  ⟨(f.nat.closed _ i.property).choose,(f.nat.closed _ i.property).choose_spec.1⟩
theorem emp : Seven.Graph.empty M.mem f.zero.val := f.nat.first.choose_spec.2
theorem follows (i : Digits M w) : Follows M i.val (f.succ i).val :=
  (f.nat.closed _ i.property).choose_spec.2

theorem no_self (x : D) : ¬M.mem x x :=
  (Express.mem (c := .bounded) (M := M) (Scope.only id) (Scope.only id)).not.induction f.kp
    (fun y ih h => ih y h h) x

theorem eq {x y : D} (s : same M.mem x y) : x = y :=
  f.ext _ _ fun z => ⟨s.1 z,s.2 z⟩

theorem no_cycle {x y : Digits M w} (a : M.mem x.val y.val) : ¬ M.mem y.val x.val :=
  fun b => f.no_self _ (f.nat.hereditary _ y.property a b)

theorem below {i j : Digits M w} : M.mem i.val (f.succ j).val ↔ M.mem i.val j.val ∨ i = j := by
  constructor
  · intro h
    exact ((f.follows j).2.2 _ h).imp_right Subtype.ext
  · rintro (g|rfl)
    · exact (f.follows j).2.1 _ g
    · exact (f.follows i).1

theorem succ_ne_zero (i : Digits M w) : f.succ i ≠ f.zero := by
  intro e
  have h := (f.follows i).1
  rw [e] at h
  exact f.emp _ h

theorem succ_inj {i j : Digits M w} (e : f.succ i = f.succ j) : i = j := by
  have x := (f.follows i).1
  have y := (f.follows j).1
  rw [e] at x
  rw [← e] at y
  rcases f.below.mp x with u|u
  · exact ((f.below.mp y).resolve_left (f.no_cycle u)).symm
  · exact u

theorem eq_zero {i : Digits M w} (v : Seven.Graph.empty M.mem i.val) : i = f.zero :=
  Subtype.ext (f.ext _ _ fun z => ⟨fun a => (v _ a).elim,fun a => (f.emp z a).elim⟩)

theorem eq_succ {i j : Digits M w} (p : Follows M i.val j.val) : j = f.succ i := by
  apply Subtype.ext
  apply f.ext
  intro z
  constructor
  · intro h
    rcases p.2.2 z h with u|rfl
    · exact (f.follows i).2.1 _ u
    · exact (f.follows i).1
  · intro h
    rcases (f.follows i).2.2 z h with u|rfl
    · exact p.2.1 _ u
    · exact p.1

theorem cases (i : Digits M w) : i = f.zero ∨ ∃ j, i = f.succ j := by
  rcases f.nat.cases _ i.property with p|⟨j,v,g⟩
  · exact .inl (f.eq_zero p)
  · exact .inr ⟨⟨j,f.nat.trans i.property v⟩,f.eq_succ g⟩

theorem induction {P : Digits M w → Prop} (s : Express M c (Scope.one Subtype.val) P)
    (b : P f.zero) (g : ∀ i, P i → P (f.succ i)) : ∀ i, P i := by
  apply s.on_digits f.kp
  intro i ih
  rcases f.cases i with rfl|⟨j,rfl⟩
  · exact b
  · exact g j (ih j (f.follows j).1)
end
end Frame
end SetLogic.PR

end

section
/-! 在一个实际模型中量化有界坐标和有限向量。任意集合参数均须先已有名字。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {s : Scope D X} {t : Scope D Y} {w : D}

theorem Scope.ident (s : Scope D X) : s.map s id := fun {_} u => u

theorem Express.some {p : X → D → Prop} {v : X → D} (b : s.available v) [Nonempty D]
    (a : Express M c (s.extend id) (fun y => p y.1 y.2)) :
    Express M c s (fun x => ∃ z, M.mem z (v x) ∧ p x z) := by
  obtain ⟨n,ρ,u,A,t,r⟩ := a.pop (Classical.choice (inferInstance : Nonempty D))
  let j : Ren (n+1) (n+2) := up Fin.succ
  refine ⟨n+1,cons v ρ,?_,SetLogic.bex 0 (ren j A),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact b
    | succ i => rw [cons_succ]; exact u _
  · cases c
    · exact Matrix.some (Matrix.rename t j)
    · exact Pure.some (.both .pos (Pure.rename t j))
  · intro x
    rw [sat_bex]
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    rw [sat_ren]
    have e : cons y (fun i => cons v ρ i x) ∘ j =
        cons y (fun i => ρ i x) := by
      funext i
      cases i using Fin.cases <;> simp [j,up]
    rw [e]
    exact r (x,y)

theorem Express.every {p : X → D → Prop} {v : X → D} (b : s.available v) [Nonempty D]
    (a : Express M c (s.extend id) (fun y => p y.1 y.2)) :
    Express M c s (fun x => ∀ z, M.mem z (v x) → p x z) :=
  (Express.some (p := fun x z => ¬ p x z) b a.not).not.transport fun _ => by simp

def Scope.vector (s : Scope D X) (w : D) (M : Model D) (n : Nat) :
    Scope D (X × (Fin n → Digits M w)) where
  available v :=
    (∃ a, s.available a ∧ ∀ y, v y = a y.1) ∨ (∃ i, ∀ y, v y = (y.2 i).val)
  const x := .inl ⟨_,s.const x,fun _ => rfl⟩

theorem Scope.before (s : Scope D X) (w : D) (M : Model D) (n : Nat) :
    s.map (s.vector w M n) Prod.fst :=
  fun {_} a => .inl ⟨_,a,fun _ => rfl⟩

theorem Scope.coordinate (s : Scope D X) (i : Fin n) :
    (s.vector w M n).available (fun x => (x.2 i).val) :=
  .inr ⟨i,fun _ => rfl⟩

theorem Scope.vecmap {V : Y → Fin n → Digits M w} {π : Y → X} (a : s.map t π)
    (b : ∀ i, t.available (fun y => (V y i).val)) :
    (s.vector w M n).map t (fun y => (π y,V y)) := by
  rintro u (⟨v,h,e⟩|⟨i,e⟩)
  · rw [show u = (fun y => v y.1) from funext e]
    exact a h
  · rw [show u = (fun y => (y.2 i).val) from funext e]
    exact b i

theorem vec_eta {α : Type} (v : Fin (n+1) → α) : cons (v 0) (fun i => v i.succ) = v := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Express.someVec {P : X → (Fin n → Digits M w) → Prop}
    (a : Express M c (s.vector w M n) (fun y => P y.1 y.2)) :
    Express M c s (fun x => ∃ v, P x v) := by
  induction n generalizing X with
  | zero =>
    refine (a.reindex (Scope.vecmap (V := fun _ => Fin.elim0) s.ident
      (fun i => Fin.elim0 i))).transport ?_
    intro x
    exact ⟨fun h => ⟨_,h⟩, fun ⟨v,h⟩ => (show v = Fin.elim0 from
      funext fun i => Fin.elim0 i) ▸ h⟩
  | succ n ih =>
    let t := s.extend (Subtype.val : Digits M w → D)
    let p := t.vector w M n
    let q (x : (X × Digits M w) × (Fin n → Digits M w)) := cons x.1.2 x.2
    have h : s.map p (fun x => x.1.1) :=
      Scope.chain (s.pull _ _) (t.before w M n)
    have m (i : Fin (n+1)) : p.available (fun x => (q x i).val) := by
      cases i using Fin.cases with
      | zero => exact (t.before w M n) (s.extend_last Subtype.val)
      | succ i =>
        simp only [q,cons_succ]
        exact t.coordinate i
    have r := ih (s := t) (P := fun y v => P y.1 (cons y.2 v))
      (a.reindex (Scope.vecmap (V := q) h m))
    refine (Express.bex (p := fun x y => ∃ v, P x (cons y v)) r).transport ?_
    intro x
    constructor
    · rintro ⟨y,z,f⟩
      exact ⟨_,f⟩
    · rintro ⟨v,g⟩
      exact ⟨v 0,fun i => v i.succ,by rw [vec_eta]; exact g⟩

theorem Express.everyVec {P : X → (Fin n → Digits M w) → Prop}
    (a : Express M c (s.vector w M n) (fun y => P y.1 y.2)) :
    Express M c s (fun x => ∀ v, P x v) :=
  (Express.someVec (P := fun x z => ¬P x z) a.not).not.transport fun _ => by simp

end SetLogic.PR

end

section
/-! 在 KP 中逐层取得元组的上包。图上多余的元素不参与读数。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

theorem paired (x y : D) : ordered M.mem (f.pair x y) x y :=
  (Horn.modelStock f.kp).paired x y

theorem pair_iff {x y t : D} : ordered M.mem t x y ↔ t = f.pair x y := by
  constructor
  · intro p
    exact f.eq (ordered_same (Horn.modelStock f.kp).ext p (f.paired _ _) (.refl ..) (.refl ..))
  · rintro rfl
    exact f.paired _ _

theorem inject {x y u v : D} (e : f.pair x y = f.pair u v) : x = u ∧ y = v := by
  obtain ⟨a,b⟩ := ordered_unique (f.paired x y) (show ordered M.mem (f.pair x y) u v by
    rw [e]; exact f.paired _ _)
  exact ⟨f.eq a,f.eq b⟩

theorem last_part (x y : D) : ∃ b, M.mem b (f.pair x y) ∧ M.mem y b := by
  obtain ⟨_,_,b,h,_,e,_⟩ := f.paired x y
  exact ⟨b,h,e.2.1⟩

theorem left_part (x y : D) : ∃ b, M.mem b (f.pair x y) ∧ M.mem x b := by
  obtain ⟨b,h,_,_,e,_⟩ := f.paired x y
  exact ⟨b,h,e.1⟩

theorem pairs (A B : D) : ∃ C, ∀ x, M.mem x A → ∀ y, M.mem y B → M.mem (f.pair x y) C := by
  letI := f.kp.nonempty
  let P (x : Digits M A) (b : D) :=
    ∀ y : Digits M B, ∃ z, M.mem z b ∧ ordered M.mem z x.val y.val
  have rows (x : Digits M A) : ∃ b, P x b := by
    apply Express.collect (p := fun y z => ordered M.mem z x.val y.val) _ f.kp
    · exact fun y => ⟨_,f.paired _ _⟩
    · exact Express.ord f.ext (Scope.extend_last _ _) (Scope.const _ _)
        (Scope.extend_prev _ (Scope.only _))
  have a : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun t => P t.1 t.2) := by
    unfold P
    apply Express.ball
    apply Express.some
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Express.ord f.ext (Scope.extend_last _ _)
        (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))))
        (Scope.extend_prev _ (Scope.extend_last _ _))
  obtain ⟨Z,v⟩ := Express.collect (p := P) a f.kp rows
  obtain ⟨C,u⟩ := f.kp.union Z
  refine ⟨C,?_⟩
  intro x hx y hy
  obtain ⟨b,hb,p⟩ := v ⟨x,hx⟩
  obtain ⟨z,hz,o⟩ := p ⟨y,hy⟩
  exact u b hb _ ((f.pair_iff.mp o) ▸ hz)

def pack (x : Fin n → Digits M w) (y : Digits M w) : D :=
  f.tuple (fun i => (x i).val) y.val

theorem pack_head (x : Fin (n+1) → Digits M w) (y : Digits M w) :
    f.pack x y = f.pair (x 0).val (f.pack (fun i => x i.succ) y) := rfl

theorem pack_unique {x u : Fin n → Digits M w} {y v : Digits M w}
    (e : f.pack x y = f.pack u v) : x = u ∧ y = v := by
  induction n with
  | zero => exact ⟨funext fun i => Fin.elim0 i,Subtype.ext e⟩
  | succ n ih =>
    rw [f.pack_head,f.pack_head] at e
    obtain ⟨a,b⟩ := f.inject e
    obtain ⟨c,d⟩ := ih b
    refine ⟨?_,d⟩
    funext i
    cases i using Fin.cases with
    | zero => exact Subtype.ext a
    | succ j => exact congrFun c j

theorem tuples (n : Nat) :
    ∃ C, ∀ x : Fin n → Digits M w, ∀ y, M.mem (f.pack x y) C := by
  induction n with
  | zero => exact ⟨w,fun _ y => y.property⟩
  | succ n ih =>
    obtain ⟨B,b⟩ := ih
    obtain ⟨C,c⟩ := f.pairs w B
    exact ⟨C,fun x y => c _ (x 0).property _ (b (fun i => x i.succ) y)⟩

theorem pack_def {z : X → D} {v : X → Fin n → Digits M w} {b : X → Digits M w}
    (r : s.available z) (a : ∀ i, s.available (fun x => (v x i).val))
    (d : s.available (fun x => (b x).val)) :
    Express M c s (fun x => z x = f.pack (v x) (b x)) := by
  letI := f.kp.nonempty
  induction n generalizing X with
  | zero => exact Express.eq f.ext r d
  | succ n ih =>
    let T (x : X) (y : D) := ordered M.mem (z x) (v x 0).val y ∧
      y = f.pack (fun i => v x i.succ) (b x)
    have t : Express M c s (fun x => ∃ p, M.mem p (z x) ∧ ∃ y, M.mem y p ∧ T x y) := by
      apply Express.some r
      apply Express.some (Scope.extend_last _ _)
      apply Express.and
      · exact Express.ord f.ext (Scope.extend_prev _ (Scope.extend_prev _ r))
          (Scope.extend_prev _ (Scope.extend_prev _ (a 0))) (Scope.extend_last _ _)
      · exact ih (X := (X × D) × D) (s := (s.extend id).extend id) (v := fun x i => v x.1.1 i.succ) (b := fun x => b x.1.1)
          (Scope.extend_last _ _) (fun i => Scope.extend_prev _ (Scope.extend_prev _ (a i.succ)))
          (Scope.extend_prev _ (Scope.extend_prev _ d))
    refine t.transport ?_
    intro x
    rw [f.pack_head]
    constructor
    · rintro ⟨_,_,y,_,q,rfl⟩
      exact f.pair_iff.mp q
    · intro e
      obtain ⟨p,h,g⟩ := f.last_part (v x 0).val (f.pack (fun i => v x i.succ) (b x))
      exact ⟨p,e.symm ▸ h,_,g,f.pair_iff.mpr e,rfl⟩

theorem at_def {g : X → D} {v : X → Fin n → Digits M w} {b : X → Digits M w}
    (r : s.available g) (a : ∀ i, s.available (fun x => (v x i).val))
    (d : s.available (fun x => (b x).val)) :
    Express M c s (fun x => f.At (g x) (v x) (b x)) := by
  letI := f.kp.nonempty
  have t : Express M c s (fun x => ∃ y, M.mem y (g x) ∧ y = f.pack (v x) (b x)) := by
    apply Express.some r
    apply f.pack_def
    · exact Scope.extend_last _ _
    · exact fun i => Scope.extend_prev _ (a i)
    · exact Scope.extend_prev _ d
  exact t.transport fun x =>
    ⟨fun ⟨_,u,e⟩ => (show M.mem (f.pack (v x) (b x)) (g x) from e ▸ u),
     fun u => ⟨_,u,rfl⟩⟩

def Numeric (M : Model D) (w : D) (r : (Fin n → Digits M w) → Digits M w) :=
  ∀ {X : Type} {s : Scope D X} (v : X → Fin n → Digits M w) (b : X → Digits M w),
    (∀ i, s.available (fun x => (v x i).val)) → s.available (fun x => (b x).val) →
      Express M .bounded s (fun x => r (v x) = b x)

theorem numeric_iff {r : (Fin n → Digits M w) → Digits M w} :
    Numeric M w r ↔ f.HasGraph r := by
  constructor
  · intro h
    obtain ⟨C,e⟩ := f.tuples n
    let p (a : Digits M C) := ∃ x y, a.val = f.pack x y ∧ r x = y
    have a : Express M .bounded (Scope.one Subtype.val) p := by
      unfold p
      apply Express.someVec
      apply Express.bex
      apply Express.and
      · apply f.pack_def
        · exact Scope.extend_prev _ ((Scope.before _ w M n) (Scope.only _))
        · exact fun i => Scope.extend_prev _ (Scope.coordinate _ i)
        · exact Scope.extend_last _ _
      · apply h
        · exact fun i => Scope.extend_prev _ (Scope.coordinate _ i)
        · exact Scope.extend_last _ _
    obtain ⟨g,_,spec⟩ := a.sep f.kp
    refine ⟨g,fun x y => (spec ⟨_,e x y⟩).trans ?_⟩
    constructor
    · rintro ⟨u,v,t,h⟩
      obtain ⟨rfl,rfl⟩ := f.pack_unique (x := x) (y := y) t
      exact h
    · exact fun eq => ⟨x,y,rfl,eq⟩
  · rintro ⟨g,eq⟩ X s v b u t
    exact (f.at_def (g := fun _ => g) (v := v) (b := b) (s.const g) u t).transport
      (fun x => eq (v x) (b x))

end
end Frame
end SetLogic.PR

end

section
/-! 把每个输入上的可核验见证一次收到集合内。对输入上包的多余元素，收集允许任意回答。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

theorem tuple_collection {P : (Fin n → Digits M w) → D → Prop}
    (visible : ∀ {X : Type} {s : Scope D X} (v : X → Fin n → Digits M w) (a : X → D),
       (∀ i, s.available (fun x => (v x i).val)) → s.available a →
       Express M .bounded s (fun x => P (v x) (a x)))
    (total : ∀ v, ∃ a, P v a) :
    ∃ S, ∀ v, ∃ a, M.mem a S ∧ P v a := by
  obtain ⟨C,t⟩ := f.tuples n
  let choose (x : Digits M C) (a : D) :=
    ∀ v, x.val = f.pack v f.zero → P v a
  have check : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun x => choose x.1 x.2) := by
    unfold choose
    apply Express.everyVec
    apply Express.imp
    · apply f.pack_def
      · exact (Scope.before _ _ _ n) (Scope.extend_prev _ (Scope.only _))
      · exact Scope.coordinate _
      · exact Scope.const _ _
    · apply visible
      · exact Scope.coordinate _
      · exact (Scope.before _ _ _ n) (Scope.extend_last _ _)
  have hit (x : Digits M C) : ∃ a, choose x a := by
    by_cases p : ∃ v : Fin n → Digits M w, x.val = f.pack v f.zero
    · obtain ⟨v,vx⟩ := p
      obtain ⟨a,ha⟩ := total v
      exact ⟨a,fun u xu => (f.pack_unique (vx.symm.trans xu)).1 ▸ ha⟩
    · exact ⟨w,fun v h => (p ⟨v,h⟩).elim⟩
  obtain ⟨S,l⟩ := Express.collect (p := choose) check f.kp hit
  refine ⟨S,?_⟩
  intro v
  obtain ⟨a,ha,q⟩ := l ⟨_,t v f.zero⟩
  exact ⟨a,ha,q v rfl⟩

theorem plus (a b : D) : ∃ C, ∀ x, M.mem x C ↔ M.mem x b ∨ x = a := by
  obtain ⟨d,hd⟩ := f.kp.union ((Horn.modelStock f.kp).finite
    [b,(Horn.modelStock f.kp).finite [a]])
  let F := Horn.modelStock f.kp
  have p : Express M .bounded (Scope.one id) (fun x => M.mem x b ∨ x = a) :=
    (Express.mem (Scope.only _) (Scope.const _ _)).or
      (Express.eq f.ext (Scope.only _) (Scope.const _ _))
  obtain ⟨n,ρ,B,h,e⟩ := p.expose w
  obtain ⟨C,q⟩ := f.kp.sep _ h ρ d
  refine ⟨C,fun x => ?_⟩
  change ∀ y, Sat M (cons y ρ) B ↔ M.mem y b ∨ y = a at e
  simp only [q, e]
  constructor
  · exact And.right
  intro u
  refine ⟨?_,u⟩
  rcases u with hx|rfl
  · exact hd b (F.member (.head _)) x hx
  · exact hd _ (F.member (.tail _ (.head _))) _ (F.member (.head _))

theorem zero_expr {v : X → Digits M w} (a : s.available (fun x => (v x).val)) :
    Express M c s (fun x => v x = f.zero) :=
  (Express.eq f.ext a (s.const f.zero.val)).transport (fun _ => Subtype.ext_iff.symm)

theorem succ_expr {v t : X → Digits M w} (a : s.available (fun x => (v x).val))
    (b : s.available (fun x => (t x).val)) :
    Express M c s (fun x => f.succ (v x) = t x) := by
  letI := f.kp.nonempty
  have p : Express M c s (fun x => Follows M (v x).val (t x).val) := by
    unfold Follows sub
    apply Express.and (Express.mem a b)
    apply Express.and
    · apply Express.every a
      exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ b)
    · apply Express.every b
      exact (Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ a)).or
        (Express.eq f.ext (Scope.extend_last _ _) (Scope.extend_prev _ a))
  exact p.transport fun x => ⟨fun h => (f.eq_succ h).symm,fun e => e ▸ f.follows _⟩

omit f in
theorem numeric_comp {r : (Fin m → Digits M w) → Digits M w}
    {g : Fin m → (Fin n → Digits M w) → Digits M w}
    (a : Numeric M w r) (b : ∀ i, Numeric M w (g i)) :
    Numeric M w (fun v => r (fun i => g i v)) := by
  intro X s v t p q
  let P (x : X) (u : Fin m → Digits M w) := (∀ i, g i (v x) = u i) ∧ r u = t x
  have h : Express M .bounded s (fun x => ∃ u, P x u) := by
    unfold P
    apply Express.someVec
    apply Express.and
    · apply Express.finite _ w
      intro i
      apply b i
      · exact fun j => s.before _ _ m (p j)
      · exact s.coordinate _
    · apply a
      · exact s.coordinate
      · exact s.before _ _ m q
  refine h.transport ?_
  intro x
  constructor
  · rintro ⟨u,k,g'⟩
    exact (congrArg r (funext k)).trans g'
  · exact fun z => ⟨_,fun _ => rfl,z⟩

end
end Frame
end SetLogic.PR

end

section
/-! 二叉码和单元后继码之间的逐行对照。译表中的两类引用各取一张实表。 -/

namespace SetLogic.Seven.Recode
open Graph
variable {D : Type} (m : D → D → Prop)

def row (I g i : D) : Prop := ∃ r, m r I ∧ Graph.ordered m r g i
def Rows (I : D) (F : D → D → Prop) : Prop :=
  ∀ r, m r I → ∃ g i, Graph.ordered m r g i ∧ F g i

end SetLogic.Seven.Recode

end

section
/-! 译码表的量词界。每一次拆序对都可在序对的两重并内完成。 -/

namespace SetLogic.Seven.Recode
open Graph Formula Expr
variable {n : Nat} {v x y : Val n}

def dEmpty (z : Formula.Index v) :
    Defines .bounded (n := n) (fun D M ρ => Graph.empty M.mem (v D M ρ)) :=
  ⟨_, (Seven.empty z.pos).cert, fun M _ ρ => by rw [z.read]; exact holds_empty M ρ z.pos⟩

def dSingle (a : Formula.Index v) (b : Formula.Index x) :
    Defines .bounded (n := n) (fun D M ρ => Graph.single M.mem (v D M ρ) (x D M ρ)) :=
  ⟨_, (Seven.single a.pos b.pos).cert, fun M _ ρ => by
    rw [a.read, b.read]; exact holds_single M ρ a.pos b.pos⟩

def dOrdered (a : Formula.Index v) (b : Formula.Index x) (d : Formula.Index y) :
    Defines .bounded (n := n)
      (fun D M ρ => Graph.ordered M.mem (v D M ρ) (x D M ρ) (y D M ρ)) :=
  ⟨_, (Seven.ordered a.pos b.pos d.pos).cert, fun M _ ρ => by
    rw [a.read, b.read, d.read]; exact holds_ordered M ρ a.pos b.pos d.pos⟩

abbrev Body₂ (n : Nat) := (D : Type) → Model D → (Fin n → D) → D → D → Prop

def parts {D : Type} (m : D → D → Prop) (r : D) (K : D → D → Prop) : Prop :=
  ∃ x y, Graph.ordered m r x y ∧ K x y

def unpacked (p : Body₂ n) : Rel (n+4) :=
  fun D M ρ => p D M (fun i => ρ i.succ.succ.succ.succ) (ρ 2) (ρ 0)

def dParts {p : Body₂ n} (a : Formula.Index v) (g : Defines .bounded (unpacked p)) :
    Defines .bounded (n := n) (fun D M ρ => parts M.mem (v D M ρ) (p D M ρ)) := by
  let body : Expr (n+4) := ⟨g.form, g.valid⟩
  let f := Seven.unpack a.pos (fun _ _ _ => body)
  refine ⟨f.form, f.cert, fun M e ρ => ?_⟩
  rw [a.read]
  have q : Holds M ρ f ↔ Graph.unpack M.mem (ρ a.pos) (p _ M ρ) := by
    have gi (σ : Fin (n+4) → _) : Holds M σ body ↔ unpacked p _ M σ := g.spec M e σ
    simp [f, Seven.unpack, exUnion, ex₁, gi, Graph.unpack, Graph.someIn, unpacked] <;> rfl
  refine q.trans ⟨?_, ?_⟩
  · rintro ⟨_, _, x, _, _, _, y, _, k⟩
    exact ⟨x, y, k⟩
  · rintro ⟨x, y, h, k⟩
    exact h.unpack_intro k

end SetLogic.Seven.Recode

end

section
/-! 编译索引对照表的有界检查。表存在的外量词按原式保留。 -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {n : Nat} {v x y : Val n}

def dRow (a : Formula.Index v) (b : Formula.Index x) (d : Formula.Index y) :
    Defines .bounded (n := n)
      (fun D M ρ => row M.mem (v D M ρ) (x D M ρ) (y D M ρ)) := by
  unfold row
  apply Defines.bex a
  unfold enter
  apply dOrdered (Formula.Index.var 0)
  · exact ⟨b.pos.succ, fun D M ρ => b.read D M (fun i => ρ i.succ)⟩
  · exact ⟨d.pos.succ, fun D M ρ => d.read D M (fun i => ρ i.succ)⟩

end SetLogic.Seven.Recode

end
