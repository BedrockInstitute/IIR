module

public import IIR.SetTheory.RelativeTruth

@[expose] public section

set_option autoImplicit false

/-! Primitive recursive programs with the finite vector in a composition represented
by a function on Fin. A step takes the old first number, the old value and the tail,
in that order. -/
namespace SetLogic

inductive PR : Nat → Type
  | null {n : Nat} : PR n
  | next : PR 1
  | var {n : Nat} (i : Fin n) : PR n
  | comp {m n : Nat} (f : PR m) (g : Fin m → PR n) : PR n
  | prec {n : Nat} (z : PR n) (s : PR (n+2)) : PR (n+1)

namespace PR
variable {D N : Type} {M : Model D} {w : D} {k m n : Nat}

def eval : {n : Nat} → PR n → (Fin n → Nat) → Nat
  | _, .null, _ => 0
  | _, .next, x => (x 0).succ
  | _, .var i, x => x i
  | _, .comp f g, x => eval f (fun i => eval (g i) x)
  | _, .prec z s, x =>
    let tail := fun i => x i.succ
    Nat.rec (eval z tail) (fun i u => eval s (cons i (cons u tail))) (x 0)

def args (y x : N) : Fin 2 → N := cons y (cons x Fin.elim0)
def holds (q : PR 2) (y x : Nat) : Prop := eval q (args y x) = 0

/-- The same syntax satisfies the computation equations on external natural numbers
and on the internal naturals of a model. -/
structure Algebra (N : Type) where
  zero : N
  succ : N → N
  run : {n : Nat} → PR n → (Fin n → N) → N
  null {n : Nat} (x : Fin n → N) : run .null x = zero
  next (x : Fin 1 → N) : run .next x = succ (x 0)
  var {n : Nat} (i : Fin n) (x : Fin n → N) : run (.var i) x = x i
  comp {m n : Nat} (f : PR m) (g : Fin m → PR n) (x : Fin n → N) :
    run (.comp f g) x = run f (fun i => run (g i) x)
  base {n : Nat} (z : PR n) (s : PR (n+2)) (x : Fin n → N) : run (.prec z s) (cons zero x) = run z x
  step {n : Nat} (z : PR n) (s : PR (n+2)) (i : N) (x : Fin n → N) :
    run (.prec z s) (cons (succ i) x) =
      run s (cons i (cons (run (.prec z s) (cons i x)) x))

def standard : Algebra Nat where
  zero := 0
  succ := Nat.succ
  run := eval
  null _ := rfl
  next _ := rfl
  var _ _ := rfl
  comp _ _ _ := rfl
  base _ _ _ := rfl
  step _ _ _ _ := rfl

open Seven.Graph
abbrev Digits (M : Model D) (w : D) := {x // M.mem x w}
def Follows (M : Model D) (x y : D) :=
  M.mem x y ∧ sub M.mem x y ∧ ∀ z, M.mem z y → M.mem z x ∨ z = x
structure Natural (M : Model D) (w : D) : Prop where
  trans : Transitive M w
  hereditary : ∀ x, M.mem x w → Transitive M x
  linear : ∀ x, M.mem x w → ∀ y, M.mem y w → M.mem x y ∨ x = y ∨ M.mem y x
  first : ∃ x, M.mem x w ∧ Seven.Graph.empty M.mem x
  closed : ∀ x, M.mem x w → ∃ y, M.mem y w ∧ Follows M x y
  cases : ∀ x, M.mem x w → Seven.Graph.empty M.mem x ∨ ∃ y, M.mem y x ∧ Follows M y x

structure Frame (M : Model D) (w : D) : Prop where
  kp : KPRules M
  ext : Extensional M
  nat : Natural M w

namespace Frame
noncomputable section
variable (f : Frame M w)

def pair (a b : D) := (Horn.modelStock f.kp).mkPair a b

def tuple : {n : Nat} → (Fin n → D) → D → D
  | 0, _, y => y
  | _+1, x, y => f.pair (x 0) (tuple (fun i => x i.succ) y)

def At (g : D) (x : Fin n → Digits M w) (y : Digits M w) :=
  M.mem (f.tuple (fun i => (x i).val) y.val) g

def HasGraph (r : (Fin n → Digits M w) → Digits M w) :=
  ∃ g, ∀ x y, f.At g x y ↔ r x = y

structure Correct (a : Algebra (Digits M w)) : Prop where
  first : Seven.Graph.empty M.mem a.zero.val
  next : ∀ i, Follows M i.val (a.succ i).val
  graphs : ∀ {n : Nat} (q : PR n), f.HasGraph (a.run q)

end
end Frame

def SetInduction (M : Model D) (w : D) (r : Digits M w → Digits M w → Prop) : Prop :=
  ∀ X, sub M.mem X w →
    (∀ x : Digits M w, (∀ y : Digits M w, r y x → M.mem y.val X) → M.mem x.val X) →
    ∀ x : Digits M w, M.mem x.val X

def Algebra.rel (a : Algebra N) (q : PR 2) (y x : N) := a.run q (args y x) = a.zero

end PR
end SetLogic

/-! For a definable family in a given model, add finitely many parameters to the
original syntax so the number domain and graphs can be among them. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

structure Scope (D X : Type) where
  available : (X → D) → Prop
  const (x : D) : available (fun _ => x)

variable {s : Scope D X} {t : Scope D Y} {π : Y → X} {z : Y → D}
variable {P Q : X → Prop} {u v : X → D}

def Scope.bind (s : Scope D X) (π : Y → X) (z : Y → D) : Scope D Y where
  available a := a = z ∨ ∃ b, s.available b ∧ ∀ y, a y = b (π y)
  const x := .inr ⟨_,s.const x,fun _ => rfl⟩

def Scope.fixed (D : Type) : Scope D Unit where
  available _ := True
  const _ := trivial

def Scope.one (z : X → D) : Scope D X := (Scope.fixed D).bind (fun _ => ()) z

def Scope.map (s : Scope D X) (t : Scope D Y) (π : Y → X) :=
  ∀ {a : X → D}, s.available a → t.available (a ∘ π)

theorem Scope.top (s : Scope D X) (π : Y → X) (z : Y → D) : (s.bind π z).available z :=
  .inl rfl

theorem Scope.pull (s : Scope D X) (π : Y → X) (z : Y → D) : s.map (s.bind π z) π :=
  fun {_} a => .inr ⟨_,a,fun _ => rfl⟩

def Express (M : Model D) (c : Formula.Class) (s : Scope D X) (P : X → Prop) : Prop :=
  ∃ n, ∃ ρ : Fin n → X → D, (∀ i, s.available (ρ i)) ∧
    ∃ A : F n, Good c A ∧ ∀ x, Sat M (fun i => ρ i x) A ↔ P x

namespace Express

theorem transport (a : Express M c s P) (h : ∀ x, P x ↔ Q x) : Express M c s Q := by
  rw [← show P = Q from funext fun x => propext (h x)]
  exact a

theorem reindex (a : Express M c s P) (f : s.map t π) : Express M c t (fun y => P (π y)) := by
  obtain ⟨n,ρ,v,B,b,e⟩ := a
  exact ⟨n,fun i => ρ i ∘ π,fun i => f (v i),B,b,fun y => e (π y)⟩

theorem pure (a : Express M c s P) : Express M .unbounded s P := by
  obtain ⟨n,ρ,v,B,b,e⟩ := a
  exact ⟨n,ρ,v,B,b.isPure,e⟩

theorem two (a : Express M c s P) (b : Express M c s Q) :
    ∃ n, ∃ ρ : Fin n → X → D, (∀ i, s.available (ρ i)) ∧
      ∃ A B : F n, Good c A ∧ Good c B ∧
        (∀ x, Sat M (fun i => ρ i x) A ↔ P x) ∧ (∀ x, Sat M (fun i => ρ i x) B ↔ Q x) := by
  obtain ⟨m,σ,r,A,a,e⟩ := a
  obtain ⟨n,τ,l,B,b,d⟩ := b
  let ρ : Fin (m+n) → X → D := Fin.addCases σ τ
  have left : ∀ i, ρ (Fin.castAdd n i) = σ i := Fin.addCases_left
  have right : ∀ i, ρ (Fin.natAdd m i) = τ i := Fin.addCases_right
  refine ⟨_,ρ,?_,ren (Fin.castAdd n) A,ren (Fin.natAdd m) B,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [left]; exact r _
    | right i => rw [right]; exact l _
  · cases c
    · exact Matrix.rename a _
    · exact Pure.rename a _
  · cases c
    · exact Matrix.rename b _
    · exact Pure.rename b _
  · intro x
    rw [sat_ren]
    simpa only [Function.comp_def,left] using e x
  · intro x
    rw [sat_ren]
    simpa only [Function.comp_def,right] using d x

theorem and (a : Express M c s P) (b : Express M c s Q) :
    Express M c s (fun x => P x ∧ Q x) := by
  obtain ⟨n,ρ,r,A,B,p,q,e,d⟩ := a.two b
  refine ⟨n,ρ,r,.and A B,?_,fun x => by rw [Sat,e x,d x]⟩
  cases c
  · exact Matrix.both p q
  · exact Pure.both p q

theorem or (a : Express M c s P) (b : Express M c s Q) :
    Express M c s (fun x => P x ∨ Q x) := by
  obtain ⟨n,ρ,r,A,B,p,q,e,d⟩ := a.two b
  refine ⟨n,ρ,r,.or A B,?_,fun x => by rw [Sat,e x,d x]⟩
  cases c
  · exact Matrix.either p q
  · exact Pure.join p q

theorem not (a : Express M c s P) : Express M c s (fun x => ¬P x) := by
  obtain ⟨n,ρ,r,A,p,e⟩ := a
  refine ⟨n,ρ,r,neg A,?_,fun x => by rw [sat_neg,e x]⟩
  cases c
  · exact Matrix.dual p
  · exact Pure.dual p

theorem imp (a : Express M c s P) (b : Express M c s Q) :
    Express M c s (fun x => P x → Q x) :=
  (a.not.or b).transport fun _ => Classical.or_iff_not_imp_left.trans (by simp)

theorem iff (a : Express M c s P) (b : Express M c s Q) :
    Express M c s (fun x => P x ↔ Q x) :=
  ((a.imp b).and (b.imp a)).transport fun _ => iff_iff_implies_and_implies.symm

theorem mem (a : s.available u) (b : s.available v) :
    Express M c s (fun x => M.mem (u x) (v x)) := by
  refine ⟨2,args u v,?_,.mem 0 1,?_,fun _ => Iff.rfl⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact a
    | succ i =>
      cases i using Fin.cases with
      | zero => exact b
      | succ j => exact Fin.elim0 j
  · cases c <;> constructor

theorem eq (e : Extensional M) (a : s.available u) (b : s.available v) :
    Express M c s (fun x => u x = v x) := by
  refine ⟨2,args u v,?_,eqv 0 1,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact a
    | succ i =>
      cases i using Fin.cases with
      | zero => exact b
      | succ j => exact Fin.elim0 j
  · have q : Matrix (eqv (0 : Fin 2) 1) := .both (matrix_subeq ..) (matrix_subeq ..)
    cases c
    · exact q
    · exact q.pure
  · intro x
    rw [sat_eqv]
    exact ⟨e _ _,fun h _ => by change M.mem _ (u x) ↔ M.mem _ (v x); rw [h]⟩

/-- Move a chosen free coordinate to the front, allowing repetitions and unused
coordinates. -/
theorem pop {Q' : Y → Prop} (a : Express M c (s.bind π z) Q') (x₀ : D) :
    ∃ n, ∃ ρ : Fin n → X → D, (∀ i, s.available (ρ i)) ∧
    ∃ A : F (n+1), Good c A ∧
      ∀ y, Sat M (cons (z y) (fun i => ρ i (π y))) A ↔ Q' y := by
  obtain ⟨n,σ,b,B,e,h⟩ := a
  have r (i : Fin n) : ∃ v, s.available v ∧ ∃ j : Fin (n+1),
      ∀ y, σ i y = cons (z y) (fun _ : Fin n => v (π y)) j ∧ (j = 0 ∨ j = i.succ) := by
    rcases b i with f|⟨v,hv,h⟩
    · exact ⟨_,s.const x₀,0,fun y => ⟨congrFun f y,.inl rfl⟩⟩
    · exact ⟨v,hv,i.succ,fun y => ⟨by rw [cons_succ,h y],.inr rfl⟩⟩
  let ρ (i : Fin n) := (r i).choose
  have u (i : Fin n) : s.available (ρ i) := (r i).choose_spec.1
  let j (i : Fin n) := (r i).choose_spec.2.choose
  have t (i : Fin n) (y : Y) : σ i y = cons (z y) (fun _ : Fin n => ρ i (π y)) (j i) ∧
      (j i = 0 ∨ j i = i.succ) := (r i).choose_spec.2.choose_spec y
  refine ⟨n,ρ,u,ren j B,?_,?_⟩
  · cases c
    · exact Matrix.rename e _
    · exact Pure.rename e _
  · intro y
    rw [sat_ren]
    have same : (cons (z y) (fun i => ρ i (π y))) ∘ j = (fun i => σ i y) := by
      funext i
      obtain ⟨v,b⟩ := t i y
      simp only [Function.comp_apply]
      rw [v]
      rcases b with f|f <;> rw [f] <;> simp only [cons_zero, cons_succ]
    rw [same]
    exact h y

end Express

def Scope.extend (s : Scope D X) (z : Y → D) : Scope D (X × Y) :=
  s.bind Prod.fst (z ∘ Prod.snd)

theorem Scope.extend_last (s : Scope D X) (z : Y → D) :
    (s.extend z).available (fun x => z x.2) := s.top _ _

theorem Scope.extend_prev (z : Y → D) (p : s.available u) :
    (s.extend z).available (fun x => u x.1) := s.pull _ _ p

namespace Express
variable {B : D}

theorem all [Nonempty D] {p : X → D → Prop}
    (a : Express M .unbounded (s.extend id) (fun t => p t.1 t.2)) :
    Express M .unbounded s (fun x => ∀ y, p x y) := by
  obtain ⟨n,ρ,u,A,b,t⟩ := a.pop (Classical.choice (inferInstance : Nonempty D))
  exact ⟨_,ρ,u,.all A,Pure.each b,fun x => forall_congr' fun y => t (x,y)⟩

theorem ex [Nonempty D] {p : X → D → Prop}
    (a : Express M .unbounded (s.extend id) (fun t => p t.1 t.2)) :
    Express M .unbounded s (fun x => ∃ y, p x y) := by
  obtain ⟨n,ρ,u,A,b,t⟩ := a.pop (Classical.choice (inferInstance : Nonempty D))
  exact ⟨_,ρ,u,.ex A,Pure.some b,fun x => exists_congr fun y => t (x,y)⟩

theorem ball {p : X → Digits M B → Prop}
    (a : Express M c (s.extend Subtype.val) (fun t => p t.1 t.2)) :
    Express M c s (fun x => ∀ y, p x y) := by
  obtain ⟨n,ρ,u,A,b,t⟩ := a.pop B
  let j : Ren (n+1) (n+2) := up Fin.succ
  refine ⟨n+1,cons (fun _ => B) ρ,?_,SetLogic.ball 0 (ren j A),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact s.const B
    | succ i => rw [cons_succ]; exact u _
  · cases c
    · exact Matrix.every (Matrix.rename b j)
    · exact Pure.each (.join .negative (Pure.rename b j))
  · intro x
    rw [sat_ball]
    have e (y : Digits M B) :
        Sat M (cons y.val (fun i => cons (fun _ => B) ρ i x)) (ren j A) ↔ p x y := by
      rw [sat_ren]
      have h : cons y.val (fun i => cons (fun _ => B) ρ i x) ∘ j =
          cons y.val (fun i => ρ i x) := by
        funext i
        cases i using Fin.cases <;> simp [j,up]
      rw [h]
      exact t (x,y)
    exact ⟨fun h y => (e y).mp (h y.val y.property),
      fun h y hy => (e ⟨y,hy⟩).mpr (h _)⟩

theorem bex {p : X → Digits M B → Prop}
    (a : Express M c (s.extend Subtype.val) (fun t => p t.1 t.2)) :
    Express M c s (fun x => ∃ y, p x y) :=
  (ball (p := fun x y => ¬p x y) a.not).not.transport fun _ => by simp

theorem expose {p : Y → Prop} (a : Express M c (Scope.one z) p) (x₀ : D) :
    ∃ n, ∃ ρ : Fin n → D, ∃ A : F (n+1), Good c A ∧ ∀ y, Sat M (cons (z y) ρ) A ↔ p y := by
  obtain ⟨n,u,_,A,b,f⟩ := a.pop x₀
  exact ⟨_,fun i => u i (),A,b,f⟩

theorem induction {p : D → Prop} (a : Express M c (Scope.one id) p)
    (k : KPRules M) : SetInd M p := by
  obtain ⟨n,ρ,A,b,f⟩ := a.expose (Classical.choice k.nonempty)
  have r := k.induction A b.isPure ρ
  rw [show (fun x => Sat M (cons x ρ) A) = p from funext fun x => propext (f x)] at r
  exact r

theorem sep {p : Digits M B → Prop} (a : Express M .bounded (Scope.one Subtype.val) p)
    (k : KPRules M) : ∃ b, sub M.mem b B ∧ ∀ x, M.mem x.val b ↔ p x := by
  obtain ⟨n,ρ,A,b,f⟩ := a.expose B
  obtain ⟨z,t⟩ := k.sep A b ρ B
  exact ⟨z,fun x hx => ((t x).mp hx).1,fun x =>
    (t x.val).trans ((and_iff_right x.property).trans (f x))⟩

theorem collect {p : Digits M B → D → Prop}
    (a : Express M .bounded ((Scope.one Subtype.val).extend id) (fun t => p t.1 t.2))
    (k : KPRules M) (total : ∀ x, ∃ y, p x y) : ∃ b, ∀ x, ∃ y, M.mem y b ∧ p x y := by
  obtain ⟨n,ρ,v,A,b,f⟩ := a.pop B
  have alt (i : Fin n) : ∃ d, ∃ j : Fin (n+1), ∀ x, ρ i x = cons x.val (fun _ : Fin n => d) j ∧
      (j = 0 ∨ j = i.succ) := by
    rcases v i with e|⟨a,_,u⟩
    · exact ⟨B,0,fun x => ⟨congrFun e x,.inl rfl⟩⟩
    · exact ⟨a (),i.succ,fun x => ⟨by rw [cons_succ,u],.inr rfl⟩⟩
  let τ i := (alt i).choose
  let j i := (alt i).choose_spec.choose
  have col (x : Digits M B) (y : D) :
      Sat M (cons y (cons x.val τ)) (ren (up j) A) ↔ p x y := by
    rw [sat_ren]
    have e : cons y (cons x.val τ) ∘ up j = cons y (fun i => ρ i x) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [Function.comp_apply, up, cons_succ]
        have s : ρ i x = cons x.val (fun _ : Fin n => τ i) (j i) ∧
            (j i = 0 ∨ j i = i.succ) := (alt i).choose_spec.choose_spec x
        rw [s.1]
        rcases s.2 with e|e <;> simp only [e,cons_zero,cons_succ]
    rw [e]
    exact f (x,y)
  obtain ⟨t,h⟩ := k.col _ (Matrix.rename b (up j)) τ B (fun x hx => by
    obtain ⟨y,hy⟩ := total ⟨x,hx⟩
    exact ⟨y,(col ⟨x,hx⟩ y).mpr hy⟩)
  refine ⟨t,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := h x.val x.property
  exact ⟨y,hy,(col x y).mp hxy⟩

end Express
end SetLogic.PR

/-! Use set induction on the internal naturals only for definable formulas, allowing
parameters and nonstandard models. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w B : D} {s : Scope D X} {t : Scope D Y} {u : X → D}

theorem Scope.only (z : X → D) : (Scope.one z).available z := .inl rfl

theorem Scope.from_one {a : X → D} {π : Y → X} (h : t.available (fun y => a (π y))) :
    (Scope.one a).map t π := by
  rintro b (rfl|⟨v,_,e⟩)
  · exact h
  · rw [show b = fun _ => v () from funext e]
    exact t.const _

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

/-! Quantify over bounded coordinates and finite vectors inside a model. Every set
used as a parameter must already have a name. -/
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

/-! In KP construct sets covering the tuples one level at a time. Surplus graph
entries do not affect the readings. -/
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

/-! Collect verifiable witnesses for the inputs into a single set. On surplus elements
in the cover of inputs any answer suffices for collection. -/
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
