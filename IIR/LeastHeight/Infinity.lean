module

public import IIR.LeastHeight.Recursion

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Ground.Numerical
open Write Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width Annotated.Layered.Ground.Width.SameLevel
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [Recipes]
open Annotated.Layered.Mahlo (line)
variable [WithComputation] [WithTrees] {w v u : World}

section
open SetLogic (F cons ball bex subeq eqv tran)
open SetLogic.PR.Arith (Empty Next Ordinal NatSet v₁)
variable {l : Nat} {e : w.args l} {d f : Fin l} {A B : F l}

theorem replaceOne {x : w.D} (g : same w x (e d))
    (p : ∀ σ : w.args l, σ d = x → At w σ A) : At w e A := by
  let ρ : w.args l := fun i => if i = d then x else e i
  have h := p ρ (ite_eq_left rfl)
  refine (law.formula A (w:=w) (ρ:=ρ) (σ:=e) ?_).mp h
  intro i
  dsimp [ρ]
  split
  · subst i; exact g
  · exact self _

theorem successorCase (n : w.Index) (h : e d = num n) :
    At w e (.or (Empty d) (bex d (Next 0 d.succ))) := by
  apply focus
  intro v a k
  apply inspect (shift a n)
  · intro u b eq
    apply k b
    have g : same u (num u.zero) (terms b (terms a e) d) := by
      change same _ _ (send b (send a (e d)))
      rw [h,numMove,numMove]
      exact flip (numberEq eq)
    apply replaceOne g
    intro σ d₀
    apply first
    apply emptyAt
    exact d₀
  · intro u b i eq
    apply k b
    have g : same u (num (next i)) (terms b (terms a e) d) := by
      change same _ _ (send b (send a (e d)))
      rw [h,numMove,numMove]
      exact flip (numberEq eq)
    apply replaceOne g
    intro σ d₀
    apply second
    apply put (num i)
    · rw [d₀]
      exact order i (next i) (Range.before i.property)
    · exact follows i rfl d₀

theorem nature (h : e d = w.omega) : At w e (NatSet d) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ordinalAt h
  · apply put (num w.zero)
    · rw [h]
      exact includes _
    · apply emptyAt
      rfl
  · apply omegaAll h
    intro v a n
    apply put (num (next n))
    · change inside _ _ (send a (e d))
      rw [h,omegaMove]
      exact includes _
    · apply follows n <;> rfl
  · apply omegaAll h
    intro v a n
    apply successorCase n
    rfl

end

section
open SetLogic (PR cons F)
open GeneralIIR.Subgraph.Open (Engine Pairs Image Catalogue)
variable {j k : Nat}

section
abbrev Inputs (w : World) (j : Nat) := Fin j → w.Index
def row (a : Step w v) (x : Inputs w j) : Inputs v j := fun i => shift a (x i)
def raw (x : Inputs w j) : Arithmetic.Vector w.X j := fun u i => (x i).val u
omit [WithTrees] in
theorem allAt (x : Inputs w j) : Defined w.base (raw x) := fun i => (x i).property
def evaluate (p : PR j) (x : Inputs w j) : w.Index :=
  ⟨programAt p (raw x),program p (raw x) (allAt x)⟩

theorem topArg (p : PR (j+1)) (x : Inputs w (j+1)) (u : w.Index)
    (ax : agrees (x 0) u) :
    same w (num (evaluate p x))
      (num (evaluate p (cons u (fun i => x i.succ)))) := by
  apply numberEq
  have h := changeArg p 0 (allAt x) (x 0).property u.property ax
  have a : editAt (raw x) 0 (x 0).val = raw x := by
    funext i k
    cases k using Fin.cases <;> simp [editAt,raw,Fin.succ_ne_zero]
  have b : editAt (raw x) 0 u.val = raw (cons u (fun i => x i.succ)) := by
    funext i k
    cases k using Fin.cases <;> simp [editAt,cons,raw,Fin.succ_ne_zero]
  rw [a,b] at h
  exact h

variable (z : PR j) (h : PR (j+2))

omit [WithTrees] in
theorem runPrec (x : Inputs w j) :
    Course w.base 0 (Arithmetic.number w.X) (programAt z (raw x)) (compute j h (raw x)) := by
  apply recursion (program z (raw x) (allAt x))
  intro Y L g i t a k e
  have r : Defined L (raw x ∘ g) := fun n => (x n).property.pull a
  exact program h _ (prepend k (prepend e r))

theorem evalBase (x : Inputs w j) :
    same w (num (evaluate (.prec z h) (cons w.zero x))) (num (evaluate z x)) := by
  apply numberEq
  apply fromJudgment (evaluate _ _).property (evaluate _ _).property
  exact (runPrec z h x).beginEq

omit [WithTrees] in
theorem rawCons (n : w.Index) (x : Inputs w j) : raw (cons n x) =
    fun u => cons (n.val u) (raw x u) := by
  funext u i
  cases i using Fin.cases <;> rfl

theorem evalStep (x : Inputs w j) (n : w.Index) :
    same w (num (evaluate (.prec z h) (cons (next n) x)))
      (num (evaluate h (cons n (cons (evaluate (.prec z h) (cons n x)) x)))) := by
  apply numberEq
  apply fromJudgment (evaluate _ _).property (evaluate _ _).property
  let v := evaluate (.prec z h) (cons n x)
  change EqAt w.base _ (programAt h (raw (cons n (cons v x)))) _
  rw [rawCons, rawCons]
  exact (runPrec z h x).endEq n.property

end

section
theorem passRun (p : PR j) (a : Step w v) (x : Inputs w j) :
    send a (num (evaluate p x)) = num (evaluate p (row a x)) := by
  rw [numMove]
  cases a
  rfl

def engine : Engine diagram where
  N := World.Index
  num := fun {_} => num
  omega := World.omega
  omegaMove := fun {_ _} a => omegaMove a
  inside := fun {_} i => includes i
  nature := by intro l w e u h; exact nature h
  zero := World.zero
  next := fun {_} => next
  empty := by intro l w e u h; exact emptyAt h
  follows := by intro l w i e u v h a; exact follows i h a
  run := fun {_ _} => evaluate
  c0 := by intros; rfl
  c1 := by intros; rfl
  pick := by intros; rfl
  comp := by intros; rfl
  split := by
    intro w u j a x p g z s
    change World at w u
    change Step w u at a
    apply inspect (shift a (x 0))
    · intro v b path
      let f := Step.comp a b
      let y := row f x
      let t : Inputs v j := fun i => y i.succ
      have r : agrees (y 0) v.zero := by
        change agrees (shift (Step.comp a b) (x 0)) v.zero
        rwa [shifted]
      apply z b t (fun i => numMove f _)
      · change Change v _ (send f (num (x 0)))
        rw [numMove]
        exact revise (flip (numberEq (n:=y 0) (k:=v.zero) r))
      · change Change v _ (send f (num (evaluate (.prec p g) x)))
        rw [passRun _ f]
        exact revise (flip (chain (topArg (.prec p g) y v.zero r) (evalBase p g t)))
    · intro v b i path
      let f := Step.comp a b
      let y := row f x
      let t : Inputs v j := fun i => y i.succ
      have r : agrees (y 0) (next i) := by
        change agrees (shift (Step.comp a b) (x 0)) (next i)
        rwa [shifted]
      apply s b t (fun i => numMove f _) i
      · change Change v _ (send f (num (x 0)))
        rw [numMove]
        exact revise (flip (numberEq (n:=y 0) (k:=next i) r))
      · change Change v _ (send f (num (evaluate (.prec p g) x)))
        rw [passRun _ f]
        exact revise (flip (chain (topArg (.prec p g) y (next i) r) (evalStep p g t i)))

end

end

section
abbrev Track (w : World) := {F : Family w.X // TermAt (nat w.base).bind F (w.T ∘ Prod.fst)}

namespace Track
variable {n j : w.Index} (f : Track w)

def truth (n : w.Index) := litAt w (fill f.val n.val)

def later : {w v : World} → Track w → Step w v → Track v
  | w, _, g, .along _ r _ _ => ⟨_,g.property.pull (r.pair (nat w.base))⟩

omit [WithTrees] in
theorem steady (n : w.Index) : Fixed w.base w.room 0 (Mahlo.Place.right w.deck (fill f.val n.val)) :=
  w.view.fixed (.refl _) (specialize (nat w.base) f.property n.property)

omit [WithTrees] in
theorem pass (a : Step w v) (p : f.truth n) : (f.later a).truth (shift a n) := by
  cases a with
  | along r t e => exact (f.steady n).move r (w.here.pull r) t e (Have.pull p r)

omit [WithTrees] in
theorem rest (h : ∀ {v} (a : Step w v),
    (∀ {u} (b : Step v u), ((f.later a).later b).truth (shift b (shift a n)) →
      u.endAt) → v.endAt) : f.truth n := by
  let d := f.steady n
  refine d.extract w.here (w.site.dismiss (w.site.fitsNo d.typed) w.here ?_)
  intro Y L m t r z e g
  let a := Step.along w r z e
  refine h a ?_
  intro u b
  cases b with
  | along s t l =>
    intro p
    exact ((w.after r z).site.pull s).refute
      (((f.later a).steady (shift a n)).typed.pull s) (z.pull s) (g.pull s) t l p

def family : Family w.X :=
  atW (Mahlo.Place.right (w.deck ∘ Prod.fst) f.val) (w.term ∘ Prod.fst)

omit [WithTrees] in
theorem change (e : agrees n j) (p : f.truth n) : f.truth j := by
  have t : Over w.base f.family 0 :=
    (w.view.fixed (nat w.base).drop f.property).typed.use (w.here.pull (nat w.base).drop)
  exact Arithmetic.along t n.property j.property e p

def name : w.D := draw w (nat w.base) w.spread f.property w.digits

theorem named (a : Step w v) : send a f.name = (f.later a).name := by
  cases a
  rfl

theorem hit (p : f.truth n) : inside w (num n) f.name :=
  add w (nat w.base) w.spread f.property w.digits n.property p (digitEq n)

theorem split {x : w.D} (p : inside w x f.name)
    (h : ∀ {v} (a : Step w v) (i : v.Index),
      same v (num i) (send a x) → (f.later a).truth i → v.endAt) : w.endAt := by
  refine unpack w (nat w.base) w.spread f.property w.digits (x:=x) p ?_
  intro Y L m t a r u e c q y z s
  let v := w.after r u
  let d := Step.along w r u e
  let i : v.Index := ⟨_,c⟩
  have b : EqAt v.base y.val (num i).val v.names := by
    rw [z, digitPull (w:=w) r u,namePull (w:=w) r u]
    exact digitEq i
  exact h d i (flip (chain s (fromEq (w:=v) (x:=y) (y:=num i) b))) q

end Track

end

namespace Track
variable {n : w.Index} (f : Track w)

omit [WithTrees] in
theorem trail (a : Step w v) (b : Step v u) : f.later (a.comp b) = (f.later a).later b := by
  cases a; cases b; rfl

theorem read (p : inside w (num n) f.name) : f.truth n := by
  apply f.rest
  intro v a k
  have t := extend a p
  rw [numMove,named] at t
  refine (f.later a).split t ?_
  intro u b i eq g
  rw [numMove] at eq
  refine reflect eq ?_
  intro z c e
  apply k (b.comp c)
  rw [trail,shifted]
  exact (((f.later a).later b).later c).change e (((f.later a).later b).pass c g)

theorem part {x : w.D} (p : inside w x f.name) : inside w x w.omega := by
  apply prove
  intro v a k
  have t := extend a p
  rw [named] at t
  refine (f.later a).split t ?_
  intro u b i eq _
  apply k b
  rw [omegaMove,omegaMove]
  exact enact eq (includes i)

omit [WithTrees] in
theorem real (q : SetLogic.PR 2) (y x : w.Index) (t : Have w.base (holds q y.val x.val)) :
    agrees (evaluate q (SetLogic.PR.args y x)) w.zero := by
  have e : raw (SetLogic.PR.args y x) = (fun u => SetLogic.PR.args (y.val u) (x.val u)) := by
    unfold SetLogic.PR.args
    rw [rawCons, rawCons]
    funext u
    apply congrArg (SetLogic.cons (y.val u))
    apply congrArg (SetLogic.cons (x.val u))
    funext i
    exact Fin.elim0 i
  change IsEqual w.base (programAt q (raw (SetLogic.PR.args y x))) _
  rw [e]
  exact t

theorem progress {q : SetLogic.PR 2} (p : Progress w q f.val)
    (a : Step w v) (x : v.Index)
    (k : ∀ {u} (b : Step v u) (z r : u.Index), send b (num x) = num z →
      SmallTrial.Edge engine q z r → inside u (num r) (send (a.comp b) f.name)) :
    inside v (num x) (send a f.name) := by
  rw [named]
  apply hit
  cases a with
  | @along Y L m t r s e =>
    refine p r s e x.property ?_
    intro Z J n y g y₀ l
    let v := w.after r s
    let a := Step.along w r s e
    let b := Step.wk v g
    let z : (v.lower g).Index := ⟨_,y₀⟩
    have right : agrees (evaluate q (SetLogic.PR.args z (shift b x))) (v.lower g).zero := real q _ _ l
    have k' := k b (shift b x) z (numMove b x) (revise (numberEq right))
    rw [named,trail] at k'
    exact (((f.later a).later b).read k')

theorem atoms {q : SetLogic.PR 2} (p : Progress w q f.val) :
    @SmallTrial.Atoms frame diagram w engine q f.name where
  part := by
    intro v a x t
    change World at v
    change Step w v at a
    change inside v x (send a f.name) at t
    rw [named] at t
    exact (f.later a).part t
  cover := by
    intro v a x t k
    change World at v
    exact unpackOmega (x:=x) (w:=v) t (fun b _ r => k b _ (revise r) (revise (flip r)))
  step := by
    intro v a x k
    exact f.progress p a x k

end Track

end Annotated.Layered.Ground.Numerical

namespace Annotated.Layered.SmallHistory.Chart
open Write Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Width
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {C a b t : Obj X} {P S : Family X} {k j : Nat}

section
def digit (C : Obj X) (P : Family X) : Nat → Obj X → Obj X
  | 0, a => plug P id (half C true a)
  | k+1, a => digit C P k (half C false a)

def row (C : Obj X) (P : Family X) (k : Nat) (a : Obj X) : Arithmetic.Vector X k :=
  fun x j => digit C P j.val a x

omit [Book] [WithComputation] in
theorem digitMove (C : Obj X) (P : Family X) (m : Y → X) (k : Nat) (a : Obj X) :
    digit C P k a ∘ m = digit (C ∘ m) (rebase P m) k (a ∘ m) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (half C false a)

omit [Book] [WithComputation] in
theorem rowMove (C : Obj X) (P : Family X) (m : Y → X) (k : Nat) (a : Obj X) :
    row C P k a ∘ m = row (C ∘ m) (rebase P m) k (a ∘ m) := by
  funext y j
  exact congrFun (digitMove C P m j.val a) y

variable (c₀ : Form E C 0) (s : Split (bin c₀) (nat E) P S)
include c₀ s

theorem digitAt (k : Nat) (a₀ : TermAt E a (Bin C)) : Num E (digit C P k a) := by
  induction k generalizing a with
  | zero => exact s.take (.refl E) (halfAt c₀ true a₀)
  | succ k ih => exact ih (halfAt c₀ false a₀)

theorem rowAt (k : Nat) (a₀ : TermAt E a (Bin C)) : Defined E (row C P k a) :=
  fun j => digitAt c₀ s j.val a₀

theorem same (k : Nat) (h : EqAt E a b (Bin C)) :
    EqAt E (digit C P k a) (digit C P k b) (K Counting.ℕᵢ) := by
  let d := bin c₀
  let t := digitAt (c₀.wk d.drop) (s.pull d.drop) k d.var
  let e := sameBody d (nat _) t h.first h.second h
  have f (x : Obj X) : digit (C ∘ Prod.fst) (rebase P Prod.fst) k
      (Prod.snd : X × Term → Term) ∘ (fun y => (y,x y)) = digit C P k x := by
    rw [digitMove]
    rfl
  exact (f a) ▸ (f b) ▸ e

end

section
def args (C : Obj X) (P : Family X) (k : Nat) (t : Obj X) : Arithmetic.Vector X k :=
  row C P k (root 0 C (always 0 C) t)

omit [Book] [WithComputation] in
theorem argsMove (C : Obj X) (P : Family X) (m : Y → X) (k : Nat) (t : Obj X) :
    args C P k t ∘ m = args (C ∘ m) (rebase P m) k (t ∘ m) :=
  rowMove C P m k (root 0 C (always 0 C) t)

variable (c₀ : Form E C 0) (s : Split (bin c₀) (nat E) P S)
include c₀ s

theorem argsAt (k : Nat) (t₀ : TermAt E t (total 0 C)) : Defined E (args C P k t) :=
  rowAt c₀ s k (rootAt c₀ (alwaysAt c₀) t₀)

theorem hits {ρ : Arithmetic.Vector X k} (d : Defined E ρ) :
    ∃ a, TermAt E a (Bin C) ∧
      ∀ j, EqAt E (fun x => row C P k a x j) (fun x => ρ x j) (K Counting.ℕᵢ) := by
  induction k with
  | zero => exact ⟨_,s.give (.refl E) (start E),fun j => Fin.elim0 j⟩
  | succ k ih =>
    let x := s.give (.refl E) (d 0)
    obtain ⟨_,p,g⟩ := ih (ρ := fun x j => ρ x j.succ) fun j => d j.succ
    refine ⟨_,joinAt c₀ x p,?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      exact (s.same (.refl E) (sectionEq c₀ x p true)).thenEq (s.recover (.refl E) (d 0))
    | succ j => exact (same c₀ s j.val (sectionEq c₀ x p false)).thenEq (g j)

theorem allInputs {ρ : Arithmetic.Vector X k} (d : Defined E ρ) :
    ∃ t, TermAt E t (total 0 C) ∧
      ∀ j, EqAt E (fun x => args C P k t x j) (fun x => ρ x j) (K Counting.ℕᵢ) := by
  obtain ⟨_,p,g⟩ := hits c₀ s d
  let v := extract c₀
  exact ⟨_,v.give (.refl E) p,fun j => (same c₀ s j.val (v.recover (.refl E) p)).thenEq (g j)⟩

end

section
variable {ρ σ : Arithmetic.Vector X j} {x y : Obj X}

omit [WithComputation] in
theorem pulled (r : Arrow L E m) (d : Defined E ρ) : Defined L (ρ ∘ m) :=
  fun i => (d i).pull r

def Related (E : Base X) (ρ σ : Arithmetic.Vector X j) : Prop :=
  ∀ i, EqAt E (fun u => ρ u i) (fun u => σ u i) (K Counting.ℕᵢ)

theorem vary (p : SetLogic.PR j) (i : Fin j) (d : Defined E ρ)
    (e : EqAt E x y (K Counting.ℕᵢ)) :
    EqAt E (programAt p (editAt ρ i x)) (programAt p (editAt ρ i y)) (K Counting.ℕᵢ) := by
  let t := nat E
  let w : Arithmetic.Vector (X × Term) j := fun p k => if k = i then p.2 else ρ p.1 k
  have h : Defined t.bind w := by
    intro k
    by_cases g : k = i
    · simp only [w,g,ite_true]
      exact t.var
    · simp only [w,g,ite_false]
      exact (d k).pull t.drop
  exact sameBody t (nat _) (program p w h) e.first e.second e

theorem respect (p : SetLogic.PR j) (h : Related E ρ σ) :
    EqAt E (programAt p ρ) (programAt p σ) (K Counting.ℕᵢ) := by
  let mix : Nat → Arithmetic.Vector X j := fun n u i => if i.val < n then σ u i else ρ u i
  have good (n : Nat) : Defined E (mix n) := by
    intro i
    by_cases t : i.val < n
    · simp only [mix,t,ite_true]
      exact (h i).second
    · simp only [mix,t,ite_false]
      exact (h i).first
  have climb (n : Nat) (l : n ≤ j) :
      EqAt E (programAt p ρ) (programAt p (mix n)) (K Counting.ℕᵢ) := by
    induction n with
    | zero =>
      have z : mix 0 = ρ := by funext u i; simp [mix]
      rw [z]
      exact (program p ρ (fun i => (h i).first)).same
    | succ n ih =>
      let k : Fin j := ⟨n,l⟩
      have old : editAt (mix n) k (fun u => ρ u k) = mix n := by
        funext u a
        by_cases e : a = k
        · subst a
          simp [editAt,mix,k]
        · simp [editAt,e]
      have fresh : editAt (mix n) k (fun u => σ u k) = mix (n+1) := by
        funext u a
        by_cases e : a = k
        · subst a
          simp [editAt,mix,k]
        · have t : a.val ≠ n := fun r => e (Fin.ext r)
          have k₀ : a.val < n + 1 ↔ a.val < n :=
            ⟨fun z => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z) t,Nat.lt_succ_of_lt⟩
          simp [editAt,e,mix,k₀]
      have e := vary p k (good n) (h k)
      rw [old,fresh] at e
      exact (ih (Nat.le_of_succ_le l)).thenEq e
  have final : mix j = σ := by
    funext u i
    exact ite_eq_left i.isLt
  have p₀ := climb j (Nat.le_refl _)
  rwa [final] at p₀

end

section
variable {A z v x y : Obj X} {U : Script.Row X}

def Woven (h : Form E A 0) (U : Script.Row X) : Prop :=
  let d := h.wk h.drop
  TermAt d.bind U (A ∘ Prod.fst ∘ Prod.fst)
def warp (U : Script.Row X) (m : Y → X) : Script.Row Y :=
  fun t => U ((m t.1.1,t.1.2),t.2)
def double (U : Script.Row X) (a b : Obj X) :=
  useAt U (useAt U a a) (useAt U a b)
def pack : {j : Nat} → Script.Row X → (Fin j → Obj X) → Obj X → Obj X
  | 0, _, _, y => y
  | _+1, U, xs, y => double U (xs 0) (pack U (fun i => xs i.succ) y)

omit [Book] [WithComputation] in
theorem packMove (xs : Fin j → Obj X) :
    pack U xs y ∘ m = pack (warp U m) (fun i => xs i ∘ m) (y ∘ m) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pack,pack,← ih (fun i => xs i.succ)]
    rfl

section
variable {h : Form E A 0} (c : Woven h U)
include c
omit [WithComputation]

theorem Woven.pull (r : Arrow L E m) : Woven (h.wk r) (warp U m) :=
  GeneralIIR.Tight.Section.TermAt.pull c ((r.pair h).pair (h.wk h.drop))

theorem Woven.two (e : EqAt E a b A) (f : EqAt E x y A) :
    EqAt E (useAt U a x) (useAt U b y) A :=
  let d := h.wk h.drop
  togetherBody h d e.first e.second e f.first f.second f (d.wk d.drop) c

theorem Woven.pair (e : EqAt E a b A) (f : EqAt E x y A) :
    EqAt E (double U a x) (double U b y) A :=
  c.two (c.two e e) (c.two e f)

theorem Woven.many {xs ys : Fin j → Obj X} (e : ∀ i, EqAt E (xs i) (ys i) A)
    (f : EqAt E x y A) : EqAt E (pack U xs x) (pack U ys y) A := by
  induction j with
  | zero => exact f
  | succ j ih =>
    exact c.pair (e 0) (ih (xs := fun i => xs i.succ) (ys := fun i => ys i.succ) fun i => e i.succ)
end

end

section
variable {A z v x y : Obj X} {U : Script.Row X} {ρ σ : Arithmetic.Vector X j}

def record (A z v : Obj X) (U : Script.Row X) (p : SetLogic.PR j) (ρ : Arithmetic.Vector X j) :=
  pack U (fun i => code A z v (fun x => ρ x i)) (code A z v (programAt p ρ))

omit [Book] [WithComputation] in
theorem recordMove (m : Y → X) (p : SetLogic.PR j) :
    record A z v U p ρ ∘ m =
      record (A ∘ m) (z ∘ m) (v ∘ m) (warp U m) p (ρ ∘ m) := by
  unfold record
  rw [packMove]
  rfl

variable (h : Form E A 0) (u : TermAt E z A) (r : TermAt E v (joiner A)) (c : Woven h U)
include h u r c

theorem recordEq (p : SetLogic.PR j) (e : Related E ρ σ) :
    EqAt E (record A z v U p ρ) (record A z v U p σ) A :=
  let t := respect p e
  c.many (fun i => varyAt h u r (e i).first (e i).second (e i)) (varyAt h u r t.first t.second t)

theorem recordAt (p : SetLogic.PR j) (d : Defined E ρ) : TermAt E (record A z v U p ρ) A :=
  (recordEq h u r c (ρ := ρ) (σ := ρ) p (fun i => (d i).same)).first

end

end Annotated.Layered.SmallHistory.Chart
