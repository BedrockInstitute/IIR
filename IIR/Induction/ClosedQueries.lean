module

public import IIR.Induction.Predecessors

@[expose] public section

set_option autoImplicit false

/-! Reading a hypothesis at any supplied predecessor and its proof of the edge. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def requirements (q : SetLogic.PR 2) (l : Nat) (D : Family X) (n f : Obj X) : Obj X :=
  premises acc.r l (K acc.I) (K acc.O) (K (acc.family (tree q))) (motive q l D) (Below q n) (predIndex q n) f

theorem atIndex (t : Num E n) (i : TermAt E a (Below q n)) :
    Num E (call (Below q n) (K ℕᵢ) (predIndex q n) a) :=
  use (below q t) (nat E) (index q t) i

theorem atPosition (t : Num E n) (u : TermAt E f (address q n))
    (i : TermAt E a (Below q n)) :
    TermAt E (fun x => acc.child (acc.family (tree q)) (Below q n x) (predIndex q n x) (f x) (a x)) (Reached q (call (Below q n) (K ℕᵢ) (predIndex q n) a)) :=
  (reader q E).child (below q t) (index q t) u i

theorem previous (p : Over E D l) (t : Num E n) (u : TermAt E f (address q n))
    (g : TermAt E h (requirements q l D n f)) (y : Num E m) (r : TermAt E a (holds q m n)) :
    Have E (fill D m) := by
  let b := below q t
  let m₀ := motivation q p
  let k := m₀.pull b.drop
  let w := atIndex (t.pull b.drop) b.var
  let z := atPosition (t.pull b.drop) (u.pull b.drop) b.var
  let h₀ := k.test w z
  let e := entry t y r
  let input := applyTerm b h₀ g e
  let x := atIndex t e
  let c := betaAt p x (atPosition t u e)
  let d := sameFill (nat E) p x y (identify t y r)
  exact given (input.conv (c.thenEq d))

theorem previousAll (p : Over E D l) (t : Num E n) (u : TermAt E f (address q n))
    (g : TermAt E h (requirements q l D n f)) : Have E (initial q n D) := by
  apply enough p q t
  intro Y F m y e r i z
  exact previous (reindex p r) (t.pull r) (u.pull r) (g.pull r) i z

end Transfinite

end Annotated.Script.Arithmetic

/-! Object equalities from typed judgments and transport along a numerical family. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithData] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def equalN (n m : Obj X) : Obj X := fun x => ident 0 ℕᵢ (n x) (m x)
abbrev IsEqual (E : Base X) (n m : Obj X) := Have E (equalN n m)

variable {D F₀ : Family X}
theorem reflAt (t : Num E n) : IsEqual E n n :=
  given (reflexive (nat E) t)

theorem pathTypeEq (t : Num E n) (t' : Num E x₀) (u : Num E m) (u' : Num E y₀)
    (w : EqAt E n x₀ (K ℕᵢ)) (v : EqAt E m y₀ (K ℕᵢ)) :
    Same E (equalN n m) (equalN x₀ y₀) 0 := by
  let k := nat E
  let h := nat k.bind
  exact together k h t t' w u u' v (idForm (nat _) (k.var.pull h.drop) h.var)

theorem fromJudgment (t : Num E n) (u : Num E m) (w : EqAt E n m (K ℕᵢ)) :
    IsEqual E n m :=
  (reflAt t).convert (pathTypeEq t t t u t.same w)

theorem along (p : Over E D l) (t : Num E n) (u : Num E m)
    (e : IsEqual E n m) (v : Have E (fill D n)) : Have E (fill D m) := by
  obtain ⟨_,h⟩ := e
  obtain ⟨_,q⟩ := v
  let r := nat E
  let b := q.conv (letType r p t).rev
  exact given ((move r (chooseType r p) t u h b).conv (letType r p u))

theorem congruence (d : Num (nat E).bind F₀) (t : Num E n) (u : Num E m)
    (e : IsEqual E n m) : IsEqual E (fill F₀ n) (fill F₀ m) := by
  let b := nat E
  let a := specialize b d t
  let p := idForm (nat _) (a.pull b.drop) d
  exact along p t u e (reflAt a)

end Annotated.Script.Arithmetic

/-! Use the index equality in the payload to transport the predecessor conclusion. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def segmentAt (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => Counting.node q (n x)

theorem restoreIndex (t : Num E n) (y : Num E m) (u : TermAt E f (address q m))
    (s : TermAt E b (Cargo q n (followAt q m f))) : IsEqual E m n := by
  let v := (reader q E).values (below q y) (index q y) u
  let e := unchanged (argsType q y) (access E).sig (closing y) v
  let a := switch q t (inputFor q y u) (closing y) e
  let k := (sole E 0).conv (constBeta (nat E) y (one _ 0)).rev
  let h := s.conv (a.thenEq ((reader q E).endEq y k t))
  exact given (project (idForm (nat E) y t) (one E 0) h)

theorem fromSegment (p : Over E D l) (r : Have E (progressive q D)) (t : Num E n)
    (y : Num E m) (s : TermAt E b (Cargo q n (segmentAt q m)))
    (a : Have E (premiseAt q l D (segmentAt q m) n b)) : Have E (fill D n) := by
  let k := motivation q p
  let z := below q y
  let i := index q y
  let g := endBranch q y
  let c := k.recParts z t i g s
  let h := k.eachBranch z i c.1
  let os := k.values z i c.1
  let w := use (argsType q y) (access E).sig g os
  let v := k.ihForm w t c.2
  obtain ⟨_,b₀⟩ := a
  let u := b₀.conv (k.ihRec t z i g s)
  let b₁ := project h v u
  let a₁ := previousAll p y c.1 b₁
  exact along p y t (restoreIndex t y c.1 c.2) (pay p r y a₁)

theorem fromEntry (p : Over E D l) (r : Have E (progressive q D)) (t : Num E n)
    (s : TermAt E b (Cargo q n (K (tree q))))
    (a : Have E (premiseAt q l D (K (tree q)) n b)) : Have E (fill D n) := by
  let k := motivation q p
  let f := nodes q E
  let c := k.argParts (nat E) t f s
  let e := k.ihArg t (nat E) f s
  let y := c.1
  let v := use (nat E) (access E).sig f y
  let w := segment q y
  let u := beta (nat E) ((access E).sig.wk (nat E).drop) (segment q (nat E).var) y
  let z := replaceNode p t v w u c.2
  let b₀ := c.2.conv (switch q t v w u)
  exact fromSegment p r t y b₀ (a.convert (e.thenEq z))

end Transfinite

end Annotated.Script.Arithmetic

/-! An open indexed elimination method obtained from the progressive family itself. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def basis (q : SetLogic.PR 2) (l : Nat) (D : Family X) :=
  provesStep acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive q l D)
def givenNode (q : SetLogic.PR 2) (l : Nat) (D : Family X) (n f : Obj X) :=
  support acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive q l D) n f
def localCase (q : SetLogic.PR 2) (l : Nat) (D : Family X) (n : Obj X) :=
  inductiveCase acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive q l D) n

variable (p : Over E D l) (r : Have E (progressive q D))
include p r

theorem oneNode (t : Num E n) (s : TermAt E b (Cargo q n (K (tree q)))) :
    Have E (givenNode q l D n b) := by
  let a := premisesType p t (accessible q E) s
  let k := motivation q p
  let h := k.intro k.signature t s
  let u := fromEntry (reindex p a.drop) (r.pull a.drop) (t.pull a.drop)
    (s.pull a.drop) (given a.var)
  exact imply a (k.test t h) (u.convert ((betaAt p t h).pull a.drop).rev)

theorem underIndex (t : Num E n) : Have E (localCase q l D n) := by
  let k := motivation q p
  let a := k.input k.signature t
  let i := t.pull a.drop
  let e := oneNode (q := q) (reindex p a.drop) (r.pull a.drop) i a.var
  let u := abstractArg a ((k.pull a.drop).methodType i a.var) e
  exact u

theorem method : Have E (basis q l D) := by
  let a := nat E
  let k := motivation q p
  let e := underIndex (q := q) (reindex p a.drop) (r.pull a.drop) a.var
  let u := abstractArg a ((k.pull a.drop).caseType a.var) e
  exact u

theorem onProof (t : Num E n) (w : Have E (Reached q n)) : Have E (fill D n) := by
  obtain ⟨_,h⟩ := method p r
  obtain ⟨_,a⟩ := w
  let k := motivation q p
  exact given ((k.get (k.eliminate h) t a).conv (betaAt p t a))

omit r in
theorem conclusion (w : Instantiated (allPoints q)) (g : Have E (progressive q D)) :
    Have E (prod (K ℕᵢ) D) := by
  let u := liftTo (total q single) w E
  let a := nat E
  let b := a.bind
  let f : Have b (K (allPoints q)) := u.pull a.drop
  let y := Have.atArg f (nat b) (familyOfProofs b q) a.var
  exact abstractArg a p (onProof (reindex p a.drop) (g.pull a.drop) a.var y)

end Transfinite

end Annotated.Script.Arithmetic

section
/-! Erasure is an equality of first-order terms. No equality of typed
judgements is obtained by inverting erasure. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
namespace Annotated.Counting
open Write

def Forgets (t : Term) (u : IIR.Write.Term) :=
  ∀ Γ : GeneralIIR.Context, (t Γ).erase = u Γ.length

namespace Forgets

theorem checkApp {A B f x : GeneralIIR.Term} {g y : IIR.Expr}
    (p : f.erase = g) (q : x.erase = y) :
    (GeneralIIR.Term.app A B f x).erase = IIR.Expr.app g y := by
  subst g y
  rfl

theorem checkLam {A B x : GeneralIIR.Term} {y : IIR.Expr}
    (p : x.erase = y) : (GeneralIIR.Term.lam A B x).erase = IIR.Expr.lam y := by
  subst y
  rfl

theorem checkPi {A B : GeneralIIR.Term} {C D : IIR.Expr}
    (p : A.erase = C) (q : B.erase = D) :
    (GeneralIIR.Term.pi A B).erase = IIR.Expr.pi C D := by
  subst C D
  rfl

theorem variableAt {A : Term} {n : Nat} {Γ : GeneralIIR.Context} :
    (GeneralIIR.Section.bound A n Γ).erase = IIR.Write.bound n Γ.length :=
  GeneralIIR.Section.boundErase _ _ _

macro "forgetWords" : tactic =>
  `(tactic| repeat' first | rfl | apply checkApp | apply checkLam | apply checkPi | apply variableAt)

theorem bound (A : Term) (h : Nat) :
    Forgets (GeneralIIR.Section.bound A h) (IIR.Write.bound h) :=
  GeneralIIR.Section.boundErase A h

theorem app {f x : Term} {g y : IIR.Write.Term} {A : Term} {B : Term → Term}
    (p : Forgets f g) (q : Forgets x y) :
    Forgets (Write.app A B f x) (IIR.Write.app g y) := by
  intro Γ
  exact checkApp (p Γ) (q Γ)

theorem lam {A : Term} {B t : Term → Term} {u : IIR.Write.Term → IIR.Write.Term}
    (h : ∀ s x, Forgets s x → Forgets (t s) (u x)) :
    Forgets (Write.lam A B t) (IIR.Write.lam u) := by
  intro Γ
  exact congrArg IIR.Expr.lam (h _ _ (bound A Γ.length) (A Γ :: Γ))

theorem pi {A : Term} {B : Term → Term} {C : IIR.Write.Term}
    {D : IIR.Write.Term → IIR.Write.Term} (h : Forgets A C)
    (k : ∀ s x, Forgets s x → Forgets (B s) (D x)) :
    Forgets (Write.pi A B) (IIR.Write.pi C D) := by
  intro Γ
  exact checkPi (h Γ) (k _ _ (bound A Γ.length) (A Γ :: Γ))

theorem nat : Forgets ℕᵢ IIR.Counting.ℕᵢ := by
  intro Γ
  forgetWords

theorem start : Forgets zero IIR.Counting.zero := by
  intro Γ
  forgetWords

theorem shift {n : Term} {m : IIR.Write.Term} (a : Forgets n m) :
    Forgets (next n) (IIR.Counting.next m) := by
  intro Γ
  forgetWords
  exact a _

theorem entry {n : Term} {m : IIR.Write.Term} (a : Forgets n m) :
    Forgets (Counting.entry n) (IIR.Counting.entry m) := by
  intro Γ
  forgetWords
  exact a _

theorem step {n : Term} {m : IIR.Write.Term} (a : Forgets n m) :
    Forgets (val (unit 0) ℕᵢ (Counting.step.fst n) (star 0))
      (IIR.Write.app (IIR.Counting.step.fst m) (IIR.Write.star 0)) := by
  intro Γ
  forgetWords
  exact a _

end Forgets
end Annotated.Counting

end

section
/-! Erasing the natural-number eliminator, including the motive and
recursive fields. The step relates terms in every extended context. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
namespace Annotated.Counting.Forgets
open Write

variable {s : Term → Term → Term} {k : IIR.Write.Term → IIR.Write.Term → IIR.Write.Term}
  {z t : Term} {w u : IIR.Write.Term}

def Preserves (s : Term → Term → Term) (k : IIR.Write.Term → IIR.Write.Term → IIR.Write.Term) :=
  ∀ ⦃n m h i⦄, Forgets n m → Forgets h i → Forgets (s n h) (k m i)

theorem cases (a : Forgets z w) (b : Preserves s k) :
    Forgets (alg z s) (IIR.Counting.alg w k) := by
  intro Γ
  forgetWords
  all_goals first | exact a _ | apply b
  all_goals apply step
  all_goals apply bound

theorem recursor (a : Forgets z w) (b : Preserves s k) (c : Forgets t u) :
    Forgets (recurse z s t) (IIR.Counting.recurse w k u) := by
  intro Γ
  exact checkApp (checkApp (by forgetWords) (cases a b Γ)) (c Γ)

end Annotated.Counting.Forgets

end

section
/-! Pointwise erasure of all primitive recursive programs, with no
restriction on how primitive recursion and composition are nested. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
namespace Annotated.Counting.Forgets
open Write SetLogic

variable {d : Nat} {xs : Fin d → Term} {ys : Fin d → IIR.Write.Term}
  {x y : Term} {x' y' : IIR.Write.Term}

theorem consEq (h : Forgets x x') (p : ∀ i, Forgets (xs i) (ys i)) :
    ∀ i, Forgets (cons x xs i) (cons x' ys i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact p j

theorem program (q : PR d) (h : ∀ i, Forgets (xs i) (ys i)) :
    Forgets (interpret q xs) (IIR.Counting.interpret q ys) := by
  induction q with
  | null => exact start
  | next => exact shift (h 0)
  | var i => exact h i
  | comp f g ih jh =>
    rw [interpret,IIR.Counting.interpret]
    exact ih (fun i => jh i h)
  | prec z s ih jh =>
    rw [interpret,IIR.Counting.interpret]
    apply recursor (ih (fun i => h i.succ)) _ (h 0)
    intro n m u v e p
    exact jh (consEq e (consEq p (fun i => h i.succ)))

theorem edge (q : PR 2) (p : Forgets y y') (t : Forgets x x') :
    Forgets (Counting.edge q y x) (IIR.Counting.edge q y' x') := by
  intro Γ
  have h : ∀ j, Forgets (PR.args y x j) (PR.args y' x' j) :=
    consEq p (consEq t (fun i => Fin.elim0 i))
  exact checkApp (checkApp (checkApp rfl (nat Γ)) (program q h Γ)) (start Γ)

theorem tree (q : PR 2) :
    Forgets (Counting.tree q) (IIR.Counting.tree q) := by
  intro Γ
  repeat' first | rfl | exact nat _ | apply checkApp | apply checkLam | apply checkPi | apply variableAt
  all_goals apply program
  all_goals apply consEq (bound _ _)
  all_goals apply consEq (bound _ _)
  all_goals intro i; exact Fin.elim0 i

theorem atPoint (q : PR 2) (p : Forgets x x') :
    Forgets (Counting.atPoint q x) (IIR.Counting.atPoint q x') := by
  intro Γ
  exact checkApp (checkApp (by forgetWords) (tree q Γ)) (p Γ)

theorem allPoints (q : PR 2) :
    Forgets (Counting.allPoints q) (IIR.Counting.allPoints q) :=
  pi nat (fun _ _ p => atPoint q p)

end Annotated.Counting.Forgets

theorem Annotated.eraseAccAll (q : SetLogic.PR 2) :
    (Annotated.AccAll q).erase = IIR.AccAll q :=
  Annotated.Counting.Forgets.allPoints q []

end

/-! Any checking tree on a matching displayed signature erases to the
old accessibility judgment for the very same program. -/
namespace Annotated

theorem eraseTree {d : GeneralIIR.Display} (h : GeneralIIR.Matches d) {q : SetLogic.PR 2}
    {t : GeneralIIR.Term} (s : GeneralIIR.Tree d (.has [] t (AccAll q))) :
    IIR.Deriv (.has [] t.erase (IIR.AccAll q)) := by
  rw [← eraseAccAll q]
  exact s.erase h

theorem eraseProves {d : GeneralIIR.Display} (h : GeneralIIR.Matches d) {q : SetLogic.PR 2}
    (s : ∃ t : GeneralIIR.Term, GeneralIIR.Section.Check d (.has [] t (AccAll q))) :
    IIR.Proves q := by
  obtain ⟨t,⟨p⟩⟩ := s
  exact ⟨t.erase,eraseTree h p⟩

end Annotated

/-! Accessibility is exactly closure under the object-calculus induction
rule. For the reverse implication it suffices to use the closed level-zero
instance whose predicate is accessibility itself. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] (q : SetLogic.PR 2)

def testInduction : Prop :=
  ∀ {X : Type} {E : Base X} {l : Nat} {D : Family X}, Over E D l →
    Have E (progressive q D) → Have E (prod (K ℕᵢ) D)

def groundInduction : Prop :=
  ∀ {D : Family Unit}, Over single D 0 →
    Have single (progressive q D) → Have single (prod (K ℕᵢ) D)

theorem recurseOnTree (E : Base Unit) :
    Have E (progressive q (Reached q Prod.snd)) := by
  apply byStep q (member q (nat E).var)
  intro Y F m n e i w
  obtain ⟨_,p⟩ := w
  exact given (attachTerm q i p)

theorem groundEnough (p : groundInduction q) :
    Instantiated (allPoints q) :=
  (proofIff q).mpr (p (member q (nat single).var) (recurseOnTree q single))

theorem testIff :
    (∃ t : GeneralIIR.Term, GeneralIIR.Section.Check table (.has [] t (AccAll q))) ↔
      testInduction q := by
  constructor
  · intro t X E l D p g
    exact Transfinite.conclusion p t g
  · intro h
    exact groundEnough q (fun p w => h p w)

theorem groundIff : groundInduction q ↔ testInduction q := by
  constructor
  · exact fun t => (testIff q).mp (groundEnough q t)
  · exact fun t _ p w => t p w

theorem groundToOriginal (h : GeneralIIR.Matches table) (p : groundInduction q) :
    IIR.Proves q :=
  eraseProves h ((testIff q).mpr ((groundIff q).mp p))

end Annotated.Script.Arithmetic

/-! The actual question asked in the annotated theory. Both the goal
formation proof and the syntax comparison are uniform in the program.
Neither uses the lower-bound construction. -/
namespace Annotated.Endpoint
open Script.Arithmetic
attribute [local instance] Model.book

def question : Model.Question where
  goal := AccAll
  valid := wellFormed
  compare := eraseAccAll

@[simp] theorem goal (q : SetLogic.PR 2) : question.goal q = AccAll q := rfl

theorem checked (q : SetLogic.PR 2) :
    Model.Derives (AccAll q) ↔ question.language.proves q :=
  question.instanceAt q

theorem faithful : GeneralIIR.Standard question.language := question.standard

theorem procedure (q : SetLogic.PR 2) :
    question.language.proves q ↔ testInduction q :=
  (checked q).symm.trans (testIff q)

theorem closed (q : SetLogic.PR 2) :
    question.language.proves q ↔ groundInduction q :=
  (procedure q).trans (groundIff q).symm

theorem erase {q : SetLogic.PR 2} (p : question.language.proves q) : IIR.Proves q :=
  faithful.forget p

end Annotated.Endpoint
