module

public import IIR.Tests.Relativization

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Compile a membership atom into a local guard, quantifying over exactly the
branches of the original name on the right. -/
def memberTests (i : Nat) (F t x y : Obj X) : Panel X :=
  fun q b => val (Name i (Name i F) q) (Name i F q)
    (val (Name i (Name i F) q) (answerType i F q) (compareNames i F t q) (x q))
    (val (Ix i (Name i F) y q) (Name i (Name i F) q) (child i (Name i F) y q) b)

def containsName (i : Nat) (F t x y : Obj X) :=
  boundedSome i F t (Ix i (Name i F) y) (applied (Ix i (Name i F) y) (Name i F) (gate i (Name i F) y)) (memberTests i F t x y)

omit [Book] [WithTrees] in
theorem memberTestsMove (i : Nat) (F t x y : Obj X) (m : Y → X) (a : Obj Y) :
    atIndex (memberTests i F t x y ∘ m) a = equalNames i (F ∘ m) (t ∘ m) (x ∘ m)
      (below i (Name i (F ∘ m)) (y ∘ m) a) := by
  unfold equalNames
  rw [← compilerMove]
  rfl

omit [Book] [WithTrees] in
theorem checksMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X)
    (m : Y → X) (a : Obj Y) :
    Place.right (checks i i (Name i F) M (values i F M D) false x y ∘ m) a =
      logicalEq i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m)
        (below i (Name i (F ∘ m)) (y ∘ m) a) := by
  unfold logicalEq similar
  rw [← valueMove,← nameMove]
  rfl

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s h x₀ y₀

theorem testEach [Deep i] :
    Indexed E i F M D (Ix i (Name i F) y) (memberTests i F t x y)
      (checks i i (Name i F) M (values i F M D) false x y) := by
  refine ⟨size s.namesTy y₀,?_⟩
  intro Y L m a r a₀
  rw [memberTestsMove,checksMove]
  let u := s.pull r
  exact equality u (h.pull r) (x₀.pull r) ((decode u).sub (y₀.pull r) a₀)

theorem membership [Deep i] :
    Represents E i F M D (containsName i F t x y)
      (member i i (Name i F) M (values i F M D) x y) :=
  (gatesRead s (size s.namesTy y₀) (gates s.namesTy y₀)).some s h (testEach s h x₀ y₀)

end

section
open Bounded (Code change)
variable {k : Nat}

section
/-! Compile bounded formulas in the pure membership language into local guards by
recursion. Quantifiers expand only over existing branches. -/
def onBranches (i : Nat) (F y : Obj X) (ρ : Fin k → Obj X) : Fin (k+1) → Obj (X × Word) :=
  SetLogic.cons (below i (Name i (next F)) (next y) Prod.snd) (change ρ Prod.fst)

def matrixAt (i : Nat) : {k : Nat} → Code k → {X : Type} → Obj X → Obj X →
    (Fin k → Obj X) → Obj X
  | _, .mem x y, _, F, t, ρ => containsName i F t (ρ x) (ρ y)
  | _, .deny p, _, F, t, ρ => negate i F t (matrixAt i p F t ρ)
  | _, .meet p q, _, F, t, ρ => conjoin i F t (matrixAt i p F t ρ) (matrixAt i q F t ρ)
  | _, .seek y p, _, F, t, ρ =>
    boundedSome i F t (Ix i (Name i F) (ρ y)) (applied (Ix i (Name i F) (ρ y)) (Name i F) (gate i (Name i F) (ρ y)))
      (Function.curry (matrixAt i p (next F) (next t) (onBranches i F (ρ y) ρ)))

omit [Book] [WithTrees] in
theorem containsMove (i : Nat) (F t x y : Obj X) (m : Y → X) :
    containsName i F t x y ∘ m =
    containsName i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := by
  have e : memberTests i F t x y ∘ m =
      memberTests i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := by
    unfold memberTests
    rw [← compilerMove]
    rfl
  unfold containsName
  rw [← e]
  rfl

omit [Book] [WithTrees] in
theorem branchChange (i : Nat) (F y : Obj X) (ρ : Fin k → Obj X) (m : Y → X) (a : Obj Y) :
    change (onBranches i F y ρ) (fun u => (m u,a u)) =
      SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m) := by
  unfold onBranches
  rw [Bounded.consChange]
  rfl

end

section
/-! Substitute again in the same compiled formula without choosing any new reply. -/
omit [Book] [WithTrees] in
theorem boundedSomeMove (i : Nat) (F t I : Obj X) (A B : Panel X) (m : Y → X) :
    boundedSome i F t I A B ∘ m =
      boundedSome i (F ∘ m) (t ∘ m) (I ∘ m) (A ∘ m) (B ∘ m) := rfl

omit [Book] [WithTrees] in
theorem matrixMove (i : Nat) (c : Code k) (F t : Obj X) (ρ : Fin k → Obj X) (m : Y → X) :
    matrixAt i c F t ρ ∘ m = matrixAt i c (F ∘ m) (t ∘ m) (change ρ m) := by
  induction c generalizing X Y with
  | mem x y => exact containsMove i F t (ρ x) (ρ y) m
  | deny p h => rw [matrixAt,matrixAt,negateMove,h]
  | meet p q h l => rw [matrixAt,matrixAt,conjoinMove,h,l]
  | seek y p h =>
    have e : Function.curry (matrixAt i p (next F) (next t) (onBranches i F (ρ y) ρ)) ∘ m =
        Function.curry (matrixAt i p (next (F ∘ m)) (next (t ∘ m))
          (onBranches i (F ∘ m) (change ρ m y) (change ρ m))) := by
      let u : Y × Word → X × Word := fun q => (m q.1,q.2)
      have g : change (onBranches i F (ρ y) ρ) u =
          onBranches i (F ∘ m) (change ρ m y) (change ρ m) :=
        branchChange i F (ρ y) ρ (m ∘ Prod.fst) Prod.snd
      have z := h (next F) (next t) (onBranches i F (ρ y) ρ) u
      rw [g] at z
      exact congrArg Function.curry z
    rw [matrixAt,matrixAt,boundedSomeMove,e]
    rfl

omit [Book] [WithTrees] in
theorem branchBody (i : Nat) (c : Code (k+1)) (F t y : Obj X) (ρ : Fin k → Obj X)
    (m : Y → X) (a : Obj Y) :
    atIndex (Function.curry (matrixAt i c (next F) (next t) (onBranches i F y ρ)) ∘ m) a =
    matrixAt i c (F ∘ m) (t ∘ m)
      (SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m)) := by
  have e := matrixMove i c (next F) (next t) (onBranches i F y ρ) (fun u => (m u,a u))
  rw [branchChange] at e
  exact e

end

end

section
/-! Each original bounded formula has one local guard interpretation valid in every
open environment. -/
open Bounded (Code Env change openAt)
variable {k : Nat}

def MatrixHolds (i : Nat) (c : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {F t : Obj X} {M : Room X} {D : Grid X},
    Sense E i i F M D → Lit E F M D t → ∀ {ρ : Fin k → Obj X},
    Env E i (Name i F) ρ →
    Represents E i F M D (matrixAt i c F t ρ) (Bounded.val i i (Name i F) M (values i F M D) c ρ)

omit [Book] [WithTrees] in
theorem belowAtArg (i : Nat) (F y : Obj X) (M : Room X) (D : Grid X)
    (p : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) (a : Obj Y) :
    Place.right (atChild i (Name i F) y (openAt i i (Name i F) M (values i F M D) p ρ) ∘ m) a =
    Bounded.val i i (Name i (F ∘ m)) (M.to m) (values i (F ∘ m) (M.to m) (D ∘ m))
      p (SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m)) := by
  change Place.right (openAt i i (Name i F) M (values i F M D) p ρ ∘ m)
    (below i (Name i (F ∘ m)) (y ∘ m) a) = _
  rw [Bounded.shiftOpen,nameMove,valueMove,Bounded.entry]

theorem branchTest [Deep i] {c : Code (k+1)} (p : MatrixHolds i c)
    (s : Sense E i i F M D) (h : Lit E F M D t) {ρ : Fin k → Obj X}
    (d : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Indexed E i F M D (Ix i (Name i F) y)
      (Function.curry (matrixAt i c (next F) (next t) (onBranches i F y ρ)))
      (atChild i (Name i F) y (openAt i i (Name i F) M (values i F M D) c ρ)) := by
  refine ⟨size s.namesTy y₀,?_⟩
  intro Y L m a r a₀
  rw [branchBody,belowAtArg]
  exact p (s.pull r) (h.pull r) ((d.pull r).more ((decode (s.pull r)).sub (y₀.pull r) a₀))

theorem matrixSound (i : Nat) [Deep i] (c : Code k) : MatrixHolds i c := by
  induction c with
  | mem x y =>
    intro X E F t M D s h ρ d
    exact membership s h (d x) (d y)
  | deny p a =>
    intro X E F t M D s h ρ d
    exact (a s h d).not s h
  | meet p q a b =>
    intro X E F t M D s h ρ d
    exact (a s h d).and s h (b s h d)
  | seek y c a =>
    intro X E F t M D s h ρ d
    exact (gatesRead s (size s.namesTy (d y)) (gates s.namesTy (d y))).some
      s h (branchTest a s h d (d y))

end

section
open Bounded (Code Env change)

section
variable {k : Nat} {ρ : Fin k → Obj X}

section
/-! Form the formula once in the source field. Its interpretation in any valid target
field recovers the same bounded assertion at each position. -/
def localCode (i : Nat) (M : Room X) (c : Code k) (ρ : Fin k → Obj X) :=
  matrixAt i c (family i M.pt) (bright i M) ρ

def evaluated (i : Nat) (M N : Room X) (π : Place.Row X) (c : Code k) (ρ : Fin k → Obj X) :=
  Bounded.val i i (localNames i M) N
    (values i (family i M.pt) N (forwards N π (words i M))) c ρ

omit [Book] [WithTrees] in
theorem localMove (i : Nat) (M : Room X) (c : Code k) (ρ : Fin k → Obj X) (m : Y → X) :
    localCode i M c ρ ∘ m = localCode i (M.to m) c (change ρ m) :=
  matrixMove i c (family i M.pt) (bright i M) ρ m

theorem localMeaning [Deep i] (u : View E i i M N π) (c : Code k)
    (d : Env E i (localNames i M) ρ) (w₀ : Here E N w) :
    Has E (meaning i M N π (localCode i M c ρ)) w ↔ Has E (evaluated i M N π c ρ) w :=
  (matrixSound i c (along u) (litAlong u) d).atPoint w₀

theorem codeTyped [Deep i] (p : Site E i M) (c : Code k)
    (d : Env E i (localNames i M) ρ) : TermAt E (localCode i M c ρ) (localNames i M) :=
  (matrixSound i c (localWords p) (alwaysOn p) d).code

end

section
/-! Bind the new name once as an object variable. Compile the body in that context and
derive the application law by β in the object calculus. -/
def withName (i : Nat) (M : Room X) (c : Code (k+1)) (ρ : Fin k → Obj X) :=
  localCode i (M.to Prod.fst) c (SetLogic.cons Prod.snd (change ρ Prod.fst))

def predicate (i : Nat) (M : Room X) (c : Code (k+1)) (ρ : Fin k → Obj X) :=
  funOf (Name i (localNames i M)) (localNames i M) (withName i M c ρ)

theorem withNameAt [Deep i] (p : Site E i M) (c : Code (k+1))
    (d : Env E i (localNames i M) ρ) :
    TermAt (names (localWords p).namesTy).bind (withName i M c ρ) (next (localNames i M)) := by
  let h := names (localWords p).namesTy
  exact codeTyped (p.pull h.drop) c ((d.pull h.drop).more h.var)

theorem predicateAt [Deep i] (p : Site E i M) (c : Code (k+1))
    (d : Env E i (localNames i M) ρ) :
    TermAt E (predicate i M c ρ) (line (Name i (localNames i M)) (localNames i M)) :=
  funLam (names (localWords p).namesTy) (localWords p).namesTy (withNameAt p c d)

theorem predicateBeta [Deep i] (p : Site E i M) (c : Code (k+1))
    (d : Env E i (localNames i M) ρ) (x₀ : TermAt E x (Name i (localNames i M))) :
    EqAt E (call (Name i (localNames i M)) (localNames i M) (predicate i M c ρ) x) (localCode i M c (SetLogic.cons x ρ)) (localNames i M) := by
  let h := names (localWords p).namesTy
  have e : fill (withName i M c ρ) x = localCode i M c (SetLogic.cons x ρ) := by
    refine (localMove i (M.to Prod.fst) c (SetLogic.cons Prod.snd (change ρ Prod.fst))
      (fun q => (q,x q))).trans ?_
    rw [Bounded.consChange]
    rfl
  rw [← e]
  exact Script.beta h ((localWords p).namesTy.wk h.drop) (withNameAt p c d) x₀

end

section
/-! Form the open predicate before the future position and new input are known.
Application along the given projection recovers the original matrix pointwise. -/
omit [Book] [WithTrees] in
theorem predicateMove (i : Nat) (M : Room X) (c : Code (k+1)) (ρ : Fin k → Obj X)
    (m : Y → X) :
    predicate i M c ρ ∘ m = predicate i (M.to m) c (change ρ m) := by
  have h := localMove i (M.to Prod.fst) c (SetLogic.cons Prod.snd (change ρ Prod.fst))
    (fun r : Y × _ => (m r.1,r.2))
  rw [Bounded.consChange] at h
  exact congrArg (funOf ((Name i (localNames i M)) ∘ m) ((localNames i M) ∘ m)) h

theorem atName [Deep i] (u : View E i i M N π) (c : Code (k+1))
    (d : Env E i (localNames i M) ρ) (x₀ : TermAt E x (Name i (localNames i M)))
    (w₀ : Here E N w) :
    Has E (meaning i M N π (call (Name i (localNames i M)) (localNames i M) (predicate i M c ρ) x)) w ↔
      Has E (evaluated i M N π c (SetLogic.cons x ρ)) w := by
  let h := read u
  let f := use h.namesTy h.syntaxTy (predicateAt u.source c d) x₀
  let e := h.guardEq f (codeTyped u.source c (d.more x₀)) (predicateBeta u.source c d x₀) w₀
  exact Iff.trans ⟨fun z => z.byEq e,fun z => z.byEq e.rev⟩ (localMeaning u c (d.more x₀) w₀)

end

end

section
variable {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}

section
/-! Supply the first object variable of a binary matrix through any typed family of
names. The second still ranges over the whole name domain. -/
def queries (i : Nat) (M : Room X) := line (Name i (localNames i M)) (localNames i M)

def relation (i : Nat) (M : Room X) (I : Obj X) (c : Code (k+2)) (ρ : Fin k → Obj X) (u : Family X) :=
  funOf I (queries i M) (predicate i (M.to Prod.fst) c (SetLogic.cons u (change ρ Prod.fst)))

omit [Book] [WithTrees] in
theorem relationMove (i : Nat) (M : Room X) (I : Obj X) (c : Code (k+2)) (ρ : Fin k → Obj X)
    (u : Family X) (m : Y → X) :
    relation i M I c ρ u ∘ m =
      relation i (M.to m) (I ∘ m) c (change ρ m) (u ∘ fun q => (m q.1,q.2)) := by
  have h := predicateMove i (M.to Prod.fst) c (SetLogic.cons u (change ρ Prod.fst))
    (fun r : Y × Word => (m r.1,r.2))
  rw [Bounded.consChange] at h
  exact congrArg (funOf (I ∘ m) (queries i M ∘ m)) h

theorem queryType [Deep i] (p : Site E i M) : Form E (queries i M) (i+1) :=
  let h := (localWords p).namesTy
  (funSpace (names h) h).level (Nat.max_self _)

theorem relationAt [Deep i] (p : Site E i M) (c : Code (k+2))
    (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (Name i (localNames i M)))) :
    TermAt E (relation i M I c ρ u) (line I (queries i M)) :=
  funLam b (queryType p) (predicateAt (p.pull b.drop) c ((d.pull b.drop).more v))

theorem relationBeta [Deep i] (p : Site E i M) (c : Code (k+2))
    (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (Name i (localNames i M))))
    (x₀ : TermAt E x I) :
    EqAt E (call I (queries i M) (relation i M I c ρ u) x)
      (predicate i M c (SetLogic.cons (fill u x) ρ)) (queries i M) := by
  have e := predicateMove i (M.to Prod.fst) c (SetLogic.cons u (change ρ Prod.fst))
    (fun q => (q,x q))
  rw [Bounded.consChange] at e
  change fill _ x = predicate i M c (SetLogic.cons (fill u x) ρ) at e
  rw [← e]
  exact Script.beta b ((queryType p).wk b.drop)
    (predicateAt (p.pull b.drop) c ((d.pull b.drop).more v)) x₀

end

section
/-! Supply the first argument, then apply to every available name. Both applications
use the same original object function. -/
theorem response [Deep i] (v₀ : View E i i M N π) (c : Code (k+2))
    (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (Name i (localNames i M))))
    (x₀ : TermAt E x I) (y₀ : TermAt E y (Name i (localNames i M))) (w₀ : Here E N w) :
    Has E (meaning i M N π (call (Name i (localNames i M)) (localNames i M) (call I (queries i M) (relation i M I c ρ u) x) y)) w ↔
      Has E (evaluated i M N π c (SetLogic.cons y (SetLogic.cons (fill u x) ρ))) w := by
  let h := read v₀
  let p := v₀.source
  have a : TermAt E (fill u x) (Name i (localNames i M)) := v.pull (x₀.insert b)
  let q := d.more a
  let f := use b (queryType p) (relationAt p c d b v) x₀
  let r := relationBeta p c d b v x₀
  let m := applyEq h.namesTy (h.syntaxTy.wk h.namesTy.drop) r y₀ y₀.same
  let e := h.guardEq (use h.namesTy h.syntaxTy f y₀)
    (use h.namesTy h.syntaxTy (predicateAt p c q) y₀) m w₀
  exact Iff.trans ⟨fun z => z.byEq e,fun z => z.byEq e.rev⟩ (atName v₀ c q y₀ w₀)

theorem respond [Deep i] {N : Room Y} {π : Place.Row Y} {x y w : Obj Y}
    (c : Code (k+2)) (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (Name i (localNames i M))))
    (r : Arrow L E m) (s : View L i i (M.to m) N π)
    (x₀ : TermAt L x (I ∘ m)) (y₀ : TermAt L y (Name i (localNames i (M.to m)))) (w₀ : Here L N w) :
    Has L (meaning i (M.to m) N π (call ((Name i (localNames i M)) ∘ m) ((localNames i M) ∘ m)
      (call (I ∘ m) (queries i M ∘ m) (relation i M I c ρ u ∘ m) x) y)) w ↔
      Has L (evaluated i (M.to m) N π c (SetLogic.cons y
        (SetLogic.cons (fun q => u (m q,x q)) (change ρ m)))) w := by
  rw [relationMove]
  exact response s c (d.pull r) (b.wk r) (v.pull (r.pair b)) x₀ y₀ w₀

end

end

end

end Mahlo.VTree.Guard
end Annotated.Layered
