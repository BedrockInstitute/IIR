module

public import IIR.Tests.Interpretation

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
namespace Model
variable {j : Nat} {G H : Grid X}

section
/-! Transport the higher reading along the reconstruction path of the original name.
Substitution uses only that path and judgemental equality of the guards. -/
variable (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s x₀ y₀

theorem followPath [Layered.Fits j] [Deep i] (z₀ : TermAt E z (Name i (Name i F))) (w₀ : Here E M w)
    (e : Able E (ObjectTrees.equate (i+1) (Name i (Name i F)) x z)) :
    Has E (Place.right D (equalNames i F t x y)) w ↔
    Has E (Place.right D (equalNames i F t z y)) w := by
  obtain ⟨_,_,src,h⟩ := s.origin
  let u := s.target
  let A := u.namesTy
  let r := A.drop
  let k := use (A.wk r) (answerTypeAt src |>.wk r) ((compareNamesAt src h).pull r) A.var
  let f := use (A.wk r) (src.namesTy.wk r) k (y₀.pull r)
  exact ObjectTrees.bothPaths A ((u.light r f).typed.use (w₀.pull r)) x₀ z₀ e

theorem readEquation [Layered.Fits j] [Deep i] (w₀ : Here E M w) :
    Has E (Place.right D (equalNames i F t x y)) w ↔
    Has E (Place.right D (equation i F t x y)) w := by
  obtain ⟨_,_,src,h⟩ := s.origin
  let p := spine src.namesTy
  let v := p.reconstruction x₀
  let e := s.target.guardEq (equalNamesAt src h v y₀) (equationAt src h x₀ y₀)
    (byConstructor src h x₀ y₀) w₀
  let u := s.target
  let A := answerTypeAt src
  let r := A.drop
  let q := use (u.namesTy.wk r) (src.namesTy.wk r) A.var (y₀.pull r)
  let d := (u.light r q).typed.use (w₀.pull r)
  exact (ObjectTrees.bothPaths A d (use u.namesTy A (compareNamesAt src h) v)
    (use u.namesTy A (compareNamesAt src h) x₀)
    (p.foldPath A (stepTyped src h) x₀)).symm.trans
    ⟨fun a => a.byEq e,fun a => a.byEq e.rev⟩

end

section
/-! Transfer each child comparison to the target level, then combine them to interpret
both directions of the cover. -/
structure BelowTotal (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (t x : Obj X) : Prop where
  belowAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y},
    Arrow L E m → TermAt L a (Ix i (Name i F) x ∘ m) →
    Total L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (below i (Name i (F ∘ m)) (x ∘ m) a)

omit [Book] [WithTrees] in
theorem ixPull (i : Nat) (F x : Obj X) (m : Y → X) :
    Ix i (Name i F) x ∘ m = Ix i (Name i (F ∘ m)) (x ∘ m) := rfl

omit [WithTrees] in
theorem BelowTotal.pull (p : BelowTotal E i j F M D t x) (r : Arrow L E m) :
    BelowTotal L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) :=
  by
    refine ⟨?_⟩
    intro Z K n a u a₀
    rw [← ixPull] at a₀
    exact p.belowAt (r.comp u) a₀

omit [Book] [WithTrees] in
theorem crossMove (i : Nat) (F I g y : Obj X) (m : Y → X) :
    cross i F I g y ∘ m = cross i (F ∘ m) (I ∘ m) (g ∘ m) (y ∘ m) := rfl

variable (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
    (d : BelowTotal E i j F M D t x)
include s x₀ y₀ d

theorem trueEntries [Deep j] [Deep i] :
    Entries E i j F M D (Ix i (Name i F) x) (Ix i (Name i F) y)
      (cross i F (Ix i (Name i F) x) (childFunctions i F t x) y) (entries i j F M D x y) := by
  refine ⟨?_⟩
  intro Y L m a b r a₀ b₀
  rw [crossMove,childFunctionsMove,entriesMove]
  let u := s.pull r
  let z := (d.belowAt r a₀).test (GeneralIIR.Tight.Section.Arrow.refl _) ((u.target).sub (y₀.pull r) b₀)
  exact composed u (x₀.pull r) (y₀.pull r) a₀ b₀ z

theorem equationReads [Deep j] [Deep i] :
    Represents E i j F M D (equation i F t x y)
      (window i j (Name i F) M D x y) :=
  (trueEntries s x₀ y₀ d).compared s
    (gatesRead s (size s.target.syntaxTy x₀) (gates s.target.syntaxTy x₀))
    (gatesRead s (size s.target.syntaxTy y₀) (gates s.target.syntaxTy y₀))

theorem trueAtPoint [Deep j] [Deep i] (w₀ : Here E M w) :
    Has E (Place.right D (equalNames i F t x y)) w ↔
    Has E (logicalEq i j F M D x y) w :=
  (readEquation s x₀ y₀ w₀).trans (((equationReads s x₀ y₀ d).atPoint w₀).trans
    ((s.target).unfoldPair x₀ y₀ w₀).symm)

end

section
/-! For all well-typed names the fixed comparison program computes set equality at
every target level satisfying the three semantic laws. -/
variable (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F)))
include s x₀

theorem accurateAt [Deep i] [Deep j] (d : BelowTotal E i j F M D t x) (y₀ : TermAt E y (Name i (Name i F))) :
    Accurate E i j F M D t x y := by
  obtain ⟨_,_,src,h⟩ := s.origin
  refine ⟨⟨equalNamesAt src h x₀ y₀,s.target.similarAt x₀ y₀,?_⟩⟩
  intro Y L m w r w₀
  change Has L (Place.right (D ∘ m) (equalNames i F t x y ∘ m)) w ↔ _
  rw [equalMove,logicalMove]
  exact trueAtPoint (s.pull r) (x₀.pull r) (y₀.pull r) (d.pull r) w₀

theorem stepAll [Deep j] [Deep i] (d : BelowTotal E i j F M D t x) : Total E i j F M D t x := by
  refine ⟨?_⟩
  intro Y L m y r y₀
  exact accurateAt (s.pull r) (x₀.pull r) (d.pull r) y₀

theorem allEqual [Deep i] [Deep j] : Total E i j F M D t x := by
  refine infer (T := allRights i j F M D t) s.target.syntaxTy (sayInduction s) x₀ ?_
  intro Y L m y r y₀ ih
  refine stepAll (s.pull r) y₀ ⟨?_⟩
  intro Z K n a u a₀
  exact ih u a₀

theorem equality [Deep j] [Deep i] (y₀ : TermAt E y (Name i (Name i F))) :
    Represents E i j F M D (equalNames i F t x y) (logicalEq i j F M D x y) :=
  ((allEqual s x₀).test (GeneralIIR.Tight.Section.Arrow.refl _) y₀).accepts

end

section
/-! The membership test uses bounded existence over the original branches. Across
levels the child comparison is read as set equality. -/
omit [Book] [WithTrees] in
theorem checksMove (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X)
    (m : Y → X) (a : Obj Y) :
    Place.right (checks i j (Name i F) M D false x y ∘ m) a =
      logicalEq i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m)
        (below i (Name i (F ∘ m)) (y ∘ m) a) := by
  unfold logicalEq similar
  rw [← nameMove]
  rfl

variable (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s x₀ y₀

theorem testEach [Deep i] [Deep j] :
    Indexed E i j F M D (Ix i (Name i F) y) (memberTests i F t x y)
      (checks i j (Name i F) M D false x y) := by
  refine ⟨size s.target.syntaxTy y₀,?_⟩
  intro Y L m a r a₀
  rw [memberTestsMove,checksMove]
  let u := s.pull r
  exact equality u (x₀.pull r) ((u.target).sub (y₀.pull r) a₀)

theorem membership [Deep j] [Deep i] :
    Represents E i j F M D (containsName i F t x y)
      (member i j (Name i F) M D x y) :=
  (gatesRead s (size s.target.syntaxTy y₀) (gates s.target.syntaxTy y₀)).some s (testEach s x₀ y₀)

end

section
/-! Preserve every bounded matrix. The semantic laws determine the target level, while
the formula and its code are independent of that level. -/
open Bounded (Code Env change openAt)
variable {k : Nat}

def MatrixHolds (i j : Nat) (c : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {F t : Obj X} {M : Room X} {D : Grid X},
    Laws E i j F t M D → ∀ {ρ : Fin k → Obj X},
    Env E i (Name i F) ρ →
    Represents E i j F M D (matrixAt i c F t ρ) (Bounded.val i j (Name i F) M D c ρ)

omit [Book] [WithTrees] in
theorem belowAtArg (i j : Nat) (F y : Obj X) (M : Room X) (D : Grid X)
    (p : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) (a : Obj Y) :
    Place.right (atChild i (Name i F) y (openAt i j (Name i F) M D p ρ) ∘ m) a =
    Bounded.val i j (Name i (F ∘ m)) (M.to m) (D ∘ m)
      p (SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m)) := by
  change Place.right (openAt i j (Name i F) M D p ρ ∘ m)
    (below i (Name i (F ∘ m)) (y ∘ m) a) = _
  rw [Bounded.shiftOpen,nameMove,Bounded.entry]

theorem branchTest [Deep i] {c : Code (k+1)} (p : MatrixHolds i j c)
    (s : Laws E i j F t M D) {ρ : Fin k → Obj X}
    (d : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Indexed E i j F M D (Ix i (Name i F) y)
      (Function.curry (matrixAt i c (next F) (next t) (onBranches i F y ρ)))
      (atChild i (Name i F) y (openAt i j (Name i F) M D c ρ)) := by
  refine ⟨size s.target.syntaxTy y₀,?_⟩
  intro Y L m a r a₀
  rw [branchBody,belowAtArg]
  exact p (s.pull r) ((d.pull r).more ((s.target.pull r).sub (y₀.pull r) a₀))

theorem matrixSound (i j : Nat) [Deep i] [Deep j] (c : Code k) : MatrixHolds i j c := by
  induction c with
  | mem x y =>
    intro X E F t M D s ρ d
    exact membership s (d x) (d y)
  | deny p a =>
    intro X E F t M D s ρ d
    exact (a s d).not s
  | meet p q a b =>
    intro X E F t M D s ρ d
    exact (a s d).and s (b s d)
  | seek y c a =>
    intro X E F t M D s ρ d
    exact (gatesRead s (size s.target.syntaxTy (d y)) (gates s.target.syntaxTy (d y))).some
      s (branchTest a s d (d y))

end

end Model
end Mahlo.VTree.Guard
end Annotated.Layered
