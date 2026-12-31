module

public import IIR.Sites.SmallTrees

@[expose] public section

set_option autoImplicit false

/-!
A width is a display, given by its type of labels and the type at each
label. It need not come from a larger universe. The fields are syntax,
so abstraction under a binder commutes with substitution by reduction.
-/
namespace Annotated.Layered.Unified.Width
open Annotated.Write hiding U
open Annotated.Layered.Script

structure Display where
  labels : Term
  fiber : Term → Term

abbrev Widths (X : Type) := X → Display
variable {X Y : Type}

def Marks (_ : Nat) (C : Widths X) : Obj X := fun x => (C x).labels
def Slots (_ : Nat) (C : Widths X) (I : Obj X) : Obj X := fun x => (C x).fiber (I x)

theorem pullSlots (i : Nat) (C : Widths X) (I : Obj X) (f : Y → X) :
    (Slots i C I) ∘ f = Slots i (C ∘ f) (I ∘ f) := rfl

variable [Book] {E : Base X} {L : Base Y} {i : Nat} {m : Y → X} {C : Widths X} {I : Obj X}

structure Presented (E : Base X) (i : Nat) (C : Widths X) : Prop where
  base : Form E (Marks i C) i
  fiber : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I : Obj Y},
    Arrow L E m → TermAt L I (Marks i C ∘ m) → Form L (Slots i (C ∘ m) I) i

theorem Presented.wk (h : Presented E i C) (r : Arrow L E m) :
    Presented L i (C ∘ m) :=
  ⟨h.base.wk r,fun a => h.fiber (r.comp a)⟩

theorem marksAt (c : Presented E i C) : Form E (Marks i C) i := c.base
theorem slotsAt (c : Presented E i C) (u : TermAt E I (Marks i C)) :
    Form E (Slots i C I) i := c.fiber (.refl _) u

end Annotated.Layered.Unified.Width

/-!
A common canopy at the actual level i. For data elimination its output may be at
any level having space for a data eliminator. For the
fold representation needs room only for the result type. In both
cases one may iterate into the current universe.
-/
namespace Annotated.Layered.Unified
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied equate)
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Script

/-- The same W interface is implemented by data elimination (small
ordinary trees) or by a last-level fold (large trees). Only the
admissible codomains of iteration depend on the implementation. -/
class Kit where
  recipes : Recipes
  dataElimination : Bool

attribute [instance_reducible, instance] Kit.recipes

class Output [Book] [k : Kit] (l : Nat) : Prop where
  available : Fits l
  spare : k.dataElimination = true → Deep l

variable [Book] {X : Type}

section
variable [Kit]

structure Rules (E : Base X) (i : Nat) (A B : Obj X) : Prop where
  tree : Form E (treeOf i A B) i
  cons : ∀ {a b}, TermAt E a A → TermAt E b (branch i A B a) →
    TermAt E (sup i A B a b) (treeOf i A B)
  heading : ∀ {x}, TermAt E x (treeOf i A B) → TermAt E (headAt i A B x) A
  familyBelow : ∀ {x}, TermAt E x (treeOf i A B) →
    TermAt E (lower i A B x) (branch i A B (headAt i A B x))
  headingBeta : ∀ {a b}, TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (headAt i A B (sup i A B a b)) a A
  lowerBeta : ∀ {a b}, TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (lower i A B (sup i A B a b)) b (branch i A B a)
  iterates : ∀ {l} [Output l] {V H}, Form E V l → Step E i A B V H →
    TermAt E (iterate i l A B V H) (line (treeOf i A B) V)
  iteratesBeta : ∀ {l} [Output l] {V H a b}, Form E V l → Step E i A B V H →
    TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (Script.call (treeOf i A B) V (iterate i l A B V H) (sup i A B a b))
      (applied H a b (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b)) V
  foldPath : ∀ {l} [Output l] {V H x}, Form E V l → Step E i A B V H →
    TermAt E x (treeOf i A B) →
    Able E (equate l V
      (Script.call (treeOf i A B) V (iterate i l A B V H) (rebuilt i A B x))
      (Script.call (treeOf i A B) V (iterate i l A B V H) x))
  induct : ∀ {l} [Output l] {P x}, Valid E i l A B P → TermAt E x (treeOf i A B) →
    Progressive E i A B P → Able E (atTree P x)

class Supported (i : Nat) : Prop where
  current : Output i
  realize : ∀ {X : Type} {E : Base X} {A B}, FamilyOf E i A B → Rules E i A B

instance sameLevel (i : Nat) [h : Supported i] : Output i := h.current

instance atWorld (i j : Nat) [p : Output i] [q : Output j] :
    Output (max i j) where
  available := by
    letI := p.available
    letI := q.available
    infer_instance
  spare e := by
    letI := p.spare e
    letI := q.spare e
    infer_instance

end

abbrev upper (r : Recipes) : Kit := ⟨r,false⟩

section
variable [r : Recipes]
local instance : Kit := upper r

theorem fitsOutput (l : Nat) [h : Fits l] : Output l := ⟨h,fun e => nomatch e⟩

instance higher (i : Nat) [Deep i] [WithTrees] : Supported (i+1) where
  current := fitsOutput _
  realize p := by
    let h := WithTrees.realize p
    refine ⟨h.tree, h.cons, h.heading, h.familyBelow, h.headingBeta, h.lowerBeta, ?_, ?_, ?_, ?_⟩
    all_goals
      intro l pay
      letI := pay.available
    · intro V H v s; exact h.iterates v s
    · intro V H a b v s x y; exact h.iteratesBeta v s x y
    · intro V H x v s y; exact h.foldPath v s y
    · intro P x k t d; exact h.induct k t d

end

abbrev native (r : Ground.Canopy.Recipes) : Kit :=
  ⟨⟨r.trees, r.build, r.read, r.branches, r.run⟩,true⟩

section
variable [r : Ground.Canopy.Recipes] [Ground.Canopy.WithTrees]
local instance : Kit := native r

omit [Ground.Canopy.WithTrees] in
theorem deepOutput (l : Nat) [h : Deep l] : Output l := ⟨inferInstance, fun _ => h⟩

instance groundTrees (i : Nat) [Deep i] : Supported i where
  current := deepOutput i
  realize p := by
    let h := Ground.Canopy.WithTrees.realize (i:=i)
      (show Ground.Canopy.FamilyOf _ i _ _ from ⟨p.base,p.fibers⟩)
    refine ⟨h.tree, h.cons, h.heading, h.familyBelow, h.headingBeta, h.lowerBeta, ?_, ?_, ?_, ?_⟩
    all_goals
      intro l pay
      letI := pay.spare rfl
    · intro V H v s; exact h.iterates v s
    · intro V H a b v s x y; exact h.iteratesBeta v s x y
    · intro V H x v s y; exact h.foldPath v s y
    · intro P x k t d; exact h.induct k t d

end
end Annotated.Layered.Unified
