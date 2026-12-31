module

public import IIR.Widths.Induction

@[expose] public section

set_option autoImplicit false

section
/-!
A W type as a two-field description. Its motive is interpreted at an
arbitrary universe level. Projecting the recursive field of the computed
hypotheses discards the information at the final unit field.
-/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {P : Obj X} {l : Nat}

namespace ObjectTrees

def requirement (i l : Nat) (W D P S x : Obj X) : Obj X :=
  fun q => (stub i).hypotheses l (W q) (D q) (S q) (P q) (star 0) (x q)

def extras (i l : Nat) (W D P A x : Obj X) :=
  let children := kids i W D A x
  let remaining := snd i (line A W) (rest i W D A) x
  let y := Script.call (line A (hold (unit 0))) (Signs i) (ending i A) (reads A W D children)
  requirement i l W D P y remaining

def projectAtField (i l : Nat) (W D P A x t : Obj X) : Obj X :=
  fun q => (times (max i l) (max i l) (expected l W A P (kids i W D A x) q)
    (extras i l W D P A x q)).fst (t q)

def trace (i l : Nat) (A B P x : Obj X) :=
  requirement i l (treeOf i A B) (decoding i A B) P (roots i A B) x

def projected (i l : Nat) (A B P a b t : Obj X) :=
  projectAtField i l (treeOf i A B) (decoding i A B) P (see i A B a) (cover i A B a b) t

def adapt (i l : Nat) (A B P f a b : Obj X) :=
  funOf (trace i l A B P (make i A B a b)) (goal i l A B P a b)
    (callNode i l (next A) (next B) (next P) (next f) (next a) (next b)
      (projected i l (next A) (next B) (next P) (next a) (next b) Prod.snd))

def process (i l : Nat) (A B P x : Obj X) :=
  line (trace i l A B P x) (see l (treeOf i A B) P (roll i A B x))

def need (i l : Nat) (A B P : Obj X) :=
  process i l (next A) (next B) (next P) Prod.snd
def adapted (i l : Nat) (A B P f : Obj X) :=
  adapt i l (again A) (again B) (again P) (again f) (next Prod.snd) Prod.snd
def worker (i l : Nat) (A B P f : Obj X) :=
  abs (cargo i A B) (need i l A B P) (reduced i A B (adapted i l A B P f))

def induct (i l : Nat) (A B P f : Obj X) : Obj X :=
  fun q => (stub i).elim l (roots i A B q) (P q) (worker i l A B P f q)

def atTree (i l : Nat) (A B P g x : Obj X) :=
  act (treeOf i A B) (see l (next (treeOf i A B)) (next P) Prod.snd) g x

def subtree (i l : Nat) (A B P g a b : Obj X) :=
  moves l (treeOf i A B) (see i A B a) P g b

end ObjectTrees
end Annotated.Layered.Mahlo

namespace Annotated.Layered
open Annotated.Write hiding U
open Annotated.Layered.Script Annotated.Layered.Mahlo Annotated.Layered.Mahlo.ObjectTrees

/-- The two derived laws needed by the set interpretation. Both concern
the actual elimination term, fixed independently of their proofs. -/
class WithW [Book] : Prop extends WithConstructors where
  expand {X : Type} {E : Base X} {i l : Nat} [Deep i] [Deep l] {A B P f : Obj X} :
    Study E i l A B P → TermAt E f (rule i l A B P) →
    TermAt E (induct i l A B P f) (sectionOf l (treeOf i A B) P)
  redex {X : Type} {E : Base X} {i l : Nat} [Deep i] [Deep l] {A B P f a b : Obj X} :
    Study E i l A B P → TermAt E f (rule i l A B P) →
    TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (atTree i l A B P (induct i l A B P f) (sup i A B a b))
      (callNode i l A B P f a b (subtree i l A B P (induct i l A B P f) a b))
      (goal i l A B P a b)

end Annotated.Layered

end

namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] [WithW] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}
namespace ObjectTrees
variable {P Q V F O : Obj X} {l : Nat} {H : Handler X}
variable [Deep i] [Deep l]

theorem subTerms (p : Study E i l A B P)
    (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
    (r : TermAt E g (sectionOf l (treeOf i A B) P)) :
    TermAt E (subtree i l A B P g a b) (expect i l A B a b P) := by
  let h := p.field a₀
  let k := p.tree.wk h.drop
  let y := use (h.wk h.drop) k (b₀.pull h.drop) h.var
  have m := (p.motive.pull h.drop)
  exact lambda h (mapType k m y)
    (applyTerm k (mapType (k.wk k.drop) (m.pull k.drop) k.var) (r.pull h.drop) y)

namespace Study
variable (p : Study E i l A B P)
include p

theorem apply (q : TermAt E f (rule i l A B P)) (u₀ : TermAt E x (treeOf i A B)) :
    TermAt E (atTree i l A B P (induct i l A B P f) x) (see l (treeOf i A B) P x) :=
  let h := p.tree
  applyTerm h (mapType (h.wk h.drop) (p.motive.pull h.drop) h.var) (WithW.expand p q) u₀

end Study
def calculate (i l : Nat) (A B P : Obj X) (H : Handler X) :=
  induct i l A B P (layer₃ i l A B P H)

namespace Study
variable (p : Study E i l A B P) (c : Action E i l A B P H)
include p c
theorem eval (x₀ : TermAt E x (treeOf i A B)) :
    TermAt E (atTree i l A B P (calculate i l A B P H) x) (see l (treeOf i A B) P x) :=
  p.apply (p.methodThree c) x₀

theorem reduce (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (atTree i l A B P (calculate i l A B P H) (sup i A B a b))
      (applied H a b (subtree i l A B P (calculate i l A B P H) a b)) (goal i l A B P a b) :=
  (WithW.redex p (p.methodThree c) a₀ b₀).thenEq (p.betaOne c a₀ b₀
    (subTerms p a₀ b₀ (WithW.expand p (p.methodThree c))))
end Study

end ObjectTrees
end Annotated.Layered.Mahlo

/-! Prove the induction step at a generic variable so that object-level W-induction
covers open children too. Omitting the induction hypotheses still gives dependent
analysis by constructors. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] [WithW] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace ObjectTrees

namespace Study
variable (p : Study E i l A B P)
include p

theorem stepOf [Layered.Fits l] [Deep i] (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y},
      Arrow L E m → TermAt L a (A ∘ m) → TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
      Able L (expect i l (A ∘ m) (B ∘ m) a b (P ∘ m)) →
      Able L (goal i l (A ∘ m) (B ∘ m) (P ∘ m) a b)) :
    Able E (rule i l A B P) := by
  let t₀ := p.pull p.base.drop
  let r := p.base.drop.comp p.second.drop
  let q := p.pull r
  let a₀ := p.base.var.pull p.second.drop
  let b₀ := p.second.var
  let t' := q.antecedent a₀ b₀
  refine Able.all p.base (t₀.localType p.base.var)
    (Able.all p.second (q.inst a₀ b₀) (Able.abstract t' (q.consequence a₀ b₀) ?_))
  exact h (r.comp t'.drop) (a₀.pull t'.drop) (b₀.pull t'.drop) ⟨_,t'.var⟩

theorem prove [Deep l] [Deep i] (x₀ : TermAt E x (treeOf i A B))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
      TermAt L a (A ∘ m) → TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
      Able L (expect i l (A ∘ m) (B ∘ m) a b (P ∘ m)) →
      Able L (goal i l (A ∘ m) (B ∘ m) (P ∘ m) a b)) :
    Able E (see l (treeOf i A B) P x) := by
  obtain ⟨_,w⟩ := p.stepOf h
  exact ⟨_,p.apply w x₀⟩

theorem specialize [Layered.Fits l] [Deep i] (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
    (g₀ : Able E (expect i l A B a b P)) (z₀ : TermAt E z (see i A B a)) :
    Able E (see l (treeOf i A B) P (Script.call (see i A B a) (treeOf i A B) b z)) := by
  let r := p.field a₀
  let q := use (r.wk r.drop) (p.tree.wk r.drop) (b₀.pull r.drop) r.var
  exact Able.atPoint r (mapType (p.tree.wk r.drop) (p.motive.pull r.drop) q) g₀ z₀
end Study

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p
variable {D₀ : Family X}

theorem byConstructors [Deep l] [Deep i] (d₀ : Form p.tree.bind D₀ l) (x₀ : TermAt E x (treeOf i A B))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
      TermAt L a (A ∘ m) → TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
      Able L (fill (relabel D₀ m) (sup i (A ∘ m) (B ∘ m) a b))) :
    Able E (fill D₀ x) := by
  let q : Study E i l A B (funOf (treeOf i A B) (hold (U l)) D₀) := ⟨p,chooseType p.tree d₀⟩
  refine Able.byEq (q.prove x₀ ?_) (letType p.tree d₀ x₀)
  intro Y L m a b r a₀ b₀ _
  exact (h r a₀ b₀).byEq (letType (p.tree.wk r)
    (d₀.wk (r.pair p.tree)) ((p.pull r).cons a₀ b₀)).rev
end FamilyOf

end ObjectTrees

end Annotated.Layered.Mahlo

/-! One W-elimination extracts the entire constructor argument. Computation at a node
is judgemental, while reconstruction of an arbitrary tree uses internal identity. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] [WithW] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace ObjectTrees

def assembly (i : Nat) (A B : Obj X) : Handler X :=
  fun q a b _ => make i A B (hold a) (hold b) q
def separate (i : Nat) (A B x : Obj X) :=
  atTree i i A B (simple (treeOf i A B) i (cargo i A B)) (calculate i i A B (simple (treeOf i A B) i (cargo i A B)) (assembly i A B)) x
def headAt (i : Nat) (A B x : Obj X) := top i A B (separate i A B x)
def lower (i : Nat) (A B x : Obj X) := down i A B (separate i A B x)
def rebuilt (i : Nat) (A B x : Obj X) :=
  sup i A B (headAt i A B x) (lower i A B x)
def equate (i : Nat) (W t v : Obj X) : Obj X :=
  fun x => ident i (W x) (t x) (v x)

omit [WithW] in
theorem byRefl [Layered.Fits i] (h : Form E A i) (a₀ : TermAt E a A) (b₀ : TermAt E b A)
    (e₀ : EqAt E a b A) : Able E (equate i A a b) := by
  let u' := idForm (h.wk h.drop) (a₀.pull h.drop) h.var
  exact ⟨_,(Script.reflexive h a₀).conv (sameFill h u' a₀ b₀ e₀)⟩

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p

theorem splitting [Deep i] : Study E i i A B (simple (treeOf i A B) i (cargo i A B)) :=
  ⟨p,constant p.tree p.incoming⟩

theorem assemble [Deep i] : Action E i i A B (simple (treeOf i A B) i (cargo i A B)) (assembly i A B) := by
  intro Y L m a b t r a₀ b₀ _
  let q := p.pull r
  exact (q.packed a₀ b₀).conv (constBeta q.tree (q.cons a₀ b₀) q.incoming).rev

theorem projection [Deep i] (x₀ : TermAt E x (treeOf i A B)) :
    TermAt E (separate i A B x) (cargo i A B) :=
  (p.splitting.eval p.assemble x₀).conv (constBeta p.tree x₀ p.incoming)

theorem projectionBeta [Deep i] (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (separate i A B (sup i A B a b)) (make i A B a b) (cargo i A B) :=
  (p.splitting.reduce p.assemble a₀ b₀).conv (constBeta p.tree (p.cons a₀ b₀) p.incoming)

theorem heading [Deep i] (x₀ : TermAt E x (treeOf i A B)) : TermAt E (headAt i A B x) A :=
  p.root (p.projection x₀)
theorem familyBelow [Deep i] (x₀ : TermAt E x (treeOf i A B)) :
    TermAt E (lower i A B x) (branch i A B (headAt i A B x)) :=
  p.below (p.projection x₀)
theorem reconstruction [Deep i] (x₀ : TermAt E x (treeOf i A B)) :
    TermAt E (rebuilt i A B x) (treeOf i A B) :=
  p.cons (p.heading x₀) (p.familyBelow x₀)

theorem restoreBeta [Deep i] (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (rebuilt i A B (sup i A B a b)) (sup i A B a b) (treeOf i A B) := by
  let c := p.incoming
  let v₀ := p.projection (p.cons a₀ b₀)
  let z₀ := p.packed (p.root v₀) (p.below v₀)
  exact sameBody c (p.tree.wk c.drop) ((p.pull c.drop).raw c.var)
    z₀ (p.packed a₀ b₀) ((p.back v₀).thenEq (p.projectionBeta a₀ b₀))

theorem restore [Deep i] (x₀ : TermAt E x (treeOf i A B)) :
    Able E (equate i (treeOf i A B) (rebuilt i A B x) x) := by
  let n := p.tree
  let query : Family X := fun q => equate i (treeOf i A B) (rebuilt i A B (hold q.2)) (hold q.2) q.1
  let d : Form n.bind query i :=
    idForm (n.wk n.drop) ((p.pull n.drop).reconstruction n.var) n.var
  refine p.byConstructors d x₀ ?_
  intro Y L m a b r a₀ b₀
  let q := p.pull r
  let h := q.cons a₀ b₀
  exact byRefl q.tree (q.reconstruction h) h (q.restoreBeta a₀ b₀)
end FamilyOf

end ObjectTrees

end Annotated.Layered.Mahlo

/-! The W-projections compute judgementally at the given arguments. The type of the
second projection depends on the first. Simultaneous substitution transports that
dependency without treating propositional identity as conversion. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] [WithW] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace ObjectTrees

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p

theorem moveTop [Deep i] (u₀ : TermAt E u (cargo i A B)) (v₀ : TermAt E v (cargo i A B))
    (c₀ : EqAt E u v (cargo i A B)) :
    EqAt E (top i A B u) (top i A B v) A := by
  let r := p.incoming
  exact sameBody r (p.base.wk r.drop) ((p.pull r.drop).root r.var) u₀ v₀ c₀

theorem moveDown [Deep i] (u₀ : TermAt E u (cargo i A B)) (v₀ : TermAt E v (cargo i A B))
    (c₀ : EqAt E u v (cargo i A B)) :
    EqAt E (down i A B u) (down i A B v) (branch i A B (top i A B u)) := by
  let r := p.incoming
  let k := p.pull r.drop
  exact sameBody r (k.domain (k.root r.var)) (k.below r.var) u₀ v₀ c₀

section
variable (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
include a₀ b₀
local notation "M" => make i A B a b
local notation "Tree" => sup i A B a b

theorem headingBeta [Deep i] : EqAt E (headAt i A B Tree) a A :=
  (p.moveTop (p.projection (p.cons a₀ b₀)) (p.packed a₀ b₀)
    (p.projectionBeta a₀ b₀)).thenEq (p.pair.beta₁ a₀ (p.packAt a₀ b₀))

theorem unpackChild [Deep i] : EqAt E (down i A B M) b (branch i A B a) := by
  let c := p.pair
  let y := p.packed a₀ b₀
  let s := (reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more p.base a₀
    (p.root y) (c.beta₁ a₀ (p.packAt a₀ b₀)).rev
  let t' := s.more c.tail (p.packAt a₀ b₀) (c.right y)
    (c.beta₂ a₀ (p.packAt a₀ b₀)).rev
  let q := p.pull (p.base.drop.comp c.tail.drop)
  let r := p.base.var.pull c.tail.drop
  let e' := slotEq q.decoder q.base q.fibers r
  let j' := fieldPair q.decoder (q.field r)
  let z₀ := t'.onValue (q.domain r) (j'.left (c.tail.var.conv e'))
  exact z₀.rev.thenEq ((fieldPair p.decoder (p.field a₀)).beta₁ b₀
    (nilAt p.decoder (p.field a₀) b₀))

theorem lowerBeta [Deep i] :
    EqAt E (lower i A B Tree) b (branch i A B a) := by
  let q := p.moveDown (p.projection (p.cons a₀ b₀)) (p.packed a₀ b₀)
    (p.projectionBeta a₀ b₀)
  let d₀ := sameFill p.base p.second (p.heading (p.cons a₀ b₀)) a₀ (p.headingBeta a₀ b₀)
  exact (q.conv d₀).thenEq (p.unpackChild a₀ b₀)
end
end FamilyOf

end ObjectTrees

end Annotated.Layered.Mahlo
