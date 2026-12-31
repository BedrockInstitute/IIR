module

public import IIR.Sites.Computation

@[expose] public section

set_option autoImplicit false

section
/-! W adds no declaration or equation to the displayed table. -/
set_option maxHeartbeats 1100000
namespace Annotated.Layered

instance checkedW [Book] [WithComputation] : WithW where
  toWithConstructors := inferInstance
  expand h := h.elim
  redex h := h.compute

end Annotated.Layered

end

section
/-! Names form a W-type with labels consisting of a small index type I and guards I →
F. The public index for children is I. Internally a unit coordinate lifts it one
level. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
theorem Canopy.FamilyOf.second [Deep i] [WithTrees] (p : Canopy.FamilyOf E (i+1) A B) :
    Form p.base.bind (Canopy.branch (i+1) (next A) (next B) Prod.snd) (i+1) :=
  (p.pull p.base.drop).domain p.base.var

namespace VTree

def details (F : Obj X) : Family X := line Prod.snd (next F)
def label (i : Nat) (F : Obj X) := sumOf (i+1) (hold (U i)) (abs (hold (U i)) (hold (U (i+1))) (details F))
def classOf (i : Nat) (F a : Obj X) := ObjectTrees.fst (i+1) (hold (U i)) (details F) a
def guardAt (i : Nat) (F a : Obj X) := ObjectTrees.snd (i+1) (hold (U i)) (details F) a
def tag (i : Nat) (F I f : Obj X) := ObjectTrees.link (i+1) (hold (U i)) (details F) I f
def span (i : Nat) (F : Obj X) := abs (label i F) (hold (U (i+1))) (pad i (i+1) (classOf i (next F) Prod.snd))
def Name (i : Nat) (F : Obj X) := Canopy.treeOf (i+1) (label i F) (span i F)

def raw (i : Nat) (F a b : Obj X) :=
  Canopy.sup (i+1) (label i F) (span i F) a b
def root (i : Nat) (F x : Obj X) := Canopy.headAt (i+1) (label i F) (span i F) x
def tail (i : Nat) (F x : Obj X) := Canopy.lower (i+1) (label i F) (span i F) x

def Ix (i : Nat) (F x : Obj X) := classOf i F (root i F x)
def gate (i : Nat) (F x : Obj X) := guardAt i F (root i F x)
def child (i : Nat) (F x : Obj X) := restrict i (i+1) (Ix i F x) (Name i F) (tail i F x)
def node (i : Nat) (F I f g : Obj X) := raw i F (tag i F I f) (spread i (i+1) I (Name i F) g)
def rejoin (i : Nat) (F x : Obj X) := node i F (Ix i F x) (gate i F x) (child i F x)

variable {I : Obj X}

omit [Recipes] in
theorem tags [Deep i] (h : Form E F (i+1)) :
    ObjectTrees.Pairing E (i+1) (label i F) (hold (U i)) (details F) := by
  let u₀ := univ E i
  let b₀ := (funSpace u₀.var (h.wk u₀.drop)).level
    (Nat.max_eq_right (Nat.le_succ i))
  let h₀ := (sumForm u₀ (chooseType u₀ b₀)).level (Nat.max_self _)
  exact ⟨h₀,u₀,b₀,h₀.same⟩

omit [Recipes] in
theorem arity [Deep i] (h : Form E F (i+1)) (t₀ : TermAt E a (label i F)) :
    Form E (classOf i F a) i := (tags h).left t₀
omit [Recipes] in
theorem gateAt [Deep i] (h : Form E F (i+1)) (t₀ : TermAt E a (label i F)) :
    TermAt E (guardAt i F a) (line (classOf i F a) F) :=
  (tags h).right t₀

omit [Recipes] in
theorem spine [Deep i] (h : Form E F (i+1)) :
    Canopy.FamilyOf E (i+1) (label i F) (span i F) := by
  let q := (tags h).total
  exact ⟨q,chooseType q ((timesForm (arity (h.wk q.drop) q.var) (one _ (i+1))).level
    (Nat.max_eq_right (Nat.le_succ i)))⟩

omit [Recipes] in
theorem spanBeta [Deep i] (h : Form E F (i+1)) (t₀ : TermAt E a (label i F)) :
    Same E (see (i+1) (label i F) (span i F) a) (pad i (i+1) (classOf i F a)) (i+1) := by
  let q := (tags h).total
  exact letType q ((timesForm (arity (h.wk q.drop) q.var) (one _ (i+1))).level
    (Nat.max_eq_right (Nat.le_succ i))) t₀

variable [WithTrees]

theorem names [Deep i] (h : Form E F (i+1)) : Form E (Name i F) (i+1) := (spine h).tree

theorem size [Deep i] (h : Form E F (i+1)) (s : TermAt E x (Name i F)) :
    Form E (Ix i F x) i :=
  arity h ((spine h).heading s)

theorem gates [Deep i] (h : Form E F (i+1)) (s : TermAt E x (Name i F)) :
    TermAt E (gate i F x) (line (Ix i F x) F) :=
  gateAt h ((spine h).heading s)

theorem tailAt [Deep i] (h : Form E F (i+1)) (s : TermAt E x (Name i F)) :
    TermAt E (tail i F x) (line (pad i (i+1) (Ix i F x)) (Name i F)) :=
  ((spine h).familyBelow s).conv
    (funEq ((spine h).field ((spine h).heading s))
      (spanBeta h ((spine h).heading s)) (names h).same)

theorem children [Deep i] (h : Form E F (i+1)) (s : TermAt E x (Name i F)) :
    TermAt E (child i F x) (line (Ix i F x) (Name i F)) :=
  restrictAt (size h s) (names h) (tailAt h s)

end VTree

end Annotated.Layered.Mahlo

/-! Form a name from a small family and recover the indices, guards and children at
arbitrary variable inputs. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

theorem branchType [Deep i] (h : Form E F (i+1)) (t₀ : TermAt E a (label i F)) :
    Same E (Canopy.branch (i+1) (label i F) (span i F) a)
      (line (pad i (i+1) (classOf i F a)) (Name i F)) (i+1) := by
  have z₀ := funEq ((spine h).field t₀) (spanBeta h t₀) (names h).same
  rw [Nat.max_self] at z₀
  exact z₀

theorem changeArity [Deep i] (h : Form E F (i+1)) (u₀ : Form E A i) (v₀ : Form E B i)
    (e₀ : Same E A B i) :
    Same E (line (pad i (i+1) A) (Name i F))
      (line (pad i (i+1) B) (Name i F)) (i+1) := by
  let z := univ E i
  let p := (timesForm z.var (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ i))
  exact sameFill z ((funSpace p ((names h).wk z.drop)).level (Nat.max_self _)) u₀ v₀ e₀

section
variable (h : Form E F (i+1)) (k : Form E I i) (s : TermAt E f (line I F))
variable (v₀ : TermAt E g (line I (Name i F)))
include h k s

omit [Recipes] [WithTrees] in
theorem tagAt [Deep i] : TermAt E (tag i F I f) (label i F) := (tags h).join k s

omit [Recipes] [WithTrees] in
theorem tagBeta [Deep i] : Same E (classOf i F (tag i F I f)) I i := (tags h).beta₁ k s

omit [Recipes] [WithTrees] in
theorem tagGuard [Deep i] : EqAt E (guardAt i F (tag i F I f)) f (line I F) := (tags h).beta₂ k s

include v₀

theorem lifted [Deep i] :
    TermAt E (spread i (i+1) I (Name i F) g)
      (Canopy.branch (i+1) (label i F) (span i F) (tag i F I f)) := by
  let c := tagAt h k s
  let z₀ := (branchType h c).thenEq (changeArity h (arity h c) k (tagBeta h k s))
  exact (spreadAt k (names h) v₀).conv z₀.rev

theorem make [Deep i] : TermAt E (node i F I f g) (Name i F) :=
  (spine h).cons (tagAt h k s) (lifted h k s v₀)

theorem rootBeta [Deep i] : EqAt E (root i F (node i F I f g)) (tag i F I f) (label i F) :=
  (spine h).headingBeta (tagAt h k s) (lifted h k s v₀)

theorem sizeBeta [Deep i] : Same E (Ix i F (node i F I f g)) I i := by
  let p := (tags h).total
  let b₀ := (spine h).heading (make h k s v₀)
  exact (sameFill p (arity (h.wk p.drop) p.var) b₀ (tagAt h k s)
    (rootBeta h k s v₀)).thenEq (tagBeta h k s)

theorem gatesBeta [Deep i] : EqAt E (gate i F (node i F I f g)) f (line I F) := by
  let p := (tags h).total
  let b₀ := (spine h).heading (make h k s v₀)
  let q := h.wk p.drop
  let f' := funSpace (arity q p.var) q
  let t' := sameBody p f' (gateAt q p.var) b₀ (tagAt h k s) (rootBeta h k s v₀)
  let u' := funEq (size h (make h k s v₀)) (sizeBeta h k s v₀) h.same
  exact (t'.conv u').thenEq (tagGuard h k s)

theorem tailBeta [Deep i] :
    EqAt E (tail i F (node i F I f g)) (spread i (i+1) I (Name i F) g)
      (line (pad i (i+1) I) (Name i F)) := by
  let c := tagAt h k s
  let z₀ := (branchType h c).thenEq (changeArity h (arity h c) k (tagBeta h k s))
  exact ((spine h).lowerBeta c (lifted h k s v₀)).conv z₀

theorem childBeta [Deep i] : EqAt E (child i F (node i F I f g)) g (line I (Name i F)) := by
  let q := univ E i
  let u' := size h (make h k s v₀)
  let v' := sizeBeta h k s v₀
  let j₀ := (ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more q k u' v'.rev
  let d₀ := funSpace (timesForm q.var (one _ (i+1))) ((names h).wk q.drop)
  let c := j₀.more d₀ (spreadAt k (names h) v₀) (tailAt h (make h k s v₀))
    (tailBeta h k s v₀).rev
  let z := q.drop.comp d₀.drop
  let r := restrictAt (q.var.pull d₀.drop) ((names h).wk z) d₀.var
  let u := c.onValue (funSpace (q.var.pull d₀.drop) ((names h).wk z)) r
  exact u.rev.thenEq (downUp k (names h) v₀)
end

end VTree

end Annotated.Layered.Mahlo

/-! Rewrite each W-constructor as a node carrying a small index. Reconstruction of an
arbitrary name uses internal identity and requires no judgemental η for W. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

variable (h : Form E F (i+1))
include h

theorem regroup [Deep i] (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Canopy.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (node i F (classOf i F a) (guardAt i F a)
      (restrict i (i+1) (classOf i F a) (Name i F) b)) (raw i F a b) (Name i F) := by
  let t := arity h a₀
  let e := gateAt h a₀
  let s := spine h
  let p := b₀.conv (branchType h a₀)
  let k := restrictAt t (names h) p
  let z := (ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more s.base a₀ (tagAt h t e)
    ((tags h).restore a₀).rev
  let w := z.more s.second b₀ (lifted h t e k)
    ((upDown t (names h) p).rev.conv (branchType h a₀).rev)
  let q := s.second.drop
  let r := s.base.drop.comp q
  exact (w.onValue (s.tree.wk r)
    ((s.pull r).cons (s.base.var.pull q) s.second.var)).rev

theorem rebuiltAt [Deep i] (u₀ : TermAt E x (Name i F)) :
    TermAt E (rejoin i F x) (Name i F) :=
  make h (size h u₀) (gates h u₀) (children h u₀)

theorem unwrapped [Deep i] (u₀ : TermAt E x (Name i F)) :
    EqAt E (rejoin i F x) (Canopy.rebuilt (i+1) (label i F) (span i F) x) (Name i F) :=
  regroup h ((spine h).heading u₀) ((spine h).familyBelow u₀)

end VTree
end Annotated.Layered.Mahlo

end

section
/-! Induct on names using their small branch indices. The hypothesis accepts new
indices after any change of base. Derive the conclusion by object-level Π and
induction. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

abbrev Predicate (X : Type) := X → Word → Word
def onName (D : Predicate X) (x : Obj X) := Place.atW D x
def template (D : Predicate X) : Family X := fun q => D q.1 q.2

def Valid (E : Base X) (i l : Nat) (F : Obj X) (D : Predicate X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃x : Obj Y⦄,
    Arrow L E m → TermAt L x (Name i (F ∘ m)) → Form L (onName (D ∘ m) x) l

def Hypotheses (E : Base X) (i : Nat) (F : Obj X) (D : Predicate X) (I f : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃u : Obj Y⦄,
    Arrow L E m → TermAt L u (I ∘ m) → Able L (onName (D ∘ m) (call (I ∘ m) (Name i (F ∘ m)) (f ∘ m) u))

variable {J : Predicate X}

omit [WithTrees] in
theorem Valid.pull (p : Valid E i l F J) (r : Arrow L E m) :
    Valid L i l (F ∘ m) (J ∘ m) := by
  intro Z K n u e
  exact p (r.comp e)

variable (h : Form E F (i+1)) (p : Valid E i l F J)
include h p

theorem Valid.atGeneric [Deep i] : Form (names h).bind (template J) l :=
  p (names h).drop (names h).var

theorem Valid.compare [Deep i] (a₀ : TermAt E a (Name i F)) (b₀ : TermAt E b (Name i F))
    (c : EqAt E a b (Name i F)) :
    Same E (onName J a) (onName J b) l := sameFill (names h) (p.atGeneric h) a₀ b₀ c

/-- Induction over the actual tree. Replacing the argument by its reconstruction
    would require an identity which is unavailable at the highest universe. -/
theorem onActual [Deep i] [Layered.Fits l] (x₀ : TermAt E x (Name i F))
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) →
      Hypotheses L i (F ∘ m) (J ∘ m) (Ix i (F ∘ m) y) (child i (F ∘ m) y) →
      Able L (onName (J ∘ m) y)) : Able E (onName J x) := by
  refine (WithTrees.realize (spine h)).induct (l := l) (P := J) p x₀ ?_
  intro Y L m y r a ih
  refine step r a ?_
  intro Z K n u w v
  let j₀ := h.wk (r.comp w)
  let d := (spine j₀).heading (a.pull w)
  let b := (spine j₀).familyBelow (a.pull w)
  let t := (Place.Registry.plus (j := i+1) (arity j₀ d) v).conv (spanBeta j₀ d).rev
  let f := b.conv (branchType j₀ d)
  let e := restrictBeta (arity j₀ d) (names j₀) f v
  let eq := arrowAlong (spanBeta j₀ d) (names j₀).same b.same t.same
  let q := eq.thenEq e.rev
  exact (ih w t).byEq ((p.pull (r.comp w)).compare j₀ q.first q.second q)

end VTree

end Annotated.Layered.Mahlo

/-! One level higher, package the whole old name domain as a name with a constantly
true guard. This assumes a map from old to new names, without yet requiring semantic
preservation. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

def pack (i : Nat) (F v I f : Obj X) := node i F I (funOf I F (next v)) f

variable (h : Form E F (i+1))
include h
theorem Pack [Deep i] (s : TermAt E v F) (k : Form E I i) (p : TermAt E f (line I (Name i F))) :
    TermAt E (pack i F v I f) (Name i F) :=
  make h k (funLam k h (s.pull k.drop)) p

end VTree

end Annotated.Layered.Mahlo

end

/-! For elimination into a fixed type, ordinary function types suffice for both the
recursive hypotheses and the results. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] [WithW] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}
variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace ObjectTrees

def chain (A B V f g : Obj X) : Obj X :=
  funOf A V (Script.call (next B) (next V) (next f)
    (Script.call (next A) (next B) (next g) Prod.snd))

omit [WithW] in
theorem stableMap [Layered.Fits l] (w : Form E W i) (v₀ : Form E V l)
    (r : TermAt E f (sectionOf l W (simple W l V))) (s : TermAt E x W) :
    EqAt E (act W (see l (next W) (next (simple W l V)) Prod.snd) f x)
      (Script.call W V f x) (see l W (simple W l V) x) :=
  applyAlong w.same (constBeta (w.wk w.drop) w.var (v₀.wk w.drop)) r.same s.same

omit [WithW] in
theorem stableFamily [Layered.Fits l] (w : Form E W i) (v₀ : Form E V l) (d₀ : Form E D i)
    (r : TermAt E f (sectionOf l W (simple W l V))) (s : TermAt E b (line D W)) :
    EqAt E (moves l W D (simple W l V) f b) (chain D W V f b) (line D V) := by
  let u := d₀.drop
  let z := use (d₀.wk u) (w.wk u) (s.pull u) d₀.var
  let e := constBeta (w.wk u) z (v₀.wk u)
  let j := stableMap (w.wk u) (v₀.wk u) (r.pull u) z
  exact (lambdaAlong d₀.same e j).conv (piEq d₀ d₀.same e)

def iterate (i l : Nat) (A B V : Obj X) (H : Handler X) :=
  calculate i l A B (simple (treeOf i A B) l V) H

def Step (E : Base X) (i : Nat) (A B V : Obj X) (H : Handler X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b t : Obj Y⦄,
    Arrow L E m → TermAt L a (A ∘ m) →
    TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
    TermAt L t (line (see i (A ∘ m) (B ∘ m) a) (V ∘ m)) →
    TermAt L (applied (H ∘ m) a b t) (V ∘ m)

namespace FamilyOf
variable {H : Handler X} (p : FamilyOf E i A B) (v₀ : Form E V l)
include p v₀

theorem simpleStudy [Deep i] [Layered.Fits l] : Study E i l A B (simple (treeOf i A B) l V) := ⟨p, constant p.tree v₀⟩

theorem simpleNeed [Layered.Fits l] [Deep i] (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    Same E (expect i l A B a b (simple (treeOf i A B) l V)) (line (see i A B a) V) (max i l) := by
  let h := p.field a₀
  let q := use (h.wk h.drop) (p.tree.wk h.drop) (b₀.pull h.drop) h.var
  exact piEq h h.same (constBeta (p.tree.wk h.drop) q (v₀.wk h.drop))

variable (c : Step E i A B V H)
include c

theorem runStep [Deep i] [Layered.Fits l] : Action E i l A B (simple (treeOf i A B) l V) H := by
  intro Y L m a b t r a₀ b₀ t₀
  let q := p.pull r
  let k := v₀.wk r
  exact (c r a₀ b₀ (t₀.conv (q.simpleNeed k a₀ b₀))).conv
    (constBeta q.tree (q.cons a₀ b₀) k).rev

theorem iterates [Deep l] [Deep i] :
    TermAt E (iterate i l A B V H) (line (treeOf i A B) V) := by
  let q := p.simpleStudy v₀
  let h := p.tree
  let e := piEq h h.same (constBeta (h.wk h.drop) h.var (v₀.wk h.drop))
  exact (WithW.expand q (q.methodThree (p.runStep v₀ c))).conv e

theorem iteratesBeta [Deep l] [Deep i] (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (Script.call (treeOf i A B) V (iterate i l A B V H) (sup i A B a b))
      (applied H a b (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b)) V := by
  let q := p.simpleStudy v₀
  let r := WithW.expand q (q.methodThree (p.runStep v₀ c))
  let w := p.tree
  let n := p.cons a₀ b₀
  let g := stableMap w v₀ r n
  let e := stableFamily w v₀ (p.field a₀) r b₀
  let j := funSpace (p.field a₀) v₀
  let z := c j.drop (a₀.pull j.drop) (b₀.pull j.drop) j.var
  let t := g.rev.thenEq (q.reduce (p.runStep v₀ c) a₀ b₀)
  exact (t.conv (constBeta w n v₀)).thenEq
    (sameBody j (v₀.wk j.drop) z e.first e.second e)
end FamilyOf

end ObjectTrees
end Annotated.Layered.Mahlo

/-! Small trees. The induction motive and the iteration's value type
    both need a label below the final universe. -/
namespace Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo (family next)
open Annotated.Layered.Mahlo.ObjectTrees (Handler applied equate)
open Annotated.Write hiding U
open Annotated.Layered.Script

class Recipes where
  trees : Nat → Term → Term → Term
  build : Nat → Term → Term → Term → Term → Term
  read : Nat → Term → Term → Term → Term
  branches : Nat → Term → Term → Term → Term
  run : Nat → Nat → Term → Term → Term → (Term → Term → Term → Term) → Term

variable {X Y : Type} {i l : Nat}

def chain (A B V f g : Obj X) : Obj X :=
  funOf A V (Script.call (next B) (next V) (next f)
    (Script.call (next A) (next B) (next g) Prod.snd))

variable [Recipes]

def treeOf (i : Nat) (A B : Obj X) : Obj X := fun q => Recipes.trees i (A q) (B q)
def branch (i : Nat) (A B a : Obj X) := line (see i A B a) (treeOf i A B)
def sup (i : Nat) (A B a b : Obj X) : Obj X :=
  fun q => Recipes.build i (A q) (B q) (a q) (b q)
def headAt (i : Nat) (A B x : Obj X) : Obj X :=
  fun q => Recipes.read i (A q) (B q) (x q)
def lower (i : Nat) (A B x : Obj X) : Obj X :=
  fun q => Recipes.branches i (A q) (B q) (x q)
def rebuilt (i : Nat) (A B x : Obj X) :=
  sup i A B (headAt i A B x) (lower i A B x)
def iterate (i l : Nat) (A B V : Obj X) (H : Handler X) : Obj X :=
  fun q => Recipes.run i l (A q) (B q) (V q) (H q)

variable [Book] {E : Base X} {L : Base Y} {m : Y → X}
variable {A B x a b V : Obj X} {H : Handler X}

structure FamilyOf (E : Base X) (i : Nat) (A B : Obj X) : Prop where
  base : Form E A i
  fibers : TermAt E B (family i A)

def Step (E : Base X) (i : Nat) (A B V : Obj X) (H : Handler X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b t : Obj Y⦄,
    Arrow L E m → TermAt L a (A ∘ m) →
    TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
    TermAt L t (line (see i (A ∘ m) (B ∘ m) a) (V ∘ m)) →
    TermAt L (applied (H ∘ m) a b t) (V ∘ m)

abbrev Pred (X : Type) := X → Term → Term

def atTree (P : Pred X) (x : Obj X) : Obj X := fun q => P q (x q)

def Valid (E : Base X) (i l : Nat) (A B : Obj X) (P : Pred X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃y : Obj Y⦄, Arrow L E m →
    TermAt L y (treeOf i (A ∘ m) (B ∘ m)) → Form L (atTree (P ∘ m) y) l

def Below (E : Base X) (i : Nat) (A B : Obj X) (P : Pred X) (x : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃u : Obj Y⦄,
    Arrow L E m → TermAt L u (see i (A ∘ m) (B ∘ m) (headAt i A B x ∘ m)) →
    Able L (atTree (P ∘ m)
      (Script.call (see i (A ∘ m) (B ∘ m) (headAt i A B x ∘ m))
        (treeOf i (A ∘ m) (B ∘ m)) (lower i A B x ∘ m) u))

def Progressive (E : Base X) (i : Nat) (A B : Obj X) (P : Pred X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
    Arrow L E m → TermAt L y (treeOf i (A ∘ m) (B ∘ m)) →
    Below L i (A ∘ m) (B ∘ m) (P ∘ m) y → Able L (atTree (P ∘ m) y)

structure Realization (E : Base X) (i : Nat) (A B : Obj X) : Prop where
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
  iterates : ∀ {l} [Deep l] {V H}, Form E V l → Step E i A B V H →
    TermAt E (iterate i l A B V H) (line (treeOf i A B) V)
  iteratesBeta : ∀ {l} [Deep l] {V H a b}, Form E V l → Step E i A B V H →
    TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (Script.call (treeOf i A B) V (iterate i l A B V H) (sup i A B a b))
      (applied H a b (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b)) V
  foldPath : ∀ {l} [Deep l] {V H x}, Form E V l → Step E i A B V H →
    TermAt E x (treeOf i A B) →
    Able E (equate l V
      (Script.call (treeOf i A B) V (iterate i l A B V H) (rebuilt i A B x))
      (Script.call (treeOf i A B) V (iterate i l A B V H) x))
  induct : ∀ {l} [Deep l] {P x}, Valid E i l A B P → TermAt E x (treeOf i A B) →
    Progressive E i A B P → Able E (atTree P x)

class WithTrees [Book] [Recipes] : Prop where
  realize : ∀ {X : Type} {E : Base X} {i : Nat} [Deep i] {A B},
    FamilyOf E i A B → Realization E i A B

namespace FamilyOf

omit [Recipes] in
theorem pull (p : FamilyOf E i A B) (r : Arrow L E m) :
    FamilyOf L i (A ∘ m) (B ∘ m) := ⟨p.base.wk r, p.fibers.pull r⟩

omit [Recipes] in
theorem field [Layered.Fits i] (p : FamilyOf E i A B) (n : TermAt E a A) :
    Form E (see i A B a) i := mapType p.base p.fibers n

variable [WithTrees] [Deep i] (p : FamilyOf E i A B)
include p

theorem tree : Form E (treeOf i A B) i := (WithTrees.realize p).tree

theorem domain (n : TermAt E a A) : Form E (branch i A B a) i :=
  (funSpace (p.field n) p.tree).level (Nat.max_self _)

theorem cons (n : TermAt E a A) (v : TermAt E b (branch i A B a)) :
    TermAt E (sup i A B a b) (treeOf i A B) :=
  (WithTrees.realize p).cons n v

theorem heading (n : TermAt E x (treeOf i A B)) :
    TermAt E (headAt i A B x) A := (WithTrees.realize p).heading n

theorem familyBelow (n : TermAt E x (treeOf i A B)) :
    TermAt E (lower i A B x) (branch i A B (headAt i A B x)) :=
  (WithTrees.realize p).familyBelow n

theorem reconstruction (n : TermAt E x (treeOf i A B)) :
    TermAt E (rebuilt i A B x) (treeOf i A B) :=
  p.cons (p.heading n) (p.familyBelow n)

theorem headingBeta (n : TermAt E a A) (v : TermAt E b (branch i A B a)) :
    EqAt E (headAt i A B (sup i A B a b)) a A :=
  (WithTrees.realize p).headingBeta n v

theorem lowerBeta (n : TermAt E a A) (v : TermAt E b (branch i A B a)) :
    EqAt E (lower i A B (sup i A B a b)) b (branch i A B a) :=
  (WithTrees.realize p).lowerBeta n v

theorem iterates [Deep l] (h : Form E V l) (c : Step E i A B V H) :
    TermAt E (iterate i l A B V H) (line (treeOf i A B) V) :=
  (WithTrees.realize p).iterates h c

theorem iteratesBeta [Deep l] (h : Form E V l) (c : Step E i A B V H)
    (n : TermAt E a A) (v : TermAt E b (branch i A B a)) :
    EqAt E (Script.call (treeOf i A B) V (iterate i l A B V H) (sup i A B a b))
      (applied H a b
        (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b)) V :=
  (WithTrees.realize p).iteratesBeta h c n v

theorem foldPath [Deep l] (h : Form E V l) (c : Step E i A B V H)
    (n : TermAt E x (treeOf i A B)) :
    Able E (equate l V
      (Script.call (treeOf i A B) V (iterate i l A B V H) (rebuilt i A B x))
      (Script.call (treeOf i A B) V (iterate i l A B V H) x)) :=
  (WithTrees.realize p).foldPath h c n

end FamilyOf

end Annotated.Layered.Ground.Canopy

section
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
namespace Annotated.Layered.Ground.Canopy
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo (see next line Able)
open Annotated.Layered.Mahlo.ObjectTrees (Handler equate)

abbrev smallTrees : Recipes where
  trees i A B := Mahlo.treeOf i (K A) (K B) ()
  build i A B a b := Mahlo.ObjectTrees.sup i (K A) (K B) (K a) (K b) ()
  read i A B x := Mahlo.ObjectTrees.headAt i (K A) (K B) (K x) ()
  branches i A B x := Mahlo.ObjectTrees.lower i (K A) (K B) (K x) ()
  run i l A B V H := Mahlo.ObjectTrees.iterate i l (K A) (K B) (K V) (fun _ => H) ()

attribute [local instance] smallTrees
variable [Book] [WithW] {X : Type} {E : Base X} {A B V x : Obj X} {H : Handler X}
  {i l : Nat} [Deep i] [Deep l]
omit [WithW] in
theorem mapPath {x y f : Obj X} (u : Form E A i) (v : Form E V l)
    (p : TermAt E x A) (q : TermAt E y A) (m : TermAt E f (line A V))
    (s : Able E (equate i A x y)) :
    Able E (equate l V (Script.call A V f x) (Script.call A V f y)) := by
  let D : Family X := equate l (next V) (next (Script.call A V f x))
    (Script.call (next A) (next V) (next f) Prod.snd)
  let a := use u v m p
  let c := u.drop
  let r : Form u.bind D l :=
    idForm (v.wk c) (a.pull c) (use (u.wk c) (v.wk c) (m.pull c) u.var)
  obtain ⟨_,k⟩ := s
  exact ⟨_,Tall.carryAt (D:=D) u r p q k (Script.reflexive v a)⟩

variable (p : Mahlo.ObjectTrees.FamilyOf E i A B)
include p

theorem stable (v : Form E V l) {g₀ : Obj X}
    (f : TermAt E g₀ (line (Mahlo.treeOf i A B) V))
    (n : TermAt E x (Mahlo.treeOf i A B)) :
    Able E (equate l V
      (Script.call (Mahlo.treeOf i A B) V g₀ (Mahlo.ObjectTrees.rebuilt i A B x))
      (Script.call (Mahlo.treeOf i A B) V g₀ x)) := by
  exact mapPath p.tree v (p.reconstruction n) n f (p.restore n)

end Annotated.Layered.Ground.Canopy

end

set_option maxRecDepth 3600

section
set_option maxHeartbeats 600000
namespace Annotated.Layered.Ground.Canopy
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo (see next line Able)
open Annotated.Layered.Mahlo.ObjectTrees (Handler equate)
attribute [local instance] smallTrees
variable [Book] [WithW] {X : Type} {E : Base X} {A B V x y a b : Obj X} {H : Handler X}
  {i l : Nat} [Deep i] [Deep l] {P : Pred X}
variable (p : Mahlo.ObjectTrees.FamilyOf E i A B) (k : Valid E i l A B P)
include p k

abbrev body (P : Pred X) : Family X := fun y => P y.1 y.2

omit [Deep l] in
theorem checked : Form p.tree.bind (body P) l := k p.tree.drop p.tree.var

abbrev classifier (i l : Nat) (A B : Obj X) (P : Pred X) :=
  funOf (Mahlo.treeOf i A B) (K (U l)) (body P)

theorem study : Mahlo.ObjectTrees.Study E i l A B (classifier i l A B P) :=
  ⟨p,chooseType p.tree (checked p k)⟩

theorem successor (u : TermAt E a A) (e : TermAt E b (Mahlo.ObjectTrees.branch i A B a))
    (h : Able E (Mahlo.ObjectTrees.expect i l A B a b (classifier i l A B P))) :
    Below E i A B P (Mahlo.ObjectTrees.sup i A B a b) := by
  intro Y L m z r z₀
  let j := p.pull r
  let d := (p.headingBeta u e).pull r
  let g := imageSame j.base j.fibers d.first d
  let t := z₀.conv g
  let v := study p k
  let q := (v.pull r).specialize (u.pull r) (e.pull r) (h.pull r) t
  let h₀ := (sameFill p.base p.second (p.heading (p.cons u e)) u (p.headingBeta u e)).pull r
  let m₀ := arrowAlong g j.tree.same (((p.lowerBeta u e).pull r).conv h₀.rev) z₀.same
  let D := (checked p k).wk (r.pair p.tree)
  exact (q.byEq (letType j.tree D m₀.second)).byEq
    (sameFill j.tree D m₀.first m₀.second m₀).rev

theorem induction (u : TermAt E x (Mahlo.treeOf i A B)) (h : Progressive E i A B P) :
    Able E (atTree P x) := by
  refine Able.byEq ((study p k).prove u ?_) (letType p.tree (checked p k) u)
  intro Y L m a b r a₀ b₀ j
  let d := p.pull r
  let v := d.cons a₀ b₀
  have f : Valid L i l (A ∘ m) (B ∘ m) (P ∘ m) := by
    intro Z K₁ v t w
    exact k (r.comp w)
  exact (h r v (successor d f a₀ b₀ j)).byEq (letType d.tree (checked d f) v).rev

end Annotated.Layered.Ground.Canopy

end

section
set_option maxHeartbeats 550000
namespace Annotated.Layered.Ground.Canopy
open Annotated.Write hiding U
open Annotated.Layered.Script
attribute [local instance] smallTrees
variable [Book] [WithW]

theorem realize {X : Type} {E : Base X} {i : Nat} [Deep i] {A B : Obj X}
    (h : FamilyOf E i A B) : Realization E i A B := by
  let d : Mahlo.ObjectTrees.FamilyOf E i A B := ⟨h.base,h.fibers⟩
  refine ⟨d.tree,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b u v
    exact d.cons u v
  · intro x t
    exact d.heading t
  · intro x t
    exact d.familyBelow t
  · intro a b u v
    exact d.headingBeta u v
  · intro a b u v
    exact d.lowerBeta u v
  · intro l _ V H q w
    exact d.iterates (H:=H) q w
  · intro l _ V H a b q w u v
    exact d.iteratesBeta (H:=H) q w u v
  · intro l _ V H x q w t
    exact stable d q (d.iterates (H:=H) q w) t
  · intro l _ P x k u step
    exact induction d k u step

theorem fromOrdinaryW : WithTrees := ⟨fun p => realize p⟩

end Annotated.Layered.Ground.Canopy

end
