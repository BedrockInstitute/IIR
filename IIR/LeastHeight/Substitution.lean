module

public import IIR.LeastHeight.Trees

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! To rename, assign to each old label a new width and guards, with a projection onto
the old branches. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see )
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

structure Codec (X : Type) where
  choice : Family X
  guards : Family X
  indices : Family X

def Codec.to (p : Codec X) (m : Y → X) : Codec Y :=
  ⟨rebase p.choice m,rebase p.guards m,rebase p.indices m⟩

structure ValidMap (E : Base X) (i : Nat) (A B C T : Obj X) (p : Codec X) : Prop where
  src : FamilyOf E i A B
  base : Form E C i
  guards : Form E T i
  code : TermAt src.base.bind p.choice (Marks i (C ∘ Prod.fst))
  signs : TermAt src.base.bind p.guards (line (Slots i (C ∘ Prod.fst) p.choice) (T ∘ Prod.fst))
  points : TermAt src.base.bind p.indices (line (Slots i (C ∘ Prod.fst) p.choice)
    (see i (A ∘ Prod.fst) (B ∘ Prod.fst) Prod.snd))

variable [Recipes]
def old (i : Nat) (A B : Obj X) := treeOf i A B
def remap (i : Nat) (A B C T : Obj X) (p : Codec X) (a t : Obj X) :=
  issue i C T (fill p.choice a) (fill p.guards a)
    (chain (Slots i C (fill p.choice a)) (see i A B a) (Tree i C T) t (fill p.indices a))

def action (i : Nat) (A B C T : Obj X) (p : Codec X) : Handler X :=
  fun x a _ t => remap i A B C T p (K a) (K t) x

def convert (i : Nat) (A B C T : Obj X) (p : Codec X) :=
  iterate i i A B (Tree i C T) (action i A B C T p)

def image (i : Nat) (A B C T : Obj X) (p : Codec X) (x : Obj X) :=
  call (old i A B) (Tree i C T) (convert i A B C T p) x

namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

omit [Recipes] in
theorem pull (h : Arrow L E m) :
    ValidMap L i (A ∘ m) (B ∘ m) (C ∘ m) (T ∘ m) (p.to m) :=
  ⟨v.src.pull h,v.base.wk h,v.guards.wk h,v.code.pull (h.pair v.src.base),
   v.signs.pull (h.pair v.src.base),v.points.pull (h.pair v.src.base)⟩

omit [Recipes] in
theorem choose (h : TermAt E a A) :
    TermAt E (fill p.choice a) (Marks i C) := specialize v.src.base v.code h

omit [Recipes] in
theorem sign (h : TermAt E a A) :
    TermAt E (fill p.guards a) (Rules i C T (fill p.choice a)) :=
  specialize v.src.base v.signs h

omit [Recipes] in
theorem project (h : TermAt E a A) :
    TermAt E (fill p.indices a) (line (Slots i C (fill p.choice a)) (see i A B a)) :=
  specialize v.src.base v.points h

variable [WithTrees] [WithComputation] [Low i]
theorem build (h : TermAt E a A) (k : TermAt E t (line (see i A B a) (Tree i C T))) :
    TermAt E (remap i A B C T p a t) (Tree i C T) :=
  issueAt v.base v.guards (v.choose h) (v.sign h)
    (compose (slotsAt v.base (v.choose h)) (v.src.field h) (treeAt v.base v.guards) k (v.project h))

theorem step : Step E i A B (Tree i C T) (action i A B C T p) := by
  intro Y L m a b t u e _ w
  exact (v.pull u).build e w

theorem transfer : TermAt E (convert i A B C T p) (line (old i A B) (Tree i C T)) :=
  v.src.iterates (treeAt v.base v.guards) v.step

theorem apply (h : TermAt E x (old i A B)) : TermAt E (image i A B C T p x) (Tree i C T) :=
  use v.src.tree (treeAt v.base v.guards) v.transfer h

end ValidMap
end Annotated.Layered.Ground.Width.SameLevel

/-! Expand the image defined by folding an arbitrary open tree. Only the identity of
the fold result is used here. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]
def rowImage (i : Nat) (A B C T : Obj X) (p : Codec X) (a b : Obj X) :=
  chain (see i A B a) (old i A B) (Tree i C T) (convert i A B C T p) b

def display (i : Nat) (A B C T : Obj X) (p : Codec X) (x : Obj X) :=
  let a := headAt i A B x
  remap i A B C T p a (rowImage i A B C T p a (lower i A B x))

variable [WithTrees] [WithComputation] [Low i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

theorem beta (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (image i A B C T p (sup i A B a b))
      (remap i A B C T p a (rowImage i A B C T p a b)) (Tree i C T) :=
  v.src.iteratesBeta (treeAt v.base v.guards) v.step a₀ b₀

theorem openEq (h : TermAt E x (old i A B)) :
    EqAt E (image i A B C T p (rebuilt i A B x))
      (display i A B C T p x) (Tree i C T) :=
  v.beta (v.src.heading h) (v.src.familyBelow h)

theorem path (h : TermAt E x (old i A B)) :
    Able E (equate i (Tree i C T) (display i A B C T p x) (image i A B C T p x)) := by
  let u := treeAt v.base v.guards
  obtain ⟨f,k⟩ := v.src.foldPath u v.step h
  let e := v.openEq h
  let d := idForm (u.wk u.drop) u.var ((v.apply h).pull u.drop)
  exact ⟨f,k.conv (sameFill u d e.first e.second e)⟩

theorem rowAt (h : TermAt E a A) (k : TermAt E b (branch i A B a)) :
    TermAt E (rowImage i A B C T p a b) (line (see i A B a) (Tree i C T)) :=
  compose (v.src.field h) v.src.tree (treeAt v.base v.guards) v.transfer k

theorem domAt (h : TermAt E x (old i A B)) :
    Same E (items i C T (display i A B C T p x))
      (Slots i C (fill p.choice (headAt i A B x))) i :=
  let a := v.src.heading h
  let s := v.choose a
  itemsEq v.base v.guards s (v.sign a)
    (compose (slotsAt v.base s) (v.src.field a) (treeAt v.base v.guards)
      (v.rowAt a (v.src.familyBelow h)) (v.project a))

end ValidMap
end Annotated.Layered.Ground.Width.SameLevel

/-! In the expanded image of an open tree, recover the guard at each projected
coordinate and the image of its old child. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

def inspect (i : Nat) (A B C : Obj X) (p : Codec X) (a z : Obj X) :=
  call (Slots i C (fill p.choice a)) (see i A B a) (fill p.indices a) z

variable [Recipes]
def fetch (i : Nat) (A B C : Obj X) (p : Codec X) (x z : Obj X) :=
  let a := headAt i A B x
  call (see i A B a) (old i A B) (lower i A B x) (inspect i A B C p a z)

variable [WithTrees] [WithComputation] [Low i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

variable (x₀ : TermAt E x (old i A B))
  (z₀ : TermAt E z (Slots i C (fill p.choice (headAt i A B x))))
include x₀ z₀

theorem input : TermAt E (inspect i A B C p (headAt i A B x) z)
    (see i A B (headAt i A B x)) :=
  let a := v.src.heading x₀
  use (slotsAt v.base (v.choose a)) (v.src.field a) (v.project a) z₀

theorem below : TermAt E (fetch i A B C p x z) (old i A B) :=
  use (v.src.field (v.src.heading x₀)) v.src.tree (v.src.familyBelow x₀) (v.input x₀ z₀)

theorem replay :
    EqAt E (child i C T (display i A B C T p x) z) (image i A B C T p (fetch i A B C p x z))
      (Tree i C T) := by
  let a := v.src.heading x₀
  let d := v.src.field a
  let h := v.choose a
  let t := treeAt v.base v.guards
  let g := v.rowAt a (v.src.familyBelow x₀)
  let b := compose (slotsAt v.base h) d t g (v.project a)
  let u := childEq v.base v.guards h (v.sign a) b z₀
  let j := composeBeta (slotsAt v.base h) d t g (v.project a) z₀
  let w := composeBeta d v.src.tree t v.transfer (v.src.familyBelow x₀) (v.input x₀ z₀)
  exact u.thenEq (j.thenEq w)

theorem read :
    EqAt E (gate i C T (display i A B C T p x) z)
      (call (Slots i C (fill p.choice (headAt i A B x))) T
        (fill p.guards (headAt i A B x)) z) T :=
  let a := v.src.heading x₀
  let h := v.choose a
  let g := v.rowAt a (v.src.familyBelow x₀)
  gateEq v.base v.guards h (v.sign a)
    (compose (slotsAt v.base h) (v.src.field a) (treeAt v.base v.guards) g (v.project a)) z₀

end ValidMap
end Annotated.Layered.Ground.Width.SameLevel

/-! Give each label a projection and a section. It suffices to specify guards on the
old width. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

open Annotated.Layered.Mahlo.Place.Registry (pad up forget)
variable [WithComputation] [Low i]

structure Dilate (X : Type) where
  names : Family X
  forward : Row X
  back : Row X

def Dilate.to (w : Dilate X) (m : Y → X) : Dilate Y :=
  ⟨rebase w.names m,rebase w.forward (fun t => (m t.1,t.2)),rebase w.back (fun t => (m t.1,t.2))⟩

def called (i : Nat) (A B : Obj X) : Family X := see i (A ∘ Prod.fst) (B ∘ Prod.fst) Prod.snd

structure Design (E : Base X) (i : Nat) [Low i] (A B C : Obj X) (w : Dilate X) : Prop where
  src : FamilyOf E i A B
  base : Form E C i
  first : TermAt src.base.bind w.names (Marks i (C ∘ Prod.fst))
  split : Split (slotsAt (base.wk src.base.drop) first) ((src.pull src.base.drop).field src.base.var)
    w.forward w.back

def forward (i : Nat) (A B C : Obj X) (w : Dilate X) :=
  funOf (Slots i (C ∘ Prod.fst) w.names) (called i A B) w.forward

def supply (i : Nat) (A B C T : Obj X) (w : Dilate X) (D : Family X) : Codec X :=
  ⟨w.names,chain (Slots i (C ∘ Prod.fst) w.names) (called i A B) (T ∘ Prod.fst)
    D (forward i A B C w),forward i A B C w⟩

variable {w : Dilate X} {D : Family X}
namespace Design
variable (d : Design E i A B C w)
include d

theorem pull (r : Arrow L E m) :
    Design L i (A ∘ m) (B ∘ m) (C ∘ m) (w.to m) :=
  ⟨d.src.pull r,d.base.wk r,d.first.pull (r.pair d.src.base),d.split.pull (r.pair d.src.base)⟩

theorem slots : Form d.src.base.bind (Slots i (C ∘ Prod.fst) w.names) i :=
  slotsAt (d.base.wk d.src.base.drop) d.first

theorem fiber : Form d.src.base.bind (called i A B) i :=
  (d.src.pull d.src.base.drop).field d.src.base.var

theorem valid (t₀ : Form E T i)
    (h : TermAt d.src.base.bind D (line (called i A B) (T ∘ Prod.fst))) :
    ValidMap E i A B C T (supply i A B C T w D) :=
  let s := funLam d.slots d.fiber d.split.value
  ⟨d.src,d.base,t₀,d.first,compose d.slots d.fiber (t₀.wk d.src.base.drop) h s,s⟩

theorem atLabel (h : TermAt E a A) :
    Split (slotsAt d.base (specialize d.src.base d.first h)) (d.src.field h)
      (rebase w.forward (fun x => (x,a x))) (rebase w.back (fun x => (x,a x))) :=
  d.split.pull (h.insert d.src.base)
end Design
end Annotated.Layered.Ground.Width.SameLevel

/-! Each old branch has a branch in the expanded image. Every new guard reads the old
colour at its projection. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

open Annotated.Layered.Mahlo.Place.Registry (pad up forget)
variable [WithComputation] [Low i]

variable {w : Dilate X} {D : Family X}
def markBack (w : Dilate X) (a z : Obj X) := useAt w.back a z

namespace Design
variable (d : Design E i A B C w)
  (t₀ : Form E T i)
  (h : TermAt d.src.base.bind D (line (called i A B) (T ∘ Prod.fst)))
  (a₀ : TermAt E a A)
include d a₀

theorem copy (z₀ : TermAt E z (see i A B a)) :
    TermAt E (markBack w a z) (Slots i C (fill w.names a)) :=
  specialize (d.src.field a₀) (d.atLabel a₀).push z₀

theorem copyEq (z₀ : TermAt E z (see i A B a)) :
    EqAt E (inspect i A B C (supply i A B C T w D) a (markBack w a z)) z (see i A B a) := by
  let r := d.atLabel a₀
  let u := d.src.field a₀
  let s := slotsAt d.base (specialize d.src.base d.first a₀)
  exact (Script.beta s (u.wk s.drop) r.value (d.copy a₀ z₀)).thenEq
    (r.restore.pull (z₀.insert u))

include t₀ h
theorem read (z₀ : TermAt E z (Slots i C (fill w.names a))) :
    EqAt E (call (Slots i C (fill w.names a)) T (fill (supply i A B C T w D).guards a) z)
      (call (see i A B a) T (fill D a) (inspect i A B C (supply i A B C T w D) a z)) T :=
  composeBeta (slotsAt d.base (specialize d.src.base d.first a₀)) (d.src.field a₀) t₀
    (specialize d.src.base h a₀) ((d.valid t₀ h).project a₀) z₀

theorem recover (z₀ : TermAt E z (see i A B a)) :
    EqAt E (call (Slots i C (fill w.names a)) T (fill (supply i A B C T w D).guards a) (markBack w a z))
      (call (see i A B a) T (fill D a) z) T := by
  let e := d.copyEq (T:=T) (D:=D) a₀ z₀
  exact (d.read t₀ h a₀ (d.copy a₀ z₀)).thenEq
    (arrowEq (d.src.field a₀) t₀ (specialize d.src.base h a₀).same e.first e)
end Design
end Annotated.Layered.Ground.Width.SameLevel

/-! In the first change of domain, adjoin a unit coordinate to the small index of an
old internal width. The section of the projection preserves that width. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

open Annotated.Layered.Mahlo.Place.Registry (pad up forget)
variable [WithComputation] [Low i]

omit [Low i] [WithComputation] in
theorem changeTarget {c₀ : Form E C k} {P S : Family X} (a₀ : Form E A j) (b₀ : Form E B j)
    (f : Same E A B j) (e : Split c₀ a₀ P S) : Split c₀ b₀ P S :=
  ⟨e.value.conv (f.pull (Form.drop c₀)),e.push.pull (Script.over f),
    (e.restore.pull (Script.over f)).conv (f.pull b₀.drop)⟩

end Annotated.Layered.Ground.Width.SameLevel

/-! Pull the previous width back along the projection of the new base onto the old
one, keeping the dependency of the small fibres. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]

namespace Next
open Width.Rise (core coreAt base baseAt readA insertA toA readB insertB toB)
variable [WithTrees] [WithComputation] [Low i]

def carrier (i : Nat) (B F : Obj X) := core i (Tree i B F) (Bin B)

def cut (i : Nat) (B F : Obj X) := readB i (Tree i B F) (Bin B)

def dilation (i : Nat) (B F x : Obj X) : Dilate X :=
  let I := mark i (B ∘ Prod.fst) (F ∘ Prod.fst) Prod.snd
  let C := carrier i B F ∘ Prod.fst
  let P := rebase (cut i B F) Prod.fst
  let S := rebase (insertB i (Tree i B F) (Bin B) x) Prod.fst
  ⟨shiftCode i C (B ∘ Prod.fst) I P,clipRow i C (B ∘ Prod.fst) I P,
    backRow i C (B ∘ Prod.fst) I P S⟩

variable (b₀ : Form E B i) (f₁ : Form E F i)
  (x₀ : TermAt E x (Tree i B F))
include b₀ f₁

theorem carrierAt : Form E (carrier i B F) i :=
  coreAt (treeAt b₀ f₁) (bin b₀)

include x₀
theorem design : Design E i (Label i B F) (arity i B F) (carrier i B F) (dilation i B F x) := by
  let a := system b₀ f₁
  let u := a.base.drop
  let h := b₀.wk u
  let k := f₁.wk u
  let e := markAt h k a.base.var
  let r := (toB (treeAt b₀ f₁) (bin b₀) x₀).pull u
  let c := (carrierAt b₀ f₁).wk u
  let q := refit c h r e
  exact ⟨a,carrierAt b₀ f₁,shiftAt c h r e,
    changeTarget (slotsAt h e) ((a.pull u).field a.base.var) (widthEq h k a.base.var).rev q⟩

end Next
end Annotated.Layered.Ground.Width.SameLevel

/-! For the entire old domain and for each old width, supply a new label and a
projection back to the old input type with a section. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Low i]

def Spans (E : Base X) (i : Nat) [Low i] (C A : Obj X) (j : Nat) : Prop :=
  ∃ (I : Obj X) (P Q : Family X) (c₀ : Form E C i) (a₀ : Form E A j)
    (u₀ : TermAt E I (Marks i C)), Split (slotsAt c₀ u₀) a₀ P Q

theorem Spans.pull (h : Spans E i C A j) (r : Arrow L E m) :
    Spans L i (C ∘ m) (A ∘ m) j := by
  obtain ⟨_,_,_,c₀,a₀,u₀,s⟩ := h
  exact ⟨_,_,_,c₀.wk r,a₀.wk r,u₀.pull r,s.pull r⟩

variable [Recipes] [WithTrees] [WithComputation]
open Width.Rise

theorem Next.whole (b₁ : Form E B i) (f₁ : Form E F i)
    (e : TermAt E c (Bin B)) :
    Spans E i (Next.carrier i B F) (Tree i B F) i :=
  let q := Next.carrierAt b₁ f₁
  ⟨_,_,_,q,treeAt b₁ f₁,alwaysAt q,(extract q).chain (toA (treeAt b₁ f₁) (bin b₁) e)⟩

theorem Next.rise (b₁ : Form E B i) (f₁ : Form E F i)
    (h : TermAt E x (Tree i B F)) (u : TermAt E I (Marks i B)) :
    Spans E i (Next.carrier i B F) (Slots i B I) i :=
  let q := Next.carrierAt b₁ f₁
  let s := toB (treeAt b₁ f₁) (bin b₁) h
  ⟨_,_,_,q,slotsAt b₁ u,shiftAt q b₁ s u,refit q b₁ s u⟩

end Annotated.Layered.Ground.Width.SameLevel
