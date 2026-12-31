module

public import IIR.Sites.Extension

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}

section
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
variable [Recipes]

section
/-! In the same universe, form a name whose children are precisely the images of all
old names, with the given constant guard. -/
def archive (i : Nat) (A B C T : Obj X) (p : Codec X) (I : Obj X) (P : Family X) (b : Obj X) :=
  issue i C T I (funOf (Slots i C I) T (b ∘ Prod.fst))
    (chain (Slots i C I) (old i A B) (Tree i C T) (convert i A B C T p)
      (funOf (Slots i C I) (old i A B) P))

variable [WithTrees] [WithComputation] [Deep i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

variable {P S : Family X}
variable (i₀ : TermAt E I (Marks i C)) (l : Split (slotsAt v.base i₀) v.src.tree P S) (b₀ : TermAt E b T)
include i₀ l b₀

theorem archiveAt : TermAt E (archive i A B C T p I P b) (Tree i C T) := by
  let d := slotsAt v.base i₀
  exact issueAt v.base v.guards i₀ (funLam d v.guards (b₀.pull d.drop))
    (compose d v.src.tree v.target v.transfer (funLam d v.src.tree l.value))

theorem archiveWidth :
    Same E (items i C T (archive i A B C T p I P b)) (Slots i C I) (i+1) := by
  let d := slotsAt v.base i₀
  exact itemsEq v.base v.guards i₀ (funLam d v.guards (b₀.pull d.drop))
    (compose d v.src.tree v.target v.transfer (funLam d v.src.tree l.value))

theorem lit (u : TermAt E a (items i C T (archive i A B C T p I P b))) :
    EqAt E (gate i C T (archive i A B C T p I P b) a) b T := by
  let d := slotsAt v.base i₀
  let z₀ := u.conv (v.archiveWidth i₀ l b₀)
  let h := compose d v.src.tree v.target v.transfer (funLam d v.src.tree l.value)
  exact (gateEq v.base v.guards i₀ (funLam d v.guards (b₀.pull d.drop)) h z₀).thenEq
    (Script.beta d (v.guards.wk d.drop) (b₀.pull d.drop) z₀)

theorem recover (u : TermAt E a (items i C T (archive i A B C T p I P b))) :
    EqAt E (child i C T (archive i A B C T p I P b) a) (image i A B C T p (fill P a)) (Tree i C T) := by
  let d := slotsAt v.base i₀
  let z₀ := u.conv (v.archiveWidth i₀ l b₀)
  let k := funLam d v.src.tree l.value
  let h := compose d v.src.tree v.target v.transfer k
  let x₀ := Script.beta d (v.src.tree.wk d.drop) l.value z₀
  exact (childEq v.base v.guards i₀ (funLam d v.guards (b₀.pull d.drop)) h z₀).thenEq
    ((composeBeta d v.src.tree v.target v.transfer k z₀).thenEq
      (arrowEq v.src.tree v.target v.transfer.same x₀.first x₀))

theorem enter (x₀ : TermAt E x (old i A B)) :
    TermAt E (fill S x) (items i C T (archive i A B C T p I P b)) :=
  (specialize v.src.tree l.push x₀).conv (v.archiveWidth i₀ l b₀).rev

theorem original (x₀ : TermAt E x (old i A B)) :
    EqAt E (child i C T (archive i A B C T p I P b) (fill S x)) (image i A B C T p x)
      (Tree i C T) := by
  let h := l.restore.pull (x₀.insert v.src.tree)
  exact (v.recover i₀ l b₀ (v.enter i₀ l b₀ x₀)).thenEq
    (arrowEq v.src.tree v.target v.transfer.same h.first h)

end ValidMap

end

section
/-! The name collecting the images is closed under taking children. The conclusion
uses object identity, with neither η for the whole tree nor an extensionality axiom. -/
variable [WithTrees] [WithComputation] [Deep i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v
variable {P S : Family X}
variable (i₀ : TermAt E I (Marks i C)) (l : Split (slotsAt v.base i₀) v.src.tree P S) (b₀ : TermAt E b T)
include i₀ l b₀
variable (a₀ : TermAt E a (items i C T (archive i A B C T p I P b)))
include a₀

theorem archiveHit :
    Able E (Inward i A B C T p (child i C T (archive i A B C T p I P b) a)) := by
  let x₀ := specialize (slotsAt v.base i₀) l.value (a₀.conv (v.archiveWidth i₀ l b₀))
  let e := (v.recover i₀ l b₀ a₀).rev
  let h := (v.pull v.target.drop).inwardAt v.target.var
  obtain ⟨t,n⟩ := v.inward x₀
  exact ⟨t,n.conv (sameFill v.target h e.first e.second e)⟩

theorem transitive (z₀ : TermAt E z
    (items i C T (child i C T (archive i A B C T p I P b) a))) :
    ∃ r, TermAt E r (items i C T (archive i A B C T p I P b)) ∧
      EqAt E (gate i C T (archive i A B C T p I P b) r) b T ∧
      Able E (equate (i+1) (Tree i C T)
        (child i C T (child i C T (archive i A B C T p I P b) a) z)
        (child i C T (archive i A B C T p I P b) r)) := by
  let y := (v.recover i₀ l b₀ a₀).first
  obtain ⟨x,x₀,s,h⟩ := v.inside y (v.archiveHit i₀ l b₀ a₀) z₀
  let q := v.enter i₀ l b₀ x₀
  let e := (v.original i₀ l b₀ x₀).rev
  let d := v.target.drop
  let m := idForm (v.target.wk d) ((childAt v.base v.guards y z₀).pull d) v.target.var
  exact ⟨_,q,v.lit i₀ l b₀ q,s,h.conv (sameFill v.target m e.first e.second e)⟩

end ValidMap

end

end

section
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place.Registry (pad up forget)
variable [WithComputation] [Deep i]

section
/-! Supply a projection and section at each label. Guards need be given only at the
original width. -/
structure Dilate (X : Type) where
  names : Family X
  forward : Row X
  back : Row X

def Dilate.to (w : Dilate X) (m : Y → X) : Dilate Y :=
  ⟨rebase w.names m,rebase w.forward (fun t => (m t.1,t.2)),rebase w.back (fun t => (m t.1,t.2))⟩

def called (i : Nat) (A B : Obj X) : Family X := see (i+1) (A ∘ Prod.fst) (B ∘ Prod.fst) Prod.snd

structure Design (E : Base X) (i : Nat) [Deep i] (A B C : Obj X) (w : Dilate X) : Prop where
  src : FamilyOf E (i+1) A B
  base : Form E C (i+1)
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

theorem slots : Form d.src.base.bind (Slots i (C ∘ Prod.fst) w.names) (i+1) :=
  slotsAt (d.base.wk d.src.base.drop) d.first

theorem fiber : Form d.src.base.bind (called i A B) (i+1) :=
  (d.src.pull d.src.base.drop).field d.src.base.var

theorem valid (t₀ : Form E T (i+1))
    (h : TermAt d.src.base.bind D (line (called i A B) (T ∘ Prod.fst))) :
    ValidMap E i A B C T (supply i A B C T w D) :=
  let s := funLam d.slots d.fiber d.split.value
  ⟨d.src,d.base,t₀,d.first,compose d.slots d.fiber (t₀.wk d.src.base.drop) h s,s⟩

theorem atLabel (h : TermAt E a A) :
    Split (slotsAt d.base (specialize d.src.base d.first h)) (d.src.field h)
      (rebase w.forward (fun x => (x,a x))) (rebase w.back (fun x => (x,a x))) :=
  d.split.pull (h.insert d.src.base)
end Design

end

section
/-! Lift any given old branch to a branch of the unfolded image. Each new guard reads
the old guard at its projected index. -/
variable {w : Dilate X} {D : Family X}

def markBack (w : Dilate X) (a z : Obj X) := useAt w.back a z

namespace Design
variable (d : Design E i A B C w)
  (t₀ : Form E T (i+1))
  (h : TermAt d.src.base.bind D (line (called i A B) (T ∘ Prod.fst)))
  (a₀ : TermAt E a A)
include d a₀

theorem copy (z₀ : TermAt E z (see (i+1) A B a)) :
    TermAt E (markBack w a z) (Slots i C (fill w.names a)) :=
  specialize (d.src.field a₀) (d.atLabel a₀).push z₀

theorem copyEq (z₀ : TermAt E z (see (i+1) A B a)) :
    EqAt E (inspect i A B C (supply i A B C T w D) a (markBack w a z)) z (see (i+1) A B a) := by
  let r := d.atLabel a₀
  let u := d.src.field a₀
  let s := slotsAt d.base (specialize d.src.base d.first a₀)
  exact (Script.beta s (u.wk s.drop) r.value (d.copy a₀ z₀)).thenEq
    (r.restore.pull (z₀.insert u))

include t₀ h
theorem read (z₀ : TermAt E z (Slots i C (fill w.names a))) :
    EqAt E (call (Slots i C (fill w.names a)) T (fill (supply i A B C T w D).guards a) z)
      (call (see (i+1) A B a) T (fill D a) (inspect i A B C (supply i A B C T w D) a z)) T :=
  composeBeta (slotsAt d.base (specialize d.src.base d.first a₀)) (d.src.field a₀) t₀
    (specialize d.src.base h a₀) ((d.valid t₀ h).project a₀) z₀

theorem recover (z₀ : TermAt E z (see (i+1) A B a)) :
    EqAt E (call (Slots i C (fill w.names a)) T (fill (supply i A B C T w D).guards a) (markBack w a z))
      (call (see (i+1) A B a) T (fill D a) z) T := by
  let e := d.copyEq (T:=T) (D:=D) a₀ z₀
  exact (d.read t₀ h a₀ (d.copy a₀ z₀)).thenEq
    (arrowEq (d.src.field a₀) t₀ (specialize d.src.base h a₀).same e.first e)
end Design

end

section
/-! At the first change of domain, the old inner width gains a unit coordinate. The
projection admits a section preserving that width. -/
omit [Deep i] [WithComputation] in
theorem changeTarget {c₀ : Form E C k} {P S : Family X} (a₀ : Form E A j) (b₀ : Form E B j)
    (f : Same E A B j) (e : Split c₀ a₀ P S) : Split c₀ b₀ P S :=
  ⟨e.value.conv (f.pull (Form.drop c₀)),e.push.pull (Script.over f),
    (e.restore.pull (Script.over f)).conv (f.pull b₀.drop)⟩

namespace Initial

def lift (i : Nat) (I : Obj X) : Family X := up i (i+1) (I ∘ Prod.fst) Prod.snd
def drop (i : Nat) (I : Obj X) : Family X := forget i (i+1) (I ∘ Prod.fst) Prod.snd

omit [WithComputation] in
theorem padAt (p : Form E I i) : Form E (pad i (i+1) I) (i+1) :=
  (timesForm p (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ i))
omit [WithComputation] in
theorem padSplit (p : Form E I i) : Split p (padAt p) (lift i I) (drop i I) :=
  let t := padAt p
  ⟨Annotated.Layered.Mahlo.Place.Registry.plus (p.wk p.drop) p.var,
    Script.project (p.wk t.drop) (one _ (i+1)) t.var,
    Annotated.Layered.Mahlo.VTree.recover (p.wk t.drop) t.var⟩

def initial (i : Nat) (C F c : Obj X) : Dilate X :=
  let J := Annotated.Layered.Mahlo.VTree.classOf i (F ∘ Prod.fst) Prod.snd
  ⟨all i (C ∘ Prod.fst) J,
    feed (lift i J) (smallOut i (C ∘ Prod.fst) J),
    feed (smallIn i (C ∘ Prod.fst) J (c ∘ Prod.fst)) (drop i J)⟩

theorem design (c₀ : Form E C (i+1)) (s : TermAt E c (Bin C)) (h : Form E F (i+1)) :
    Design E i (Annotated.Layered.Mahlo.VTree.label i F) (Annotated.Layered.Mahlo.VTree.span i F)
      C (initial i C F c) := by
  let w := Annotated.Layered.Mahlo.VTree.spine h
  let u := w.base.drop
  let j := Annotated.Layered.Mahlo.VTree.arity (h.wk u) w.base.var
  let e := (small (c₀.wk u) j (s.pull u)).chain (padSplit j)
  exact ⟨w,c₀,allAt (c₀.wk u) j,changeTarget (padAt j) ((w.pull u).field w.base.var)
    (Annotated.Layered.Mahlo.VTree.spanBeta (h.wk u) w.base.var).rev e⟩
end Initial

end

end

section
/-! Read each guard of an old name from its original code, then apply the given
quotation function to obtain a guard of the new type. -/
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k l : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place.Registry (pad up forget)
variable [WithComputation] [Deep i]
namespace Initial
open Annotated.Layered.Mahlo.VTree (classOf guardAt span spread spreadAt spine spanBeta)

def original (i : Nat) (F a : Obj X) :=
  spread i (i+1) (classOf i F a) F (guardAt i F a)
def shade (i : Nat) (F T f a : Obj X) :=
  chain (see (i+1) (Annotated.Layered.Mahlo.VTree.label i F) (span i F) a)
    F T f (original i F a)
def shading (i : Nat) (F T f : Obj X) : Family X :=
  shade i (F ∘ Prod.fst) (T ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd
def scheme (i : Nat) (C T F c f : Obj X) :=
  supply i (Annotated.Layered.Mahlo.VTree.label i F) (span i F) C T (initial i C F c)
    (shading i F T f)

variable (u : Form E F (i+1)) (t₀ : Form E T (i+1)) (f₀ : TermAt E f (line F T))
include u

omit [WithComputation] in
theorem originalAt (h : TermAt E a (Annotated.Layered.Mahlo.VTree.label i F)) :
    TermAt E (original i F a) (line (see (i+1) (Annotated.Layered.Mahlo.VTree.label i F)
      (span i F) a) F) := by
  let k := Annotated.Layered.Mahlo.VTree.arity u h
  let r := spreadAt (j:=i+1) k u (Annotated.Layered.Mahlo.VTree.gateAt u h)
  let e := (spanBeta u h).rev
  exact r.conv (funEq e.first e u.same)

include t₀ f₀
omit [WithComputation] in
theorem shadingAt :
    TermAt (spine u).base.bind (shading i F T f)
      (line (called i (Annotated.Layered.Mahlo.VTree.label i F) (span i F)) (T ∘ Prod.fst)) :=
  let h := (spine u).base
  compose ((spine u).pull h.drop |>.field h.var) (u.wk h.drop) (t₀.wk h.drop) (f₀.pull h.drop)
    (originalAt (u.wk h.drop) h.var)

theorem valid (c₀ : Form E C (i+1)) (s : TermAt E c (Bin C)) :
    ValidMap E i (Annotated.Layered.Mahlo.VTree.label i F) (span i F) C T (scheme i C T F c f) :=
  (design c₀ s u).valid t₀ (shadingAt u t₀ f₀)

end Initial

end

section
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
variable [Recipes]

section
/-! Collect the names of the preceding domain in a list at the current position. Give
the old term for each child and an object identity witnessing that every grandchild
occurs on the list. -/
structure Holding (E : Base X) (i : Nat) (A C T b e d : Obj X) : Prop where
  ground : Form E A (i+1)
  base : Form E C (i+1)
  color : Form E T (i+1)
  lit : TermAt E b T
  rise : TermAt E e (line A (Tree i C T))
  name : TermAt E d (Tree i C T)
  admits : ∀ {x}, TermAt E x A →
    ∃ a, TermAt E a (items i C T d) ∧
      EqAt E (child i C T d a) (call A (Tree i C T) e x) (Tree i C T)
  exactAt : ∀ {a}, TermAt E a (items i C T d) →
    EqAt E (gate i C T d a) b T ∧
    ∃ x, TermAt E x A ∧ EqAt E (child i C T d a) (call A (Tree i C T) e x) (Tree i C T)
  stable : ∀ {a}, TermAt E a (items i C T d) → ∀ {z}, TermAt E z (items i C T (child i C T d a)) →
    ∃ r, TermAt E r (items i C T d) ∧ EqAt E (gate i C T d r) b T ∧
      Able E (equate (i+1) (Tree i C T) (child i C T (child i C T d a) z) (child i C T d r))

def HoldsOver (E : Base X) (i : Nat) (A C T b e d : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
    Holding L i (A ∘ m) (C ∘ m) (T ∘ m) (b ∘ m) (e ∘ m) (d ∘ m)

variable [WithTrees] [WithComputation] [Deep i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

variable {P S : Family X}
variable (i₀ : TermAt E I (Marks i C)) (l : Split (slotsAt v.base i₀) v.src.tree P S) (b₀ : TermAt E b T)
include i₀ l b₀

theorem keep : Holding E i (old i A B) C T b (convert i A B C T p)
    (archive i A B C T p I P b) := by
  refine ⟨v.src.tree,v.base,v.guards,b₀,v.transfer,v.archiveAt i₀ l b₀,?_,?_,?_⟩
  · exact fun x₀ => ⟨_,v.enter i₀ l b₀ x₀,v.original i₀ l b₀ x₀⟩
  · intro a a₀
    let w := a₀.conv (v.archiveWidth i₀ l b₀)
    exact ⟨v.lit i₀ l b₀ a₀,_,specialize (slotsAt v.base i₀) l.value w,v.recover i₀ l b₀ a₀⟩
  · intro a a₀ z z₀
    exact v.transitive i₀ l b₀ a₀ z₀

theorem hold : HoldsOver E i (old i A B) C T b (convert i A B C T p)
    (archive i A B C T p I P b) := by
  intro Y L m h
  exact (v.pull h).keep (i₀.pull h) (l.pull h) (b₀.pull h)

end ValidMap

end

/-! For the first change of domain take a base of all old names, a unit type and one
Boolean coordinate. The indices represent both arbitrary old names and the branches of
each old node. -/
namespace Initial
open Annotated.Layered.Mahlo.VTree (Name names span)
open Width.Rise (core coreAt base baseAt readA insertA toA)

def carrier (i : Nat) (F : Obj X) := core i (Name i F) (K (unit (i+1)))
def initialPoint (i : Nat) (F x : Obj X) :=
  embed (carrier i F) (base i (Name i F) (K (unit (i+1))) x (K (star (i+1))))
def recipe (i : Nat) (F T x f : Obj X) :=
  scheme i (carrier i F) T F (initialPoint i F x) f
def liftAll (i : Nat) (F T x f : Obj X) :=
  convert i (Annotated.Layered.Mahlo.VTree.label i F) (span i F) (carrier i F) T (recipe i F T x f)
def collect (i : Nat) (F T x f b : Obj X) :=
  archive i (Annotated.Layered.Mahlo.VTree.label i F) (span i F) (carrier i F) T (recipe i F T x f)
    (always i (carrier i F)) (feed (readA i (Name i F) (K (unit (i+1)))) (proj i (carrier i F))) b

variable [WithTrees] [WithComputation] [Deep i]
variable (f₁ : Form E F (i+1)) (x₀ : TermAt E x (Name i F))
  (t₀ : Form E T (i+1)) (f₀ : TermAt E f (line F T)) (b₀ : TermAt E b T)
include f₁
omit [WithComputation] in
theorem carrierAt : Form E (carrier i F) (i+1) := coreAt (names f₁) (one E (i+1))

include x₀
theorem pointAt : TermAt E (initialPoint i F x) (Bin (carrier i F)) :=
  embedAt (carrierAt f₁) (baseAt (names f₁) (one E (i+1)) x₀ (sole E (i+1)))

include t₀ f₀
theorem real :
    ValidMap E i (Annotated.Layered.Mahlo.VTree.label i F) (span i F)
      (carrier i F) T (recipe i F T x f) :=
  valid f₁ t₀ f₀ (carrierAt f₁) (pointAt f₁ x₀)

include b₀
theorem full :
    HoldsOver E i (Name i F) (carrier i F) T b (liftAll i F T x f) (collect i F T x f b) :=
  let q := carrierAt f₁
  (real f₁ x₀ t₀ f₀).hold (alwaysAt q)
    ((extract q).chain (toA (names f₁) (one E (i+1)) (sole E (i+1)))) b₀

end Initial

end

end Annotated.Layered.StableTest.Width.SameLevel
