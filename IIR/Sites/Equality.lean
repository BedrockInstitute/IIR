module

public import IIR.Sites.SmallTrees

@[expose] public section

set_option autoImplicit false

/-! Two widths suffice for an empty list and the full menu. They both
use Boolean-valued masks and never quantify over a universe. -/
namespace Annotated.Layered.Ground
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K

theorem voidAt [Book] {X : Type} {E : Base X} {A e : Obj X} {j : Nat} [Low j]
    (p : Form E A j) (q : TermAt E e (K Tall.falsehood)) :
    TermAt E (fun x => Tall.small (A x) (e x)) A :=
  Tall.smallAt (p.level (Low.zero (i:=j))) q

namespace Width
export Annotated.Layered.StableTest.Width
  (Bin watch half atFork join bin atSeq halfAt forkAt joinAt forkEq sectionEq
   Seq atN first rest forward prepend stream entry shift byHead ready getHead readOne getRest
   yesNo constCase bitYN constCaseAt constCaseEq Duo put fst snd place other duo putAt fstSplit sndSplit
   plug feed Split)

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c t x y : Obj X} {i j k l : Nat}
def silent : Obj X := K (fn Counting.ℕᵢ bool (fun _ => yes))
def look (C : Obj X) : Family X := watch (C ∘ Prod.fst) silent Prod.snd
def embed (C a : Obj X) := funOf (K Seq) C (a ∘ Prod.fst)
def wrap (C : Obj X) : Family X := embed (C ∘ Prod.fst) Prod.snd

def fixed (C v : Obj X) : Obj X := funOf (Bin C) (K bool) (v ∘ Prod.fst)
def always (_i : Nat) (C : Obj X) := fixed C (K yes)
def never (_i : Nat) (C : Obj X) := fixed C (K no)
def total (i : Nat) (C : Obj X) := Slots i C (always i C)
def proj (i : Nat) (C : Obj X) : Family X :=
  root i (C ∘ Prod.fst) (always i (C ∘ Prod.fst)) Prod.snd
def sect (i : Nat) (C : Obj X) : Family X :=
  point i (C ∘ Prod.fst) (always i (C ∘ Prod.fst)) Prod.snd (K (Write.refl 0 bool yes))
def refute (i : Nat) (C x : Obj X) : Obj X :=
  Tall.invert 0 (K bool) (K no) (K yes) (key i C (never i C) x)

variable [WithComputation]
theorem silentAt (E : Base X) : TermAt E silent (K Seq) :=
  funLam (nat E) (bit E) (trueBit _)

variable (c₀ : Form E C i)
include c₀

theorem embedAt (h : TermAt E c C) : TermAt E (embed C c) (Bin C) :=
  funLam (stream E) c₀ (h.pull (stream E).drop)

theorem observe : Split (bin c₀) c₀ (look C) (wrap C) := by
  let d := bin c₀
  let p := c₀.wk c₀.drop
  let l := stream c₀.bind
  exact ⟨atSeq (c₀.wk d.drop) d.var (silentAt _),embedAt p c₀.var,
    beta l (p.wk l.drop) (c₀.var.pull l.drop) (silentAt _)⟩

theorem fixedAt (e : Bit E t) : TermAt E (fixed C t) (Marks i C) :=
  funLam (bin c₀) (bit E) (e.pull (bin c₀).drop)

theorem alwaysAt : TermAt E (always i C) (Marks i C) := fixedAt c₀ (trueBit E)
theorem neverAt : TermAt E (never i C) (Marks i C) := fixedAt c₀ (falseBit E)

variable [Low i]
theorem fixedField (e : Bit E t) (g : TermAt E x (Bin C)) :
    Same E (field i C (fixed C t) x) (Tall.pathAt 0 (K bool) t (K yes)) i := by
  let b := bit E
  let l := bin c₀
  let d := beta l (b.wk l.drop) (e.pull l.drop) g
  let k := idForm (b.wk b.drop) b.var (trueBit _)
  exact (fieldTest c₀ (fixedAt c₀ e) g).thenEq
    (sameFill b (k.level (Low.zero (i:=i)).symm) d.first e d)

theorem refuteAt (g : TermAt E x (Slots i C (never i C))) :
    TermAt E (refute i C x) (K Tall.falsehood) :=
  Tall.invertAt (bit E) (falseBit E) (trueBit E)
    ((keyAt c₀ (neverAt c₀) g).conv (fixedField c₀ (falseBit E) (rootAt c₀ (neverAt c₀) g)))

theorem full : Form E (total i C) i := slotsAt c₀ (alwaysAt c₀)

theorem extract : Split (full c₀) (bin c₀) (proj i C) (sect i C) := by
  let l := bin c₀
  let p := c₀.wk l.drop
  let k := (Script.reflexive (bit _) (trueBit _)).conv (fixedField p (trueBit _) l.var).rev
  exact ⟨rootAt (c₀.wk (full c₀).drop) (alwaysAt c₀ |>.pull (full c₀).drop) (full c₀).var,
    pointAt p (alwaysAt p) l.var k,firstBeta (bin p) (checksAt p (alwaysAt p)) l.var k⟩

end Width

end Annotated.Layered.Ground

set_option maxRecDepth 2500
set_option maxHeartbeats 480000

namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u v z x y s t f g n F I J : Obj X} {i j k l : Nat}

section
/-! Labels of the new trees at the same level consist of a width code and a guard for
each index. -/
def Rules (i : Nat) (C T I : Obj X) := line (Slots i C I) T
def tags (i : Nat) (C T : Obj X) :=
  funOf (Marks i C) (K (U (i+1))) (Rules i (C ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd)
def range (i : Nat) (C T I : Obj X) :=
  call (Marks i C) (K (U (i+1))) (tags i C T) I
def label (i : Nat) (C T : Obj X) :=
  sum (i+1) (i+1) (Marks i C) (tags i C T)
def Label (i : Nat) (C T : Obj X) : Obj X := fun q => (label i C T q).ty
def mark (i : Nat) (C T a : Obj X) : Obj X := fun q => (label i C T q).fst (a q)
def rule (i : Nat) (C T a : Obj X) : Obj X := fun q => (label i C T q).snd (a q)
def tag (i : Nat) (C T I g : Obj X) : Obj X := fun q => (label i C T q).pair (I q) (g q)

variable [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (t₀ : Form E T (i+1))
include c₀ t₀

theorem rulesAt (h : TermAt E I (Marks i C)) : Form E (Rules i C T I) (i+1) :=
  (funSpace (slotsAt c₀ h) t₀).level (Nat.max_self _)

theorem tagsAt : TermAt E (tags i C T) (line (Marks i C) (K (U (i+1)))) := by
  let h := marksAt c₀
  exact chooseType h (rulesAt (c₀.wk h.drop) (t₀.wk h.drop) h.var)

theorem labelAt : Form E (Label i C T) (i+1) :=
  (sumForm (marksAt c₀) (tagsAt c₀ t₀)).level (Nat.max_self _)

theorem tagsEq (h : TermAt E I (Marks i C)) :
    Same E (range i C T I) (Rules i C T I) (i+1) := by
  let d := marksAt c₀
  exact letType d (rulesAt (c₀.wk d.drop) (t₀.wk d.drop) d.var) h

theorem markAt (h : TermAt E a (Label i C T)) : TermAt E (mark i C T a) (Marks i C) :=
  proj₁ (marksAt c₀) (tagsAt c₀ t₀) h

theorem ruleAt (h : TermAt E a (Label i C T)) :
    TermAt E (rule i C T a) (Rules i C T (mark i C T a)) :=
  (proj₂ (marksAt c₀) (tagsAt c₀ t₀) h).conv (tagsEq c₀ t₀ (markAt c₀ t₀ h))

variable (u₀ : TermAt E I (Marks i C)) (g₀ : TermAt E g (Rules i C T I))
include u₀ g₀

theorem tagAt : TermAt E (tag i C T I g) (Label i C T) :=
  pack (marksAt c₀) (tagsAt c₀ t₀) u₀ (g₀.conv (tagsEq c₀ t₀ u₀).rev)

theorem markEq : EqAt E (mark i C T (tag i C T I g)) I (Marks i C) :=
  firstBeta (marksAt c₀) (tagsAt c₀ t₀) u₀ (g₀.conv (tagsEq c₀ t₀ u₀).rev)

theorem ruleEq : EqAt E (rule i C T (tag i C T I g)) g (Rules i C T I) :=
  (secondBeta (marksAt c₀) (tagsAt c₀ t₀) u₀ (g₀.conv (tagsEq c₀ t₀ u₀).rev)).conv
    (tagsEq c₀ t₀ u₀)

end

section
open Annotated.Layered.Mahlo.Canopy

section
/-! Compute the branching type from the label. The given T serves only as the type of
guards. -/
def arity (i : Nat) (C T : Obj X) :=
  funOf (Label i C T) (K (U (i+1)))
    (Slots i (C ∘ Prod.fst) (mark i (C ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd))

def width (i : Nat) (C T a : Obj X) :=
  call (Label i C T) (K (U (i+1))) (arity i C T) a

variable [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (t₀ : Form E T (i+1))
include c₀ t₀

theorem system : FamilyOf E (i+1) (Label i C T) (arity i C T) := by
  let h := labelAt c₀ t₀
  let d := c₀.wk h.drop
  exact ⟨h,chooseType h (slotsAt d (markAt d (t₀.wk h.drop) h.var))⟩

theorem widthEq (p : TermAt E a (Label i C T)) :
    Same E (width i C T a) (Slots i C (mark i C T a)) (i+1) := by
  let h := labelAt c₀ t₀
  let d := c₀.wk h.drop
  exact letType h (slotsAt d (markAt d (t₀.wk h.drop) h.var)) p

omit t₀ in
theorem slotEq (e : EqAt E I J (Marks i C)) : Same E (Slots i C I) (Slots i C J) (i+1) :=
  let h := marksAt c₀
  sameFill h (slotsAt (c₀.wk h.drop) h.var) e.first e.second e

theorem widthTag (u₀ : TermAt E I (Marks i C)) (g₀ : TermAt E g (Rules i C T I)) :
    Same E (width i C T (tag i C T I g)) (Slots i C I) (i+1) :=
  (widthEq c₀ t₀ (tagAt c₀ t₀ u₀ g₀)).thenEq (slotEq c₀ (markEq c₀ t₀ u₀ g₀))

variable [Recipes]
def Tree (i : Nat) (C T : Obj X) :=
  treeOf (i+1) (Label i C T) (arity i C T)
def top (i : Nat) (C T x : Obj X) :=
  headAt (i+1) (Label i C T) (arity i C T) x
def down (i : Nat) (C T x : Obj X) :=
  lower (i+1) (Label i C T) (arity i C T) x
def dom (i : Nat) (C T x : Obj X) := mark i C T (top i C T x)
def items (i : Nat) (C T x : Obj X) := Slots i C (dom i C T x)
def sign (i : Nat) (C T x : Obj X) := rule i C T (top i C T x)
def child (i : Nat) (C T x b : Obj X) := call (items i C T x) (Tree i C T) (down i C T x) b
def gate (i : Nat) (C T x b : Obj X) := call (items i C T x) T (sign i C T x) b
def issue (i : Nat) (C T I g f : Obj X) :=
  sup (i+1) (Label i C T) (arity i C T) (tag i C T I g) f

variable [WithTrees]

theorem treeAt : Form E (Tree i C T) (i+1) := (system c₀ t₀).tree

theorem topAt (h : TermAt E x (Tree i C T)) : TermAt E (top i C T x) (Label i C T) :=
  (system c₀ t₀).heading h

theorem domAt (h : TermAt E x (Tree i C T)) : TermAt E (dom i C T x) (Marks i C) :=
  markAt c₀ t₀ (topAt c₀ t₀ h)

theorem itemsAt (h : TermAt E x (Tree i C T)) : Form E (items i C T x) (i+1) :=
  slotsAt c₀ (domAt c₀ t₀ h)

theorem signAt (h : TermAt E x (Tree i C T)) :
    TermAt E (sign i C T x) (line (items i C T x) T) :=
  ruleAt c₀ t₀ (topAt c₀ t₀ h)

theorem downAt (h : TermAt E x (Tree i C T)) :
    TermAt E (down i C T x) (line (items i C T x) (Tree i C T)) := by
  let p := widthEq c₀ t₀ (topAt c₀ t₀ h)
  exact ((system c₀ t₀).familyBelow h).conv (funEq p.first p (treeAt c₀ t₀).same)

theorem childAt (h : TermAt E x (Tree i C T)) (s : TermAt E b (items i C T x)) :
    TermAt E (child i C T x b) (Tree i C T) :=
  use (itemsAt c₀ t₀ h) (treeAt c₀ t₀) (downAt c₀ t₀ h) s

theorem gateAt (h : TermAt E x (Tree i C T)) (s : TermAt E b (items i C T x)) :
    TermAt E (gate i C T x b) T := use (itemsAt c₀ t₀ h) t₀ (signAt c₀ t₀ h) s

end

section
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (t₀ : Form E T (i+1))
include c₀ t₀

section
/-! Recover the width, children and guards at a constructed node. No equation for the
reconstruction of an arbitrary open tree is assumed. -/
variable (i₀ : TermAt E I (Marks i C))
  (g₀ : TermAt E g (Rules i C T I))
  (f₀ : TermAt E f (line (Slots i C I) (Tree i C T)))
include i₀ g₀ f₀

theorem offered : TermAt E f (line (width i C T (tag i C T I g)) (Tree i C T)) :=
  let e := (widthTag c₀ t₀ i₀ g₀).rev
  f₀.conv (funEq e.first e (treeAt c₀ t₀).same)

theorem issueAt : TermAt E (issue i C T I g f) (Tree i C T) :=
  (system c₀ t₀).cons (tagAt c₀ t₀ i₀ g₀) (offered c₀ t₀ i₀ g₀ f₀)

theorem topEq : EqAt E (top i C T (issue i C T I g f)) (tag i C T I g) (Label i C T) :=
  (system c₀ t₀).headingBeta (tagAt c₀ t₀ i₀ g₀) (offered c₀ t₀ i₀ g₀ f₀)

theorem domEq : EqAt E (dom i C T (issue i C T I g f)) I (Marks i C) := by
  let h := labelAt c₀ t₀
  let q := topEq c₀ t₀ i₀ g₀ f₀
  let r := markAt (c₀.wk h.drop) (t₀.wk h.drop) h.var
  exact (sameBody h ((marksAt c₀).wk h.drop) r q.first q.second q).thenEq
    (markEq c₀ t₀ i₀ g₀)

theorem itemsEq : Same E (items i C T (issue i C T I g f)) (Slots i C I) (i+1) :=
  slotEq c₀ (domEq c₀ t₀ i₀ g₀ f₀)

theorem downEq :
    EqAt E (down i C T (issue i C T I g f)) f (line (items i C T (issue i C T I g f)) (Tree i C T)) :=
  let p := (widthTag c₀ t₀ i₀ g₀).thenEq (itemsEq c₀ t₀ i₀ g₀ f₀).rev
  ((system c₀ t₀).lowerBeta (tagAt c₀ t₀ i₀ g₀) (offered c₀ t₀ i₀ g₀ f₀)).conv
    (funEq p.first p (treeAt c₀ t₀).same)

theorem signEq :
    EqAt E (sign i C T (issue i C T I g f)) g (line (items i C T (issue i C T I g f)) T) := by
  let h := labelAt c₀ t₀
  let q := topEq c₀ t₀ i₀ g₀ f₀
  let r := ruleAt (c₀.wk h.drop) (t₀.wk h.drop) h.var
  let u := rulesAt (c₀.wk h.drop) (t₀.wk h.drop) (markAt (c₀.wk h.drop) (t₀.wk h.drop) h.var)
  let p := (itemsEq c₀ t₀ i₀ g₀ f₀).rev
  exact (sameBody h u r q.first q.second q).thenEq
    ((ruleEq c₀ t₀ i₀ g₀).conv (funEq p.first p t₀.same))

theorem childEq (a₀ : TermAt E a (Slots i C I)) :
    EqAt E (child i C T (issue i C T I g f) a) (call (Slots i C I) (Tree i C T) f a) (Tree i C T) :=
  let p := itemsEq c₀ t₀ i₀ g₀ f₀
  arrowAlong p (treeAt c₀ t₀).same (downEq c₀ t₀ i₀ g₀ f₀) (a₀.conv p.rev).same

theorem gateEq (a₀ : TermAt E a (Slots i C I)) :
    EqAt E (gate i C T (issue i C T I g f) a) (call (Slots i C I) T g a) T :=
  let p := itemsEq c₀ t₀ i₀ g₀ f₀
  arrowAlong p t₀.same (signEq c₀ t₀ i₀ g₀ f₀) (a₀.conv p.rev).same

end

section
variable {D : Family X} {G R : Row X}
variable (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include i₀ d₀

section
/-! Package two nested lists of replies and their pointwise guards as a single new
name at the original position. -/
def packAll (i : Nat) (C T I : Obj X) (D : Family X) (G R : Row X) :=
  issue i C T (batch i C I D) (heap i C I D T G) (heap i C I D (Tree i C T) R)

variable (g₀ : TermAt (sizesAt c₀ i₀ d₀).bind G (valueType T))
  (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType (Tree i C T)))
include g₀ r₀

theorem packAllAt : TermAt E (packAll i C T I D G R) (Tree i C T) :=
  issueAt c₀ t₀ (batchAt c₀ i₀ d₀) (heapAt c₀ i₀ d₀ t₀ g₀)
    (heapAt c₀ i₀ d₀ (treeAt c₀ t₀) r₀)

theorem packWidth :
    Same E (items i C T (packAll i C T I D G R)) (Slots i C (batch i C I D)) (i+1) :=
  itemsEq c₀ t₀ (batchAt c₀ i₀ d₀) (heapAt c₀ i₀ d₀ t₀ g₀)
    (heapAt c₀ i₀ d₀ (treeAt c₀ t₀) r₀)

variable (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C D) a))
include p q

theorem packIndex :
    TermAt E (index i C I D a b) (items i C T (packAll i C T I D G R)) :=
  (indexAt c₀ i₀ d₀ p q).conv (packWidth c₀ t₀ i₀ d₀ g₀ r₀).rev

theorem packValue :
    EqAt E (child i C T (packAll i C T I D G R) (index i C I D a b))
      (Annotated.Layered.Script.useAt R a b) (Tree i C T) :=
  (childEq c₀ t₀ (batchAt c₀ i₀ d₀) (heapAt c₀ i₀ d₀ t₀ g₀)
    (heapAt c₀ i₀ d₀ (treeAt c₀ t₀) r₀) (indexAt c₀ i₀ d₀ p q)).thenEq
      (heapEq c₀ i₀ d₀ (treeAt c₀ t₀) r₀ p q)

theorem packGuard :
    EqAt E (gate i C T (packAll i C T I D G R) (index i C I D a b))
      (Annotated.Layered.Script.useAt G a b) T :=
  (gateEq c₀ t₀ (batchAt c₀ i₀ d₀) (heapAt c₀ i₀ d₀ t₀ g₀)
    (heapAt c₀ i₀ d₀ (treeAt c₀ t₀) r₀) (indexAt c₀ i₀ d₀ p q)).thenEq
      (heapEq c₀ i₀ d₀ t₀ g₀ p q)

end

section
/-! Each combined index comes from the two original tiers of addresses. No decidable
comparison to remove repeated entries is needed for the extra coordinates. -/
omit [Recipes] [WithTrees] t₀ in
theorem unloadEq (a₀ : Form E A j) (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType A))
    (h : TermAt E z (Slots i C (batch i C I D))) :
    EqAt E (call (Slots i C (batch i C I D)) A (heap i C I D A R) z)
      (useAt R (id1 i C I D z) (id2 i C I D z)) A :=
  let s := slotsAt c₀ (batchAt c₀ i₀ d₀)
  beta s (a₀.wk s.drop) (takeAt c₀ i₀ d₀ r₀ s.drop s.var) h

variable (g₀ : TermAt (sizesAt c₀ i₀ d₀).bind G (valueType T))
  (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType (Tree i C T)))
include g₀ r₀

variable (z₀ : TermAt E z (items i C T (packAll i C T I D G R)))
include z₀

theorem trace :
    TermAt E (id1 i C I D z) (Slots i C I) ∧
    TermAt E (id2 i C I D z) (fill (sizes i C D) (id1 i C I D z)) ∧
    EqAt E (child i C T (packAll i C T I D G R) z)
      (useAt R (id1 i C I D z) (id2 i C I D z)) (Tree i C T) ∧
    EqAt E (gate i C T (packAll i C T I D G R) z)
      (useAt G (id1 i C I D z) (id2 i C I D z)) T := by
  let h := z₀.conv (packWidth c₀ t₀ i₀ d₀ g₀ r₀)
  let w := batchAt c₀ i₀ d₀
  let u := heapAt c₀ i₀ d₀ t₀ g₀
  let v := heapAt c₀ i₀ d₀ (treeAt c₀ t₀) r₀
  exact ⟨id1At c₀ i₀ d₀ h,id2At c₀ i₀ d₀ h,
    (childEq c₀ t₀ w u v h).thenEq (unloadEq c₀ i₀ d₀ (treeAt c₀ t₀) r₀ h),
    (gateEq c₀ t₀ w u v h).thenEq (unloadEq c₀ i₀ d₀ t₀ g₀ h)⟩

end

end

end

end

end Annotated.Layered.StableTest.Width.SameLevel

/-! Represent an old small type in the new family of widths using any given point of
the new base. -/
namespace Annotated.Layered.StableTest.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J : Obj X} {i j k l : Nat}

def silent : Obj X := K (fn Counting.ℕᵢ bool (fun _ => yes))
def look (C : Obj X) : Family X := watch (C ∘ Prod.fst) silent Prod.snd
def embed (C a : Obj X) := funOf (K Seq) C (a ∘ Prod.fst)
def wrap (C : Obj X) : Family X := embed (C ∘ Prod.fst) Prod.snd
def all (i : Nat) (C B : Obj X) := simple (Bin C) i B
def always (i : Nat) (C : Obj X) := all i C (K (unit i))
def total (i : Nat) (C : Obj X) := Slots i C (always i C)
def proj (i : Nat) (C : Obj X) : Family X :=
  root i (C ∘ Prod.fst) (always i (C ∘ Prod.fst)) Prod.snd
def sect (i : Nat) (C : Obj X) : Family X :=
  point i (C ∘ Prod.fst) (always i (C ∘ Prod.fst)) Prod.snd (K (star i))
def smallOut (i : Nat) (C B : Obj X) : Family X :=
  key i (C ∘ Prod.fst) (all i (C ∘ Prod.fst) (B ∘ Prod.fst)) Prod.snd
def smallIn (i : Nat) (C B a : Obj X) : Family X :=
  point i (C ∘ Prod.fst) (all i (C ∘ Prod.fst) (B ∘ Prod.fst)) (a ∘ Prod.fst) Prod.snd

variable [WithComputation]
theorem silentAt (E : Base X) : TermAt E silent (K Seq) :=
  funLam (nat E) (bit E) (trueBit _)

variable [Deep i] (c₀ : Form E C (i+1))
include c₀

omit [Deep i] in
theorem embedAt (h : TermAt E c C) : TermAt E (embed C c) (Bin C) :=
  funLam (stream E) c₀ (h.pull (stream E).drop)

omit [Deep i] in
theorem observe : Split (bin c₀) c₀ (look C) (wrap C) := by
  let d := bin c₀
  let p := c₀.wk c₀.drop
  let l := stream c₀.bind
  exact ⟨atSeq (c₀.wk d.drop) d.var (silentAt _),embedAt p c₀.var,
    beta l (p.wk l.drop) (c₀.var.pull l.drop) (silentAt _)⟩

theorem allAt (h : Form E B i) : TermAt E (all i C B) (Marks i C) := constant (bin c₀) h

theorem alwaysAt : TermAt E (always i C) (Marks i C) :=
  allAt c₀ (one E i)

theorem full : Form E (total i C) (i+1) := slotsAt c₀ (alwaysAt c₀)

theorem extract : Split (full c₀) (bin c₀) (proj i C) (sect i C) := by
  let l := bin c₀
  let p := c₀.wk l.drop
  let k := (sole l.bind i).conv (constBeta (bin p) l.var (one _ i)).rev
  exact ⟨rootAt (c₀.wk (full c₀).drop) (alwaysAt c₀ |>.pull (full c₀).drop) (full c₀).var,
    pointAt p (alwaysAt p) l.var k,firstBeta (bin p) (alwaysAt p) l.var k⟩

theorem small (h : Form E B i) (e : TermAt E a (Bin C)) :
    Split (slotsAt c₀ (allAt c₀ h)) h (smallOut i C B) (smallIn i C B a) := by
  let l := slotsAt c₀ (allAt c₀ h)
  let p := c₀.wk l.drop
  let z := allAt p (h.wk l.drop)
  let d := c₀.wk h.drop
  let t := allAt d (h.wk h.drop)
  let u := e.pull h.drop
  let v := constBeta (bin d) u (h.wk h.drop)
  let k := h.var.conv v.rev
  exact ⟨(keyAt p z l.var).conv (constBeta (bin p) (rootAt p z l.var) (h.wk l.drop)),
    pointAt d t u k,(secondBeta (bin d) t u k).conv v⟩

end Annotated.Layered.StableTest.Width
