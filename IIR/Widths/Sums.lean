module

public import IIR.Widths.Codes

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 2500
set_option maxHeartbeats 480000

namespace Annotated.Layered.StableTest.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J : Obj X} {i j k l : Nat}

section
variable [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (i₀ : TermAt E I (Marks i C)) (j₀ : TermAt E J (Rows i C I))
  (p : TermAt E a (Slots i C I)) (q : TermAt E b (Slots i C (row i C I J a)))
include c₀ i₀ j₀ p q

section
/-! Compute the two projections of the dependent sum before reindexing the full table. -/
theorem visibleOuter :
    EqAt E (outerAt i C I J (center i C I J a b) (mix i C I J a b)) a (Slots i C I) := by
  let h := centered c₀ i₀ j₀ p q
  let e := firstBeta (leftAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h)
    (mixOne c₀ i₀ j₀ p q) (mixTwo c₀ i₀ j₀ p q)
  exact (pointEq c₀ i₀ (leftEq c₀ i₀ j₀ p q) e).thenEq (pointRestore c₀ i₀ p)

theorem visibleInner :
    EqAt E (innerAt i C I J (center i C I J a b) (mix i C I J a b)) b
      (Slots i C (row i C I J a)) := by
  let h := centered c₀ i₀ j₀ p q
  let e := secondBeta (leftAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h)
    (mixOne c₀ i₀ j₀ p q) (mixTwo c₀ i₀ j₀ p q)
  let path := rowEq c₀ i₀ j₀ (visibleOuter c₀ i₀ j₀ p q)
  let m := rightEq c₀ i₀ j₀ p q
  let r := threadEq c₀ i₀ j₀ h (mixOne c₀ i₀ j₀ p q)
  let s := change c₀ (rowEq c₀ i₀ j₀ (startEq c₀ i₀ j₀ p q)) m
  let t := (e.conv (r.thenEq s)).conv (change c₀ path m).rev
  exact ((changePoint c₀ path m t).conv (slotsEq c₀ path)).thenEq
    (pointRestore c₀ (rowAt c₀ i₀ j₀ p) q)

theorem centerEq :
    EqAt E (root i C (net i C I J) (zip i C I J a b)) (center i C I J a b) (Bin C) :=
  firstBeta (bin c₀) (netAt c₀ i₀ j₀) (centered c₀ i₀ j₀ p q) (netPoint c₀ i₀ j₀ p q)

theorem resetKey :
    EqAt E (key i C (net i C I J) (zip i C I J a b)) (mix i C I J a b)
      (bits i C I J (root i C (net i C I J) (zip i C I J a b))) := by
  let n := netAt c₀ i₀ j₀
  let y := centerEq c₀ i₀ j₀ p q
  let r := secondBeta (bin c₀) n (centered c₀ i₀ j₀ p q) (netPoint c₀ i₀ j₀ p q)
  exact (r.conv (fieldEq c₀ n y).rev).conv (netEq c₀ i₀ j₀ y.first)

end

section
/-! Both projections satisfy judgemental equations of the object calculus. The
original row for the second may depend on the first. -/
theorem outerBeta :
    EqAt E (outer i C I J (zip i C I J a b)) a (Slots i C I) := by
  let h := bin c₀
  let r := h.drop
  let d := bitsAt (c₀.wk r) (i₀.pull r) (j₀.pull r) h.var
  let g := r.comp d.drop
  let y := centerEq c₀ i₀ j₀ p q
  let e := resetKey c₀ i₀ j₀ p q
  let k := older (c₀.wk g) (i₀.pull g) (j₀.pull g) (h.var.pull d.drop) d.var
  let t := togetherBody h d y.first y.second y e.first (mixAt c₀ i₀ j₀ p q)
    e ((slotsAt c₀ i₀).wk g) k
  exact t.thenEq (visibleOuter c₀ i₀ j₀ p q)

theorem innerBeta :
    EqAt E (inner i C I J (zip i C I J a b)) b (Slots i C (row i C I J a)) := by
  let h := bin c₀
  let r := h.drop
  let d := bitsAt (c₀.wk r) (i₀.pull r) (j₀.pull r) h.var
  let g := r.comp d.drop
  let y := centerEq c₀ i₀ j₀ p q
  let e := resetKey c₀ i₀ j₀ p q
  let k := older (c₀.wk g) (i₀.pull g) (j₀.pull g) (h.var.pull d.drop) d.var
  let l := newer (c₀.wk g) (i₀.pull g) (j₀.pull g) (h.var.pull d.drop) d.var
  let m := slotsAt (c₀.wk g) (rowAt (c₀.wk g) (i₀.pull g) (j₀.pull g) k)
  let t := togetherBody h d y.first y.second y e.first (mixAt c₀ i₀ j₀ p q) e m l
  exact (t.conv (shiftRow c₀ i₀ j₀ (outerBeta c₀ i₀ j₀ p q))).thenEq
    (visibleInner c₀ i₀ j₀ p q)

end

end

section
/-! The code for the next row is a term in the context of the open variable a. Form
the dependent sum only after obtaining that row. -/
variable {D : Family X}

def column (i : Nat) (C I : Obj X) (D : Family X) :=
  funOf (Slots i C I) (Marks i C) D
def sizes (i : Nat) (C : Obj X) (D : Family X) :=
  Slots i (C ∘ Prod.fst) D
def batch (i : Nat) (C I : Obj X) (D : Family X) :=
  net i C I (column i C I D)
def id1 (i : Nat) (C I : Obj X) (D : Family X) (a : Obj X) :=
  outer i C I (column i C I D) a
def id2 (i : Nat) (C I : Obj X) (D : Family X) (a : Obj X) :=
  inner i C I (column i C I D) a

variable [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include c₀ i₀ d₀

theorem columnAt : TermAt E (column i C I D) (Rows i C I) :=
  funLam (slotsAt c₀ i₀) (marksAt c₀) d₀

theorem batchAt : TermAt E (batch i C I D) (Marks i C) :=
  netAt c₀ i₀ (columnAt c₀ i₀ d₀)

theorem sizesAt : Form (slotsAt c₀ i₀).bind (sizes i C D) (i+1) :=
  slotsAt (c₀.wk (slotsAt c₀ i₀).drop) d₀

theorem indexEq (u : TermAt E a (Slots i C I)) :
    Same E (Slots i C (row i C I (column i C I D) a)) (fill (sizes i C D) a) (i+1) :=
  slotsEq c₀ (beta (slotsAt c₀ i₀) ((marksAt c₀).wk (slotsAt c₀ i₀).drop) d₀ u)

theorem id1At (u : TermAt E z (Slots i C (batch i C I D))) :
    TermAt E (id1 i C I D z) (Slots i C I) :=
  recoverOld c₀ i₀ (columnAt c₀ i₀ d₀) u

theorem id2At (u : TermAt E z (Slots i C (batch i C I D))) :
    TermAt E (id2 i C I D z) (fill (sizes i C D) (id1 i C I D z)) :=
  (recoverNew c₀ i₀ (columnAt c₀ i₀ d₀) u).conv (indexEq c₀ i₀ d₀ (id1At c₀ i₀ d₀ u))

def index (i : Nat) (C I : Obj X) (D : Family X) (a b : Obj X) :=
  zip i C I (column i C I D) a b

variable (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C D) a))
include p q

theorem indexAt : TermAt E (index i C I D a b) (Slots i C (batch i C I D)) :=
  zipAt c₀ i₀ (columnAt c₀ i₀ d₀) p (q.conv (indexEq c₀ i₀ d₀ p).rev)

theorem indexFirst : EqAt E (id1 i C I D (index i C I D a b)) a (Slots i C I) :=
  outerBeta c₀ i₀ (columnAt c₀ i₀ d₀) p (q.conv (indexEq c₀ i₀ d₀ p).rev)

theorem indexLast : EqAt E (id2 i C I D (index i C I D a b)) b (fill (sizes i C D) a) :=
  (innerBeta c₀ i₀ (columnAt c₀ i₀ d₀) p (q.conv (indexEq c₀ i₀ d₀ p).rev)).conv
    (indexEq c₀ i₀ d₀ p)

end

section
/-! Define the combined list at the original position. Its entries may be names, guard
codes or arbitrary values at the same level. -/
variable {D : Family X} {R : Row X}

def unload (i : Nat) (C I : Obj X) (D : Family X) (R : Row X) (z : Obj X) :=
  useAt R (id1 i C I D z) (id2 i C I D z)

def heap (i : Nat) (C I : Obj X) (D : Family X) (A : Obj X) (R : Row X) :=
  funOf (Slots i C (batch i C I D)) A
    (unload i (C ∘ Prod.fst) (I ∘ Prod.fst) (rebase D Prod.fst)
      (fun r => R ((r.1.1.1,r.1.2),r.2)) Prod.snd)

variable [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include c₀ i₀ d₀

theorem takeRow (h : Arrow L E m) :
    TermAt (slotsAt (c₀.wk h) (i₀.pull h)).bind (rebase D m) (Marks i ((C ∘ m) ∘ Prod.fst)) :=
  d₀.pull (h.pair (slotsAt c₀ i₀))

abbrev valueType (A : Obj X) : Row X := fun x => A x.1.1

variable (a₀ : Form E A j)
  (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType A))
include a₀ r₀

omit a₀ in
theorem takeAt {z : Obj Y} (h : Arrow L E m) (l : TermAt L z ((Slots i C (batch i C I D)) ∘ m)) :
    TermAt L (unload i (C ∘ m) (I ∘ m) (rebase D m)
      (fun r => R ((m r.1.1,r.1.2),r.2)) z) (A ∘ m) := by
  let u := takeRow c₀ i₀ d₀ h
  let e := id1At (c₀.wk h) (i₀.pull h) u l
  let t := id2At (c₀.wk h) (i₀.pull h) u l
  let s := slotsAt c₀ i₀
  let p := insertOver h s e
  exact r₀.pull (insertOver p (sizesAt c₀ i₀ d₀) t)

theorem heapAt :
    TermAt E (heap i C I D A R) (fun q => Slots i C (batch i C I D) q ⟶ A q) := by
  let s := slotsAt c₀ (batchAt c₀ i₀ d₀)
  exact funLam s a₀ (takeAt c₀ i₀ d₀ r₀ s.drop s.var)

variable (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C D) a))
include p q

theorem heapEq :
    EqAt E (call (Slots i C (batch i C I D)) A (heap i C I D A R) (index i C I D a b))
      (useAt R a b) A := by
  let l := slotsAt c₀ i₀
  let h := sizesAt c₀ i₀ d₀
  let s := slotsAt c₀ (batchAt c₀ i₀ d₀)
  let u := indexAt c₀ i₀ d₀ p q
  let r := takeAt c₀ i₀ d₀ r₀ s.drop s.var
  let x := indexFirst c₀ i₀ d₀ p q
  let y := indexLast c₀ i₀ d₀ p q
  let t := sameFill l h x.first p x
  exact (beta s (a₀.wk s.drop) r u).thenEq
    (togetherBody l h x.first p x (id2At c₀ i₀ d₀ u) q (y.conv t.rev)
      (a₀.wk (l.drop.comp h.drop)) r₀)

end

section
/-! Two typed open terms give a projection and a section. Only the composite of the
section followed by the projection must compute judgementally to the identity. -/
def plug (P : Family X) (m : Y → X) (x : Obj Y) : Obj Y := fun y => P (m y,x y)
def feed (P Q : Family X) : Family X := fun t => P (t.1,Q t)

structure Split (a₀ : Form E A i) (b₀ : Form E B j) (P S : Family X) : Prop where
  value : TermAt a₀.bind P (B ∘ Prod.fst)
  push : TermAt b₀.bind S (A ∘ Prod.fst)
  restore : EqAt b₀.bind (feed P S) Prod.snd (B ∘ Prod.fst)

namespace Split
variable {a₀ : Form E A i} {b₀ : Form E B j} {c₀ : Form E C k}
  {P S Q R : Family X} (r : Split a₀ b₀ P S)
include r

theorem take {x : Obj Y} (p : Arrow L E m) (h : TermAt L x (A ∘ m)) :
    TermAt L (plug P m x) (B ∘ m) :=
  r.value.pull (insertOver p a₀ h)

theorem give {x : Obj Y} (p : Arrow L E m) (h : TermAt L x (B ∘ m)) :
    TermAt L (plug S m x) (A ∘ m) :=
  r.push.pull (insertOver p b₀ h)

theorem recover {x : Obj Y} (p : Arrow L E m) (h : TermAt L x (B ∘ m)) :
    EqAt L (plug P m (plug S m x)) x (B ∘ m) :=
  r.restore.pull (insertOver p b₀ h)

theorem pull (p : Arrow L E m) :
    Split (a₀.wk p) (b₀.wk p) (rebase P m) (rebase S m) :=
  ⟨r.value.pull (p.pair a₀),r.push.pull (p.pair b₀),r.restore.pull (p.pair b₀)⟩

theorem same {x y : Obj Y} (p : Arrow L E m) (h : EqAt L x y (A ∘ m)) :
    EqAt L (plug P m x) (plug P m y) (B ∘ m) :=
  sameBody (a₀.wk p) ((b₀.wk p).wk (a₀.wk p).drop) (r.pull p).value h.first h.second h

theorem chain (s : Split b₀ c₀ Q R) : Split a₀ c₀ (feed Q P) (feed S R) :=
  ⟨s.take a₀.drop r.value,r.give c₀.drop s.push,
    (s.same c₀.drop (r.recover c₀.drop s.push)).thenEq s.restore⟩

end Split

end

end Annotated.Layered.StableTest.Width

namespace Annotated.Layered.Ground.Width
open Annotated.Write hiding U
open Annotated.Layered.StableTest.Width (Bin bin join half halfAt joinAt sectionEq Split)
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J : Obj X} {i j k l : Nat}
variable {P S : Family X} [WithComputation] [Low i]
variable (c₀ : Form E C i) (b₀ : Form E B i)
  (s₀ : Split (bin c₀) (bin b₀) P S) (e : TermAt E I (Marks i B))
include c₀ b₀ s₀ e

section
/-! When an old width is already a dependent list from the preceding step, pull the
small fibres back along the projection to its base. -/
def shiftCode (i : Nat) (C B I : Obj X) (P : Family X) :=
  funOf (Bin C) (K bool) (mark i (B ∘ Prod.fst) (I ∘ Prod.fst) P)

def clip (i : Nat) (C B I : Obj X) (P : Family X) (x : Obj X) :=
  point i B I (fill P (root i C (shiftCode i C B I P) x))
    (key i C (shiftCode i C B I P) x)

def putBack (i : Nat) (C B I : Obj X) (P S : Family X) (x : Obj X) :=
  point i C (shiftCode i C B I P) (fill S (root i B I x)) (key i B I x)

omit [Low i] in
theorem shiftAt : TermAt E (shiftCode i C B I P) (Marks i C) :=
  let d := (bin c₀).drop
  funLam (bin c₀) (bit E) (markAt (b₀.wk d) (e.pull d) s₀.value)

theorem shiftEq (p : TermAt E a (Bin C)) :
    Same E (field i C (shiftCode i C B I P) a) (field i B I (fill P a)) i :=
  let d := (bin c₀).drop
  let h := beta (bin c₀) (bit (bin c₀).bind) (markAt (b₀.wk d) (e.pull d) s₀.value) p
  let b := bit E
  let t := idForm (bit b.bind) b.var (trueBit b.bind)
  let z := sameFill b t h.first h.second h
  let z₀ : Same E (test i C (shiftCode i C B I P) a) (test i B I (fill P a)) i :=
    (congrArg (Same E (test i C (shiftCode i C B I P) a)
      (test i B I (fill P a))) (Low.zero (i:=i))).mpr z
  (fieldTest c₀ (shiftAt c₀ b₀ s₀ e) p).thenEq (z₀.thenEq
    (fieldTest b₀ e (specialize (bin c₀) s₀.value p)).rev)

theorem clipAt (h : TermAt E a (Slots i C (shiftCode i C B I P))) :
    TermAt E (clip i C B I P a) (Slots i B I) :=
  let r := shiftAt c₀ b₀ s₀ e
  let p := rootAt c₀ r h
  pointAt b₀ e (specialize (bin c₀) s₀.value p)
    ((keyAt c₀ r h).conv (shiftEq c₀ b₀ s₀ e p))

theorem fixedKey (h : TermAt E a (Slots i B I)) :
    Same E (field i C (shiftCode i C B I P) (fill S (root i B I a)))
      (field i B I (root i B I a)) i :=
  let p := rootAt b₀ e h
  let r := specialize (bin b₀) s₀.push p
  (shiftEq c₀ b₀ s₀ e r).thenEq (fieldEq b₀ e (s₀.restore.pull (p.insert (bin b₀))))

theorem backAt (h : TermAt E a (Slots i B I)) :
    TermAt E (putBack i C B I P S a) (Slots i C (shiftCode i C B I P)) :=
  pointAt c₀ (shiftAt c₀ b₀ s₀ e) (specialize (bin b₀) s₀.push (rootAt b₀ e h))
    ((keyAt b₀ e h).conv (fixedKey c₀ b₀ s₀ e h).rev)

end

section
/-! The projection from the new width has an open section at each index of the
preceding stage. -/
def clipRow (i : Nat) (C B I : Obj X) (P : Family X) : Family X :=
  clip i (C ∘ Prod.fst) (B ∘ Prod.fst) (I ∘ Prod.fst) (rebase P Prod.fst) Prod.snd

def backRow (i : Nat) (C B I : Obj X) (P S : Family X) : Family X :=
  putBack i (C ∘ Prod.fst) (B ∘ Prod.fst) (I ∘ Prod.fst)
    (rebase P Prod.fst) (rebase S Prod.fst) Prod.snd

theorem backEq (h : TermAt E a (Slots i B I)) :
    EqAt E (clip i C B I P (putBack i C B I P S a)) a (Slots i B I) := by
  let p := rootAt b₀ e h
  let k := keyAt b₀ e h
  let m := shiftAt c₀ b₀ s₀ e
  let d := specialize (bin b₀) s₀.push p
  let z := fixedKey c₀ b₀ s₀ e h
  let r := firstBeta (bin c₀) (checksAt c₀ m) d (k.conv z.rev)
  let t := secondBeta (bin c₀) (checksAt c₀ m) d (k.conv z.rev)
  let u := sameBody (bin c₀) ((bin b₀).wk (bin c₀).drop) s₀.value r.first d r
  let j := u.thenEq (s₀.restore.pull (p.insert (bin b₀)))
  exact (pointEq b₀ e j ((t.conv z).conv (fieldEq b₀ e j).rev)).thenEq (pointRestore b₀ e h)

theorem refit :
    Split (slotsAt c₀ (shiftAt c₀ b₀ s₀ e)) (slotsAt b₀ e)
      (clipRow i C B I P) (backRow i C B I P S) := by
  let d := slotsAt c₀ (shiftAt c₀ b₀ s₀ e)
  let k := (slotsAt b₀ e)
  let h := k.drop
  exact ⟨clipAt (c₀.wk d.drop) (b₀.wk d.drop) (s₀.pull d.drop) (e.pull d.drop) d.var,
    backAt (c₀.wk h) (b₀.wk h) (s₀.pull h) (e.pull h) k.var,
    backEq (c₀.wk h) (b₀.wk h) (s₀.pull h) (e.pull h) k.var⟩

end

end Annotated.Layered.Ground.Width

/-! Give open projection terms for both coordinates of the base at the current level,
allowing the two coordinate types to lie at different levels. -/
namespace Annotated.Layered.StableTest.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J : Obj X} {i j k l : Nat}

def Duo (i j : Nat) (A B : Obj X) : Obj X := fun x => (times i j (A x) (B x)).ty
def put (i j : Nat) (A B a b : Obj X) : Obj X :=
  fun x => (times i j (A x) (B x)).pair (a x) (b x)
def fst (i j : Nat) (A B : Obj X) : Family X :=
  fun x => (times i j (A x.1) (B x.1)).fst x.2
def snd (i j : Nat) (A B : Obj X) : Family X :=
  fun x => (times i j (A x.1) (B x.1)).snd x.2
def place (i j : Nat) (A B b : Obj X) : Family X :=
  put i j (A ∘ Prod.fst) (B ∘ Prod.fst) Prod.snd (b ∘ Prod.fst)
def other (i j : Nat) (A B a : Obj X) : Family X :=
  put i j (A ∘ Prod.fst) (B ∘ Prod.fst) (a ∘ Prod.fst) Prod.snd

variable [Fits i] [Fits j] (a₀ : Form E A i) (b₀ : Form E B j)
include a₀ b₀

theorem duo : Form E (Duo i j A B) (max i j) := timesForm a₀ b₀

theorem putAt (h : TermAt E a A) (v : TermAt E b B) :
    TermAt E (put i j A B a b) (Duo i j A B) := pairOf a₀ b₀ h v

theorem fstSplit (e : TermAt E b B) : Split (duo a₀ b₀) a₀ (fst i j A B) (place i j A B b) := by
  let d := duo a₀ b₀
  let p := a₀.drop
  let g := a₀.wk p
  let h := b₀.wk p
  refine ⟨project (a₀.wk d.drop) (b₀.wk d.drop) d.var,putAt g h a₀.var (e.pull p),?_⟩
  exact firstBeta g (constant g h) a₀.var ((e.pull p).conv (constBeta g a₀.var h).rev)

theorem sndSplit (e : TermAt E a A) : Split (duo a₀ b₀) b₀ (snd i j A B) (other i j A B a) := by
  let d := duo a₀ b₀
  let g := a₀.wk d.drop
  let h := b₀.wk d.drop
  let l := project g h d.var
  let p := b₀.drop
  let m := a₀.wk p
  let n := b₀.wk p
  let c := e.pull p
  let v := constBeta m c n
  exact ⟨(proj₂ g (constant g h) d.var).conv (constBeta g l h),
    putAt m n c b₀.var,(secondBeta m (constant m n) c (b₀.var.conv v.rev)).conv v⟩

end Annotated.Layered.StableTest.Width

end

/-! Test the zero tag with a small recursor. Read the tag at any
available level by Boolean elimination, never by a large Nat step. -/
namespace Annotated.Layered.Script.Arithmetic
open Write Counting
variable [Book] {X : Type} {E : Base X} {i : Nat}
  {A B C a b c n : Obj X}

def toggle (i : Nat) (A a b c : Obj X) : Obj X :=
  fun x => choose i (fn bool (U i) fun _ => A x) (a x) (b x) (c x)

section
variable [Fits i] (h : Form E A i) (x : TermAt E a A) (y : TermAt E b A)
include h x y

theorem branchAt (t : Bit E c) : TermAt E (toggle i A a b c) A :=
  (byBit (constant (bit E) h)
    (x.conv (constBeta (bit E) (trueBit E) h).rev)
    (y.conv (constBeta (bit E) (falseBit E) h).rev) t).conv (constBeta (bit E) t h)

theorem branchLeft : EqAt E (toggle i A a b (K yes)) a A :=
  (bitBeta (constant (bit E) h)
    (x.conv (constBeta (bit E) (trueBit E) h).rev)
    (y.conv (constBeta (bit E) (falseBit E) h).rev) true).conv
      (constBeta (bit E) (trueBit E) h)

theorem branchRight : EqAt E (toggle i A a b (K no)) b A :=
  (bitBeta (constant (bit E) h)
    (x.conv (constBeta (bit E) (trueBit E) h).rev)
    (y.conv (constBeta (bit E) (falseBit E) h).rev) false).conv
      (constBeta (bit E) (falseBit E) h)

theorem branchSame (e : EqAt E c C (K bool)) :
    EqAt E (toggle i A a b c) (toggle i A a b C) A := by
  let p := bit E
  exact sameBody p (h.wk p.drop) (branchAt (h.wk p.drop) (x.pull p.drop)
    (y.pull p.drop) p.var) e.first e.second e
end

variable [WithComputation]

def checkZero (n : Obj X) : Obj X :=
  applied 0 (K bool) (runNat 0 (K bool) (K yes) (fun _ _ _ => no)) n

theorem zeroTag (E : Base X) : Course E 0 (K bool) (K yes) (fun _ _ _ => no) :=
  ⟨bit _,trueBit _,fun _ _ _ => falseBit _⟩

theorem testAt (t : Num E n) : Bit E (checkZero n) := (zeroTag E).apply t

theorem testZero (E : Base X) : EqAt E (checkZero (K Counting.zero)) (K yes) (K bool) :=
  (zeroTag E).beginEq

theorem testNext (t : Num E n) : EqAt E (checkZero (succ n)) (K no) (K bool) :=
  (zeroTag E).endEq t

def gap (i : Nat) (A n : Obj X) := toggle (i+1) (K (U i)) A (K (unit i)) (checkZero n)

theorem distinguishAt [Deep i] (t : Form E A i) (j : Num E n)
    (v : IsEqual E (succ n) (K Counting.zero)) : Have E A := by
  let k := nat E
  let s := univ E i
  let r := one E i
  have p : Over E (gap i (A ∘ Prod.fst) Prod.snd) i :=
    branchAt (s.wk k.drop) (t.pull k.drop) (r.pull k.drop) (testAt k.var)
  let d := (branchSame s t r (testNext j)).thenEq (branchRight s t r)
  let e := (branchSame s t r (testZero E)).thenEq (branchLeft s t r)
  exact (along p (increment j) (start E) v (given ((sole E i).conv d.rev))).convert e

theorem distinguish (t : Form E A 0) (j : Num E n)
    (v : IsEqual E (succ n) (K Counting.zero)) : Have E A := distinguishAt t j v

end Annotated.Layered.Script.Arithmetic
