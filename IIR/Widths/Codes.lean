module

public import IIR.Graded.Query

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
/-! Eliminate the Boolean only into the given type C. No case analysis takes the top
universe itself as the result type. -/
def yesNo (h : Bool) : Obj X := K (if h then yes else no)

def constCase (j : Nat) (C a b t : Obj X) : Obj X :=
  fun q => choose j (fn bool (U j) (fun _ => C q)) (a q) (b q) (t q)

theorem bitYN (E : Base X) (h : Bool) : Bit E (yesNo h) := by
  cases h
  · exact falseBit E
  · exact trueBit E

variable [Fits j]
theorem constCaseAt (p : Form E C j) (e : TermAt E a C) (l : TermAt E b C) (r : Bit E t) :
    TermAt E (constCase j C a b t) C := by
  let P := funLam (bit E) (univ E j) (p.wk (bit E).drop)
  exact (byBit P (e.conv (constBeta (bit E) (trueBit E) p).rev)
    (l.conv (constBeta (bit E) (falseBit E) p).rev) r).conv (constBeta (bit E) r p)

theorem constCaseEq (p : Form E C j) (e : TermAt E a C) (l : TermAt E b C) (h : Bool)
    (r : EqAt E t (yesNo h) (K bool)) :
    EqAt E (constCase j C a b t) (if h then a else b) C := by
  let P := funLam (bit E) (univ E j) (p.wk (bit E).drop)
  let y := e.conv (constBeta (bit E) (trueBit E) p).rev
  let n := l.conv (constBeta (bit E) (falseBit E) p).rev
  let v := applyEq (bit E) (mapType (bit _) (P.pull (bit E).drop) (bit E).var)
    (bitFn P y n).same r.first r
  exact (v.conv (constBeta (bit E) r.first p)).thenEq
    ((bitBeta P y n h).conv (constBeta (bit E) r.second p))

end

section
/-! For Bin C = (ℕ₀ → Bool) → C, splitting a joined function in either direction
recovers that component by judgemental equality on open inputs. -/
def Bin (C : Obj X) : Obj X := fun q => Seq ⟶ C q
def watch (C s a : Obj X) := call (K Seq) C a s
def half (C : Obj X) (h : Bool) (x : Obj X) :=
  funOf (K Seq) C (watch (C ∘ Prod.fst) (prepend (yesNo h) Prod.snd) (x ∘ Prod.fst))
def atFork (j : Nat) (C a b s : Obj X) :=
  constCase j C (watch C (rest s) a) (watch C (rest s) b) (first s)
def join (j : Nat) (C a b : Obj X) :=
  funOf (K Seq) C (atFork j (C ∘ Prod.fst) (a ∘ Prod.fst) (b ∘ Prod.fst) Prod.snd)

variable [WithComputation]
theorem bin (p : Form E C j) : Form E (Bin C) j := by
  have h := funSpace (stream E) p
  rw [Nat.zero_max] at h
  exact h

theorem atSeq (p : Form E C j) (u : TermAt E a (Bin C)) (t : TermAt E s (K Seq)) :
    TermAt E (watch C s a) C :=
  use (stream E) p u t

theorem halfAt (p : Form E C j) (h : Bool) (u : TermAt E a (Bin C)) :
    TermAt E (half C h a) (Bin C) := by
  let l := stream E
  exact funLam l p (atSeq (p.wk l.drop) (u.pull l.drop) (ready (bitYN _ h) l.var))

variable [Fits j]
theorem forkAt (p : Form E C j) (u : TermAt E a (Bin C)) (v : TermAt E b (Bin C))
    (t : TermAt E s (K Seq)) : TermAt E (atFork j C a b s) C :=
  constCaseAt p (atSeq p u (shift t)) (atSeq p v (shift t)) (entry t (start E))

theorem joinAt (p : Form E C j) (u : TermAt E a (Bin C)) (v : TermAt E b (Bin C)) :
    TermAt E (join j C a b) (Bin C) := by
  let l := stream E
  exact funLam l p (forkAt (p.wk l.drop) (u.pull l.drop) (v.pull l.drop) l.var)

theorem forkEq (p : Form E C j) (u : TermAt E a (Bin C)) (v : TermAt E b (Bin C))
    (h : Bool) (t : TermAt E s (K Seq)) :
    EqAt E (atFork j C a b (prepend (yesNo h) s)) (watch C s (if h then a else b)) C := by
  let l := shift (ready (bitYN E h) t)
  have k := constCaseEq p (atSeq p u l) (atSeq p v l) h (getHead (bitYN E h) t)
  refine k.thenEq ?_
  have r := getRest (bitYN E h) t
  cases h
  · exact arrowEq (stream E) p v.same l r
  · exact arrowEq (stream E) p u.same l r

theorem sectionEq (p : Form E C j) (u : TermAt E a (Bin C)) (v : TermAt E b (Bin C))
    (h : Bool) : EqAt E (half C h (join j C a b)) (if h then a else b) (Bin C) := by
  let l := stream E
  let r := l.drop
  let g := stream l.bind
  let t := forkAt ((p.wk r).wk g.drop) ((u.pull r).pull g.drop) ((v.pull r).pull g.drop) g.var
  let w := beta g ((p.wk r).wk g.drop) t (ready (bitYN _ h) l.var)
  have q := forkEq (p.wk r) (u.pull r) (v.pull r) h l.var
  have m := w.thenEq q
  have e := lamEq l (p.wk r) m
  cases h
  · exact e.thenEq (arrowEta l p v)
  · exact e.thenEq (arrowEta l p u)

end

end Annotated.Layered.StableTest.Width

end

/-! The common index of the small width, logic and tree. The
parameter keeps the dependent signatures of the general construction. -/
namespace Annotated.Layered.Ground

class Low [Book] (i : Nat) : Prop where
  zero : i = 0

variable [Book]
instance base : Low 0 := ⟨rfl⟩
instance (priority := low) depth (i : Nat) [l : Low i] : Deep i :=
  l.zero.symm ▸ shallow

end Annotated.Layered.Ground

set_option maxRecDepth 2500
set_option maxHeartbeats 480000

namespace Annotated.Layered.Ground.Width
open Annotated.Write hiding U
open Annotated.Layered.StableTest.Width (Bin bin join half halfAt joinAt sectionEq)
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J : Obj X} {i j k l : Nat}

section
/-! A position is the fibre over yes of a Boolean test. Both domain and fibres fit at level zero. -/
def Marks (_i : Nat) (C : Obj X) : Obj X := fun q => Bin C q ⟶ bool
def mark (_i : Nat) (C I a : Obj X) := call (Bin C) (K bool) I a
def test (i : Nat) (C I a : Obj X) : Obj X := fun q => ident 0 bool (mark i C I a q) yes
def checks (i : Nat) (C I : Obj X) :=
  funOf (Bin C) (K (U i)) (test i (C ∘ Prod.fst) (I ∘ Prod.fst) Prod.snd)
def field (i : Nat) (C I a : Obj X) := call (Bin C) (K (U i)) (checks i C I) a
def Slots (i : Nat) (C I : Obj X) : Obj X :=
  fun q => (sum i i (Bin C) (checks i C I) q).ty
def point (i : Nat) (C I a b : Obj X) : Obj X :=
  fun q => (sum i i (Bin C) (checks i C I) q).pair (a q) (b q)
def root (i : Nat) (C I a : Obj X) : Obj X :=
  fun q => (sum i i (Bin C) (checks i C I) q).fst (a q)
def key (i : Nat) (C I a : Obj X) : Obj X :=
  fun q => (sum i i (Bin C) (checks i C I) q).snd (a q)
def Rows (i : Nat) (C I : Obj X) : Obj X := fun q => Slots i C I q ⟶ Marks i C q
def row (i : Nat) (C I J a : Obj X) := call (Slots i C I) (Marks i C) J a

variable [WithComputation] [Low i]
variable (c₀ : Form E C i)
include c₀

omit [Low i] in
theorem marksAt : Form E (Marks i C) i := by
  have v := funSpace (bin c₀) (bit E)
  rw [Nat.max_eq_left (Nat.zero_le i)] at v
  exact v

variable (i₀ : TermAt E I (Marks i C))
include i₀

omit [Low i] in
theorem markAt (p : TermAt E a (Bin C)) : Bit E (mark i C I a) :=
  use (bin c₀) (bit E) i₀ p

theorem testAt (p : TermAt E a (Bin C)) : Form E (test i C I a) i :=
  by
    have z : Form E (test i C I a) 0 := idForm (bit E) (markAt c₀ i₀ p) (trueBit E)
    exact (congrArg (Form E (test i C I a)) (Low.zero (i:=i))).mpr z

theorem checksAt : TermAt E (checks i C I) (fun q => Bin C q ⟶ U i) :=
  funLam (bin c₀) (univ E i) (testAt (c₀.wk (bin c₀).drop) (i₀.pull (bin c₀).drop) (bin c₀).var)

theorem fieldTest (p : TermAt E a (Bin C)) : Same E (field i C I a) (test i C I a) i :=
  beta (bin c₀) (univ (bin c₀).bind i)
    (testAt (c₀.wk (bin c₀).drop) (i₀.pull (bin c₀).drop) (bin c₀).var) p

theorem fieldAt (p : TermAt E a (Bin C)) : Form E (field i C I a) i :=
  mapType (bin c₀) (checksAt c₀ i₀) p

theorem fieldEq (h : EqAt E a b (Bin C)) :
    Same E (field i C I a) (field i C I b) i :=
  imageSame (bin c₀) (checksAt c₀ i₀) h.first h

theorem slotsAt : Form E (Slots i C I) i := by
  have v := sumForm (bin c₀) (checksAt c₀ i₀)
  rw [Nat.max_self] at v
  exact v

theorem pointAt (p : TermAt E a (Bin C)) (t : TermAt E b (field i C I a)) :
    TermAt E (point i C I a b) (Slots i C I) := pack (bin c₀) (checksAt c₀ i₀) p t

theorem rootAt (p : TermAt E a (Slots i C I)) : TermAt E (root i C I a) (Bin C) :=
  proj₁ (bin c₀) (checksAt c₀ i₀) p
theorem keyAt (p : TermAt E a (Slots i C I)) :
    TermAt E (key i C I a) (field i C I (root i C I a)) :=
  proj₂ (bin c₀) (checksAt c₀ i₀) p

theorem rowAt (r : TermAt E J (Rows i C I)) (p : TermAt E a (Slots i C I)) :
    TermAt E (row i C I J a) (Marks i C) :=
  use (slotsAt c₀ i₀) (marksAt c₀) r p

theorem pointEq (e : EqAt E a s (Bin C)) (h : EqAt E b t (field i C I a)) :
    EqAt E (point i C I a b) (point i C I s t) (Slots i C I) := by
  let p := bin c₀
  let k := fieldAt (c₀.wk p.drop) (i₀.pull p.drop) p.var
  let r := p.drop.comp k.drop
  exact togetherBody p k e.first e.second e h.first (h.second.conv (fieldEq c₀ i₀ e)) h
    ((slotsAt c₀ i₀).wk r) (pointAt (c₀.wk r) (i₀.pull r) (p.var.pull k.drop) k.var)

theorem pointRestore (p : TermAt E a (Slots i C I)) :
    EqAt E (point i C I (root i C I a) (key i C I a)) a (Slots i C I) :=
  etaPair (bin c₀) (checksAt c₀ i₀) p

end

section
/-! The second list depends on the first reply, so recovering it also involves
substitution in the row code. -/
variable [WithComputation] [Low i] (c₀ : Form E C i)
include c₀

theorem slotsEq (h : EqAt E I J (Marks i C)) : Same E (Slots i C I) (Slots i C J) i := by
  let m := marksAt c₀
  exact sameFill m (slotsAt (c₀.wk m.drop) m.var) h.first h.second h

theorem change (h : EqAt E I J (Marks i C)) (e : EqAt E a s (Bin C)) :
    Same E (field i C I a) (field i C J s) i :=
by
  let m := marksAt c₀
  let p := (bin c₀).wk m.drop
  let r₁ := (Link.unit (GeneralIIR.Tight.Section.Arrow.refl E)).extend m h.first h.second h
  let r₂ := r₁.extend p e.first e.second e
  exact r₂.types (fieldAt (c₀.wk (m.drop.comp p.drop)) (m.var.pull p.drop) p.var)

theorem changePoint (h : EqAt E I J (Marks i C)) (e : EqAt E a s (Bin C))
    (r : EqAt E b t (field i C I a)) :
    EqAt E (point i C I a b) (point i C J s t) (Slots i C I) := by
  let m := marksAt c₀
  let p := (bin c₀).wk m.drop
  let q := m.drop.comp p.drop
  let g := fieldAt (c₀.wk q) (m.var.pull p.drop) p.var
  let k := q.comp g.drop
  let r₁ := (Link.unit (GeneralIIR.Tight.Section.Arrow.refl E)).extend m h.first h.second h
  let r₂ := r₁.extend p e.first e.second e
  let r₃ := r₂.extend g r.first (r.second.conv (change c₀ h e)) r
  let ix := m.var.pull (p.drop.comp g.drop)
  exact r₃.terms (slotsAt (c₀.wk k) ix)
    (pointAt (c₀.wk k) ix (p.var.pull g.drop) g.var)

variable (i₀ : TermAt E I (Marks i C)) (j₀ : TermAt E J (Rows i C I))
include i₀ j₀
theorem rowEq (e : EqAt E s t (Slots i C I)) :
    EqAt E (row i C I J s) (row i C I J t) (Marks i C) :=
  arrowEq (slotsAt c₀ i₀) (marksAt c₀) j₀.same e.first e

theorem shiftRow (e : EqAt E s t (Slots i C I)) :
    Same E (Slots i C (row i C I J s)) (Slots i C (row i C I J t)) i :=
  slotsEq c₀ (rowEq c₀ i₀ j₀ e)

end

end Annotated.Layered.Ground.Width

namespace Annotated.Layered.StableTest.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J : Obj X} {i j k l : Nat}

section
/-! A width is a family of small types. Its total space remains at level i+1. -/
def Marks (i : Nat) (C : Obj X) : Obj X := fun q => Bin C q ⟶ U i
def field (i : Nat) (C I a : Obj X) := call (Bin C) (K (U i)) I a
def Slots (i : Nat) (C I : Obj X) : Obj X :=
  fun q => (sum (i+1) i (Bin C) I q).ty
def point (i : Nat) (C I a b : Obj X) : Obj X :=
  fun q => (sum (i+1) i (Bin C) I q).pair (a q) (b q)
def root (i : Nat) (C I a : Obj X) : Obj X :=
  fun q => (sum (i+1) i (Bin C) I q).fst (a q)
def key (i : Nat) (C I a : Obj X) : Obj X :=
  fun q => (sum (i+1) i (Bin C) I q).snd (a q)
def Rows (i : Nat) (C I : Obj X) : Obj X := fun q => Slots i C I q ⟶ Marks i C q
def row (i : Nat) (C I J a : Obj X) := call (Slots i C I) (Marks i C) J a

variable [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1))
include c₀

theorem marksAt : Form E (Marks i C) (i+1) := by
  have v := funSpace (bin c₀) (univ E i)
  rw [Nat.max_self] at v
  exact v

variable (i₀ : TermAt E I (Marks i C))
include i₀

theorem fieldAt (p : TermAt E a (Bin C)) : Form E (field i C I a) i :=
  mapType (bin c₀) i₀ p

theorem fieldEq (h : EqAt E a b (Bin C)) :
    Same E (field i C I a) (field i C I b) i :=
  imageSame (bin c₀) i₀ h.first h

theorem slotsAt : Form E (Slots i C I) (i+1) := by
  have v := sumForm (bin c₀) i₀
  rw [Nat.max_eq_left (Nat.le_succ i)] at v
  exact v

theorem pointAt (p : TermAt E a (Bin C)) (t : TermAt E b (field i C I a)) :
    TermAt E (point i C I a b) (Slots i C I) := pack (bin c₀) i₀ p t

theorem rootAt (p : TermAt E a (Slots i C I)) : TermAt E (root i C I a) (Bin C) :=
  proj₁ (bin c₀) i₀ p
theorem keyAt (p : TermAt E a (Slots i C I)) :
    TermAt E (key i C I a) (field i C I (root i C I a)) :=
  proj₂ (bin c₀) i₀ p

theorem rowAt (r : TermAt E J (Rows i C I)) (p : TermAt E a (Slots i C I)) :
    TermAt E (row i C I J a) (Marks i C) :=
  use (slotsAt c₀ i₀) (marksAt c₀) r p

theorem pointEq (e : EqAt E a s (Bin C)) (h : EqAt E b t (field i C I a)) :
    EqAt E (point i C I a b) (point i C I s t) (Slots i C I) := by
  let p := bin c₀
  let k := fieldAt (c₀.wk p.drop) (i₀.pull p.drop) p.var
  let r := p.drop.comp k.drop
  exact togetherBody p k e.first e.second e h.first (h.second.conv (fieldEq c₀ i₀ e)) h
    ((slotsAt c₀ i₀).wk r) (pointAt (c₀.wk r) (i₀.pull r) (p.var.pull k.drop) k.var)

theorem pointRestore (p : TermAt E a (Slots i C I)) :
    EqAt E (point i C I (root i C I a) (key i C I a)) a (Slots i C I) :=
  etaPair (bin c₀) i₀ p

end

section
/-! Evaluate I at the left projection to obtain I′. Apply J to the left projection
paired with an element of I′, then evaluate at the right projection to get J′. The
dependent sum of I′ and J′ remains small. -/
def left (i : Nat) (C I z : Obj X) := field i C I (half C true z)
def start (i : Nat) (C I z a : Obj X) := point i C I (half C true z) a
def right (i : Nat) (C I J z a : Obj X) :=
  field i C (row i C I J (start i C I z a)) (half C false z)
def thread (i : Nat) (C I J z : Obj X) :=
  funOf (left i C I z) (K (U i))
    (right i (C ∘ Prod.fst) (I ∘ Prod.fst) (J ∘ Prod.fst) (z ∘ Prod.fst) Prod.snd)
def split (i : Nat) (C I J z : Obj X) :=
  sum i i (left i C I z) (thread i C I J z)
def bits (i : Nat) (C I J z : Obj X) : Obj X :=
  fun q => (split i C I J z q).ty
def net (i : Nat) (C I J : Obj X) :=
  funOf (Bin C) (K (U i))
    (bits i (C ∘ Prod.fst) (I ∘ Prod.fst) (J ∘ Prod.fst) Prod.snd)
def route (i : Nat) (C I J z t : Obj X) :=
  call (left i C I z) (K (U i)) (thread i C I J z) t

variable [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (i₀ : TermAt E I (Marks i C))
include c₀ i₀
theorem leftAt (h : TermAt E z (Bin C)) : Form E (left i C I z) i :=
  fieldAt c₀ i₀ (halfAt c₀ true h)
theorem startAt (h : TermAt E z (Bin C)) (a₀ : TermAt E a (left i C I z)) :
    TermAt E (start i C I z a) (Slots i C I) :=
  pointAt c₀ i₀ (halfAt c₀ true h) a₀

variable (j₀ : TermAt E J (Rows i C I))
include j₀

theorem rightAt (h : TermAt E z (Bin C)) (a₀ : TermAt E a (left i C I z)) :
    Form E (right i C I J z a) i :=
  fieldAt c₀ (rowAt c₀ i₀ j₀ (startAt c₀ i₀ h a₀)) (halfAt c₀ false h)

theorem threadAt (h : TermAt E z (Bin C)) :
    TermAt E (thread i C I J z) (fun x => left i C I z x ⟶ U i) := by
  let p := leftAt c₀ i₀ h
  let f := p.drop
  exact chooseType p (rightAt (c₀.wk f) (i₀.pull f) (j₀.pull f) (h.pull f) p.var)

theorem threadEq (h : TermAt E z (Bin C)) (a₀ : TermAt E a (left i C I z)) :
    Same E (route i C I J z a) (right i C I J z a) i := by
  let p := leftAt c₀ i₀ h
  let f := p.drop
  exact letType p (rightAt (c₀.wk f) (i₀.pull f) (j₀.pull f) (h.pull f) p.var) a₀

theorem bitsAt (h : TermAt E z (Bin C)) : Form E (bits i C I J z) i := by
  have p := sumForm (leftAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h)
  rw [Nat.max_self] at p
  exact p

theorem netAt : TermAt E (net i C I J) (Marks i C) := by
  let p := bin c₀
  let f := p.drop
  exact chooseType p (bitsAt (c₀.wk f) (i₀.pull f) (j₀.pull f) p.var)

theorem netEq (h : TermAt E z (Bin C)) :
    Same E (field i C (net i C I J) z) (bits i C I J z) i := by
  let p := bin c₀
  let f := p.drop
  exact letType p (bitsAt (c₀.wk f) (i₀.pull f) (j₀.pull f) p.var) h

end

section
/-! The second list depends on the first reply, so recovering it also involves
substitution in the row code. -/
variable [WithComputation] [Deep i] (c₀ : Form E C (i+1))
include c₀

theorem slotsEq (h : EqAt E I J (Marks i C)) : Same E (Slots i C I) (Slots i C J) (i+1) := by
  let m := marksAt c₀
  exact sameFill m (slotsAt (c₀.wk m.drop) m.var) h.first h.second h

theorem change (h : EqAt E I J (Marks i C)) (e : EqAt E a s (Bin C)) :
    Same E (field i C I a) (field i C J s) i :=
  arrowEq (bin c₀) (univ E i) h e.first e

theorem changePoint (h : EqAt E I J (Marks i C)) (e : EqAt E a s (Bin C))
    (r : EqAt E b t (field i C I a)) :
    EqAt E (point i C I a b) (point i C J s t) (Slots i C I) := by
  let m := marksAt c₀
  let p := (bin c₀).wk m.drop
  let q := m.drop.comp p.drop
  let g := fieldAt (c₀.wk q) (m.var.pull p.drop) p.var
  let k := q.comp g.drop
  let r₁ := (Link.unit (GeneralIIR.Tight.Section.Arrow.refl E)).extend m h.first h.second h
  let r₂ := r₁.extend p e.first e.second e
  let r₃ := r₂.extend g r.first (r.second.conv (change c₀ h e)) r
  let ix := m.var.pull (p.drop.comp g.drop)
  exact r₃.terms (slotsAt (c₀.wk k) ix)
    (pointAt (c₀.wk k) ix (p.var.pull g.drop) g.var)

variable (i₀ : TermAt E I (Marks i C)) (j₀ : TermAt E J (Rows i C I))
include i₀ j₀
theorem rowEq (e : EqAt E s t (Slots i C I)) :
    EqAt E (row i C I J s) (row i C I J t) (Marks i C) :=
  arrowEq (slotsAt c₀ i₀) (marksAt c₀) j₀.same e.first e

theorem shiftRow (e : EqAt E s t (Slots i C I)) :
    Same E (Slots i C (row i C I J s)) (Slots i C (row i C I J t)) (i+1) :=
  slotsEq c₀ (rowEq c₀ i₀ j₀ e)

end

section
/-! From any address in the combined list recover the outer address and the inner
address in its row. -/
def old (i : Nat) (C I J z t : Obj X) : Obj X :=
  fun q => (split i C I J z q).fst (t q)
def new (i : Nat) (C I J z t : Obj X) : Obj X :=
  fun q => (split i C I J z q).snd (t q)
def outerAt (i : Nat) (C I J z t : Obj X) : Obj X :=
  start i C I z (old i C I J z t)
def innerAt (i : Nat) (C I J z t : Obj X) : Obj X :=
  point i C (row i C I J (outerAt i C I J z t)) (half C false z) (new i C I J z t)
def outer (i : Nat) (C I J s : Obj X) :=
  outerAt i C I J (root i C (net i C I J) s) (key i C (net i C I J) s)
def inner (i : Nat) (C I J s : Obj X) :=
  innerAt i C I J (root i C (net i C I J) s) (key i C (net i C I J) s)

variable [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (i₀ : TermAt E I (Marks i C)) (j₀ : TermAt E J (Rows i C I))
include c₀ i₀ j₀

theorem oldAt (h : TermAt E z (Bin C)) (p : TermAt E t (bits i C I J z)) :
    TermAt E (old i C I J z t) (left i C I z) :=
  proj₁ (leftAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) p

theorem newAt (h : TermAt E z (Bin C)) (p : TermAt E t (bits i C I J z)) :
    TermAt E (new i C I J z t) (right i C I J z (old i C I J z t)) :=
  (proj₂ (leftAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) p).conv
    (threadEq c₀ i₀ j₀ h (oldAt c₀ i₀ j₀ h p))

theorem older (h : TermAt E z (Bin C)) (p : TermAt E t (bits i C I J z)) :
    TermAt E (outerAt i C I J z t) (Slots i C I) :=
  startAt c₀ i₀ h (oldAt c₀ i₀ j₀ h p)

theorem newer (h : TermAt E z (Bin C)) (p : TermAt E t (bits i C I J z)) :
    TermAt E (innerAt i C I J z t) (Slots i C (row i C I J (outerAt i C I J z t))) :=
  pointAt c₀ (rowAt c₀ i₀ j₀ (older c₀ i₀ j₀ h p)) (halfAt c₀ false h) (newAt c₀ i₀ j₀ h p)

theorem recoverOld (p : TermAt E s (Slots i C (net i C I J))) :
    TermAt E (outer i C I J s) (Slots i C I) := by
  let g := netAt c₀ i₀ j₀
  let r := rootAt c₀ g p
  exact older c₀ i₀ j₀ r ((keyAt c₀ g p).conv (netEq c₀ i₀ j₀ r))

theorem recoverNew (p : TermAt E s (Slots i C (net i C I J))) :
    TermAt E (inner i C I J s) (Slots i C (row i C I J (outer i C I J s))) := by
  let g := netAt c₀ i₀ j₀
  let r := rootAt c₀ g p
  exact newer c₀ i₀ j₀ r ((keyAt c₀ g p).conv (netEq c₀ i₀ j₀ r))

end

section
/-! Two given addresses in the same open context determine an address in the combined
list. -/
def center (i : Nat) (C I J a b : Obj X) :=
  join (i+1) C (root i C I a) (root i C (row i C I J a) b)
def mix (i : Nat) (C I J a b : Obj X) : Obj X :=
  fun q => (split i C I J (center i C I J a b) q).pair
    (key i C I a q) (key i C (row i C I J a) b q)
def zip (i : Nat) (C I J a b : Obj X) :=
  point i C (net i C I J) (center i C I J a b) (mix i C I J a b)

variable [WithComputation] [Deep i]

variable (c₀ : Form E C (i+1)) (i₀ : TermAt E I (Marks i C)) (j₀ : TermAt E J (Rows i C I))
  (p : TermAt E a (Slots i C I)) (q : TermAt E b (Slots i C (row i C I J a)))
include c₀ i₀ j₀ p q

theorem centered : TermAt E (center i C I J a b) (Bin C) :=
  joinAt c₀ (rootAt c₀ i₀ p) (rootAt c₀ (rowAt c₀ i₀ j₀ p) q)

theorem leftEq : EqAt E (half C true (center i C I J a b)) (root i C I a) (Bin C) :=
  sectionEq c₀ (rootAt c₀ i₀ p) (rootAt c₀ (rowAt c₀ i₀ j₀ p) q) true
theorem rightEq : EqAt E (half C false (center i C I J a b))
    (root i C (row i C I J a) b) (Bin C) :=
  sectionEq c₀ (rootAt c₀ i₀ p) (rootAt c₀ (rowAt c₀ i₀ j₀ p) q) false

theorem mixOne : TermAt E (key i C I a) (left i C I (center i C I J a b)) :=
  (keyAt c₀ i₀ p).conv (fieldEq c₀ i₀ (leftEq c₀ i₀ j₀ p q)).rev

theorem startEq : EqAt E (start i C I (center i C I J a b) (key i C I a))
    a (Slots i C I) :=
  (pointEq c₀ i₀ (leftEq c₀ i₀ j₀ p q) (mixOne c₀ i₀ j₀ p q).same).thenEq
    (pointRestore c₀ i₀ p)

theorem mixTwo : TermAt E (key i C (row i C I J a) b)
    (route i C I J (center i C I J a b) (key i C I a)) := by
  let s := threadEq c₀ i₀ j₀ (centered c₀ i₀ j₀ p q) (mixOne c₀ i₀ j₀ p q)
  let t := change c₀ (rowEq c₀ i₀ j₀ (startEq c₀ i₀ j₀ p q)) (rightEq c₀ i₀ j₀ p q)
  exact (keyAt c₀ (rowAt c₀ i₀ j₀ p) q).conv (s.thenEq t).rev

theorem mixAt : TermAt E (mix i C I J a b) (bits i C I J (center i C I J a b)) := by
  let h := centered c₀ i₀ j₀ p q
  exact pack (leftAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) (mixOne c₀ i₀ j₀ p q) (mixTwo c₀ i₀ j₀ p q)

theorem netPoint : TermAt E (mix i C I J a b)
    (field i C (net i C I J) (center i C I J a b)) :=
  (mixAt c₀ i₀ j₀ p q).conv (netEq c₀ i₀ j₀ (centered c₀ i₀ j₀ p q)).rev

theorem zipAt : TermAt E (zip i C I J a b) (Slots i C (net i C I J)) :=
  pointAt c₀ (netAt c₀ i₀ j₀) (centered c₀ i₀ j₀ p q) (netPoint c₀ i₀ j₀ p q)

end

end Annotated.Layered.StableTest.Width
