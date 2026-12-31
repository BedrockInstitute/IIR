module

public import IIR.Sites.Fields

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script
open GeneralIIR.Tight.Builder
variable [Book] {X Y : Type} {E : Base X} {F : Base Y}
  {i j l : Nat} {A B C P x y z e v u t a b c s f g d : Obj X}
set_option maxRecDepth 2800
set_option maxHeartbeats 500000

def tip (j : Nat) (A B z e : Obj X) := fun x => (bookAt j (A x) (B x)).stop (z x) (e x)
def ordinary (j : Nat) (A B d f : Obj X) := fun x => (bookAt j (A x) (B x)).arg (d x) (f x)
def branching (j : Nat) (A B d e f : Obj X) := fun x => (bookAt j (A x) (B x)).recField (d x) (e x) (f x)
def range (j : Nat) (A B d e : Obj X) := fun x => (bookAt j (A x) (B x)).results (d x) (e x)

namespace Plan
variable [Layered.Fits j] [Layered.Fits l] (p : Plan E j l A B P a b c)
include p

theorem atEnd (v : TermAt E z A) (w : TermAt E e (shell j A B z)) :
    EqAt E (read j l A B P a b c (tip j A B z e))
      (fun x => Labels.endValue (bookAt j (A x) (B x)) l (P x) (a x) (z x) (e x))
      (pos j l A B P (tip j A B z e)) := by
  let m := p.methods
  let i := slot m.m.par.I v
  let o := slot (m.m.par.out i) w
  let t := m.m.par.stop m.m.ready i o
  have h := Fixed.same (t := m.read t) (u := m.finish i o) (m.forEnd packLaws i o)
  rw [funext (m.spellRead t),funext (m.spellFinish i o)] at h
  exact h

theorem atArg (v : Form E d 0) (w : TermAt E f (fun x => d x ⟶ domain j A B x)) :
    EqAt E (read j l A B P a b c (ordinary j A B d f))
      (fun x => Labels.argValue (bookAt j (A x) (B x)) l (P x) (a x) (b x) (c x) (d x) (f x))
      (pos j l A B P (ordinary j A B d f)) := by
  let m := p.methods
  let i := Fixed.ty v
  let o := slot (i.arrow m.m.sig) w
  let t := m.m.par.arg m.m.ready i o
  have h := Fixed.same (t := m.read t) (u := m.plain i o) (m.forArg packLaws i o)
  rw [funext (m.spellRead t),funext (m.spellPlain i o)] at h
  exact h

theorem atRec (v : Form E d 0) (k : TermAt E e (fun x => d x ⟶ A x))
    (w : TermAt E f (fun x => range j A B d e x ⟶ domain j A B x)) :
    EqAt E (read j l A B P a b c (branching j A B d e f))
      (fun x => Labels.recValue (bookAt j (A x) (B x)) l (P x) (a x) (b x) (c x) (d x) (e x) (f x))
      (pos j l A B P (branching j A B d e f)) := by
  let m := p.methods
  let i := Fixed.ty v
  let t := slot (m.m.par.maps i) k
  let o := slot ((m.m.par.outputs i t).arrow m.m.sig) w
  let s := m.m.par.recField m.m.ready i t o
  have h := Fixed.same (t := m.read s) (u := m.recursive i t o) (m.forRec packLaws i t o)
  rw [funext (m.spellRead s),funext (m.spellLater i t o)] at h
  exact h

end Plan

end Annotated.Layered.Tall

set_option maxRecDepth 3000
set_option maxHeartbeats 570000
namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {m : Y → X} {n : Z → Y}
  {i j l k : Nat} {A B C P x y z e v u t a b c s f g d o : Obj X}

section
/-! A term together with the level of its type. A telescope can then be
peeled using a judgmental equality at every argument. -/
structure Check (E : Base X) (t A : Obj X) (i : Nat) : Prop where
  ty : Form E A i
  tm : TermAt E t A

namespace Check
variable {D T : Family X}
theorem bind (p : Form E A i) (u : Check p.bind D T j) :
    Check E (abs A T D) (prod A T) (max i j) :=
  ⟨makePi p u.ty,lambda p u.ty u.tm⟩

theorem step (p : Form E A i) (u : Check p.bind D T j)
    (w : EqAt E f (abs A T D) (prod A T)) (h : TermAt E a A) :
    EqAt E (act A T f a) (fill D a) (fill T a) :=
  (applyEq p u.ty w h h.same).thenEq (beta p u.ty u.tm h)

theorem enter (p : Form E A i) (u : Check p.bind D T j) (h : TermAt E a A) :
    EqAt E (act A T (abs A T D) a) (fill D a) (fill T a) :=
  beta p u.ty u.tm h
end Check

theorem idle (E : Base X) : Arrow E E id := ⟨fun p => p,fun r => r⟩

structure Actions where
  stop : Term → Term → Term
  arg : Term → Term → Term → Term
  rec' : Term → Term → Term → Term → Term

namespace Actions
variable (R : Actions) (p : Params) (l : Nat) (P : Term)
def atEnd (z : Term) := lam (p.output z) (Labels.stopPart p l P z) (R.stop z)
def done := lam p.I (Labels.noField p l P) (R.atEnd p l P)

def useArg (d f : Term) :=
  fn (Labels.sides p l P d f) (Labels.atSig p l P (p.arg d f)) (R.arg d f)
def atArg (d : Term) := lam (d ⟶ p.sig) (Labels.ordinary p l P d) (R.useArg p l P d)
def normal := lam (U p.r.i) (Labels.oneField p l P) (R.atArg p l P)

def useRec (d e f : Term) :=
  fn (Labels.sides p l P (p.results d e) f) (Labels.atSig p l P (p.recField d e f)) (R.rec' d e f)
def withRec (d e : Term) :=
  lam (p.results d e ⟶ p.sig) (Labels.recursive p l P d e) (R.useRec p l P d e)
def atRec (d : Term) := lam (d ⟶ p.I) (Labels.tail p l P d) (R.withRec p l P d)
def later := lam (U p.r.i) (Labels.extension p l P) (R.atRec p l P)

def fold (s : Term) := Labels.read p l P (R.done p l P) (R.normal p l P) (R.later p l P) s
def calls (d f : Term) := Labels.descend p l P (R.done p l P) (R.normal p l P) (R.later p l P) d f
end Actions

def via (j l : Nat) (A B P : Obj X) (R : X → Actions) (s : Obj X) :=
  fun x => (R x).fold (bookAt j (A x) (B x)) l (P x) (s x)
def rays (j l : Nat) (A B P : Obj X) (R : X → Actions) (d f : Obj X) :=
  fun x => (R x).calls (bookAt j (A x) (B x)) l (P x) (d x) (f x)
def line (j l : Nat) (A B P d f : Obj X) :=
  fun x => Labels.sides (bookAt j (A x) (B x)) l (P x) (d x) (f x)

structure Steps (E : Base X) (j l : Nat) (A B P : Obj X) (R : X → Actions) : Prop where
  frame : Scheme E (quoteRank j) A B
  fam : TermAt E P (fun x => domain j A B x ⟶ U l)
  done : ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃z o : Obj Y⦄,
    Arrow F E m → TermAt F z (A ∘ m) → TermAt F o (shell j (A ∘ m) (B ∘ m) z) →
    TermAt F (fun y => (R (m y)).stop (z y) (o y))
      (pos j l (A ∘ m) (B ∘ m) (P ∘ m) (tip j (A ∘ m) (B ∘ m) z o))
  arg : ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃d f v : Obj Y⦄,
    Arrow F E m → Form F d 0 → TermAt F f (fun y => d y ⟶ domain j (A ∘ m) (B ∘ m) y) →
    TermAt F v (line j l (A ∘ m) (B ∘ m) (P ∘ m) d f) →
    TermAt F (fun y => (R (m y)).arg (d y) (f y) (v y))
      (pos j l (A ∘ m) (B ∘ m) (P ∘ m) (ordinary j (A ∘ m) (B ∘ m) d f))
  rec' : ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃d e f v : Obj Y⦄,
    Arrow F E m → Form F d 0 → TermAt F e (fun y => d y ⟶ A (m y)) →
    TermAt F f (fun y => range j (A ∘ m) (B ∘ m) d e y ⟶ domain j (A ∘ m) (B ∘ m) y) →
    TermAt F v (line j l (A ∘ m) (B ∘ m) (P ∘ m) (range j (A ∘ m) (B ∘ m) d e) f) →
    TermAt F (fun y => (R (m y)).rec' (d y) (e y) (f y) (v y))
      (pos j l (A ∘ m) (B ∘ m) (P ∘ m) (branching j (A ∘ m) (B ∘ m) d e f))

namespace Steps
variable {R : X → Actions} (h : Steps E j l A B P R)
include h
theorem pull (w : Arrow F E m) : Steps F j l (A ∘ m) (B ∘ m) (P ∘ m) (R ∘ m) where
  frame := h.frame.pull w
  fam := h.fam.pull w
  done := fun _ _ _ _ _ p => h.done (w.comp p)
  arg := fun _ _ _ _ _ _ p => h.arg (w.comp p)
  rec' := fun _ _ _ _ _ _ _ p => h.rec' (w.comp p)
end Steps

end

namespace Steps
variable [Layered.Fits j] [Layered.Fits l] {R : X → Actions} (h : Steps E j l A B P R)
include h

section
theorem result (w : TermAt E s (domain j A B)) : Form E (pos j l A B P s) l :=
  mapType h.frame.sig h.fam w

theorem branches (p : Form E d i) (w : TermAt E f (fun x => d x ⟶ domain j A B x)) :
    Form E (line j l A B P d f) (max i l) :=
  makePi p ((h.pull p.drop).result (use (p.wk p.drop) (h.frame.sig.wk p.drop)
    (w.pull p.drop) p.var))

theorem doneEntry (w : TermAt E z A) (v : TermAt E o (shell j A B z)) :
    Check E (fun x => (R x).stop (z x) (o x))
      (pos j l A B P (tip j A B z o)) l :=
  ⟨h.result (h.frame.stop w v),h.done (idle E) w v⟩

theorem doneRow (w : TermAt E z A) :
    Check E (fun x => (R x).atEnd (bookAt j (A x) (B x)) l (P x) (z x))
      (fun x => Labels.noField (bookAt j (A x) (B x)) l (P x) (z x)) (max j l) :=
  let q := h.frame.output w
  Check.bind q ((h.pull q.drop).doneEntry (w.pull q.drop) q.var)

theorem doneCheck :
    Check E (fun x => (R x).done (bookAt j (A x) (B x)) l (P x))
      (fun x => Labels.ending (bookAt j (A x) (B x)) l (P x)) (max j (max j l)) :=
  Check.bind h.frame.ty ((h.pull h.frame.ty.drop).doneRow h.frame.ty.var)

theorem doneRed (w : TermAt E z A) (v : TermAt E o (shell j A B z)) :
    EqAt E (fun x => Labels.endValue (bookAt j (A x) (B x)) l (P x)
      ((R x).done (bookAt j (A x) (B x)) l (P x)) (z x) (o x))
      (fun x => (R x).stop (z x) (o x)) (pos j l A B P (tip j A B z o)) := by
  let u := h.frame.ty
  let q := h.frame.output w
  have e := Check.enter u ((h.pull u.drop).doneRow u.var) w
  exact Check.step q ((h.pull q.drop).doneEntry (w.pull q.drop) q.var) e v

end

section
theorem argEntry (p : Form E d 0) (w : TermAt E f (fun x => d x ⟶ domain j A B x))
    (u : TermAt E v (line j l A B P d f)) :
    Check E (fun x => (R x).arg (d x) (f x) (v x))
      (pos j l A B P (ordinary j A B d f)) l :=
  ⟨h.result (h.frame.arg p w),h.arg (idle E) p w u⟩

theorem argRow (p : Form E d 0) (w : TermAt E f (fun x => d x ⟶ domain j A B x)) :
    Check E (fun x => (R x).useArg (bookAt j (A x) (B x)) l (P x) (d x) (f x))
      (fun x => Labels.ordinary (bookAt j (A x) (B x)) l (P x) (d x) (f x)) (max (max 0 l) l) :=
  let q := h.branches p w
  Check.bind q ((h.pull q.drop).argEntry (p.wk q.drop) (w.pull q.drop) q.var)

theorem argGroup (p : Form E d 0) :
    Check E (fun x => (R x).atArg (bookAt j (A x) (B x)) l (P x) (d x))
      (fun x => Labels.oneField (bookAt j (A x) (B x)) l (P x) (d x))
      (max (max 0 (quoteRank j).sig) (max (max 0 l) l)) :=
  let q := funSpace p h.frame.sig
  Check.bind q ((h.pull q.drop).argRow (p.wk q.drop) q.var)

theorem argCheck :
    Check E (fun x => (R x).normal (bookAt j (A x) (B x)) l (P x))
      (fun x => Labels.immediate (bookAt j (A x) (B x)) l (P x))
      (max 1 (max (max 0 (quoteRank j).sig) (max (max 0 l) l))) :=
  let q := univ E 0
  Check.bind q ((h.pull q.drop).argGroup q.var)

theorem argRed (p : Form E d 0) (w : TermAt E f (fun x => d x ⟶ domain j A B x))
    (u : TermAt E v (line j l A B P d f)) :
    EqAt E (fun x =>
      let o := bookAt j (A x) (B x)
      let z := app (U 0) (Labels.oneField o l (P x)) ((R x).normal o l (P x)) (d x)
      let t := app (d x ⟶ o.sig) (Labels.ordinary o l (P x) (d x)) z (f x)
      val (Labels.sides o l (P x) (d x) (f x)) (Labels.atSig o l (P x) (o.arg (d x) (f x))) t (v x))
      (fun x => (R x).arg (d x) (f x) (v x)) (pos j l A B P (ordinary j A B d f)) := by
  let a := univ E 0
  let b := funSpace p h.frame.sig
  let q := h.branches p w
  have e := Check.enter a ((h.pull a.drop).argGroup a.var) p
  have g := Check.step b ((h.pull b.drop).argRow (p.wk b.drop) b.var) e w
  exact Check.step q ((h.pull q.drop).argEntry (p.wk q.drop) (w.pull q.drop) q.var) g u

end

end Steps

section
def callRec (p : Params) (l : Nat) (P c d e f v : Term) :=
  let t := app (U p.r.i) (Labels.extension p l P) c d
  let u := app (d ⟶ p.I) (Labels.tail p l P d) t e
  let z := app (p.results d e ⟶ p.sig) (Labels.recursive p l P d e) u f
  val (Labels.sides p l P (p.results d e) f) (Labels.atSig p l P (p.recField d e f)) z v

def rowLevel (j l : Nat) := max (max (max 0 j) l) l
def fieldsLevel (j l : Nat) := max (max (max 0 j) (quoteRank j).sig) (rowLevel j l)
def recLevel (j l : Nat) := max (max 0 j) (fieldsLevel j l)

namespace Steps
variable [Layered.Fits j] [Layered.Fits l] {R : X → Actions} (h : Steps E j l A B P R)
include h

theorem recEntry (p : Form E d 0) (t : TermAt E e (fun x => d x ⟶ A x))
    (w : TermAt E f (fun x => range j A B d e x ⟶ domain j A B x))
    (u : TermAt E v (line j l A B P (range j A B d e) f)) :
    Check E (fun x => (R x).rec' (d x) (e x) (f x) (v x))
      (pos j l A B P (branching j A B d e f)) l :=
  ⟨h.result (h.frame.recField p t w),h.rec' (idle E) p t w u⟩

theorem recRow (p : Form E d 0) (t : TermAt E e (fun x => d x ⟶ A x))
    (w : TermAt E f (fun x => range j A B d e x ⟶ domain j A B x)) :
    Check E (fun x => (R x).useRec (bookAt j (A x) (B x)) l (P x) (d x) (e x) (f x))
      (fun x => Labels.recursive (bookAt j (A x) (B x)) l (P x) (d x) (e x) (f x)) (rowLevel j l) :=
  let q := h.branches (h.frame.results p t) w
  Check.bind q ((h.pull q.drop).recEntry (p.wk q.drop) (t.pull q.drop) (w.pull q.drop) q.var)

theorem recGroup (p : Form E d 0) (t : TermAt E e (fun x => d x ⟶ A x)) :
    Check E (fun x => (R x).withRec (bookAt j (A x) (B x)) l (P x) (d x) (e x))
      (fun x => Labels.tail (bookAt j (A x) (B x)) l (P x) (d x) (e x)) (fieldsLevel j l) :=
  let q := funSpace (h.frame.results p t) h.frame.sig
  Check.bind q ((h.pull q.drop).recRow (p.wk q.drop) (t.pull q.drop) q.var)

theorem recPart (p : Form E d 0) :
    Check E (fun x => (R x).atRec (bookAt j (A x) (B x)) l (P x) (d x))
      (fun x => Labels.extension (bookAt j (A x) (B x)) l (P x) (d x)) (recLevel j l) :=
  let q := funSpace p h.frame.ty
  Check.bind q ((h.pull q.drop).recGroup (p.wk q.drop) q.var)

theorem recCheck :
    Check E (fun x => (R x).later (bookAt j (A x) (B x)) l (P x))
      (fun x => Labels.later (bookAt j (A x) (B x)) l (P x)) (max 1 (recLevel j l)) :=
  let q := univ E 0
  Check.bind q ((h.pull q.drop).recPart q.var)

theorem recRed (p : Form E d 0) (t : TermAt E e (fun x => d x ⟶ A x))
    (w : TermAt E f (fun x => range j A B d e x ⟶ domain j A B x))
    (u : TermAt E v (line j l A B P (range j A B d e) f)) :
    EqAt E (fun x =>
      let o := bookAt j (A x) (B x)
      callRec o l (P x) ((R x).later o l (P x)) (d x) (e x) (f x) (v x))
      (fun x => (R x).rec' (d x) (e x) (f x) (v x)) (pos j l A B P (branching j A B d e f)) := by
  let a := univ E 0
  let b := funSpace p h.frame.ty
  let c := funSpace (h.frame.results p t) h.frame.sig
  let q := h.branches (h.frame.results p t) w
  have j1 := Check.enter a ((h.pull a.drop).recPart a.var) p
  have j2 := Check.step b ((h.pull b.drop).recGroup (p.wk b.drop) b.var) j1 t
  have j3 := Check.step c ((h.pull c.drop).recRow (p.wk c.drop) (t.pull c.drop) c.var) j2 w
  exact Check.step q ((h.pull q.drop).recEntry
    (p.wk q.drop) (t.pull q.drop) (w.pull q.drop) q.var) j3 u

end Steps

end

namespace Steps
variable [Layered.Fits j] [Layered.Fits l] {R : X → Actions} (h : Steps E j l A B P R)
include h

theorem plan : Plan E j l A B P
    (fun x => (R x).done (bookAt j (A x) (B x)) l (P x))
    (fun x => (R x).normal (bookAt j (A x) (B x)) l (P x))
    (fun x => (R x).later (bookAt j (A x) (B x)) l (P x)) :=
  ⟨h.frame,h.fam,h.doneCheck.tm,h.argCheck.tm,h.recCheck.tm⟩

theorem viaAt (w : TermAt E s (domain j A B)) :
    TermAt E (via j l A B P R s) (pos j l A B P s) :=
  h.plan.typed w

theorem rayAt (p : Form E d i) (w : TermAt E f (fun x => d x ⟶ domain j A B x)) :
    TermAt E (rays j l A B P R d f) (line j l A B P d f) :=
  let k := h.pull p.drop
  let g := use (p.wk p.drop) k.frame.sig (w.pull p.drop) p.var
  lambda p (k.result g) (k.viaAt g)

theorem rayRed (p : Form E d i) (w : TermAt E f (fun x => d x ⟶ domain j A B x))
    (t : TermAt E a d) :
    EqAt E (act d (fun y => Labels.atSig (bookAt j (A y.1) (B y.1)) l (P y.1)
        (val (d y.1) (domain j A B y.1) (f y.1) y.2)) (rays j l A B P R d f) a)
      (via j l A B P R (call d (domain j A B) f a))
      (pos j l A B P (call d (domain j A B) f a)) :=
  let k := h.pull p.drop
  let g := use (p.wk p.drop) k.frame.sig (w.pull p.drop) p.var
  beta p (k.result g) (k.viaAt g) t

theorem atStop (w : TermAt E z A) (v : TermAt E o (shell j A B z)) :
    EqAt E (via j l A B P R (tip j A B z o))
      (fun x => (R x).stop (z x) (o x)) (pos j l A B P (tip j A B z o)) :=
  (h.plan.atEnd w v).thenEq (h.doneRed w v)

theorem atArg (p : Form E d 0) (w : TermAt E f (fun x => d x ⟶ domain j A B x)) :
    EqAt E (via j l A B P R (ordinary j A B d f))
      (fun x => (R x).arg (d x) (f x) (rays j l A B P R d f x))
      (pos j l A B P (ordinary j A B d f)) :=
  (h.plan.atArg p w).thenEq (h.argRed p w (h.rayAt p w))

theorem atRec (p : Form E d 0) (t : TermAt E e (fun x => d x ⟶ A x))
    (w : TermAt E f (fun x => range j A B d e x ⟶ domain j A B x)) :
    EqAt E (via j l A B P R (branching j A B d e f))
      (fun x => (R x).rec' (d x) (e x) (f x) (rays j l A B P R (range j A B d e) f x))
      (pos j l A B P (branching j A B d e f)) :=
  (h.plan.atRec p t w).thenEq (h.recRed p t w (h.rayAt (h.frame.results p t) w))

end Steps

section
def cell (i j : Nat) (A : Term) (D : Term → Term) : SumTy := ⟨i,j,A,fn A (U j) D⟩
def box (i j : Nat) (A : Obj X) (D : Family X) := fun x => cell i j (A x) (fun a => D (x,a))
def carrier (i j : Nat) (A : Obj X) (D : Family X) := fun x => (box i j A D x).ty
def pair (i j : Nat) (A : Obj X) (D : Family X) (a b : Obj X) :=
  fun x => (box i j A D x).pair (a x) (b x)
def fst (i j : Nat) (A : Obj X) (D : Family X) (v : Obj X) :=
  fun x => (box i j A D x).fst (v x)
def snd (i j : Nat) (A : Obj X) (D : Family X) (v : Obj X) :=
  fun x => (box i j A D x).snd (v x)

structure Cell (E : Base X) (i j : Nat) (A : Obj X) (D : Family X) : Prop where
  base : Form E A i
  tail : Form base.bind D j

namespace Cell
variable {D : Family X} (p : Cell E i j A D)
include p
theorem pull (q : Arrow F E m) :
    Cell F i j (A ∘ m) (fun y => D (m y.1,y.2)) :=
  ⟨p.base.wk q,p.tail.wk (q.pair p.base)⟩

variable [Fits i] [Fits j]

theorem form : Form E (carrier i j A D) (max i j) :=
  sumForm p.base (chooseType p.base p.tail)

theorem packAt (h : TermAt E a A) (w : TermAt E b (fill D a)) :
    TermAt E (pair i j A D a b) (carrier i j A D) :=
  pack p.base (chooseType p.base p.tail) h (w.conv (letType p.base p.tail h).rev)

theorem before (u : TermAt E v (carrier i j A D)) :
    TermAt E (fst i j A D v) A :=
  proj₁ p.base (chooseType p.base p.tail) u

theorem after (u : TermAt E v (carrier i j A D)) :
    TermAt E (snd i j A D v) (fill D (fst i j A D v)) :=
  (proj₂ p.base (chooseType p.base p.tail) u).conv (letType p.base p.tail (p.before u))

theorem rebuild (u : TermAt E v (carrier i j A D)) :
    EqAt E (pair i j A D (fst i j A D v) (snd i j A D v)) v (carrier i j A D) :=
  etaPair p.base (chooseType p.base p.tail) u

theorem beforeEq (h : TermAt E a A) (w : TermAt E b (fill D a))
    (eq : EqAt E v (pair i j A D a b) (carrier i j A D)) :
    EqAt E (fst i j A D v) a A := by
  let s := p.form
  have z := (p.pull s.drop).before s.var
  exact (sameBody s (p.base.wk s.drop) z eq.first eq.second eq).thenEq
    (firstBeta p.base (chooseType p.base p.tail) h (w.conv (letType p.base p.tail h).rev))

theorem afterEq (h : TermAt E a A) (w : TermAt E b (fill D a))
    (eq : EqAt E v (pair i j A D a b) (carrier i j A D)) :
    EqAt E (snd i j A D v) b (fill D a) := by
  let s := p.form
  let p' := p.pull s.drop
  have r := p'.before s.var
  have k := p'.after s.var
  have z := sameBody s (specialize p'.base p'.tail r) k eq.first eq.second eq
  have e := sameFill p.base p.tail (p.before eq.first) h (p.beforeEq h w eq)
  exact (z.conv e).thenEq
    ((secondBeta p.base (chooseType p.base p.tail) h (w.conv (letType p.base p.tail h).rev)).conv
      (letType p.base p.tail h))

theorem pairEq {a' b' : Obj X} (h : TermAt E a A) (h' : TermAt E a' A)
    (w : TermAt E b (fill D a)) (w' : TermAt E b' (fill D a'))
    (ea : EqAt E a a' A) (eb : EqAt E b b' (fill D a)) :
    EqAt E (pair i j A D a b) (pair i j A D a' b') (carrier i j A D) := by
  let r := p.base
  let s := p.tail
  have cap := (p.pull (r.drop.comp s.drop)).packAt (r.var.pull s.drop) s.var
  have k := (Link.unit (idle E)).extend r h h' ea
  exact (k.extend s w w' eb).terms (p.form.wk (r.drop.comp s.drop)) cap
end Cell

end

section
class Raised (j : Nat) : Prop where
  high : 1 ≤ j
instance raised (i : Nat) : Raised (i + 1) := ⟨Nat.succ_le_succ (Nat.zero_le i)⟩

omit [Book] in
theorem sigRank (j : Nat) [Raised j] : (quoteRank j).sig = j := by
  have e := Raised.high (j := j)
  change max (max 1 j) j = j
  omega

structure Spec (j : Nat) where
  A : Term
  B : Term

namespace Spec
variable (p : Spec j)
def parent := bookAt j p.A p.B
def sig := p.parent.sig
def map (d : Term) := d ⟶ p.A
def field (a : Term) := p.parent.output a
def out (d e : Term) := p.parent.results d e
def row (d : Term) := cell j j (p.map d) (fun e => p.out d e ⟶ p.sig)
def package := cell 1 j (U 0) (fun d => (p.row d).ty)
def record (d e f : Term) := p.package.pair d ((p.row d).pair e f)
def defaultMap := fn falsehood p.A (blast j p.A)
def empty (s : Term) :=
  p.record falsehood p.defaultMap (fn (p.out falsehood p.defaultMap) p.sig (fun _ => s))
def fields : Actions :=
  ⟨fun z o => p.empty (p.parent.stop z o),fun d f _ => p.empty (p.parent.arg d f),
    fun d e f _ => p.record d e f⟩
def ready := fn p.sig (U j) (fun _ => p.package.ty)
def unwrap (s : Term) := p.fields.fold p.parent j p.ready s
def width (s : Term) := p.package.fst (p.unwrap s)
def content (s : Term) := p.package.snd (p.unwrap s)
def stamp (s : Term) := (p.row (p.width s)).fst (p.content s)
def nodes (s : Term) := (p.row (p.width s)).snd (p.content s)
def branch (s : Term) := p.out (p.width s) (p.stamp s)
def next (s u : Term) := val (p.branch s) p.sig (p.nodes s) u
end Spec

abbrev FamilyAt (j : Nat) (A B : Obj X) := fun x => (⟨A x,B x⟩ : Spec j)
def base (S : X → Spec j) := fun x => (S x).A
def fib (S : X → Spec j) := fun x => (S x).B
def tree (S : X → Spec j) := fun x => (S x).sig

structure TypedFamily (E : Base X) (S : X → Spec j) : Prop where
  top : Form E (base S) j
  functions : TermAt E (fib S) (fun x => (S x).A ⟶ U j)

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S)
include p

theorem pull (w : Arrow F E m) : TypedFamily F (S ∘ m) := ⟨p.top.wk w,p.functions.pull w⟩

theorem scheme : Scheme E (quoteRank j) (base S) (fib S) := Scheme.full 0 p.top p.functions

theorem sig [Raised j] [Fits j] : Form E (tree S) j := p.scheme.sig.level (sigRank j)

theorem maps (u : Form E d 0) :
    Form E (fun x => (S x).map (d x)) j :=
  (funSpace u p.top).level (Nat.zero_max j)

variable [Fits j]
theorem send (u : TermAt E a (base S)) : Form E (fun x => (S x).field (a x)) j :=
  mapType p.top p.functions u

theorem out (u : Form E d 0) (v : TermAt E e (fun x => (S x).map (d x))) :
    Form E (fun x => (S x).out (d x) (e x)) j :=
  (p.scheme.results u v).level (Nat.zero_max j)
end TypedFamily

end

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S)
include p
variable [Raised j] [Fits j]

theorem row (h : Form E d 0) :
    Cell E j j (fun x => (S x).map (d x))
      (fun x => (S x.1).out (d x.1) x.2 ⟶ (S x.1).sig) := by
  let a := p.maps h
  let b := (p.pull a.drop).out (h.wk a.drop) a.var
  exact ⟨a,(funSpace b (p.sig.wk a.drop)).level (Nat.max_self j)⟩

theorem package : Cell E 1 j (K (U 0)) (fun x => ((S x.1).row x.2).ty) :=
  let a := univ E 0
  ⟨a,((p.pull a.drop).row a.var).form.level (Nat.max_self j)⟩

theorem book : Form E (fun x => (S x).package.ty) j :=
  p.package.form.level (Nat.max_eq_right Raised.high)

theorem put (h : Form E d 0) (k : TermAt E e (fun x => (S x).map (d x)))
    (w : TermAt E f (fun x => (S x).out (d x) (e x) ⟶ (S x).sig)) :
    TermAt E (fun x => (S x).record (d x) (e x) (f x)) (fun x => (S x).package.ty) :=
  p.package.packAt h ((p.row h).packAt k w)

theorem change (w : TermAt E s (tree S)) :
    Same E (pos j j (base S) (fib S) (fun x => (S x).ready) s)
      (fun x => (S x).package.ty) j :=
  constBeta p.sig w p.book

variable [Charged 0]

theorem omitAt (w : TermAt E s (tree S)) :
    TermAt E (fun x => (S x).empty (s x)) (fun x => (S x).package.ty) := by
  let a := absurdForm E
  have k := funLam a p.top (blastAt (p.top.wk a.drop) a.var)
  let b := p.out a k
  exact p.put a k (funLam b p.sig (w.pull b.drop))

theorem recordAt : Steps E j j (base S) (fib S) (fun x => (S x).ready) (fun x => (S x).fields) := by
  refine ⟨p.scheme,constant p.sig p.book,?_,?_,?_⟩
  · intro Y F m z o q h k
    let u := p.pull q
    let t := u.scheme.stop h k
    exact (u.omitAt t).conv (u.change t).rev
  · intro Y F m d f v q h k _
    let u := p.pull q
    let t := u.scheme.arg h k
    exact (u.omitAt t).conv (u.change t).rev
  · intro Y F m d e f v q h k w _
    let u := p.pull q
    let t := u.scheme.recField h k w
    exact (u.put h k w).conv (u.change t).rev

theorem unwrap (w : TermAt E s (tree S)) :
    TermAt E (fun x => (S x).unwrap (s x)) (fun x => (S x).package.ty) :=
  (p.recordAt.viaAt w).conv (p.change w)

theorem expansion (h : Form E d 0) (k : TermAt E e (fun x => (S x).map (d x)))
    (w : TermAt E f (fun x => (S x).out (d x) (e x) ⟶ (S x).sig)) :
    EqAt E (fun x => (S x).unwrap ((S x).parent.recField (d x) (e x) (f x)))
      (fun x => (S x).record (d x) (e x) (f x)) (fun x => (S x).package.ty) :=
  (p.recordAt.atRec h k w).conv (p.change (p.scheme.recField h k w))

end TypedFamily

end Annotated.Layered.Tall
