module

public import IIR.MahloStep.Readback

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3000
set_option maxHeartbeats 570000
namespace Annotated.Layered.Nova
open Annotated.Layered.Tall hiding blast blastAt
variable [Vacuum]
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {w : Y → X}
  {i j l k : Nat} {A B C P n m r h ξ η x y z e v u t a b c s f g d o : Obj X}

namespace Bud
variable {S : X → Spec j} (p : Bud E S a f)
include p
variable [Raised j] [Fits j] [WithVacuum]

theorem zeroAt :
    TermAt E (K (star 0)) (width S (plant S a f)) :=
  (sole E 0).conv p.slice.widthEq.rev

theorem initial (e : EqAt E (K (star 0)) u (K (unit 0))) :
    EqAt E (labelAt S (plant S a f) u) a (base S) :=
  let k := one E 0
  (arrowAlong p.slice.widthEq.rev p.slab.top.same p.slice.tagEq.rev e).rev.thenEq
    (beta k (p.slab.top.wk k.drop) (p.here.pull k.drop) (sole E 0))

theorem outgoing :
    Same E (arms S (plant S a f)) (rootChoice S a) (max 0 j) :=
  by
    rw [Nat.zero_max]
    have w := p.slab.gardenEq p.here
    rw [Nat.zero_max] at w
    exact p.slice.armsEq.thenEq w

theorem sendAt :
    TermAt E (spread S a) (fun x =>
      (S x).field (labelAt S (plant S a f) (K (star 0)) x) ⟶ arms S (plant S a f) x) := by
  let t := p.slab.brief (p.initial (sole E 0).same)
  exact (p.slab.spreadReady p.here).tm.conv (funEq t.first t p.outgoing).rev

theorem marked : TermAt E (mark S a f) (front S (plant S a f)) :=
  (p.slab.gate p.planted).packAt p.zeroAt p.sendAt

theorem head (r : EqAt E u (mark S a f) (front S (plant S a f))) :
    EqAt E (addr S (plant S a f) u) a (base S) :=
  p.initial (((p.slab.gate p.planted).beforeEq p.zeroAt p.sendAt r).conv p.slice.widthEq).rev

theorem touchEq (r : EqAt E u (mark S a f) (front S (plant S a f))) (v : TermAt E b (field S a)) :
    EqAt E (touch S (plant S a f) u b) (seed S a b) (garden S a) := by
  let h := p.slab.brief (p.head r)
  let w := p.slab.brief (p.initial (sole E 0).same)
  let g := ((p.slab.gate p.planted).afterEq p.zeroAt p.sendAt r).conv (funEq w.first w p.outgoing)
  let z := arrowAlong h.rev p.outgoing.rev g.rev v.same
  exact (z.rev.thenEq (p.slab.spreadBeta p.here v)).conv (p.slab.gardenEq p.here).rev

end Bud

section
open Annotated.Counting

section
def chooseNat (j : Nat) (D : Term → Term) (a : Term) (f : Term → Term) (k : Term) : Term :=
  split j (fun u : Unit × Term => D u.2) (K a) (fun u => f u.2) (K k) ()

def prev (m n : Term) : Term := Earlier (K m) (K n) ()

namespace Spec
variable (p : Spec j)
def track := ℕᵢ ⟶ p.sig
def get (r k : Term) := val ℕᵢ p.sig r k
def blank (s : Term) := fn ℕᵢ p.sig (fun _ => s)
def skip (r : Term) := fn ℕᵢ p.sig fun k => p.get r (Counting.next k)
def shift (s r : Term) := fn ℕᵢ p.sig (chooseNat j (fun _ => p.sig) s (p.get r))
def arc (r k : Term) := (p.edge (p.get r k) (p.get r (Counting.next k))).ty
def link (r n k : Term) := prev k n ⟶ p.arc r k
def chain (r n : Term) := pi ℕᵢ (p.link r n)
def take (r n c k : Term) := app ℕᵢ (p.link r n) c k
def origin (s r : Term) := ident j p.sig s (p.get r Counting.zero)
def destination (r n : Term) := (p.gate (p.get r n)).ty
def stage (r n : Term) := p.chain r n ⟶ p.destination r n
def span (r : Term) := pi ℕᵢ (p.stage r)
def startAt (s r : Term) := p.origin s r ⟶ p.span r
def witness (s : Term) := pi p.track (p.startAt s)
def visit (s v r : Term) := app p.track (p.startAt s) v r
def initiate (s v r u : Term) := val (p.origin s r) (p.span r) (p.visit s v r) u
def examine (s v r u n : Term) := app ℕᵢ (p.stage r) (p.initiate s v r u) n
def sample (s v r u n c : Term) := val (p.chain r n) (p.destination r n) (p.examine s v r u n) c
end Spec

def track (S : X → Spec j) := fun x => (S x).track
def get (S : X → Spec j) (r n : Obj X) := fun x => (S x).get (r x) (n x)
def blank (S : X → Spec j) (s : Obj X) := fun x => (S x).blank (s x)
def skip (S : X → Spec j) (r : Obj X) := fun x => (S x).skip (r x)
def shift (S : X → Spec j) (s r : Obj X) := fun x => (S x).shift (s x) (r x)
def arc (S : X → Spec j) (r n : Obj X) := fun x => (S x).arc (r x) (n x)
def atLink (S : X → Spec j) (r n m : Obj X) := fun x => (S x).link (r x) (n x) (m x)
def chain (S : X → Spec j) (r n : Obj X) := fun x => (S x).chain (r x) (n x)
def take (S : X → Spec j) (r n c m : Obj X) := fun x => (S x).take (r x) (n x) (c x) (m x)
def origin (S : X → Spec j) (s r : Obj X) := fun x => (S x).origin (s x) (r x)
def dest (S : X → Spec j) (r n : Obj X) := fun x => (S x).destination (r x) (n x)
def stage (S : X → Spec j) (r n : Obj X) := fun x => (S x).stage (r x) (n x)
def span (S : X → Spec j) (r : Obj X) := fun x => (S x).span (r x)
def startAt (S : X → Spec j) (s r : Obj X) := fun x => (S x).startAt (s x) (r x)
def witness (S : X → Spec j) (s : Obj X) := fun x => (S x).witness (s x)
def sample (S : X → Spec j) (s v r u n c : Obj X) :=
  fun x => (S x).sample (s x) (v x) (r x) (u x) (n x) (c x)
namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j]
include p

omit [Vacuum] in
theorem trackAt : Form E (track S) j := (funSpace (nat E) p.sig).level (Nat.zero_max j)

omit [Vacuum] in
theorem getAt (q : TermAt E r (track S)) (u : Num E n) :
    TermAt E (get S r n) (tree S) := use (nat E) p.sig q u

omit [Vacuum] in
theorem blankAt (q : TermAt E s (tree S)) : TermAt E (blank S s) (track S) :=
  funLam (nat E) p.sig (q.pull (nat E).drop)

omit [Vacuum] in
theorem blankEq (q : TermAt E s (tree S)) (u : Num E n) :
    EqAt E (get S (blank S s) n) s (tree S) :=
  beta (nat E) (p.sig.wk (nat E).drop) (q.pull (nat E).drop) u

omit [Vacuum] in
theorem skipAt (q : TermAt E r (track S)) : TermAt E (skip S r) (track S) :=
  let b := nat E
  funLam b p.sig ((p.pull b.drop).getAt (q.pull b.drop) (increment b.var))

omit [Vacuum] in
theorem skipEq (q : TermAt E r (track S)) (u : Num E n) :
    EqAt E (get S (skip S r) n) (get S r (succ n)) (tree S) :=
  let b := nat E
  beta b (p.sig.wk b.drop) ((p.pull b.drop).getAt (q.pull b.drop) (increment b.var)) u
end TypedFamily

end

namespace TypedFamily

section
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j]
include p
variable (a₀ : TermAt E s (tree S)) (q : TermAt E r (track S))
include a₀ q

omit [Vacuum] in
theorem putAt (t : Num E n) :
    TermAt E (fun x => chooseNat j (fun _ => (S x).sig) (s x) ((S x).get (r x)) (n x)) (tree S) :=
  let b := nat E
  splitAt (p.sig.wk b.drop) a₀ ((p.pull b.drop).getAt (q.pull b.drop) b.var) t

omit [Vacuum] in
theorem shiftAt : TermAt E (shift S s r) (track S) :=
  let b := nat E
  funLam b p.sig ((p.pull b.drop).putAt (a₀.pull b.drop) (q.pull b.drop) b.var)

omit [Vacuum] in
theorem putEq (u : Num E n) :
    EqAt E (get S (shift S s r) n)
      (fun x => chooseNat j (fun _ => (S x).sig) (s x) ((S x).get (r x)) (n x)) (tree S) :=
  let b := nat E
  beta b (p.sig.wk b.drop) ((p.pull b.drop).putAt (a₀.pull b.drop) (q.pull b.drop) b.var) u

omit [Vacuum] in
theorem shiftFirst :
    EqAt E (get S (shift S s r) (K Counting.zero)) s (tree S) :=
  let b := nat E
  (p.putEq a₀ q (start E)).thenEq
    (splitZero (p.sig.wk b.drop) a₀ ((p.pull b.drop).getAt (q.pull b.drop) b.var))

omit [Vacuum] in
theorem shiftRest (t : Num E n) :
    EqAt E (get S (shift S s r) (succ n)) (get S r n) (tree S) :=
  let b := nat E
  (p.putEq a₀ q (increment t)).thenEq
    (splitNext (p.sig.wk b.drop) a₀ ((p.pull b.drop).getAt (q.pull b.drop) b.var) t)

omit [Vacuum] in
theorem identity :
    EqAt E (skip S (shift S s r)) r (track S) :=
  let b := nat E
  let h := (p.pull b.drop).shiftRest (a₀.pull b.drop) (q.pull b.drop) b.var
  (lamEq b (p.sig.wk b.drop) h).thenEq (arrowEta b p.sig q)

end

section
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [WithVacuum]
include p

theorem edgeAlong (a₀ : EqAt E s v (tree S)) (a₁ : EqAt E t u (tree S)) :
    Same E (edge S s t) (edge S v u) j := by
  let k := p.sig
  let b := k.wk k.drop
  let l := (Link.unit (idle E)).extend k a₀.first a₀.second a₀
  let z := l.extend b a₁.first a₁.second a₁
  exact z.types ((p.pull (k.drop.comp b.drop)).link (k.var.pull b.drop) b.var)

theorem frontAlong (a₀ : EqAt E s v (tree S)) : Same E (front S s) (front S v) j :=
  sameFill p.sig ((p.pull p.sig.drop).place p.sig.var) a₀.first a₀.second a₀

theorem arcAt (q : TermAt E r (track S)) (u : Num E m) :
    Form E (arc S r m) j :=
  p.link (p.getAt q u) (p.getAt q (increment u))

theorem linkAt (q : TermAt E r (track S)) (t : Num E n) (u : Num E m) :
    Form E (atLink S r n m) j :=
  (funSpace (earlier u t) (p.arcAt q u)).level (Nat.zero_max _)

theorem steps (q : TermAt E r (track S)) (t : Num E n) :
    Form (nat E).bind (fun z => (S z.1).link (r z.1) (n z.1) z.2) j :=
  let a := nat E
  (p.pull a.drop).linkAt (q.pull a.drop) (t.pull a.drop) a.var

theorem chainAt (q : TermAt E r (track S)) (t : Num E n) :
    Form E (chain S r n) j :=
  (makePi (nat E) (p.steps q t)).level (Nat.zero_max _)

theorem takeAt (q : TermAt E r (track S)) (t : Num E n) (v : TermAt E c (chain S r n))
    (u : Num E m) : TermAt E (take S r n c m) (atLink S r n m) :=
  applyTerm (nat E) (p.steps q t) v u

omit [WithVacuum] [Vacuum] in
theorem originAt (a₀ : TermAt E s (tree S)) (q : TermAt E r (track S)) :
    Form E (origin S s r) j :=
  idForm p.sig a₀ (p.getAt q (start E))

theorem destAt (q : TermAt E r (track S)) (t : Num E n) :
    Form E (dest S r n) j :=
  p.place (p.getAt q t)

theorem stageAt (q : TermAt E r (track S)) (t : Num E n) :
    Form E (stage S r n) j :=
  (funSpace (p.chainAt q t) (p.destAt q t)).level (Nat.max_self j)

theorem stages (q : TermAt E r (track S)) :
    Form (nat E).bind (fun z => (S z.1).stage (r z.1) z.2) j :=
  let a := nat E
  (p.pull a.drop).stageAt (q.pull a.drop) a.var

theorem spanAt (q : TermAt E r (track S)) : Form E (span S r) j :=
  (makePi (nat E) (p.stages q)).level (Nat.zero_max _)

theorem launch (a₀ : TermAt E s (tree S)) (q : TermAt E r (track S)) :
    Form E (startAt S s r) j :=
  (funSpace (p.originAt a₀ q) (p.spanAt q)).level (Nat.max_self _)

theorem entries (a₀ : TermAt E s (tree S)) :
    Form p.trackAt.bind (fun z => (S z.1).startAt (s z.1) z.2) j :=
  let a := p.trackAt
  (p.pull a.drop).launch (a₀.pull a.drop) a.var

theorem ready (a₀ : TermAt E s (tree S)) :
    Form E (witness S s) j :=
  (makePi p.trackAt (p.entries a₀)).level (Nat.max_self _)

theorem sampleAt (a₀ : TermAt E s (tree S)) (z : TermAt E v (witness S s))
    (q : TermAt E r (track S)) (a₁ : TermAt E u (origin S s r)) (t : Num E n)
    (a₂ : TermAt E c (chain S r n)) : TermAt E (sample S s v r u n c) (dest S r n) :=
  let b := applyTerm p.trackAt (p.entries a₀) z q
  let i := use (p.originAt a₀ q) (p.spanAt q) b a₁
  let k := applyTerm (nat E) (p.stages q) i t
  use (p.chainAt q t) (p.destAt q t) k a₂

end

end TypedFamily

section
namespace Spec
variable (p : Spec j)

def trim (r n c : Term) :=
  lam ℕᵢ (p.link (p.skip r) n) (fun k => p.take r (Counting.next n) c (Counting.next k))
def firstStep (r n c : Term) :=
  val (prev Counting.zero (Counting.next n)) (p.arc r Counting.zero)
    (p.take r (Counting.next n) c Counting.zero) (refl 0 bool yes)
def stub (s r n e u : Term) :=
  let t := p.get r Counting.zero
  fn (prev Counting.zero (Counting.next n)) (p.edge s t).ty (fun _ => (p.edge s t).pair e u)
def insertEdge (s r n e u c : Term) :=
  let D := p.link (p.shift s r) (Counting.next n)
  lam ℕᵢ D (chooseNat j D (p.stub s r n e u) (p.take r n c))
def nil (r : Term) :=
  lam ℕᵢ (p.link r Counting.zero) fun k =>
    fn (prev k Counting.zero) (p.arc r k) (blast j (p.arc r k))
def root (s v : Term) :=
  p.sample s v (p.blank s) (refl j p.sig s) Counting.zero (p.nil (p.blank s))
end Spec

def trim (S : X → Spec j) (r n c : Obj X) :=
  fun x => (S x).trim (r x) (n x) (c x)
def firstStep (S : X → Spec j) (r n c : Obj X) :=
  fun x => (S x).firstStep (r x) (n x) (c x)
def stub (S : X → Spec j) (s r n e u : Obj X) :=
  fun x => (S x).stub (s x) (r x) (n x) (e x) (u x)
def insertEdge (S : X → Spec j) (s r n e u c : Obj X) :=
  fun x => (S x).insertEdge (s x) (r x) (n x) (e x) (u x) (c x)
def nil (S : X → Spec j) (r : Obj X) := fun x => (S x).nil (r x)
def root (S : X → Spec j) (s v : Obj X) := fun x => (S x).root (s x) (v x)

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [WithVacuum]
include p

theorem trimType (q : TermAt E r (track S)) (t : Num E n) (k : Num E m) :
    Same E (atLink S r (succ n) (succ m)) (atLink S (skip S r) n m) j := by
  have g := funEq (earlier (increment k) (increment t)) (belowAt k t)
    (p.edgeAlong (p.skipEq q k).rev (p.skipEq q (increment k)).rev)
  rw [Nat.zero_max] at g
  exact g

theorem trimAt (q : TermAt E r (track S)) (t : Num E n)
    (h : TermAt E c (chain S r (succ n))) :
    TermAt E (trim S r n c) (chain S (skip S r) n) := by
  let d := nat E
  let b := p.pull d.drop
  let z := q.pull d.drop
  let w := t.pull d.drop
  have k := b.takeAt z (increment w) (h.pull d.drop) (increment d.var)
  exact lambda d (p.steps (p.skipAt q) t) (k.conv (b.trimType z w d.var))

theorem firstStepAt (q : TermAt E r (track S)) (t : Num E n)
    (h : TermAt E c (chain S r (succ n))) :
    TermAt E (firstStep S r n c) (arc S r (K Counting.zero)) :=
  let z := start E
  use (earlier z (increment t)) (p.arcAt q z)
    (p.takeAt q (increment t) h z) (firstAt t)

theorem voidStep (q : TermAt E r (track S)) (t : Num E m) :
    TermAt E (fun x => fn (prev (m x) Counting.zero) (arc S r m x)
      (blast j (arc S r m x))) (atLink S r (K Counting.zero) m) :=
  let d := earlier t (start E)
  let w := p.arcAt q t
  funLam d w (blastAt (w.wk d.drop) (d.var.conv ((noneAt t).pull d.drop)))

theorem nilAt (q : TermAt E r (track S)) : TermAt E (nil S r) (chain S r (K Counting.zero)) :=
  let d := nat E
  lambda d (p.steps q (start E)) ((p.pull d.drop).voidStep (q.pull d.drop) d.var)

theorem rootAt (a₀ : TermAt E s (tree S)) (b : TermAt E v (witness S s)) :
    TermAt E (root S s v) (front S s) := by
  let q := p.blankAt a₀
  let z := start E
  let e := p.blankEq a₀ z
  let a₁ := (reflexive p.sig a₀).conv (pathLast p.sig a₀ e).rev
  exact (p.sampleAt a₀ b q a₁ z (p.nilAt q)).conv (p.frontAlong e)
end TypedFamily

end

section
structure Insert (E : Base X) (S : X → Spec j) (s r n e u c : Obj X) : Prop where
  slab : TypedFamily E S
  top : TermAt E s (tree S)
  route : TermAt E r (track S)
  len : Num E n
  index : TermAt E e (arms S s)
  init : TermAt E u (origin S (nextAt S s e) r)
  tail : TermAt E c (chain S r n)

namespace Insert
variable {S : X → Spec j} (p : Insert E S s r n e u c)
include p

theorem pull (a₀ : Arrow F E w) :
    Insert F (S ∘ w) (s ∘ w) (r ∘ w) (n ∘ w) (e ∘ w) (u ∘ w) (c ∘ w) :=
  ⟨p.slab.pull a₀,p.top.pull a₀,p.route.pull a₀,p.len.pull a₀,p.index.pull a₀,
    p.init.pull a₀,p.tail.pull a₀⟩

variable [Raised j] [Fits j] [WithVacuum]

theorem headEquality :
    Same E (arc S (shift S s r) (K Counting.zero)) (edge S s (get S r (K Counting.zero))) j :=
  p.slab.edgeAlong (p.slab.shiftFirst p.top p.route) (p.slab.shiftRest p.top p.route (start E))

omit [WithVacuum] in
theorem pushed : TermAt E (shift S s r) (track S) :=
  p.slab.shiftAt p.top p.route

theorem piece :
    TermAt E (segment S s (get S r (K Counting.zero)) e u)
      (edge S s (get S r (K Counting.zero))) :=
  (p.slab.join p.top (p.slab.getAt p.route (start E))).packAt p.index p.init

theorem enter :
    TermAt E (stub S s r n e u) (atLink S (shift S s r) (succ n) (K Counting.zero)) :=
  let b := earlier (start E) (increment p.len)
  (funLam b p.headEquality.second (p.piece.pull b.drop)).conv
    (funEq b b.same p.headEquality.rev)

theorem endRel (t : Num E m) :
    Same E (atLink S (shift S s r) (succ n) (succ m)) (atLink S r n m) j := by
  have g := funEq (earlier (increment t) (increment p.len)) (belowAt t p.len)
    (p.slab.edgeAlong (p.slab.shiftRest p.top p.route t)
      (p.slab.shiftRest p.top p.route (increment t)))
  rw [Nat.zero_max] at g
  exact g

theorem leave (t : Num E m) :
    TermAt E (take S r n c m) (atLink S (shift S s r) (succ n) (succ m)) :=
  (p.slab.takeAt p.route p.len p.tail t).conv (p.endRel t).rev

def pieceAt (S : X → Spec j) (s r n e u c m : Obj X) :=
  fun x => chooseNat j ((S x).link (shift S s r x) (succ n x)) (stub S s r n e u x)
    ((S x).take (r x) (n x) (c x)) (m x)

theorem merge (t : Num E m) :
    TermAt E (pieceAt S s r n e u c m) (atLink S (shift S s r) (succ n) m) :=
  let d := nat E
  splitAt (p.slab.steps p.pushed (increment p.len)) p.enter ((p.pull d.drop).leave d.var) t

theorem give :
    TermAt E (insertEdge S s r n e u c) (chain S (shift S s r) (succ n)) :=
  let d := nat E
  lambda d (p.slab.steps p.pushed (increment p.len)) ((p.pull d.drop).merge d.var)

theorem firstPart :
    EqAt E (take S (shift S s r) (succ n) (insertEdge S s r n e u c) (K Counting.zero))
      (stub S s r n e u) (atLink S (shift S s r) (succ n) (K Counting.zero)) :=
  let d := nat E
  let k := p.slab.steps p.pushed (increment p.len)
  (beta d k ((p.pull d.drop).merge d.var) (start E)).thenEq
    (splitZero k p.enter ((p.pull d.drop).leave d.var))

theorem remainder (t : Num E m) :
    EqAt E (take S (shift S s r) (succ n) (insertEdge S s r n e u c) (succ m))
      (take S r n c m) (atLink S r n m) :=
  let d := nat E
  let k := p.slab.steps p.pushed (increment p.len)
  ((beta d k ((p.pull d.drop).merge d.var) (increment t)).thenEq
    (splitNext k p.enter ((p.pull d.drop).leave d.var) t)).conv (p.endRel t)
end Insert

end

namespace Insert
variable {S : X → Spec j} (p : Insert E S s r n e u c)
include p
variable [Raised j] [Fits j] [WithVacuum]

theorem readFirst :
    EqAt E (firstStep S (shift S s r) n (insertEdge S s r n e u c))
      (segment S s (get S r (K Counting.zero)) e u)
      (edge S s (get S r (K Counting.zero))) := by
  let a := earlier (start E) (increment p.len)
  let b := p.headEquality.second
  let q := firstAt p.len
  have e := p.firstPart.rev.conv (funEq a a.same p.headEquality)
  have w := arrowAlong a.same p.headEquality.rev e q.same
  exact w.rev.thenEq (beta a (b.pull a.drop) (p.piece.pull a.drop) q)

theorem readTail :
    EqAt E (trim S (shift S s r) n (insertEdge S s r n e u c))
      c (chain S r n) := by
  let d := nat E
  let w := p.slab.steps p.route p.len
  let q := (p.slab.identity p.top p.route).rev
  let k := d.var
  let m := p.slab.pull d.drop
  let z := p.slab.trackAt.wk d.drop
  let t := (m.pull z.drop).linkAt z.var ((p.len.pull d.drop).pull z.drop) (k.pull z.drop)
  let eq := q.pull d.drop
  have same := sameFill z t eq.first eq.second eq
  let b := (p.pull d.drop).remainder k
  exact ((eta d w p.tail).rev.thenEq (lambdaAlong d.same same b.rev)).rev

omit [WithVacuum] in
theorem back :
    EqAt E (skip S (shift S s r)) r (track S) :=
  p.slab.identity p.top p.route

end Insert

section
variable [Fits i]

omit [Vacuum] in
theorem carryRight [Fits j] {D : Family X} (g : Form E A i) (p : Form g.bind D j)
    (r : EqAt E y x A) (z : EqAt E e (confirm i A x) (pathAt i A x y))
    (k : TermAt E t (fill D x)) :
    EqAt E (carry i j A D x y e t) t (fill D x) := by
  let b := idForm (g.wk g.drop) (r.second.pull g.drop) g.var
  let q := (Link.unit (idle E)).extend g r.first r.second r
  let m := q.extend b z.first (reflexive g r.second) z
  let v := g.drop.comp b.drop
  let w := carryAt (g.wk v) (p.wk (v.pair g)) (r.second.pull v) (g.var.pull b.drop)
    b.var (k.pull v)
  let t' := p.wk b.drop
  exact ((m.terms t' w).conv (m.types t')).thenEq (carryRefl g p r.second k)

def invert (i : Nat) (A x y z : Obj X) :=
  carry i i A (fun w => ident i (A w.1) w.2 (x w.1)) x y z (confirm i A x)

omit [Vacuum] in
theorem invertAt (g : Form E A i) (a₀ : TermAt E x A) (a₁ : TermAt E y A)
    (q : TermAt E z (pathAt i A x y)) : TermAt E (invert i A x y z) (pathAt i A y x) :=
  carryAt g (idForm (g.wk g.drop) g.var (a₀.pull g.drop)) a₀ a₁ q (reflexive g a₀)

omit [Vacuum] in
theorem invertEq (g : Form E A i) (a₀ : TermAt E x A) (q : EqAt E y x A) :
    EqAt E (invert i A x y (confirm i A x)) (confirm i A x) (pathAt i A y x) :=
  let p := idForm (g.wk g.drop) g.var (a₀.pull g.drop)
  let u := (reflexive g a₀).conv (pathLast g a₀ q).rev
  (carryRight g p q u.same (reflexive g a₀)).conv (sameFill g p a₀ q.first q.rev)

end

end

end Annotated.Layered.Nova
