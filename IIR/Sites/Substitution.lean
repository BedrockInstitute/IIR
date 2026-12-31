module

public import IIR.Sites.Operators

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3000
set_option maxHeartbeats 570000
namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script

section
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {m : Y → X} {n : Z → Y}
  {i j l k : Nat} {A B C P x y z e v u t a b c s f g d o : Obj X}

section
def width (S : X → Spec j) (s : Obj X) := fun x => (S x).width (s x)
def body (S : X → Spec j) (s : Obj X) := fun x => (S x).content (s x)
def stamp (S : X → Spec j) (s : Obj X) := fun x => (S x).stamp (s x)
def nodes (S : X → Spec j) (s : Obj X) := fun x => (S x).nodes (s x)
def arms (S : X → Spec j) (s : Obj X) := fun x => (S x).branch (s x)
def nextAt (S : X → Spec j) (s u : Obj X) := fun x => (S x).next (s x) (u x)

namespace TypedFamily

variable {S : X → Spec j} (p : TypedFamily E S)
include p
variable [Raised j] [Fits j]

variable [Charged 0]

theorem widthAt (u : TermAt E s (tree S)) : Form E (width S s) 0 :=
  p.package.before (p.unwrap u)

theorem bodyAt (u : TermAt E s (tree S)) :
    TermAt E (body S s) (fun x => ((S x).row (width S s x)).ty) :=
  p.package.after (p.unwrap u)

theorem stampAt (u : TermAt E s (tree S)) :
    TermAt E (stamp S s) (fun x => (S x).map (width S s x)) :=
  (p.row (p.widthAt u)).before (p.bodyAt u)

theorem armsAt (u : TermAt E s (tree S)) : Form E (arms S s) j :=
  p.out (p.widthAt u) (p.stampAt u)

theorem nodesAt (u : TermAt E s (tree S)) :
    TermAt E (nodes S s) (fun x => arms S s x ⟶ (S x).sig) :=
  (p.row (p.widthAt u)).after (p.bodyAt u)

theorem nextAt' (u : TermAt E s (tree S)) (k : TermAt E v (arms S s)) :
    TermAt E (nextAt S s v) (tree S) := use (p.armsAt u) p.sig (p.nodesAt u) k

theorem void (u : TermAt E s (tree S))
    (h : EqAt E (fun x => (S x).unwrap (s x)) (fun x => (S x).empty (s x))
      (fun x => (S x).package.ty)) :
    Same E (width S s) (K falsehood) 0 := by
  let a := absurdForm E
  have k := funLam a p.top (blastAt (p.top.wk a.drop) a.var)
  let b := p.out a k
  exact p.package.beforeEq a ((p.row a).packAt k (funLam b p.sig (u.pull b.drop))) h

theorem stopWidth (w : TermAt E z (base S)) (h : TermAt E o (fun x => (S x).field (z x))) :
    Same E (width S (tip j (base S) (fib S) z o)) (K falsehood) 0 :=
  let u := p.scheme.stop w h
  p.void u ((p.recordAt.atStop w h).conv (p.change u))

theorem argWidth (w : Form E d 0) (h : TermAt E f (fun x => d x ⟶ (S x).sig)) :
    Same E (width S (ordinary j (base S) (fib S) d f)) (K falsehood) 0 :=
  let u := p.scheme.arg w h
  p.void u ((p.recordAt.atArg w h).conv (p.change u))
end TypedFamily

end

section
def route (S : X → Spec j) (d e f : Obj X) :=
  branching j (base S) (fib S) d e f
def channel (S : X → Spec j) (d e : Obj X) := fun x => (S x).out (d x) (e x)
def walk (S : X → Spec j) (d e f a : Obj X) := call (channel S d e) (tree S) f a

structure Slice (E : Base X) (S : X → Spec j) (d e f : Obj X) : Prop where
  slab : TypedFamily E S
  dim : Form E d 0
  tag : TermAt E e (fun x => (S x).map (d x))
  cont : TermAt E f (fun x => channel S d e x ⟶ (S x).sig)

namespace Slice
variable {S : X → Spec j} (p : Slice E S d e f)
include p

theorem pull (w : Arrow F E m) : Slice F (S ∘ m) (d ∘ m) (e ∘ m) (f ∘ m) :=
  ⟨p.slab.pull w,p.dim.wk w,p.tag.pull w,p.cont.pull w⟩

theorem range [Fits j] : Form E (channel S d e) j := p.slab.out p.dim p.tag

variable [Raised j] [Fits j]

omit [Raised j] in
theorem here : TermAt E (route S d e f) (tree S) :=
  p.slab.scheme.recField p.dim p.tag p.cont
theorem visit (u : TermAt E x (channel S d e)) :
    TermAt E (walk S d e f x) (tree S) :=
  use p.range p.slab.sig p.cont u

variable [Charged 0]
theorem widthEq : Same E (width S (route S d e f)) d 0 :=
  p.slab.package.beforeEq p.dim ((p.slab.row p.dim).packAt p.tag p.cont)
    (p.slab.expansion p.dim p.tag p.cont)

theorem bodyEq :
    EqAt E (body S (route S d e f))
      (fun x => ((S x).row (d x)).pair (e x) (f x)) (fun x => ((S x).row (d x)).ty) :=
  p.slab.package.afterEq p.dim ((p.slab.row p.dim).packAt p.tag p.cont)
    (p.slab.expansion p.dim p.tag p.cont)

theorem tagEq :
    EqAt E (stamp S (route S d e f)) e (fun x => (S x).map (d x)) := by
  let a := univ E 0
  let b := p.slab.pull a.drop
  let c := b.row a.var
  let r₁ := c.pull c.form.drop
  have l := (Link.unit (idle E)).extend a p.dim p.widthEq.first p.widthEq.rev
  have k := l.extend c.form p.bodyEq.second (p.slab.bodyAt p.here) p.bodyEq.rev
  have q := k.terms (c.base.wk c.form.drop) (r₁.before c.form.var)
  exact q.rev.thenEq ((p.slab.row p.dim).beforeEq p.tag p.cont p.bodyEq.second.same)

theorem armsEq : Same E (arms S (route S d e f)) (channel S d e) j := by
  let a := univ E 0
  let b := p.slab.pull a.drop
  let c := b.maps a.var
  let r := a.drop.comp c.drop
  have l := (Link.unit (idle E)).extend a p.dim p.widthEq.first p.widthEq.rev
  have k := l.extend c p.tag (p.slab.stampAt p.here) p.tagEq.rev
  exact (k.types ((p.slab.pull r).out (a.var.pull c.drop) c.var)).rev

theorem nodesEq :
    EqAt E (nodes S (route S d e f)) f (fun x => channel S d e x ⟶ (S x).sig) := by
  let a := univ E 0
  let b := p.slab.pull a.drop
  let c := b.row a.var
  let r₁ := c.pull c.form.drop
  have l := (Link.unit (idle E)).extend a p.dim p.widthEq.first p.widthEq.rev
  have k := l.extend c.form p.bodyEq.second (p.slab.bodyAt p.here) p.bodyEq.rev
  have u := r₁.before c.form.var
  have q := k.terms (specialize r₁.base r₁.tail u) (r₁.after c.form.var)
  have s := sameFill (p.slab.row p.dim).base (p.slab.row p.dim).tail
    ((p.slab.row p.dim).before p.bodyEq.second) p.tag
    ((p.slab.row p.dim).beforeEq p.tag p.cont p.bodyEq.second.same)
  exact (q.rev.conv s).thenEq ((p.slab.row p.dim).afterEq p.tag p.cont p.bodyEq.second.same)

theorem nextEq (u : TermAt E x (channel S d e)) :
    EqAt E (nextAt S (route S d e f) x) (walk S d e f x) (tree S) :=
  (arrowAlong p.armsEq.rev p.slab.sig.same p.nodesEq.rev u.same).rev
end Slice

end

end

section
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {w : Y → X}
  {i j l k : Nat} {A B C P n m r h ξ η x y z e v u t a b c s f g d o : Obj X}

section
namespace Spec
variable (p : Spec j)
def label (s α : Term) := val (p.width s) p.A (p.stamp s) α
def gate (s : Term) := cell 0 j (p.width s)
  (fun α => p.field (p.label s α) ⟶ p.branch s)
def addr (s u : Term) := p.label s ((p.gate s).fst u)
def slot (s u b : Term) := val (p.field (p.addr s u)) (p.branch s) ((p.gate s).snd u) b
def edge (s t : Term) := cell j j (p.branch s)
  (fun α => ident j p.sig (p.next s α) t)
end Spec

def labelAt (S : X → Spec j) (s ξ : Obj X) := fun x => (S x).label (s x) (ξ x)
def front (S : X → Spec j) (s : Obj X) := fun x => ((S x).gate (s x)).ty
def addr (S : X → Spec j) (s v : Obj X) := fun x => (S x).addr (s x) (v x)
def entry (S : X → Spec j) (s v : Obj X) := fun x => (S x).field (addr S s v x)
def touch (S : X → Spec j) (s v b : Obj X) := fun x => (S x).slot (s x) (v x) (b x)
def edge (S : X → Spec j) (s t : Obj X) := fun x => ((S x).edge (s x) (t x)).ty
def segment (S : X → Spec j) (s t e u : Obj X) :=
  fun x => ((S x).edge (s x) (t x)).pair (e x) (u x)
def opening (S : X → Spec j) (s t u : Obj X) :=
  fun x => ((S x).edge (s x) (t x)).fst (u x)
def closing (S : X → Spec j) (s t u : Obj X) :=
  fun x => ((S x).edge (s x) (t x)).snd (u x)

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [Charged 0]
include p

theorem label (a : TermAt E s (tree S)) (b : TermAt E ξ (width S s)) :
    TermAt E (labelAt S s ξ) (base S) :=
  use (p.widthAt a) p.top (p.stampAt a) b

theorem gate (a : TermAt E s (tree S)) :
    Cell E 0 j (width S s)
      (fun z => (S z.1).field ((S z.1).label (s z.1) z.2) ⟶ (S z.1).branch (s z.1)) := by
  let k := p.widthAt a
  let q := p.pull k.drop
  let t := a.pull k.drop
  exact ⟨k,(funSpace (q.send (q.label t k.var)) (q.armsAt t)).level (Nat.max_self _)⟩

theorem place (a : TermAt E s (tree S)) : Form E (front S s) j :=
  (p.gate a).form.level (Nat.zero_max _)

theorem read (a : TermAt E s (tree S)) (b : TermAt E u (front S s)) :
    TermAt E (addr S s u) (base S) := p.label a ((p.gate a).before b)

theorem index (a : TermAt E s (tree S)) (b : TermAt E u (front S s)) :
    Form E (entry S s u) j := p.send (p.read a b)

theorem touchAt (a : TermAt E s (tree S)) (b : TermAt E u (front S s))
    (c : TermAt E v (entry S s u)) : TermAt E (touch S s u v) (arms S s) :=
  use (p.index a b) (p.armsAt a) ((p.gate a).after b) c

theorem join (a : TermAt E s (tree S)) (b : TermAt E t (tree S)) :
    Cell E j j (arms S s)
      (fun z => ident j (S z.1).sig ((S z.1).next (s z.1) z.2) (t z.1)) := by
  let k := p.armsAt a
  let q := p.pull k.drop
  exact ⟨k,idForm q.sig (q.nextAt' (a.pull k.drop) k.var) (b.pull k.drop)⟩

theorem link (a : TermAt E s (tree S)) (b : TermAt E t (tree S)) :
    Form E (edge S s t) j :=
  (p.join a b).form.level (Nat.max_self _)
end TypedFamily

end

section
namespace Spec
variable (p : Spec j)
def brand (a : Term) := fn (unit 0) p.A (fun _ => a)
def garden (a : Term) := p.out (unit 0) (p.brand a)
def plant (a f : Term) := p.parent.recField (unit 0) (p.brand a) f
def seed (a b : Term) := fn (unit 0) (p.field a) (fun _ => b)
def spread (a : Term) := fn (p.field a) (unit 0 ⟶ p.field a) (p.seed a)
def access (a u : Term) := val (unit 0) (p.field a) u (star 0)
def mark (a f : Term) := (p.gate (p.plant a f)).pair (star 0) (p.spread a)
end Spec

def brand (S : X → Spec j) (a : Obj X) := fun x => (S x).brand (a x)
def garden (S : X → Spec j) (a : Obj X) := fun x => (S x).garden (a x)
def field (S : X → Spec j) (a : Obj X) := fun x => (S x).field (a x)
def plant (S : X → Spec j) (a f : Obj X) := fun x => (S x).plant (a x) (f x)
def gather (S : X → Spec j) (a u : Obj X) := fun x => (S x).access (a x) (u x)
def seed (S : X → Spec j) (a b : Obj X) := fun x => (S x).seed (a x) (b x)
def mark (S : X → Spec j) (a f : Obj X) := fun x => (S x).mark (a x) (f x)
def spread (S : X → Spec j) (a : Obj X) := fun x => (S x).spread (a x)
def rootChoice (S : X → Spec j) (a : Obj X) := fun x => unit 0 ⟶ field S a x

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S)
include p
theorem tagUnit (r : TermAt E a (base S)) :
    TermAt E (brand S a) (fun x => unit 0 ⟶ (S x).A) :=
  funLam (one E 0) p.top (r.pull (one E 0).drop)

variable [Fits j]
theorem brief (r : EqAt E a b (base S)) :
    Same E (field S a) (field S b) j :=
  imageSame p.top p.functions r.first r

theorem gardenEq (r : TermAt E a (base S)) : Same E (garden S a) (rootChoice S a) (max 0 j) :=
  let b := one E 0
  let u := p.pull b.drop
  let g := b.wk b.drop
  piEq b b.same (u.brief (beta g (u.top.wk g.drop) ((r.pull b.drop).pull g.drop) b.var))

theorem gardenAt (r : TermAt E a (base S)) : Form E (garden S a) j :=
  p.out (one E 0) (p.tagUnit r)

theorem seedAt (r : TermAt E a (base S)) (v : TermAt E b (field S a)) :
    TermAt E (seed S a b) (garden S a) :=
  (funLam (one E 0) (p.send r) (v.pull (one E 0).drop)).conv (p.gardenEq r).rev

theorem gatherAt (r : TermAt E a (base S)) (v : TermAt E u (garden S a)) :
    TermAt E (gather S a u) (field S a) :=
  use (one E 0) (p.send r) (v.conv (p.gardenEq r)) (sole E 0)

theorem seedBeta (r : TermAt E a (base S)) (v : TermAt E b (field S a)) :
    EqAt E (gather S a (seed S a b)) b (field S a) :=
  beta (one E 0) ((p.send r).wk (one E 0).drop) (v.pull (one E 0).drop) (sole E 0)

theorem spreadReady (r : TermAt E a (base S)) :
    Check E (spread S a) (fun x => field S a x ⟶ rootChoice S a x) (max j (max 0 j)) :=
  let h := p.send r
  let b := one h.bind 0
  Check.bind h ⟨funSpace b (h.wk h.drop),
    funLam b (h.wk h.drop) (h.var.pull b.drop)⟩

theorem spreadBeta (r : TermAt E a (base S)) (v : TermAt E b (field S a)) :
    EqAt E (call (field S a) (rootChoice S a) (spread S a) b) (seed S a b) (rootChoice S a) :=
  let h := p.send r
  let d := one h.bind 0
  beta h (funSpace d (h.wk h.drop)) (funLam d (h.wk h.drop) (h.var.pull d.drop)) v
end TypedFamily

structure Bud (E : Base X) (S : X → Spec j) (a f : Obj X) : Prop where
  slab : TypedFamily E S
  here : TermAt E a (base S)
  branch : TermAt E f (fun x => garden S a x ⟶ (S x).sig)

namespace Bud
variable {S : X → Spec j} (p : Bud E S a f)
include p

theorem pull (r : Arrow F E w) : Bud F (S ∘ w) (a ∘ w) (f ∘ w) :=
  ⟨p.slab.pull r,p.here.pull r,p.branch.pull r⟩
theorem slice : Slice E S (K (unit 0)) (brand S a) f :=
  ⟨p.slab,one E 0,p.slab.tagUnit p.here,p.branch⟩
theorem planted [Fits j] : TermAt E (plant S a f) (tree S) := p.slice.here
end Bud

end

namespace Bud
variable {S : X → Spec j} (p : Bud E S a f)
include p
variable [Raised j] [Fits j] [Charged 0]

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

theorem trackAt : Form E (track S) j := (funSpace (nat E) p.sig).level (Nat.zero_max j)

theorem getAt (q : TermAt E r (track S)) (u : Num E n) :
    TermAt E (get S r n) (tree S) := use (nat E) p.sig q u

theorem blankAt (q : TermAt E s (tree S)) : TermAt E (blank S s) (track S) :=
  funLam (nat E) p.sig (q.pull (nat E).drop)

theorem blankEq (q : TermAt E s (tree S)) (u : Num E n) :
    EqAt E (get S (blank S s) n) s (tree S) :=
  beta (nat E) (p.sig.wk (nat E).drop) (q.pull (nat E).drop) u

theorem skipAt (q : TermAt E r (track S)) : TermAt E (skip S r) (track S) :=
  let b := nat E
  funLam b p.sig ((p.pull b.drop).getAt (q.pull b.drop) (increment b.var))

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

theorem putAt (t : Num E n) :
    TermAt E (fun x => chooseNat j (fun _ => (S x).sig) (s x) ((S x).get (r x)) (n x)) (tree S) :=
  let b := nat E
  splitAt (p.sig.wk b.drop) a₀ ((p.pull b.drop).getAt (q.pull b.drop) b.var) t

theorem shiftAt : TermAt E (shift S s r) (track S) :=
  let b := nat E
  funLam b p.sig ((p.pull b.drop).putAt (a₀.pull b.drop) (q.pull b.drop) b.var)

theorem putEq (u : Num E n) :
    EqAt E (get S (shift S s r) n)
      (fun x => chooseNat j (fun _ => (S x).sig) (s x) ((S x).get (r x)) (n x)) (tree S) :=
  let b := nat E
  beta b (p.sig.wk b.drop) ((p.pull b.drop).putAt (a₀.pull b.drop) (q.pull b.drop) b.var) u

theorem shiftFirst :
    EqAt E (get S (shift S s r) (K Counting.zero)) s (tree S) :=
  let b := nat E
  (p.putEq a₀ q (start E)).thenEq
    (splitZero (p.sig.wk b.drop) a₀ ((p.pull b.drop).getAt (q.pull b.drop) b.var))

theorem shiftRest (t : Num E n) :
    EqAt E (get S (shift S s r) (succ n)) (get S r n) (tree S) :=
  let b := nat E
  (p.putEq a₀ q (increment t)).thenEq
    (splitNext (p.sig.wk b.drop) a₀ ((p.pull b.drop).getAt (q.pull b.drop) b.var) t)

theorem identity :
    EqAt E (skip S (shift S s r)) r (track S) :=
  let b := nat E
  let h := (p.pull b.drop).shiftRest (a₀.pull b.drop) (q.pull b.drop) b.var
  (lamEq b (p.sig.wk b.drop) h).thenEq (arrowEta b p.sig q)

end

section
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [Charged 0]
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

omit [Charged 0] in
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
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [Charged 0]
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

end

end

end Annotated.Layered.Tall
