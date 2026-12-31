module

public import IIR.MahloStep.Prefixes
public import IIR.ReflectionTruth.Interpretation

@[expose] public section

set_option autoImplicit false

/-! Reconstruct five kinds of operations at each new position, and obtain infinity
from its relativisation at the preceding step. Pass the other parameters only when
induction needs them. -/
namespace Annotated.Layered.StableTest.Rise
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (F Matrix ren cons ball bex)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
variable {x y z r : M.D w} {k n : Nat} {ρ : M.Env k w}
open SetLogic (KP)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable {P Q : Class} {p : Scene} {L : List (F 0)} {A : F 1} {J : Sheet KP} {B : F k}

def Step (P Q : Class) (L : List (F 0)) :=
  ∀ p, P p → Current p L → ∀ J : Sheet KP, ∀ {k} (C : F k), Matrix C →
    ∀ e : p.env k, p.sees e C →
    (∀ q, Q q → Passage p q L C e → Jobs q J → q.last) → p.last

abbrev rates := ListOf SetLogic.Seven.table

theorem Step.pass (h : Step P Q L) (r : Step Q Q rates)
    (c : P p) (u : Current p L) (J : Sheet KP) (n : Nat) :
    FirstRoad J n L p := by
  induction n generalizing P L p with
  | zero =>
    refine ⟨u,?_⟩
    intro k C t e z g
    refine h p c u J C t e z ?_
    intro q _ s j
    exact g q (s.finish u j) s
  | succ n ih =>
    refine ⟨u,?_⟩
    intro k C t e z g
    refine h p c u extra C t e z ?_
    intro q f s j
    exact g q (ih r f (s.finish u j).proper) s

variable [Book] [Recipes] [WithTrees]
def Root (P : Class) (L : List (F 0)) : Class := fun p => P p ∧ Current p L

theorem Step.stage (h : Step P Q L) (r : Step Q Q rates)
    (b : Matrix B) (a : Matrix A) (f : Names L A) (c : Axis (Root P L) B) : Stage B A := by
  apply travel b a f
  intro J n m
  exact c (fun p s => m p (h.pass r s.1 s.2 J n))

theorem Step.one (h : Step P Q (ListOf IIR.RecursiveMahlo.fixedPart)) (r : Step Q Q rates)
    (b : Matrix B) (c : Axis (Root P (ListOf IIR.RecursiveMahlo.fixedPart)) B) :
    Stage B (UniverseLevels.Mixed.base 0 1) :=
  h.stage r b (MahloDomains.Tails.matrix 0 0) Names.full c

end Annotated.Layered.StableTest.Rise

/-! One old bounded test, with every actual parameter, survives passage to
the next room. No additional level for packing this room is assumed. -/
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer Guard.Outer.Speech
open Bounded (Code Env)
variable {k : Nat} {X : Type} {E : Base X} {i : Nat}
    {M : Room X} {w : Obj X} {ρ : Fin k → Obj X}

def scene (p : Point) : StableTest.Scene := ⟨frame,localDiagram,p⟩

variable [WithComputation] [Charged 0]

theorem carry [Deep i] [Charged i] (s : Site E i M) (z : Here E M w)
    (B : Code k) (e : Env E i (family i M.pt) ρ)
    (h : Has E (Bounded.val i i (family i M.pt) M (words i M) B ρ) w) :
    ∃ d c G, ∃ a : Interpretation E i M ⟨M,d⟩ (Place.direct X) c G,
      ∃ v, ∃ t : Here E (c.room i) v, (Halt E (c.room i) v → Halt E M w) ∧
        ∃ f : (point s a t).args k, At (point s a t) f (Bounded.formula B) := by
  let r := seated s
  let b := Guard.Outer.Horizontal.step r.toView
  let j := VTree.Horizontal.portable _ _ _ B b r e
  let e₁ := VTree.Horizontal.atImageEnv e b
  have h₁ := (localMeaning r.toView B e₁ z).mpr (j.liftAt r.toView z h)
  obtain ⟨d,c,G,a,v,t,l,o⟩ := Trail.echo s z (codeTyped s B e₁) h₁
  refine ⟨d,c,G,a,v,t,l,(fun n => ⟨_,e₁ n⟩),?_⟩
  exact (matrixAt blank _ _ B).mpr ((DomainTests.outerMatrix a B e₁ t).mp o)

theorem enter (u : Tower.World) [Charged u.height] {B : SetLogic.F k}
    (b : SetLogic.Matrix B) (e : u.args k) (h : Tower.At u e B) :
    ∃ d c G, ∃ a : Interpretation u.base u.height u.room ⟨u.room,d⟩ (Place.direct u.X) c G,
      ∃ v, ∃ t : Here u.base (c.room u.height) v, (Halt u.base (c.room u.height) v → u.endAt) ∧
        ∃ f : (point u.site a t).args k, At (point u.site a t) f B := by
  obtain ⟨P,rfl⟩ := Bounded.reify b
  exact carry u.site u.here P (Tower.valuesAt u e)
    ((Tower.matrixAt (Tower.blank Tower.flat) u e P).mp h)

end Annotated.Layered.Mahlo.VTree.ReflectionStep

set_option maxRecDepth 3000
set_option maxHeartbeats 570000
namespace Annotated.Layered.Nova
open Annotated.Layered.Tall hiding blast blastAt
variable [Vacuum]
open Annotated.Write hiding U
open Annotated.Layered.Script

section
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {m : Y → X} {n : Z → Y}
  {i j l k : Nat} {A B C P x y z e v u t a b c s f g d o : Obj X}

section
class Raised (j : Nat) : Prop where
  high : 1 ≤ j
instance raised (i : Nat) : Raised (i + 1) := ⟨Nat.succ_le_succ (Nat.zero_le i)⟩

omit [Book] [Vacuum] in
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

omit [Vacuum] in
theorem pull (w : Arrow F E m) : TypedFamily F (S ∘ m) := ⟨p.top.wk w,p.functions.pull w⟩

omit [Vacuum] in
theorem scheme : Scheme E (quoteRank j) (base S) (fib S) := Scheme.full 0 p.top p.functions

omit [Vacuum] in
theorem sig [Raised j] [Fits j] : Form E (tree S) j := p.scheme.sig.level (sigRank j)

omit [Vacuum] in
theorem maps (u : Form E d 0) :
    Form E (fun x => (S x).map (d x)) j :=
  (funSpace u p.top).level (Nat.zero_max j)

variable [Fits j]
omit [Vacuum] in
theorem send (u : TermAt E a (base S)) : Form E (fun x => (S x).field (a x)) j :=
  mapType p.top p.functions u

omit [Vacuum] in
theorem out (u : Form E d 0) (v : TermAt E e (fun x => (S x).map (d x))) :
    Form E (fun x => (S x).out (d x) (e x)) j :=
  (p.scheme.results u v).level (Nat.zero_max j)
end TypedFamily

end

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S)
include p
variable [Raised j] [Fits j]

omit [Vacuum] in
theorem row (h : Form E d 0) :
    Cell E j j (fun x => (S x).map (d x))
      (fun x => (S x.1).out (d x.1) x.2 ⟶ (S x.1).sig) := by
  let a := p.maps h
  let b := (p.pull a.drop).out (h.wk a.drop) a.var
  exact ⟨a,(funSpace b (p.sig.wk a.drop)).level (Nat.max_self j)⟩

omit [Vacuum] in
theorem package : Cell E 1 j (K (U 0)) (fun x => ((S x.1).row x.2).ty) :=
  let a := univ E 0
  ⟨a,((p.pull a.drop).row a.var).form.level (Nat.max_self j)⟩

omit [Vacuum] in
theorem book : Form E (fun x => (S x).package.ty) j :=
  p.package.form.level (Nat.max_eq_right Raised.high)

omit [Vacuum] in
theorem put (h : Form E d 0) (k : TermAt E e (fun x => (S x).map (d x)))
    (w : TermAt E f (fun x => (S x).out (d x) (e x) ⟶ (S x).sig)) :
    TermAt E (fun x => (S x).record (d x) (e x) (f x)) (fun x => (S x).package.ty) :=
  p.package.packAt h ((p.row h).packAt k w)

omit [Vacuum] in
theorem change (w : TermAt E s (tree S)) :
    Same E (pos j j (base S) (fib S) (fun x => (S x).ready) s)
      (fun x => (S x).package.ty) j :=
  constBeta p.sig w p.book

variable [WithVacuum]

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

variable [WithVacuum]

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

omit [Vacuum] in
theorem pull (w : Arrow F E m) : Slice F (S ∘ m) (d ∘ m) (e ∘ m) (f ∘ m) :=
  ⟨p.slab.pull w,p.dim.wk w,p.tag.pull w,p.cont.pull w⟩

omit [Vacuum] in
theorem range [Fits j] : Form E (channel S d e) j := p.slab.out p.dim p.tag

variable [Raised j] [Fits j]

omit [Raised j] [Vacuum] in
theorem here : TermAt E (route S d e f) (tree S) :=
  p.slab.scheme.recField p.dim p.tag p.cont
omit [Vacuum] in
theorem visit (u : TermAt E x (channel S d e)) :
    TermAt E (walk S d e f x) (tree S) :=
  use p.range p.slab.sig p.cont u

variable [WithVacuum]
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
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [WithVacuum]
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
omit [Vacuum] in
theorem tagUnit (r : TermAt E a (base S)) :
    TermAt E (brand S a) (fun x => unit 0 ⟶ (S x).A) :=
  funLam (one E 0) p.top (r.pull (one E 0).drop)

variable [Fits j]
omit [Vacuum] in
theorem brief (r : EqAt E a b (base S)) :
    Same E (field S a) (field S b) j :=
  imageSame p.top p.functions r.first r

omit [Vacuum] in
theorem gardenEq (r : TermAt E a (base S)) : Same E (garden S a) (rootChoice S a) (max 0 j) :=
  let b := one E 0
  let u := p.pull b.drop
  let g := b.wk b.drop
  piEq b b.same (u.brief (beta g (u.top.wk g.drop) ((r.pull b.drop).pull g.drop) b.var))

omit [Vacuum] in
theorem gardenAt (r : TermAt E a (base S)) : Form E (garden S a) j :=
  p.out (one E 0) (p.tagUnit r)

omit [Vacuum] in
theorem seedAt (r : TermAt E a (base S)) (v : TermAt E b (field S a)) :
    TermAt E (seed S a b) (garden S a) :=
  (funLam (one E 0) (p.send r) (v.pull (one E 0).drop)).conv (p.gardenEq r).rev

omit [Vacuum] in
theorem gatherAt (r : TermAt E a (base S)) (v : TermAt E u (garden S a)) :
    TermAt E (gather S a u) (field S a) :=
  use (one E 0) (p.send r) (v.conv (p.gardenEq r)) (sole E 0)

omit [Vacuum] in
theorem seedBeta (r : TermAt E a (base S)) (v : TermAt E b (field S a)) :
    EqAt E (gather S a (seed S a b)) b (field S a) :=
  beta (one E 0) ((p.send r).wk (one E 0).drop) (v.pull (one E 0).drop) (sole E 0)

omit [Vacuum] in
theorem spreadReady (r : TermAt E a (base S)) :
    Check E (spread S a) (fun x => field S a x ⟶ rootChoice S a x) (max j (max 0 j)) :=
  let h := p.send r
  let b := one h.bind 0
  Check.bind h ⟨funSpace b (h.wk h.drop),
    funLam b (h.wk h.drop) (h.var.pull b.drop)⟩

omit [Vacuum] in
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

omit [Vacuum] in
theorem pull (r : Arrow F E w) : Bud F (S ∘ w) (a ∘ w) (f ∘ w) :=
  ⟨p.slab.pull r,p.here.pull r,p.branch.pull r⟩
omit [Vacuum] in
theorem slice : Slice E S (K (unit 0)) (brand S a) f :=
  ⟨p.slab,one E 0,p.slab.tagUnit p.here,p.branch⟩
omit [Vacuum] in
theorem planted [Fits j] : TermAt E (plant S a f) (tree S) := p.slice.here
end Bud

end

end

end Annotated.Layered.Nova
