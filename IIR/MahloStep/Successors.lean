module

public import IIR.MahloStep.Realization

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

section
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {w : Y → X}
  {i j l k : Nat} {A B C P n m r h ξ η x y z e v u t a b c s f g d o : Obj X}
open Annotated.Counting

section
namespace Spec
variable (p : Spec j)
def startProof (a f r z : Term) :=
  transport j j p.sig (fn p.sig (U j) (fun b => (p.gate b).ty))
    (p.make a f) (p.get r Counting.zero) z (p.mark a (p.parts a f))

def baseProof (a f r z : Term) :=
  fn (p.chain r Counting.zero) (p.destination r Counting.zero)
    (fun _ => p.startProof a f r z)

def title (a f r z n c : Term) :=
  p.call a f (p.access a (p.readSlot (p.make a f) r z n c))
def laterProof (a f r z n c : Term) :=
  p.assess (p.title a f r z n c) (p.skip r) (p.readPath (p.make a f) r z n c)
    n (p.trim r n c)
def moreProof (a f r z n : Term) :=
  fn (p.chain r (Counting.next n)) (p.destination r (Counting.next n)) (p.laterProof a f r z n)
def decide (a f r z n : Term) :=
  chooseNat j (p.stage r) (p.baseProof a f r z) (p.moreProof a f r z) n
def test (a f r z : Term) := lam ℕᵢ (p.stage r) (p.decide a f r z)
def promise (a f r : Term) := fn (p.origin (p.make a f) r) (p.span r) (p.test a f r)
def verify (a f : Term) := lam p.track (p.startAt (p.make a f)) (p.promise a f)
def create (a f : Term) := p.box.pair (p.make a f) (p.verify a f)
end Spec

def startProof (S : X → Spec j) (a f r z : Obj X) :=
  fun x => (S x).startProof (a x) (f x) (r x) (z x)
def baseProof (S : X → Spec j) (a f r z : Obj X) :=
  fun x => (S x).baseProof (a x) (f x) (r x) (z x)
def title (S : X → Spec j) (a f r z n c : Obj X) :=
  fun x => (S x).title (a x) (f x) (r x) (z x) (n x) (c x)
def laterProof (S : X → Spec j) (a f r z n c : Obj X) :=
  fun x => (S x).laterProof (a x) (f x) (r x) (z x) (n x) (c x)
def moreProof (S : X → Spec j) (a f r z n : Obj X) :=
  fun x => (S x).moreProof (a x) (f x) (r x) (z x) (n x)
def decideAt (S : X → Spec j) (a f r z n : Obj X) :=
  fun x => (S x).decide (a x) (f x) (r x) (z x) (n x)
def test (S : X → Spec j) (a f r z : Obj X) :=
  fun x => (S x).test (a x) (f x) (r x) (z x)
def promise (S : X → Spec j) (a f r : Obj X) :=
  fun x => (S x).promise (a x) (f x) (r x)
def verify (S : X → Spec j) (a f : Obj X) :=
  fun x => (S x).verify (a x) (f x)
def create (S : X → Spec j) (a f : Obj X) :=
  fun x => (S x).create (a x) (f x)

namespace Germ
variable {S : X → Spec j} (p : Germ E S a f)
include p

variable [Raised j] [Fits j] [WithVacuum]

theorem titleAt (q : Trace E S (make S a f) r z n c) :
    TermAt E (title S a f r z n c) (wide S) :=
  p.point (p.slotChoice q.slotAt)

theorem titleInit (q : Trace E S (make S a f) r z n c) :
    TermAt E (readPath S (make S a f) r z n c)
      (origin S (dim S (title S a f r z n c)) (skip S r)) :=
  q.pathAtSkip.conv
    (p.slab.sourceEq (p.slab.skipAt q.trackAt) (p.createdBelow q.slotAt))

theorem laterAt (q : Trace E S (make S a f) r z n c) :
    TermAt E (laterProof S a f r z n c) (dest S r (succ n)) :=
  let k := p.slab.skipAt q.trackAt
  let t := p.slab.trimAt q.trackAt q.time q.links
  (p.slab.assessAt (p.titleAt q) k (p.titleInit q) q.time t).conv
    (p.slab.frontAlong (p.slab.skipEq q.trackAt q.time))

theorem startAt (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r)) :
    TermAt E (startProof S a f r z) (dest S r (K Counting.zero)) :=
  let d := p.slab.sig
  carryAt d ((p.slab.pull d.drop).place d.var)
    p.created (p.slab.getAt q (start E)) z₀ p.germ.marked

theorem firstRow (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r)) :
    TermAt E (baseProof S a f r z) (stage S r (K Counting.zero)) :=
  let k := p.slab.chainAt q (start E)
  funLam k (p.slab.destAt q (start E)) ((p.startAt q z₀).pull k.drop)

theorem laterRow (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r))
    (t₀ : Num E n) :
    TermAt E (moreProof S a f r z n) (stage S r (succ n)) :=
  let k := p.slab.chainAt q (increment t₀)
  let g := p.pull k.drop
  funLam k (p.slab.destAt q (increment t₀))
    (g.laterAt ⟨g.slab,g.created,q.pull k.drop,z₀.pull k.drop,t₀.pull k.drop,k.var⟩)
end Germ

end

namespace Germ
variable {S : X → Spec j} (p : Germ E S a f)
include p
variable [Raised j] [Fits j] [WithVacuum]

theorem decideAt' (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r))
    (t₀ : Num E n) : TermAt E (decideAt S a f r z n) (stage S r n) :=
  let d := nat E
  splitAt (p.slab.stages q) (p.firstRow q z₀)
    ((p.pull d.drop).laterRow (q.pull d.drop) (z₀.pull d.drop) d.var) t₀

theorem decideFirst (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r)) :
    EqAt E (decideAt S a f r z (K Counting.zero)) (baseProof S a f r z)
      (stage S r (K Counting.zero)) :=
  let d := nat E
  splitZero (p.slab.stages q) (p.firstRow q z₀)
    ((p.pull d.drop).laterRow (q.pull d.drop) (z₀.pull d.drop) d.var)

theorem decideNext (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r))
    (t₀ : Num E n) :
    EqAt E (decideAt S a f r z (succ n)) (moreProof S a f r z n) (stage S r (succ n)) :=
  let d := nat E
  splitNext (p.slab.stages q) (p.firstRow q z₀)
    ((p.pull d.drop).laterRow (q.pull d.drop) (z₀.pull d.drop) d.var) t₀

theorem checkTest (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r)) :
    Check E (test S a f r z) (span S r) j :=
  let d := nat E
  ⟨p.slab.spanAt q,lambda d (p.slab.stages q)
    ((p.pull d.drop).decideAt' (q.pull d.drop) (z₀.pull d.drop) d.var)⟩

theorem checkRow (q : TermAt E r (track S)) :
    Check E (promise S a f r) (Nova.startAt S (make S a f) r) j :=
  let d := p.slab.originAt p.created q
  ⟨p.slab.launch p.created q,
    funLam d (p.slab.spanAt q) ((p.pull d.drop).checkTest (q.pull d.drop) d.var).tm⟩

theorem verified : TermAt E (verify S a f) (witness S (make S a f)) :=
  let d := p.slab.trackAt
  lambda d (p.slab.entries p.created) ((p.pull d.drop).checkRow d.var).tm

theorem createdAt : TermAt E (create S a f) (wide S) :=
  p.slab.joinAt p.created p.verified

theorem peel (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r))
    (t₀ : Num E n) :
    EqAt E (fun x => (S x).examine (make S a f x) (verify S a f x) (r x) (z x) (n x))
      (decideAt S a f r z n) (stage S r n) := by
  let d := p.slab.trackAt
  let k := p.slab.originAt p.created q
  let m := nat E
  have b₁ := Check.enter d ((p.pull d.drop).checkRow d.var) q
  have b₂ := Check.step k ((p.pull k.drop).checkTest (q.pull k.drop) k.var) b₁ z₀
  let y := (p.pull m.drop).decideAt' (q.pull m.drop) (z₀.pull m.drop) m.var
  exact Check.step m ⟨p.slab.stages q,y⟩ b₂ t₀

theorem baseRead (q : TermAt E r (track S)) (z₀ : TermAt E z (origin S (make S a f) r))
    (c₀ : TermAt E c (chain S r (K Counting.zero))) :
    EqAt E (sample S (make S a f) (verify S a f) r z (K Counting.zero) c)
      (startProof S a f r z) (dest S r (K Counting.zero)) :=
  let k := p.slab.chainAt q (start E)
  let d := p.slab.destAt q (start E)
  let w := (p.peel q z₀ (start E)).thenEq (p.decideFirst q z₀)
  (arrowEq k d w c₀ c₀.same).thenEq
    (beta k (d.wk k.drop) ((p.startAt q z₀).pull k.drop) c₀)

theorem laterRead (q : Trace E S (make S a f) r z n c) :
    EqAt E (sample S (make S a f) (verify S a f) r z (succ n) c)
      (laterProof S a f r z n c) (dest S r (succ n)) :=
  let t := increment q.time
  let k := p.slab.chainAt q.trackAt t
  let d := p.slab.destAt q.trackAt t
  let w := (p.peel q.trackAt q.fromHere t).thenEq (p.decideNext q.trackAt q.fromHere q.time)
  let g := p.pull k.drop
  let l := g.laterAt ⟨g.slab,g.created,q.trackAt.pull k.drop,q.fromHere.pull k.drop,
    q.time.pull k.drop,k.var⟩
  (arrowEq k d w q.links q.links.same).thenEq (beta k (d.wk k.drop) l q.links)

end Germ

section
namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [WithVacuum]
include p

theorem expose (u₀ : TermAt E s (tree S)) (v₀ : TermAt E v (witness S s)) :
    EqAt E (heading S (joined S s v)) (addr S s (root S s v)) (base S) := by
  let a := p.sig
  let b := (p.pull a.drop).ready a.var
  let r := a.drop.comp b.drop
  let q := p.pull r
  let d := p.joinAt u₀ v₀
  let s₀ := p.dimAt d
  let l := (Link.unit (idle E)).extend a u₀ s₀ (p.box.beforeEq u₀ v₀ d.same).rev
  let l' := l.extend b v₀ (p.certAt d) (p.box.afterEq u₀ v₀ d.same).rev
  let t := a.var.pull b.drop
  exact (l'.terms q.top (q.read t (q.rootAt t b.var))).rev

theorem descendAt (k : Child E S s v e) :
    TermAt E (descend S s v e) (wide S) :=
  p.joinAt k.there k.travelAt

theorem followRaw (u₀ : TermAt E s (tree S)) (v₀ : TermAt E v (witness S s))
    (b₀ : TermAt E b (entry S s (root S s v))) :
    EqAt E (follow S (joined S s v) b)
      (descend S s v (touch S s (root S s v) b)) (wide S) := by
  let a := p.sig
  let z := (p.pull a.drop).ready a.var
  let r := a.drop.comp z.drop
  let q := p.pull r
  let d := p.joinAt u₀ v₀
  let s₀ := p.dimAt d
  let l := (Link.unit (idle E)).extend a u₀ s₀ (p.box.beforeEq u₀ v₀ d.same).rev
  let l' := l.extend z v₀ (p.certAt d) (p.box.afterEq u₀ v₀ d.same).rev
  let t := a.var.pull z.drop
  let k := q.index t (q.rootAt t z.var)
  let w := l'.extend k b₀ (b₀.conv (l'.types k)) b₀.same
  let p' := q.pull k.drop
  let c := t.pull k.drop
  let v' := z.var.pull k.drop
  let m := p'.touchAt c (p'.rootAt c v') k.var
  exact (w.terms p'.wideAt (p'.descendAt ⟨p',c,v',m⟩)).rev
end TypedFamily

namespace Germ
variable {S : X → Spec j} (p : Germ E S a f)
include p

variable [Raised j] [Fits j] [WithVacuum]

theorem rootBeta :
    EqAt E (root S (make S a f) (verify S a f)) (mark S a (parts S a f))
      (front S (make S a f)) := by
  let t := p.created
  let r := p.slab.blankAt t
  let h := p.slab.sig
  let d := (p.slab.pull h.drop).place h.var
  let k := p.slab.blankEq t (start E)
  let v := (reflexive h t).conv (pathLast h t k).rev
  let w := p.baseRead r v (p.slab.nilAt r)
  exact (w.conv (p.slab.frontAlong k)).thenEq (carryRight h d k v.same p.germ.marked)

theorem headBeta :
    EqAt E (heading S (create S a f)) a (base S) :=
  (p.slab.expose p.created p.verified).thenEq (p.germ.head p.rootBeta)
end Germ

end

namespace Germ
variable {S : X → Spec j} (p : Germ E S a f)
include p
variable [Raised j] [Fits j] [WithVacuum]

theorem prepare (b₀ : TermAt E b (field S a)) (e₀ : EqAt E e (seed S a b) (garden S a))
    (r₀ : TermAt E r (track S))
    (z₀ : TermAt E z (origin S (dim S (child S a f b)) r))
    (n₀ : Num E n) (c₀ : TermAt E c (chain S r n)) :
    Insert E S (make S a f) r n e z c :=
  ⟨p.slab,p.created,r₀,n₀,e₀.first.conv p.germ.slice.armsEq.rev,
    z₀.conv (p.slab.sourceEq r₀ (p.actual e₀ b₀)),c₀⟩

theorem resumed (b₀ : TermAt E b (field S a)) (e₀ : EqAt E e (seed S a b) (garden S a))
    (r₀ : TermAt E r (track S))
    (z₀ : TermAt E z (origin S (dim S (child S a f b)) r))
    (n₀ : Num E n) (c₀ : TermAt E c (chain S r n)) :
    EqAt E (assess S (child S a f b) r z n c)
      (advance S (make S a f) (verify S a f) e r z n c) (dest S r n) := by
  let i := p.prepare b₀ e₀ r₀ z₀ n₀ c₀
  let q := i.under
  let sw := (i.slotEq.conv p.germ.slice.armsEq).thenEq e₀
  let x₀ := p.pointEq (p.slotChoiceEq sw b₀)
  let g := p.slab.sourceEq r₀ (p.actual e₀ b₀)
  let w := i.pathEq.rev.conv g.rev
  let a₁ := p.slab.assessAlong x₀.rev i.back.rev w (p.titleInit q) n₀ i.readTail.rev
    (p.slab.trimAt q.trackAt q.time q.links)
  let k := p.slab.frontAlong (p.slab.shiftRest p.created r₀ n₀)
  exact a₁.thenEq ((p.laterRead q).rev.conv k)

theorem certBeta (b₀ : TermAt E b (field S a)) (e₀ : EqAt E e (seed S a b) (garden S a)) :
    EqAt E (cert S (child S a f b)) (travel S (make S a f) (verify S a f) e)
      (witness S (dim S (child S a f b))) := by
  let h : Child E S (make S a f) (verify S a f) e :=
    ⟨p.slab,p.created,p.verified,e₀.first.conv p.germ.slice.armsEq.rev⟩
  refine h.recovered (p.actual e₀ b₀) (p.slab.certAt (p.point b₀)) ?_
  intro Y F w r z n c k
  exact (p.pull k).resumed (b₀.pull k) (e₀.pull k)

theorem descendBeta (b₀ : TermAt E b (field S a)) (e₀ : EqAt E e (seed S a b) (garden S a)) :
    EqAt E (descend S (make S a f) (verify S a f) e) (child S a f b) (wide S) := by
  let h : Child E S (make S a f) (verify S a f) e :=
    ⟨p.slab,p.created,p.verified,e₀.first.conv p.germ.slice.armsEq.rev⟩
  let x₀ := p.point b₀
  have q := p.slab.box.pairEq (p.slab.dimAt x₀) h.there (p.slab.certAt x₀)
    h.travelAt (p.actual e₀ b₀) (p.certBeta b₀ e₀)
  exact q.rev.thenEq (p.slab.box.rebuild x₀)

theorem followEq (b₀ : TermAt E b (field S a)) :
    EqAt E (follow S (create S a f) b) (child S a f b) (wide S) :=
  let s := b₀.conv (p.slab.brief (p.germ.head p.rootBeta)).rev
  (p.slab.followRaw p.created p.verified s).thenEq
    (p.descendBeta b₀ (p.germ.touchEq p.rootBeta b₀))

theorem lowerBeta :
    EqAt E (offspring S (create S a f)) f (offspringType S a) := by
  let h := p.slab.brief p.headBeta.rev
  let d := p.shape
  let k := p.pull d.drop
  exact (etaAlong h (p.slab.wideAt.wk d.drop).same p.branches (k.followEq d.var).rev).rev

end Germ

end

section
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {w : Y → X}
  {i j l k : Nat} {A B C n m r h ξ η x y z e v u t a b c s f g d o : Obj X}
open Annotated.Counting

section
abbrev Pointed (L : Type) := L → Term → Term
abbrev Action (L : Type) := L → Term → Term → Term → Term → Term → Term

def expectation (P : Pointed X) (a : Obj X) := fun x => P x (a x)

namespace Spec
variable (p : Spec j)
def scope (P : Term → Term) (s v : Term) := P (p.box.pair s v)
def task (P : Term → Term) (s : Term) := pi (p.witness s) (p.scope P s)
def ask (l : Nat) (P : Term → Term) := fn p.sig (U (max j l)) (p.task P)
def interim (l : Nat) (P : Term → Term) (s : Term) :=
  val p.sig (U (max j l)) (p.ask l P) s
def startCase (l : Nat) (P : Term → Term) (s v : Term) :=
  blast l (p.scope P s v) ((p.gate s).fst (p.root s v))
def trivial (l : Nat) (P : Term → Term) (s : Term) :=
  lam (p.witness s) (p.scope P s) (p.startCase l P s)
def actions (l : Nat) (P : Term → Term) (R : Term → Term → Term → Term → Term → Term) :
    Actions :=
  ⟨fun z o => p.trivial l P (p.parent.stop z o),
    fun d f _ => p.trivial l P (p.parent.arg d f),
    fun d e f h =>
      let t := p.parent.recField d e f
      lam (p.witness t) (p.scope P t) (R d e f h)⟩
end Spec

def task (S : X → Spec j) (P : Pointed X) (s : Obj X) := fun x => (S x).task (P x) (s x)
def ask (S : X → Spec j) (l : Nat) (P : Pointed X) := fun x => (S x).ask l (P x)
def interim (S : X → Spec j) (l : Nat) (P : Pointed X) (s : Obj X) :=
  fun x => (S x).interim l (P x) (s x)
def trivial (S : X → Spec j) (l : Nat) (P : Pointed X) (s : Obj X) :=
  fun x => (S x).trivial l (P x) (s x)
def actions (S : X → Spec j) (l : Nat) (P : Pointed X) (R : Action X) :=
  fun x => (S x).actions l (P x) (R x)
def work (R : Action X) (d e f h v : Obj X) :=
  fun x => R x (d x) (e x) (f x) (h x) (v x)
def duties (S : X → Spec j) (l : Nat) (P : Pointed X) (d e f : Obj X) :=
  line j (max j l) (base S) (fib S) (ask S l P) (channel S d e) f

structure Aim (E : Base X) (S : X → Spec j) (l : Nat) (P : Pointed X) : Prop where
  slab : TypedFamily E S
  form : ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃w : Y → X⦄ ⦃x : Obj Y⦄, Arrow F E w →
    TermAt F x (wide (S ∘ w)) → Form F (expectation (P ∘ w) x) l

namespace Aim
variable {S : X → Spec j} {P : Pointed X} {R : Action X}
variable (p : Aim E S l P)
include p

theorem pull (u : Arrow F E w) : Aim F (S ∘ w) l (P ∘ w) where
  slab := p.slab.pull u
  form := fun _ _ _ _ z => p.form (u.comp z)

theorem target (m : TermAt E t (wide S)) : Form E (expectation P t) l :=
  p.form (idle E) m

variable [Raised j] [Fits j] [WithVacuum]
theorem varies (m : EqAt E t u (wide S)) :
    Same E (expectation P t) (expectation P u) l :=
  let g := p.slab.wideAt
  sameFill g (p.form g.drop g.var) m.first m.second m

theorem scope (a₀ : TermAt E s (tree S)) :
    Form (p.slab.ready a₀).bind (fun x => (S x.1).scope (P x.1) (s x.1) x.2) l :=
  let b := p.slab.ready a₀
  p.form b.drop ((p.slab.pull b.drop).joinAt (a₀.pull b.drop) b.var)

theorem taskAt (a₀ : TermAt E s (tree S)) : Form E (task S P s) (max j l) :=
  makePi (p.slab.ready a₀) (p.scope a₀)

variable [Fits l]
theorem question :
    TermAt E (ask S l P) (fun x => (S x).sig ⟶ U (max j l)) :=
  let d := p.slab.sig
  chooseType d ((p.pull d.drop).taskAt d.var)

theorem disclose (a₀ : TermAt E s (tree S)) :
    Same E (interim S l P s) (task S P s) (max j l) :=
  let d := p.slab.sig
  letType d ((p.pull d.drop).taskAt d.var) a₀

theorem dead (a₀ : TermAt E s (tree S)) (b₀ : Same E (width S s) (K falsehood) 0) :
    TermAt E (trivial S l P s) (interim S l P s) :=
  let d := p.slab.ready a₀
  let t := a₀.pull d.drop
  let q := p.slab.pull d.drop
  let e := (q.gate t).before (q.rootAt t d.var)
  (lambda d (p.scope a₀) (blastAt (p.scope a₀) (e.conv (b₀.pull d.drop)))).conv (p.disclose a₀).rev
end Aim

end

section
namespace Spec
variable (p : Spec j)
def walk (d e f b : Term) := val (p.out d e) p.sig f b
def strand (l : Nat) (P : Term → Term) (d e f b : Term) :=
  p.interim l P (p.walk d e f b)
def applyStrand (l : Nat) (P : Term → Term) (d e f h b : Term) :=
  app (p.out d e) (p.strand l P d e f) h b
def receive (l : Nat) (P : Term → Term) (d e f h b v : Term) :=
  let s := p.walk d e f b
  app (p.witness s) (p.scope P s) (p.applyStrand l P d e f h b) v
def react (l : Nat) (P : Term → Term) (d e f h v b : Term) :=
  let s := p.parent.recField d e f
  let index := p.slot s (p.root s v) b
  p.receive l P d e f h index (p.travel s v index)
end Spec

def applyStrand (S : X → Spec j) (l : Nat) (P : Pointed X) (d e f h b : Obj X) :=
  fun x => (S x).applyStrand l (P x) (d x) (e x) (f x) (h x) (b x)
def receive (S : X → Spec j) (l : Nat) (P : Pointed X) (d e f h b v : Obj X) :=
  fun x => (S x).receive l (P x) (d x) (e x) (f x) (h x) (b x) (v x)
def react (S : X → Spec j) (l : Nat) (P : Pointed X) (d e f h v b : Obj X) :=
  fun x => (S x).react l (P x) (d x) (e x) (f x) (h x) (v x) (b x)

structure Answer (E : Base X) (S : X → Spec j) (l : Nat) (P : Pointed X)
    (d e f h : Obj X) : Prop where
  aim : Aim E S l P
  slice : Slice E S d e f
  value : TermAt E h (duties S l P d e f)

namespace Answer
variable {S : X → Spec j} {P : Pointed X} {R : Action X}
variable (p : Answer E S l P d e f h)
include p

theorem pull (b : Arrow F E w) : Answer F (S ∘ w) l (P ∘ w)
    (d ∘ w) (e ∘ w) (f ∘ w) (h ∘ w) :=
  ⟨p.aim.pull b,p.slice.pull b,p.value.pull b⟩

variable [Raised j] [Fits j] [WithVacuum] [Fits l]
theorem rows : Form p.slice.range.bind
    (fun z => (S z.1).strand l (P z.1) (d z.1) (e z.1) (f z.1) z.2) (max j l) :=
  let a := p.slice.range
  let q := p.pull a.drop
  mapType q.aim.slab.sig q.aim.question (q.slice.visit a.var)

theorem request (b₀ : TermAt E b (channel S d e)) :
    TermAt E (applyStrand S l P d e f h b) (task S P (walk S d e f b)) :=
  (applyTerm p.slice.range p.rows p.value b₀).conv (p.aim.disclose (p.slice.visit b₀))

theorem receiveAt (b₀ : TermAt E b (channel S d e))
    (t₀ : TermAt E t (witness S (walk S d e f b))) :
    TermAt E (receive S l P d e f h b t)
      (expectation P (joined S (walk S d e f b) t)) :=
  let s₀ := p.slice.visit b₀
  applyTerm (p.aim.slab.ready s₀) (p.aim.scope s₀) (p.request b₀) t₀

omit [Fits l] in
theorem joinChange (m : TermAt E b (arms S (route S d e f)))
    (t₀ : TermAt E t (witness S (nextAt S (route S d e f) b))) :
    EqAt E (joined S (walk S d e f b) t) (joined S (nextAt S (route S d e f) b) t)
      (wide S) :=
  let q := p.slice.nextEq (m.conv p.slice.armsEq)
  let t₁ := t₀.conv (p.aim.slab.witnessEq q)
  p.aim.slab.box.pairEq q.second q.first t₁ t₀ q.rev t₁.same

theorem direct (m : TermAt E b (arms S (route S d e f)))
    (t₀ : TermAt E t (witness S (nextAt S (route S d e f) b))) :
    TermAt E (receive S l P d e f h b t)
      (expectation P (joined S (nextAt S (route S d e f) b) t)) :=
  let b₀ := m.conv p.slice.armsEq
  let q := p.slice.nextEq b₀
  (p.receiveAt b₀ (t₀.conv (p.aim.slab.witnessEq q))).conv (p.aim.varies (p.joinChange m t₀))
end Answer

end

section
def planted (S : X → Spec j) (d e f v : Obj X) := joined S (route S d e f) v

namespace Answer
variable {S : X → Spec j} {P : Pointed X} {R : Action X}
variable (p : Answer E S l P d e f h)
include p

variable [Raised j] [Fits j] [WithVacuum] [Fits l]

omit [Fits l] in
theorem has (v₀ : TermAt E v (witness S (route S d e f))) :
    TermAt E (planted S d e f v) (wide S) :=
  p.aim.slab.joinAt p.slice.here v₀

omit [Fits l] in
theorem pick (v₀ : TermAt E v (witness S (route S d e f)))
    (b₀ : TermAt E b (field S (heading S (planted S d e f v)))) :
    Child E S (route S d e f) v
      (touch S (route S d e f) (root S (route S d e f) v) b) :=
  let w := p.aim.slab
  let s := p.slice.here
  let h := b₀.conv (w.brief (w.expose s v₀))
  ⟨w,s,v₀,w.touchAt s (w.rootAt s v₀) h⟩

omit [Fits l] in
theorem readPick (v₀ : TermAt E v (witness S (route S d e f)))
    (b₀ : TermAt E b (field S (heading S (planted S d e f v)))) :
    EqAt E (child S (heading S (planted S d e f v)) (offspring S (planted S d e f v)) b)
      (descend S (route S d e f) v
        (touch S (route S d e f) (root S (route S d e f) v) b)) (wide S) :=
  let w := p.aim.slab
  let s := p.slice.here
  let k := b₀.conv (w.brief (w.expose s v₀))
  (w.followBeta (p.has v₀) b₀).thenEq (w.followRaw s v₀ k)

theorem reactAt (v₀ : TermAt E v (witness S (route S d e f)))
    (b₀ : TermAt E b (field S (heading S (planted S d e f v)))) :
    TermAt E (react S l P d e f h v b)
      (expectation P (child S (heading S (planted S d e f v))
        (offspring S (planted S d e f v)) b)) :=
  let t := p.pick v₀ b₀
  (p.direct t.select t.travelAt).conv (p.aim.varies (p.readPick v₀ b₀)).rev
end Answer

structure Run (E : Base X) (S : X → Spec j) (l : Nat) (P : Pointed X) (R : Action X) : Prop where
  aim : Aim E S l P
  step : ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃w : Y → X⦄ ⦃d e f h v : Obj Y⦄,
    Arrow F E w → Answer F (S ∘ w) l (P ∘ w) d e f h →
    TermAt F v (witness (S ∘ w) (route (S ∘ w) d e f)) →
    TermAt F (work (R ∘ w) d e f h v)
      (expectation (P ∘ w) (planted (S ∘ w) d e f v))

namespace Run
variable {S : X → Spec j} {P : Pointed X} {R : Action X}
variable (p : Run E S l P R)
include p

theorem pull (q : Arrow F E w) :
    Run F (S ∘ w) l (P ∘ w) (R ∘ w) :=
  ⟨p.aim.pull q,fun _ _ _ _ _ _ _ _ r => p.step (q.comp r)⟩

variable [Raised j] [Fits j] [WithVacuum] [Fits l]
theorem algebra :
    Steps E j (max j l) (base S) (fib S) (ask S l P) (actions S l P R) := by
  let u := p.aim.slab
  refine ⟨u.scheme,p.aim.question,?_,?_,?_⟩
  · intro Y F w z o k t r
    let q := p.aim.pull k
    exact q.dead (q.slab.scheme.stop t r) (q.slab.stopWidth t r)
  · intro Y F w a f h k t r _
    let q := p.aim.pull k
    exact q.dead (q.slab.scheme.arg t r) (q.slab.argWidth t r)
  · intro Y F w d e f h k t r s v
    let q := p.aim.pull k
    let a : Answer F (S ∘ w) l (P ∘ w) d e f h := ⟨q,⟨q.slab,t,r,s⟩,v⟩
    let g := a.slice.here
    let b := q.slab.ready g
    let z := p.step (k.comp b.drop) (a.pull b.drop) b.var
    exact (lambda b (q.scope g) z).conv (q.disclose g).rev
end Run

end

section
namespace Spec
variable (p : Spec j) (l : Nat) (P : Term → Term) (R : Term → Term → Term → Term → Term → Term)

def value (s : Term) := (p.actions l P R).fold p.parent (max j l) (p.ask l P) s
def calls (d e f : Term) := (p.actions l P R).calls p.parent (max j l) (p.ask l P) (p.out d e) f
def atNode (s v : Term) := app (p.witness s) (p.scope P s) (p.value l P R s) v
def execute (x : Term) := p.atNode l P R (p.dim x) (p.cert x)
end Spec

def value (S : X → Spec j) (l : Nat) (P : Pointed X) (R : Action X) (s : Obj X) :=
  fun x => (S x).value l (P x) (R x) (s x)
def calls (S : X → Spec j) (l : Nat) (P : Pointed X) (R : Action X) (d e f : Obj X) :=
  fun x => (S x).calls l (P x) (R x) (d x) (e x) (f x)
def atNode (S : X → Spec j) (l : Nat) (P : Pointed X) (R : Action X) (s v : Obj X) :=
  fun x => (S x).atNode l (P x) (R x) (s x) (v x)
def execute (S : X → Spec j) (l : Nat) (P : Pointed X) (R : Action X) (x : Obj X) :=
  fun y => (S y).execute l (P y) (R y) (x y)

namespace Run
variable {S : X → Spec j} {P : Pointed X} {R : Action X}
variable (p : Run E S l P R)
include p

variable [Raised j] [Fits j] [WithVacuum] [Fits l]

theorem valueAt (s₀ : TermAt E s (tree S)) :
    TermAt E (value S l P R s) (task S P s) :=
  (p.algebra.viaAt s₀).conv (p.aim.disclose s₀)

theorem calculate (s₀ : TermAt E s (tree S)) (v₀ : TermAt E v (witness S s)) :
    TermAt E (atNode S l P R s v) (expectation P (joined S s v)) :=
  applyTerm (p.aim.slab.ready s₀) (p.aim.scope s₀) (p.valueAt s₀) v₀

theorem issue (g : Slice E S d e f) :
    Answer E S l P d e f (calls S l P R d e f) :=
  ⟨p.aim,g,p.algebra.rayAt g.range g.cont⟩

theorem dispatch (g : Slice E S d e f) (v₀ : TermAt E v (witness S (route S d e f))) :
    EqAt E (atNode S l P R (route S d e f) v)
      (work R d e f (calls S l P R d e f) v) (expectation P (planted S d e f v)) := by
  let s := g.here
  let b := p.aim.slab.ready s
  let a := p.issue g
  let q := (p.algebra.atRec g.dim g.tag g.cont).conv (p.aim.disclose s)
  let z := p.step b.drop (a.pull b.drop) b.var
  exact (applyEq b (p.aim.scope s) q v₀ v₀.same).thenEq (beta b (p.aim.scope s) z v₀)

theorem executeAt (w : TermAt E x (wide S)) :
    TermAt E (execute S l P R x) (expectation P x) :=
  let u := p.aim.slab
  (p.calculate (u.dimAt w) (u.certAt w)).conv (p.aim.varies (u.box.rebuild w))

theorem executePack (s₀ : TermAt E s (tree S)) (v₀ : TermAt E v (witness S s)) :
    EqAt E (atNode S l P R s v)
      (execute S l P R (joined S s v)) (expectation P (joined S s v)) := by
  let t := p.aim.slab
  let a := t.sig
  let b := (t.pull a.drop).ready a.var
  let r := a.drop.comp b.drop
  let q := p.pull r
  let d := t.joinAt s₀ v₀
  let s₁ := t.dimAt d
  let k := (Link.unit (idle E)).extend a s₀ s₁ (t.box.beforeEq s₀ v₀ d.same).rev
  let k' := k.extend b v₀ (t.certAt d) (t.box.afterEq s₀ v₀ d.same).rev
  let z := a.var.pull b.drop
  exact k'.terms (q.aim.target (q.aim.slab.joinAt z b.var)) (q.calculate z b.var)
end Run

end

end

end Annotated.Layered.Nova
