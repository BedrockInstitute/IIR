module

public import IIR.MahloStep.FreeData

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
open Annotated.Counting

section
namespace Spec
variable (p : Spec j)

def flip (s r z : Term) :=
  transport j j p.sig (fn p.sig (U j) (fun a => ident j p.sig a s))
    s (p.get r Counting.zero) z (refl j p.sig s)
def first (r : Term) := p.get r (Counting.next Counting.zero)
def restore (s r z n c : Term) :=
  transport j j p.sig (fn p.sig (U j) (fun a => (p.edge a (p.first r)).ty))
    (p.get r Counting.zero) s (p.flip s r z) (p.firstStep r n c)
def readSlot (s r z n c : Term) :=
  (p.edge s (p.first r)).fst (p.restore s r z n c)
def readPath (s r z n c : Term) :=
  (p.edge s (p.first r)).snd (p.restore s r z n c)

def advance (s v e r z n c : Term) :=
  p.sample s v (p.shift s r) (refl j p.sig s)
    (Counting.next n) (p.insertEdge s r n e z c)

def travel (s v e : Term) :=
  let t := p.next s e
  lam p.track (p.startAt t) fun r =>
    fn (p.origin t r) (p.span r) fun z =>
      lam ℕᵢ (p.stage r) fun n =>
        fn (p.chain r n) (p.destination r n) (p.advance s v e r z n)
end Spec

def first (S : X → Spec j) (r : Obj X) := fun x => (S x).first (r x)
def restore (S : X → Spec j) (s r z n c : Obj X) :=
  fun x => (S x).restore (s x) (r x) (z x) (n x) (c x)
def readSlot (S : X → Spec j) (s r z n c : Obj X) :=
  fun x => (S x).readSlot (s x) (r x) (z x) (n x) (c x)
def readPath (S : X → Spec j) (s r z n c : Obj X) :=
  fun x => (S x).readPath (s x) (r x) (z x) (n x) (c x)
def advance (S : X → Spec j) (s v e r z n c : Obj X) :=
  fun x => (S x).advance (s x) (v x) (e x) (r x) (z x) (n x) (c x)
def travel (S : X → Spec j) (s v e : Obj X) :=
  fun x => (S x).travel (s x) (v x) (e x)

structure Trace (E : Base X) (S : X → Spec j) (s r z n c : Obj X) : Prop where
  slab : TypedFamily E S
  atTop : TermAt E s (tree S)
  trackAt : TermAt E r (track S)
  fromHere : TermAt E z (origin S s r)
  time : Num E n
  links : TermAt E c (chain S r (succ n))

namespace Trace
variable {S : X → Spec j} (p : Trace E S s r z n c)
include p

theorem pull (a₀ : Arrow F E w) :
    Trace F (S ∘ w) (s ∘ w) (r ∘ w) (z ∘ w) (n ∘ w) (c ∘ w) :=
  ⟨p.slab.pull a₀,p.atTop.pull a₀,p.trackAt.pull a₀,p.fromHere.pull a₀,
    p.time.pull a₀,p.links.pull a₀⟩

variable [Raised j] [Fits j]
theorem firstAt : TermAt E (first S r) (tree S) :=
  p.slab.getAt p.trackAt (increment (start E))

variable [WithVacuum]
theorem recover : TermAt E (restore S s r z n c) (edge S s (first S r)) := by
  let h := p.slab.sig
  let a := p.slab.getAt p.trackAt (start E)
  let d := (p.slab.pull h.drop).link h.var (p.firstAt.pull h.drop)
  let w := invertAt h p.atTop a p.fromHere
  exact carryAt h d a p.atTop w (p.slab.firstStepAt p.trackAt p.time p.links)

theorem slotAt : TermAt E (readSlot S s r z n c) (arms S s) :=
  (p.slab.join p.atTop p.firstAt).before p.recover

theorem path : TermAt E (readPath S s r z n c)
    (pathAt j (tree S) (nextAt S s (readSlot S s r z n c)) (first S r)) :=
  (p.slab.join p.atTop p.firstAt).after p.recover

theorem pathAtSkip : TermAt E (readPath S s r z n c)
    (origin S (nextAt S s (readSlot S s r z n c)) (skip S r)) :=
  p.path.conv (pathLast p.slab.sig (p.slab.nextAt' p.atTop p.slotAt)
    (p.slab.skipEq p.trackAt (start E))).rev
end Trace

end

namespace Insert
variable {S : X → Spec j} (p : Insert E S s r n e u c)
include p
variable [Raised j] [Fits j] [WithVacuum]

theorem under : Trace E S s (shift S s r) (confirm j (tree S) s)
    n (insertEdge S s r n e u c) :=
  ⟨p.slab,p.top,p.pushed,(reflexive p.slab.sig p.top).conv
    (pathLast p.slab.sig p.top (p.slab.shiftFirst p.top p.route)).rev,p.len,p.give⟩

omit [WithVacuum] in
theorem startEq :
    EqAt E (first S (shift S s r)) (get S r (K Counting.zero)) (tree S) :=
  p.slab.shiftRest p.top p.route (start E)

theorem restoreEq :
    EqAt E (restore S s (shift S s r) (confirm j (tree S) s) n (insertEdge S s r n e u c))
      (segment S s (get S r (K Counting.zero)) e u) (edge S s (get S r (K Counting.zero))) := by
  let h := p.slab.sig
  let v := p.slab.shiftFirst p.top p.route
  let d := (p.slab.pull h.drop).link h.var (p.under.firstAt.pull h.drop)
  have w := carryLeft h d v (invertEq h p.top v)
    (p.slab.firstStepAt p.pushed p.len p.give)
  exact (w.conv (p.slab.edgeAlong p.top.same p.startEq)).thenEq p.readFirst

theorem slotEq :
    EqAt E (readSlot S s (shift S s r) (confirm j (tree S) s) n (insertEdge S s r n e u c))
      e (arms S s) := by
  let h := p.slab.sig
  let m := (p.slab.pull h.drop).join (p.top.pull h.drop) h.var
  let z := p.startEq.rev
  let d := p.slab.join p.top z.first
  let l := (Link.unit (idle E)).extend h z.first z.second z
  let q := l.extend m.form p.piece p.under.recover p.restoreEq.rev
  let o := m.pull m.form.drop
  have b := q.terms o.base (o.before m.form.var)
  exact b.rev.thenEq (d.beforeEq p.index p.init p.piece.same)

theorem pathEq :
    EqAt E (readPath S s (shift S s r) (confirm j (tree S) s) n (insertEdge S s r n e u c))
      u (origin S (nextAt S s e) r) := by
  let h := p.slab.sig
  let m := (p.slab.pull h.drop).join (p.top.pull h.drop) h.var
  let z := p.startEq.rev
  let d := p.slab.join p.top z.first
  let l := (Link.unit (idle E)).extend h z.first z.second z
  let q := l.extend m.form p.piece p.under.recover p.restoreEq.rev
  let o := m.pull m.form.drop
  have b := q.terms (specialize o.base o.tail (o.before m.form.var)) (o.after m.form.var)
  have k := sameFill d.base d.tail (d.before p.piece) p.index
    (d.beforeEq p.index p.init p.piece.same)
  exact (b.rev.conv k).thenEq (d.afterEq p.index p.init p.piece.same)

end Insert

section
structure Child (E : Base X) (S : X → Spec j) (s v e : Obj X) : Prop where
  slab : TypedFamily E S
  top : TermAt E s (tree S)
  cert : TermAt E v (witness S s)
  select : TermAt E e (arms S s)

namespace Child
variable {S : X → Spec j} (p : Child E S s v e)
include p

theorem pull (d : Arrow F E w) :
    Child F (S ∘ w) (s ∘ w) (v ∘ w) (e ∘ w) :=
  ⟨p.slab.pull d,p.top.pull d,p.cert.pull d,p.select.pull d⟩

variable [Raised j] [Fits j] [WithVacuum]
theorem there :
    TermAt E (nextAt S s e) (tree S) :=
  p.slab.nextAt' p.top p.select

omit [Raised j] [Fits j] [WithVacuum] in
theorem insert (q : TermAt E r (track S)) (i₀ : TermAt E z (origin S (nextAt S s e) r))
    (t₀ : Num E n) (c₀ : TermAt E c (chain S r n)) : Insert E S s r n e z c :=
  ⟨p.slab,p.top,q,t₀,p.select,i₀,c₀⟩

theorem advanceAt (q : TermAt E r (track S)) (i₀ : TermAt E z (origin S (nextAt S s e) r))
    (t₀ : Num E n) (c₀ : TermAt E c (chain S r n)) :
    TermAt E (advance S s v e r z n c) (dest S r n) :=
  let i := p.insert q i₀ t₀ c₀
  (p.slab.sampleAt p.top p.cert i.pushed i.under.fromHere (increment t₀) i.give).conv
    (p.slab.frontAlong (p.slab.shiftRest p.top q t₀))

theorem travelAt : TermAt E (travel S s v e) (witness S (nextAt S s e)) := by
  let a := p.slab.trackAt
  let P := p.pull a.drop
  let b := P.slab.originAt P.there a.var
  let d := nat b.bind
  let u := b.drop.comp d.drop
  let g := (P.pull u).slab
  let rw := a.var.pull u
  let c := g.chainAt rw d.var
  let y := u.comp c.drop
  let h := (P.pull y).advanceAt (a.var.pull y) (b.var.pull (d.drop.comp c.drop))
    (d.var.pull c.drop) c.var
  exact lambda a (p.slab.entries p.there) (funLam b (P.slab.spanAt a.var)
    (lambda d ((P.pull b.drop).slab.stages (a.var.pull b.drop))
      (funLam c (g.destAt rw d.var) h)))
end Child

end

section
omit [Vacuum] in
theorem etaAlong {D D' T : Family X}
    (h : Same E a b i) (w : Same (Form.bind h.first) D D' j)
    (q : TermAt E f (prod a D))
    (e₀ : EqAt (Form.bind h.first)
      (act (a ∘ Prod.fst) (D ∘ (fun z => (z.1.1,z.2))) (f ∘ Prod.fst) Prod.snd)
      T D) :
    EqAt E f (abs b D' T) (prod a D) :=
  (eta h.first w.first q).rev.thenEq (lambdaAlong h w e₀)

omit [Vacuum] in
theorem etaAt {D T : Family X}
    (h : Form E a i) (w : Form h.bind D j) (q : TermAt E f (prod a D))
    (e₀ : EqAt h.bind
      (act (a ∘ Prod.fst) (D ∘ (fun z => (z.1.1,z.2))) (f ∘ Prod.fst) Prod.snd)
      T D) :
    EqAt E f (abs a D T) (prod a D) :=
  etaAlong h.same w.same q e₀

omit [Vacuum] in
theorem etaFn {T : Family X}
    (h : Form E a i) (w : Form E b j)
    (q : TermAt E f (fun x => a x ⟶ b x))
    (e₀ : EqAt h.bind
      (call (a ∘ Prod.fst) (b ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd)
      T (b ∘ Prod.fst)) :
    EqAt E f (funOf a b T) (fun x => a x ⟶ b x) :=
  etaAt h (w.wk h.drop) q e₀

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [WithVacuum]
include p

omit [WithVacuum] [Vacuum] in
theorem sourceEq (q : TermAt E r (track S)) (u₀ : EqAt E s t (tree S)) :
    Same E (origin S s r) (origin S t r) j :=
  let g := p.sig
  sameFill g (idForm (g.wk g.drop) g.var ((p.getAt q (start E)).pull g.drop))
    u₀.first u₀.second u₀

theorem launchEq (q : TermAt E r (track S)) (u₀ : EqAt E s t (tree S)) :
    Same E (startAt S s r) (startAt S t r) j := by
  have v := funEq (p.originAt u₀.first q) (p.sourceEq q u₀) (p.spanAt q).same
  rw [Nat.max_self] at v
  exact v

theorem witnessEq (u₀ : EqAt E s t (tree S)) :
    Same E (witness S s) (witness S t) j :=
  sameFill p.sig ((p.pull p.sig.drop).ready p.sig.var) u₀.first u₀.second u₀
end TypedFamily

end

namespace Child
variable {S : X → Spec j} (p : Child E S s v e)
include p
variable [Raised j] [Fits j] [WithVacuum]

theorem recovered (b₀ : EqAt E t (nextAt S s e) (tree S))
    (b₁ : TermAt E y (witness S t))
    (b₂ : ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃w : Y → X⦄ ⦃r z n c : Obj Y⦄,
      Arrow F E w → TermAt F r (track (S ∘ w)) →
      TermAt F z (origin (S ∘ w) (t ∘ w) r) → Num F n → TermAt F c (chain (S ∘ w) r n) →
      EqAt F (sample (S ∘ w) (t ∘ w) (y ∘ w) r z n c)
        (advance (S ∘ w) (s ∘ w) (v ∘ w) (e ∘ w) r z n c) (dest (S ∘ w) r n)) :
    EqAt E y (travel S s v e) (witness S t) := by
  let a := p.slab.trackAt
  let q := p.slab.pull a.drop
  let z := b₀.pull a.drop
  let r := a.var
  let b := q.originAt z.first r
  let d := nat b.bind
  let u := b.drop.comp d.drop
  let k := q.pull u
  let c := k.chainAt (r.pull u) d.var
  let f := (a.drop.comp u).comp c.drop
  have x₁ := applyTerm (a.wk a.drop)
    ((p.slab.entries b₀.first).wk (a.drop.pair a)) (b₁.pull a.drop) r
  have x₂ := use (b.wk b.drop) ((q.spanAt r).wk b.drop) (x₁.pull b.drop) b.var
  have x₃ := applyTerm (d.wk d.drop)
    (((q.pull b.drop).stages (r.pull b.drop)).wk (d.drop.pair d)) (x₂.pull d.drop) d.var
  have e₃ := b₂ f (r.pull (u.comp c.drop)) (b.var.pull (d.drop.comp c.drop))
    (d.var.pull c.drop) c.var
  have e₂ := etaFn c (k.destAt (r.pull u) d.var) x₃ e₃
  have e₁ := etaAt d ((q.pull b.drop).stages (r.pull b.drop)) x₂ e₂
  have e₀ := etaAlong (q.sourceEq r z) ((q.spanAt r).wk b.drop).same x₁ e₁
  exact etaAlong a.same (q.launchEq r z) b₁ e₀

end Child

section
namespace Spec
variable (p : Spec j)

def box := cell j j p.sig p.witness
def dim (x : Term) := p.box.fst x
def cert (x : Term) := p.box.snd x
def header (x : Term) := p.root (p.dim x) (p.cert x)
def heading (x : Term) := p.addr (p.dim x) (p.header x)
def locate (x b : Term) := p.slot (p.dim x) (p.header x) b
def descend (s v e : Term) := p.box.pair (p.next s e) (p.travel s v e)
def follow (x b : Term) :=
  p.descend (p.dim x) (p.cert x) (p.locate x b)
def offspring (x : Term) := fn (p.field (p.heading x)) p.box.ty (p.follow x)
def line (a : Term) := p.field a ⟶ p.box.ty
def call (a f b : Term) := val (p.field a) p.box.ty f b
def parts (a f : Term) :=
  fn (p.garden a) p.sig (fun e => p.dim (p.call a f (p.access a e)))
def make (a f : Term) := p.plant a (p.parts a f)
def assess (x r z n c : Term) := p.sample (p.dim x) (p.cert x) r z n c
end Spec

def wide (S : X → Spec j) := fun x => (S x).box.ty
def joined (S : X → Spec j) (s v : Obj X) := fun x => (S x).box.pair (s x) (v x)
def dim (S : X → Spec j) (a : Obj X) := fun x => (S x).dim (a x)
def cert (S : X → Spec j) (a : Obj X) := fun x => (S x).cert (a x)
def header (S : X → Spec j) (a : Obj X) := fun x => (S x).header (a x)
def heading (S : X → Spec j) (a : Obj X) := fun x => (S x).heading (a x)
def locate (S : X → Spec j) (a b : Obj X) := fun x => (S x).locate (a x) (b x)
def descend (S : X → Spec j) (s v e : Obj X) := fun x => (S x).descend (s x) (v x) (e x)
def follow (S : X → Spec j) (a b : Obj X) := fun x => (S x).follow (a x) (b x)
def offspring (S : X → Spec j) (a : Obj X) := fun x => (S x).offspring (a x)
def offspringType (S : X → Spec j) (a : Obj X) := fun x => (S x).line (a x)
def child (S : X → Spec j) (a f b : Obj X) := fun x => (S x).call (a x) (f x) (b x)
def parts (S : X → Spec j) (a f : Obj X) := fun x => (S x).parts (a x) (f x)
def make (S : X → Spec j) (a f : Obj X) := fun x => (S x).make (a x) (f x)
def assess (S : X → Spec j) (x r z n c : Obj X) :=
  fun w => (S w).assess (x w) (r w) (z w) (n w) (c w)

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [WithVacuum]
include p

theorem box : Cell E j j (tree S) (fun x => (S x.1).witness x.2) :=
  ⟨p.sig,(p.pull p.sig.drop).ready p.sig.var⟩

theorem wideAt : Form E (wide S) j := p.box.form.level (Nat.max_self _)

theorem joinAt (h₀ : TermAt E s (tree S)) (u₀ : TermAt E v (witness S s)) :
    TermAt E (joined S s v) (wide S) :=
  p.box.packAt h₀ u₀

theorem dimAt (a₀ : TermAt E x (wide S)) : TermAt E (dim S x) (tree S) :=
  p.box.before a₀

theorem certAt (a₀ : TermAt E x (wide S)) : TermAt E (cert S x) (witness S (dim S x)) :=
  p.box.after a₀

theorem headerAt (a₀ : TermAt E x (wide S)) : TermAt E (header S x) (front S (dim S x)) :=
  p.rootAt (p.dimAt a₀) (p.certAt a₀)

theorem headingAt (a₀ : TermAt E x (wide S)) : TermAt E (heading S x) (base S) :=
  p.read (p.dimAt a₀) (p.headerAt a₀)

theorem fieldAt (a₀ : TermAt E x (wide S)) : Form E (field S (heading S x)) j :=
  p.send (p.headingAt a₀)

theorem childAt (a₀ : TermAt E x (wide S)) (b₀ : TermAt E b (field S (heading S x))) :
    Child E S (dim S x) (cert S x) (locate S x b) :=
  ⟨p,p.dimAt a₀,p.certAt a₀,p.touchAt (p.dimAt a₀) (p.headerAt a₀) b₀⟩

theorem followAt (a₀ : TermAt E x (wide S)) (b₀ : TermAt E b (field S (heading S x))) :
    TermAt E (follow S x b) (wide S) :=
  let q := p.childAt a₀ b₀
  p.joinAt q.there q.travelAt

theorem offspringAt (a₀ : TermAt E x (wide S)) :
    TermAt E (offspring S x) (offspringType S (heading S x)) :=
  let b₀ := p.fieldAt a₀
  funLam b₀ p.wideAt ((p.pull b₀.drop).followAt (a₀.pull b₀.drop) b₀.var)

theorem followBeta (a₀ : TermAt E x (wide S)) (b₀ : TermAt E b (field S (heading S x))) :
    EqAt E (child S (heading S x) (offspring S x) b) (follow S x b) (wide S) :=
  let q := p.fieldAt a₀
  beta q (p.wideAt.wk q.drop) ((p.pull q.drop).followAt (a₀.pull q.drop) q.var) b₀
end TypedFamily

end

section
structure Germ (E : Base X) (S : X → Spec j) (a f : Obj X) : Prop where
  slab : TypedFamily E S
  label : TermAt E a (base S)
  branches : TermAt E f (offspringType S a)

namespace Germ
variable {S : X → Spec j} (p : Germ E S a f)
include p

theorem pull (q : Arrow F E w) : Germ F (S ∘ w) (a ∘ w) (f ∘ w) :=
  ⟨p.slab.pull q,p.label.pull q,p.branches.pull q⟩

variable [Fits j]
theorem shape : Form E (field S a) j := p.slab.send p.label
theorem space : Form E (garden S a) j := p.slab.gardenAt p.label

variable [Raised j] [WithVacuum]

theorem point (t : TermAt E b (field S a)) : TermAt E (child S a f b) (wide S) :=
  use p.shape p.slab.wideAt p.branches t

theorem pointEq (t : EqAt E b c (field S a)) :
    EqAt E (child S a f b) (child S a f c) (wide S) :=
  arrowEq p.shape p.slab.wideAt p.branches.same t.first t

theorem choose (t : TermAt E e (garden S a)) :
    TermAt E (dim S (child S a f (gather S a e))) (tree S) :=
  p.slab.dimAt (p.point (p.slab.gatherAt p.label t))

theorem germ : Bud E S a (parts S a f) :=
  let k := p.space
  ⟨p.slab,p.label,funLam k p.slab.sig ((p.pull k.drop).choose k.var)⟩

theorem created : TermAt E (make S a f) (tree S) := p.germ.planted

theorem restored (t : TermAt E e (garden S a)) :
    EqAt E (nextAt S (make S a f) e)
      (dim S (child S a f (gather S a e))) (tree S) :=
  let k := p.space
  (p.germ.slice.nextEq t).thenEq
    (beta k (p.slab.sig.wk k.drop) ((p.pull k.drop).choose k.var) t)

theorem slotChoice (t : TermAt E e (arms S (make S a f))) :
    TermAt E (gather S a e) (field S a) :=
  p.slab.gatherAt p.label (t.conv p.germ.slice.armsEq)

theorem createdBelow (t : TermAt E e (arms S (make S a f))) :
    EqAt E (nextAt S (make S a f) e)
      (dim S (child S a f (gather S a e))) (tree S) :=
  p.restored (t.conv p.germ.slice.armsEq)

omit [Raised j] [WithVacuum] in
theorem slotChoiceEq (t : EqAt E e (seed S a b) (garden S a))
    (w : TermAt E b (field S a)) :
    EqAt E (gather S a e) b (field S a) :=
  let g := p.slab.gardenEq p.label
  let z := sole E 0
  (arrowEq (one E 0) p.shape (t.conv g) z z.same).thenEq (p.slab.seedBeta p.label w)

theorem actual (v₀ : EqAt E e (seed S a b) (garden S a)) (b₀ : TermAt E b (field S a)) :
    EqAt E (dim S (child S a f b)) (nextAt S (make S a f) e) (tree S) := by
  let h := p.pointEq (p.slotChoiceEq v₀ b₀)
  let d := p.slab.wideAt
  let k := (p.slab.pull d.drop).dimAt d.var
  exact ((p.restored v₀.first).thenEq
    (sameBody d (p.slab.sig.wk d.drop) k h.first h.second h)).rev
end Germ

end

namespace TypedFamily
variable {S : X → Spec j} (p : TypedFamily E S) [Raised j] [Fits j] [WithVacuum]
include p

theorem assessAt (x₀ : TermAt E x (wide S)) (q : TermAt E r (track S))
    (a₁ : TermAt E z (origin S (dim S x) r)) (t₀ : Num E n)
    (c₀ : TermAt E c (chain S r n)) :
    TermAt E (assess S x r z n c) (dest S r n) :=
  p.sampleAt (p.dimAt x₀) (p.certAt x₀) q a₁ t₀ c₀

theorem assessAlong (x₀ : EqAt E x y (wide S)) (q : EqAt E r v (track S))
    (z₀ : EqAt E z u (origin S (dim S x) r)) (z₁ : TermAt E u (origin S (dim S y) v))
    (t₀ : Num E n) (c₀ : EqAt E c d (chain S r n)) (c₁ : TermAt E d (chain S v n)) :
    EqAt E (assess S x r z n c) (assess S y v u n d) (dest S r n) := by
  let A₀ := p.wideAt
  let A₁ := p.trackAt.wk A₀.drop
  let s₁ := A₀.drop.comp A₁.drop
  let q₁ := p.pull s₁
  let A₂ := q₁.originAt (q₁.dimAt (A₀.var.pull A₁.drop)) A₁.var
  let s₂ := s₁.comp A₂.drop
  let A₃ := (p.pull s₂).chainAt (A₁.var.pull A₂.drop) (t₀.pull s₂)
  let s₃ := s₂.comp A₃.drop
  let k := A₂.drop.comp A₃.drop
  let h := p.pull s₃
  let r := A₁.var.pull k
  let l₀ := (Link.unit (idle E)).extend A₀ x₀.first x₀.second x₀
  let l₁ := l₀.extend A₁ q.first q.second q
  let l₂ := l₁.extend A₂ z₀.first z₁ z₀
  let l₃ := l₂.extend A₃ c₀.first c₁ c₀
  exact l₃.terms (h.destAt r (t₀.pull s₃))
    (h.assessAt (A₀.var.pull (A₁.drop.comp k)) r (A₂.var.pull A₃.drop)
      (t₀.pull s₃) A₃.var)

end TypedFamily

end Annotated.Layered.Nova
