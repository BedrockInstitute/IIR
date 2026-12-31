module

public import IIR.MahloStep.Dependency

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}

section
/-! After collecting, one actual registered test at a future point suffices. -/
omit [WithTrees] in
theorem AtEnd.pull (p : AtEnd E i s z₀ y g σ H) (r : Arrow L E m) :
    AtEnd L i (s.to m) (z₀.to m) (y ∘ m) (g ∘ m) (σ ∘ m) (H ∘ m) := by
  intro Z K n w l w₀ a b
  exact p (r.comp l) w₀ a b

theorem Stay.dismiss [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t₀ : TermAt E t s.origin.cases.ix) (p₀ : AtEnd E i s z₀ y g σ (follows s y t g))
    (a : Tickets E i s z₀ y g σ (follows s y t g) x u v q)
    (w₀ : Here E (component s.ground id x).room w)
    (e : Has E (raw σ (s.given i z₀)) (atW (via (component s.ground id y) (component s.ground id x) u) w))
    (b : Has E (denials i s z₀ (component s.ground id x)
      (raw (via (component s.ground id y) (component s.ground id x) u) (raw (via s.origin (component s.ground id y) g) s.route)) q) w) :
    Halt E (component s.ground id x).room w := by
  let l := (Receipted.larger a).link.obeys
  let α := h.track.projection.compose l
  let z := h.permanent k l (Receipted.choices a).typed
  refine inspect (h.track.target.obeys.compose l) t₀ w₀ ?_
  intro Y L m w' r w'₀ j u'
  exact (h.pull r).spend (k.pull r) ((h.cost k t₀).pull r) (p₀.pull r)
    (Receipted.pull a r) w'₀
    (h.before.persist r (α.view.maps r (w₀.pull r)) (α.view.maps r w'₀)
      (α.view.future r (w₀.pull r) w'₀ j) (e.pull r)) u'
    (z.move r (w₀.pull r) w'₀ j (b.pull r))

end

section
/-! Change the projection of a denial by two-sided compatibility. -/
theorem Stay.adjust [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : Projection E i (component s.ground id y) e π)
    (e₀ : Ground E i e) (u : Ready E i (deck i s.width) q)
    (w₀ : Here E e.room w)
    (j : Has E (denials i s z₀ e (raw π (raw σ (s.view z₀))) q) w) :
    Has E (denials i s z₀ e (raw π (raw (via s.origin (component s.ground id y) g) s.route)) q) w := by
  let v := h.track.target.obeys.compose d
  let r := h.before.via.obeys.compose (h.track.projection.compose d)
  let l := k.book.original
  have a : Parallel E s.origin.room e.room (raw π (via s.origin (component s.ground id y) g)) (raw π (raw σ (via s.origin (s.atHome z₀) z₀.via))) :=
    ⟨fun t z => h.track.sync.backward t (d.view.maps t z),
      fun t z => h.track.sync.forward t (d.view.maps t z)⟩
  let u₀ := k.baseOK.menuType.data
  exact restrictMenu (l.compose r.view) (OpenMap.identity e₀.toInOrder) e₀.name
    (l.compose v.view) (a.aim l v.view.maps r.view.maps) u₀
    (k.book.names.toBranches.issueAt h.before.note) u u (Includes.stay u₀ u) w₀ j

end

section
/-! Gather only the cases required by the current projection and return one closing response. -/
def Closing (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (t : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {y g : Obj Y} {σ : Place.Row Y},
    Arrow L E m → Stay L i (s.to m) (z.to m) y g σ →
      AtEnd L i (s.to m) (z.to m) y g σ (follows (s.to m) y (t ∘ m) g)

theorem Warrant.inspect [Deep i] (p : Warrant E i s z₀) (k : Built E i s)
    (t₀ : TermAt E t s.origin.cases.ix) (l : Closing E i s z₀ t) : Ends E i s z₀ := by
  refine k.book.fromHere p.via.obeys p.note (p.fits k) p.persist ?_
  intro Y L m y f r y₀ y₁ z
  let h := (p.pull r).relay y₀ y₁ z.obeys
  let b := k.pull r
  have d : AtEnd L i (s.to m) (z₀.to m) y (relayed (s.to m) y (z₀.to m) (AddressClosure.via ((s.atHome z₀).to m) (component s.ground m y) f)) (AddressClosure.via ((s.atHome z₀).to m) (component s.ground m y) f)
      (follows (s.to m) y (t ∘ m) (relayed (s.to m) y (z₀.to m) (AddressClosure.via ((s.atHome z₀).to m) (component s.ground m y) f))) := l r h
  obtain ⟨x,u,v,q,a⟩ := h.split b (h.cost b (t₀.pull r)) d
  let e := Receipted.larger a
  let j := Receipted.choices a
  let f₀ := b.book.display.atSite (.refl L) (Receipted.typed a)
  let θ := z.obeys.compose e.link.obeys
  refine ⟨_,_,_,_,Receipted.typed a,Receipted.kept a,e,j,_,θ,fun k w => (θ.view.maps k w).same,?_⟩
  intro Z K n w o w₀ j₀ n₀
  exact (h.pull o).dismiss (b.pull o) (t₀.pull (r.comp o)) (AtEnd.pull d o)
    (Receipted.pull a o) w₀ j₀
    ((h.pull o).adjust (b.pull o) (e.link.obeys.pull o) (f₀.pull o)
      (j.typed.pull o) w₀ n₀)

end

section
/-! Lift an anchor stop through the counted room with the actual old case. -/
def ReachVia (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (x t : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L ((c.room i).to m) v → Way L ((c.room i).to m) (x ∘ m) v →
      Has L (right (s.origin.cases.hits ∘ m) (t ∘ m)) (atW (c.home ∘ m) v) →
      Halt L ((c.room i).to m) v

theorem Counting.over [Deep i] (p : Counting E i s c) (x₀ : Here E (c.room i) x)
    (t₀ : TermAt E t s.origin.cases.ix) (h : ReachVia E i s c x t) :
    Halt E (c.room i) x := by
  let k := p.table.known
  refine (p.finished x₀).mpr ((p.actual x₀).inspect k t₀ ?_)
  intro Y L m y g σ r l Z K n w b w₀ _ a
  let j := r.comp b
  let u := (l.pull b).track.target.obeys.view
  intro Y' L' n' z r₁ z₀ p₀ x₁
  exact (p.pull j).atAnchor (x₀.pull j) (t:=atW (via (s.origin.to m) (component s.ground m y) g ∘ n) w) (by
    intro Z' K' m' v r' v₀ q e
    let d := (p.pull j).pull r'
    let h₀ := d.table.known.book.home.quoted.fits (t₀.pull (j.comp r'))
    let eq := d.view.source.sameAt h₀ ((u.old w₀).pull r') (d.view.old v₀) e
    exact h (j.comp r') v₀ q ((a.pull r').byEq eq)) r₁ z₀ p₀ x₁

end

section
/-! Register the original demands, then sign them to obtain a genuine projection. -/
def Counter.demands (c : Counter X) (s : Booklet X) : Cases X :=
  ⟨s.origin.cases.ix,fun r j w => s.origin.cases.hits r j (c.home r w)⟩

theorem Counting.bank [Deep i] (p : Counting E i s c) :
    Bank E i (c.room i) (c.demands s) := by
  let d := p.table.known.book.home
  have a : Registry E i (c.room i) (c.demands s) :=
    ⟨d.quoted.bearing,fun r t₀ z => d.quoted.prices r t₀ (p.view.maps r z)⟩
  refine ⟨p.site,a,?_⟩
  intro Y L m t x r t₀ x₀ h
  refine (p.pull r).over x₀ t₀ ?_
  intro Z K n v k v₀ l e
  exact (p.site.pull (r.comp k)).refute ((a.pull (r.comp k)).fits (t₀.pull k))
    (x₀.pull k) (h.pull k) v₀ l e

theorem Counting.projection [Deep i] (p : Counting E i s c) :
    ∃ b, Ground E i ⟨(c.room i),b⟩ ∧ Projection E i s.origin ⟨(c.room i),b⟩ c.home := by
  obtain ⟨b,d,v,a⟩ := p.bank.signed
  refine ⟨_,⟨d.order,p.coded,v⟩,p.table.known.book.home.toInOrder,d.order,p.view,?_⟩
  intro Y L m x r x₀
  obtain ⟨y,y₀,h⟩ := a r x₀
  exact ⟨_,y₀,fun k v₀ g => h k v₀ g⟩

end

end LocalFields
end AddressClosure
end Place

end

section
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}
namespace LocalFields
open ObjectTrees

section
variable {h : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
namespace Duplex

section
/-! Choose a function with a domain determined by the current boolean tag. -/
variable {p : Obj X}

def motive (i : Nat) (I J W : Obj X) :=
  line (see i (hold Write.bool) (either i (next I) (next J)) Prod.snd) (next W)

def pickAt (i : Nat) (I J W f g x : Obj X) : Obj X :=
  fun r => Script.choose i (funOf (hold Write.bool) (hold (U i)) (motive i I J W) r) (f r) (g r) (x r)

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W i)
include a₀ b₀ w₀

theorem motiveTy [Deep i] : Form (bit E).bind (motive i I J W) i :=
  (funSpace (mapType (bit _) ((branchType a₀ b₀).pull (bit E).drop) (bit E).var)
    (w₀.wk (bit E).drop)).level (Nat.max_self i)

variable (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include p₀ q₀

theorem atBit [Deep i] (x₀ : TermAt E x (hold Write.bool)) :
    TermAt E (pickAt i I J W f g x) (line (see i (hold Write.bool) (either i I J) x) W) := by
  let c := bit E
  let d := motiveTy a₀ b₀ w₀
  let l := branchType a₀ b₀
  let v := funEq (mapType c l (trueBit E)) (chooseSide a₀ b₀ true) w₀.same
  let u := funEq (mapType c l (falseBit E)) (chooseSide a₀ b₀ false) w₀.same
  exact (byBit (chooseType c d)
    ((p₀.conv v.rev).conv (letType c d (trueBit E)).rev)
    ((q₀.conv u.rev).conv (letType c d (falseBit E)).rev) x₀).conv (letType c d x₀)

theorem atTag [Deep i] (r : Bool) :
    EqAt E (pickAt i I J W f g (side r)) (if r then f else g)
      (line (see i (hold Write.bool) (either i I J) (side r)) W) := by
  let c := bit E
  let d := motiveTy a₀ b₀ w₀
  let l := branchType a₀ b₀
  let v := funEq (mapType c l (trueBit E)) (chooseSide a₀ b₀ true) w₀.same
  let u := funEq (mapType c l (falseBit E)) (chooseSide a₀ b₀ false) w₀.same
  let e := (p₀.conv v.rev).conv (letType c d (trueBit E)).rev
  let k := (q₀.conv u.rev).conv (letType c d (falseBit E)).rev
  exact (bitBeta (chooseType c d) e k r).conv (letType c d (sideAt E r))

end

section
/-! Selecting from the paired sum reduces with both domains relabelled explicitly. -/
def code (i : Nat) (I J : Obj X) (r : Bool) (x : Obj X) : Obj X :=
  fun q => (sum 0 i (hold Write.bool) (either i I J) q).pair (side r q) (x q)
def labelOf (i : Nat) (I J x : Obj X) : Obj X :=
  fun q => (sum 0 i (hold Write.bool) (either i I J) q).fst (x q)
def valueOf (i : Nat) (I J x : Obj X) : Obj X :=
  fun q => (sum 0 i (hold Write.bool) (either i I J) q).snd (x q)
def chooseBy (i : Nat) (I J W f g x : Obj X) :=
  call (see i (hold Write.bool) (either i I J) (labelOf i I J x)) W
    (pickAt i I J W f g (labelOf i I J x)) (valueOf i I J x)

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W i)
include a₀ b₀

theorem inject [Deep i] (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    TermAt E (code i I J r x) (coproduct i I J) :=
  pack (bit E) (branchType a₀ b₀) (sideAt E r) (x₀.conv (chooseSide a₀ b₀ r).rev)

variable (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include p₀ q₀ w₀

theorem selectAt [Deep i] (x₀ : TermAt E x (coproduct i I J)) :
    TermAt E (chooseBy i I J W f g x) W := by
  let t := bit E
  let d := branchType a₀ b₀
  let v := proj₁ t d x₀
  exact use (mapType t d v) w₀ (atBit a₀ b₀ w₀ p₀ q₀ v) (proj₂ t d x₀)

theorem selectBeta [Deep i] (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    EqAt E (chooseBy i I J W f g (code i I J r x)) (call (if r then I else J) W (if r then f else g) x) W := by
  let t := bit E
  let d := branchType a₀ b₀
  let o := sideAt E r
  let h := x₀.conv (chooseSide a₀ b₀ r).rev
  let y₀ := inject a₀ b₀ r x₀
  let u₀ := proj₁ t d y₀
  let v₀ := firstBeta t d o h
  let h₀ := sameBody t (motiveTy a₀ b₀ w₀)
    (atBit (a₀.wk t.drop) (b₀.wk t.drop) (w₀.wk t.drop) (p₀.pull t.drop)
      (q₀.pull t.drop) t.var) o u₀ v₀.rev
  let e := (proj₂ t d y₀).conv (imageSame t d u₀ v₀)
  let q := h₀.rev.thenEq (atTag a₀ b₀ w₀ p₀ q₀ r)
  let a := arrowAlong (imageSame t d u₀ v₀).rev w₀.same q.first.same e.same
  exact a.rev.thenEq (arrowAlong (chooseSide a₀ b₀ r) w₀.same q (secondBeta t d o h))

end

section
/-! Expose a small source map for each previously recorded family. -/
variable {p : Obj X}

structure Source (E : Base X) (i : Nat) (W V A p f : Obj X) : Prop where
  typed : TermAt E f (line (classOf i A p) W)
  source : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y}, Arrow L E m →
    TermAt L j (classOf i A p ∘ m) →
      EqAt L (call (W ∘ m) (A ∘ m) (V ∘ m)
        (call (classOf i A p ∘ m) (W ∘ m) (f ∘ m) j)) (item i (A ∘ m) (p ∘ m) j) (A ∘ m)

theorem source [Deep i] (d : Cabinet E i W B V A) (p₀ : Recorded E i W B V A p) :
    ∃ f, Source E i W V A p f := by
  let t := arity d.data p₀.typed
  obtain ⟨b,b₀,c₀⟩ := p₀.slots t.drop t.var
  let w := d.basis.small
  refine ⟨_,funLam t w b₀,?_⟩
  intro Y L m j r j₀
  let o := d.pull r
  let e := Script.beta (t.wk r) ((w.wk t.drop).wk (r.pair t)) (b₀.pull (r.pair t)) j₀
  let u := use (t.wk r) o.basis.small ((funLam t w b₀).pull r) j₀
  exact (arrowEq o.basis.small o.data o.decode.same u e).thenEq
    (c₀.pull (Mahlo.along r t j₀))

def package (i : Nat) (I W V A f : Obj X) := tag i A I (ObjectTrees.chain I W A V f)

theorem packed [Deep i] (d : Cabinet E i W B V A)
    (h : Form E I i) (r : Internal E i W B I) (e : TermAt E f (line I W)) :
    Recorded E i W B V A (package i I W V A f) := by
  let z := VTree.compose h d.basis.small d.data d.decode e
  let t := tagBeta d.data h z
  refine ⟨tagAt d.data h z,r.change t.rev,?_⟩
  intro Y L m x l x₀
  let a := d.pull l
  let u := x₀.conv (t.pull l)
  exact ⟨_,use (h.wk l) a.basis.small (e.pull l) u,
    (composeBeta (h.wk l) a.basis.small a.data a.decode (e.pull l) u).rev.thenEq
      (tagged a.data (h.wk l) (z.pull l) u).rev⟩

end

end Duplex

end

section
/-! Embed either recorded source through the typed sum map. -/
variable {h : Family X} {p : Obj X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
namespace Duplex

def select (i : Nat) (I J W f g : Obj X) :=
  funOf (coproduct i I J) W (chooseBy i (next I) (next J) (next W) (next f) (next g) Prod.snd)

theorem embeds [Deep i] (d : Cabinet E i W B V A) (p₀ : Recorded E i W B V A p)
    (s : Source E i W V A p f) (h : Form E I i) (k : TermAt E g (line I W))
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y}, Arrow L E m →
      TermAt L j (classOf i A p ∘ m) →
        ∃ x, TermAt L x (I ∘ m) ∧ EqAt L (call (I ∘ m) (W ∘ m) (g ∘ m) x) (call (classOf i A p ∘ m) (W ∘ m) (f ∘ m) j) (W ∘ m)) :
    Includes E i A p (package i I W V A g) := by
  intro Y L m j r j₀
  obtain ⟨x,x₀,e⟩ := v r j₀
  let a := d.pull r
  let z := h.wk r
  let u := a.basis.small
  let t := VTree.compose z u a.data a.decode (k.pull r)
  let b := use (arity a.data (p₀.typed.pull r)) u (s.typed.pull r) j₀
  refine ⟨_,x₀.conv (tagBeta a.data z t).rev,?_⟩
  exact (s.source r j₀).rev.thenEq ((arrowEq u a.data a.decode.same b e.rev).thenEq
    ((composeBeta z u a.data a.decode (k.pull r) x₀).rev.thenEq (tagged a.data z t x₀).rev))

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W i)
  (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include a₀ b₀ w₀ p₀ q₀
theorem selected [Deep i] :
    TermAt E (select i I J W f g) (line (coproduct i I J) W) := by
  let d := coprodWell a₀ b₀
  let r := d.drop
  exact funLam d w₀ (selectAt (a₀.wk r) (b₀.wk r) (w₀.wk r)
    (p₀.pull r) (q₀.pull r) d.var)

theorem outputs [Deep i] (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    ∃ y, TermAt E y (coproduct i I J) ∧
      EqAt E (call (coproduct i I J) W (select i I J W f g) y) (call (if r then I else J) W (if r then f else g) x) W := by
  let d := coprodWell a₀ b₀
  let k := d.drop
  let h := inject a₀ b₀ r x₀
  let v := selectAt (a₀.wk k) (b₀.wk k) (w₀.wk k) (p₀.pull k) (q₀.pull k) d.var
  exact ⟨_,h,(Script.beta d (w₀.wk k) v h).thenEq (selectBeta a₀ b₀ w₀ p₀ q₀ r x₀)⟩

end Duplex

end

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo
