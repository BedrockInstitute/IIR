module

public import IIR.MahloStep.Certificates

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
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
/-! Turn a persistent small predicate into a typed test with a judgementally equal result. -/
structure Usable (E : Base X) (i : Nat) (s : Booklet X) (N : Room X)
    (H : Place.Row X) : Prop where
  typed : Fits E N i H
  climbs : Travels E N H
  small : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
    Arrow L E m → Here L (N.to m) t →
      Internal L i (s.width ∘ m) (s.kinds ∘ m) (atW (H ∘ m) t)

omit [WithTrees] in
theorem Warrant.usable [Deep i] (k : Built E i s) (u : Warrant E i s z₀) :
    Usable E i s (s.atHome z₀).room (s.given i z₀) := by
  refine ⟨Warrant.fits k u,u.persist,?_⟩
  intro Y L m t r t₀
  let z := use (u.via.obeys.dst.site.points.wk r) (k.baseOK.small.wk r) (u.test.pull r) t₀
  exact ⟨_,z,((Warrant.fits k u) r t₀).same⟩

def decodeAt (i : Nat) (s : Booklet X) (N : Room X) (f : Obj X) : Place.Row X :=
  fun q t => fibre (s.width q) i (s.kinds q) (val (N.pt q) (s.width q) (f q) t)

structure Evaluates (E : Base X) (i : Nat) (s : Booklet X) (N : Room X)
    (H : Place.Row X) (f : Obj X) : Prop where
  program : TermAt E f (line N.pt s.width)
  gives : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
    Arrow L E m → Here L (N.to m) t →
      Same L (atW (decodeAt i s N f ∘ m) t) (atW (H ∘ m) t) i

omit [WithTrees] in
theorem Usable.compile [Deep i] (u : Usable E i s N H) (k : Built E i s) (d : Site E i N) :
    ∃ f, Evaluates E i s N H f := by
  let h := d.points
  obtain ⟨g,g₀,c₀⟩ := u.small h.drop h.var
  let a := k.baseOK
  let v := funLam h a.small g₀
  refine ⟨_,v,?_⟩
  intro Y L m t r t₀
  let w := a.pull r
  let q := Script.beta (h.wk r) ((a.small.wk h.drop).wk (r.pair h))
    (g₀.pull (r.pair h)) t₀
  exact (arrowEq w.small (univ L i) w.read.same
    (use (h.wk r) w.small (v.pull r) t₀) q).thenEq (c₀.pull (Mahlo.along r h t₀))

omit [Recipes] [WithTrees] in
theorem Evaluates.adapt (u : Evaluates E i s N H f) (h : Travels E N H) :
    Travels E N (decodeAt i s N f) := by
  intro Y L m v w r v₀ w₀ l p
  exact (h r v₀ w₀ l (p.byEq (u.gives r v₀))).byEq (u.gives r w₀).rev

end

section
/-! Obtain an answer for the original test by compiling and transporting an internal test. -/
def placed (y g v f u : Obj X) : Slip X := ⟨y,g,v,f,u⟩

structure InForm (E : Base X) (i : Nat) (s : Booklet X) (y g v u : Obj X)
    (H : Place.Row X) : Prop where
  date : TermAt E y s.token
  seen : Hull.Has E s.token s.width s.date y
  site : Link E i s.origin (component s.ground id y) g
  anchor : Here E s.origin.room v
  note : TermAt E u (line s.width s.width)
  active : Usable E i s (component s.ground id y).room H
  arises : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
    Arrow L E m → Here L ((component s.ground id y).room.to m) w →
    Has L (H ∘ m) w → Way L (s.origin.room.to m) (v ∘ m) (call ((component s.ground id y).room.pt ∘ m) (s.origin.room.pt ∘ m) (g ∘ m) w)

omit [Recipes] [WithTrees] in
theorem InForm.compile (p : InForm E i s y g v u H)
    (l : Evaluates E i s (component s.ground id y).room H f) :
    Warrant E i s (placed y g v f u) := by
  refine ⟨p.date,p.seen,p.site,p.anchor,l.program,p.note,l.adapt p.active.climbs,?_⟩
  intro Y L m t r t₀ h
  exact p.arises r t₀ (h.byEq (l.gives r t₀))

theorem InForm.shorten [Deep i] (p : InForm E i s y g v u H)
    (k : Built E i s)
    (l : Evaluates E i s (component s.ground id y).room H f)
    (h : Ends E i s (placed y g v f u)) :
    ReadyAt E i s (component s.ground id y) (raw (via s.origin (component s.ground id y) g) s.route) H u := by
  let t := p.compile l
  refine ⟨p.note,p.active.typed,p.active.climbs,?_⟩
  intro Y L m x q a b e w
  exact k.book.follows (.unit p.site) p.note p.note (Warrant.fits k t) t.persist
    p.active.typed p.active.climbs (fun r x₀ j => j.byEq (l.gives r x₀).rev)
    Expands.stay h a b e w

theorem InForm.useAt [Deep i] (p : InForm E i s y g v u H) (k : Built E i s)
    (h : ∀ {f}, Evaluates E i s (component s.ground id y).room H f →
      Warrant E i s (placed y g v f u) → Ends E i s (placed y g v f u)) :
    ReadyAt E i s (component s.ground id y) (raw (via s.origin (component s.ground id y) g) s.route) H u := by
  obtain ⟨_,v⟩ := p.active.compile k p.site.obeys.dst.site
  exact p.shorten k v (h v (p.compile v))

end

section
/-! Project to a new stage and retarget the actual point under the old premise. -/
structure Stay (E : Base X) (i : Nat) (s : Booklet X)
    (z : Slip X) (y g : Obj X) (σ : Place.Row X) : Prop where
  before : Warrant E i s z
  age : TermAt E y s.token
  has : Hull.Has E s.token s.width s.date y
  track : Ride E i s.origin (s.atHome z) (component s.ground id y) z.via g σ

omit [Recipes] [WithTrees] in
theorem Stay.pull (h : Stay E i s z₀ y g σ) (r : Arrow L E m) :
    Stay L i (s.to m) (z₀.to m) (y ∘ m) (g ∘ m) (σ ∘ m) := by
  obtain ⟨_,k,j⟩ := h.has
  exact ⟨h.before.pull r,h.age.pull r,⟨_,k.pull r,j.pull r⟩,h.track.pull r⟩

def relayed (s : Booklet X) (y : Obj X) (z : Slip X) (σ : Place.Row X) :=
  graph s.origin.room (component s.ground id y).room (raw σ (via s.origin (s.atHome z) z.via))

omit [Recipes] [WithTrees] in
theorem Warrant.relay (p : Warrant E i s z₀)
    (y₀ : TermAt E y s.token) (y₁ : Hull.Has E s.token s.width s.date y)
    (k : Projection E i (s.atHome z₀) (component s.ground id y) σ) :
    Stay E i s z₀ y (relayed s y z₀ σ) σ := by
  let j := p.via.obeys.compose k
  refine ⟨p,y₀,y₁,p.via,j.asLink,k,?_⟩
  exact eqPass j.src.site j.view.maps j.asLink.obeys.view.maps
    (EqualMap.rev (expandGraph j.src.site j.dst.site j.view.maps))

omit [Recipes] [WithTrees] in
theorem Stay.raise (h : Stay E i s z₀ y g σ) (t₀ : Here E (component s.ground id y).room t)
    (p : Has E (s.given i z₀) (atW σ t)) :
    Way E s.origin.room z₀.anchor (atW (via s.origin (component s.ground id y) g) t) := by
  let v := h.track.target.obeys.view
  let r := h.track.projection.view
  let u := h.before.via.obeys.view
  exact v.source.chain (.refl E) h.before.anchor (u.old (r.old t₀)) (v.old t₀)
    (h.before.valid (.refl E) (r.old t₀) p) (h.track.sync.forward (.refl E) t₀)

omit [WithTrees] in
theorem Stay.focus [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t₀ : Here E (component s.ground id y).room t) :
    InForm E i s y g (atW (via s.origin (component s.ground id y) g) t) z₀.note (right (component s.ground id y).room.rel t) := by
  let v := h.track.target.obeys.view
  refine ⟨h.age,h.has,h.track.target,v.old t₀,h.before.note,
    ⟨v.target.paths t₀,?_,?_⟩,?_⟩
  · intro Y L m u w r u₀ w₀ p q
    exact v.target.chain r (t₀.pull r) u₀ w₀ q p
  · intro Y L m u r u₀
    exact ((Atlas.stages k).roads r (h.age.pull r) (h.pull r).has).2 (t₀.pull r) u₀
  · intro Y L m w r w₀
    exact v.future r (t₀.pull r) w₀

end

section
/-! Transfer a stop at the chosen anchor to the corresponding internal entry. -/
def EndsAt (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (t : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y},
    Arrow L E m → Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
      EqAt L (t ∘ m) v.anchor (s.origin.room.pt ∘ m) → Ends L i (s.to m) v

theorem Stay.pays [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t₀ : Here E (component s.ground id y).room t)
    (p : Has E (s.given i z₀) (atW σ t)) (u : EndsAt E i s z₀ (atW (via s.origin (component s.ground id y) g) t)) :
    ReadyAt E i s (component s.ground id y) (raw (via s.origin (component s.ground id y) g) s.route)
      (right (component s.ground id y).room.rel t) z₀.note := by
  let d := h.track.projection.view
  refine (h.focus k t₀).useAt k ?_
  intro f j v
  have z : Binds E (component s.ground id y).room
      (decodeAt i s (component s.ground id y).room f) (raw σ (s.given i z₀)) := by
    intro Y L m w r w₀ a
    let q := a.byEq (j.gives r w₀)
    exact h.before.persist r (d.maps r (t₀.pull r)) (d.maps r w₀)
      (d.future r (t₀.pull r) w₀ q) (p.pull r)
  intro Y L m b l r b₀ e i₀
  exact u (.refl E) v ⟨h.raise t₀ p,Expands.stay,_,h.track,z⟩
    v.anchor.same r b₀ e i₀

theorem Counting.atAnchor [Deep i] (p : Counting E i s c) (x₀ : Here E (c.room i) x)
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L ((c.room i).to m) v → Way L ((c.room i).to m) (x ∘ m) v →
      EqAt L (t ∘ m) (atW (c.home ∘ m) v) (s.origin.room.pt ∘ m) → Halt L ((c.room i).to m) v) :
    EndsAt E i s (c.entry x) t := by
  intro Y L m z r z₀ h e
  let k := p.pull r
  obtain ⟨v,v₀,o,l,_,b⟩ := k.dial (x₀.pull r) z₀ h
  intro Z K n y f r₁ y₀ h₀ p₀
  exact Proceed.pay (p.table.known.pull r) (k.actual v₀) z₀ b
    ((k.finished v₀).mp (u r v₀ o (e.thenEq l.anchor))) r₁ y₀ h₀ p₀

end

section
/-! Collect points paired with proofs of their current tests inside the recorded universe. -/
structure SignsAt (E : Base X) (i : Nat) (s : Booklet X) (M : Room X) (H : Place.Row X) : Prop where
  fits : Fits E M i H
  width : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
    Arrow L E m → Here L (M.to m) t →
      Internal L i (s.width ∘ m) (s.kinds ∘ m) (atW (H ∘ m) t)

omit [Recipes] [WithTrees] in
theorem SignsAt.pull (p : SignsAt E i s M H) (r : Arrow L E m) :
    SignsAt L i (s.to m) (M.to m) (H ∘ m) :=
  ⟨p.fits.pull r,fun k => p.width (r.comp k)⟩

omit [WithTrees] in
theorem SignsAt.meet [Deep i] (p : SignsAt E i s M H) (q : SignsAt E i s M π)
    (k : Built E i s) : SignsAt E i s M (Place.both i H π) := by
  constructor
  · intro Y L m t r t₀
    exact (timesForm (p.fits r t₀) (q.fits r t₀)).level (Nat.max_self i)
  · intro Y L m t r t₀
    let h := p.fits r t₀
    exact k.baseOK.sum r h (p.width r t₀) ((q.fits r t₀).wk h.drop)
      ((q.width r t₀).pull h.drop)

def indices (i : Nat) (M : Room X) (H : Place.Row X) :=
  Parcel.packed i M.pt (fun v => H v.1 v.2)

def key (i : Nat) (M : Room X) (H : Place.Row X) (x : Obj X) :=
  ObjectTrees.fst i M.pt (fun v => H v.1 v.2) x

omit [Recipes] [WithTrees] in
theorem SignsAt.pair [Layered.Fits i] (p : SignsAt E i s M H) (d : Site E i M) :
    Pairing E i (indices i M H) M.pt (fun v => H v.1 v.2) :=
  Parcel.pairing d.points (p.fits d.points.drop d.points.var)

omit [WithTrees] in
theorem SignsAt.indexed [Deep i] (p : SignsAt E i s M H) (d : Site E i M)
    (k : Built E i s) (u : Internal E i s.width s.kinds M.pt) :
    Internal E i s.width s.kinds (indices i M H) :=
  k.baseOK.sum (.refl E) d.points u (p.pair d).tail (p.width d.points.drop d.points.var)

omit [Recipes] [WithTrees] in
theorem SignsAt.toKey [Layered.Fits i] (p : SignsAt E i s M H) (d : Site E i M)
    (x₀ : TermAt E x (indices i M H)) :
    Here E M (key i M H x) ∧ Has E H (key i M H x) :=
  ⟨(p.pair d).left x₀,_,(p.pair d).right x₀⟩

omit [Recipes] [WithTrees] in
theorem SignsAt.fromKey [Layered.Fits i] (p : SignsAt E i s M H) (d : Site E i M)
    (x₀ : Here E M x) (h : Has E H x) :
    ∃ t, TermAt E t (indices i M H) ∧ EqAt E (key i M H t) x M.pt := by
  obtain ⟨_,z⟩ := h
  exact ⟨_,(p.pair d).join x₀ z,(p.pair d).beta₁ x₀ z⟩

end

section
/-! Associate each relevant internal point with its own receipt and future cone. -/
def raised (i : Nat) (M : Room X) (H : Place.Row X) : Grid X :=
  fun r t => M.rel r (key i M H (hold t) r)

omit [Recipes] [WithTrees] in
theorem SignsAt.gather [Layered.Fits i] (p : SignsAt E i s M H) (d : Site E i M)
    (x₀ : Here E M x) (h : Has E H x) :
    ∃ t, TermAt E t (indices i M H) ∧ Has E (right (raised i M H) t) x := by
  obtain ⟨t,t₀,e⟩ := p.fromKey d x₀ h
  let w := (p.toKey d t₀).1
  exact ⟨_,t₀,(d.stay (.refl E) w).byEq (d.sameAt (d.paths w) w x₀ e)⟩

omit [WithTrees] in
theorem Stay.sign [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s) :
    SignsAt E i s (component s.ground id y).room (raw σ (s.given i z₀)) := by
  let v := h.track.projection.view
  let e := h.before.usable k
  exact ⟨fun _ _ _ _ r w => e.typed r (v.maps r w),fun r w => e.small r (v.maps r w)⟩

def AtEnd (E : Base X) (i : Nat) (s : Booklet X)
    (z : Slip X) (y g : Obj X) (σ H : Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
    Arrow L E m → Here L ((component s.ground id y).room.to m) t →
      Has L ((raw σ (s.given i z)) ∘ m) t → Has L (H ∘ m) t →
      EndsAt L i (s.to m) (z.to m) (atW (via s.origin (component s.ground id y) g ∘ m) t)

theorem Stay.rows [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : SignsAt E i s (component s.ground id y).room H) (t : AtEnd E i s z₀ y g σ H) :
    ReceiptRow E i s (component s.ground id y) (raw (via s.origin (component s.ground id y) g) s.route)
      (indices i (component s.ground id y).room (Place.both i (raw σ (s.given i z₀)) H))
      (raised i (component s.ground id y).room (Place.both i (raw σ (s.given i z₀)) H))
      (fun r _ => z₀.note r) := by
  intro Y L m j r j₀
  let v := h.track.projection.dst.site
  let f := h.sign k
  obtain ⟨u,u'⟩ := ((f.meet d k).pull r).toKey (v.pull r) j₀
  obtain ⟨a,b⟩ := Able.split (f.fits r u) (d.fits r u) u'
  exact (h.pull r).pays (k.pull r) u a (t r u a b)

end

section
/-! Use the recorded width to collect one response for the family of signed points. -/
def denials (i : Nat) (s : Booklet X) (z : Slip X) (a : Field X)
    (π : Place.Row X) (q : Obj X) : Place.Row X :=
  reject i s.base a.room π (deck i s.width) (issue i s.base s.width s.text z.note) q

def signs (i : Nat) (s : Booklet X) (z : Slip X) (σ H : Place.Row X) :=
  Place.both i (raw σ (s.given i z)) H

def Tickets (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (y g : Obj X) (σ H : Place.Row X) (x u v q : Obj X) :=
  Receipted E i s (component s.ground id y) (raw (via s.origin (component s.ground id y) g) s.route)
    (indices i (component s.ground id y).room (signs i s z σ H))
    (raised i (component s.ground id y).room (signs i s z σ H))
    (fun r _ => z.note r) x u v q

theorem Stay.split [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : SignsAt E i s (component s.ground id y).room H)
    (t : AtEnd E i s z₀ y g σ H) :
    ∃ x u v q, Tickets E i s z₀ y g σ H x u v q := by
  let r := h.track.projection.dst.site
  let a := (h.sign k).meet d k
  let l := ((Atlas.stages k).roads (.refl E) h.age h.has).1
  exact buildBatch k h.age h.has (k.book.original.compose h.track.target.obeys.view)
    (a.pair r).total (a.indexed r k l) (h.rows k d t)

theorem Stay.spend [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : SignsAt E i s (component s.ground id y).room H)
    (t : AtEnd E i s z₀ y g σ H) (a : Tickets E i s z₀ y g σ H x u v q)
    (w₀ : Here E (component s.ground id x).room w)
    (p₀ : Has E (raw σ (s.given i z₀)) (atW (via (component s.ground id y) (component s.ground id x) u) w)) (p₁ : Has E H (atW (via (component s.ground id y) (component s.ground id x) u) w))
    (b₀ : Has E (denials i s z₀ (component s.ground id x)
      (raw (via (component s.ground id y) (component s.ground id x) u) (raw (via s.origin (component s.ground id y) g) s.route)) q) w) :
    Halt E (component s.ground id x).room w := by
  let z := h.sign k
  let e := Receipted.larger a
  let l := e.link.obeys.view.old w₀
  obtain ⟨j,j₀,l'⟩ := (z.meet d k).gather h.track.projection.dst.site l
    (Able.paired (z.fits (.refl E) l) (d.fits (.refl E) l) p₀ p₁)
  exact Receipted.useAt a k (k.book.original.compose h.track.target.obeys.view)
    (h.rows k d t) j₀ w₀ l' b₀

end

section
/-! Probe the original case through the projection and retain its cost and denial. -/
omit [Recipes] [WithTrees] in
theorem inspect (p : Projection E i a d π) (t₀ : TermAt E t a.cases.ix)
    (w₀ : Here E d.room w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (d.room.to m) v →
      Way L (d.room.to m) (w ∘ m) v →
      Has L (right (a.cases.hits ∘ m) (t ∘ m)) (atW (π ∘ m) v) →
      Halt L (d.room.to m) v) :
    Halt E d.room w := by
  obtain ⟨j,j₀,u⟩ := p.passage (.refl E) t₀
  refine p.dst.dense (.refl E) j₀ w₀ (p.dst.site.dismiss (p.dst.quoted.fits j₀) w₀ ?_)
  intro Y L m v r v₀ g b
  exact h r v₀ g (u r v₀ b)

def follows (s : Booklet X) (y t g : Obj X) :=
  raw (via s.origin (component s.ground id y) g) (right s.origin.cases.hits t)

omit [WithTrees] in
theorem Stay.cost [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t₀ : TermAt E t s.origin.cases.ix) :
    SignsAt E i s (component s.ground id y).room (follows s y t g) := by
  let l := h.track.target.obeys
  refine ⟨?_,fun r w => (Atlas.stages k).costs r (t₀.pull r) (l.view.maps r w)⟩
  intro Y L m w r w₀
  exact l.src.quoted.prices r (t₀.pull r) (l.view.maps r w₀)

theorem Stay.permanent [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : Projection E i (component s.ground id y) e π)
    (u : Ready E i (deck i s.width) q) :
    Fixed E e.room i (denials i s z₀ e (raw π (raw (via s.origin (component s.ground id y) g) s.route)) q) := by
  let l := k.book.original.compose h.track.target.obeys.view
  exact Registering.valid (l.compose d.view) k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt h.before.note) u

end

end LocalFields
end AddressClosure
end Place
end Annotated.Layered.Mahlo
