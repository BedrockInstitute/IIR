module

public import IIR.MahloStep.Preservation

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
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}

section
/-! A meeting of the old premise and the monitored test gives a legitimate new entry. -/
def premise (i : Nat) (s : Booklet X) (z : Slip X)
    (y g : Obj X) (σ : Place.Row X) (x : Obj X) :=
  signs i s z σ (monitored i s y g x)

namespace Monitor
variable (p : Monitor E i s z₀ y g σ x v)
include p

theorem bothAt [Deep i] (k : Built E i s) (w₀ : Here E (component s.ground id v).room w) :
    Has E (premise i s z₀ y g σ x) w ↔
      Has E (s.given i z₀) (atW σ w) ∧ Has E (monitored i s y g x) w :=
  let u := (p.next.sign k).fits (.refl E) w₀
  let b := (p.now k).typed (.refl E) w₀
  ⟨Able.split u b,fun q => Able.paired u b q.1 q.2⟩

theorem bothOn [Deep i] (k : Built E i s) {w : Obj Y} (r : Arrow L E m)
    (w₀ : Here L ((component s.ground id v).room.to m) w) :
    Has L (premise i s z₀ y g σ x ∘ m) w ↔
      Has L (s.given i z₀ ∘ m) (atW (σ ∘ m) w) ∧ Has L (monitored i s y g x ∘ m) w :=
  let u := (p.next.sign k).fits r w₀
  let b := (p.now k).typed r w₀
  ⟨Able.split u b,fun q => Able.paired u b q.1 q.2⟩

theorem usable [Deep i] (k : Built E i s) :
    Usable E i s (component s.ground id v).room (premise i s z₀ y g σ x) := by
  let a := p.next.sign k
  let b := p.now k
  let t := a.meet ⟨b.typed,b.small⟩ k
  refine ⟨t.fits,?_,fun r w => t.width r w⟩
  intro Y L m w u r w₀ u₀ e h
  obtain ⟨l,j⟩ := (p.bothOn k r w₀).mp h
  let z := p.next.track.projection.view
  exact (p.bothOn k r u₀).mpr
    ⟨p.first.before.persist r (z.maps r w₀) (z.maps r u₀) (z.future r w₀ u₀ e) l,
      b.climbs r w₀ u₀ e j⟩

theorem asForm [Deep i] (k : Built E i s) :
    InForm E i s v (relayed s v z₀ σ) z₀.anchor z₀.note (premise i s z₀ y g σ x) := by
  let a := p.next
  refine ⟨a.age,a.has,a.track.target,a.before.anchor,a.before.note,p.usable k,?_⟩
  intro Y L m u r u₀ b
  exact (a.pull r).raise u₀ ((p.bothOn k r u₀).mp b).1

end Monitor

end

/-! Activating the monitored entry turns a rejection into a paid response. -/
namespace Monitor
variable (p : Monitor E i s z₀ y g σ x v)
include p

theorem activate [Deep i] (k : Built E i s)
    (l : Evaluates E i s (component s.ground id v).room (premise i s z₀ y g σ x) f) :
    Proceed E i s z₀ (placed v (relayed s v z₀ σ) z₀.anchor f z₀.note) ∧
    HereNow E i s (placed v (relayed s v z₀ σ) z₀.anchor f z₀.note) x := by
  let a := p.next
  refine ⟨⟨a.track.source.obeys.src.site.stay (.refl E) a.before.anchor,
    Expands.stay,_,a.track,?_⟩,?_⟩
  · intro Y L m w r w₀ h
    exact ((p.bothOn k r w₀).mp (h.byEq (l.gives r w₀))).1
  · intro Y L m z θ w r z₀ z₁ d w₀ u
    let b := p.pull r
    let c := k.pull r
    let w' := d.view.old w₀
    let t := c.book.display.atSite (.refl L) z₀
    have e := ((p.bothOn k r w').mp (u.byEq (l.gives r w'))).2
    unfold monitored at e
    rw [meaningMove] at e
    let v := (b.larger.down.compose d).view
    let j := v.inject (b.old c) w₀ e
    exact ((a.pull r).compare c d b.topic.typed w₀).mp
      ((b.keep c t d w₀).mp j)

theorem denied [Deep i] (k : Built E i s) (h : Declines E i s z₀ x) :
    ReadyAt E i s (component s.ground id v) (raw (via s.origin (component s.ground id v) (relayed s v z₀ σ)) s.route)
      (premise i s z₀ y g σ x) z₀.note := by
  refine (p.asForm k).useAt k ?_
  intro f t b
  obtain ⟨e,v'⟩ := p.activate k t
  intro Y L m z w k₀ z₀ z₁ h₁
  exact h (.refl E) b e v' k₀ z₀ z₁ h₁

end Monitor

section
/-! Use local failure under every extension to derive the negation in the projected room. -/
def absent (i : Nat) (s : Booklet X) (z : Slip X) (d : Field X) (π : Place.Row X) (q : Obj X) :=
  denials i s z d (raw π (s.view z)) q

def Pointwise (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (d : Field X) (π : Place.Row X) (q : Obj X) (H : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (d.room.to m) w → Has L (s.given i z ∘ m) (atW (π ∘ m) w) →
    Has L (absent i s z d π q ∘ m) w → Has L (H ∘ m) w → Halt L (d.room.to m) w

theorem Pointwise.deny [Deep i] (p : Pointwise E i s z₀ d π q H)
    (k : Built E i s) (t : Warrant E i s z₀)
    (u : Projection E i (s.atHome z₀) d π) (j : Ready E i (deck i s.width) q)
    (b : Fits E d.room i H)
    (w₀ : Here E d.room w) (h : Has E (s.given i z₀) (atW π w))
    (l : Has E (absent i s z₀ d π q) w) :
    Has E (no d.room H) w := by
  let a := k.book.original.compose (t.via.obeys.compose u).view
  let v := Registering.valid a k.baseOK.menuType.data (k.book.names.toBranches.issueAt t.note) j
  refine u.dst.site.dismiss b w₀ ?_
  intro Y L m x r x₀ e h₀
  exact p r x₀ (t.persist r (u.view.maps r (w₀.pull r)) (u.view.maps r x₀)
    (u.view.future r (w₀.pull r) x₀ e) (h.pull r))
    (v.move r (w₀.pull r) x₀ e (l.pull r)) h₀

theorem Monitor.upward [Deep i] (p : Monitor E i s z₀ y g σ x v) (k : Built E i s)
    (d : Ground E i e) (u : Projection E i (component s.ground id v) e τ)
    (j : Ready E i (deck i s.width) q)
    (a : Pointwise E i s z₀ e (raw τ σ) q (raw τ (monitored i s y g x)))
    (w₀ : Here E e.room w) (h : Has E (s.given i z₀) (atW σ (atW τ w)))
    (l : Has E (absent i s z₀ e (raw τ σ) q) w) :
    Has E (sent i s z₀ e (raw τ σ) (reverseOf i s x)) w := by
  let b := p.next.track.projection.compose u
  let t := p.first.before
  let c := k.book.original.compose (t.via.obeys.compose b).view
  let f := (p.larger.down.compose u).view.form (p.old k).typed
  let z := Pointwise.deny a k t b j f w₀ h l
  let m₀ := (Guard.fixed (Guard.along c) p.topic.typed).typed
  refine (p.topic.negated c w₀).mpr (d.site.dismiss m₀ w₀ ?_)
  intro Y L m w' r w'₀ v' h'
  rw [meaningMove] at h'
  let q' := (p.pull r).keep (k.pull r) (d.pull r) (u.pull r) w'₀
  have v₁ := (q'.mpr h')
  have x₁ := d.site.goNo f r (w₀.pull r) w'₀ v' (z.pull r)
  let f' := ((p.pull r).larger.down.compose (u.pull r)).view.form
    ((p.pull r).old (k.pull r)).typed
  change Has L (no (e.room.to m) (raw (τ ∘ m) (monitored i s y g x ∘ m))) w' at x₁
  unfold monitored at x₁
  rw [meaningMove] at x₁
  exact (d.site.pull r).against ((d.site.pull r).fitsNo f') w'₀ v₁ x₁

end

/-! Payment survives a subsequent extension with the same negative ticket. -/
namespace Monitor
variable (p : Monitor E i s z₀ y g σ x v)
include p
variable {θ : Place.Row X}

theorem payment [Deep i] (k : Built E i s) (u : Rise E i s (component s.ground id v) t θ τ q)
    (a : PaidAbove E i s (component s.ground id t)
      (raw θ (raw (via s.origin (component s.ground id v) (relayed s v z₀ σ)) s.route)) (raw θ (premise i s z₀ y g σ x)) z₀.note q)
    (d₀ : Ground E i d) (l : Projection E i (component s.ground id t) d π) :
    Pointwise E i s z₀ d (raw (raw π θ) σ) q (raw (raw π θ) (monitored i s y g x)) := by
  let j := u.toAge.down.compose l
  intro Y L m w r w₀ h b c
  let e := j.pull r
  let y' := p.pull r
  let k' := k.pull r
  let l' := d₀.pull r
  let e₀ := p.bothOn k r (j.view.maps r w₀)
  unfold absent denials at b
  rw [moveReject] at b
  let b' := y'.next.adjust k' e l' (u.list.typed.pull r) w₀ b
  exact a r l' (l.pull r) (.refl L) w₀ (e₀.mpr ⟨h,c⟩) b'

end Monitor

section
/-! The chosen extension produces the negative clause at every later projection. -/
def Through (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (a : Field X) (σ : Place.Row X) (q x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {π : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d π → Here L d.room w →
    Has L (s.given i z ∘ m) (atW (σ ∘ m) (atW π w)) →
    Has L (absent i (s.to m) (z.to m) d (raw π (σ ∘ m)) (q ∘ m)) w →
      Has L (sent i (s.to m) (z.to m) d (raw π (σ ∘ m)) (x ∘ m)) w

def Gain (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (a : Field X) (σ : Place.Row X) (x : Obj X) :=
  ∃ v θ τ q, Rise E i s a v θ τ q ∧
    Through E i s z (component s.ground id v) (raw θ σ) q x

omit [WithTrees] in
theorem PaidAbove.pull (p : PaidAbove E i s a π H f q) (r : Arrow L E m) :
    PaidAbove L i (s.to m) (a.to m) (π ∘ m) (H ∘ m) (f ∘ m) (q ∘ m) := by
  intro Z K n d σ j h l U R o w a b c u
  exact p (r.comp j) h l a b c u

omit [WithTrees] in
theorem premiseMove (i : Nat) (s : Booklet X) (z : Slip X)
    (y g : Obj X) (σ : Place.Row X) (x : Obj X) (m : Y → X) :
    premise i s z y g σ x ∘ m =
      premise i (s.to m) (z.to m) (y ∘ m) (g ∘ m) (σ ∘ m) (x ∘ m) := by
  change signs i (s.to m) (z.to m) (σ ∘ m) (monitored i s y g x ∘ m) = _
  unfold monitored
  rw [meaningMove]
  rfl

theorem Declines.gain [Deep i] (h : Declines E i s z₀ x) (k : Built E i s) (p : Warrant E i s z₀)
    (x₀ : Clause E i s x) (y₀ : Landing E i s y)
    (l : Projection E i (s.atHome z₀) (component s.ground id y) σ) :
    Gain E i s z₀ (component s.ground id y) σ (reverseOf i s x) := by
  obtain ⟨v,b⟩ := (p.relay y₀.age y₀.booked l).monitor k x₀
  let j := k.book.original.compose b.next.track.target.obeys.view
  obtain ⟨t,θ,τ,q,u,c⟩ := (b.denied k h).bill k b.last j
  refine ⟨_,_,_,_,⟨u.landed,Duplex.stack b.larger u.toAge,u.list⟩,?_⟩
  intro Y L m d π w r d₀ a w₀ e j₀
  let f := b.pull r
  let u' := u.pull r
  let z := u'.toAge.down.compose a
  refine f.upward (k.pull r) d₀ z u'.list.typed
    (f.payment (k.pull r) u' ?_ d₀ a) w₀ e j₀
  rw [← premiseMove i s z₀ y (relayed s y z₀ σ) σ x m]
  exact PaidAbove.pull c r

end

section
/-! Restrict a common response to each of its original lists. -/
theorem Warrant.restrict [Deep i] (p : Warrant E i s z₀) (k : Built E i s)
    (h : Projection E i (s.atHome z₀) d π) (d₀ : Ground E i d)
    (a : Ready E i (deck i s.width) t) (b : Ready E i (deck i s.width) q)
    (g : Includes E i (deck i s.width) t q) (w₀ : Here E d.room w)
    (u : Has E (absent i s z₀ d π q) w) :
    Has E (absent i s z₀ d π t) w := by
  let l := k.book.original.compose (p.via.obeys.compose h).view
  have e : Parallel E s.base d.room (raw π (s.view z₀)) (raw π (s.view z₀)) :=
    ⟨fun r v => l.source.stay r (l.maps r v),fun r v => l.source.stay r (l.maps r v)⟩
  exact restrictMenu l (OpenMap.identity d₀.toInOrder) d₀.name l e k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt p.note) a b g w₀ u

omit [WithTrees] in
theorem absentMove (i : Nat) (s : Booklet X) (z : Slip X)
    (d : Field X) (π : Place.Row X) (q : Obj X) (m : Y → X) :
    absent i s z d π q ∘ m = absent i (s.to m) (z.to m) (d.to m) (π ∘ m) (q ∘ m) :=
  moveReject i s.base d.room (raw π (s.view z)) (deck i s.width)
    (issue i s.base s.width s.text z.note) q m

end

section
/-! A positive gain and a rejection furnish a terminal response on an actual extension. -/
theorem Gain.reclaim [Deep i] (a : Gain E i s z₀ d σ x)
    (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x)
    (l : Projection E i (s.atHome z₀) d σ) (h : Declines E i s z₀ x) :
    EndBelow E i s z₀ d σ := by
  obtain ⟨v,θ,η,m,b,g⟩ := a
  let u := l.compose b.toAge.down
  obtain ⟨v',θ',η',n,b',g'⟩ := Declines.gain h k p x₀ b.landed u
  let j := b'.toAge.down
  let e := u.compose j
  let t := b'.landed.ground k
  obtain ⟨q,w,r₀,r₁⟩ := b.list.together b'.list k.baseOK.menuType (Atlas.widths k)
  refine ⟨_,_,_,_,b'.landed,Duplex.stack b.toAge b'.toAge,w,?_⟩
  intro Y L o w' r w₀ a₀ c
  let z := p.pull r
  let k' := k.pull r
  let t' := t.pull r
  let l' := e.pull r
  change Has L (absent i s z₀ (component s.ground id v') (raw θ' (raw θ σ)) q ∘ o) w' at c
  rw [absentMove] at c
  let c₁ := z.restrict k' l' t' (b.list.typed.pull r) (w.typed.pull r) (r₀.pull r) w₀ c
  let c₂ := z.restrict k' l' t' (b'.list.typed.pull r) (w.typed.pull r) (r₁.pull r) w₀ c
  let r₁ := g r t' (j.pull r) w₀ a₀ c₁
  let r₂ := g' r t' (.unit t'.toInOrder) w₀ a₀ c₂
  let c' := k'.book.original.compose (z.via.obeys.compose l').view
  exact t'.site.against (Guard.fixed (Guard.along c') (x₀.typed.pull r)).typed w₀
    (((x₀.pull r).negated c' w₀).mp r₂) r₁

theorem forceBy [Deep i] (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x)
    (a : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y} {σ : Place.Row Y},
      Arrow L E m → Landing L i (s.to m) y →
        Projection L i ((s.atHome z₀).to m) (component s.ground m y) σ →
        Gain L i (s.to m) (z₀.to m) (component s.ground m y) σ (x ∘ m))
    (h : Declines E i s z₀ x) : Ends E i s z₀ := by
  intro Y L m v f j u t b
  exact p.finish k (fun r l z =>
    (a r l z).reclaim (k.pull r) (p.pull r) (x₀.pull r) z (Declines.pull h r)) j u t b

end

section
/-! Internal negation is exactly rejection along all permissible changes. -/
theorem HereNow.conflict [Deep i] (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x)
    (h : HereNow E i s z₀ x) (l : HereNow E i s z₀ (reverseOf i s x)) :
    Ends E i s z₀ := by
  obtain ⟨w,w₀,_⟩ := p.booked
  refine Warrant.hit k p w₀ ?_
  intro Y L m y σ v r y₀ y₁ d v₀ b
  let g := ((Warrant.source k p).pull r).compose d.view
  let e := g.target.against (Guard.fixed (Guard.along g) (x₀.typed.pull r)).typed v₀
    (((x₀.pull r).negated g v₀).mp (l r y₀ y₁ d v₀ b)) (h r y₀ y₁ d v₀ b)
  exact (Guard.fixed (Guard.along g) ((k.book.names.toBranches.code p.note w₀).pull r)).crash
    d.dst.site v₀ e

theorem Clause.negative [Deep i] (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x) :
    Insists E i s z₀ (reverseOf i s x) ↔ Declines E i s z₀ x := by
  constructor
  · intro h Y L m v r v₀ b c
    refine h r v₀ b ?_
    intro T D o z l z' g w
    exact HereNow.conflict (k.pull (r.comp l)) z' (x₀.pull (r.comp l))
      (Proceed.live (k.pull (r.comp l)) g (x₀.typed.pull (r.comp l)) (HereNow.pull c l)) w
  · intro h Y L m v r v₀ b n
    have a : Declines L i (s.to m) v (x ∘ m) := Proceed.without (p.pull r) v₀ b (Declines.pull h r)
    intro R U e u f β u₀ u₁ l
    refine forceBy (k.pull r) v₀ ((x₀.opposite k).pull r) ?_ n β u₀ u₁ l
    intro Z K o t σ j u d
    exact Declines.gain (s := (s.to m).to o) (z₀ := v.to o) (x := (x ∘ m) ∘ o) (y := t) (σ := σ)
      (Declines.pull a j) ((k.pull r).pull j) (v₀.pull j)
      ((x₀.pull r).pull j) u d

end

end LocalFields
end AddressClosure
end Place
end Annotated.Layered.Mahlo
