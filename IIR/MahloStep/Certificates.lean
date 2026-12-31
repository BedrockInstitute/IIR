module

public import IIR.MahloStep.EarlierDomains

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
/-! Pass from a typed graph to the associated projection by pointwise parallelism. -/
theorem readProjection [Deep i] (u : View E i i M a.room π) (x₀ : TermAt E x (localNames i M))
    (v : Travels E a.room H) (l : Projection E i a d σ)
    (h : Binds E d.room (raw (via a d (graph a.room d.room σ)) H)
      (meaning i M d.room (raw (via a d (graph a.room d.room σ)) π) x))
    (y₀ : Here E d.room y) (z : Has E H (atW σ y)) :
    Has E (meaning i M d.room (raw σ π) x) y := by
  let p := l.asLink.obeys.view
  let b := eqPass l.src.site p.maps l.view.maps
    (expandGraph l.src.site l.dst.site l.view.maps)
  let k := v (.refl E) (l.view.old y₀) (p.old y₀) (b.backward (.refl E) y₀) z
  exact (parallelMeaning (u.compose p) (u.compose l.view) (b.aim u p.maps l.view.maps)
    x₀ (.refl _) y₀).mp (h (.refl E) y₀ k)

theorem fromReport [Deep i] (d₀ : Display E i d T b₀ l₀)
    (k : Form E W i) (l : TermAt E D (line W T))
    (v : Travels E a.room H) (q₀ : View E i i M a.room π)
    (x₀ : TermAt E x (localNames i M))
    (p : everyAge i a b₀ T D W (reportAt i M π H x) E id) :
    ActiveHere E i M a π H T b₀ W D x := by
  intro Y L m z σ y r z₀ z₁ u y₀ t
  obtain ⟨w,w₀,e⟩ := z₁
  let b := use (k.wk r) (d₀.form.wk r) (l.pull r) w₀
  let h := (d₀.changeAge r z₀ b e.rev).1
  let o := (d₀.changeAge r b z₀ e).1
  let j := u.compose h.down
  let d := (q₀.pull r).compose j.view
  let g := alongId o
  let f := g.maps (.refl L) y₀
  let d₁ := d₀.atSite r z₀
  let t₁ := readProjection (E:=L) (H:=H ∘ m) (σ:=σ) (y:=y)
    (a:=a.to m) (d:=age b₀ T W D m w) (q₀.pull r) (x₀.pull r) (v.pull r) j
    (p r w₀ j.asLink) f t
  exact (g.keeps d₁.name d (x₀.pull r)).liftAt g.toView y₀ t₁

end

section
/-! The local question is small at any registered position. -/
omit [WithTrees] in
theorem toReport (d₀ : Display E i d T b₀ l₀)
    (k : Form E W i) (l : TermAt E D (line W T))
    (p : ActiveHere E i M a π H T b₀ W D x) :
    everyAge i a b₀ T D W (reportAt i M π H x) E id := by
  intro Y L m z g r z₀ u Z K n y v y₀ t
  let b := use (k.wk r) (d₀.form.wk r) (l.pull r) z₀
  rw [meaningMove]
  exact p (r.comp v) (b.pull v) ⟨_,z₀.pull v,(b.pull v).same⟩ (u.obeys.pull v) y₀ t

theorem Warrant.smallHere [Deep i] (u : Built E i s) (p : Warrant E i s z₀)
    (x₀ : TermAt E x (localNames i s.base)) :
    Say E i (fun L m => HereNow L i (s.to m) (z₀.to m) (x ∘ m)) := by
  let b := u.book
  let q := p.via.obeys.dst
  let h := localReport b.display q u.baseOK.small b.ages (Warrant.fits u p)
    (Warrant.source u p) x₀
  refine h.congr ?_
  intro Y L m r
  let a := u.pull r
  let v := a.book
  constructor
  · intro l Z K n t f y e t₀ t₁ z y₀ g
    exact fromReport v.display a.baseOK.small v.ages (p.persist.pull r)
      (Warrant.source a (p.pull r)) (x₀.pull r) l e t₀ t₁ z y₀ g
  · intro l Z K n t f e t₀ f₀
    exact toReport v.display a.baseOK.small v.ages l e t₀ f₀

end

section
/-! Transport refutations and their stable form along a permitted change. -/
def Declines (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (b : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y},
    Arrow L E m → Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    HereNow L i (s.to m) v (b ∘ m) → Ends L i (s.to m) v

def Insists (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (b : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y},
    Arrow L E m → Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    Declines L i (s.to m) v (b ∘ m) → Ends L i (s.to m) v

omit [WithTrees] in
theorem Declines.pull (h : Declines E i s z₀ x) (r : Arrow L E m) :
    Declines L i (s.to m) (z₀.to m) (x ∘ m) := fun k => h (r.comp k)

omit [WithTrees] in
theorem Insists.pull (h : Insists E i s z₀ x) (r : Arrow L E m) :
    Insists L i (s.to m) (z₀.to m) (x ∘ m) := fun k => h (r.comp k)

omit [WithTrees] in
theorem Proceed.without (p : Warrant E i s z₀)
    (q : Warrant E i s z₁) (r : Proceed E i s z₀ z₁)
    (h : Declines E i s z₀ x) : Declines E i s z₁ x :=
  fun k a t => h k a (Proceed.chain (p.pull k) (q.pull k) a (r.pull k) t)

omit [WithTrees] in
theorem Proceed.withTruth (p : Warrant E i s z₀)
    (q : Warrant E i s z₁) (r : Proceed E i s z₀ z₁)
    (h : Insists E i s z₀ x) : Insists E i s z₁ x :=
  fun k a t => h k a (Proceed.chain (p.pull k) (q.pull k) a (r.pull k) t)

theorem HereNow.entails [Deep i] (c₀ : Built E i s)
    (u : TermAt E x (localNames i s.base)) (v : HereNow E i s z₀ x) :
    Insists E i s z₀ x :=
  fun k a t h => h (.refl _) a (Proceed.stay a)
    (Proceed.live (c₀.pull k) t (u.pull k) (HereNow.pull v k))

end

section
/-! Read the small test and turn its internal negation into a rejection on actual future positions. -/
structure OnSite (E : Base X) (i : Nat) (s : Booklet X)
    (c : Counter X) (x : Obj X) (P : Place.Row X) : Prop where
  fit : Fits E (c.room i) i P
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L ((c.room i).to m) v →
    (Has L (P ∘ m) v ↔ HereNow L i (s.to m) ((c.to m).entry v) (x ∘ m))

omit [WithTrees] in
theorem OnSite.pull (h : OnSite E i s c x H) (r : Arrow L E m) :
    OnSite L i (s.to m) (c.to m) (x ∘ m) (H ∘ m) :=
  ⟨h.fit.pull r,fun k => h.read (r.comp k)⟩

def seenAt (i : Nat) (s : Booklet X) (c : Counter X) (x : Obj X) : TestAt X :=
  fun K m t => HereNow K i (s.to m) ((c.to m).entry t) (x ∘ m)

theorem Counting.express [Deep i] (p : Counting E i s c) (x₀ : TermAt E x (localNames i s.base)) :
    ∃ P, OnSite E i s c x P := by
  obtain ⟨f,k⟩ := describe (D:=seenAt i s c x) p.table.head (by
    intro Y L m y r y₀
    let hp := Warrant.smallHere (x:=x ∘ m) (p.table.known.pull r)
      ((p.pull r).actual y₀) (x₀.pull r)
    exact hp.congr (fun _ => .rfl))
  refine ⟨fun q t => fibre (c.width q) i (f q) t,?_,fun r => k.read r⟩
  intro Y L m y r y₀
  exact use (p.site.points.wk r) (univ L i) (k.formed.pull r) y₀

theorem OnSite.notSeen [Deep i] (h : OnSite E i s c x H) (p : Counting E i s c)
    (x₀ : TermAt E x (localNames i s.base)) (u₀ : Here E (c.room i) u) :
    Has E (no (c.room i) H) u ↔ Declines E i s (c.entry u) x := by
  constructor
  · intro n₀ Y L m z r z₀ t a₀
    let d := p.pull r
    let l := u₀.pull r
    obtain ⟨v,v₀,o,_,e,e₁⟩ := d.dial l z₀ t
    let h₀ := p.table.known.pull r
    have a : HereNow L i (s.to m) ((c.to m).entry v) (x ∘ m) := Proceed.live h₀ e (x₀.pull r) a₀
    intro Z K o' w f k w₀ b t₀
    exact Proceed.pay h₀ (d.actual v₀) z₀ e₁ ((d.finished v₀).mp
      (d.site.refute (h.fit.pull r) l (n₀.pull r) v₀ o ((h.read r v₀).mpr a))) k w₀ b t₀
  · intro g
    refine p.site.dismiss h.fit u₀ ?_
    intro Y L m v k v₀ t a₀
    exact (p.stop.read k v₀).mpr
      (g k ((p.pull k).actual v₀) ((p.moving.read k (u₀.pull k) v₀).mp t)
        ((h.read k v₀).mp a₀))

end

section
/-! Double rejection in the small room is equivalent to testing all actual extensions. -/
theorem OnSite.truth [Deep i] (h : OnSite E i s c x H) (p : Counting E i s c)
    (x₀ : TermAt E x (localNames i s.base)) (u₀ : Here E (c.room i) u) :
    Has E (closedAt (c.room i) H) u ↔ Insists E i s (c.entry u) x := by
  constructor
  · intro n₀ Y L m z r z₀ t a₀
    let d := p.pull r
    let l := u₀.pull r
    obtain ⟨v,v₀,o,_,e,e₁⟩ := d.dial l z₀ t
    let h₀ := p.table.known.pull r
    let k := (h.pull r).notSeen d (x₀.pull r) v₀
    have a : Declines L i (s.to m) ((c.to m).entry v) (x ∘ m) :=
      Proceed.without z₀ (d.actual v₀) e a₀
    intro Z K o' w f k' w₀ b t₀
    exact Proceed.pay h₀ (d.actual v₀) z₀ e₁ ((d.finished v₀).mp
      (d.site.refute ((p.site.fitsNo h.fit).pull r) l (n₀.pull r) v₀ o
        (k.mpr a))) k' w₀ b t₀
  · intro g
    refine p.site.dismiss (p.site.fitsNo h.fit) u₀ ?_
    intro Y L m v k v₀ t a₀
    exact (p.stop.read k v₀).mpr
      (g k ((p.pull k).actual v₀) ((p.moving.read k (u₀.pull k) v₀).mp t)
        (((h.pull k).notSeen (p.pull k) (x₀.pull k) v₀).mp a₀))

structure Forced (E : Base X) (i : Nat) (s : Booklet X)
    (c : Counter X) (x : Obj X) (P : Place.Row X) : Prop where
  stable : Fixed E (c.room i) i P
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L ((c.room i).to m) v →
    (Has L (P ∘ m) v ↔ Insists L i (s.to m) ((c.to m).entry v) (x ∘ m))

theorem Counting.force [Deep i] (p : Counting E i s c) (x₀ : TermAt E x (localNames i s.base)) :
    ∃ P, Forced E i s c x P := by
  obtain ⟨H,t⟩ := p.express x₀
  refine ⟨closedAt (c.room i) H,(p.site.stable t.fit).levelAt (Nat.max_self i),?_⟩
  intro Y L m v r v₀
  exact (t.pull r).truth (p.pull r) (x₀.pull r) v₀

end

end LocalFields
end AddressClosure
end Place

end

section
/-! A registered guard exposes a small truth value from the old domain if its reading
agrees with that value along every projection back to the domain. -/
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}

def Revealed (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
    Arrow L E m → Here L ((c.room i).to m) w →
    (Insists L i (s.to m) ((c.to m).entry w) (x ∘ m) ↔
      Has L (meaning i (s.base.to m) ((c.room i).to m)
        (raw (c.home ∘ m) (s.route ∘ m)) (x ∘ m)) w)

omit [WithTrees] in
theorem Revealed.pull (h : Revealed E i s c x) (r : Arrow L E m) :
    Revealed L i (s.to m) (c.to m) (x ∘ m) := fun t => h (r.comp t)

end Place.AddressClosure.LocalFields

end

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
/-! An indexed family of terminal entries supplies declared and reusable charges. -/
def series (i : Nat) (s : Booklet X) (π : Place.Row X) (H : Grid X) (f : Place.Row X) : Rate X :=
  fun L m j => claim i (s.base.to m) (π ∘ m) (right (H ∘ m) j) (s.width ∘ m)
    (s.text ∘ m) (atW (f ∘ m) j) L id

structure ReadyAt (E : Base X) (i : Nat) (s : Booklet X)
    (a : Field X) (π H : Place.Row X) (f : Obj X) : Prop where
  term : TermAt E f (line s.width s.width)
  fits : Fits E a.room i H
  moves : Travels E a.room H
  paid : last i s.base a π H s.token s.ground s.width s.kinds s.text s.date f E id

omit [WithTrees] in
theorem readyAt [Deep i] (h₀ : Built E i s) (p : Warrant E i s z₀) (h : Ends E i s z₀) :
    ReadyAt E i s (s.atHome z₀) (s.view z₀) (s.given i z₀) z₀.note :=
  ⟨p.note,Warrant.fits h₀ p,p.persist,h⟩

def ReceiptRow (E : Base X) (i : Nat) (s : Booklet X) (a : Field X) (π : Place.Row X)
    (I : Obj X) (H : Grid X) (f : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
    ReadyAt L i (s.to m) (a.to m) (π ∘ m) (right (H ∘ m) j) (atW (f ∘ m) j)

omit [WithTrees] in
theorem ReceiptRow.debts (h : ReceiptRow E i s a π I G σ) :
    DueEach E i a s.token s.ground s.width s.kinds s.date (printCard i s.width)
      (deck i s.width) I (series i s π G σ) := by
  intro Y L m j r j₀ Z K n y v u y₀ t p
  exact (h r j₀).paid u y₀ t p

theorem ReadyAt.refund [Deep i] (u : Built E i s) (v : View E i i s.base a.room π)
    (h : ReadyAt E i s a π H f) :
    Refund E i a (deck i s.width) (claim i s.base π H s.width s.text f) := by
  let l := (Registering.basis v u.baseOK.menuType.data
    (u.book.names.toBranches.issueAt h.term))
  intro Y L m b η x r b₀ p x₀ e
  exact l.refund h.fits h.moves r b₀ p x₀ e

theorem ReceiptRow.refundable [Deep i] (u : Built E i s) (v : View E i i s.base a.room π)
    (h : ReceiptRow E i s a π I G σ) :
    Reusable E i a (deck i s.width) I (series i s π G σ) := by
  intro Y L m j r j₀ Z K n b η x k b₀ z x₀ e
  exact ReadyAt.refund (a:=a.to m) (π:=π ∘ m) (u.pull r) (v.pull r) (h r j₀) k b₀ z x₀ e

end

section
/-! A single extension records all actual answers of a small family. -/
structure Receipted (E : Base X) (i : Nat) (s : Booklet X)
    (a : Field X) (π : Place.Row X) (I : Obj X) (H : Grid X) (f : Place.Row X)
    (y u v q : Obj X) : Prop where
  typed : TermAt E y s.token
  kept : Hull.Has E s.token s.width s.date y
  larger : Extend E i a (component s.ground id y) u v
  choices : Recorded E i s.width s.kinds (printCard i s.width) (deck i s.width) q
  holds : Wages E i (component s.ground id y) I (series i s π H f) (via a (component s.ground id y) u) q

theorem buildBatch [Deep i] (c₀ : Built E i s) (w : TermAt E x s.token)
    (k : Hull.Has E s.token s.width s.date x)
    (v : View E i i s.base (component s.ground id x).room π)
    (t : Form E I i) (l : Internal E i s.width s.kinds I)
    (p : ReceiptRow E i s (component s.ground id x) π I G σ) :
    ∃ y f g q, Receipted E i s (component s.ground id x) π I G σ y f g q := by
  let j := c₀.book
  obtain ⟨y,f,g,q,y₀,y₁,v',u',e'⟩ := gathering j.display j.ages c₀.baseOK w k t l
    c₀.baseOK.menuType.data (DueEach.declare (ReceiptRow.debts p))
    (ReceiptRow.refundable c₀ v p) j.joint
  exact ⟨y,f,g,q,y₀,y₁,v',u',e'⟩

namespace Receipted
variable (j₀ : Receipted E i s a π I G σ y u v q)
include j₀

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Receipted L i (s.to m) (a.to m) (π ∘ m) (I ∘ m) (G ∘ m) (σ ∘ m)
      (y ∘ m) (u ∘ m) (v ∘ m) (q ∘ m) := by
  obtain ⟨_,t,p⟩ := j₀.kept
  exact ⟨j₀.typed.pull r,⟨_,t.pull r,p.pull r⟩,j₀.larger.pull r,j₀.choices.pull r,
    fun h => j₀.holds (r.comp h)⟩

theorem useAt [Deep i] (c₀ : Built E i s) (l : View E i i s.base a.room π)
    (p : ReceiptRow E i s a π I G σ) (t₀ : TermAt E t I)
    (w₀ : Here E (component s.ground id y).room w) (h : Has E (right G t) (call (component s.ground id y).room.pt a.room.pt u w))
    (k : Has E (reject i s.base (component s.ground id y).room
        (raw (via a (component s.ground id y) u) π) (deck i s.width) (issue i s.base s.width s.text (atW σ t)) q) w) :
    Halt E (component s.ground id y).room w := by
  let d := c₀.book.display.atSite (.refl E) j₀.typed
  exact localAnswer (ReadyAt.refund c₀ l (p (.refl E) t₀)) c₀.baseOK.menuType.data
    d j₀.larger.link.obeys j₀.choices.typed (j₀.holds (.refl E) t₀) (.refl E) w₀ h k

end Receipted

end

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo
