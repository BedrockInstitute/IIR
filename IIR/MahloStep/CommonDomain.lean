module

public import IIR.MahloStep.Instances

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

section
/-! A step preserves all old payments and composes with any further step. -/
structure Proceed (E : Base X) (i : Nat) (s : Booklet X) (u v : Slip X) : Prop where
  rising : Way E s.origin.room u.anchor v.anchor
  expands : Expands E i s.base s.origin s.route s.ground s.token s.width s.text s.date u.note v.note
  see : ∃ σ, Ride E i s.origin (s.atHome u) (s.atHome v) u.via v.via σ ∧
    Binds E (s.atHome v).room (s.given i v) (raw σ (s.given i u))

omit [WithTrees] in
theorem Proceed.pull (h : Proceed E i s z₀ z₁) (r : Arrow L E m) :
    Proceed L i (s.to m) (z₀.to m) (z₁.to m) := by
  obtain ⟨_,k,u⟩ := h.see
  exact ⟨h.rising.pull r,Expands.pull h.expands r,_,k.pull r,Binds.pull u r⟩

omit [WithTrees] in
theorem Proceed.stay (p₀ : Warrant E i s z₀) : Proceed E i s z₀ z₀ :=
  ⟨p₀.via.obeys.src.site.stay (.refl E) p₀.anchor,Expands.stay,_,
    Ride.unit p₀.via,Binds.stay⟩

omit [WithTrees] in
theorem Proceed.chain (p₀ : Warrant E i s z₀) (p₁ : Warrant E i s z₁)
    (p₂ : Warrant E i s z₂) (u : Proceed E i s z₀ z₁) (v : Proceed E i s z₁ z₂) :
    Proceed E i s z₀ z₂ := by
  obtain ⟨_,r,b⟩ := u.see
  obtain ⟨_,h,c⟩ := v.see
  refine ⟨p₀.via.obeys.src.site.chain (.refl E) p₀.anchor p₁.anchor p₂.anchor
    u.rising v.rising,Expands.compose u.expands v.expands,_,r.compose h,?_⟩
  exact fun y z k => b y (h.projection.view.maps y z) (c y z k)

theorem Proceed.pay [Deep i] (c : Built E i s) (u : Warrant E i s z₀)
    (v : Warrant E i s z₁) (q : Proceed E i s z₀ z₁)
    (h₀ : Ends E i s z₀) : Ends E i s z₁ := by
  obtain ⟨_,r,t⟩ := q.see
  intro Y L m x f k x₀ h p
  exact c.book.follows r u.note v.note (Warrant.fits c u) u.persist
    (Warrant.fits c v) v.persist t q.expands h₀ k x₀ h p

end

section
/-! The same candidate remains live after each verified step. -/
omit [WithTrees] in
theorem HereNow.pull (u : HereNow E i s z₀ x) (r : Arrow L E m) :
    HereNow L i (s.to m) (z₀.to m) (x ∘ m) :=
  fun k => u (r.comp k)

theorem Proceed.live [Deep i] (c : Built E i s) (q : Proceed E i s z₀ z₁)
    (x₀ : TermAt E x (localNames i s.base)) (h₀ : HereNow E i s z₀ x) :
    HereNow E i s z₁ x := by
  obtain ⟨_,r,t⟩ := q.see
  intro Y L m y σ v k a u p v₀ h
  let h₁ := Paths.byRide (r.pull k) p (Binds.pull t k)
  let m₀ := c.book.original.pull k
  let l := m₀.compose (h₁.source.obeys.compose h₁.old).view
  let l' := m₀.compose (h₁.target.obeys.compose h₁.later).view
  exact (parallelMeaning l l' (h₁.routes m₀) (x₀.pull k) (.refl L) v₀).mp
    (h₀ k a u h₁.old v₀ (h₁.retain (.refl L) v₀ h))

end

section
/-! A step only tests typed small maps and their action on the current predicate. -/
def goAlong (i : Nat) (a b c : Field X) (x y : Obj X) (P Q : Place.Row X) : Question X :=
  fun L m => ∃ σ, Ride L i (a.to m) (b.to m) (c.to m) (x ∘ m) (y ∘ m) σ ∧
    Binds L (c.room.to m) (Q ∘ m) (raw σ (P ∘ m))

variable {P₀ Q₀ : Place.Row X}

omit [Recipes] [WithTrees] in
theorem smallRide [Layered.Fits i] (u : Link E i a b x) (v : Link E i a c y)
    (w : Fits E b.room i P₀) (k : Travels E b.room P₀)
    (t : Fits E c.room i Q₀) : Say E i (goAlong i a b c x y P₀ Q₀) := by
  let j := u.obeys.dst.site
  let l := v.obeys.dst.site
  let h := (funSpace l.points j.points).level (Nat.max_self _)
  let r := h.drop
  have f : MapTo h.bind (b.room.to Prod.fst) (c.room.to Prod.fst) (via (b.to Prod.fst) (c.to Prod.fst) Prod.snd) :=
    byLine (j.pull r) (l.pull r) h.var
  have z := Ride.ask (u.pull r) (v.pull r) f
  have p : Fits h.bind (c.room.to Prod.fst) i
      (raw (via (b.to Prod.fst) (c.to Prod.fst) Prod.snd) (P₀ ∘ Prod.fst)) := fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ e a₀ => w (r.comp e) (f e a₀)
  have m := z.pair (sayBinds (l.pull r) (t.pull r) p)
  refine (Say.reply h m (Nat.le_refl _)).congr ?_
  intro Y L n e
  constructor
  · rintro ⟨x,_,q,w₀⟩
    exact ⟨via (b.to n) (c.to n) x,q,w₀⟩
  · rintro ⟨σ,q,b₁⟩
    let j' := j.pull e
    let v := q.actual
    let g := eqPass j' v.projection.view.maps q.projection.view.maps
      (expandGraph j' (l.pull e) q.projection.view.maps)
    refine ⟨graph (b.room.to n) (c.room.to n) σ,q.projection.asLink.term,v,?_⟩
    intro Z K m a f y₀ z₀
    exact k (e.comp f) (q.projection.view.maps f y₀) (v.projection.view.maps f y₀)
      (g.backward f y₀) (b₁ f y₀ z₀)

theorem Warrant.smallStep [Deep i] (c : Built E i s) (u : Warrant E i s z₀)
    (v : Warrant E i s z₁) :
    Say E i (fun L m => Proceed L i (s.to m) (z₀.to m) (z₁.to m)) := by
  let h := smallRide u.via v.via (Warrant.fits c u) u.persist (Warrant.fits c v)
  let a := Say.embody (c.book.home.site.passage (.refl E) u.anchor v.anchor)
  refine (a.pair ((c.book.sayExpansion u.note v.note).pair h)).congr ?_
  intro Y L m _
  exact ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,fun p => ⟨p.rising,p.expands,p.see⟩⟩

end

section
/-! Equality of labelled arrows yields equal guards on the same input. -/
omit [WithTrees] in
theorem Branches.codeEqual
    (u : Branches E i W B A C (localNames i M))
    (f₀ : TermAt E f (line W W)) (j : EqAt E f g (line W W)) (z : TermAt E x W) :
    EqAt E (call W (localNames i M) C (call W W f x)) (call W (localNames i M) C (call W W g x)) (localNames i M) := by
  let h := u.base.small
  exact arrowEq h u.form u.expr.same (use h h f₀ z)
    (arrowEq h h j z z.same)

theorem Forwards.equal [Deep i] (l : View E i i M N π)
    (b : Branches E i W B A C (localNames i M))
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
    (p : EqAt E f g (line W W)) : Forwards E i M N π C f g W := by
  intro Y L m t r t₀ Z K n v a v₀ h
  let k := b.pull r
  let d := Guard.read ((l.pull r).pull a)
  rw [Guard.meaningMove] at h ⊢
  let e := (k.codeEqual (M := M.to m) (f₀.pull r) (p.pull r) t₀).pull a
  exact h.byEq (d.guardEq e.first ((k.code (M := M.to m) (g₀.pull r) t₀).pull a) e v₀)

theorem Built.expansion [Deep i] (c : Built E i s) (u : Warrant E i s z₀)
    (v : Warrant E i s z₁) (p : EqAt E z₀.note z₁.note (line s.width s.width)) :
    Expands E i s.base s.origin s.route s.ground s.token s.width s.text s.date z₀.note z₁.note := by
  intro Y L m t w r _ l Z K n y k y₀
  exact Forwards.equal ((c.book.original.pull r).compose l.obeys.view)
    (c.book.names.toBranches.pull r) (u.note.pull r) (v.note.pull r) (p.pull r) k y₀

structure SameSlip (E : Base X) (s : Booklet X) (x y : Slip X) : Prop where
  age : EqAt E x.age y.age s.token
  via : EqAt E x.via y.via (line (s.atHome x).room.pt s.origin.room.pt)
  anchor : EqAt E x.anchor y.anchor s.origin.room.pt
  test : EqAt E x.test y.test (line (s.atHome x).room.pt s.width)
  note : EqAt E x.note y.note (line s.width s.width)

omit [Recipes] [WithTrees] in
theorem SameSlip.pull (t : SameSlip E s z₀ z₁) (r : Arrow L E m) :
    SameSlip L (s.to m) (z₀.to m) (z₁.to m) :=
  ⟨t.age.pull r,t.via.pull r,t.anchor.pull r,t.test.pull r,t.note.pull r⟩

end

section
/-! The judgement for a test survives conversion of its source type. -/
omit [Recipes] [WithTrees] in
theorem sameDomain [Layered.Fits i] (p : Same E x y i) (k : Form E x i) (l : Form E y i)
    (v : Form E A i) : Same E (line x A) (line y A) (max i i) := by
  let u := univ E i
  have t := (reflChange (.refl E)).more u k l p
  exact t.atType (funSpace u.var (v.wk u.drop))

omit [WithTrees] in
theorem Warrant.nextBase [Deep i] (h : Warrant E i s z₀) (k : Warrant E i s z₁)
    (p : SameSlip E s z₀ z₁) (c : Built E i s) :
    Enlarges E i (s.atHome z₀) (s.atHome z₁) unitRow unitRow ∧
    Same E (s.atHome z₀).room.pt (s.atHome z₁).room.pt i :=
  c.book.display.changeAge (.refl E) h.age k.age p.age

omit [WithTrees] in
theorem SameSlip.rev [Deep i] (p : SameSlip E s z₀ z₁) (c : Built E i s)
    (h : Warrant E i s z₀) (k : Warrant E i s z₁) :
    SameSlip E s z₁ z₀ := by
  let u := (h.nextBase k p c).2
  let j {a : Obj X} (v : Form E a i) :=
    sameDomain u h.via.obeys.dst.site.points k.via.obeys.dst.site.points v
  exact ⟨p.age.rev,p.via.rev.conv (j c.book.home.site.points),p.anchor.rev,
    p.test.rev.conv (j c.baseOK.small),p.note.rev⟩

theorem SameSlip.proceed [Deep i] (p : SameSlip E s z₀ z₁) (c : Built E i s)
    (h : Warrant E i s z₀) (k : Warrant E i s z₁) :
    Proceed E i s z₀ z₁ := by
  let u := c.book.home.site
  let d := (h.nextBase k p c).1.down
  let dom := (h.nextBase k p c).2
  let a := (u.stay (.refl E) h.anchor).byEq (u.sameAt (u.paths h.anchor)
    h.anchor k.anchor p.anchor)
  refine ⟨a,c.expansion h k p.note,unitRow,⟨h.via,k.via,d,?_⟩,?_⟩
  · refine eqPass u (h.via.obeys.compose d).view.maps k.via.obeys.view.maps ?_
    intro Y L m x r x₀
    let v := d.view.maps r x₀
    exact arrowAlong (dom.pull r) (u.points.wk r).same (p.via.pull r) v.same
  · intro Y L m x r x₀ t
    let v := d.view.maps r x₀
    let b := c.baseOK.pull r
    let z := use (d.src.site.points.wk r) b.small (h.test.pull r) v
    let q := arrowAlong (dom.pull r) b.small.same (p.test.pull r) v.same
    exact t.byEq (arrowEq b.small (univ L i) b.read.same z q).rev

end

section
/-! Reindex the test along the changed age before transporting persistence and the anchor. -/
def Slip.atAge (z : Slip X) (t : Obj X) : Slip X := { z with age := t }

omit [Recipes] [WithTrees] in
theorem Warrant.saved (u : Warrant E i s z₀) (p : EqAt E z₀.age t s.token) :
    SameSlip E s z₀ (z₀.atAge t) :=
  ⟨p,u.via.term.same,u.anchor.same,u.test.same,u.note.same⟩

omit [WithTrees] in
theorem Warrant.retime [Deep i] (h : Warrant E i s z₀) (c : Built E i s)
    (t₀ : TermAt E t s.token) (p : EqAt E z₀.age t s.token) :
    Warrant E i s (z₀.atAge t) := by
  obtain ⟨l,u⟩ := c.book.display.changeAge (.refl E) h.age t₀ p
  have g {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}
      (r : Arrow L E m) (x₀ : Here L ((s.atHome (z₀.atAge t)).room.to m) x) :
      Same L (atW (s.given i z₀ ∘ m) x) (atW (s.given i (z₀.atAge t) ∘ m) x) i := by
    let b := c.baseOK.pull r
    let v := l.down.view.maps r x₀
    let j := arrowAlong (u.pull r) b.small.same (h.test.same.pull r) v.same
    exact arrowEq b.small (univ L i) b.read.same j.first j
  refine ⟨t₀,?_,Copy.relink l u h.via,h.anchor,
    h.test.conv (sameDomain u l.down.src.site.points l.down.dst.site.points c.baseOK.small),
    ?_,?_,?_⟩
  · obtain ⟨x,x₀,e⟩ := h.booked
    exact ⟨x,x₀,e.thenEq p⟩
  · exact h.note
  · intro Y L m v w r v₀ w₀ b k
    exact (h.persist r (l.down.view.maps r v₀) (l.down.view.maps r w₀)
      (l.down.view.future r v₀ w₀ b) (k.byEq (g r v₀).rev)).byEq (g r w₀)
  · intro Y L m v r v₀ k
    let b := c.book.home.site.pull r
    let d := l.down.view.maps r v₀
    let e := arrowAlong (u.pull r) b.points.same (h.via.term.same.pull r) d.same
    exact (h.valid r d (k.byEq (g r v₀).rev)).byEq
      (b.sameAt (b.paths (h.anchor.pull r)) e.first e.second e)

end

end LocalFields
end AddressClosure
end Place

end

section
/-! A small formula tests preservation along future positions. -/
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
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

def travelsIn (M : Room X) (H : Place.Row X) : Question X :=
  Question.eachPair M.pt M.pt fun z u v => M.rel z u v ⟶ H z u ⟶ H z v

theorem sayTravels (u : Site E i M) (l : Fits E M i H) :
    Say E i (fun L m => Travels L (M.to m) (H ∘ m)) := by
  have v : Say E i (travelsIn M H) := by
    apply Say.pairAt u.points u.points
    intro Y L m x y e h k
    exact (funSpace (u.passage e h k) (funSpace (l e h) (l e k))).level (by simp)
  refine v.congr ?_
  intro Y L m r
  constructor
  · intro s Z K n x y t x₀ y₀
    let p := r.comp t
    exact (Question.sayTwo (u.passage p x₀ y₀) (l p x₀) (l p y₀)).mp (s t x₀ y₀) (.refl K)
  · intro s Z K n x y t x₀ y₀
    let p := r.comp t
    refine (Question.sayTwo (u.passage p x₀ y₀) (l p x₀) (l p y₀)).mpr ?_
    intro W J h a
    exact s (t.comp a) (x₀.pull a) (y₀.pull a)

end LocalFields
end AddressClosure
end Place

end

section
/-! Testing well-typed records only requires two small judgements. -/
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

structure Confirm (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) : Prop where
  moves : Travels E (s.atHome z).room (s.given i z)
  based : Based E i s z

omit [WithTrees] in
theorem sayConfirm [Deep i] (c : Built E i s) (u : Link E i s.origin (s.atHome z₀) z₀.via)
    (x₀ : Here E s.origin.room z₀.anchor)
    (t : TermAt E z₀.test (line (s.atHome z₀).room.pt s.width)) :
    Say E i (fun L m => Confirm L i (s.to m) (z₀.to m)) := by
  let p := u.obeys.dst.site
  have l : Fits E (s.atHome z₀).room i (s.given i z₀) := by
    intro Y L m v r v₀
    let a := c.baseOK.pull r
    exact use a.small (univ L i) a.read (use (p.points.wk r) a.small (t.pull r) v₀)
  have h : Fits E (s.atHome z₀).room i
      (raw (via s.origin (s.atHome z₀) z₀.via) (right s.origin.room.rel z₀.anchor)) := by
    intro Y L m v r v₀
    exact u.obeys.src.site.passage r (x₀.pull r) (u.obeys.view.maps r v₀)
  refine ((sayTravels p l).pair (sayBinds p l h)).congr ?_
  intro Y L m r
  exact ⟨fun q => ⟨q.1,q.2⟩,fun q => ⟨q.moves,q.based⟩⟩

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo
