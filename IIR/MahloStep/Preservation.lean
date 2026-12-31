module

public import IIR.MahloStep.Queries

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
/-! Two recorded menus have a common enlargement at the same level. -/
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
variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h : Family X} {p : Obj X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}

omit [WithTrees] in
theorem Recorded.together [Deep i] (a : Recorded E i W B V A p) (b : Recorded E i W B V A q)
    (d : Cabinet E i W B V A) (c : FiniteWidths E i W B) :
    ∃ v, Recorded E i W B V A v ∧ Includes E i A p v ∧ Includes E i A q v := by
  obtain ⟨f,k⟩ := Duplex.source d a
  obtain ⟨g,l⟩ := Duplex.source d b
  let u := arity d.data a.typed
  let v := arity d.data b.typed
  let w := d.basis.small
  let t := Duplex.selected u v w k.typed l.typed
  let h := coprodWell u v
  refine ⟨_,Duplex.packed d h (c.plus (.refl E) u a.width v b.width) t,
    Duplex.embeds d a k h t ?_,Duplex.embeds d b l h t ?_⟩
  · intro Y L m j r j₀
    exact Duplex.outputs (u.wk r) (v.wk r) (w.wk r) (k.typed.pull r) (l.typed.pull r) true j₀
  · intro Y L m j r j₀
    exact Duplex.outputs (u.wk r) (v.wk r) (w.wk r) (k.typed.pull r) (l.typed.pull r) false j₀

end LocalFields
end AddressClosure
end Place

end

section
/-! Use pointwise comparison with a realised projection to recover each demanded answer. -/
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
variable {h : Family X} {p : Obj X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
namespace Duplex
variable {R₀ : Review X}

theorem fromAction [Deep i] (r : Refund E i a A R₀) (u : Form E A (i+1))
    (l : Link E i a d f) (c : Act E i a d e A R₀ f g x y q) :
    bought i e R₀ (raw (via d e x) (via a d f)) q E id := by
  let v := l.obeys.compose c.enlarge.link.obeys
  intro Y L m b k t b₀ h
  have r' : Refund L i (a.to m) (A ∘ m) (after R₀ m) := fun j => r (t.comp j)
  let w := (v.pull t).compose h.obeys
  refine r'.realise (u.wk t) b₀ w (c.menu.pull t) ?_
  intro Z K n j
  obtain ⟨_,z,d₀,a₀⟩ := c.answer (t.comp j) (b₀.pull j) (h.obeys.pull j)
  refine ⟨_,z,eqPass (w.pull j).src.site z.view.maps (w.pull j).view.maps ?_,a₀⟩
  intro Y' L' m' y₀ l₀ y₁
  exact (d₀ l₀ y₁).thenEq
    (c.aligned ((t.comp j).comp l₀) (h.obeys.view.maps (j.comp l₀) y₁))

theorem allAt [Deep i] (p : Refund E i a A R₀) (u : Form E A (i+1))
    (h : Projection E i a d π) (v : Ready E i A q)
    (b : bought i d R₀ π q E id)
    {e : Field Y} {ν : Place.Row Y} (r : Arrow L E m) (s : Ground L i e)
    (k : Projection L i (d.to m) e ν) :
    R₀ L m e (raw ν (π ∘ m)) (q ∘ m) := by
  let g := k.asLink
  let t := g.obeys
  let v₀ := v.pull r
  have c : EqualMap L (d.room.to m) e.room (via (d.to m) e (graph (d.room.to m) e.room ν)) ν :=
    expandGraph k.src.site k.dst.site k.view.maps
  let l := eqPass k.src.site t.view.maps k.view.maps c
  let h₀ := h.pull r
  let a₀ := l.aim h₀.view t.view.maps k.view.maps
  refine p r s (h₀.compose k) v₀ ?_
  intro Z K n x z x₀ f
  let s₀ := s.pull z
  let j := v₀.pull z
  exact f (.refl K) x₀ (s₀.site.stay (.refl _) x₀)
    ⟨_,_,_,_,_,s₀,OpenMap.identity s₀.toInOrder,x₀,x₀.same,
      (h₀.compose t).pull z,a₀.pull z,j,Includes.stay (u.wk (r.comp z)) j,
      b (r.comp z) s₀ (g.pull z)⟩

theorem stack (l : Enlarges E i a d π σ) (r : Enlarges E i d e H τ) :
    Enlarges E i a e (raw H π) (raw σ τ) := by
  let p := l.down.view
  let k := l.start
  let h := r.down.view
  let u := r.start
  refine ⟨l.down.compose r.down,u.compose k,?_,?_⟩
  · intro Y L m x q x₀
    let y := k.maps q x₀
    let v := h.maps q (u.maps q y)
    exact p.source.chain q (p.maps q v) (p.maps q y) x₀
      (p.future q v y (r.back.forward q y)) (l.back.forward q x₀)
  · intro Y L m x q x₀
    let y := k.maps q x₀
    let v := h.maps q (u.maps q y)
    exact p.source.chain q x₀ (p.maps q y) (p.maps q v) (l.back.backward q x₀)
      (p.future q y v (r.back.backward q y))

end Duplex
end LocalFields
end AddressClosure
end Place

end

section
open Canopy (Recipes WithTrees)

section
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
/-! Reinterpret a failing menu along pointwise parallel projections. -/
structure Landing (E : Base X) (i : Nat) (s : Booklet X) (y : Obj X) : Prop where
  age : TermAt E y s.token
  booked : Hull.Has E s.token s.width s.date y

namespace Landing
variable (p : Landing E i s y)
include p

omit [Recipes] [WithTrees] in
theorem pull (r : Arrow L E m) : Landing L i (s.to m) (y ∘ m) := by
  obtain ⟨_,u,v⟩ := p.booked
  exact ⟨p.age.pull r,_,u.pull r,v.pull r⟩

omit [WithTrees] in
theorem ground [Deep i] (k : Built E i s) : Ground E i (component s.ground id y) :=
  k.book.display.atSite (.refl _) p.age

end Landing

def Denied (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (d : Field X) (σ : Place.Row X) (q : Obj X) :=
  denial d σ (s.given i z) (denials i s z d (raw σ (s.view z)) q) E id

def EndBelow (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (a : Field X) (σ : Place.Row X) :=
  ∃ x θ τ q, Landing E i s x ∧ Enlarges E i a (component s.ground id x) θ τ ∧
      Recorded E i s.width s.kinds (printCard i s.width) (deck i s.width) q ∧
      Denied E i s z (component s.ground id x) (raw θ σ) q

theorem Warrant.denied [Deep i] (p : Warrant E i s z₀) (k : Built E i s) (b : Ground E i d)
    (j : Projection E i (s.atHome z₀) d π)
    (t : Projection E i (s.atHome z₀) d σ)
    (e : Parallel E (s.atHome z₀).room d.room π σ)
    (u : Ready E i (deck i s.width) q) (h : Denied E i s z₀ d π q) :
    Denied E i s z₀ d σ q := by
  let l := k.book.original.compose p.via.obeys.view
  let g := e.aim l j.view.maps t.view.maps
  let a := k.baseOK.menuType.data
  let y := k.book.names.toBranches.issueAt p.note
  intro Y L m w r w₀ b₀ h₀
  let v := b.pull r
  let v₀ := OpenMap.identity v.toInOrder
  exact h r w₀ (p.persist r (t.view.maps r w₀) (j.view.maps r w₀) (e.backward r w₀) b₀)
    (restrictMenu ((l.compose t.view).pull r) v₀ v.name
      ((l.compose j.view).pull r) (g.pull r) (a.wk r) (y.pull r)
      (u.pull r) (u.pull r) (Includes.stay (a.wk r) (u.pull r)) w₀ h₀)

end

section
/-! At each realised stage use the pointwise comparable composite to produce the demanded projection. -/
theorem Warrant.finish [Deep i] (p : Warrant E i s z₀) (k : Built E i s)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y} {σ : Place.Row Y},
      Arrow L E m → Landing L i (s.to m) y →
        Projection L i ((s.atHome z₀).to m) (component s.ground m y) σ →
        EndBelow L i (s.to m) (z₀.to m) (component s.ground m y) σ) :
    Ends E i s z₀ := by
  refine k.book.fromHere p.via.obeys p.note (p.fits k) p.persist ?_
  intro Y L m y f r y₀ y₁ l
  obtain ⟨x,u,v,q,d,n,t,j⟩ := h r ⟨y₀,y₁⟩ l.obeys
  let g := d.ground (k.pull r)
  let e := n.asExtend
  let a := n.down
  let b := e.link.obeys
  let z := eqPass a.src.site a.view.maps b.view.maps
    (EqualMap.rev (expandGraph a.src.site g.site a.view.maps))
  let θ := l.obeys.compose b
  refine ⟨_,_,_,_,d.age,d.booked,e,t,_,θ,fun j w => (θ.view.maps j w).same,?_⟩
  intro Z K k' w t' w₀ o o'
  exact (p.pull r).denied (k.pull r) g (l.obeys.compose a) (l.obeys.compose b)
    (z.aim l.obeys.view a.view.maps b.view.maps) t.typed j t' w₀ o o'

end

section
/-! Recover the exact projection from an action, then account for every later projection. -/
structure Rise (E : Base X) (i : Nat) (s : Booklet X) (a : Field X)
    (v : Obj X) (σ τ : Place.Row X) (q : Obj X) : Prop where
  landed : Landing E i s v
  toAge : Enlarges E i a (component s.ground id v) σ τ
  list : Recorded E i s.width s.kinds (printCard i s.width) (deck i s.width) q

omit [Recipes] [WithTrees] in
theorem Rise.pull (h : Rise E i s a v σ τ q) (r : Arrow L E m) :
    Rise L i (s.to m) (a.to m) (v ∘ m) (σ ∘ m) (τ ∘ m) (q ∘ m) :=
  ⟨h.landed.pull r,h.toAge.pull r,h.list.pull r⟩

def PaidAbove (E : Base X) (i : Nat) (s : Booklet X) (a : Field X)
    (π H : Place.Row X) (f q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y}, Arrow L E m →
    Ground L i d → Projection L i (a.to m) d σ →
      claim i s.base π H s.width s.text f L m d σ (q ∘ m)

theorem ReadyAt.bill [Deep i] (p : ReadyAt E i s (component s.ground id y) π H f)
    (k : Built E i s) (h : Landing E i s y)
    (l : View E i i s.base (component s.ground id y).room π) :
    ∃ v θ τ q, Rise E i s (component s.ground id y) v θ τ q ∧
      PaidAbove E i s (component s.ground id v) (raw θ π) (raw θ H) f q := by
  let j := h.ground k
  let o := Link.unit j.toInOrder
  obtain ⟨v,_,u,g,q,v₀,v₁,_,act₀,t⟩ := p.paid (.refl E) h.age h.booked o
  let e := act₀.enlarge
  let d := o.obeys.compose e.link.obeys
  let r := e.back
  let old := component s.ground id y
  let now := component s.ground id v
  have eq : EqualMap E (component s.ground id y).room (component s.ground id v).room
      (raw (via old now u) (via old old (graph old.room old.room unitRow))) (via old now u) := by
    intro Y L m w a w₀
    exact expandGraph j.site j.site (Projection.unit j.toInOrder).view.maps a
      (e.link.obeys.view.maps a w₀)
  let c := k.baseOK.menuType.data
  refine ⟨_,_,_,_,⟨⟨v₀,v₁⟩,r,t⟩,?_⟩
  intro Y L m w σ a w₀ w₁ Z K n' x b x₀ a₀ b₀
  exact Duplex.allAt (p.refund k l) c r.down t.typed
    (Refund.change (p.refund k l) c d r.down eq t.typed (Duplex.fromAction (p.refund k l) c o act₀))
    a w₀ w₁ b x₀ a₀ b₀

end

section
/-! A recorded clause has a recorded complement at the same universe level. -/
structure Clause (E : Base X) (i : Nat) (s : Booklet X) (x : Obj X) : Prop where
  typed : TermAt E x (localNames i s.base)
  code : Hull.Has E (localNames i s.base) s.width s.text x

def reverseOf (i : Nat) (s : Booklet X) (x : Obj X) :=
  negate i (family i s.base.pt) (bright i s.base) x

omit [WithTrees] in
theorem Clause.pull (h : Clause E i s x) (r : Arrow L E m) :
    Clause L i (s.to m) (x ∘ m) := by
  obtain ⟨_,v,k⟩ := h.code
  exact ⟨h.typed.pull r,_,v.pull r,k.pull r⟩

theorem Clause.opposite [Deep i] (h : Clause E i s x) (k : Built E i s) :
    Clause E i s (reverseOf i s x) := by
  let f := k.book.original.source
  let l := famTy f.points
  let p := one E i
  let u := ignoreAt p (localWords f).namesTy h.typed
  refine ⟨negateAt l (alwaysOn f).typed h.typed,?_⟩
  refine k.book.blocks (.refl E) p (Atlas.widths k).one u ?_
  have a := (h.pull p.drop).code
  exact transfer a (Script.beta (one p.bind i)
    ((localWords f).namesTy.wk (p.drop.comp (one p.bind i).drop))
    (h.typed.pull (p.drop.comp (one p.bind i).drop)) p.var).rev

theorem Clause.negated [Deep i] (h : Clause E i s x)
    (d : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (reverseOf i s x)) w ↔
      Has E (no N (meaning i s.base N π x)) w :=
  Guard.negative (Guard.along d) (litAlong d) h.typed w₀

end

end LocalFields
end AddressClosure
end Place

end

section
/-! Two guards that hold together in the inner field give the reading of their
conjunction at every stronger position. -/
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}

theorem duelReads [Deep i] (x₀ : TermAt E x (localNames i M))
    (y₀ : TermAt E y (localNames i M)) (d : View E i i M N π)
    (w₀ : Here E N w) :
    Has E (meaning i M N π (duel i M x y)) w ↔
      Has E (meaning i M N π x) w ∧ Has E (meaning i M N π y) w :=
  Guard.joined (Guard.along d) x₀ y₀ (Guard.litAlong d) w₀

theorem rawDuel [Deep i] (k : Built E i s) (p : Warrant E i s z₀)
    (x₀ : Clause E i s x) (y₀ : Clause E i s y) :
    HereNow E i s z₀ (duel i s.base x y) ↔ HereNow E i s z₀ x ∧ HereNow E i s z₀ y := by
  constructor
  · intro g
    constructor
    · intro Y L m t σ v r t₀ t₁ j v₀ b
      have d := g r t₀ t₁ j v₀ b
      rw [duelMove] at d
      exact ((duelReads (M:=s.base.to m) (x₀.typed.pull r) (y₀.typed.pull r)
        (((Warrant.source k p).pull r).compose j.view) v₀).mp d).1
    · intro Y L m t σ v r t₀ t₁ j v₀ b
      have d := g r t₀ t₁ j v₀ b
      rw [duelMove] at d
      exact ((duelReads (M:=s.base.to m) (x₀.typed.pull r) (y₀.typed.pull r)
        (((Warrant.source k p).pull r).compose j.view) v₀).mp d).2

  · rintro ⟨h,g⟩ Y L m t σ v r t₀ t₁ j v₀ b
    rw [duelMove]
    exact (duelReads (M:=s.base.to m) (x₀.typed.pull r) (y₀.typed.pull r)
      (((Warrant.source k p).pull r).compose j.view) v₀).mpr
      ⟨h r t₀ t₁ j v₀ b,g r t₀ t₁ j v₀ b⟩

def Carries (E : Base X) (i : Nat) (s : Booklet X) (x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {z : Slip Y},
    Arrow L E m → Warrant L i (s.to m) z →
      HereNow L i (s.to m) z (x ∘ m) → HereNow L i (s.to m) z (y ∘ m)

omit [WithTrees] in
theorem Carries.force (t : Carries E i s x y) (h : Insists E i s z₀ x) :
    Insists E i s z₀ y := by
  intro Y L m v r v₀ j d
  refine h r v₀ j ?_
  intro Z K n u e u₀ l b U D o w f t₁ t₂ t₃ p
  exact d e u₀ l (t (r.comp e) u₀ b) t₁ t₂ t₃ p

end Place.AddressClosure.LocalFields

end

section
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
/-! A fresh registration keeps the original clause on every subsequent projection. -/
def monitored (i : Nat) (s : Booklet X) (y g x : Obj X) :=
  meaning i s.base (component s.ground id y).room (raw (via s.origin (component s.ground id y) g) s.route) x

structure Monitor (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (y g : Obj X) (σ : Place.Row X) (x v : Obj X) : Prop where
  first : Stay E i s z y g σ
  topic : Clause E i s x
  last : Landing E i s v
  larger : Enlarges E i (component s.ground id y) (component s.ground id v) unitRow unitRow
  remember : Understood E i s.base (component s.ground id y)
    (component s.ground id v) (raw (via s.origin (component s.ground id y) g) s.route) x

omit [WithTrees] in
theorem Stay.monitor [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t : Clause E i s x) : ∃ v, Monitor E i s z₀ y g σ x v := by
  obtain ⟨_,a,b,l,u⟩ := k.book.alerts (.refl E) t.typed t.code h.age h.has h.track.target
  exact ⟨_,h,t,⟨a,b⟩,l,u⟩

namespace Monitor
variable (p : Monitor E i s z₀ y g σ x v)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Monitor L i (s.to m) (z₀.to m) (y ∘ m) (g ∘ m) (σ ∘ m) (x ∘ m) (v ∘ m) :=
  ⟨p.first.pull r,p.topic.pull r,p.last.pull r,p.larger.pull r,Understood.pull p.remember r⟩

theorem old [Deep i] (k : Built E i s) :
    Fixed E (component s.ground id y).room i (monitored i s y g x) :=
  Guard.fixed (Guard.along (k.book.original.compose p.first.track.target.obeys.view))
    p.topic.typed

theorem now [Deep i] (k : Built E i s) :
    Usable E i s (component s.ground id v).room (monitored i s y g x) := by
  let b := p.larger.down.view
  let u := p.old k
  refine ⟨?_,?_,?_⟩
  · intro Y L m w r w₀
    exact u.typed r (b.maps r w₀)
  · intro Y L m w w' r w₀ w'₀ e a
    exact u.move r (b.maps r w₀) (b.maps r w'₀) (b.future r w₀ w'₀ e) a
  · intro Y L m w r w₀
    let l := p.pull r
    unfold monitored
    rw [meaningMove]
    exact (Atlas.stages k).reads r l.topic.typed l.topic.code l.first.age
      l.first.has l.first.track.target (b.maps r w₀)

omit [WithTrees] in
theorem next : Stay E i s z₀ v (relayed s v z₀ σ) σ :=
  p.first.before.relay p.last.age p.last.booked (p.first.track.projection.compose p.larger.down)

end Monitor

end

section
/-! Compare the two readings through the synchronised old projection. -/
def sent (i : Nat) (s : Booklet X) (z : Slip X) (d : Field X) (π : Place.Row X) (x : Obj X) :=
  meaning i s.base d.room (raw π (s.view z)) x

theorem Stay.compare [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : Projection E i (component s.ground id y) e τ)
    (x₀ : TermAt E x (localNames i s.base)) (w₀ : Here E e.room w) :
    Has E (sent i s z₀ e (raw τ σ) x) w ↔
      Has E (meaning i s.base e.room (raw τ (raw (via s.origin (component s.ground id y) g) s.route)) x) w := by
  let p := h.before.via.obeys.compose (h.track.projection.compose d)
  let q := h.track.target.obeys.compose d
  have l : Parallel E s.origin.room e.room (raw τ (raw σ (via s.origin (s.atHome z₀) z₀.via))) (raw τ (via s.origin (component s.ground id y) g)) :=
    ⟨fun r t => h.track.sync.forward r (d.view.maps r t),
     fun r t => h.track.sync.backward r (d.view.maps r t)⟩
  let t := k.book.original
  exact parallelMeaning (t.compose p.view) (t.compose q.view)
    (l.aim t p.view.maps q.view.maps) x₀ (.refl E) w₀

theorem Monitor.keep [Deep i] (p : Monitor E i s z₀ y g σ x v) (k : Built E i s) (u : Ground E i e)
    (d : Projection E i (component s.ground id v) e τ) (w₀ : Here E e.room w) :
    Has E (reading e.room τ (monitored i s y g x)) w ↔
      Has E (sent i s z₀ e (raw τ σ) x) w :=
  ((p.remember (.refl E) u d).here w₀).trans
    (p.first.compare k (p.larger.down.compose d) p.topic.typed w₀).symm

end

end LocalFields
end AddressClosure
end Place

end

end

end Annotated.Layered.Mahlo
