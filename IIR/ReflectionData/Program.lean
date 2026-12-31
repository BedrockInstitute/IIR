module

public import IIR.ReflectionData.Components

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
/-! Allow a later registered request at any later registered state and every actual return map. -/
variable [Book] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
variable {F : Obj X}

theorem Code.process [Deep i] {R : Review X} (k : Port E i O (hold (U i)) B u)
    (b₀ : Port E i O T D v) (c₀ : Port E i O F A w)
    (p : Display E i a T d₀ o) (s₀ : InOrder E i a) (d₁ : Ground E i d)
    (r : due i a F R E id) :
    Code E i O (fun L m W y =>
      ∀ {f}, Link L i (a.to m) (d.to m) f →
      Issued L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W
          (ObjectTrees.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)
          (ObjectTrees.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)
          (ObjectTrees.chain W (O ∘ m) (F ∘ m) (A ∘ m) y) (F ∘ m) (d.to m)
        f (after R m)) := by
  apply Code.via (P := fun L m f W y =>
      Issued L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W
          (ObjectTrees.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)
          (ObjectTrees.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)
          (ObjectTrees.chain W (O ∘ m) (F ∘ m) (A ∘ m) y) (F ∘ m) (d.to m)
        f (after R m)) k.big s₀ d₁
  intro Y L m f η q
  have h : due i (a.to m) (F ∘ m) (after R m) L id := by
    intro Z K n c g ν
    exact r (η.comp ν)
  exact Code.issue (k.pull η) (b₀.pull η) (c₀.pull η)
    (p.pull η) (d₁.pull η) q h

def Service (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W B D A F : Obj X) (R : Rate X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j x f : Obj Y}, Arrow L E m →
    TermAt L j (F ∘ m) → Hull.Has L (F ∘ m) (W ∘ m) (A ∘ m) j →
    TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component d m x) f →
    Issued L i (a.to m) (T ∘ m) (d.to (changed m)) (l ∘ changed m)
      (W ∘ m) (B ∘ m) (D ∘ m) (A ∘ m) (F ∘ m) (component d m x)
      f (task R m j)

def rateAt (R : Rate X) (m : Y → X) : Rate Y := fun K n => R K (m ∘ n)

theorem Code.service [Deep i] (k : Port E i O (hold (U i)) B u)
    (b₀ : Port E i O T D v) (c₀ : Port E i O F A w)
    (p : Display E i a T d₀ o) (s₀ : InOrder E i a)
    (r : Team E i a F F R) :
    Code E i O (fun L m W y =>
      Service L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W
          (ObjectTrees.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)
          (ObjectTrees.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)
          (ObjectTrees.chain W (O ∘ m) (F ∘ m) (A ∘ m) y) (F ∘ m)
        (rateAt R m)) := by
  let h := c₀.target
  let t := b₀.target.wk h.drop
  let η := h.drop.comp t.drop
  let j := h.var.pull t.drop
  let g := Code.process (k.pull η) (b₀.pull η) (c₀.pull η) (p.pull η) (s₀.pull η)
    (p.atSite η t.var) (r η j)
  refine (Code.prev c₀ (Code.prev (b₀.pull h.drop) g)).deduce ?_
  intro Y L m W y _ _ u₀ Z K n j x f z j₀ j₁ x₀ x₁ v₀
  exact u₀ z j₀ j₁ x₀ x₁ v₀

end LocalFields
end AddressClosure
end Place

end

section
/-! Jointly close the four projections under initial choices, name formation and issued replies. -/
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
variable {F : Obj X}

structure RegisterList (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W B A C D F : Obj X) (R : Rate X) : Prop where
  home : Ground E i a
  display : Display E i a T d l
  ages : TermAt E D (line W T)
  names : Album E i W B A C F
  start : Stored E i a T d l W D a (graph a.room a.room unitRow)
  serve : Service E i a T d l W B D A (Name i F) R

omit [WithTrees] [WithComputation] in
theorem RegisterList.pull (h : RegisterList E i a T d₀ o W B A C D F R) (r : Arrow L E m) :
    RegisterList L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
      (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (D ∘ m) (F ∘ m) (rateAt R m) :=
  ⟨h.home.pull r,h.display.pull r,h.ages.pull r,h.names.pull r,h.start.pull r,
    fun s => h.serve (r.comp s)⟩

theorem Slots.roster [Deep i] (p : Slots E i O F T B A C D) (k : Display E i a T d₀ o)
    (s₀ : Ground E i a) (r : Team E i a (Name i F) (Name i F) R) :
    Code E i O (fun L m W y =>
      RegisterList L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W
          (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)
          (Canopy.chain W (O ∘ m) (Name i (F ∘ m)) (A ∘ m) y)
          (Canopy.chain W (O ∘ m) (F ∘ m) (C ∘ m) y)
          (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)
        (F ∘ m) (rateAt R m)) := by
  obtain ⟨_,a₀⟩ := p.branch
  obtain ⟨_,j⟩ := p.title
  obtain ⟨_,l⟩ := p.whenAt
  let g := Code.service a₀ l j k s₀.toInOrder r
  let h := Code.adopt l k s₀ (.unit s₀.toInOrder)
  refine (Code.both p.output p.album (Code.both p.output h g)).deduce ?_
  intro Y L m W v u S g₀
  obtain ⟨b,c,d⟩ := g₀ (.refl _)
  exact ⟨s₀.pull u,k.pull u,((l.pull u).projected S).readout,b,c,d⟩

end LocalFields
end AddressClosure
end Place

end

section
/-! Store a common refinement, with evidence of density supplied only when the branch is used. -/
variable [Book] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ c : Cases X} {I₀ : Obj X}

def Enclosed (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W D : Obj X) (M : Room X) (c₁ c₂ c₃ : Cases X) :=
  Founded E M c₁ → Founded E M c₂ → Founded E M c₃ →
    ∃ c, Ground E i ⟨M,c⟩ ∧ Refines E M c₁ c ∧ Refines E M c₂ c ∧ Refines E M c₃ c ∧
      ∀ {f}, Link E i a ⟨M,c⟩ f → Stored E i a T d l W D ⟨M,c⟩ f

theorem Code.enclose [Deep i] (p : Port E i O T D f)
    (h : Display E i a T d₀ o) (a₀ : InOrder E i a)
    (q : MarkedRoom E i M) (s : Site E i M) (u : Registry E i M c₁)
    (v : Registry E i M c₂) (w : Registry E i M c₃) :
    Code E i O (fun L m W y =>
      Enclosed L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m) W
        (ObjectTrees.chain W (O ∘ m) (T ∘ m) (D ∘ m) y) (M.to m) (c₁.to m) (c₂.to m) (c₃.to m)) := by
  let b := (askCover s u).pair ((askCover s v).pair (askCover s w))
  let j : Postcondition X := fun L m W y =>
    ∃ c, Ground L i ⟨M.to m,c⟩ ∧ Refines L (M.to m) (c₁.to m) c ∧
      Refines L (M.to m) (c₂.to m) c ∧ Refines L (M.to m) (c₃.to m) c ∧
      ∀ {t}, Link L i (a.to m) ⟨M.to m,c⟩ t →
        Stored L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
          W (ObjectTrees.chain W (O ∘ m) (T ∘ m) (D ∘ m) y) ⟨M.to m,c⟩ t
  have z : Code E i O (fun L m W y =>
      (AddressClosure.law M c₁ L m ∧ AddressClosure.law M c₂ L m ∧ AddressClosure.law M c₃ L m) → j L m W y) := by
    apply Code.onDemand (P := j) p.big b
    intro Y L m r h₀
    let b₀ := s.pull r
    obtain ⟨c,t,y,k₀,k₁,k₂⟩ := Bank.three ⟨b₀,u.pull r,h₀.1⟩
      ⟨b₀,v.pull r,h₀.2.1⟩ ⟨b₀,w.pull r,h₀.2.2⟩
    have g : Ground L i ⟨M.to m,c⟩ := ⟨t.order,q.pull r,y⟩
    let k : Request Y := fun K n f W z =>
      Stored K i (a.to (m ∘ n)) (T ∘ m ∘ n) (d₀.to (changed (m ∘ n))) (o ∘ changed (m ∘ n))
        W (ObjectTrees.chain W (O ∘ m ∘ n) (T ∘ m ∘ n) (D ∘ m ∘ n) z) ⟨M.to (m ∘ n),c.to n⟩ f
    have u₀ := Code.via (P := k) (p.big.wk r) (a₀.pull r) g (fun d l =>
      Code.adopt (p.pull (r.comp d)) (h.pull (r.comp d)) (g.pull d) l)
    refine u₀.deduce ?_
    intro Z K n W z e _ u
    exact ⟨_,g.pull e,Refines.under k₀ e,Refines.under k₁ e,Refines.under k₂ e,
      fun l => u (.refl _) l⟩
  exact z.deduce fun _ _ u₀ b₀ b₁ b₂ => u₀ (.refl _) ⟨b₀,b₁,b₂⟩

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
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

section
/-! The diagram of typed stages has a movement predicate and a stopping predicate before a run is supplied. -/
structure Circuit (E : Base X) (i : Nat) (a : Field X)
    (V : Obj X) (b : Field (X × Term)) (k : Family X) : Prop where
  home : Ground E i a
  small : Form E V i
  read : Ground small.bind i b
  over : Link small.bind i (a.to Prod.fst) b k

namespace Circuit
variable (c : Circuit E i a V d₀ o)
include c

theorem pull (r : Arrow L E m) :
    Circuit L i (a.to m) (V ∘ m) (d₀.to (changed m)) (o ∘ changed m) :=
  ⟨c.home.pull r,c.small.wk r,c.read.pull (r.pair c.small),c.over.pull (r.pair c.small)⟩

theorem pairing [Layered.Fits i] : ObjectTrees.Pairing E i (Office.all i V d₀) V d₀.room.pt :=
  Parcel.pairing c.small c.read.site.points

theorem seats [Layered.Fits i] {x : Obj Y} (r : Arrow L E m) (t : TermAt L x (Office.all i V d₀ ∘ m)) :
    Chosen L i (a.to m) (address i V d₀ o m x) :=
  let u := c.pairing.pull r
  ⟨c.over.pull (along r c.small (u.left t)),u.right t⟩

end Circuit

structure Route (E : Base X) (i : Nat) (a : Field X)
    (V : Obj X) (b : Field (X × Term)) (k : Family X) (r s : Obj X) : Prop
    extends Circuit E i a V b k where
  moving : Binary E i (Office.all i V b) (Office.all i V b) r (travel i a V b k)
  stops : Unary E i (Office.all i V b) s (instant i V b k)

theorem Circuit.route [Layered.Fits i] (c : Circuit E i a V d₀ o) :
    ∃ r s, Route E i a V d₀ o r s := by
  let k := c.pairing.total
  obtain ⟨r,h⟩ := describeTwo (D := travel i a V d₀ o) k k fun e x₀ y₀ =>
    (c.seats e x₀).ask (c.seats e y₀)
  obtain ⟨s,l⟩ := describe (D := instant i V d₀ o) k fun e x₀ =>
    Say.embody ((c.seats e x₀).localSite.bottom (.refl _) (c.seats e x₀).localPt)
  exact ⟨_,_,c,h,l⟩

namespace Route
variable (c : Route E i a V d₀ o r₀ s₀)
include c
theorem pull (r : Arrow L E m) :
    Route L i (a.to m) (V ∘ m) (d₀.to (changed m)) (o ∘ changed m) (r₀ ∘ m) (s₀ ∘ m) :=
  ⟨c.toCircuit.pull r,⟨c.moving.formed.pull r,fun l => c.moving.read (r.comp l)⟩,
    ⟨c.stops.formed.pull r,fun l => c.stops.read (r.comp l)⟩⟩

theorem useHall (h : Office E i a V d₀ o) : Hall E i a V d₀ o r₀ s₀ :=
  ⟨h,c.moving,c.stops⟩

theorem fields [Layered.Fits i] : Terrain.Fields E i (Office.all i V d₀) r₀ s₀ :=
  ⟨c.pairing.total,c.moving.formed,c.stops.formed⟩

theorem site [Layered.Fits i] : Site E i (hall i V d₀ r₀ s₀) := by
  refine ⟨c.fields.unpack,?_,?_,?_⟩
  · intro Y L m x e h
    exact (c.moving.read e h h).mpr (.stay (c.seats e h))
  · intro Y L m x y z e h k l u v
    exact (c.moving.read e h l).mpr
      (Reaches.next (c.seats e h) (c.seats e k) (c.seats e l)
        ((c.moving.read e h k).mp u) ((c.moving.read e k l).mp v))
  · intro Y L m x y e h k l u
    exact (c.stops.read e k).mpr
      (Reaches.final (c.seats e h) (c.seats e k)
        ((c.moving.read e h k).mp l) ((c.stops.read e h).mp u))

theorem old [Layered.Fits i] : Registry E i (hall i V d₀ r₀ s₀) (receivedCases i a V d₀ o) :=
  ⟨c.home.quoted.bearing,fun e h k =>
    c.home.quoted.prices e h ((c.seats e k).given.obeys.view.maps (.refl _) (c.seats e k).localPt)⟩

end Route

end

section
/-! Record cases at one selected position. A later office supplies the initial state. -/
theorem indexedRegistry [Layered.Fits i] {c : Cases (X × Term)}
    (h : Form E A i) (p : Registry h.bind i (M.to Prod.fst) c) :
    Registry E i M (blocks i A c) := by
  let k := Parcel.pairing h p.bearing
  refine ⟨k.total,?_⟩
  intro Y L m z x r z₀ x₀
  let a := k.pull r
  exact p.prices (along r h (a.left z₀)) (a.right z₀) x₀

structure Entry (E : Base X) (i : Nat) (a : Field X)
    (V : Obj X) (b : Field (X × Term)) (k : Family X) (r s : Obj X)
    (p : Address X) (f g : Obj X) : Prop extends Route E i a V b k r s where
  held : Chosen E i a p
  condition : Unary E i (Office.all i V b) f (closedTo i a V b k p)
  hit : Binary E i p.site.cases.ix (Office.all i V b) g (issue i a V b k p)

namespace Entry
variable {addr : Address X}
variable (u₀ : Entry E i a V d₀ o r₀ s₀ addr f g)
include u₀

theorem pull (r : Arrow L E m) :
    Entry L i (a.to m) (V ∘ m) (d₀.to (changed m)) (o ∘ changed m)
      (r₀ ∘ m) (s₀ ∘ m) (addr.to m) (f ∘ m) (g ∘ m) :=
  ⟨u₀.toRoute.pull r,u₀.held.pull r,
    ⟨u₀.condition.formed.pull r,fun e => u₀.condition.read (r.comp e)⟩,
    ⟨u₀.hit.formed.pull r,fun e => u₀.hit.read (r.comp e)⟩⟩

theorem useAt (q₀ : Office E i a V d₀ o) : Locate E i a V d₀ o r₀ s₀ addr f g :=
  ⟨u₀.useHall q₀,u₀.held,u₀.condition,u₀.hit⟩

theorem typed [Deep i] :
    Registry E i (hall i V d₀ r₀ s₀) (spot i (hall i V d₀ r₀ s₀) addr f g) := by
  let h := recorded u₀.site u₀.held.given.obeys.dst.quoted.bearing u₀.hit.formed
  have b : Fits E (hall i V d₀ r₀ s₀) i (unary i (hall i V d₀ r₀ s₀) f) :=
    fun _ _ _ _ e y => mapType (u₀.site.points.wk e) (u₀.condition.formed.pull e) y
  exact ⟨h.bearing,fun e k v => coprodWell (h.prices e k v)
    ((u₀.site.fitsNo b e v).level (Nat.max_self _))⟩

end Entry

theorem Route.get [Layered.Fits i] (u : Route E i a V d₀ o r₀ s₀) {p : Address X} (h : Chosen E i a p) :
    ∃ f g, Entry E i a V d₀ o r₀ s₀ p f g := by
  let t := u.pairing.total
  obtain ⟨_,v⟩ := describe (D:=closedTo i a V d₀ o p) t fun e y =>
    (h.pull e).ask (u.seats e y)
  obtain ⟨_,w⟩ := describeTwo (D:=issue i a V d₀ o p)
    h.given.obeys.dst.quoted.bearing t fun e x y => (h.pull e).present x (u.seats e y)
  exact ⟨_,_,u,h,v,w⟩

end

section
/-! Uniform coverage at all actual stages and positions, preserved under later instantiation. -/
structure Planning (E : Base X) (i : Nat) (a : Field X)
    (V : Obj X) (b : Field (X × Term)) (k : Family X) (r s : Obj X) (c : Cases X) : Prop where
  registry : Registry E i (hall i V b r s) c
  active : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
    Office L i (a.to m) (V ∘ m) (mapStage b m) (relabel k m) →
      Bank L i ((hall i V b r s).to m) (c.to m) ∧
      Focused L i (a.to m) (V ∘ m) (mapStage b m) (relabel k m)
        (r ∘ m) (s ∘ m) (c.to m)

theorem includedSpot [Layered.Fits i] {c : Cases ((X × Term) × Term)} (u : Hall E i a V d₀ o r₀ s₀)
    (k : Bank u.read.site.points.bind i
      ((hall i V d₀ r₀ s₀).to (Prod.fst ∘ Prod.fst)) c)
    (p : AtPoint u.read.site.points.bind i (a.to (Prod.fst ∘ Prod.fst))
      (again V) (mapStage d₀ (Prod.fst ∘ Prod.fst)) (relabel o (Prod.fst ∘ Prod.fst))
      (again r₀) (again s₀) (locate d₀ o (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) Prod.snd) c) :
    Bank E i (hall i V d₀ r₀ s₀) (blocks i V (blocks i d₀.room.pt c)) ∧
    Focused E i a V d₀ o r₀ s₀ (blocks i V (blocks i d₀.room.pt c)) := by
  let j := u.small
  let l := u.read.site.points
  let v := Bank.byIndex l (u.site.pull j.drop) k
  refine ⟨Bank.byIndex j u.site v,?_⟩
  intro Y L m w x e w₀ x₀
  let e₁ := along e j w₀
  let e₂ := along e₁ l x₀
  intro Z K n t b₀ l₀
  exact AtPoint.refine (AtPoint.pull p e₂)
    (Refines.chain (Bank.pick (M:=(hall i V d₀ r₀ s₀).to Prod.fst) l k e₁ x₀)
      (Bank.pick j v e w₀)) b₀ l₀

theorem Route.prepare [Deep i] (u : Route E i a V d₀ o r₀ s₀) :
    ∃ c, Planning E i a V d₀ o r₀ s₀ c := by
  let j := u.small
  let k := u.read.site.points
  let l := j.drop.comp k.drop
  have b : Chosen k.bind i (a.to (Prod.fst ∘ Prod.fst))
      (locate d₀ o (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) Prod.snd) :=
    ⟨u.over.pull k.drop,k.var⟩
  obtain ⟨_,_,h⟩ := (u.pull l).get b
  let t := indexedRegistry k (M := (hall i V d₀ r₀ s₀).to Prod.fst) h.typed
  refine ⟨_,indexedRegistry j t,?_⟩
  intro Y L m e c
  let w := (u.pull e).useHall c
  let g := ((e.pair j).pair k)
  let h₀ := (h.pull g).useAt (c.pull (c.small.drop.comp c.read.site.points.drop))
  exact includedSpot w h₀.bank h₀.useAt

end

section
/-! Activate previously chosen candidate covers with an actual run. -/
variable {p : Family X} {b : Field (X × Term)} {h l : Obj X}

def Preserved (E : Base X) (i : Nat) (a : Field X) (T : Obj X) (b : Field (X × Term))
    (p : Family X) (W D : Obj X) (d : Field X) (V I : Obj X) (d₀ : Field (X × Term))
    (o : Family X) (s : Twin X) :=
  ∀ {A : Obj X} {R : Rate X} {q : Obj X}, Running E i d A I R V d₀ o s q →
    ∃ r k c J w, Schedule E i d A I R V d₀ o s q r k c J w ∧
      ∀ {f}, Link E i a (endOf i V d₀ r k c) f →
        Stored E i a T b p W D (endOf i V d₀ r k c) f

theorem assembled [Layered.Fits i] {J : Obj X}
    (v : Running E i d A I R V d₀ o s q)
    (u : Route E i d V d₀ o r₀ s₀)
    (j : Challenges E i d V I d₀ o s J)
    (p₀ : Bank E i (hall i V d₀ r₀ s₀) c₃)
    (p₁ : Focused E i d V d₀ o r₀ s₀ c₃)
    (b₀ : Enclosed E i a T b p W D (hall i V d₀ r₀ s₀)
      (receivedCases i d V d₀ o) (cases i (hall i V d₀ r₀ s₀) I J) c₃) :
    ∃ r k c J w, Schedule E i d A I R V d₀ o s q r k c J w ∧
      ∀ {f}, Link E i a (endOf i V d₀ r k c) f →
        Stored E i a T b p W D (endOf i V d₀ r k c) f := by
  let t := u.useHall v.toOffice
  obtain ⟨c,k,r,z,h₀,m⟩ := b₀ t.oldDense (v.dense t j) p₀.solve
  let m₀ : MapTo E (hall i V d₀ r₀ s₀) (hall i V d₀ r₀ s₀) unitRow :=
    fun _ x => x
  have u₀ : Projection E i d (endOf i V d₀ r₀ s₀ c) (exit i d V d₀ o) :=
    ⟨v.home.toInOrder,k.toInOrder,t.exitView,Carry.seq t.repeats r m₀⟩
  obtain ⟨w,w₀,h'⟩ := v.initial
  exact ⟨_,_,_,_,_,⟨v,t,k,⟨u₀,t.enroll w₀ h',t.returns w₀ h'⟩,j,z,Focused.refine p₁ h₀⟩,m⟩

theorem Circuit.askJobs [Layered.Fits i] (c : Circuit E i d V d₀ o) (h : Form E I i)
    (y : TermAt (h.wk c.small.drop).bind s (again V)) :
    ∃ J, Challenges E i d V I d₀ o s J := by
  apply describeTwo h c.pairing.total
  intro Y L m j x e j₀ x₀
  let v := c.small.wk e
  let k := e.comp v.drop
  let b := along k c.small v.var
  let d' := along b (h.wk c.small.drop) (j₀.pull v.drop)
  let t := c.over.pull (along k c.small (y.pull d'))
  exact Say.reply v (askSeen t (c.seats k (x₀.pull v.drop)).given) (Nat.le_refl _)

end

end LocalFields
end AddressClosure
end Place

end

section
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}
variable {p : Family X} {b : Field (X × Term)}

section
/-! Reserve the terminal field in the common signature, before receiving equality and payment evidence for a run. -/
def planned (i : Nat) (a : Field X) (T : Obj X) (b : Field (X × Term)) (p : Family X)
    (O D : Obj X) (d : Field X) (I : Obj X) (d₀ : Field (X × Term)) (o : Family X) :
    Postcondition X :=
  fun L m W v =>
    Preserved L i (a.to m) (T ∘ m) (b.to (changed m)) (p ∘ changed m)
      W (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) v) (d.to m) (Trails.list i (I ∘ m)) (I ∘ m)
      (d₀.to (changed m)) (o ∘ changed m) (consTrail i (I ∘ m))

omit [Recipes] [WithTrees] in
theorem Code.reserve [Deep i] (t : Port E i O T D f) (h : Display E i a T b p)
    (a₀ : InOrder E i a) (k : Form E I i)
    (c : Circuit E i d (Trails.list i I) d₀ o) :
    Code E i O (planned i a T b p O D d I d₀ o) := by
  obtain ⟨r,s,v⟩ := c.route
  obtain ⟨J,j⟩ := c.askJobs k (consTrailAt k)
  obtain ⟨u,g⟩ := v.prepare
  let l := Code.enclose t h a₀ ⟨_,_,_,v.fields,rfl⟩ v.site v.old
    (recorded v.site k j.formed) g.registry
  refine l.deduce ?_
  intro Y L m W y e _ H A R q x
  obtain ⟨g₀,g₁⟩ := g.active e x.toOffice
  let t := j.formed.pull e
  have j₀ : Challenges L i (d.to m) (Trails.list i (I ∘ m)) (I ∘ m) (mapStage d₀ m)
      (relabel o m) (consTrail i (I ∘ m)) (J ∘ m) :=
    ⟨t,fun y => j.read (e.comp y)⟩
  exact assembled x (v.pull e) j₀ g₀ g₁ (H (.refl _))

end

section
/-! Express the return maps as a small dependent function. Check it in the context of its actual argument. -/
def layouts (V : Obj X) (d : Field X) (c : Field (X × Term)) :=
  prod V (line c.room.pt (next d.room.pt))
def consulted (V : Obj X) (d : Field X) (c : Field (X × Term)) (f : Obj X) : Family X :=
  act (next V) (line c.room.pt (next d.room.pt) ∘ fun z => (z.1.1,z.2)) (next f) Prod.snd

omit [Recipes] [WithTrees] [WithComputation] in
theorem layoutsForm (k : Form E V i) (s : Ground E i d) (t : Ground k.bind i d₀) :
    Form E (layouts V d d₀) i :=
  (makePi k ((funSpace t.site.points (s.site.points.wk k.drop)).level (Nat.max_self i))).level
    (Nat.max_self _)

omit [Recipes] [WithTrees] [WithComputation] in
theorem layoutHere (k : Form E V i) (s : Ground E i d) (t : Ground k.bind i d₀)
    (f₀ : TermAt E f (layouts V d d₀)) :
    TermAt k.bind (consulted V d d₀ f) (line d₀.room.pt (next d.room.pt)) :=
  let h := (funSpace t.site.points (s.site.points.wk k.drop)).level (Nat.max_self i)
  applyTerm (k.wk k.drop) (h.wk (k.drop.pair k)) (f₀.pull k.drop) k.var

omit [Recipes] [WithTrees] [WithComputation] in
theorem layoutAsk [Layered.Fits i] (k : Form E V i) (s : Ground E i d) (t : Ground k.bind i d₀)
    (f₀ : TermAt E f (layouts V d d₀)) :
    Say E i (Question.each V (canLink i (d.to Prod.fst) d₀ (consulted V d d₀ f))) :=
  Say.each k (inspectLink (s.toInOrder.pull k.drop) ⟨t.name,t.legends⟩
    (layoutHere k s t f₀)) (Nat.le_refl _)

omit [Recipes] [WithTrees] in
theorem Code.filled [Deep i] (t : Port E i O T D f) (h : Display E i a T b p)
    (a₀ : InOrder E i a) (k : Form E I i) (s₁ : Ground E i d)
    (e₀ : Ground (Trails.listAt k).bind i d₀)
    (g₀ : TermAt E g (layouts (Trails.list i I) d d₀)) :
    Code E i O (planned i a T b p O D d I d₀ (consulted (Trails.list i I) d d₀ g)) := by
  let l := Trails.listAt k
  let z := layoutAsk l s₁ e₀ g₀
  let P : Postcondition X := planned i a T b p O D d I d₀ (consulted (Trails.list i I) d d₀ g)
  have u : Code E i O (fun L m W v =>
      Question.each (Trails.list i I) (canLink i (d.to Prod.fst) d₀ (consulted (Trails.list i I) d d₀ g)) L m →
        P L m W v) := by
    apply Code.onDemand (P := P) t.big z
    intro Y L m r ψ
    let w := l.wk r
    let c := Circuit.mk (s₁.pull r) w (e₀.pull (r.pair l)) (ψ w.drop w.var).2
    exact Code.reserve (t.pull r) (h.pull r) (a₀.pull r) (k.wk r) c
  refine u.deduce ?_
  intro Y L m W y r _ v A R q b₀
  have z₀ : Question.each (Trails.list i I) (canLink i (d.to Prod.fst) d₀ (consulted (Trails.list i I) d d₀ g)) L m :=
    fun _ _ _ _ j x => ⟨b₀.read.pull (along j b₀.small x),b₀.view j x⟩
  exact v (.refl _) z₀ b₀

end

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo
