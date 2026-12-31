module

public import IIR.Sites.Preservation

@[expose] public section

set_option autoImplicit false

/-! A single small closure in the object syntax registers all fields reached after
replies. Each step uses only the address of the preceding field and the current task
index, avoiding branching over all large fields. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure

structure Office (E : Base X) (i : Nat) (a : Field X)
    (W : Obj X) (d : Field (X × Word)) (l : Obj (X × Word)) : Prop where
  home : Ground E i a
  small : Form E W i
  initial : ∃ w, TermAt E w W ∧ Copy E i a a (component d id w) (graph a.room a.room unitRow) (index l id w)
  read : Ground small.bind i d
  over : Link small.bind i (a.to Prod.fst) d l

def Prescribes (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (W : Obj X) (d : Field (X × Word)) (l : Obj (X × Word)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y}, Arrow L E m →
    TermAt L x (W ∘ m) → TermAt L j (I ∘ m) →
    ∃ y u v t, TermAt L y (W ∘ m) ∧
      Act L i (a.to m) (component d m x) (component d m y) (A ∘ m) (task R m j)
        (index l m x) (index l m y) u v t

variable {a : Field X} {R : Rate X} {W I : Obj X}
  {d : Field (X × Word)} {l : Obj (X × Word)}

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! One small list in the object calculus includes every list obtained by asking
again. Addresses need no uniform length bound. The current address and a new task
index still give a successor address. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a : Field X} {R : Rate X} {W I : Obj X}
  {d : Field (X × Word)} {l : Obj (X × Word)} {y : Twin X} {q : Obj X}

theorem Office.here (s : Office E i a W d l) {x : Obj Y}
    (r : Arrow L E m) (p : TermAt L x (W ∘ m)) :
    Ground L i (component d m x) := s.read.pull (along r s.small p)
theorem Office.view (s : Office E i a W d l) {x : Obj Y}
    (r : Arrow L E m) (p : TermAt L x (W ∘ m)) :
    Link L i (a.to m) (component d m x) (index l m x) := s.over.pull (along r s.small p)

structure Running (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (W : Obj X) (d : Field (X × Word)) (l : Obj (X × Word)) (y : Twin X) (q : Obj X)
    : Prop extends Office E i a W d l where
  indexTy : Form E I i
  objects : Form E A (i+1)
  whole : Ready E i A q
  legal : TermAt (indexTy.wk small.drop).bind y (again W)
  nextStep : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y}, Arrow L E m →
    TermAt L x (W ∘ m) → TermAt L j (I ∘ m) →
    let z := onTwo y m x j
    TermAt L z (W ∘ m) ∧
      ∃ u v t, Act L i (a.to m) (component d m x) (component d m z) (A ∘ m)
        (task R m j) (index l m x) (index l m z) u v t ∧ Includes L i (A ∘ m) t (q ∘ m)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! A point in the common field pairs a current task address with a point of the
corresponding field. On inserting and then reading a point, both coordinates compute
by judgemental β. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a b c d e : Field X} {k : Obj X}

open ObjectTrees
variable {W : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}
namespace Office
def all (i : Nat) (W : Obj X) (d : Field (X × Word)) : Obj X :=
  Parcel.packed i W d.room.pt
def number (i : Nat) (W : Obj X) (d : Field (X × Word)) (m : Y → X) (x : Obj Y) : Obj Y :=
  fst i (W ∘ m) (relabel d.room.pt m) x
def localAt (i : Nat) (W : Obj X) (d : Field (X × Word)) (m : Y → X) (x : Obj Y) : Obj Y :=
  snd i (W ∘ m) (relabel d.room.pt m) x
def locate (d : Field (X × Word)) (o : Obj (X × Word)) (m : Y → X)
    (k v : Obj Y) : Address Y :=
  ⟨component d m k,index o m k,v⟩
def address (i : Nat) (W : Obj X) (d : Field (X × Word)) (o : Obj (X × Word))
    (m : Y → X) (x : Obj Y) :=
  locate d o m (number i W d m x) (localAt i W d m x)
def put (i : Nat) (W : Obj X) (d : Field (X × Word)) (m : Y → X)
    (x v : Obj Y) : Obj Y := link i (W ∘ m) (relabel d.room.pt m) x v

variable {j n x v : Obj Y}
variable (p : Office E i a W d o)
include p
theorem pairing [Layered.Fits i] : Pairing E i (all i W d) W d.room.pt :=
  Parcel.pairing p.small p.read.site.points

theorem chosen (r : Arrow L E m) (h : TermAt L x (W ∘ m))
    (q : Here L (component d m x).room v) :
    Chosen L i (a.to m) (locate d o m x v) := ⟨p.view r h,q⟩

theorem seats [Layered.Fits i] (r : Arrow L E m) (h : TermAt L x (all i W d ∘ m)) :
    Chosen L i (a.to m) (address i W d o m x) := by
  let u := p.pairing.pull r
  exact p.chosen r (u.left h) (u.right h)

theorem received [Layered.Fits i] (r : Arrow L E m) (h : TermAt L x (W ∘ m))
    (q : Here L (component d m x).room v) :
    TermAt L (put i W d m x v) (all i W d ∘ m) ∧
      Birth L i (a.to m) (locate d o m x v) (address i W d o m (put i W d m x v)) := by
  let u := p.pairing.pull r
  let z := u.join h q
  let g := (reflChange r).more p.small h (u.left z) (u.beta₁ h q).rev
  let t := p.read.toInOrder
  exact ⟨z,(p.chosen r h q).revise (p.seats r z)
    ⟨replacer t g,g.atType t.site.points,located t g
      (p.home.site.pull p.small.drop) p.over.term⟩ (u.beta₂ h q)⟩

end Office
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Define advance and stopping in the common field. Projections need not be unique.
Composition keeps previously reached stages available. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

def instant (i : Nat) (W : Obj X) (d : Field (X × Word)) (o : Obj (X × Word)) :
    TestAt X := fun L m x => Able L (address i W d o m x).end
def travel (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word)) (o : Obj (X × Word)) :
    CheckAt X := fun L m x y =>
    Reaches L i (a.to m) (address i W d o m x) (address i W d o m y)
def hall (i : Nat) (W : Obj X) (d : Field (X × Word)) (r s : Obj X) :=
  Terrain.build i (Office.all i W d) r s

structure Hall (E : Base X) (i : Nat) (a : Field X)
    (W : Obj X) (d : Field (X × Word)) (o : Obj (X × Word)) (r s : Obj X)
    : Prop extends Office E i a W d o where
  moving : Binary E i (Office.all i W d) (Office.all i W d) r (travel i a W d o)
  stops : Unary E i (Office.all i W d) s (instant i W d o)

theorem Office.setUp [Layered.Fits i] (p : Office E i a W d o) : ∃ r s, Hall E i a W d o r s := by
  have k := p.pairing.total
  obtain ⟨r,h⟩ := describeTwo (D := travel i a W d o) k k fun e x₀ y₀ =>
    (p.seats e x₀).ask (p.seats e y₀)
  obtain ⟨s,l⟩ := describe (D := instant i W d o) k fun e x₀ =>
    Say.embody ((p.seats e x₀).localSite.bottom (.refl _) (p.seats e x₀).localPt)
  exact ⟨_,_,p,h,l⟩

namespace Hall

variable (p : Hall E i a W d o r s)
include p

theorem fields [Layered.Fits i] : Terrain.Fields E i (Office.all i W d) r s :=
  ⟨p.pairing.total,p.moving.formed,p.stops.formed⟩
theorem coded [Layered.Fits i] : MarkedRoom E i (hall i W d r s) := ⟨_,_,_,p.fields,rfl⟩
theorem site [Layered.Fits i] : Site E i (hall i W d r s) := by
  refine ⟨p.fields.unpack,?_,?_,?_⟩
  · intro Y L m x e h
    exact (p.moving.read e h h).mpr (.stay (p.seats e h))
  · intro Y L m x y z e h k l u v
    exact (p.moving.read e h l).mpr
      (Reaches.next (p.seats e h) (p.seats e k) (p.seats e l)
        ((p.moving.read e h k).mp u) ((p.moving.read e k l).mp v))
  · intro Y L m x y e h k l u
    exact (p.stops.read e k).mpr
      (Reaches.final (p.seats e h) (p.seats e k)
        ((p.moving.read e h k).mp l) ((p.stops.read e h).mp u))
end Hall

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Implement the projection and section of the common field by pointwise object
operations. Use the initial stage and computation for pairs in both directions of the
return to the original field. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

variable {p q : Address X}

theorem Birth.reverse (h : Birth E i a p q) (u : Projection E i q.site p.site unitRow) :
    Reaches E i a q p := by
  let t := h.turn
  have y : Ride E i a q.site p.site q.map p.map unitRow :=
    ⟨t.target,t.source,u,
      ⟨fun j l => t.sync.backward j (u.view.maps j l),fun j l => t.sync.forward j (u.view.maps j l)⟩⟩
  let x := h.before
  let z := t.projection.view.maps (.refl _) h.arrived.localPt
  let e := x.localSite.sameAt (x.localSite.paths z) z x.localPt h.same
  exact ⟨_,y,h.reflect.future (.refl _) z x.localPt ((x.localSite.stay (.refl _) z).byEq e)⟩

theorem Office.returning [Layered.Fits i] (p : Office E i a W d o) {v x : Obj Y}
    (e : Arrow L E m) (h : TermAt L x (W ∘ m)) (q : Here L (component d m x).room v) :
    Reaches L i (a.to m) (address i W d o m (Office.put i W d m x v)) (locate d o m x v) := by
  let u := p.pairing.pull e
  let z := u.join h q
  let g := (ObjectTrees.reflChange e).more p.small h (u.left z) (u.beta₁ h q).rev
  exact (p.received e h q).2.reverse (rephrased p.read.toInOrder g)

def exit (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word)) (o : Obj (X × Word)) : Place.Row X :=
  fun q y => (address i W d o Prod.fst Prod.snd).out (a.to Prod.fst) (q,y)

def enter (i : Nat) (W : Obj X) (d : Field (X × Word)) (w : Obj X) : Place.Row X :=
  fun q y => Office.put i W d Prod.fst (next w) Prod.snd (q,y)

theorem Hall.exitView [Layered.Fits i] (p : Hall E i a W d o r s) :
    View E i i a.room (hall i W d r s) (exit i a W d o) := by
  refine ⟨p.home.site,p.site,fun e x => (p.seats e x).out,?_,?_⟩
  · intro Y L m x y j x₀ y₀ v
    exact Reaches.lower (p.seats j x₀) (p.seats j y₀) ((p.moving.read j x₀ y₀).mp v)
  · intro Y L m x j x₀ v
    let t := p.seats j x₀
    exact (p.stops.read j x₀).mpr (t.given.obeys.view.finish (.refl _) t.localPt v)

theorem Hall.enroll [Layered.Fits i] (p : Hall E i a W d o r s) (w₀ : TermAt E w W)
    (h : Copy E i a a (component d id w) (graph a.room a.room unitRow) (index o id w)) :
    View E i i (hall i W d r s) a.room (enter i W d w) := by
  refine ⟨p.site,p.home.site,?_,?_,?_⟩
  · intro Y L m x j x₀
    exact (p.received j (w₀.pull j) (h.promote.start.maps j x₀)).1
  · intro Y L m x y j x₀ y₀ v
    let t := w₀.pull j
    let l := h.promote.start.maps j x₀
    let u := h.promote.start.maps j y₀
    let b := p.received j t l
    let c := p.received j t u
    exact (p.moving.read j b.1 c.1).mpr <| c.2.extend b.2.arrived <|
      Reaches.next b.2.arrived b.2.before c.2.before (p.returning j t l)
        ⟨_,.unit (p.view j t),h.promote.start.future j x₀ y₀ v⟩
  · intro Y L m x j x₀ v
    let b := p.received j (w₀.pull j) (h.promote.start.maps j x₀)
    exact h.promote.start.finish j x₀ (b.2.back ((p.stops.read j b.1).mp v))

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Represent each stage reached by the construction in the common field, compatibly
with the original coordinates. Every specified cover of the original field remains a
cover in the common field. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

theorem Hall.returns [Layered.Fits i] (p : Hall E i a W d o r s) (w₀ : TermAt E w W)
    (h : Copy E i a a (component d id w) (graph a.room a.room unitRow) (index o id w)) :
    Parallel E a.room a.room (raw (enter i W d w) (exit i a W d o)) unitRow := by
  have m : MapTo E a.room a.room unitRow := fun _ x => x
  let b := p.home.site
  have t : EqualMap E a.room a.room (via a a (graph a.room a.room unitRow)) unitRow := expandGraph b b m
  have k : MapTo E a.room a.room (via a (component d id w) (index o id w)) :=
    fun j y => (p.view (.refl _) w₀).obeys.view.maps j (h.promote.start.maps j y)
  have u : Parallel E a.room a.room (raw (enter i W d w) (exit i a W d o))
      (via a (component d id w) (index o id w)) := by
    constructor
    · intro Y L l x e x₀
      let v := h.promote.start.maps e x₀
      let y := w₀.pull e
      let d₀ := (p.received e y v).2
      exact Reaches.lower d₀.arrived d₀.before (p.returning e y v)
    · intro Y L l x e x₀
      let d₀ := (p.received e (w₀.pull e) (h.promote.start.maps e x₀)).2
      exact Reaches.lower d₀.before d₀.arrived d₀.enter
  have l : EqualMap E a.room a.room (via a (component d id w) (index o id w)) unitRow :=
    fun e y => (h.same e (h.promote.start.maps e y)).rev.thenEq (t e y)
  exact u.follow (eqPass b k m l) b
    (fun e y => p.exitView.maps e ((p.enroll w₀ h).maps e y)) k m

def receivedCases (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) : Cases X :=
  ⟨a.cases.ix,fun q k v => a.cases.hits q k (exit i a W d o q v)⟩

theorem Hall.oldCases [Layered.Fits i] (p : Hall E i a W d o r s) :
    Registry E i (hall i W d r s) (receivedCases i a W d o) :=
  ⟨p.home.quoted.bearing,fun e h k => p.home.quoted.prices e h (p.exitView.maps e k)⟩

theorem Hall.repeats (_p : Hall E i a W d o r s) :
    Carry E (hall i W d r s) a.cases (receivedCases i a W d o) (exit i a W d o) :=
  fun _ h => ⟨_,h,fun _ _ k => k⟩

theorem Office.readExit [Layered.Fits i] (p : Office E i a W d o) {x v : Obj Y}
    (e : Arrow L E m) (h : TermAt L x (W ∘ m)) (q : Here L (component d m x).room v) :
    EqAt L (atW (exit i a W d o ∘ m) (Office.put i W d m x v))
      (atW (via (a.to m) (component d m x) (index o m x)) v) (a.room.pt ∘ m) := by
  let u := p.pairing.pull e
  let z := u.join h q
  let g := (ObjectTrees.reflChange e).more p.small h (u.left z) (u.beta₁ h q).rev
  let k := located p.read.toInOrder g (p.home.site.pull p.small.drop)
    p.over.term (.refl _) (u.right z)
  exact k.rev.thenEq (arrowEq (p.here e h).site.points (p.home.site.points.wk e)
    (p.view e h).term.same ((u.right z).conv (g.atType p.read.site.points).rev) (u.beta₂ h q))

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Use a current stage's own covers one at a time in the common field. Take a new
point inside that stage, put it back into the common field and recover stopping at the
stage. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

namespace Hall
variable {x j : Obj Y} (p : Hall E i a W d o r s)
include p

theorem tryCurrent [Layered.Fits i] (e : Arrow L E m)
    (x₀ : Here L ((hall i W d r s).to m) x)
    (k : TermAt L j (address i W d o m x).site.cases.ix)
    (accept : ∀ {Z : Type} {K : Base Z} {n : Z → Y} {v : Obj Z},
      Arrow K L n →
      Here K ((address i W d o m x).site.room.to n) v →
      Way K ((address i W d o m x).site.room.to n) ((address i W d o m x).loc ∘ n) v →
      Able K (cell ((address i W d o m x).site.cases.hits ∘ n) (j ∘ n) v) →
      let t := Office.put i W d (m ∘ n) (number i W d m x ∘ n) v
      Here K ((hall i W d r s).to (m ∘ n)) t →
      Way K ((hall i W d r s).to (m ∘ n)) (x ∘ n) t →
      Halt K ((hall i W d r s).to (m ∘ n)) t) :
    Halt L ((hall i W d r s).to m) x := by
  let b := p.seats e x₀
  let v := b.given.obeys.dst
  refine (p.stops.read e x₀).mpr (v.dense (.refl _) k b.localPt
    (v.site.dismiss (v.quoted.fits k) b.localPt ?_))
  intro Z K n y h y₀ u z
  let w := ((p.pairing.pull e).left x₀).pull h
  let t := p.received (e.comp h) w y₀
  let j₀ := b.pull h
  let step : Reaches K i (a.to (m ∘ n)) ((address i W d o m x).to n)
      (locate d o (m ∘ n) (number i W d m x ∘ n) y) :=
    ⟨_,.unit j₀.given,u⟩
  let q := accept h y₀ u z t.1
    ((p.moving.read (e.comp h) (x₀.pull h) t.1).mpr (t.2.extend j₀ step))
  exact t.2.back ((p.stops.read (e.comp h) t.1).mp q)

theorem oldDense [Layered.Fits i] : Founded E (hall i W d r s) (receivedCases i a W d o) := by
  intro Y L m j x e k x₀ h
  let t := p.seats e x₀
  obtain ⟨u,z,hits⟩ := t.given.obeys.passage (.refl _) k
  refine p.tryCurrent e x₀ z ?_
  intro Z K n v b v₀ _ h₀ _ y₀ l
  let a₀ := e.comp b
  let w := ((p.pairing.pull e).left x₀).pull b
  let former := p.view a₀ w
  let old := former.obeys.view.maps (.refl _) v₀
  let new := p.exitView.maps a₀ y₀
  let g := p.home.quoted.pull a₀
  let r₀ := (p.home.site.pull a₀).sameAt (g.fits (k.pull b)) old new
    (p.readExit a₀ w v₀).rev
  exact (p.site.pull a₀).refute ((p.oldCases.pull a₀).fits (k.pull b))
    (x₀.pull b) (h.pull b) y₀ l ((hits b v₀ h₀).byEq r₀)

end Hall
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Each task index gives a cover of the common field. Run the task once from any
current address and use the resulting section to recover stopping at that address. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

variable {R : Rate X} {y : Twin X} {q : Obj X} {J K₀ : Obj X}
def challengeAt (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) (y : Twin X) : CheckAt X := fun L m j x =>
  ∃ t, TermAt L t (W ∘ m) ∧
    Seen L i (a.to m) (component d m (onTwo y m t j)) (address i W d o m x).site
      (index o m (onTwo y m t j)) (address i W d o m x).map

def Challenges (E : Base X) (i : Nat) (a : Field X) (W I : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) (y : Twin X) (J : Obj X) :=
  Binary E i I (Office.all i W d) J (challengeAt i a W d o y)

namespace Running
variable (p : Running E i a A I R W d o y q)
include p

theorem challenges [Layered.Fits i] :
    ∃ J, Challenges E i a W I d o y J := by
  apply describeTwo p.indexTy p.pairing.total
  intro Y L m j x e j₀ x₀
  let h := p.small.wk e
  let k := e.comp h.drop
  let t := p.view k (p.nextStep k h.var (j₀.pull h.drop)).1
  exact Say.reply h (askSeen t (p.seats k (x₀.pull h.drop)).given) (Nat.le_refl _)

theorem nextMove [Layered.Fits i] {j x : Obj Y} (e : Arrow L E m)
    (x₀ : Here L ((hall i W d r s).to m) x) (j₀ : TermAt L j (I ∘ m)) :
    ∃ v, Here L ((hall i W d r s).to m) v ∧
    Reaches L i (a.to m) (address i W d o m x) (address i W d o m v) ∧
    challengeAt i a W d o y L m j v ∧
    (Able L (address i W d o m v).end → Able L (address i W d o m x).end) := by
  let z := (p.pairing.pull e).left x₀
  let b := p.seats e x₀
  obtain ⟨w,w₁,_,_,act₀,_⟩ := p.nextStep e z j₀
  let u := act₀.enlarge.back
  let h := u.start.maps (.refl _) b.localPt
  let t := p.received e w h
  let f := p.view e w
  have r₀ : Ride L i (a.to m) (address i W d o m x).site
      (component d m (onTwo y m (number i W d m x) j))
      (address i W d o m x).map (index o m (onTwo y m (number i W d m x) j))
      (via (address i W d o m x).site (component d m (onTwo y m (number i W d m x) j)) w₁) := by
    exact ⟨b.given,f,u.down,eqPass b.given.obeys.src.site
      (fun k v => b.given.obeys.view.maps k (u.down.view.maps k v))
      f.obeys.view.maps (EqualMap.rev act₀.aligned)⟩
  exact ⟨_,t.1,t.2.extend b ⟨_,r₀,u.back.backward (.refl _) b.localPt⟩,
    ⟨_,z,_,t.2.turn⟩,fun k => u.start.finish (.refl _) b.localPt (t.2.back k)⟩

theorem dense [Layered.Fits i] (t : Hall E i a W d o r s) (j : Challenges E i a W I d o y J) :
    Founded E (hall i W d r s) (cases i (hall i W d r s) I J) := by
  intro Y L m k x e j₀ x₀ h
  obtain ⟨v,v₀,l,b,f⟩ := p.nextMove e x₀ j₀
  let g := (recorded t.site p.indexTy j.formed).pull e
  let z := (t.site.pull e).refute (g.fits j₀) x₀ h v₀
    ((t.moving.read e x₀ v₀).mpr l) ((j.read e j₀ v₀).mpr b)
  exact (t.stops.read e x₀).mpr (f ((t.stops.read e v₀).mp z))

end Running
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Before combining covers on a small field, compile each hit function back into the
object syntax. Keep the original index and convert the evidence of a hit only at the
supplied point. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {c d e : Cases X}

abbrev Refines (E : Base X) (M : Room X) (c d : Cases X) := Carry E M c d unitRow
theorem Refines.under (p : Refines E M c d) (r : Arrow L E m) :
    Refines L (M.to m) (c.to m) (d.to m) := Carry.pull p r
theorem Refines.chain (p : Refines E M c d) (q : Refines E M d e) :
    Refines E M c e := Carry.seq p q (show MapTo E M M unitRow from fun _ h => h)

structure Bank (E : Base X) (i : Nat) (M : Room X) (c : Cases X) : Prop where
  site : Site E i M
  recorded : Registry E i M c
  solve : Founded E M c

theorem Bank.pull (p : Bank E i M c) (r : Arrow L E m) :
    Bank L i (M.to m) (c.to m) :=
  ⟨p.site.pull r,p.recorded.pull r,Founded.pull p.solve r⟩

theorem Bank.order (p : Bank E i M c) : InOrder E i ⟨M,c⟩ :=
  ⟨p.site,p.recorded,p.solve⟩

def tickets (c : Cases X) : CheckAt X :=
  fun L m x y => Able L (cell (c.hits ∘ m) x y)

theorem Bank.signed [Layered.Fits i] (p : Bank E i M c) :
    ∃ d, Bank E i M d ∧ MarkedCases E i M d ∧ Refines E M c d := by
  let s := p.site
  let u := p.recorded.bearing
  obtain ⟨f,t⟩ := describeTwo (D:=tickets c) u s.points
    (fun r x₀ y₀ => Say.embody (p.recorded.prices r x₀ y₀))
  let g := AddressClosure.recorded s u t.formed
  refine ⟨_,⟨s,g,?_⟩,⟨_,_,u,t.formed,rfl⟩,?_⟩
  · intro Y L m j x r h k v
    let y := s.pull r
    refine p.solve r h k (y.dismiss ((p.recorded.pull r).fits h) k ?_)
    intro Z K n z e l w h₀
    let b := r.comp e
    exact (s.pull b).refute ((g.pull b).fits (h.pull e)) (k.pull e) (v.pull e) l w
      ((t.read b (h.pull e) l).mpr h₀)
  · intro Y L m x r h
    refine ⟨_,h,?_⟩
    intro Z K n y e a₀
    exact (t.read (r.comp e) (h.pull e) a₀).mp

end AddressClosure
end Place

end Annotated.Layered.Mahlo
