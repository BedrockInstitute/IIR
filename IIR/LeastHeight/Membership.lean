module

public import IIR.LeastHeight.Labels
public import IIR.TreeComparison.Extensionality

@[expose] public section

set_option autoImplicit false

/-! Ordinary W with boolean masks at level zero.
The shared proofs take the actual level of the tree. Keep the public
signatures here for clients that use the original universe convention. -/
set_option maxRecDepth 4600
set_option maxHeartbeats 720000
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Annotated.Write hiding U
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X} {i j l : Nat}
  {C T x y z I a w : Obj X} {M : Room X} {D G H : Grid X} {s : Ops X}
  {P Q : Mahlo.Place.Row X}

export Unified.Width.SameLevel (Strip Typed get pack samples samplesAt)
namespace Typed
export Unified.Width.SameLevel.Typed (pull packAt computes)
end Typed

def widthDisplay (i : Nat) (C : Obj X) : Unified.Width.Widths X :=
  fun q => ⟨Marks i C q,fun a => Slots i C (fun _ => a) q⟩

def operations (s : Ops X) : Unified.Width.Ops X :=
  ⟨s.light,s.opposite,s.joint,s.total⟩

private theorem language [WithComputation] [Low i] (h : Syntax E i C T s) :
    Unified.Width.Syntax E i (widthDisplay i C) T (operations s) :=
  ⟨⟨marksAt h.content,fun r a => slotsAt (h.content.wk r) a⟩,
    h.syntaxTy,h.deny,h.meet,h.each⟩

private theorem interpretation [WithComputation] [Low i] (h : Logic E i C T s M D) :
    Unified.Width.Logic E i (widthDisplay i C) T (operations s) M D :=
  ⟨language h.syntaxAt,h.site,h.fixed,h.deny,h.meet,h.each⟩

abbrev Express (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X) :=
  Unified.Width.SameLevel.Express E i T M D
abbrev Rows (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X) :=
  Unified.Width.SameLevel.Rows E i T M D

section
variable (h : Logic E i C T s M D)
include h

theorem guardEq (e : EqAt E x y T) (w₀ : Here E M w) :
    Has E (Mahlo.Place.right D x) w ↔ Has E (Mahlo.Place.right D y) w :=
  let u := h.syntaxAt.syntaxTy
  let q := sameFill u ((h.fixed u.drop u.var).typed.use (w₀.pull u.drop)) e.first e.second e
  ⟨fun p => p.byEq q,fun p => p.byEq q.rev⟩

theorem Express.atom (x₀ : TermAt E x T) : Express E i T M D x (Mahlo.Place.right D x) :=
  ⟨x₀,h.fixed (.refl _) x₀,fun _ _ => Iff.rfl⟩
end

variable {U V : Strip X}
def universal (i : Nat) (C T : Obj X) (s : Ops X) (I : Obj X) (U : Strip X) :=
  Unified.Width.SameLevel.universal i (widthDisplay i C) T (operations s) I U

theorem allRead [WithComputation] [Low i] (h : Logic E i C T s M D) (k : TermAt E I (Marks i C)) (p : Rows E i T M D (Slots i C I) U G) :
    Express E i T M D (universal i C T s I U) (gather (Slots i C I) G) :=
  Unified.Width.SameLevel.allRead (interpretation h) k p

variable [r : Recipes]
local instance : Unified.Kit := Unified.native r

def signs (i : Nat) (C T y : Obj X) :=
  Unified.Width.SameLevel.signs i (widthDisplay i C) T y
def equal (i : Nat) (C T : Obj X) (s : Ops X) (x y : Obj X) :=
  Unified.Width.SameLevel.equal i (widthDisplay i C) T (operations s) x y
def related (i : Nat) (C T : Obj X) (s : Ops X) (x y : Obj X) : Strip X :=
  Unified.Width.SameLevel.related i (widthDisplay i C) T (operations s) x y
def member (i : Nat) (C T : Obj X) (s : Ops X) (x y : Obj X) :=
  Unified.Width.SameLevel.member i (widthDisplay i C) T (operations s) x y
def similar (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :=
  Unified.Width.SameLevel.similar i (widthDisplay i C) T (operations s) D x y
def belongs (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :=
  Unified.Width.SameLevel.belongs i (widthDisplay i C) T (operations s) D x y
def lights (i : Nat) (C T : Obj X) (D : Grid X) (x : Obj X) :=
  Unified.Width.SameLevel.lights i (widthDisplay i C) T D x
def pairs (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :
    Mahlo.Place.Matrix X :=
  Unified.Width.SameLevel.pairs i (widthDisplay i C) T (operations s) D x y
def neighbors (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :
    Grid X :=
  Unified.Width.SameLevel.neighbors i (widthDisplay i C) T (operations s) D x y
def lit (i : Nat) (C T : Obj X) (D : Grid X) (x a : Obj X) :=
  Unified.Width.SameLevel.lit i (widthDisplay i C) T D x a

def Earlier (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (x : Obj X) (H : Grid X) :=
  Unified.Width.SameLevel.Earlier E i (widthDisplay i C) T M x H
theorem Earlier.pull (p : Earlier E i C T M x H) (r : Arrow L E m) :
    Earlier L i (C ∘ m) (T ∘ m) (M.to m) (x ∘ m) (H ∘ m) :=
  Unified.Width.SameLevel.Earlier.pull p r

abbrev SubsetAt (E : Base X) (i : Nat) (C T : Obj X) (s : Ops X) (M : Room X)
    (D : Grid X) (x y w : Obj X) :=
  Unified.Width.SameLevel.SubsetAt E i (widthDisplay i C) T (operations s) M D x y w

variable [WithTrees] [WithComputation] [Low i]

theorem equalAt (h : Syntax E i C T s) (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) :
    TermAt E (equal i C T s x y) T :=
  Unified.Width.SameLevel.equalAt (language h) p q

theorem memberAt (h : Syntax E i C T s) (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) :
    TermAt E (member i C T s x y) T :=
  Unified.Width.SameLevel.memberAt (language h) p q

theorem openMotive [Deep j] (h : Logic E i C T s M D)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
      TermAt L y (Tree i (C ∘ m) (T ∘ m)) →
      Mahlo.Place.Fits L (M.to m) j (Mahlo.Place.right (H ∘ m) y))
    (x₀ : TermAt E x (Tree i C T)) (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (Tree i (C ∘ m) (T ∘ m)) → Here L (M.to m) v →
      Earlier L i (C ∘ m) (T ∘ m) (M.to m) y (H ∘ m) →
      Has L (Mahlo.Place.right (H ∘ m) y) v) : Has E (Mahlo.Place.right H x) w :=
  letI := Unified.deepOutput j
  Unified.Width.SameLevel.openMotive (interpretation h) p x₀ w₀ step

variable (h : Logic E i C T s M D)
include h
variable (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T))
include p

theorem lightsAt :
    Rows E i T M D (items i C T x) (signs i C T x) (lights i C T D x) :=
  Unified.Width.SameLevel.lightsAt (interpretation h) p

theorem reflexive (w₀ : Here E M w) : Has E (similar i C T s D x x) w :=
  Unified.Width.SameLevel.reflexive (interpretation h) p w₀

theorem registered (w₀ : Here E M w) (a₀ : TermAt E a (items i C T x))
    (g₀ : Has E (lit i C T D x a) w) :
    Has E (belongs i C T s D (child i C T x a) x) w :=
  Unified.Width.SameLevel.registered (interpretation h) p w₀ a₀ g₀

include q

theorem table : Table E M i i (items i C T x) (items i C T y)
    (lights i C T D x) (lights i C T D y) (pairs i C T s D x y) :=
  Unified.Width.SameLevel.table (interpretation h) p q

theorem matchesAt (w₀ : Here E M w) :
    Has E (similar i C T s D x y) w ↔
    Has E (compareAt i M (items i C T x) (items i C T y)
      (lights i C T D x) (lights i C T D y) (pairs i C T s D x y)) w :=
  Unified.Width.SameLevel.matchesAt (interpretation h) p q w₀

theorem neighborsAt :
    Rows E i T M D (items i C T y) (related i C T s x y) (neighbors i C T s D x y) :=
  Unified.Width.SameLevel.neighborsAt (interpretation h) p q

theorem contains (w₀ : Here E M w) :
    Has E (belongs i C T s D x y) w ↔ Has E (someAt M (items i C T y)
      (guardPair i (lights i C T D y) (neighbors i C T s D x y))) w :=
  Unified.Width.SameLevel.contains (interpretation h) p q w₀

theorem similarAt : Fixed E M i (similar i C T s D x y) :=
  Unified.Width.SameLevel.similarAt (interpretation h) p q

theorem belongsAt : Fixed E M i (belongs i C T s D x y) :=
  Unified.Width.SameLevel.belongsAt (interpretation h) p q

theorem put (w₀ : Here E M w) (a₀ : TermAt E a (items i C T y))
    (g₀ : Has E (lit i C T D y a) w)
    (e : Has E (similar i C T s D x (child i C T y a)) w) :
    Has E (belongs i C T s D x y) w :=
  Unified.Width.SameLevel.put (interpretation h) p q w₀ a₀ g₀ e

theorem useAt (w₀ : Here E M w) (z : Fixed E M l Q)
    (u : Has E (belongs i C T s D x y) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (items i C T y ∘ m) →
      Has L (lit i (C ∘ m) (T ∘ m) (D ∘ m) (y ∘ m) a) v →
      Has L (similar i (C ∘ m) (T ∘ m) (s.to m) (D ∘ m) (x ∘ m)
        (child i (C ∘ m) (T ∘ m) (y ∘ m) a)) v → Has L (Q ∘ m) v) :
    Has E Q w :=
  Unified.Width.SameLevel.useAt (interpretation h) p q w₀ z u k

theorem symmetric (w₀ : Here E M w)
    (a₁ : Has E (similar i C T s D x y) w) : Has E (similar i C T s D y x) w :=
  Unified.Width.SameLevel.symmetric (interpretation h) p q w₀ a₁

theorem included (w₀ : Here E M w) (e : Has E (similar i C T s D x y) w) :
    SubsetAt E i C T s M D x y w :=
  Unified.Width.SameLevel.included (interpretation h) p q w₀ e

theorem extent (w₀ : Here E M w) (e : SubsetAt E i C T s M D x y w)
    (f : SubsetAt E i C T s M D y x w) : Has E (similar i C T s D x y) w :=
  Unified.Width.SameLevel.extent (interpretation h) p q w₀ e f

theorem extensionality (w₀ : Here E M w) :
    Has E (similar i C T s D x y) w ↔
    SubsetAt E i C T s M D x y w ∧ SubsetAt E i C T s M D y x w :=
  Unified.Width.SameLevel.extensionality (interpretation h) p q w₀

variable (u : TermAt E z (Tree i C T))
include u

theorem transitive (w₀ : Here E M w)
    (a₁ : Has E (similar i C T s D x y) w) (a₂ : Has E (similar i C T s D y z) w) :
    Has E (similar i C T s D x z) w :=
  Unified.Width.SameLevel.transitive (interpretation h) p q u w₀ a₁ a₂

theorem changeMember (w₀ : Here E M w)
    (e : Has E (similar i C T s D x y) w) (k : Has E (belongs i C T s D x z) w) :
    Has E (belongs i C T s D y z) w :=
  Unified.Width.SameLevel.changeMember (interpretation h) p q u w₀ e k

theorem changeSet (w₀ : Here E M w)
    (e : Has E (similar i C T s D y z) w) (k : Has E (belongs i C T s D x y) w) :
    Has E (belongs i C T s D x z) w :=
  Unified.Width.SameLevel.changeSet (interpretation h) p q u w₀ e k

end Annotated.Layered.Ground.Width.SameLevel

/-! Adapt the ReflectionStep frame to the last-level names. Width codes and
operations follow the context map, keeping the same ceiling. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
variable [Book] [Recipes]

structure Point where
  X : Type
  base : Base X
  i : Nat
  bound : Low i
  C : Obj X
  T : Obj X
  s : Ops X
  room : Room X
  deck : Grid X
  view : Logic base i C T s room deck
  term : Obj X
  here : Here base room term
  seed : {x : Obj X // TermAt base x (Tree i C T)}

namespace Point
variable (w : Point)
instance width : Low w.i := w.bound
abbrev site := w.view.site
abbrev names := Tree w.i w.C w.T
abbrev D := {x : Obj w.X // TermAt w.base x w.names}
abbrev endAt := Halt w.base w.room w.term
abbrev args (k : Nat) := Fin k → w.D
abbrev sees (P : Mahlo.Place.Row w.X) := Has w.base P w.term

def after {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) : Point :=
  ⟨Y,L,w.i,w.bound,w.C ∘ m,w.T ∘ m,w.s.to m,w.room.to m,w.deck ∘ m,w.view.pull r,t,u,⟨_,w.seed.property.pull r⟩⟩

def past {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) (x : w.D) :
    (w.after r u).D := ⟨x.val ∘ m,x.property.pull r⟩
end Point

inductive Step : Point → Point → Type 1 where
  | stay (w : Point) : Step w w
  | comp {w v u : Point} (a : Step w v) (b : Step v u) : Step w u
  | along (w : Point) {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
      (l : Way L (w.room.to m) (w.term ∘ m) t) : Step w (w.after r u)

variable {w v u : Point} {k : Nat}

def send : {w v : Point} → Step w v → w.D → v.D
  | _, _, .stay _, x => x
  | _, _, .comp a b, x => send b (send a x)
  | _, _, .along w r u _, x => w.past r u x

theorem pass (a : Step w v) : w.endAt → v.endAt := by
  induction a with
  | stay => exact id
  | comp _ _ h k => exact k ∘ h
  | along w r u l =>
    exact fun h => w.site.pass r (w.here.pull r) u l (h.pull r)

def frame : Frame where
  World := Point
  D := Point.D
  Map := Step
  stay := .stay _
  comp := .comp
  send := send
  here _ := rfl
  path _ _ _ := rfl
  stop := Point.endAt
  keep := pass
  seed := Point.seed

theorem single (a : Step w v)
    (P : (v : Point) → (w.D → v.D) → Prop)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t → P (w.after r u) (w.past r u)) : P v (send a) := by
  induction a with
  | stay w => exact h (GeneralIIR.Tight.Section.Arrow.refl _) w.here (w.site.stay (GeneralIIR.Tight.Section.Arrow.refl _) w.here)
  | along w r z e => exact h r z e
  | @comp w v u a b k l =>
    refine k (fun v f => ∀ {u : Point} (g : v.D → u.D),
      (∀ (R : (t : Point) → (v.D → t.D) → Prop),
        (∀ {Y : Type} {L : Base Y} {m : Y → v.X} {t : Obj Y}
          (r : Arrow L v.base m) (z : Here L (v.room.to m) t),
          Way L (v.room.to m) (v.term ∘ m) t → R (v.after r z) (v.past r z)) →
        R u g) → P u (g ∘ f)) ?_ (send b) l
    intro Y L m t r z e u g i
    apply i (fun u g => P u (g ∘ w.past r z))
    intro Z K n f d f₀ j
    exact h (r.comp d) f₀
      (w.site.chain (r.comp d) (w.here.pull (r.comp d)) (z.pull d) f₀ (e.pull d) j)

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! The membership predicate is stable at all open extensions. A failed
challenge is returned using a concrete extension of the current base. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

abbrev related (w : Point) (x y : w.D) :=
  w.sees (similar w.i w.C w.T w.s w.deck x.val y.val)
abbrev inside (w : Point) (x y : w.D) :=
  w.sees (belongs w.i w.C w.T w.s w.deck x.val y.val)

def values (w : Point) (ρ : w.args k) : Fin k → Obj w.X := fun i => (ρ i).val
def move (a : Step w v) (ρ : w.args k) : v.args k := fun i => send a (ρ i)

theorem persist (a : Step w v) (p : inside w x y) : inside v (send a x) (send a y) := by
  induction a with
  | stay => exact p
  | comp _ _ f g => exact g (f p)
  | along w r t l =>
    exact (belongsAt w.view x.property y.property).move r (w.here.pull r) t l (p.pull r)

theorem relay (a : Step w v) (p : related w x y) : related v (send a x) (send a y) := by
  induction a with
  | stay => exact p
  | comp _ _ f g => exact g (f p)
  | along w r t l =>
    exact (similarAt w.view x.property y.property).move r (w.here.pull r) t l (p.pull r)

theorem against (h : ∀ {v : Point} (a : Step w v),
    inside v (send a x) (send a y) → v.endAt) :
    w.sees (no w.room (belongs w.i w.C w.T w.s w.deck x.val y.val)) := by
  refine w.site.dismiss (belongsAt w.view x.property y.property).typed w.here ?_
  intro Y L m t r u e f
  exact h (.along w r u e) f

theorem restore (h : ∀ {v : Point} (a : Step w v),
    (∀ {u : Point} (b : Step v u),
      inside u (send b (send a x)) (send b (send a y)) → u.endAt) → v.endAt) :
    inside w x y := by
  let p := belongsAt w.view x.property y.property
  refine p.extract w.here (w.site.dismiss (w.site.fitsNo p.typed) w.here ?_)
  intro Y L m t r u e g
  let v := w.after r u
  let f := Step.along w r u e
  refine h f ?_
  intro z b
  refine single b (fun z g' => inside z (g' (send f x)) (g' (send f y)) → z.endAt) ?_
  intro Z N n a j p c l
  let q := belongsAt v.view (send f x).property (send f y).property
  exact (v.site.pull j).refute (q.typed.pull j) (v.here.pull j) (g.pull j) p c l

def membership : frame.Truth 2 where
  atW := fun {w} ρ => inside w (ρ 0) (ρ 1)
  push := fun {_ _} a {_} h => persist a h
  stable := fun {_ ρ} h => restore (x:=ρ 0) (y:=ρ 1) h

def diagram (ad : frame.Truth 1) : Diagram frame := ⟨membership,ad⟩

def blank : frame.Truth 1 where
  atW := fun {_} _ => True
  push := fun {_ _} _ {_} _ => trivial
  stable := fun {_ _} _ => trivial

abbrev localDiagram := diagram blank
abbrev At (w : Point) (ρ : w.args k) (A : SetLogic.F k) := localDiagram.Holds (w:=w) ρ A
def scene (p : Point) : StableTest.Scene := ⟨frame,localDiagram,p⟩

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! The actual diagram has extensional membership even though its raw names
remain different objects. Every future point is tested independently. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open StableTest.Rise (Part Equal Extends)

theorem observes : @Diagram.Has frame w localDiagram x y ↔ inside w x y := Iff.rfl

theorem relatedRefl (x : w.D) : related w x x := reflexive w.view x.property w.here

theorem resize {x' y' : w.D} (p : related w x x') (q : related w y y') :
    inside w x y ↔ inside w x' y' := by
  let a := w.view
  constructor
  · intro b
    exact changeSet a x'.property y.property y'.property w.here q
      (changeMember a x.property x'.property y.property w.here p b)
  · intro b
    exact changeSet a x.property y'.property y.property w.here
      (symmetric a y.property y'.property w.here q)
      (changeMember a x'.property x.property y'.property w.here
        (symmetric a x.property x'.property w.here p) b)

theorem intoPart (e : related w x y) : Part localDiagram (w:=w) x y :=
  fun _ a z => (resize (relatedRefl z) (relay a e)).mp

theorem subAt (g : Part localDiagram (w:=w) x y) :
    SubsetAt w.base w.i w.C w.T w.s w.room w.deck x.val y.val w.term := by
  intro Y L m v a r v₀ path a₀ f
  let d := w.view.pull r
  let q := x.property.pull r
  let c := childAt d.syntaxAt.content d.syntaxAt.syntaxTy q a₀
  exact g (.along w r v₀ path) ⟨_,c⟩ (registered d q v₀ a₀ f)

theorem extent (w : Point) (x y : w.D) :
    related w x y ↔ Equal localDiagram (w:=w) x y :=
  ⟨fun e => ⟨intoPart e,intoPart (symmetric w.view x.property y.property w.here e)⟩,
    fun e => SameLevel.extent w.view x.property y.property w.here (subAt e.1) (subAt e.2)⟩

theorem extended (w : Point) : Extends localDiagram w := by
  intro v _ x y z e h
  letI : Low v.i := v.bound
  exact changeMember v.view x.property y.property z.property v.here ((extent v x y).mpr e) h

end Annotated.Layered.Ground.Width.SameLevel.NextDomain
