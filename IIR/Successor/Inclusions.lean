module

public import IIR.Successor.Matching

@[expose] public section

set_option autoImplicit false

/-! Adapt the ReflectionStep frame to the last-level names. Width codes and
operations follow the context map, keeping the same ceiling. -/
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
variable [Book] [Recipes]

structure Point where
  X : Type
  base : Base X
  i : Nat
  bound : Deep i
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
instance width : Deep w.i := w.bound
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

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

section
set_option maxRecDepth 3600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

section
/-! The membership predicate is stable at all open extensions. A failed
challenge is returned using a concrete extension of the current base. -/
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

end

section
/-! The actual diagram has extensional membership even though its raw names
remain different objects. Every future point is tested independently. -/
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
  letI : Deep v.i := v.bound
  exact changeMember v.view x.property y.property z.property v.here ((extent v x y).mpr e) h

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

/-! Eliminate membership into stopping in this field, continuing at arbitrary
successors and arbitrary available coordinates. -/
set_option maxRecDepth 2600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}

abbrev Marked (w : Point) (z : w.D) (a : Obj w.X) :=
  TermAt w.base a (items w.i w.C w.T z.val)
abbrev LightAt (w : Point) (z : w.D) (a : Obj w.X) :=
  w.sees (lit w.i w.C w.T w.deck z.val a)

def realChild (w : Point) (z : w.D) {a : Obj w.X} (r : Marked w z a) : w.D :=
  ⟨_,childAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy z.property r⟩

def Listed (w : Point) (z x : w.D) : Prop :=
  ∃ (a : Obj w.X) (r : Marked w z a), x = realChild w z r

def ContainsAll (w : Point) (z : w.D) : Prop :=
  ∃ A f, HoldsOver w.base w.i A w.C w.T w.s.light f z.val

theorem visit (h : inside w x y)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t a : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t →
      (a₀ : TermAt L a (items w.i w.C w.T y.val ∘ m)) →
      LightAt (w.after r u) (w.past r u y) a →
      related (w.after r u) (w.past r u x)
        (realChild (w.after r u) (w.past r u y) a₀) → Halt L (w.room.to m) t) : w.endAt := by
  let e := w.view
  let h₀ := (contains e x.property y.property w.here).mp h
  let g := (lightsAt e y.property).batch
  let n := (neighborsAt e x.property y.property).batch
  refine (g.guarded e.site n).handle e.site w.here h₀ ?_
  intro Y L m t a r u path a₀ q
  let b := (paired (g.item r a₀) (n.item r a₀) u).mp q
  exact p r u path a₀ b.1 b.2

omit [WithTrees]
  [WithComputation] in
theorem ContainsAll.later (h : ContainsAll w z) (j : Step w v) : ContainsAll v (send j z) := by
  obtain ⟨A,f,q⟩ := h
  refine single j (fun v g => ContainsAll v (g z)) ?_
  intro Y L m t r u _
  exact ⟨A ∘ m,f ∘ m,fun s => q (r.comp s)⟩

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain
