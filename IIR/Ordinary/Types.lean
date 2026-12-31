module

public import IIR.Ordinary.Branches

@[expose] public section

set_option autoImplicit false

section
/-! Ordinary W with a displayed family of width codes.
The shared proofs take the actual level of the tree. Keep the public
signatures here for clients that use the original universe convention. -/
set_option maxRecDepth 4600
set_option maxHeartbeats 720000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Press (Ops)
attribute [local instance] Ground.Canopy.smallTrees Ground.Canopy.fromOrdinaryW

local instance : Unified.Kit := Unified.native Ground.Canopy.smallTrees
open Annotated.Write hiding U
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X} {i j l : Nat}
  {C B₀ T x y z I a w : Obj X} {M : Room X} {D G H : Grid X} {s : Ops X}
  {P Q : Mahlo.Place.Row X}

export Unified.Width.SameLevel (Strip Typed get pack samples samplesAt)
namespace Typed
export Unified.Width.SameLevel.Typed (pull packAt computes)
end Typed

def widthDisplay (i : Nat) (C B₀ : Obj X) : Unified.Width.Widths X :=
  fun q => ⟨C q,fun a => see i C B₀ (fun _ => a) q⟩

def operations (s : Ops X) : Unified.Width.Ops X :=
  ⟨s.yes,s.opposite,s.meet,s.all⟩

private theorem language [Deep i] (h : Wires E i C B₀ T s) :
    Unified.Width.Syntax E i (widthDisplay i C B₀) T (operations s) :=
  ⟨⟨h.content.base,fun r a => (h.content.pull r).field a⟩,
    h.syntaxTy,h.deny,h.meet,h.each⟩

private theorem interpretation [Deep i] (h : Circuit E i C B₀ T s M D) :
    Unified.Width.Logic E i (widthDisplay i C B₀) T (operations s) M D :=
  ⟨language h.syntaxAt,h.site,h.fixed,h.deny,h.meet,h.each⟩

abbrev Express (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X) :=
  Unified.Width.SameLevel.Express E i T M D
abbrev Rows (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X) :=
  Unified.Width.SameLevel.Rows E i T M D

section
variable (h : Circuit E i C B₀ T s M D)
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
def meeting (s : Ops X) (U V : Strip X) : Strip X :=
  Unified.Width.SameLevel.meeting (operations s) U V
def selected (i : Nat) (C B₀ T : Obj X) (s : Ops X) (I : Obj X) (U V : Strip X) :=
  Unified.Width.SameLevel.selected i (widthDisplay i C B₀) T (operations s) I U V

section
variable (p : Express E i T M D x P) (h : Circuit E i C B₀ T s M D)
include p h

theorem Express.change (e : EqAt E y x T) : Express E i T M D y P :=
  ⟨e.first,p.stable,fun r w₀ => (guardEq (h.pull r) (e.pull r) w₀).trans (p.reads r w₀)⟩

theorem Express.dual : Express E i T M D (s.flip x) (Mahlo.Place.no M P) := by
  refine ⟨h.syntaxAt.deny (.refl _) p.code,p.stable.flip h.site,?_⟩
  intro Y L m v r v₀
  let u := p.pull r
  exact (h.deny r u.code v₀).trans
    ((h.site.pull r).exchange (h.fixed r u.code).typed u.stable.typed v₀ fun e z => u.reads e z)

end

section
variable [Deep i]

theorem Express.meet (p : Express E i T M D x P) (h : Circuit E i C B₀ T s M D) (q : Express E i T M D y Q) :
    Express E i T M D (s.pair x y) (both i P Q) :=
  Unified.Width.SameLevel.Express.meet p (interpretation h) q

theorem Rows.joint {A : Obj X} (p : Rows E i T M D A U G) (h : Circuit E i C B₀ T s M D) (q : Rows E i T M D A V H) :
    Rows E i T M D A (meeting s U V) (guardPair i G H) :=
  Unified.Width.SameLevel.Rows.joint p (interpretation h) q

theorem someRead (h : Circuit E i C B₀ T s M D) (k : TermAt E I C)
    (p : Rows E i T M D (see i C B₀ I) U G) (q : Rows E i T M D (see i C B₀ I) V H) :
    Express E i T M D (selected i C B₀ T s I U V)
      (someAt M (see i C B₀ I) (guardPair i G H)) :=
  Unified.Width.SameLevel.someRead (interpretation h) k p q
end

def signs (i : Nat) (C B₀ T y : Obj X) :=
  Unified.Width.SameLevel.signs i (widthDisplay i C B₀) T y
def answer (i : Nat) (C B₀ T : Obj X) :=
  Unified.Width.SameLevel.answer i (widthDisplay i C B₀) T
def compareAll (i : Nat) (C B₀ T : Obj X) (s : Ops X) :=
  Unified.Width.SameLevel.compareAll i (widthDisplay i C B₀) T (operations s)
def compareOne (i : Nat) (C B₀ T : Obj X) (s : Ops X) (x : Obj X) :=
  call (tree i C B₀ T) (answer i C B₀ T) (compareAll i C B₀ T s) x
def equal (i : Nat) (C B₀ T : Obj X) (s : Ops X) (x y : Obj X) :=
  call (tree i C B₀ T) T (compareOne i C B₀ T s x) y
def related (i : Nat) (C B₀ T : Obj X) (s : Ops X) (x y : Obj X) : Strip X :=
  fun q a => equal i C B₀ T s x (son i C B₀ T y (K a)) q
def member (i : Nat) (C B₀ T : Obj X) (s : Ops X) (x y : Obj X) :=
  selected i C B₀ T s (width i C B₀ T y) (signs i C B₀ T y) (related i C B₀ T s x y)
def similar (i : Nat) (C B₀ T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :=
  Unified.Width.SameLevel.similar i (widthDisplay i C B₀) T (operations s) D x y
def belongs (i : Nat) (C B₀ T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :=
  Unified.Width.SameLevel.belongs i (widthDisplay i C B₀) T (operations s) D x y
def lights (i : Nat) (C B₀ T : Obj X) (D : Grid X) (x : Obj X) :=
  Unified.Width.SameLevel.lights i (widthDisplay i C B₀) T D x
def pairs (i : Nat) (C B₀ T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :
    Mahlo.Place.Matrix X :=
  Unified.Width.SameLevel.pairs i (widthDisplay i C B₀) T (operations s) D x y
def neighbors (i : Nat) (C B₀ T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :
    Grid X :=
  Unified.Width.SameLevel.neighbors i (widthDisplay i C B₀) T (operations s) D x y

variable [WithW] [Deep i]

theorem equalAt (h : Wires E i C B₀ T s) (p : TermAt E x (tree i C B₀ T)) (q : TermAt E y (tree i C B₀ T)) :
    TermAt E (equal i C B₀ T s x y) T :=
  Unified.Width.SameLevel.equalAt (language h) p q

theorem memberAt (h : Wires E i C B₀ T s) (p : TermAt E x (tree i C B₀ T)) (q : TermAt E y (tree i C B₀ T)) :
    TermAt E (member i C B₀ T s x y) T :=
  Unified.Width.SameLevel.memberAt (language h) p q

variable (h : Circuit E i C B₀ T s M D)
include h
variable (p : TermAt E x (tree i C B₀ T)) (q : TermAt E y (tree i C B₀ T))
include p

theorem lightsAt :
    Rows E i T M D (area i C B₀ T x) (signs i C B₀ T x) (lights i C B₀ T D x) :=
  Unified.Width.SameLevel.lightsAt (interpretation h) p

include q

theorem table : Table E M i i (area i C B₀ T x) (area i C B₀ T y)
    (lights i C B₀ T D x) (lights i C B₀ T D y) (pairs i C B₀ T s D x y) :=
  Unified.Width.SameLevel.table (interpretation h) p q

theorem matchesAt (w₀ : Here E M w) :
    Has E (similar i C B₀ T s D x y) w ↔
    Has E (compareAt i M (area i C B₀ T x) (area i C B₀ T y)
      (lights i C B₀ T D x) (lights i C B₀ T D y) (pairs i C B₀ T s D x y)) w :=
  Unified.Width.SameLevel.matchesAt (interpretation h) p q w₀

theorem neighborsAt :
    Rows E i T M D (area i C B₀ T y) (related i C B₀ T s x y) (neighbors i C B₀ T s D x y) :=
  Unified.Width.SameLevel.neighborsAt (interpretation h) p q

theorem contains (w₀ : Here E M w) :
    Has E (belongs i C B₀ T s D x y) w ↔ Has E (someAt M (area i C B₀ T y)
      (guardPair i (lights i C B₀ T D y) (neighbors i C B₀ T s D x y))) w :=
  Unified.Width.SameLevel.contains (interpretation h) p q w₀

theorem similarAt : Fixed E M i (similar i C B₀ T s D x y) :=
  Unified.Width.SameLevel.similarAt (interpretation h) p q

theorem belongsAt : Fixed E M i (belongs i C B₀ T s D x y) :=
  Unified.Width.SameLevel.belongsAt (interpretation h) p q

end Annotated.Layered.Mahlo.VTree.SmallNames

end

/-! Fix an interpretation. The large field reads the names directly, while decoding
the guards gives the interpretation of each entry in the small field. -/
set_option maxRecDepth 3600
set_option maxHeartbeats 600000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Annotated.Write hiding U
open Annotated.Layered.Script Place Guard
open Canopy (Recipes WithTrees)
open ObjectTrees (FamilyOf)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y u v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}
variable {p q : Obj X} {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}

structure Placing (E : Base X) (i : Nat) (V A T R : Obj X) (s : Press.Ops X)
    (N : Room X) (F : Obj X) (G : Grid X) : Prop where
  big : Sense E i i F N G
  small : Circuit E i V A T s N (hi G T F R)
  maps : TermAt E R (line T F)

theorem placement [Deep i] [WithTrees] (p : Press.Program E i M V A T R s)
    (e : View E i i M N π) :
    Placing E i V A T R s N (localNames i M)
      (values i (family i M.pt) N (forwards N π (words i M))) :=
  ⟨Guard.read e,AtView.circuit (atView p e),(p (.refl E) e).decoder⟩

def offspring (i : Nat) (F V A T R x : Obj X) :=
  chain (area i V A T x) (tree i V A T) (Name i F) (unroll i F V A T R) (sons i V A T x)

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

omit [Recipes] [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i] in
theorem pull (e : Arrow L E m) :
    Placing L i (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m) (s.to m) (N.to m) (F ∘ m) (G ∘ m) :=
  ⟨u₀.big.pull e,u₀.small.pull e,u₀.maps.pull e⟩

theorem showsAt (x₀ : TermAt E x (tree i V A T)) :
    Shows E i i F N G (area i V A T x) (lights i V A T (hi G T F R) x)
      (offspring i F V A T R x) (outlined i F V A T R x) := by
  let d := u₀.big
  let h := u₀.small.syntaxAt.content
  let k := u₀.small.syntaxAt.syntaxTy
  let a₀ := areaAt h k x₀
  let q := chainAt a₀ k d.syntaxTy u₀.maps (doorsAt h k x₀)
  let t := chainAt a₀ (treeAt h k) d.namesTy
    (unrollAt h k d.syntaxTy u₀.maps) (sonsAt h k x₀)
  refine (d.showNode a₀ q t).alternative (lightsAt u₀.small x₀).batch ?_
  intro Y L m w a r w₀ a₁
  let l := chainBeta (a₀.wk r) (k.wk r) (d.syntaxTy.wk r) (u₀.maps.pull r)
    ((doorsAt h k x₀).pull r) a₁
  let c := (d.pull r).guardEq l.first l.second l w₀
  exact ⟨fun j => j.byEq c,fun j => j.byEq c.rev⟩

end Placing

end Annotated.Layered.Mahlo.VTree.SmallNames
