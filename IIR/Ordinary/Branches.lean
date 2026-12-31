module

public import IIR.Ordinary.Collection

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}
open Canopy (Recipes WithTrees)
open Annotated.Layered.Tableau
variable [Recipes] {V A W T R B S F : Obj X} {M N : Room X} {π : Place.Row X}
  {j : Cases X} {o : Press.Ops X} {c : Table X}
variable {U₀ : Obj X} {δ : Press.Settings X}
variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]
variable {I : Obj X} {b : Family X}
variable (e : Company E i M N π W U₀ V A J B δ c)
include e

theorem Company.unify (j : Form E I i) (z : Width.Shows E i V A I)
    (b₀ : TermAt j.bind b (line (next W) (next (Press.small i V A J)))) :
    let d := court i M N π W V A J B
    let D := c.room i d
    let G := hi (companyTrack i M N π W V A J B c ∘ Prod.fst)
      (next W) (next (Press.small i V A J)) b
    Here E D v → Possible j.bind (D.to Prod.fst) (next v) (next W) G →
    ∃ l, TermAt E l (d.lists i) ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
        TermAt L x (I ∘ m) → Possible L (D.to m) (v ∘ m)
          (d.slots i l ∘ m) ((d.to m).part i (l ∘ m) (G ∘ fun y => (m y,x y))) := by
  intro d D G v₀ h
  let a := e.pull j.drop
  have s := (a.answers b₀ (v:=next v))
  dsimp only at s
  rw [← courtMove,← companyMove] at s
  obtain ⟨l,l₀,r⟩ := s (v₀.pull j.drop) h
  let t := (e.library.active e.composite).list
  let k := Press.over (t.pull j.drop) (e.built.source.options.wk j.drop) b₀
  exact Possible.group e.built.source e.built.site j z k l₀ r

end Annotated.Layered.Mahlo.VTree.Inner

end

section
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

section
/-! Small names over the width table are trees. Each node stores a width and two
families indexed by that width, one of small guards and one of subtrees. -/
def arms (i : Nat) (V A T : Obj X) :=
  funOf (Free.Menu.list i V A T) (hold (U i)) (Free.Menu.dom i (next V) (next A) (next T) Prod.snd)
def tree (i : Nat) (V A T : Obj X) := treeOf i (Free.Menu.list i V A T) (arms i V A T)
def step (i : Nat) (V A T p f : Obj X) := sup i (Free.Menu.list i V A T) (arms i V A T) p f
def bough (i : Nat) (V A T x : Obj X) := ObjectTrees.headAt i (Free.Menu.list i V A T) (arms i V A T) x
def width (i : Nat) (V A T x : Obj X) := Free.Menu.code i V A T (bough i V A T x)
def area (i : Nat) (V A T x : Obj X) := see i V A (width i V A T x)
def doors (i : Nat) (V A T x : Obj X) := Free.Menu.read i V A T (bough i V A T x)
def sons (i : Nat) (V A T x : Obj X) := ObjectTrees.lower i (Free.Menu.list i V A T) (arms i V A T) x
def door (i : Nat) (V A T x a : Obj X) := Script.call (area i V A T x) T (doors i V A T x) a
def son (i : Nat) (V A T x a : Obj X) := Script.call (area i V A T x) (tree i V A T) (sons i V A T x) a

variable [Deep i] (h : FamilyOf E i V A) (k : Form E T i)
include h k

theorem plan : FamilyOf E i (Free.Menu.list i V A T) (arms i V A T) :=
  let d := Free.Menu.listAt h k
  ⟨d,chooseType d (Free.Menu.domAt (h.pull d.drop) (k.wk d.drop) d.var)⟩

theorem armsEq (p₀ : TermAt E p (Free.Menu.list i V A T)) :
    Same E (see i (Free.Menu.list i V A T) (arms i V A T) p) (Free.Menu.dom i V A T p) i :=
  let d := Free.Menu.listAt h k
  letType d (Free.Menu.domAt (h.pull d.drop) (k.wk d.drop) d.var) p₀

variable [WithW]

theorem treeAt : Form E (tree i V A T) i := (plan h k).tree

theorem branchAt (p₀ : TermAt E p (Free.Menu.list i V A T))
    (f₀ : TermAt E f (line (Free.Menu.dom i V A T p) (tree i V A T))) :
    TermAt E f (branch i (Free.Menu.list i V A T) (arms i V A T) p) :=
  f₀.conv (funEq (Free.Menu.domAt h k p₀) (armsEq h k p₀).rev (treeAt h k).same)

theorem stepAt (p₀ : TermAt E p (Free.Menu.list i V A T))
    (f₀ : TermAt E f (line (Free.Menu.dom i V A T p) (tree i V A T))) :
    TermAt E (step i V A T p f) (tree i V A T) :=
  (plan h k).cons p₀ (branchAt h k p₀ f₀)

variable (x₀ : TermAt E x (tree i V A T))
include x₀

theorem boughAt : TermAt E (bough i V A T x) (Free.Menu.list i V A T) := (plan h k).heading x₀
theorem widthAt : TermAt E (width i V A T x) V := Free.Menu.codeAt h k (boughAt h k x₀)
theorem areaAt : Form E (area i V A T x) i := h.field (widthAt h k x₀)
theorem doorsAt : TermAt E (doors i V A T x) (line (area i V A T x) T) :=
  Free.Menu.readAt h k (boughAt h k x₀)
theorem sonsAt : TermAt E (sons i V A T x) (line (area i V A T x) (tree i V A T)) :=
  let d := armsEq h k (boughAt h k x₀)
  ((plan h k).familyBelow x₀).conv (funEq d.first d (treeAt h k).same)

theorem doorAt (a₀ : TermAt E a (area i V A T x)) : TermAt E (door i V A T x a) T :=
  use (areaAt h k x₀) k (doorsAt h k x₀) a₀
theorem sonAt (a₀ : TermAt E a (area i V A T x)) :
    TermAt E (son i V A T x a) (tree i V A T) :=
  use (areaAt h k x₀) (treeAt h k) (sonsAt h k x₀) a₀

end

section
/-! Induct directly on the input name, taking the children over its own branching
type. -/
variable [Deep i] [WithW] (h : FamilyOf E i V A) (k : Form E T i)
include h k

theorem areaEq (p₀ : TermAt E p (Free.Menu.list i V A T))
    (f₀ : TermAt E f (branch i (Free.Menu.list i V A T) (arms i V A T) p)) :
    Same E (see i (Free.Menu.list i V A T) (arms i V A T) p)
      (area i V A T (step i V A T p f)) i := by
  let e := (plan h k).headingBeta p₀ f₀
  let d := imageSame (plan h k).base (plan h k).fibers p₀ e.rev
  exact d.thenEq (armsEq h k e.first)

theorem infer [Deep l] (test : Say (treeAt h k).bind l (Guard.asks P))
    (x₀ : TermAt E x (tree i V A T))
    (stepAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y},
      Arrow L E m → TermAt L a (tree i V A T ∘ m) →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {u : Obj Z}, Arrow K L n →
        TermAt K u (area i (V ∘ m) (A ∘ m) (T ∘ m) a ∘ n) →
        P K (m ∘ n) (son i (V ∘ m ∘ n) (A ∘ m ∘ n) (T ∘ m ∘ n) (a ∘ n) u)) →
      P L m a) : P E id x := by
  refine Press.structural (plan h k) test x₀ ?_
  intro Y L m p f r p₀ f₀ ih
  let h₁ := h.pull r
  let k₁ := k.wk r
  let t := plan h₁ k₁
  refine stepAt r (t.cons p₀ f₀) ?_
  intro Z K n u s u₀
  let d := (areaEq h₁ k₁ p₀ f₀).pull s
  let z := u₀.conv d.rev
  let e := (t.lowerBeta p₀ f₀).rev.pull s
  let y := arrowAlong d (t.tree.wk s).same e z.same
  exact Press.exchange (treeAt h k) test (r.comp s) y (ih s z)

end

section
variable [Recipes] {F : Obj X}

section
/-! Iteration expands a small tree into a name. The input node determines the width,
guards and children. -/
def rawWidth (i : Nat) (V A T p : Obj X) :=
  see i (Free.Menu.list i V A T) (arms i V A T) p
def lineUp (i : Nat) (F V A T R p z : Obj X) :=
  let I := rawWidth i V A T p
  node i F I (chain I T F R (Free.Menu.read i V A T p)) z
def unrollStep (i : Nat) (F V A T R : Obj X) : Handler X :=
  fun q p _ z => lineUp i F V A T R (hold p) (hold z) q
def unroll (i : Nat) (F V A T R : Obj X) :=
  Annotated.Layered.Zero.iterate i (i+1) (Free.Menu.list i V A T) (arms i V A T)
    (Name i F) (unrollStep i F V A T R)
def scene (i : Nat) (F V A T R x : Obj X) :=
  Script.call (tree i V A T) (Name i F) (unroll i F V A T R) x

variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i V A) (k : Form E T i)
  (z₀ : Form E F (i+1)) (b₀ : TermAt E R (line T F))
include h k z₀ b₀

omit [Annotated.Layered.Zero.Up i] [WithW] in
theorem unrollStepAt :
    ObjectTrees.Step E i (Free.Menu.list i V A T) (arms i V A T)
      (Name i F) (unrollStep i F V A T R) := by
  intro Y L m a b g r a₀ _ g₀
  let d := armsEq (h.pull r) (k.wk r) a₀
  let u := (Free.Menu.readAt (h.pull r) (k.wk r) a₀).conv
    (funEq d.second d.rev (k.wk r).same)
  exact VTree.make (z₀.wk r) d.first
    (chainAt d.first (k.wk r) (z₀.wk r) (b₀.pull r) u) g₀

theorem unrollAt : TermAt E (unroll i F V A T R) (line (tree i V A T) (Name i F)) :=
  Annotated.Layered.Zero.iterates (plan h k) (names z₀) (unrollStepAt h k z₀ b₀)

theorem sceneAt (x₀ : TermAt E x (tree i V A T)) :
    TermAt E (scene i F V A T R x) (Name i F) :=
  use (treeAt h k) (names z₀) (unrollAt h k z₀ b₀) x₀

theorem rawEq (p₀ : TermAt E p (Free.Menu.list i V A T))
    (f₀ : TermAt E f (branch i (Free.Menu.list i V A T) (arms i V A T) p)) :
    EqAt E (scene i F V A T R (step i V A T p f))
      (lineUp i F V A T R p (chain (rawWidth i V A T p)
        (tree i V A T) (Name i F) (unroll i F V A T R) f)) (Name i F) :=
  Annotated.Layered.Zero.iteratesBeta (plan h k) (names z₀) (unrollStepAt h k z₀ b₀) p₀ f₀

end

section
/-! Recover the branching width of the subtree on the same term. Use judgemental
conversion to transport branches and only an object-level identity for the whole tree. -/
def sectionAt (i : Nat) (F V A T R I g f : Obj X) :=
  node i F I (chain I T F R g)
    (chain I (tree i V A T) (Name i F) (unroll i F V A T R) f)
def outlined (i : Nat) (F V A T R x : Obj X) :=
  sectionAt i F V A T R (area i V A T x) (doors i V A T x) (sons i V A T x)

variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i V A) (k : Form E T i)
  (z₀ : Form E F (i+1)) (b₀ : TermAt E R (line T F))
include h k z₀ b₀

theorem moveLayer (d : Same E I J i) (g₀ : TermAt E g (line I T))
    (f₀ : TermAt E f (line I (tree i V A T))) :
    EqAt E (sectionAt i F V A T R I g f) (sectionAt i F V A T R J g f)
      (Name i F) := by
  let e := univ E i
  let w := treeAt h k
  have variableAt : Form e.bind Prod.snd i := e.var
  let g₁ := funSpace variableAt (k.wk e.drop)
  let f₁ := funSpace (variableAt.wk g₁.drop) (w.wk (e.drop.comp g₁.drop))
  let c := (ObjectTrees.reflChange (.refl E)).more e d.first d.second d
  let c₁ := c.more g₁ g₀ (g₀.conv (funEq d.first d k.same)) g₀.same
  let c₂ := c₁.more f₁ f₀ (f₀.conv (funEq d.first d w.same)) f₀.same
  let b := e.drop.comp (g₁.drop.comp f₁.drop)
  let z := variableAt.wk (g₁.drop.comp f₁.drop)
  let t := names z₀
  exact c₂.onValue (t.wk b) (VTree.make (z₀.wk b) z
    (chainAt z (k.wk b) (z₀.wk b) (b₀.pull b) (g₁.var.pull f₁.drop))
    (chainAt z (w.wk b) (t.wk b) ((unrollAt h k z₀ b₀).pull b) f₁.var))

variable (x₀ : TermAt E x (tree i V A T))
include x₀

theorem unfolded :
    EqAt E (scene i F V A T R (ObjectTrees.rebuilt i (Free.Menu.list i V A T) (arms i V A T) x))
      (outlined i F V A T R x) (Name i F) := by
  let d := armsEq h k (boughAt h k x₀)
  let f₀ := (plan h k).familyBelow x₀
  let g₀ := (doorsAt h k x₀).conv (funEq d.second d.rev k.same)
  exact (rawEq h k z₀ b₀ (boughAt h k x₀) f₀).thenEq (moveLayer h k z₀ b₀ d g₀ f₀)

theorem outlines : Coin E (i+1) (Name i F) (scene i F V A T R x)
    (outlined i F V A T R x) := by
  let p := plan h k
  let e := unfolded h k z₀ b₀ x₀
  have t : Coin E i _ _ _ := p.restore x₀
  let q := names z₀
  exact t.lift p.tree (p.reconstruction x₀) x₀
    (idForm (q.wk p.tree.drop) (sceneAt (h.pull p.tree.drop) (k.wk p.tree.drop)
      (z₀.wk p.tree.drop) (b₀.pull p.tree.drop) p.tree.var) (e.second.pull p.tree.drop))
    (Coin.ofEq q e.first e)

end

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

set_option maxRecDepth 3800
set_option maxHeartbeats 550000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths FamilyOf)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script
open Press (Ops)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C B₀ T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

section
/-- Use a concrete small width family. Each law is needed at a generic
child, so the laws include substitutions from larger contexts. -/
structure Wires (E : Base X) (i : Nat) (C B₀ T : Obj X) (s : Ops X) : Prop where
  content : FamilyOf E i C B₀
  syntaxTy : Form E T i
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L ((s.to m).flip x) (T ∘ m)
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L y (T ∘ m) → TermAt L ((s.to m).pair x y) (T ∘ m)
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f : Obj Y}, Arrow L E m →
    TermAt L I (C ∘ m) → TermAt L f (line (see i (C ∘ m) (B₀ ∘ m) I) (T ∘ m)) →
    TermAt L ((s.to m).every I f) (T ∘ m)

theorem Wires.pull (h : Wires E i C B₀ T s) (r : Arrow L E m) :
    Wires L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) :=
  ⟨h.content.pull r,h.syntaxTy.wk r,fun a => h.deny (r.comp a),
   fun a => h.meet (r.comp a),fun a => h.each (r.comp a)⟩

structure Circuit (E : Base X) (i : Nat) (C B₀ T : Obj X) (s : Ops X) (M : Room X) (D : Grid X) : Prop where
  syntaxAt : Wires E i C B₀ T s
  site : Site E i M
  fixed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
    TermAt L f (T ∘ m) → Fixed L (M.to m) i (Place.right (D ∘ m) f)
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x w : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) ((s.to m).flip x)) w ↔ Has L (Place.no (M.to m) (Place.right (D ∘ m) x)) w)
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L y (T ∘ m) → Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) ((s.to m).pair x y)) w ↔
      Has L (Place.right (D ∘ m) x) w ∧ Has L (Place.right (D ∘ m) y) w)
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f w : Obj Y}, Arrow L E m →
    TermAt L I (C ∘ m) → TermAt L f (line (see i (C ∘ m) (B₀ ∘ m) I) (T ∘ m)) →
    Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) ((s.to m).every I f)) w ↔
      Has L (gather (see i (C ∘ m) (B₀ ∘ m) I) (hi (D ∘ m) (see i (C ∘ m) (B₀ ∘ m) I) (T ∘ m) f)) w)

theorem Circuit.pull (h : Circuit E i C B₀ T s M D) (r : Arrow L E m) :
    Circuit L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) (M.to m) (D ∘ m) :=
  ⟨h.syntaxAt.pull r,h.site.pull r,fun a => h.fixed (r.comp a),
    fun a => h.deny (r.comp a),fun a => h.meet (r.comp a),fun a => h.each (r.comp a)⟩

end

section
variable [Recipes] {N : Room X} {π : Place.Row X} {R : Obj X}

def AtView (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (C B₀ T R : Obj X) (s : Ops X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
    Press.Logic L i (M.to m) (N.to m) (π ∘ m) (C ∘ m) (B₀ ∘ m) (T ∘ m) (R ∘ m) (s.to m)

theorem atView (p : Press.Program E i M C B₀ T R s) (v : View E i i M N π) :
    AtView E i M N π C B₀ T R s :=
  fun r => p r (v.pull r)

namespace AtView
variable (h : AtView E i M N π C B₀ T R s)
include h

theorem wires : Wires E i C B₀ T s :=
  let k := h (.refl E)
  ⟨k.widths,k.small,fun r => (h r).flipAt,fun r => (h r).pairAt,fun r => (h r).everyAt⟩

theorem circuit [WithTrees] [Deep i] : Circuit E i C B₀ T s N (Press.series i M N π T R) := by
  let k := h (.refl E)
  refine ⟨h.wires,k.view.target,?_,?_,?_,?_⟩
  · intro Y L m t r t₀
    exact k.rows.item r t₀
  · intro Y L m x w r x₀ w₀
    rw [Press.seriesMove]
    exact ((h r).negative x₀).reads (.refl L) w₀
  · intro Y L m x y w r x₀ y₀ w₀
    rw [Press.seriesMove]
    let q := h r
    exact ((q.together x₀ y₀).reads (.refl L) w₀).trans
      (paired (q.evaluated x₀).row (q.evaluated y₀).row w₀)
  · intro Y L m I f w r v₀ f₀ w₀
    rw [Press.seriesMove]
    exact ((h r).complete v₀ f₀).reads (.refl L) w₀

end AtView

end

end Annotated.Layered.Mahlo.VTree.SmallNames
