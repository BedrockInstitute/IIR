module

public import IIR.Search.Representation
public import IIR.TreeComparison.Extensionality

@[expose] public section

set_option autoImplicit false

section
/-! Open induction on the children of a new name at the same level works for any
well-formed motive. It applies directly to the given tree without first reconstructing
it. -/
set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
variable [Recipes]

def Hypotheses (E : Base X) (i : Nat) (C T : Obj X) (P : Pred X) (x : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a : Obj Y⦄, Arrow L E m →
    TermAt L a (items i C T x ∘ m) →
    Able L (atTree (P ∘ m) (child i (C ∘ m) (T ∘ m) (x ∘ m) a))

def Motive (E : Base X) (i j : Nat) (C T : Obj X) (P : Pred X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃y : Obj Y⦄, Arrow L E m →
    TermAt L y (Tree i (C ∘ m) (T ∘ m)) → Form L (atTree (P ∘ m) y) j

variable [WithTrees] [WithComputation] [Deep i] [Fits j]
  (c₀ : Form E C (i+1)) (t₀ : Form E T (i+1)) {P : Pred X} (k₀ : Motive E i j C T P)
include c₀ t₀ k₀

theorem induction (x₀ : TermAt E x (Tree i C T))
    (next : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (Tree i (C ∘ m) (T ∘ m)) →
      Hypotheses L i (C ∘ m) (T ∘ m) (P ∘ m) y → Able L (atTree (P ∘ m) y)) :
    Able E (atTree P x) := by
  refine (WithTrees.realize (system c₀ t₀)).induct (l:=j) (P:=P) k₀ x₀ ?_
  intro Y L m y u h below
  refine next u h ?_
  intro Z N n a r w
  let q := u.comp r
  let c := c₀.wk q
  let t := t₀.wk q
  let g := treeAt c t
  let e := widthEq c t (topAt c t (h.pull r))
  let p := w.conv e.rev
  let v := (system c t).familyBelow (h.pull r)
  let z := arrowAlong e g.same v.same p.same
  let m₀ := k₀ (q.comp g.drop) g.var
  exact (below r p).byEq (sameFill g m₀ z.first z.second z)

end Annotated.Layered.StableTest.Width.SameLevel

end

/-! Ceiling fold with universe-valued masks over the preceding level.
The shared proofs take the actual level of the tree. Keep the public
signatures here for clients that use the original universe convention. -/
set_option maxRecDepth 4600
set_option maxHeartbeats 720000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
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

private theorem language [WithComputation] [Deep i] (h : Syntax E i C T s) :
    Unified.Width.Syntax E (i+1) (widthDisplay i C) T (operations s) :=
  ⟨⟨marksAt h.content,fun r a => slotsAt (h.content.wk r) a⟩,
    h.syntaxTy,h.deny,h.meet,h.each⟩

private theorem interpretation [WithComputation] [Deep i] (h : Logic E i C T s M D) :
    Unified.Width.Logic E (i+1) (widthDisplay i C) T (operations s) M D :=
  ⟨language h.syntaxAt,h.site,h.fixed,h.deny,h.meet,h.each⟩

abbrev Express (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X) :=
  Unified.Width.SameLevel.Express E (i+1) T M D
abbrev Rows (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X) :=
  Unified.Width.SameLevel.Rows E (i+1) T M D

section
variable (h : Logic E i C T s M D)
include h

theorem Express.atom (x₀ : TermAt E x T) : Express E i T M D x (Mahlo.Place.right D x) :=
  ⟨x₀,h.fixed (.refl _) x₀,fun _ _ => Iff.rfl⟩
end

variable {U V : Strip X}
def universal (i : Nat) (C T : Obj X) (s : Ops X) (I : Obj X) (U : Strip X) :=
  Unified.Width.SameLevel.universal (i+1) (widthDisplay i C) T (operations s) I U

theorem allRead [WithComputation] [Deep i] (h : Logic E i C T s M D) (k : TermAt E I (Marks i C)) (p : Rows E i T M D (Slots i C I) U G) :
    Express E i T M D (universal i C T s I U) (gather (Slots i C I) G) :=
  Unified.Width.SameLevel.allRead (interpretation h) k p

variable [r : Recipes]
local instance : Unified.Kit := Unified.upper r

def signs (i : Nat) (C T y : Obj X) :=
  Unified.Width.SameLevel.signs (i+1) (widthDisplay i C) T y
def equal (i : Nat) (C T : Obj X) (s : Ops X) (x y : Obj X) :=
  Unified.Width.SameLevel.equal (i+1) (widthDisplay i C) T (operations s) x y
def related (i : Nat) (C T : Obj X) (s : Ops X) (x y : Obj X) : Strip X :=
  Unified.Width.SameLevel.related (i+1) (widthDisplay i C) T (operations s) x y
def member (i : Nat) (C T : Obj X) (s : Ops X) (x y : Obj X) :=
  Unified.Width.SameLevel.member (i+1) (widthDisplay i C) T (operations s) x y
def similar (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :=
  Unified.Width.SameLevel.similar (i+1) (widthDisplay i C) T (operations s) D x y
def belongs (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :=
  Unified.Width.SameLevel.belongs (i+1) (widthDisplay i C) T (operations s) D x y
def lights (i : Nat) (C T : Obj X) (D : Grid X) (x : Obj X) :=
  Unified.Width.SameLevel.lights (i+1) (widthDisplay i C) T D x
def pairs (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :
    Mahlo.Place.Matrix X :=
  Unified.Width.SameLevel.pairs (i+1) (widthDisplay i C) T (operations s) D x y
def neighbors (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :
    Grid X :=
  Unified.Width.SameLevel.neighbors (i+1) (widthDisplay i C) T (operations s) D x y
def lit (i : Nat) (C T : Obj X) (D : Grid X) (x a : Obj X) :=
  Unified.Width.SameLevel.lit (i+1) (widthDisplay i C) T D x a

def Earlier (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (x : Obj X) (H : Grid X) :=
  Unified.Width.SameLevel.Earlier E (i+1) (widthDisplay i C) T M x H
theorem Earlier.pull (p : Earlier E i C T M x H) (r : Arrow L E m) :
    Earlier L i (C ∘ m) (T ∘ m) (M.to m) (x ∘ m) (H ∘ m) :=
  Unified.Width.SameLevel.Earlier.pull p r

abbrev SubsetAt (E : Base X) (i : Nat) (C T : Obj X) (s : Ops X) (M : Room X)
    (D : Grid X) (x y w : Obj X) :=
  Unified.Width.SameLevel.SubsetAt E (i+1) (widthDisplay i C) T (operations s) M D x y w

variable [WithTrees] [WithComputation] [Deep i]

theorem equalAt (h : Syntax E i C T s) (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) :
    TermAt E (equal i C T s x y) T :=
  Unified.Width.SameLevel.equalAt (language h) p q

theorem memberAt (h : Syntax E i C T s) (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) :
    TermAt E (member i C T s x y) T :=
  Unified.Width.SameLevel.memberAt (language h) p q

theorem openMotive [Layered.Fits j] (h : Logic E i C T s M D)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
      TermAt L y (Tree i (C ∘ m) (T ∘ m)) →
      Mahlo.Place.Fits L (M.to m) j (Mahlo.Place.right (H ∘ m) y))
    (x₀ : TermAt E x (Tree i C T)) (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (Tree i (C ∘ m) (T ∘ m)) → Here L (M.to m) v →
      Earlier L i (C ∘ m) (T ∘ m) (M.to m) y (H ∘ m) →
      Has L (Mahlo.Place.right (H ∘ m) y) v) : Has E (Mahlo.Place.right H x) w :=
  letI := Unified.fitsOutput j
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

theorem table : Table E M (i+1) (i+1) (items i C T x) (items i C T y)
    (lights i C T D x) (lights i C T D y) (pairs i C T s D x y) :=
  Unified.Width.SameLevel.table (interpretation h) p q

theorem matchesAt (w₀ : Here E M w) :
    Has E (similar i C T s D x y) w ↔
    Has E (compareAt (i+1) M (items i C T x) (items i C T y)
      (lights i C T D x) (lights i C T D y) (pairs i C T s D x y)) w :=
  Unified.Width.SameLevel.matchesAt (interpretation h) p q w₀

theorem neighborsAt :
    Rows E i T M D (items i C T y) (related i C T s x y) (neighbors i C T s D x y) :=
  Unified.Width.SameLevel.neighborsAt (interpretation h) p q

theorem contains (w₀ : Here E M w) :
    Has E (belongs i C T s D x y) w ↔ Has E (someAt M (items i C T y)
      (guardPair (i+1) (lights i C T D y) (neighbors i C T s D x y))) w :=
  Unified.Width.SameLevel.contains (interpretation h) p q w₀

theorem similarAt : Fixed E M (i+1) (similar i C T s D x y) :=
  Unified.Width.SameLevel.similarAt (interpretation h) p q

theorem belongsAt : Fixed E M (i+1) (belongs i C T s D x y) :=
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

end Annotated.Layered.StableTest.Width.SameLevel
