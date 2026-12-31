module

public import IIR.MahloStep.Operators
public import IIR.Sites.Morphisms

@[expose] public section

set_option autoImplicit false

section
/-! Admission of every original bounded test at the first paid level.
Both the room and the counterexample environment are obtained from the test. -/
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]

open Guard Guard.Outer StableTest
variable [WithComputation] [Charged 0]

def Source (p : Scene) : Prop :=
  ∃ (X : Type) (E : Base X) (M : Room X) (s : Site E 0 M), ∃ d c G, ∃
    (a : Interpretation E 0 M ⟨M,d⟩ (Place.direct X) c G), ∃ v, ∃
    (t : Here E (c.room 0) v), p = scene (point s a t)

theorem start {n} (B : SetLogic.F n) (b : SetLogic.Matrix B) : Axis Source B := by
  intro close u e ρ h
  cases u with
  | mk X E i l M s w v x =>
    change i = 0 at e
    subst i
    let u : Tower.World := ⟨X,E,0,l,M,s,w,v,x⟩
    obtain ⟨d,c,G,a,v,t,f,η,g⟩ := enter u b ρ h
    exact f (close (scene (point s a t)) ⟨X,E,M,s,d,c,G,a,v,t,rfl⟩ η g)

end Annotated.Layered.Mahlo.VTree.ReflectionStep
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open StableTest
namespace First
open scoped Annotated.Layered.Nova.Paid
open Annotated.Layered.Nova.Upper
local instance account : Book := ledger 0 1
local instance payment : Charged 0 := ⟨Nat.zero_lt_succ 0⟩

theorem firstEntrance {n} (B : SetLogic.F n) (b : SetLogic.Matrix B) :
    @Axis n account topRecipes Annotated.Layered.Nova.Upper.available Source B := start B b

end First
end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

namespace Annotated.Layered.StableTest.Width.SameLevel

section
/-! For any initial field, construct in the object syntax a second family of names and
a transitive list containing the original domain. Keep the original guards without
assuming that they interpret all bounded formulas on the new names. -/
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo.VTree (Name Lit)
open Annotated.Layered.Mahlo.VTree.ReflectionStep (Point Source scene)
variable [Book] [Recipes] [WithTrees] [WithComputation]

def preserve (w : Point) := funOf w.F w.F Prod.snd
def entering (w : Point) :=
  Initial.liftAll w.i w.F w.F w.seed.val (preserve w)
def collected (w : Point) (b : Obj w.X) :=
  Initial.collect w.i w.F w.F w.seed.val (preserve w) b

theorem summit (w : Point) {b : Obj w.X} (h : TermAt w.base b w.F) :
    HoldsOver w.base w.i w.names (Initial.carrier w.i w.F) w.F b (entering w) (collected w b) := by
  intro Y L m r
  let f₀ := w.view.core.syntaxTy
  exact Initial.full f₀ w.seed.property f₀ (funLam f₀ f₀ f₀.var) h r

variable [Charged 0]

def Reached (p : StableTest.Scene) :=
  ∃ w : Point, p = scene w ∧ w.i = 0 ∧
    ∃ b : Obj w.X, Lit w.base w.F w.room (Annotated.Layered.Mahlo.VTree.DomainTests.marks w.deck) b ∧
    HoldsOver w.base w.i w.names (Initial.carrier w.i w.F) w.F b (entering w) (collected w b)

theorem reach {p : StableTest.Scene} (h : Source p) : Reached p := by
  obtain ⟨X,E,M,s,d,c,G,a,v,t,rfl⟩ := h
  let w := Annotated.Layered.Mahlo.VTree.ReflectionStep.point s a t
  let u := Annotated.Layered.Mahlo.VTree.ReflectionStep.pointLit s a t
  exact ⟨w,rfl,rfl,_,u,summit w u.typed⟩

end

section
/-! At every later open position, read the guard at any given coordinate of the list
of all names from the preceding domain. -/
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo.VTree (Lit)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree.DomainTests (marks)
open Annotated.Layered.Mahlo.VTree.ReflectionStep (Point Source scene)
variable [Book] [Recipes] [WithTrees] [WithComputation]

abbrev entries (w : Point) (b : Obj w.X) :=
  items w.i (Initial.carrier w.i w.F) w.F (collected w b)
abbrev gates (w : Point) (b : Obj w.X) {Y : Type} (m : Y → w.X) (z : Obj Y) :=
  gate w.i (Initial.carrier w.i w.F ∘ m) (w.F ∘ m) (collected w b ∘ m) z

def Visible (w : Point) (b : Obj w.X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t z : Obj Y}, Arrow L w.base m →
    Here L (w.room.to m) t → TermAt L z (entries w b ∘ m) →
    Has L (Mahlo.Place.right (marks w.deck ∘ m) (gates w b m z)) t

theorem visible (w : Point) {b : Obj w.X} (h : Lit w.base w.F w.room (marks w.deck) b) :
    Visible w b := by
  intro Y L m t z r g l
  let e := ((summit w h.typed r).exactAt l).1
  let j := (w.view.core.pull r).guardEq e.first e.second e g
  obtain ⟨f,u⟩ := h.on r g
  exact ⟨_,u.conv j.rev⟩

variable [Charged 0]
theorem enteringAt {p : StableTest.Scene} (h : Source p) :
    ∃ w : Point, p = scene w ∧ w.i = 0 ∧
      ∃ b : Obj w.X, Visible w b ∧
        HoldsOver w.base w.i w.names (Initial.carrier w.i w.F) w.F b (entering w) (collected w b) := by
  obtain ⟨w,r,l,b,m,n⟩ := reach h
  exact ⟨w,r,l,b,visible w m,n⟩

end

end Annotated.Layered.StableTest.Width.SameLevel

section
set_option maxRecDepth 3000

section
set_option maxHeartbeats 720000
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}
variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree.DomainTests
variable {I : Obj X}
open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Deck X} {o w : Obj X}
variable {N : Room X} {D₁ : Deck X} {φ e : Obj X} {π R₀ : Place.Row X}
variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

structure Regular (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (C : Matrix X) : Prop where
  interpret : Sense E i j F M D
  fixed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Fixed L (M.to m) j (holds (C ∘ m) x y)
  respect : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y u v w : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    TermAt L u (Name i (F ∘ m)) → TermAt L v (Name i (F ∘ m)) → Here L (M.to m) w →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) x u) w →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) y v) w →
    Has L (holds (C ∘ m) x y) w → Has L (holds (C ∘ m) u v) w

def belongs (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (a : Obj X) : Grid X :=
  fun r y => member i j F M D (hold y) a r

def accepted (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (C : Matrix X) (x b : Obj X) :=
  guardPair j (belongs i j F M D b) (slice C x)
def solves (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (C : Matrix X) (x b : Obj X) :=
  someAt M (Name i F) (accepted i j F M D C x b)

def AllSolved (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (C : Matrix X) (a b w : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v x : Obj Y⦄, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L x (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (M.to m) (D ∘ m) x (a ∘ m)) v →
    Has L (solves i j (F ∘ m) (M.to m) (D ∘ m) (C ∘ m) x (b ∘ m)) v

namespace Regular
variable (p : Regular E i j F M D₀ C)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) : Regular L i j (F ∘ m) (M.to m) (D₀ ∘ m) (C ∘ m) :=
  ⟨p.interpret.pull r,fun v => p.fixed (r.comp v),fun v => p.respect (r.comp v)⟩

omit [WithTrees] in
theorem atPoint (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (holds C x y) := p.fixed (GeneralIIR.Tight.Section.Arrow.refl E) x₀ y₀

theorem choices [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) :
    Batch E M (i+1) j (Name i F) (accepted i j F M D₀ C x b) := by
  refine ⟨p.interpret.core.namesTy,?_⟩
  intro Y L m y r y₀
  let s := p.interpret.pull r
  exact s.core.site.meetAt (s.memberAt y₀ (b₀.pull r)) (p.fixed r (x₀.pull r) y₀)

theorem answered [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) :
    Fixed E M (max j (max (i+1) j)) (solves i j F M D₀ C x b) :=
  (p.choices x₀ b₀).anyRow p.interpret.core.site

theorem place [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) (w₀ : Here E M w)
    (y₀ : TermAt E y (Name i F)) (e : Has E (member i j F M D₀ y b) w)
    (f : Has E (holds C x y) w) : Has E (solves i j F M D₀ C x b) w :=
  (p.choices x₀ b₀).witness p.interpret.core.site w₀ y₀
    ((paired (p.interpret.memberAt y₀ b₀) (p.atPoint x₀ y₀) w₀).mpr ⟨e,f⟩)

theorem useChoice [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) (w₀ : Here E M w)
    (h : Has E (solves i j F M D₀ C x b) w) (k : Fixed E M d T)
    (t : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) y (b ∘ m)) v →
      Has L (holds (C ∘ m) (x ∘ m) y) v → Has L (T ∘ m) v) : Has E T w := by
  refine (p.choices x₀ b₀).obtainSome p.interpret.core.site k w₀ h ?_
  intro Y L m v y r v₀ z y₀ g
  let a := (p.interpret.pull r).memberAt y₀ (b₀.pull r)
  let w := (paired a (p.fixed r (x₀.pull r) y₀) v₀).mp g
  exact t r v₀ z y₀ w.1 w.2

end Regular

end VTree.DomainTests
end Annotated.Layered.Mahlo

end

section
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D G H : Grid X} {P Q π : Place.Row X}
variable {D₀ : Deck X}
namespace Bounded
open VTree.Bounded (Code Env change consChange)
variable {k : Nat} {ρ σ : Fin k → Obj X}

def binary (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (A : Code (k+2)) (ρ : Fin k → Obj X) : Matrix X :=
  fun r x y => val i j F M D A (SetLogic.cons (hold y) (SetLogic.cons (hold x) ρ)) r

omit [Book] [WithTrees] in
theorem binaryAt (A : Code (k+2)) (ρ : Fin k → Obj X) (x y : Obj X) :
    holds (binary i j F M D₀ A ρ) x y = val i j F M D₀ A (SetLogic.cons y (SetLogic.cons x ρ)) := by
  funext r
  refine agrees A (SetLogic.cons (hold (y r)) (SetLogic.cons (hold (x r)) ρ)) _ r ?_
  intro z
  cases z using Fin.cases with
  | zero => rfl
  | succ t => cases t using Fin.cases <;> rfl

omit [Book] [WithTrees] in
theorem binaryChange (A : Code (k+2)) (ρ : Fin k → Obj X) (m : Y → X) :
    binary i j F M D₀ A ρ ∘ m =
      binary i j (F ∘ m) (M.to m) (D₀ ∘ m) A (change ρ m) := by
  funext r x y
  have h := shiftVal (i:=i) (j:=j) (F:=F) (M:=M) (D₀:=D₀)
    A (SetLogic.cons (hold y) (SetLogic.cons (hold x) ρ)) m
  rw [consChange,consChange] at h
  exact congrFun h r

theorem regular [Layered.Fits j] [Deep i] (s : Sense E i j F M D₀) (A : Code (k+2)) (p : Env E i F ρ) :
    Regular E i j F M D₀ (binary i j F M D₀ A ρ) := by
  let v := semantics s A
  refine ⟨s,?_,?_⟩
  · intro Y L m x y r x₀ y₀
    rw [binaryChange,binaryAt]
    exact v.valid r (((p.pull r).more x₀).more y₀)
  · intro Y L m x y u z w r x₀ y₀ u₀ z₀ w₀ h d
    rw [binaryChange,binaryAt,binaryAt]
    let q := p.pull r
    exact v.cohere r ((q.more x₀).more y₀) ((q.more u₀).more z₀) w₀
      (((align q (s.pull r) w₀).more h).more d)

end Bounded

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {G H : Grid X} {P Q π : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}

namespace Sense
variable {l : Nat} {R₀ : Place.Row X}
variable (s : Sense E i j F M D) (p : Shows E i j F M (marks D) I H g z)
include s p

theorem put [Layered.Fits j] [Deep i] (w₀ : Here E M w) (a₀ : TermAt E a I) (h : Has E (Place.right H a) w) :
    Has E (member i j F M D (call I (Name i F) g a) z) w := by
  let c := p.field a₀
  let k := (p.atGate (GeneralIIR.Tight.Section.Arrow.refl E) w₀ a₀).mpr h
  exact s.insert (p.actual s.core a₀) p.code w₀ c k
    (s.conform (p.actual s.core a₀) (s.core.sub p.code c) w₀ (p.computeChild s.core a₀).rev)

theorem enter [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a I) (h : Has E (Place.right H a) w)
    (e₀ : Has E (similar i j F M D x (call I (Name i F) g a)) w) :
    Has E (member i j F M D x z) w :=
  s.changeMember (p.actual s.core a₀) x₀ p.code w₀ (s.sym x₀ (p.actual s.core a₀) w₀ e₀)
    (s.put p w₀ a₀ h)

theorem casesAt [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (q : Fixed E M l R₀) (h : Has E (member i j F M D x z) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (I ∘ m) →
      Has L (Place.right (H ∘ m) a) v →
      Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (call (I ∘ m) (Name i (F ∘ m)) (g ∘ m) a)) v →
      Has L (R₀ ∘ m) v) :
    Has E R₀ w := by
  refine s.byMember x₀ p.code w₀ q h ?_
  intro Y L m v a r v₀ z' a₀ b₀ h₀
  let d := s.pull r
  let p' := p.pull r
  let t := a₀.conv p'.index
  let c := p'.actual d.core t
  let u := d.core.sub p'.code a₀
  exact k r v₀ z' t ((p.atGate r v₀ t).mp b₀)
    (d.trans (x₀.pull r) u c v₀ h₀ (d.conform u c v₀ (p'.computeChild d.core t)))

end Sense

theorem Sense.atAll [Deep i] [Layered.Fits j] (s : Sense E i j F M D) (p : Lit E F M (marks D) t)
    (h : Form E I i) (u : TermAt E g (line I (Name i F)))
    (w₀ : Here E M w) (a₀ : TermAt E a I) :
    Has E (member i j F M D (call I (Name i F) g a) (plainFamily i F t I g)) w :=
  s.put (s.core.entire p h u) w₀ a₀ (yesAt E j w)

theorem Sense.each [Deep i] [Layered.Fits j] (s : Sense E i j F M D) (p : Lit E F M (marks D) t)
    (h : Form E I i) (u : TermAt E g (line I (Name i F)))
    (w₀ : Here E M w) (a₀ : TermAt E a I)
    (x₀ : TermAt E x (Name i F)) (r₀ : EqAt E (call I (Name i F) g a) x (Name i F)) :
    Has E (member i j F M D x (plainFamily i F t I g)) w := by
  let d := s.core.entire p h u
  exact s.enter d x₀ w₀ a₀ (yesAt E j w) (s.conform x₀ (d.actual s.core a₀) w₀ r₀.rev)

end

end Annotated.Layered.Mahlo.VTree.DomainTests

end

end

/-! The two concrete operations of the finite KP table have the same
indices as before. Their large truth values use the stored comparison. -/
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
open Place.Registry (pad up forget retract)
variable [Book] [Recipes] [WithTrees] {X Y Z : Type}
  {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
  {i j l : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {P Q π : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D)
include s

theorem pairedSide [Layered.Fits j] [Deep i] (p : Lit E F M (marks D) t)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (r : Bool) :
    Has E (member i j F M D (if r then x else y) (pairNames i F t x y)) w := by
  let b := bit E
  let k := s.core.namesTy
  let c := s.core.choicesAt x₀ y₀
  let a := sideAt E r
  let u := Registry.plus (j := i) b a
  let e := spreadBeta b k c u
  let d := arrowEq b k c.same (project b (one E i) u) (retract b a)
  have z : TermAt E (if r then x else y) (Name i F) := by
    cases r
    · exact y₀
    · exact x₀
  exact s.each p ((timesForm b (one E i)).level (Nat.zero_max _))
    (spreadAt b k c) w₀ u z ((e.thenEq d).thenEq (s.core.chooseNameBeta x₀ y₀ r))

theorem pairing [Layered.Fits j] [Deep i] (p : Lit E F M (marks D) t)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (member i j F M D x (pairNames i F t x y)) w ∧
      Has E (member i j F M D y (pairNames i F t x y)) w :=
  ⟨s.pairedSide p x₀ y₀ w₀ true,s.pairedSide p x₀ y₀ w₀ false⟩

theorem collected [Layered.Fits j] [Deep i] (p : Lit E F M (marks D) t) (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a (Ix i F x)) (b₀ : TermAt E b (Ix i F (below i F x a))) :
    Has E (member i j F M D (below i F (below i F x a) b) (unionName i F t x)) w := by
  let u := s.core.pairOfIndices x₀
  exact s.each p u.total (s.core.collectAt x₀) w₀ (u.join a₀ b₀) (s.core.sub (s.core.sub x₀ a₀) b₀)
    (u.flatBeta s.core.namesTy (s.core.grandAt x₀) a₀ b₀)

theorem unionBound [Deep i] [Layered.Fits j] (p : Lit E F M (marks D) t) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (member i j F M D y x) w) (k : Has E (member i j F M D z y) w) :
    Has E (member i j F M D z (unionName i F t x)) w := by
  let c := s.core.unionAt p x₀
  let q := s.memberAt z₀ c
  refine s.byMember y₀ x₀ w₀ q h ?_
  intro Y L m v a r v₀ e a₀ _ j₀
  let u := s.pull r
  let d := u.core.sub (x₀.pull r) a₀
  let k' := (s.memberAt z₀ y₀).move r (w₀.pull r) v₀ e (k.pull r)
  let k'' := u.changeSet (z₀.pull r) (y₀.pull r) d v₀ j₀ k'
  refine u.byMember (z₀.pull r) d v₀ (q.pull r) k'' ?_
  intro Z K n b t' l b₀ _ t₀ _ g₀
  let r' := r.comp l
  let u' := s.pull r'
  let d' := d.pull l
  rw [memberPull,memberPull,VTree.Sense.unionPull,VTree.Sense.unionPull]
  let m₀ := u'.core.sub d' t₀
  let z' := z₀.pull r'
  let m' := u'.sym z' m₀ b₀ g₀
  let l' := u'.collected (p.pull r') (x₀.pull r') b₀ (a₀.pull l) t₀
  exact u'.changeMember m₀ z'
    (u'.core.unionAt (p.pull r') (x₀.pull r')) b₀ m' l'

end Sense
end Annotated.Layered.Mahlo.VTree.DomainTests

/-! The parent witnesses pairing and union directly on names.
Only the point at which a conclusion is requested needs a true guard. -/
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Annotated.Layered.StableTest Annotated.Layered.StableTest.Rise
variable {w v : Point}

def Light (w : Point) : Prop :=
  ∃ t, Lit w.base w.F w.room (DomainTests.marks w.deck) t

omit [WithTrees] in
theorem Light.next (p : Light w) (a : Step w v) : Light v := by
  refine single a (fun v _ => Light v) ?_
  intro Y L m t r z _
  obtain ⟨u,b⟩ := p
  exact ⟨u ∘ m,b.pull r⟩

theorem pairs (p : Light w) : Pairs localDiagram w := by
  intro v a x y
  letI : Deep v.i := v.bound
  obtain ⟨u,b⟩ := p.next a
  let b₀ := v.view.core.pairedAt b x.property y.property
  exact ⟨⟨_,b₀⟩,v.view.pairing b x.property y.property v.here⟩

theorem overUnion (t : Obj w.X) (b : Lit w.base w.F w.room (DomainTests.marks w.deck) t) (x : w.D)
    (g : Step w v) (y z : v.D) (d : inside v y (send g x)) (e : inside v z y) :
    inside v z (send g ⟨_,w.view.core.unionAt b x.property⟩) := by
  revert y z d e
  refine single g (fun v f => ∀ y z, inside v y (f x) → inside v z y →
    inside v z (f ⟨_,w.view.core.unionAt b x.property⟩)) ?_
  intro Y L m a r u _ y z d e
  change Has L (DomainTests.member w.i (w.i+1) (w.F ∘ m) (w.room.to m) (w.deck ∘ m)
    z.val (unionName w.i w.F t x.val ∘ m)) a
  rw [VTree.Sense.unionPull]
  exact (w.view.pull r).unionBound (b.pull r) (x.property.pull r) y.property z.property u d e

theorem unions (p : Light w) : Unions localDiagram w := by
  intro v a x
  letI : Deep v.i := v.bound
  obtain ⟨u,b⟩ := p.next a
  refine ⟨⟨_,v.view.core.unionAt b x.property⟩,?_⟩
  intro t g y d s h z e
  exact overUnion u b x (.comp g h) (send h y) z (persist h d) e

end Annotated.Layered.Mahlo.VTree.ReflectionStep

/-! The precise input, retained through every reindexing. This gives
    one operation on raw terms, including under open natural recursion. -/
namespace Annotated.Layered.Hull.Actual
open Annotated.Write hiding U
open Annotated.Layered.Script
open _root_.Annotated.Layered.Mahlo (level hold line trivialMap flag flagType key keyType along next)
open _root_.Annotated.Layered.Mahlo.ObjectTrees (link)
open _root_.Annotated.Layered.Mahlo.Canopy (chain)
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

def outer (i : Nat) (O S x : Obj X) : Obj X :=
  fun z => (wire i (O z)).intro (S z) (star 0) (x z)
def send (i : Nat) (O W D A S t x : Obj X) : Obj X :=
  link i A (payload i (next O) (next W) (next D)
    (call (next A) (next (sig i O)) (next S) Prod.snd)) t x
def post (i : Nat) (O W D A S t x : Obj X) : Obj X :=
  link i (line A W) (payload i (next O) (next W) (next D)
    (call (next (line A O)) (next (sig i O)) (next S)
      (chain (next A) (next W) (next O) (next D) Prod.snd))) t x
def give (i : Nat) (O W D : Obj X) (Q : Family X) (t x : Obj X) : Obj X :=
  post i O W D (hold (unit i)) (funOf (line (hold (unit i)) O) (sig i O) (only i O Q))
    (funOf (hold (unit i)) W (next t)) x
def part (i : Nat) (O W D S R : Obj X) (b : Bool) (x : Obj X) : Obj X :=
  send i O W D (flag i) (select i O S R) (key i b) x

def Presents (E : Base X) (i : Nat) (O W D S x u : Obj X) : Prop :=
  TermAt E x (payload i O W D S) ∧ EqAt E (call (payload i O W D S) O (read i O W D S) x) u O

def Represents (E : Base X) (O W D x u : Obj X) : Prop :=
  TermAt E x W ∧ EqAt E (call W O D x) u O

variable [Deep i] [Charged i] [WithComputation]
theorem grant (o : Form E O (i+1)) (s : Sig E i O S)
    (q : Presents E i O (box i O S) (output i O S) S x u) :
    Represents E O (box i O S) (output i O S) (outer i O S x) u := by
  obtain ⟨k,e⟩ := q
  exact ⟨(core o).intro s (Script.sole E 0) k,
    ((core o).outLaw s (Script.sole E 0) k).thenEq e⟩

section
variable (p : Marked E i O W D)
include p

omit [Charged i] in
theorem leaf (h : TermAt E u O) : Presents E i O W D (endSig i O u) (hold (star i)) u := by
  let j := Script.sole E 0
  let k := (Script.sole E i).conv (p.endEq j h j).rev
  exact ⟨k,p.evalEnd j j h k⟩

omit [Charged i] in
theorem recast (s : Sig E i O S) (r : Sig E i O R) (e : EqAt E S R (sig i O))
    (q : Presents E i O W D R x u) : Presents E i O W D S x u := by
  obtain ⟨k,z⟩ := q
  have o : Form E O (i+1) := p.outputs
  let h := typed o
  let d := p.pull h.drop
  have a : Sig h.bind i (O ∘ Prod.fst) Prod.snd := h.var
  let b := shape d a
  let c := sameFill h b s r e
  let l := sameBody h (funSpace b (o.wk h.drop)) (value d a) s r e
  let t := k.conv c.rev
  exact ⟨t,(arrowAlong c o.same l t.same).thenEq z⟩

omit [Charged i] in
theorem sendAt (h : Form E A i) (s : TermAt E S (line A (sig i O)))
    (t₀ : TermAt E t A) (q : Presents E i O W D (call A (sig i O) S t) x u) :
    Presents E i O W D (add i O A S) (send i O W D A S t x) u := by
  obtain ⟨x₀,e⟩ := q
  have o : Form E O (i+1) := p.outputs
  let d := p.pull h.drop
  let j := Script.sole E 0
  let k := use (h.wk h.drop) ((typed o).wk h.drop) (s.pull h.drop) h.var
  let r := shape d k
  let m := chooseType h r
  let c := letType h r t₀
  let v := x₀.conv c.rev
  let node := (pack h m t₀ v).conv (p.argEq h s j).rev
  let f₁ := (firstBeta h m t₀ v).rev
  let f₂ := ((secondBeta h m t₀ v).conv c).rev
  exact ⟨node,(p.evalArg j h s node).thenEq
    (resume p h s t₀ f₁ x₀ e f₂)⟩

omit [Charged i] in
theorem postAt (h : Form E A i) (s : TermAt E S (line (line A O) (sig i O)))
    (t₀ : TermAt E t (line A W)) (q : Presents E i O W D (call (line A O) (sig i O) S (Mahlo.Canopy.chain A W O D t)) x u) :
    Presents E i O W D (ask i O A S) (post i O W D A S t x) u := by
  obtain ⟨x₀,e⟩ := q
  have o : Form E O (i+1) := p.outputs
  let j := Script.sole E 0
  let m := trivialMap h
  let l := p.fields h m
  let d := p.pull l.drop
  let w := d.values (h.wk l.drop) (m.pull l.drop) l.var
  let r := shape d (use ((p.results h m).wk l.drop) ((typed o).wk l.drop) (s.pull l.drop) w)
  let k := chooseType l r
  let c := letType l r t₀
  let v := x₀.conv c.rev
  let node := (pack l k t₀ v).conv (p.recEq h m s j).rev
  let f₁ := answersEqual p h t₀ (firstBeta l k t₀ v).rev
  let f₂ := ((secondBeta l k t₀ v).conv c).rev
  exact ⟨node,(p.evalRec j h m s node).thenEq
    (resume p (p.results h m) s (p.values h m t₀) f₁ x₀ e f₂)⟩

omit [Charged i] in
theorem sendLam (h : Form E A i) (s : Sig h.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t A)
    (q : Presents E i O W D (fill Q t) x u) : Presents E i O W D (add i O A (funOf A (sig i O) Q)) (send i O W D A (funOf A (sig i O) Q) t x) u := by
  have o : Form E O (i+1) := p.outputs
  let v := typed o
  let k := funLam h v s
  exact sendAt p h k t₀ (recast p (use h v k t₀) (s.pull (t₀.insert h))
    (beta h (v.wk h.drop) s t₀) q)

omit [Charged i] in
theorem postLam (o : Form E O (i+1)) (h : Form E A i)
    (s : Sig (famTy o h).bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t (line A W))
    (q : Presents E i O W D (fill Q (Mahlo.Canopy.chain A W O D t)) x u) :
    Presents E i O W D (ask i O A (funOf (line A O) (sig i O) Q)) (post i O W D A (funOf (line A O) (sig i O) Q) t x) u := by
  let h₀ := famTy o h
  let v := typed o
  let k := funLam h₀ v s
  let z := readAll p h t₀
  exact postAt p h k t₀ (recast p (use h₀ v k z) (s.pull (z.insert h₀))
    (beta h₀ (v.wk h₀.drop) s z) q)

end

omit [Charged i] in
theorem respond (p : Marked E i O W D) (o : Form E O (i+1))
    (s : Sig o.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t W)
    (q : Presents E i O W D (fill Q (call W O D t)) x u) :
    Presents E i O W D (askOne i O Q) (give i O W D Q t x) u := by
  let h := one E i
  let m := p.fiber (Script.sole E 0)
  let n := p.inspect (Script.sole E 0)
  let l : TermAt E (funOf (hold (unit i)) W (t ∘ Prod.fst)) (line (hold (unit i)) W) := funLam h m (t₀.pull h.drop)
  let v := Script.sole E i
  let w := readAll p h l
  let z := use h o w v
  let e₁ := beta h (m.wk h.drop) (t₀.pull h.drop) v
  let e₂ := arrowEq m o n.same (use h m l v) e₁
  let d := use (m.wk h.drop) (o.wk h.drop) (n.pull h.drop)
    (use (h.wk h.drop) (m.wk h.drop) (l.pull h.drop) h.var)
  let e₃ := (beta h (o.wk h.drop) d v).thenEq e₂
  let b := point p t₀
  let e := sameBody o ((typed o).wk o.drop) s z b e₃
  let f := recast p (s.pull (z.insert o)) (s.pull (b.insert o)) e q
  exact postLam (Q := only i O Q) p o h (atOne o s) l f

section
variable (o : Form E O (i+1)) (s : Sig E i O S) (r : Sig E i O R)
include o s r

omit [Charged i] in
theorem inject (p : Marked E i O W D) (b₀ : Bool)
    (q : Presents E i O W D (if b₀ then S else R) x u) :
    Presents E i O W D (join i O S R) (part i O W D S R b₀ x) u := by
  let k := keyType E i b₀
  let v := selectType o s r
  have y : Sig E i O (if b₀ then S else R) := by cases b₀ <;> assumption
  exact sendAt p (flagType E i) v k (recast p (use (flagType E i) (typed o) v k) y
    (chosen o s r b₀) q)

end

end Annotated.Layered.Hull.Actual

/-! Encode all predecessors in the small carrier. The signature takes
    the original n as an ordinary parameter before reading the previous output. -/
namespace Annotated.Layered.Wide.Raise
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo (next hold line level)
open Annotated.Layered.Hull
open Annotated.Layered.Hull.Actual
variable [Book] {X Y : Type} {E : Base X} {L : Base Y}
variable {O W D S A n t z : Obj X} {s : Success X}

abbrev N : Obj X := K Counting.ℕᵢ

def operation (O : Obj X) (s : Success X) : Family (X × Term) :=
  fun q => endSig 0 (next (next O)) (fun u => s u.1.1 u.1.2 u.2) q

def rightSide (O : Obj X) (s : Success X) : Family X :=
  askOne 0 (next O) (operation O s)

def empty (O z : Obj X) := endSig 0 O z
def more (O : Obj X) (s : Success X) :=
  add 0 O N (funOf N (sig 0 O) (rightSide O s))
def plan (O z : Obj X) (s : Success X) := join 0 O (empty O z) (more O s)
def domain (O z : Obj X) (s : Success X) := box 0 O (plan O z s)
def readout (O z : Obj X) (s : Success X) := output 0 O (plan O z s)

variable [WithComputation]
variable (o : Form E O 1) (c : Course E 1 (next O) z s)
include o c

theorem operationAt :
    Sig ((o.wk (nat E).drop).bind) 0 (next (next O)) (operation O s) := by
  let a := nat E
  let b := o.wk a.drop
  exact stop (b.wk b.drop)
    (c.forward (a.drop.comp b.drop) (a.var.pull b.drop) b.var)

theorem sideAt : Sig (nat E).bind 0 (next O) (rightSide O s) :=
  request (o.wk (nat E).drop) (operationAt o c)

theorem emptyAt : Sig E 0 O (empty O z) := stop o c.begin

theorem moreAt : Sig E 0 O (more O s) := addLam o (nat E) (sideAt o c)

theorem planAt : Sig E 0 O (plan O z s) :=
  combine o (emptyAt o c) (moreAt o c)

variable [Charged 0]
theorem ready : Marked E 0 O (domain O z s) (readout O z s) :=
  marked o (planAt o c)

theorem small : Form E (domain O z s) 0 :=
  (ready o c).fiber (Script.sole E 0)

end Annotated.Layered.Wide.Raise
