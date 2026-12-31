module

public import IIR.ReflectionTruth.Restriction

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3000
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

omit [Book] [Recipes] [WithTrees] in
theorem direct (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x y : Obj X) :
    oriented i j F M D false x y = similar i j F M D x y := rfl
omit [Book] [Recipes] [WithTrees] in
theorem reverseView (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x y : Obj X) :
    oriented i j F M D true x y = similar i j F M D y x := rfl

omit [Book] [WithTrees] in
theorem mapCells (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x y : Obj X) (m : Y → X) :
    cells i j F M D x y ∘ m =
      cells i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := rfl

omit [Book] [WithTrees] in
theorem mapLantern (i : Nat) (F : Obj X) (D : Deck X) (x : Obj X) (m : Y → X) :
    lantern i F D x ∘ m = lantern i (F ∘ m) (D ∘ m) (x ∘ m) := rfl

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem leftChoice [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (a₀ : TermAt E a (Ix i F x))
    (h₁ : Has E (lookupAt i j F M D₀ false (below i F x a) y) w) :
    Has E (someAt M (Ix i F y)
      (guardPair j (lantern i F D₀ y) (slice (cells i j F M D₀ x y) a))) w := by
  let p := s.table x₀ y₀
  refine s.seek (rev := false) (s.core.sub x₀ a₀) y₀ w₀ (p.any a₀) h₁ ?_
  intro Z K n t b e t₀ _ b₀ f₀ e₀
  rw [direct, mapBelow] at e₀
  exact chooseBelow p a₀ e t₀ b₀ f₀ e₀

theorem rightChoice [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (b₀ : TermAt E b (Ix i F y))
    (h₂ : Has E (lookupAt i j F M D₀ true (below i F y b) x) w) :
    Has E (someAt M (Ix i F x)
      (guardPair j (lantern i F D₀ x) (slice (turn (cells i j F M D₀ x y)) b))) w := by
  let p := (s.table x₀ y₀).switch
  refine s.seek (rev := true) (s.core.sub y₀ b₀) x₀ w₀ (p.any b₀) h₂ ?_
  intro Z K n t a e t₀ _ a₀ f₀ e₀
  rw [reverseView, mapBelow] at e₀
  exact chooseBelow p b₀ e t₀ a₀ f₀ e₀

theorem fromChildren [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h₁ : Matched E i j F M D₀ false x y w)
    (h₂ : Matched E i j F M D₀ true y x w) :
    Has E (similar i j F M D₀ x y) w := by
  let p := s.table x₀ y₀
  refine (s.unfoldPair x₀ y₀ w₀).mpr ((p.bothWays w₀).mpr
    ⟨p.write w₀ ?_,p.switch.write w₀ ?_⟩)
  · intro Y L m v a r v₀ z a₀ u₀
    rw [mapCells, mapLantern]
    exact (s.pull r).leftChoice (x₀.pull r) (y₀.pull r) v₀ a₀ (h₁ r v₀ z a₀ u₀)
  · intro Y L m v b r v₀ z b₀ u₀
    rw [mapTurn, mapCells, mapLantern]
    exact (s.pull r).rightChoice (x₀.pull r) (y₀.pull r) v₀ b₀ (h₂ r v₀ z b₀ u₀)

theorem criterion [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔
    Matched E i j F M D₀ false x y w ∧ Matched E i j F M D₀ true y x w := by
  refine ⟨fun q => ⟨?_,?_⟩,fun q => s.fromChildren x₀ y₀ w₀ q.1 q.2⟩
  · intro Y L m v a r v₀ z a₀ u₀
    exact (s.pull r).forward (x₀.pull r) (y₀.pull r) v₀
      ((s.similarAt x₀ y₀).move r (w₀.pull r) v₀ z (q.pull r)) a₀ u₀
  · intro Y L m v b r v₀ z b₀ u₀
    exact (s.pull r).backward (x₀.pull r) (y₀.pull r) v₀
      ((s.similarAt x₀ y₀).move r (w₀.pull r) v₀ z (q.pull r)) b₀ u₀

end Sense

end VTree.DomainTests
end Annotated.Layered.Mahlo

section
/-! Prove reflexivity of name equality at all positions by induction on the left tree.
Each child is a member of its parent once its guard holds. -/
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

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

def diagonal (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) : Grid X :=
  fun q x => similar i j F M D (hold x) (hold x) q

theorem diagonalBatch [Deep i] [Layered.Fits j] :
    Batch E M (i+1) j (Name i F) (diagonal i j F M D₀) :=
  ⟨s.core.namesTy,fun r z => (s.pull r).similarAt z z⟩

theorem selfStep [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (diagonal i j F M D₀)) :
    Has E (similar i j F M D₀ x x) w := by
  refine s.fromChildren x₀ x₀ w₀ ?_ ?_
  · intro Y L m v a r v₀ _ a₀ k₀
    let z := x₀.pull r
    let u := s.pull r
    exact u.offer (rev := false) (u.core.sub z a₀) z v₀ a₀ k₀ (p r v₀ a₀)
  · intro Y L m v a r v₀ _ a₀ k₀
    let z := x₀.pull r
    let u := s.pull r
    exact u.offer (rev := true) (u.core.sub z a₀) z v₀ a₀ k₀ (p r v₀ a₀)

theorem self [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x x) w :=
  everyWorld s.core.syntaxTy s.core.site (H := diagonal i j F M D₀) s.diagonalBatch x₀ w₀
    fun r y₀ v₀ h => (s.pull r).selfStep y₀ v₀ h

theorem given [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a (Ix i F x)) (r₀ : Has E (visible i F D₀ x a) w) :
    Has E (member i j F M D₀ (below i F x a) x) w :=
  s.offer (rev := false) (s.core.sub x₀ a₀) x₀ w₀ a₀ r₀ (s.self (s.core.sub x₀ a₀) w₀)

theorem byMember [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (r₀ : Fixed E M l R₀)
    (h : Has E (member i j F M D₀ x y) w)
    (u₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      TermAt L b (Ix i (F ∘ m) (y ∘ m)) →
      Has L (visible i (F ∘ m) (D₀ ∘ m) (y ∘ m) b) v →
      Has L (similar i j (F ∘ m) (M.to m) (D₀ ∘ m) (x ∘ m)
        (below i (F ∘ m) (y ∘ m) b)) v → Has L (R₀ ∘ m) v) : Has E R₀ w :=
  s.seek (rev := false) x₀ y₀ w₀ r₀ h u₀

end Sense
end VTree.DomainTests

end Annotated.Layered.Mahlo

/-! Prove symmetry of name equality in the recursive direction of the original matrix.
Apply the induction hypothesis only upon reaching the corresponding left and right
children. -/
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

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

def exchangeRow (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x : Obj X) : Grid X :=
  fun q y => arrowTo j M (similar i j F M D x (hold y))
      (similar i j F M D (hold y) x) q

def invertRows (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) : Grid X :=
  fun q x => gather (Name i F) (exchangeRow i j F M D (hold x)) q

theorem exchangeAt [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) :
    Batch E M (i+1) j (Name i F) (exchangeRow i j F M D₀ x) :=
  ⟨s.core.namesTy,fun r y₀ =>
    let u := s.pull r
    let z := x₀.pull r
    u.core.site.arrow (u.similarAt z y₀) (u.similarAt y₀ z)⟩

theorem invertAt [Layered.Fits j] [Deep i] :
    Batch E M (i+1) (max (i+1) j) (Name i F) (invertRows i j F M D₀) :=
  ⟨s.core.namesTy,fun r y₀ => ((s.pull r).exchangeAt y₀).valid (s.core.site.pull r)⟩

theorem useSwap [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (u₀ : Has E (Place.right (invertRows i j F M D₀) x) w)
    (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w :=
  s.core.site.arrive (s.similarAt x₀ y₀) (s.similarAt y₀ x₀) w₀
    ((s.exchangeAt x₀).apply w₀ u₀ y₀) h

omit [Book] [WithTrees] s in
theorem lookupPull (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (rev : Bool)
    (x y : Obj X) (m : Y → X) :
    lookupAt i j F M D rev x y ∘ m =
      lookupAt i j (F ∘ m) (M.to m) (D ∘ m) rev (x ∘ m) (y ∘ m) := rfl

omit [Book] [WithTrees] s in
theorem invertPull (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (m : Y → X) :
    invertRows i j F M D ∘ m = invertRows i j (F ∘ m) (M.to m) (D ∘ m) := rfl

theorem swapAt [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Earlier E i F M x (invertRows i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w := by
  let k := (s.criterion x₀ y₀ w₀).mp h
  refine s.fromChildren y₀ x₀ w₀ ?_ ?_
  · intro Y L m v b r v₀ z b₀ g₀
    let u := s.pull r
    let c := u.core.sub (y₀.pull r) b₀
    refine u.seek (rev := true) c (x₀.pull r) v₀ (u.lookup false c (x₀.pull r))
      (k.2 r v₀ z b₀ g₀) ?_
    intro Z K n t a e t₀ _ a₀ f₀ h₀
    let r' := r.comp e
    let d' := s.pull r'
    let b' := c.pull e
    let x' := x₀.pull r'
    let g := p r' t₀ a₀
    rw [invertPull] at g
    rw [lookupPull]
    rw [reverseView] at h₀
    let j' := d'.useSwap (d'.core.sub x' a₀) b' t₀ g h₀
    exact d'.offer (rev := false) b' x' t₀ a₀ f₀ j'
  · intro Y L m v a r v₀ z a₀ g₀
    let u := s.pull r
    let c := u.core.sub (x₀.pull r) a₀
    refine u.seek (rev := false) c (y₀.pull r) v₀ (u.lookup true c (y₀.pull r))
      (k.1 r v₀ z a₀ g₀) ?_
    intro Z K n t b e t₀ _ b₀ f₀ h₀
    let r' := r.comp e
    let d' := s.pull r'
    let a' := c.pull e
    let y' := y₀.pull r'
    let g := p r' t₀ (a₀.pull e)
    rw [invertPull] at g
    have eq : below i (F ∘ m) (x ∘ m) a ∘ n =
        below i (F ∘ (m ∘ n)) (x ∘ (m ∘ n)) (a ∘ n) := mapBelow i (F ∘ m) (x ∘ m) a n
    rw [← eq] at g
    rw [lookupPull]
    rw [direct] at h₀
    let j' := d'.useSwap a' (d'.core.sub y' b₀) t₀ g h₀
    exact d'.offer (rev := true) a' y' t₀ b₀ f₀ j'

theorem exchangeStep [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (invertRows i j F M D₀)) :
    Has E (Place.right (invertRows i j F M D₀) x) w := by
  refine (s.exchangeAt x₀).bring w₀ ?_
  intro Y L m y r y₀
  let c := s.pull r
  let t₀ := x₀.pull r
  refine c.core.site.produce (c.similarAt t₀ y₀) (c.similarAt y₀ t₀) (w₀.pull r) ?_
  intro Z K n v e v₀ _ h
  let r' := r.comp e
  exact (s.pull r').swapAt (x₀.pull r') (y₀.pull e) v₀ (p.pull r') h

theorem sym [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w := by
  refine s.useSwap x₀ y₀ w₀ (everyWorld s.core.syntaxTy s.core.site s.invertAt x₀ w₀ ?_) h
  intro Y L m v w r v₀ c₀ e₀
  exact (s.pull r).exchangeStep v₀ c₀ e₀

end Sense
end VTree.DomainTests

end Annotated.Layered.Mahlo

end

section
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

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem inverseMember [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (member i j F M D₀ x y) w) :
    Has E (lookupAt i j F M D₀ true x y) w := by
  refine s.byMember x₀ y₀ w₀ (s.lookup true x₀ y₀) h ?_
  intro Y L m v b r v₀ _ b₀ f₀ k₀
  let d := s.pull r
  let h' := d.sym (x₀.pull r) (d.core.sub (y₀.pull r) b₀) v₀ k₀
  exact d.offer (rev := true) (x₀.pull r) (y₀.pull r) v₀ b₀ f₀ h'

theorem byExtent [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Matched E i j F M D₀ false x y w)
    (q : Matched E i j F M D₀ false y x w) : Has E (similar i j F M D₀ x y) w := by
  refine s.fromChildren x₀ y₀ w₀ p ?_
  intro Y L m v b r v₀ u₀ b₀ f₀
  let d := s.pull r
  exact d.inverseMember (d.core.sub (y₀.pull r) b₀) (x₀.pull r) v₀ (q r v₀ u₀ b₀ f₀)

theorem meaning [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔
      Matched E i j F M D₀ false x y w ∧ Matched E i j F M D₀ false y x w :=
  ⟨fun h => ⟨((s.criterion x₀ y₀ w₀).mp h).1,
    ((s.criterion y₀ x₀ w₀).mp (s.sym x₀ y₀ w₀ h)).1⟩,
    fun h => s.byExtent x₀ y₀ w₀ h.1 h.2⟩

def triangle (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x y z w : Obj X) :=
  line (atW (similar i j F M D x y) w)
    (line (atW (similar i j F M D x z) w) (atW (similar i j F M D y z) w))
def wedge (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x y w : Obj X) :=
  prod (Name i F)
    (triangle i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next x) (next y) Prod.snd (next w))
def allTwo (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x w : Obj X) :=
  prod (Name i F) (wedge i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next x) Prod.snd (next w))
def triangles (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) : Grid X :=
  fun q x w => allTwo i j F M D (hold x) (hold w) q

omit [WithTrees] in
theorem triangleAt [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w) :
    Form E (triangle i j F M D₀ x y z w) j :=
  (funSpace ((s.similarAt x₀ y₀).typed.use w₀)
    (funSpace ((s.similarAt x₀ z₀).typed.use w₀)
      ((s.similarAt y₀ z₀).typed.use w₀))).level (by omega)

theorem wedgeAt [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Form E (wedge i j F M D₀ x y w) (max (i+1) j) := by
  let r := s.core.namesTy.drop
  exact makePi s.core.namesTy ((s.pull r).triangleAt (x₀.pull r) (y₀.pull r) s.core.namesTy.var (w₀.pull r))

theorem trianglesAt [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Form E (atW (Place.right (triangles i j F M D₀) x) w) (max (i+1) j) := by
  let r := s.core.namesTy.drop
  exact (makePi s.core.namesTy ((s.pull r).wedgeAt (x₀.pull r) s.core.namesTy.var
    (w₀.pull r))).level (by omega)

theorem useTriangle [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Has E (Place.right (triangles i j F M D₀) x) w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Has E (similar i j F M D₀ y z) w := by
  let n := s.core.namesTy
  let r := n.drop
  let u := s.pull r
  let a := x₀.pull r
  let b := y₀.pull r
  let d := w₀.pull r
  let q := Able.atPoint n (u.wedgeAt a n.var d) p y₀
  let c := Able.atPoint n (u.triangleAt a b n.var d) q z₀
  let e := (s.similarAt x₀ z₀).typed.use w₀
  let f := (s.similarAt y₀ z₀).typed.use w₀
  exact (Able.arg c ((s.similarAt x₀ y₀).typed.use w₀) (funSpace e f) h).arg e f k

end Sense
end VTree.DomainTests

end Annotated.Layered.Mahlo

/-! Induct on the middle name and retain the witnesses from both comparisons. The
child reached in the first comparison is exactly the one needed for induction in the
second. -/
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

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

omit [WithTrees] [Book] s in
theorem memberPull (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (x y : Obj X) (m : Y → X) :
    member i j F M D x y ∘ m =
      member i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := rfl

omit [WithTrees] [Book] s in
theorem trianglePull (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (m : Y → X) :
    triangles i j F M D ∘ m = triangles i j (F ∘ m) (M.to m) (D ∘ m) := rfl

theorem matchHere [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w)
    (b₀ : TermAt E b (Ix i F y)) (g₀ : Has E (visible i F D₀ y b) w) :
    Has E (member i j F M D₀ (below i F y b) z) w := by
  let c₀ := s.core.sub y₀ b₀
  let q := s.memberAt c₀ z₀
  refine s.seek (rev := true) c₀ x₀ w₀ q (s.backward x₀ y₀ w₀ h b₀ g₀) ?_
  intro Y L m v a r v₀ l₀ a₀ t₀ e₀
  let d := s.pull r
  let e := d.core.sub (x₀.pull r) a₀
  let z' := z₀.pull r
  let k' := (s.similarAt x₀ z₀).move r (w₀.pull r) v₀ l₀ (k.pull r)
  let h' := d.forward (x₀.pull r) z' v₀ k' a₀ t₀
  refine d.byMember e z' v₀ (q.pull r) h' ?_
  intro Z K n u c l u₀ e' c' g' f'
  let r' := r.comp l
  let d' := s.pull r'
  let j' := z₀.pull r'
  let y' := c₀.pull r'
  let a' := e.pull l
  let h₁ := (d.similarAt e (c₀.pull r)).move l (v₀.pull l) u₀ e' (e₀.pull l)
  let prior := p r' u₀ (a₀.pull l)
  rw [trianglePull] at prior
  let h₂ := d'.useTriangle a' y' (d'.core.sub j' c') u₀ prior h₁ f'
  rw [memberPull,memberPull]
  exact d'.offer (rev := false) y' j' u₀ c' g' h₂

theorem viaMiddle [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Matched E i j F M D₀ false y z w := by
  intro Y L m v b r v₀ n b₀ g₀
  let h' := (s.similarAt x₀ y₀).move r (w₀.pull r) v₀ n (h.pull r)
  let k' := (s.similarAt x₀ z₀).move r (w₀.pull r) v₀ n (k.pull r)
  exact (s.pull r).matchHere (x₀.pull r) (y₀.pull r) (z₀.pull r) v₀
    (p.pull r) h' k' b₀ g₀

theorem checkedHere [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀)) :
    Able E (triangle i j F M D₀ x y z w) := by
  let c := (s.similarAt x₀ y₀).typed.use w₀
  let d := (s.similarAt x₀ z₀).typed.use w₀
  let e := (s.similarAt y₀ z₀).typed.use w₀
  refine assumeAt c (funSpace d e) ?_
  intro Y L m r h
  refine assumeAt (d.wk r) (e.wk r) ?_
  intro Z K n t k
  let r' := r.comp t
  let u := s.pull r'
  let x' := x₀.pull r'
  let y' := y₀.pull r'
  let z' := z₀.pull r'
  let w' := w₀.pull r'
  exact u.byExtent y' z' w' (u.viaMiddle x' y' z' w' (p.pull r') (h.pull t) k)
    (u.viaMiddle x' z' y' w' (p.pull r') k (h.pull t))

theorem wedgeStep [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Earlier E i F M x (triangles i j F M D₀)) :
    Able E (wedge i j F M D₀ x y w) := by
  let r := s.core.namesTy.drop
  let u := s.pull r
  let x' := x₀.pull r
  let y' := y₀.pull r
  let w' := w₀.pull r
  exact Able.all s.core.namesTy (u.triangleAt x' y' s.core.namesTy.var w')
    (u.checkedHere x' y' s.core.namesTy.var w' (p.pull r))

theorem checkStep [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀)) :
    Has E (Place.right (triangles i j F M D₀) x) w := by
  let r := s.core.namesTy.drop
  let u := s.pull r
  let x' := x₀.pull r
  let w' := w₀.pull r
  exact Able.all s.core.namesTy (u.wedgeAt x' s.core.namesTy.var w')
    (u.wedgeStep x' s.core.namesTy.var w' (p.pull r))

theorem middle [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Has E (similar i j F M D₀ y z) w := by
  refine s.useTriangle x₀ y₀ z₀ w₀ (openMotive s.core.syntaxTy s.core.site (l := max (i+1) j)
    (H := triangles i j F M D₀) ?_ x₀ w₀ ?_) h k
  · intro Y L m a r a₀ Z K n v e v₀
    exact (s.pull (r.comp e)).trianglesAt (a₀.pull e) v₀
  · intro Y L m a v r a₀ v₀ e₀
    exact (s.pull r).checkStep a₀ v₀ e₀

theorem trans [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ y z) w) :
    Has E (similar i j F M D₀ x z) w :=
  s.middle y₀ x₀ z₀ w₀ (s.sym x₀ y₀ w₀ h) k

end Sense
end VTree.DomainTests

end Annotated.Layered.Mahlo

/-! Where the guards are visible, obtain extensionality and substitution in each
argument of membership at the same position and in the same type of worlds. The
conclusions are open proofs in the object calculus. -/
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

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem insert [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (b₀ : TermAt E b (Ix i F y))
    (h : Has E (visible i F D₀ y b) w)
    (h₀ : Has E (similar i j F M D₀ x (below i F y b)) w) :
    Has E (member i j F M D₀ x y) w :=
  s.offer (rev := false) x₀ y₀ w₀ b₀ h h₀

theorem changeMember [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (member i j F M D₀ x z) w) :
    Has E (member i j F M D₀ y z) w := by
  refine s.byMember x₀ z₀ w₀ (s.memberAt y₀ z₀) k ?_
  intro Y L m v b r v₀ l₀ b₀ g₀ h₀
  let t' := s.pull r
  let y' := y₀.pull r
  let z' := z₀.pull r
  let h' := (s.similarAt x₀ y₀).move r (w₀.pull r) v₀ l₀ (h.pull r)
  exact t'.insert y' z' v₀ b₀ g₀
    (t'.middle (x₀.pull r) y' (t'.core.sub z' b₀) v₀ h' h₀)

theorem changeSet [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ y z) w) (k : Has E (member i j F M D₀ x y) w) :
    Has E (member i j F M D₀ x z) w := by
  refine s.byMember x₀ y₀ w₀ (s.memberAt x₀ z₀) k ?_
  intro Y L m v b r v₀ l₀ b₀ g₀ h₀
  let t' := s.pull r
  let x' := x₀.pull r
  let z' := z₀.pull r
  let c := t'.core.sub (y₀.pull r) b₀
  let h' := ((s.criterion y₀ z₀ w₀).mp h).1 r v₀ l₀ b₀ g₀
  exact t'.changeMember c x' z' v₀ (t'.sym x' c v₀ h₀) h'

theorem replace [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (u₀ : TermAt E u (Name i F)) (v₀ : TermAt E v (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x u) w) (k : Has E (similar i j F M D₀ y v) w) :
    Has E (member i j F M D₀ x y) w ↔ Has E (member i j F M D₀ u v) w :=
  ⟨fun a => s.changeSet u₀ y₀ v₀ w₀ k (s.changeMember x₀ u₀ y₀ w₀ h a),
    fun a => s.changeSet x₀ v₀ y₀ w₀ (s.sym y₀ v₀ w₀ k)
      (s.changeMember u₀ x₀ v₀ w₀ (s.sym x₀ u₀ w₀ h) a)⟩

theorem extension [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L t (Name i (F ∘ m)) →
      (Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) t (x ∘ m)) v ↔
       Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) t (y ∘ m)) v) := by
  constructor
  · intro h Y L m v t r v₀ z t₀
    let u := s.pull r
    exact u.replace t₀ (x₀.pull r) t₀ (y₀.pull r) v₀ (u.self t₀ v₀)
      ((s.similarAt x₀ y₀).move r (w₀.pull r) v₀ z (h.pull r))
  · intro h
    refine s.byExtent x₀ y₀ w₀ ?_ ?_
    · intro Y L m v a r v₀ z a₀ k₀
      let u := s.pull r
      let c := x₀.pull r
      exact (h r v₀ z (u.core.sub c a₀)).mp (u.given c v₀ a₀ k₀)
    · intro Y L m v a r v₀ z a₀ k₀
      let u := s.pull r
      let c := y₀.pull r
      exact (h r v₀ z (u.core.sub c a₀)).mpr (u.given c v₀ a₀ k₀)

theorem conform [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : EqAt E x y (Name i F)) : Has E (similar i j F M D₀ x y) w :=
  by
    let n := s.core.namesTy
    let k := ((s.pull n.drop).similarAt n.var (y₀.pull n.drop)).typed.use (w₀.pull n.drop)
    exact (ObjectTrees.bothPaths n k y₀ x₀ (ObjectTrees.byRefl n y₀ x₀ h.rev)).mp (s.self y₀ w₀)

end Sense
end VTree.DomainTests

end Annotated.Layered.Mahlo

/-! W-induction on names yields set induction for a stable predicate invariant under
name equality. The whole motive must be expressible at a specified object level, which
may be as high as the name level or higher. -/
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

variable {H : Grid X}
def Respects (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Deck X) (H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v x y : Obj Y⦄, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) x y) v →
    Has L (Place.right (H ∘ m) x) v → Has L (Place.right (H ∘ m) y) v

def MemberStep (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Deck X) (H : Grid X) (x w : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v y : Obj Y⦄, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (M.to m) (D ∘ m) y (x ∘ m)) v →
    Has L (Place.right (H ∘ m) y) v

omit [WithTrees] in
theorem Respects.pull (c : Respects E i j F M D₀ H) (r : Arrow L E m) :
    Respects L i j (F ∘ m) (M.to m) (D₀ ∘ m) (H ∘ m) :=
  fun ⦃_ _ _ _ _ _⦄ e => c (r.comp e)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem immediate [Layered.Fits j] [Deep i] (p : Batch E M (i+1) d (Name i F) H) (c : Respects E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (prior : Earlier E i F M x H) :
    MemberStep E i j F M D₀ H x w := by
  intro Y L m v y r v₀ _ y₀ k₀
  refine (s.pull r).byMember y₀ (x₀.pull r) v₀ (p.item r y₀) k₀ ?_
  intro Z K n t a e t₀ _ a₀ _ k
  let r' := r.comp e
  let u := s.pull r'
  let z := u.core.sub (x₀.pull r') a₀
  exact c r' z (y₀.pull e) t₀ (u.sym (y₀.pull e) z t₀ k) (prior r' t₀ a₀)

theorem setInduction [Layered.Fits j] [Deep i] [Layered.Fits d] (p : Batch E M (i+1) d (Name i F) H) (c : Respects E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
      MemberStep L i j (F ∘ m) (M.to m) (D₀ ∘ m) (H ∘ m) y v →
      Has L (Place.right (H ∘ m) y) v) :
    Has E (Place.right H x) w :=
  everyWorld s.core.syntaxTy s.core.site p x₀ w₀ fun r y₀ v₀ k =>
    step r y₀ v₀ ((s.pull r).immediate (p.pull r) (c.pull r) y₀ k)

end Sense
end VTree.DomainTests

end Annotated.Layered.Mahlo

end
