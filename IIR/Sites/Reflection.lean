module

public import IIR.Sites.ChangeOfWorld

@[expose] public section

set_option autoImplicit false

/-! Express equality of old names by two universal implications over the original
indices. After translation, the same indices suffice for extensional equality of the
full new names. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

def admitted (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) : Grid X :=
  fun q a => member i j F M D (below i F x (hold a)) y q

def admittedAbove (i j : Nat) (F O : Obj X) (N : Room X)
    (D : Grid X) (e x y : Obj X) : Grid X :=
  fun q a => member (i+1) j O N D (call (Name i F) (Name (i+1) O) e (below i F x (hold a))) (call (Name i F) (Name (i+1) O) e y) q

def respects (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  pledge j M (Ix i F x) (lantern i F D x) (admitted i j F M D x y)

def respectsAbove (i j : Nat) (F O : Obj X) (N : Room X) (D : Grid X) (φ e x y : Obj X) :=
  pledge j N (Ix i F x) (exposed i F O D φ x) (admittedAbove i j F O N D e x y)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem admissions [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E M i j (Ix i F x) (admitted i j F M D₀ x y) :=
  ⟨size s.syntaxTy x₀,fun r a₀ =>
    (s.pull r).memberAt ((s.pull r).sub (x₀.pull r) a₀) (y₀.pull r)⟩

theorem respectAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (respects i j F M D₀ x y) :=
  s.site.pledges (s.lights x₀) (s.admissions x₀ y₀) s.width

theorem byTerms [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (both j (respects i j F M D₀ x y) (respects i j F M D₀ y x)) w ↔
      Has E (similar i j F M D₀ x y) w :=
  (paired (s.respectAt x₀ y₀) (s.respectAt y₀ x₀) w₀).trans
    ((and_congr (s.site.duty (s.lights x₀) (s.admissions x₀ y₀) w₀)
      (s.site.duty (s.lights y₀) (s.admissions y₀ x₀) w₀)).trans (s.meaning x₀ y₀ w₀).symm)
end Sense

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem liftedRows [Deep (i + 1)] [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E N i j (Ix i F x) (admittedAbove i j F O N D₁ e x y) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ =>
    (q.target.pull r).memberAt ((q.pull r).map ((q.source.pull r).sub (x₀.pull r) a₀))
      ((q.map y₀).pull r)⟩

theorem liftedAt [Deep j] [Deep (i + 1)] [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E N j (respectsAbove i j F O N D₁ φ e x y) :=
  q.target.site.pledges (q.tracks x₀).second (q.liftedRows x₀ y₀)
    (Nat.le_trans (Nat.le_succ _) q.target.width)

theorem carried [Deep j] [Deep (i + 1)] [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w)
    (h : Has E (similar (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) (call (Name i F) (Name (i+1) O) e y)) w) :
    Has E (respectsAbove i j F O N D₁ φ e x y) w := by
  let t' := q.target
  refine (t'.site.duty (q.tracks x₀).second (q.liftedRows x₀ y₀) w₀).mpr ?_
  intro Y L m v a r v₀ e₀ a₀ h₀
  let k := q.pull r
  let u := k.map (k.source.sub (x₀.pull r) a₀)
  exact ((t'.extension (q.map x₀) (q.map y₀) w₀).mp h r v₀ e₀ u).mp
    (k.send (x₀.pull r) v₀ a₀ h₀)

theorem spreadOne [Deep (i + 1)] [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name (i+1) O)) (w₀ : Here E N w)
    (h : Has E (respectsAbove i j F O N D₁ φ e x y) w)
    (k : Has E (member (i+1) j O N D₁ z (call (Name i F) (Name (i+1) O) e x)) w) :
    Has E (member (i+1) j O N D₁ z (call (Name i F) (Name (i+1) O) e y)) w := by
  let t' := q.target
  let p : Duties E N (Ix i F x) (exposed i F O D₁ φ x) (admittedAbove i j F O N D₁ e x y) w :=
    (t'.site.duty (q.tracks x₀).second (q.liftedRows x₀ y₀) w₀).mp h
  refine q.viaOld x₀ z₀ w₀ (t'.memberAt z₀ (q.map y₀)) k ?_
  intro Y L m v a r v₀ e₀ a₀ h₀ z'
  let q' := q.pull r
  let c := q'.map (q'.source.sub (x₀.pull r) a₀)
  let u := z₀.pull r
  exact q'.target.changeMember c u ((q.map y₀).pull r) v₀
    (q'.target.sym u c v₀ z') (p r v₀ e₀ a₀ h₀)

theorem full [Deep j] [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E N w) :
    Has E (both j (respectsAbove i j F O N D₁ φ e x y)
      (respectsAbove i j F O N D₁ φ e y x)) w ↔
      Has E (similar (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) (call (Name i F) (Name (i+1) O) e y)) w := by
  let p := q.liftedAt x₀ y₀
  let u := q.liftedAt y₀ x₀
  let s := q.target
  refine (paired p u w₀).trans ⟨?_, fun h =>
    ⟨q.carried x₀ y₀ w₀ h,q.carried y₀ x₀ w₀ (s.sym (q.map x₀) (q.map y₀) w₀ h)⟩⟩
  intro h
  refine (s.extension (q.map x₀) (q.map y₀) w₀).mpr ?_
  intro Y L m v z r v₀ e₀ z₀
  let t' := q.pull r
  let a₀ := x₀.pull r
  let b₀ := y₀.pull r
  exact ⟨t'.spreadOne a₀ b₀ z₀ v₀ (p.move r (w₀.pull r) v₀ e₀ (h.1.pull r)),
    t'.spreadOne b₀ a₀ z₀ v₀ (u.move r (w₀.pull r) v₀ e₀ (h.2.pull r))⟩

end Shift
end VTree

end Annotated.Layered.Mahlo

/-! Preservation of name equality at every original branch yields preservation at the
parent. Both universals use only small widths registered in the old table. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

def AtPairs (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (e x y : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b : Obj Y⦄,
    Arrow L E m → TermAt L a (Ix i F x ∘ m) → TermAt L b (Ix i F y ∘ m) →
    Synced L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m)
      (e ∘ m) (below i (F ∘ m) (x ∘ m) a) (below i (F ∘ m) (y ∘ m) b)

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem exchangePairs [Deep l] [Deep j] [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    AtPairs E i l j F O M N D₀ D₁ π e y x := by
  intro Y L m a b r a₀ b₀
  let u := q.source.pull r
  exact (q.pull r).interchange (u.sub (x₀.pull r) b₀) (u.sub (y₀.pull r) a₀) (h r b₀ a₀)

variable (k : Reserved E l j M N π)
include k

theorem absorb [Deep l] [Deep j] [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Moves E M N π i l j (Ix i F x) (admitted i l F M D₀ x y) (admittedAbove i j F O N D₁ e x y) := by
  refine ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a r a₀
  let u := q.source.pull r
  exact (q.pull r).migrate (k.pull r) (u.sub (x₀.pull r) a₀) (y₀.pull r)
    fun t' b₀ => h (r.comp t') (a₀.pull t') b₀

theorem oneSide [Deep j] [Deep (i + 1)] [Deep l] [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Kept E M N π l j (respects i l F M D₀ x y) (respectsAbove i j F O N D₁ φ e x y) :=
  k.pledgeAt (q.tracks x₀) (q.absorb k x₀ y₀ h) q.source.width

theorem assemble [Deep i] [Deep (i + 1)] [Deep j] [Deep l] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Synced E i l j F O M N D₀ D₁ π e x y := by
  let p := q.oneSide k x₀ y₀ h
  let u := q.oneSide k y₀ x₀ (q.exchangePairs x₀ y₀ h)
  exact q.view.revise (q.view.combine p u)
    (q.source.similarAt x₀ y₀) (q.target.similarAt (q.map x₀) (q.map y₀))
    (fun r w₀ => (q.source.pull r).byTerms (x₀.pull r) (y₀.pull r) w₀)
    (fun r w₀ => (q.pull r).full (x₀.pull r) (y₀.pull r) w₀)

end Shift
end VTree

end Annotated.Layered.Mahlo

/-! Use an object-level Π to express agreement in both directions at every later
context and new position. Stabilise old truth along the projection. Each direction may
use an open term for its premise. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Place.Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Place.Row X} {T : Place.Row X} {c e : Nat}

def sameReading (j : Nat) (N : Room X) (π P Q : Place.Row X) : Place.Row X :=
  fun x w =>
    let p := reading N π P x w
    let q := Q x w
    (times j j (p ⟶ q) (q ⟶ p)).ty

def testReading (j : Nat) (N : Room X) (π P Q : Place.Row X) :=
  prod N.pt (Registry.column (sameReading j N π P Q))

namespace Reserved
variable (g : Reserved E i j R₀ R₁ π) (p : Fixed E R₀ i P) (q : Fixed E R₁ j Q)
include g p q

omit [Recipes] [WithTrees] in
theorem senseAt [Layered.Fits j] : Place.Fits E R₁ j (sameReading j R₁ π P Q) := by
  intro Y L m w r w₀
  let t₀ := (g.atom p).after.typed r w₀
  let u₀ := q.typed r w₀
  let a₀ := (funSpace t₀ u₀).level (Nat.max_self _)
  let b₀ := (funSpace u₀ t₀).level (Nat.max_self _)
  exact (timesForm a₀ b₀).level (Nat.max_self _)

omit [Recipes] [WithTrees] in
theorem readable [Layered.Fits j] : Form E (testReading j R₁ π P Q) j :=
  (makePi g.target.points (Registry.inside g.target (g.senseAt p q))).level (Nat.max_self _)

omit [Recipes] [WithTrees] in
theorem translation [Layered.Fits j] : Able E (testReading j R₁ π P Q) ↔ Kept E R₀ R₁ π i j P Q := by
  let b₀ := (g.atom p).after.typed
  constructor
  · intro h
    refine ⟨p,q,?_⟩
    intro Y L m w r w₀
    let s := g.target.pull r
    let t' := Able.atPoint s.points (Registry.inside s ((g.senseAt p q).pull r)) (h.pull r) w₀
    let u₀ := b₀ r w₀
    let v₀ := q.typed r w₀
    let t := Able.split ((funSpace u₀ v₀).level (Nat.max_self _))
      ((funSpace v₀ u₀).level (Nat.max_self _)) t'
    exact ⟨t.1.arg u₀ v₀,t.2.arg v₀ u₀⟩
  · intro h
    let w := g.target.points
    let p₀ := b₀ w.drop w.var
    let q₀ := q.typed w.drop w.var
    refine Able.all w (Registry.inside g.target (g.senseAt p q))
      (Able.paired ((funSpace p₀ q₀).level (Nat.max_self _))
        ((funSpace q₀ p₀).level (Nat.max_self _)) ?_ ?_)
    · exact assumeAt p₀ q₀ fun r => (h.agrees (w.drop.comp r) (w.var.pull r)).mp
    · exact assumeAt q₀ p₀ fun r => (h.agrees (w.drop.comp r) (w.var.pull r)).mpr

end Reserved
end Place

end Annotated.Layered.Mahlo

/-! Recursion on names requires a motive represented by an object family. Quantify
over the second name inside the W-elimination motive so that a new comparison argument
may be chosen for each child of the first tree. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {G : Grid X}

def premises (G : Grid X) (x : Obj X) := Place.right G x
def allNames (i : Nat) (F : Obj X) (G : Grid X) : Predicate X :=
  fun q x => pi (Name i F q) (G q x)

structure Holds (E : Base X) (i d : Nat) (F : Obj X) (G : Grid X) : Prop where
  code : Form E F (i+1)
  typed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Form L (onName (premises (G ∘ m) x) y) d

namespace Holds
variable (b₀ : Holds E i d F G)
include b₀

omit [WithTrees] in
theorem pull (r : Arrow L E m) : Holds L i d (F ∘ m) (G ∘ m) :=
  ⟨b₀.code.wk r,fun r' => b₀.typed (r.comp r')⟩

omit [WithTrees] in
theorem rowFor (x₀ : TermAt E x (Name i F)) : Valid E i d F (premises G x) := by
  intro Y L m y r y₀
  exact b₀.typed r (x₀.pull r) y₀

theorem asPredicate [Deep i] : Valid E i (max (i+1) d) F (allNames i F G) := by
  intro Y L m y r y₀
  let p := b₀.pull r
  exact makePi (names p.code) ((p.rowFor y₀).atGeneric p.code)

theorem one [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : Able E (onName (allNames i F G) x)) : Able E (onName (premises G x) y) :=
  Able.atPoint (names b₀.code) ((b₀.rowFor x₀).atGeneric b₀.code) h y₀

theorem descend [Layered.Fits d] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y},
      Arrow L E m → TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {a b : Obj Z}, Arrow K L n →
        TermAt K a (Ix i (F ∘ m) x ∘ n) → TermAt K b (Ix i (F ∘ m) y ∘ n) →
        Able K (onName (premises (G ∘ m ∘ n) (below i (F ∘ m ∘ n) (x ∘ n) a))
          (below i (F ∘ m ∘ n) (y ∘ n) b))) →
      Able L (onName (premises (G ∘ m) x) y)) :
    Able E (onName (premises G x) y) := by
  refine b₀.one x₀ y₀ (descendants b₀.code b₀.asPredicate x₀ ?_)
  intro Y L m x r x₁ ih
  let p := b₀.pull r
  let a₀ := names p.code
  let r₀ := a₀.drop
  let h₀ := r.comp r₀
  refine Able.all a₀ ((p.rowFor x₁).atGeneric p.code) (h h₀ (x₁.pull r₀) a₀.var ?_)
  intro Z K n a b r₁ a₁ b₁
  let g₀ := r₀.comp r₁
  let p' := b₀.pull (r.comp g₀)
  let f₀ := names p'.code
  let x' := x₁.pull g₀
  let y' := a₀.var.pull r₁
  exact p'.one (use (size p'.code x') f₀ (children p'.code x') a₁)
    (use (size p'.code y') f₀ (children p'.code y') b₁) (descendAt x ih g₀ a₁)

end Holds
end VTree

end Annotated.Layered.Mahlo

/-! Express the two directions of interpretation as a motive and pass between levels
by elimination on name trees. The levels of the original index and of the two position
types bound the required universe. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

def mirror (i l j : Nat) (F O : Obj X) (M N : Room X) (D₀ D₁ : Grid X)
    (π : Place.Row X) (e : Obj X) : Grid X :=
  fun q x y => testReading j N π (similar i l F M D₀ (hold x) (hold y))
    (similar (i+1) j O N D₁
      (call (Name i F) (Name (i+1) O) e (hold x))
      (call (Name i F) (Name (i+1) O) e (hold y))) q

omit [Recipes] [Book] [WithTrees] in
theorem localTest {P Q P' Q' : Place.Row X} (j : Nat) (N : Room X) (π : Place.Row X)
    (q : X) (h : P q = P' q) (k : Q q = Q' q) :
    testReading j N π P Q q = testReading j N π P' Q' q := by
  let t (a b : Word → Word) := testReading j N π (fun _ => a) (fun _ => b) q
  change t (P q) (Q q) = t (P' q) (Q' q)
  rw [h,k]

omit [Book] [WithTrees] in
theorem pointwise (i l j : Nat) (F O : Obj X) (M N : Room X) (D₀ D₁ : Grid X)
    (π : Place.Row X) (e x y : Obj X) :
    onName (premises (mirror i l j F O M N D₀ D₁ π e) x) y =
      testReading j N π (similar i l F M D₀ x y)
        (similar (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x)
          (call (Name i F) (Name (i+1) O) e y)) := by
  funext q
  unfold onName atW premises Place.right mirror
  apply localTest <;> rfl

omit [Book] [WithTrees] in
theorem mirrorAlong (i l j : Nat) (F O : Obj X) (M N : Room X) (D₀ D₁ : Grid X)
    (π : Place.Row X) (e : Obj X) (m : Y → X) :
    mirror i l j F O M N D₀ D₁ π e ∘ m =
      mirror i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m) (e ∘ m) := rfl

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

variable (k : Reserved E l j M N π)
include k

theorem reflective [Deep i] [Deep (i + 1)] [Deep j] [Deep l] : Holds E i j F (mirror i l j F O M N D₀ D₁ π e) := by
  refine ⟨q.source.syntaxTy,?_⟩
  intro Y L m x y r x₀ y₀
  let p := q.pull r
  rw [mirrorAlong]
  rw [pointwise]
  exact (k.pull r).readable (p.source.similarAt x₀ y₀)
    (p.target.similarAt (p.map x₀) (p.map y₀))

theorem statement [Deep i] [Deep (i + 1)] [Deep j] [Deep l] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Able E (onName (premises (mirror i l j F O M N D₀ D₁ π e) x) y) ↔
      Synced E i l j F O M N D₀ D₁ π e x y :=
  by
    rw [pointwise]
    exact k.translation (q.source.similarAt x₀ y₀) (q.target.similarAt (q.map x₀) (q.map y₀))

theorem equality [Deep l] [Deep j] [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Synced E i l j F O M N D₀ D₁ π e x y := by
  refine (q.statement k x₀ y₀).mp ((q.reflective k).descend x₀ y₀ ?_)
  intro Y L m x y r x₁ y₁ h
  let p := q.pull r
  let c := k.pull r
  rw [mirrorAlong]
  refine (p.statement c x₁ y₁).mpr (p.assemble c x₁ y₁ ?_)
  intro Z K n a b u a₁ b₁
  let d' := p.pull u
  let a' := d'.source.sub (x₁.pull u) a₁
  let b' := d'.source.sub (y₁.pull u) b₁
  apply (d'.statement (c.pull u) a' b').mp
  let r₀ := h u a₁ b₁
  rw [mirrorAlong] at r₀
  exact r₀

theorem membership [Deep i] [Deep l] [Deep j] [Deep (i + 1)] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    ContainsImage E i l j F O M N D₀ D₁ π e x y := by
  refine q.migrate k x₀ y₀ ?_
  intro Y L m b r b₀
  let c := q.pull r
  exact c.equality (k.pull r) (x₀.pull r) (c.source.sub (y₀.pull r) b₀)

end Shift
end VTree

end Annotated.Layered.Mahlo

/-! A constantly true guard admits every old name. Each member locally comes from an
old tree, and its own members still lie in the domain. This step does not require
preservation of registration. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

def residence (i : Nat) (F O t e : Obj X) :=
  plainFamily (i+1) O t (Name i F) e

omit [Book] [WithTrees] in
theorem residencePull (i : Nat) (F O t e : Obj X) (m : Y → X) :
    residence i F O t e ∘ m =
    residence i (F ∘ m) (O ∘ m) (t ∘ m) (e ∘ m) := rfl

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

variable (p : Lit E O N D₁ t)
include p

theorem occupants [Deep (i + 1)] [Deep i] [Layered.Fits j] :
    Shows E (i+1) j O N D₁ (Name i F) (unrestricted j) e (residence i F O t e) :=
  q.target.entire p q.source.namesTy q.names

theorem enter [Deep j] [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w) :
    Has E (member (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) (residence i F O t e)) w :=
  q.target.atAll p q.source.namesTy q.names w₀ x₀

theorem caseAt [Deep (i + 1)] [Deep i] [Deep j] (x₀ : TermAt E x (Name (i+1) O)) (w₀ : Here E N w)
    (a₀ : Fixed E N d R₀) (h : Has E (member (i+1) j O N D₁ x (residence i F O t e)) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y},
      Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      TermAt L y (Name i (F ∘ m)) →
      Has L (similar (i+1) j (O ∘ m) (N.to m) (D₁ ∘ m) (x ∘ m) (call (Name i (F ∘ m)) (Name (i+1) (O ∘ m)) (e ∘ m) y)) v →
      Has L (R₀ ∘ m) v) :
    Has E R₀ w :=
  (q.occupants p).casesAt q.target x₀ w₀ a₀ h fun r v₀ t₀ y₀ _ => k r v₀ t₀ y₀

theorem belowImage [Deep (i + 1)] [Deep i] [Deep j] (y₀ : TermAt E y (Name i F)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w) (h : Has E (member (i+1) j O N D₁ z (call (Name i F) (Name (i+1) O) e y)) w) :
    Has E (member (i+1) j O N D₁ z (residence i F O t e)) w := by
  let u₀ := (q.occupants p).code
  refine q.viaOld y₀ z₀ w₀ (q.target.memberAt z₀ u₀) h ?_
  intro Y L m v a r v₀ _ a₀ _ e₀
  let t' := q.pull r
  let c := t'.source.sub (y₀.pull r) a₀
  let m' := t'.map c
  let z' := z₀.pull r
  rw [Sense.memberPull,residencePull]
  exact t'.target.changeMember m' z' (t'.occupants (p.pull r)).code v₀
    (t'.target.sym z' m' v₀ e₀) (t'.enter (p.pull r) c v₀)

theorem transitive [Deep (i + 1)] [Deep i] [Deep j] (y₀ : TermAt E y (Name (i+1) O)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w) (h : Has E (member (i+1) j O N D₁ y (residence i F O t e)) w)
    (h₀ : Has E (member (i+1) j O N D₁ z y) w) :
    Has E (member (i+1) j O N D₁ z (residence i F O t e)) w := by
  let k := q.target.memberAt z₀ (q.occupants p).code
  refine q.caseAt p y₀ w₀ k h ?_
  intro Y L m v x r v₀ l₀ x₀ j₀
  let a' := (q.target.memberAt z₀ y₀).move r (w₀.pull r) v₀ l₀ (h₀.pull r)
  let t' := q.pull r
  let z' := z₀.pull r
  rw [Sense.memberPull,residencePull]
  exact t'.belowImage (p.pull r) x₀ z' v₀
    (t'.target.changeSet z' (y₀.pull r) (t'.map x₀) v₀ j₀ a')

end Shift
end VTree

end Annotated.Layered.Mahlo
