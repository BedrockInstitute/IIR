module

public import IIR.Sites.Sets

@[expose] public section

set_option autoImplicit false

/-! Separation keeps only children of the old name. Conjoin their guards with the
desired assertion. Only this one family of conjunctions needs a code, with no general
coding assumption for higher formulas. -/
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

variable {H : Grid X}

def atChild (i : Nat) (F x : Obj X) (H : Grid X) : Grid X :=
  fun q a => H q (val (Ix i F x q) (Name i F q) (child i F x q) a)
def screened (i j : Nat) (F : Obj X) (D : Grid X) (x : Obj X) (H : Grid X) :=
  guardPair j (lantern i F D x) (atChild i F x H)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem onChild [Deep i] (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H) :
    Batch E M i j (Ix i F x) (atChild i F x H) :=
  ⟨size s.syntaxTy x₀,fun r u₀ => p.item r ((s.pull r).sub (x₀.pull r) u₀)⟩

theorem chooseChild [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H) :
    Batch E M i j (Ix i F x) (screened i j F D₀ x H) :=
  (s.lights x₀).guarded s.site (s.onChild x₀ p)

theorem refineAt [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H)
    (a₀ : TermAt E a (Ix i F x)) (w₀ : Here E M w) :
    Has E (Place.right (screened i j F D₀ x H) a) w ↔
    Has E (visible i F D₀ x a) w ∧ Has E (Place.right H (below i F x a)) w :=
  paired (s.visibleAt x₀ a₀) (p.part (s.sub x₀ a₀)) w₀

theorem screenedOnly [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H)
    (c : Respects E i j F M D₀ H)
    (m₀ : Shows E i j F M D₀ (Ix i F x) (screened i j F D₀ x H) (child i F x) z)
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : Has E (member i j F M D₀ y z) w) :
    Has E (member i j F M D₀ y x) w ∧ Has E (Place.right H y) w := by
  let q := s.memberAt y₀ x₀
  let k := p.part y₀
  refine (paired q k w₀).mp (m₀.casesAt s y₀ w₀ (s.site.meetAt q k) h ?_)
  intro Y L m v a r v₀ _ a₀ g₀ e₀
  let u := s.pull r
  let y' := y₀.pull r
  let x' := x₀.pull r
  let d := u.sub x' a₀
  let z' := (u.refineAt x' (p.pull r) a₀ v₀).mp g₀
  exact (paired (q.pull r) (k.pull r) v₀).mpr
    ⟨u.insert y' x' v₀ a₀ z'.1 e₀,c r d y' v₀ (u.sym y' d v₀ e₀) z'.2⟩

theorem screenedAll [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H)
    (c : Respects E i j F M D₀ H)
    (m₀ : Shows E i j F M D₀ (Ix i F x) (screened i j F D₀ x H) (child i F x) z)
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : Has E (member i j F M D₀ y x) w) (k : Has E (Place.right H y) w) :
    Has E (member i j F M D₀ y z) w := by
  refine s.byMember y₀ x₀ w₀ (s.memberAt y₀ m₀.code) h ?_
  intro Y L m v a r v₀ l₀ a₀ g₀ e₀
  let u := s.pull r
  let x' := x₀.pull r
  let y' := y₀.pull r
  let d := u.sub x' a₀
  let k' := (p.part y₀).move r (w₀.pull r) v₀ l₀ (k.pull r)
  let z' := (u.refineAt x' (p.pull r) a₀ v₀).mpr ⟨g₀,c r y' d v₀ e₀ k'⟩
  exact (m₀.pull r).enter u y' v₀ a₀ z' e₀

end Sense
end VTree

end Annotated.Layered.Mahlo

/-! When positions lie at level i, each stable predicate at level i respecting name
equality admits separation on each name. One resulting name works for the open
variable and all later legal substitutions. -/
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

def localNames (i : Nat) (M : Room X) := Name i (family i M.pt)

variable {H : Grid X}

end VTree

end Annotated.Layered.Mahlo

/-! To transport names, interpret each old guard at the old position before pulling it
back and stabilising at the new one. λ-abstraction translates guards and recursion
translates names. -/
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

structure Shift (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (φ e : Obj X) : Prop where
  source : Sense E i l F M D₀
  target : Sense E (i+1) j O N D₁
  view : View E l j M N π
  code : TermAt E φ (line F O)
  guard : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
    TermAt L f (F ∘ m) → Kept L (M.to m) (N.to m) (π ∘ m) l j
      (Place.right (D₀ ∘ m) f) (Place.right (D₁ ∘ m) (call (F ∘ m) (O ∘ m) (φ ∘ m) f))
  names : TermAt E e (line (Name i F) (Name (i+1) O))
  computed : e = embed i F O φ
  step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J f g : Obj Y}, Arrow L E m →
    Form L J i → TermAt L f (line J (F ∘ m)) → TermAt L g (line J (Name i (F ∘ m))) →
    EqAt L (call (Name i (F ∘ m)) (Name (i+1) (O ∘ m)) (e ∘ m) (node i (F ∘ m) J f g))
      (node (i+1) (O ∘ m) (pad i (i+1) J) (row i (F ∘ m) (O ∘ m) J (φ ∘ m) f) (row i (Name i (F ∘ m)) (Name (i+1) (O ∘ m)) J (e ∘ m) g))
      (Name (i+1) (O ∘ m))

omit [WithTrees] in
theorem Shift.pull (q : Shift E i l j F O M N D₀ D₁ π φ e) (r : Arrow L E m) :
    Shift L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m)
      (π ∘ m) (φ ∘ m) (e ∘ m) :=
  ⟨q.source.pull r,q.target.pull r,q.view.pull r,q.code.pull r,
    fun k => q.guard (r.comp k),q.names.pull r,congrArg (fun a => a ∘ m) q.computed,fun k => q.step (r.comp k)⟩

def forwards (N : Room X) (π : Place.Row X) (D : Grid X) : Grid X :=
  fun q a => reading N π (Place.right D (hold a)) q

omit [Recipes] [WithTrees] in
theorem forwardsAt (s : Sense E i l F M D₀) (u : View E l j M N π) (h : l ≤ j) :
    Batch E N (i+1) j F (forwards N π D₀) := by
  refine ⟨s.syntaxTy,?_⟩
  intro Y L m f r f₀
  exact ((u.pull r).result (s.light r f₀).typed).levelAt (Nat.max_eq_left h)

def translate (i : Nat) (N : Room X) (π : Place.Row X) (D : Grid X) (F : Obj X) :=
  embed i F (family (i+1) N.pt) (quoted (i+1) N F (forwards N π D))

omit [Book] [WithTrees] in
theorem embedAlong (i : Nat) (F O φ : Obj X) (m : Y → X) :
    embed i F O φ ∘ m = embed i (F ∘ m) (O ∘ m) (φ ∘ m) := rfl

theorem shiftAt [Deep (i + 1)] [Deep i] (s : Sense E i l F M D₀) (u : View E l (i+1) M N π) (h : l ≤ i+1) :
    Shift E i l (i+1) F (family (i+1) N.pt) M N D₀ (words (i+1) N)
      π (quoted (i+1) N F (forwards N π D₀)) (translate i N π D₀ F) := by
  let c := localWords u.target
  let p := forwardsAt s u h
  let f₀ := Registry.quoteAt u.target p
  refine ⟨s,c,u,f₀,?_,embedding s.syntaxTy c.syntaxTy f₀,rfl,?_⟩
  · intro Y L m a r a₀
    let k := use (s.syntaxTy.wk r) (c.syntaxTy.wk r) (f₀.pull r) a₀
    refine ⟨s.light r a₀,c.light r k,?_⟩
    intro Z K n w t w₀
    exact (Registry.sameRow (u.target.pull (r.comp t)) (p.pull (r.comp t))
      (a₀.pull t) w₀).symm
  · intro Y L m J f g r
    unfold translate
    rw [embedAlong]
    exact embedNode (s.syntaxTy.wk r) (c.syntaxTy.wk r) (f₀.pull r)

end VTree

end Annotated.Layered.Mahlo

/-! Present the image of an old name pointwise by a new node. Reconstruct the W-tree
from its head in the object language, then read the children with their unit
coordinates for the given translation function. -/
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

def moved (i : Nat) (F O φ x a : Obj X) := call F O φ (call (Ix i F x) F (gate i F x) a)
def exposed (i : Nat) (F O : Obj X) (D : Grid X) (φ x : Obj X) : Grid X :=
  fun q a => D q (moved i F O φ x (hold a) q)
def painted (i : Nat) (F O φ e x : Obj X) :=
  node (i+1) O (pad i (i+1) (Ix i F x))
    (row i F O (Ix i F x) φ (gate i F x)) (row i (Name i F) (Name (i+1) O) (Ix i F x) e (child i F x))

omit [Recipes] [WithTrees] in
theorem eqMap [Layered.Fits i] [Layered.Fits j] (h : Form E A i) (k : Form E B j)
    (u₀ : TermAt E u (line A B)) (x₀ : TermAt E x A) (y₀ : TermAt E y A)
    (p : Able E (ObjectTrees.equate i A x y)) :
    Able E (ObjectTrees.equate j B (call A B u x) (call A B u y)) := by
  let a' := use h k u₀ x₀
  let h' := h.wk h.drop
  let k' := k.wk h.drop
  let b' := use h' k' (u₀.pull h.drop) h.var
  exact ObjectTrees.byPath h (idForm k' (a'.pull h.drop) b') x₀ y₀ p
    ⟨_,Script.reflexive k a'⟩

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem map [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) : TermAt E (call (Name i F) (Name (i+1) O) e x) (Name (i+1) O) :=
  use q.source.namesTy q.target.namesTy q.names x₀

theorem atGuard [Deep i] (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    TermAt E (moved i F O φ x a) O :=
  use q.source.syntaxTy q.target.syntaxTy q.code
    (use (size q.source.syntaxTy x₀) q.source.syntaxTy (gates q.source.syntaxTy x₀) a₀)

theorem visibleMap [Deep i] (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    Kept E M N π l j (visible i F D₀ x a) (Place.right (exposed i F O D₁ φ x) a) :=
  q.guard (GeneralIIR.Tight.Section.Arrow.refl E)
    (use (size q.source.syntaxTy x₀) q.source.syntaxTy (gates q.source.syntaxTy x₀) a₀)

theorem tracks [Deep i] (x₀ : TermAt E x (Name i F)) :
    Moves E M N π i l j (Ix i F x) (lantern i F D₀ x) (exposed i F O D₁ φ x) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ => (q.pull r).visibleMap (x₀.pull r) a₀⟩

theorem panel [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) :
    Shows E (i+1) j O N D₁ (pad i (i+1) (Ix i F x))
      (hi D₁ (pad i (i+1) (Ix i F x)) O (row i F O (Ix i F x) φ (gate i F x))) (row i (Name i F) (Name (i+1) O) (Ix i F x) e (child i F x))
      (painted i F O φ e x) := by
  let k := size q.source.syntaxTy x₀
  let p := (timesForm k (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ _))
  exact q.target.showNode p
    (rowAt q.source.syntaxTy q.target.syntaxTy q.code k (gates q.source.syntaxTy x₀))
    (rowAt q.source.namesTy q.target.namesTy q.names k (children q.source.syntaxTy x₀))

theorem byRebuild [Deep (i + 1)] [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w)
    (h : Has E (similar (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e (rejoin i F x)) z) w) :
    Has E (similar (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) z) w := by
  let s := q.source.syntaxTy
  let z := rebuiltAt s x₀
  let t := spine s
  let v := t.reconstruction x₀
  let eq := arrowEq q.source.namesTy q.target.namesTy q.names.same z (unwrapped s x₀)
  let path := ObjectTrees.byRefl q.target.namesTy (q.map z) (q.map v) eq
  have c : Able E (ObjectTrees.equate (i+2) (Name (i+1) O)
      (call (Name i F) (Name (i+1) O) e (Canopy.rebuilt (i+1) (label i F) (span i F) x))
      (call (Name i F) (Name (i+1) O) e x)) := by
    rw [q.computed]
    exact t.foldPath q.target.namesTy (transferStep s q.target.syntaxTy q.code) x₀
  exact (q.target.linkedVia q.target.computeAt (q.map v) z₀ (q.map x₀) w₀ c).mp
    ((q.target.linkedVia q.target.computeAt (q.map z) z₀ (q.map v) w₀ path).mp h)

theorem paintedEq [Deep j] [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w) :
    Has E (similar (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) (painted i F O φ e x)) w := by
  let s := q.source.syntaxTy
  let z := (q.panel x₀).code
  let h := q.step (GeneralIIR.Tight.Section.Arrow.refl E) (size s x₀) (gates s x₀) (children s x₀)
  exact q.byRebuild x₀ z w₀ (q.target.conform (q.map (rebuiltAt s x₀)) z w₀ h)

end Shift
end VTree

end Annotated.Layered.Mahlo

/-! Eliminate a member of an image locally using an old index. Start with any new
argument and recover its old index by first projection and two judgemental
computations. This adds no visibility requirement at future positions. -/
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

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem send [Deep (i + 1)] [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (a₀ : TermAt E a (Ix i F x)) (h : Has E (Place.right (exposed i F O D₁ φ x) a) w) :
    Has E (member (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e (below i F x a)) (call (Name i F) (Name (i+1) O) e x)) w := by
  let p := q.panel x₀
  let k := size q.source.syntaxTy x₀
  let u := Registry.plus (j := i+1) k a₀
  let t' := q.target
  let v₀ := use p.input.size t'.syntaxTy
    (rowAt q.source.syntaxTy t'.syntaxTy q.code k (gates q.source.syntaxTy x₀)) u
  let h₀ := t'.guardEq v₀ (q.atGuard x₀ a₀)
    (rowUp q.source.syntaxTy t'.syntaxTy q.code k (gates q.source.syntaxTy x₀) a₀) w₀
  let v₁ := p.put t' w₀ u (h.byEq h₀.rev)
  let d' := q.map (q.source.sub x₀ a₀)
  let r := p.actual t' u
  let h₁ := t'.conform r d' w₀
    (rowUp q.source.namesTy t'.namesTy q.names k (children q.source.syntaxTy x₀) a₀)
  exact t'.changeSet d' p.code (q.map x₀) w₀
    (t'.sym (q.map x₀) p.code w₀ (q.paintedEq x₀ w₀))
    (t'.changeMember r d' p.code w₀ h₁ v₁)

theorem atPad [Deep (i + 1)] [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w) (t₀ : TermAt E t (pad i (i+1) (Ix i F x)))
    (h : Has E (Place.right (hi D₁ (pad i (i+1) (Ix i F x)) O (row i F O (Ix i F x) φ (gate i F x))) t) w)
    (p₀ : Has E (similar (i+1) j O N D₁ z (call (pad i (i+1) (Ix i F x)) (Name (i+1) O) (row i (Name i F) (Name (i+1) O) (Ix i F x) e (child i F x)) t)) w) :
    ∃ a, TermAt E a (Ix i F x) ∧ Has E (Place.right (exposed i F O D₁ φ x) a) w ∧
      Has E (similar (i+1) j O N D₁ z (call (Name i F) (Name (i+1) O) e (below i F x a))) w := by
  let p := q.panel x₀
  let k := size q.source.syntaxTy x₀
  let a₀ := project k (one _ (i+1)) t₀
  let t' := q.target
  let v₀ := use p.input.size t'.syntaxTy
    (rowAt q.source.syntaxTy t'.syntaxTy q.code k (gates q.source.syntaxTy x₀)) t₀
  let h₀ := t'.guardEq v₀ (q.atGuard x₀ a₀)
    (rowBeta q.source.syntaxTy t'.syntaxTy q.code k (gates q.source.syntaxTy x₀) t₀) w₀
  let d' := q.map (q.source.sub x₀ a₀)
  let r := p.actual t' t₀
  let h₁ := t'.conform r d' w₀
    (rowBeta q.source.namesTy t'.namesTy q.names k (children q.source.syntaxTy x₀) t₀)
  exact ⟨_,a₀,h.byEq h₀,t'.trans z₀ r d' w₀ p₀ h₁⟩

theorem viaOld [Deep i] [Deep (i + 1)] [Deep j] (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w) (p : Fixed E N d R₀)
    (h : Has E (member (i+1) j O N D₁ z (call (Name i F) (Name (i+1) O) e x)) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (N.to m) v → Way L (N.to m) (w ∘ m) v → TermAt L a (Ix i F x ∘ m) →
      Has L (Place.right (exposed i F O D₁ φ x ∘ m) a) v →
      Has L (similar (i+1) j (O ∘ m) (N.to m) (D₁ ∘ m) (z ∘ m)
        (call (Name i (F ∘ m)) (Name (i+1) (O ∘ m)) (e ∘ m) (below i (F ∘ m) (x ∘ m) a))) v →
      Has L (R₀ ∘ m) v) :
    Has E R₀ w := by
  let c := q.panel x₀
  let h' := q.target.changeSet z₀ (q.map x₀) c.code w₀ (q.paintedEq x₀ w₀) h
  refine c.casesAt q.target z₀ w₀ p h' ?_
  intro Y L m v t r v₀ l₀ t₀ h₀ g₀
  obtain ⟨_,a₀,a₁,a₂⟩ := (q.pull r).atPad (x₀.pull r) (z₀.pull r) v₀ t₀ h₀ g₀
  exact k r v₀ l₀ a₀ a₁ a₂

end Shift
end VTree

end Annotated.Layered.Mahlo

/-! When replacing both guards by pointwise equivalents, first transport the old
equivalence through the projection into the new double denial. The result still
composes when the two sides use different name expressions. -/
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

variable {P' Q' : Place.Row X}

omit [Recipes] [WithTrees] in
theorem View.revise (g : View E i j R₀ R₁ π) (h : Kept E R₀ R₁ π l d P Q)
    (p : Fixed E R₀ c P') (q : Fixed E R₁ e Q')
    (a₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → (Has L (P ∘ m) v ↔ Has L (P' ∘ m) v))
    (b₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₁.to m) v → (Has L (Q ∘ m) v ↔ Has L (Q' ∘ m) v)) :
    Kept E R₀ R₁ π c e P' Q' := by
  refine ⟨p,q,?_⟩
  intro Y L m w r v₀
  let s := g.pull r
  refine Iff.trans ?_ ((h.agrees r v₀).trans (b₀ r v₀))
  exact s.target.exchangeBoth (s.form (p.typed.pull r)) (s.form (h.before.typed.pull r)) v₀
    fun z u₀ => (a₀ (r.comp z) (s.maps z u₀)).symm

omit [Recipes] [WithTrees] in
theorem Kept.update (h : Kept E R₀ R₁ π l d P Q) (q : Fixed E R₁ e Q')
    (b₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₁.to m) v → (Has L (Q ∘ m) v ↔ Has L (Q' ∘ m) v)) :
    Kept E R₀ R₁ π l e P Q' :=
  ⟨h.before,q,fun r v₀ => (h.agrees r v₀).trans (b₀ r v₀)⟩

end Place
variable {F O : Obj X}

open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

def Synced (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (e x y : Obj X) :=
  Kept E M N π l j (similar i l F M D₀ x y)
    (similar (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) (call (Name i F) (Name (i+1) O) e y))

def ContainsImage (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (e x y : Obj X) :=
  Kept E M N π l j (member i l F M D₀ x y)
    (member (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) (call (Name i F) (Name (i+1) O) e y))

theorem Sense.interchange [Deep j] [Deep i] (s : Sense E i j F M D₀) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔ Has E (similar i j F M D₀ y x) w :=
  ⟨s.sym x₀ y₀ w₀,s.sym y₀ x₀ w₀⟩

theorem Shift.interchange [Deep (i + 1)] [Deep i] [Deep j] [Deep l] (q : Shift E i l j F O M N D₀ D₁ π φ e)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : Synced E i l j F O M N D₀ D₁ π e x y) :
    Synced E i l j F O M N D₀ D₁ π e y x :=
  q.view.revise h (q.source.similarAt y₀ x₀) (q.target.similarAt (q.map y₀) (q.map x₀))
    (fun r w₀ => (q.source.pull r).interchange (x₀.pull r) (y₀.pull r) w₀)
    (fun r w₀ => (q.target.pull r).interchange ((q.map x₀).pull r) ((q.map y₀).pull r) w₀)

end VTree

end Annotated.Layered.Mahlo

/-! Use only the original indices for relative existence. A member of the image can be
eliminated along an original branch, giving exact preservation of the reading. -/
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

def sought (i j : Nat) (F O : Obj X) (N : Room X) (D₁ : Grid X)
    (e z x : Obj X) : Grid X :=
  fun q a => similar (i+1) j O N D₁ z (call (Name i F) (Name (i+1) O) e (below i F x (hold a))) q

def request (i j : Nat) (F O : Obj X) (N : Room X) (D₁ : Grid X)
    (φ e z x : Obj X) :=
  guardPair j (exposed i F O D₁ φ x) (sought i j F O N D₁ e z x)

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem seekRows [Deep (i + 1)] [Deep i] [Deep j] (z₀ : TermAt E z (Name (i+1) O)) (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (sought i j F O N D₁ e z x) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ =>
    (q.target.pull r).similarAt (z₀.pull r)
      ((q.pull r).map ((q.source.pull r).sub (x₀.pull r) a₀))⟩

theorem available [Deep j] [Deep (i + 1)] [Deep i] [Layered.Fits j] (z₀ : TermAt E z (Name (i+1) O)) (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (request i j F O N D₁ φ e z x) :=
  (q.tracks x₀).second.guarded q.target.site (q.seekRows z₀ x₀)

theorem atImage [Deep i] [Deep (i + 1)] [Deep j] (z₀ : TermAt E z (Name (i+1) O)) (x₀ : TermAt E x (Name i F))
    (w₀ : Here E N w) :
    Has E (someAt N (Ix i F x) (request i j F O N D₁ φ e z x)) w ↔
      Has E (member (i+1) j O N D₁ z (call (Name i F) (Name (i+1) O) e x)) w := by
  let p := q.available z₀ x₀
  let u := q.target
  constructor
  · intro h
    refine p.obtainSome u.site (u.memberAt z₀ (q.map x₀)) w₀ h ?_
    intro Y L m v a r v₀ _ a₀ h₀
    let k := q.pull r
    let x' := x₀.pull r
    let g₀ := (paired ((q.tracks x₀).second.item r a₀)
      ((q.seekRows z₀ x₀).item r a₀) v₀).mp h₀
    let d' := k.map (k.source.sub x' a₀)
    let z' := z₀.pull r
    exact k.target.changeMember d' z' (k.map x') v₀ (k.target.sym z' d' v₀ g₀.2)
      (k.send x' v₀ a₀ g₀.1)
  · intro h
    refine q.viaOld x₀ z₀ w₀ (p.anyRow u.site) h ?_
    intro Y L m v a r v₀ _ a₀ g₀ h₀
    exact (p.pull r).witness (u.site.pull r) v₀ a₀
      ((paired ((q.tracks x₀).second.item r a₀)
        ((q.seekRows z₀ x₀).item r a₀) v₀).mpr ⟨g₀,h₀⟩)

theorem migrate [Deep (i + 1)] [Deep j] [Deep l] [Deep i] (b₀ : Reserved E l j M N π) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Obj Y},
      Arrow L E m → TermAt L b (Ix i F y ∘ m) →
      Synced L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m)
        (e ∘ m) (x ∘ m) (below i (F ∘ m) (y ∘ m) b)) :
    ContainsImage E i l j F O M N D₀ D₁ π e x y := by
  have u : Moves E M N π i l j (Ix i F y)
      (guardPair l (lantern i F D₀ y) (checks i l F M D₀ false x y))
      (request i j F O N D₁ φ e (call (Name i F) (Name (i+1) O) e x) y) :=
    ⟨size q.source.syntaxTy y₀,fun r t₀ =>
      (q.view.pull r).combine ((q.tracks y₀).link r t₀) (h r t₀)⟩
  exact (b₀.someRow u q.source.width).update (q.target.memberAt (q.map x₀) (q.map y₀))
    fun r w₀ => (q.pull r).atImage ((q.map x₀).pull r) (y₀.pull r) w₀

end Shift
end VTree

end Annotated.Layered.Mahlo

/-! Express the obligations at each support by an object-level Π. Truth at the new
position requires the obligations activated from that point onwards. No decision about
all guards at the time of the question is needed. -/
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

variable {H G' H' : Grid X}

def requireRow (i : Nat) (M : Room X) (G H : Grid X) : Grid X :=
  fun q a => arrowTo i M (fun x => G x a) (fun x => H x a) q

def pledge (i : Nat) (M : Room X) (A : Obj X) (G H : Grid X) :=
  gather A (requireRow i M G H)

def Duties (E : Base X) (M : Room X) (A : Obj X) (G H : Grid X) (w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (A ∘ m) →
    Has L (right (G ∘ m) a) v → Has L (right (H ∘ m) a) v

namespace Site
variable (s : Site E i R₀) (p : Batch E R₀ l i A G) (q : Batch E R₀ l i A H)
include s p q

omit [Recipes] [WithTrees] in
theorem obligations [Layered.Fits i] : Batch E R₀ l i A (requireRow i R₀ G H) :=
  ⟨p.size,fun r a₀ => (s.pull r).arrow (p.item r a₀) (q.item r a₀)⟩

omit [Recipes] [WithTrees] in
theorem pledges [Layered.Fits i] (k₀ : l ≤ i) : Fixed E R₀ i (pledge i R₀ A G H) :=
  ((s.obligations p q).valid s).levelAt (Nat.max_eq_right k₀)

omit [Recipes] [WithTrees] in
theorem duty [Layered.Fits i] (w₀ : Here E R₀ w) :
    Has E (pledge i R₀ A G H) w ↔ Duties E R₀ A G H w := by
  let k := s.obligations p q
  constructor
  · intro h Y L m v a r v₀ u₀ a₀ b₀
    let h₀ := (k.valid s).move r (w₀.pull r) v₀ u₀ (h.pull r)
    exact (s.pull r).arrive (p.item r a₀) (q.item r a₀) v₀ ((k.pull r).apply v₀ h₀ a₀) b₀
  · intro h
    refine k.bring w₀ ?_
    intro Y L m a r a₀
    refine (s.pull r).produce (p.item r a₀) (q.item r a₀) (w₀.pull r) ?_
    intro Z K n v u₀ v₀ e₀
    exact h (r.comp u₀) v₀ e₀ (a₀.pull u₀)
end Site

omit [Recipes] [WithTrees] in
theorem Reserved.pledgeAt [Layered.Fits j] [Deep i] [Deep l] (g : Reserved E i j R₀ R₁ π) (p : Moves E R₀ R₁ π l i j A G G')
    (q : Moves E R₀ R₁ π l i j A H H') (k₀ : l ≤ i) :
    Kept E R₀ R₁ π i j (pledge i R₀ A G H) (pledge j R₁ A G' H') :=
  g.every ⟨p.size,fun r u₀ => (g.pull r).imply (p.link r u₀) (q.link r u₀)⟩ k₀

end Place

end Annotated.Layered.Mahlo
