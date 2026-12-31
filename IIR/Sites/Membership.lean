module

public import IIR.Sites.Bisimulation

@[expose] public section

set_option autoImplicit false

section
/-! Compare the two directions of membership for extensionality. Each witness enters
only the membership formula of the opposite tree. No choice across contexts or common
matching function on all worlds is needed. -/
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

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem inverseMember [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (member i j F M D₀ x y) w) :
    Has E (lookupAt i j F M D₀ true x y) w := by
  refine s.byMember x₀ y₀ w₀ (s.lookup true x₀ y₀) h ?_
  intro Y L m v b r v₀ _ b₀ f₀ k₀
  let d := s.pull r
  let h' := d.sym (x₀.pull r) (d.sub (y₀.pull r) b₀) v₀ k₀
  exact d.offer (rev := true) (x₀.pull r) (y₀.pull r) v₀ b₀ f₀ h'

theorem byExtent [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Matched E i j F M D₀ false x y w)
    (q : Matched E i j F M D₀ false y x w) : Has E (similar i j F M D₀ x y) w := by
  refine s.fromChildren x₀ y₀ w₀ p ?_
  intro Y L m v b r v₀ u₀ b₀ f₀
  let d := s.pull r
  exact d.inverseMember (d.sub (y₀.pull r) b₀) (x₀.pull r) v₀ (q r v₀ u₀ b₀ f₀)

theorem meaning [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔
      Matched E i j F M D₀ false x y w ∧ Matched E i j F M D₀ false y x w :=
  ⟨fun h => ⟨((s.criterion x₀ y₀ w₀).mp h).1,
    ((s.criterion y₀ x₀ w₀).mp (s.sym x₀ y₀ w₀ h)).1⟩,
    fun h => s.byExtent x₀ y₀ w₀ h.1 h.2⟩

def triangle (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y z w : Obj X) :=
  line (atW (similar i j F M D x y) w)
    (line (atW (similar i j F M D x z) w) (atW (similar i j F M D y z) w))
def wedge (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y w : Obj X) :=
  prod (Name i F)
    (triangle i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next x) (next y) Prod.snd (next w))
def allTwo (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x w : Obj X) :=
  prod (Name i F) (wedge i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next x) Prod.snd (next w))
def triangles (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  fun q x w => allTwo i j F M D (hold x) (hold w) q

theorem triangleAt [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w) :
    Form E (triangle i j F M D₀ x y z w) j :=
  (funSpace ((s.similarAt x₀ y₀).typed.use w₀)
    (funSpace ((s.similarAt x₀ z₀).typed.use w₀)
      ((s.similarAt y₀ z₀).typed.use w₀))).level (by omega)

theorem wedgeAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Form E (wedge i j F M D₀ x y w) (max (i+1) j) := by
  let r := s.namesTy.drop
  exact makePi s.namesTy ((s.pull r).triangleAt (x₀.pull r) (y₀.pull r) s.namesTy.var (w₀.pull r))

theorem trianglesAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Form E (atW (Place.right (triangles i j F M D₀) x) w) (max (i+1) j) := by
  let r := s.namesTy.drop
  exact (makePi s.namesTy ((s.pull r).wedgeAt (x₀.pull r) s.namesTy.var
    (w₀.pull r))).level (by omega)

theorem useTriangle [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Has E (Place.right (triangles i j F M D₀) x) w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Has E (similar i j F M D₀ y z) w := by
  let n := s.namesTy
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
end VTree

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
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

omit [WithTrees] [Book] s in
theorem memberPull (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (x y : Obj X) (m : Y → X) :
    member i j F M D x y ∘ m =
      member i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := rfl

omit [WithTrees] [Book] s in
theorem trianglePull (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    triangles i j F M D ∘ m = triangles i j (F ∘ m) (M.to m) (D ∘ m) := rfl

theorem matchHere [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w)
    (b₀ : TermAt E b (Ix i F y)) (g₀ : Has E (visible i F D₀ y b) w) :
    Has E (member i j F M D₀ (below i F y b) z) w := by
  let c₀ := s.sub y₀ b₀
  let q := s.memberAt c₀ z₀
  refine s.seek (rev := true) c₀ x₀ w₀ q (s.backward x₀ y₀ w₀ h b₀ g₀) ?_
  intro Y L m v a r v₀ l₀ a₀ t₀ e₀
  let d := s.pull r
  let e := d.sub (x₀.pull r) a₀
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
  let h₂ := d'.useTriangle a' y' (d'.sub j' c') u₀ prior h₁ f'
  rw [memberPull,memberPull]
  exact d'.offer (rev := false) y' j' u₀ c' g' h₂

theorem viaMiddle [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Matched E i j F M D₀ false y z w := by
  intro Y L m v b r v₀ n b₀ g₀
  let h' := (s.similarAt x₀ y₀).move r (w₀.pull r) v₀ n (h.pull r)
  let k' := (s.similarAt x₀ z₀).move r (w₀.pull r) v₀ n (k.pull r)
  exact (s.pull r).matchHere (x₀.pull r) (y₀.pull r) (z₀.pull r) v₀
    (p.pull r) h' k' b₀ g₀

theorem checkedHere [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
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

theorem wedgeStep [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Earlier E i F M x (triangles i j F M D₀)) :
    Able E (wedge i j F M D₀ x y w) := by
  let r := s.namesTy.drop
  let u := s.pull r
  let x' := x₀.pull r
  let y' := y₀.pull r
  let w' := w₀.pull r
  exact Able.all s.namesTy (u.triangleAt x' y' s.namesTy.var w')
    (u.checkedHere x' y' s.namesTy.var w' (p.pull r))

theorem checkStep [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀)) :
    Has E (Place.right (triangles i j F M D₀) x) w := by
  let r := s.namesTy.drop
  let u := s.pull r
  let x' := x₀.pull r
  let w' := w₀.pull r
  exact Able.all s.namesTy (u.wedgeAt x' s.namesTy.var w')
    (u.wedgeStep x' s.namesTy.var w' (p.pull r))

theorem middle [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Has E (similar i j F M D₀ y z) w := by
  refine s.useTriangle x₀ y₀ z₀ w₀ (openMotive s.syntaxTy s.site (l := max (i+1) j)
    (H := triangles i j F M D₀) ?_ x₀ w₀ ?_) h k
  · intro Y L m a r a₀ Z K n v e v₀
    exact (s.pull (r.comp e)).trianglesAt (a₀.pull e) v₀
  · intro Y L m a v r a₀ v₀ e₀
    exact (s.pull r).checkStep a₀ v₀ e₀

theorem trans [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ y z) w) :
    Has E (similar i j F M D₀ x z) w :=
  s.middle y₀ x₀ z₀ w₀ (s.sym x₀ y₀ w₀ h) k

end Sense
end VTree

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
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem insert [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (b₀ : TermAt E b (Ix i F y))
    (h : Has E (visible i F D₀ y b) w)
    (h₀ : Has E (similar i j F M D₀ x (below i F y b)) w) :
    Has E (member i j F M D₀ x y) w :=
  s.offer (rev := false) x₀ y₀ w₀ b₀ h h₀

theorem changeMember [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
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
    (t'.middle (x₀.pull r) y' (t'.sub z' b₀) v₀ h' h₀)

theorem changeSet [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ y z) w) (k : Has E (member i j F M D₀ x y) w) :
    Has E (member i j F M D₀ x z) w := by
  refine s.byMember x₀ y₀ w₀ (s.memberAt x₀ z₀) k ?_
  intro Y L m v b r v₀ l₀ b₀ g₀ h₀
  let t' := s.pull r
  let x' := x₀.pull r
  let z' := z₀.pull r
  let c := t'.sub (y₀.pull r) b₀
  let h' := ((s.criterion y₀ z₀ w₀).mp h).1 r v₀ l₀ b₀ g₀
  exact t'.changeMember c x' z' v₀ (t'.sym x' c v₀ h₀) h'

theorem replace [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (u₀ : TermAt E u (Name i F)) (v₀ : TermAt E v (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x u) w) (k : Has E (similar i j F M D₀ y v) w) :
    Has E (member i j F M D₀ x y) w ↔ Has E (member i j F M D₀ u v) w :=
  ⟨fun a => s.changeSet u₀ y₀ v₀ w₀ k (s.changeMember x₀ u₀ y₀ w₀ h a),
    fun a => s.changeSet x₀ v₀ y₀ w₀ (s.sym y₀ v₀ w₀ k)
      (s.changeMember u₀ x₀ v₀ w₀ (s.sym x₀ u₀ w₀ h) a)⟩

theorem extension [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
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
      exact (h r v₀ z (u.sub c a₀)).mp (u.given c v₀ a₀ k₀)
    · intro Y L m v a r v₀ z a₀ k₀
      let u := s.pull r
      let c := y₀.pull r
      exact (h r v₀ z (u.sub c a₀)).mpr (u.given c v₀ a₀ k₀)

theorem conform [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : EqAt E x y (Name i F)) : Has E (similar i j F M D₀ x y) w :=
  (s.linkedVia s.computeAt y₀ y₀ x₀ w₀ (ObjectTrees.byRefl s.namesTy y₀ x₀ h.rev)).mp (s.self y₀ w₀)

end Sense
end VTree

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
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {H : Grid X}
def Respects (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v x y : Obj Y⦄, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) x y) v →
    Has L (Place.right (H ∘ m) x) v → Has L (Place.right (H ∘ m) y) v

def MemberStep (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D H : Grid X) (x w : Obj X) : Prop :=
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

theorem immediate [Deep j] [Deep i] (p : Batch E M (i+1) d (Name i F) H) (c : Respects E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (prior : Earlier E i F M x H) :
    MemberStep E i j F M D₀ H x w := by
  intro Y L m v y r v₀ _ y₀ k₀
  refine (s.pull r).byMember y₀ (x₀.pull r) v₀ (p.item r y₀) k₀ ?_
  intro Z K n t a e t₀ _ a₀ _ k
  let r' := r.comp e
  let u := s.pull r'
  let z := u.sub (x₀.pull r') a₀
  exact c r' z (y₀.pull e) t₀ (u.sym (y₀.pull e) z t₀ k) (prior r' t₀ a₀)

theorem setInduction [Deep j] [Deep i] [Layered.Fits d] (p : Batch E M (i+1) d (Name i F) H) (c : Respects E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
      MemberStep L i j (F ∘ m) (M.to m) (D₀ ∘ m) (H ∘ m) y v →
      Has L (Place.right (H ∘ m) y) v) :
    Has E (Place.right H x) w :=
  everyWorld s.syntaxTy s.site p x₀ w₀ fun r y₀ v₀ k =>
    step r y₀ v₀ ((s.pull r).immediate (p.pull r) (c.pull r) y₀ k)

end Sense
end VTree

end Annotated.Layered.Mahlo

end

/-! Present a name explicitly. Require judgemental equations for indices and children
only at constructors, and pointwise equivalence of guards at each position reached. -/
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

structure Shows (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (I : Obj X) (H : Grid X) (g z : Obj X) : Prop where
  code : TermAt E z (Name i F)
  input : Batch E M i j I H
  body : TermAt E g (line I (Name i F))
  index : Same E (Ix i F z) I i
  childAt : EqAt E (child i F z) g (line I (Name i F))
  atGate : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w a : Obj Y},
    Arrow L E m → Here L (M.to m) w → TermAt L a (I ∘ m) →
    (Has L (visible i (F ∘ m) (D ∘ m) (z ∘ m) a) w ↔ Has L (Place.right (H ∘ m) a) w)

omit [WithTrees] in
theorem Shows.pull (p : Shows E i j F M D₀ I H g z) (r : Arrow L E m) :
    Shows L i j (F ∘ m) (M.to m) (D₀ ∘ m) (I ∘ m) (H ∘ m) (g ∘ m) (z ∘ m) :=
  ⟨p.code.pull r,p.input.pull r,p.body.pull r,p.index.pull r,p.childAt.pull r,
    fun e => p.atGate (r.comp e)⟩

omit [WithTrees] in
theorem Shows.alternative {H' : Grid X} (p : Shows E i j F M D₀ I H g z)
    (u : Batch E M i j I H')
    (c : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w a : Obj Y},
      Arrow L E m → Here L (M.to m) w → TermAt L a (I ∘ m) →
      (Has L (Place.right (H ∘ m) a) w ↔ Has L (Place.right (H' ∘ m) a) w)) :
    Shows E i j F M D₀ I H' g z :=
  ⟨p.code,u,p.body,p.index,p.childAt,fun r v₀ a₀ => (p.atGate r v₀ a₀).trans (c r v₀ a₀)⟩

namespace Sense
variable (s : Sense E i j F M D₀)
include s

omit [Recipes] [WithTrees] in
theorem guardEq (u₀ : TermAt E u F) (v₀ : TermAt E v F) (e₀ : EqAt E u v F)
    (w₀ : Here E M w) :
    Same E (atW (Place.right D₀ u) w) (atW (Place.right D₀ v) w) j := by
  let q := s.syntaxTy
  exact sameFill q ((s.light q.drop q.var).typed.use (w₀.pull q.drop)) u₀ v₀ e₀

theorem showNode [Deep i] (k : Form E I i) (h : TermAt E f (line I F))
    (p : TermAt E g (line I (Name i F))) :
    Shows E i j F M D₀ I (hi D₀ I F f) g (node i F I f g) :=
  by
    let e := s.syntaxTy
    let z₀ := make e k h p
    let t := sizeBeta e k h p
    refine ⟨z₀,s.guards k h,p,t,childBeta e k h p,?_⟩
    intro Y L m w a r w₀ a₀
    let f₀ := e.wk r
    let e₀ := arrowAlong (t.rev.pull r) f₀.same ((gatesBeta e k h p).rev.pull r) a₀.same
    let b' := (s.pull r).guardEq e₀.second e₀.first e₀.rev w₀
    exact ⟨fun z => z.byEq b',fun z => z.byEq b'.rev⟩

end Sense
end VTree

end Annotated.Layered.Mahlo

/-! Recover membership from any such presentation. An index available at one point
need not admit a global choice. -/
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

variable {H : Grid X} {R₀ : Place.Row X}

namespace Shows
variable (p : Shows E i j F M D₀ I H g z) (s : Sense E i j F M D₀)
include p

omit [WithTrees] in
theorem field (a₀ : TermAt E a I) : TermAt E a (Ix i F z) :=
  a₀.conv p.index.rev

include s

theorem computeChild [Deep i] (a₀ : TermAt E a I) :
    EqAt E (below i F z a) (call I (Name i F) g a) (Name i F) :=
  (arrowAlong p.index.rev s.namesTy.same p.childAt.rev a₀.same).rev

theorem actual [Deep i] (a₀ : TermAt E a I) :
    TermAt E (call I (Name i F) g a) (Name i F) :=
  use p.input.size s.namesTy p.body a₀

theorem put [Deep j] [Deep i] (w₀ : Here E M w) (a₀ : TermAt E a I) (h : Has E (Place.right H a) w) :
    Has E (member i j F M D₀ (call I (Name i F) g a) z) w := by
  let c := p.field a₀
  let k := (p.atGate (GeneralIIR.Tight.Section.Arrow.refl E) w₀ a₀).mpr h
  exact s.insert (p.actual s a₀) p.code w₀ c k
    (s.conform (p.actual s a₀) (s.sub p.code c) w₀ (p.computeChild s a₀).rev)

theorem enter [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a I) (h : Has E (Place.right H a) w)
    (e₀ : Has E (similar i j F M D₀ x (call I (Name i F) g a)) w) :
    Has E (member i j F M D₀ x z) w :=
  s.changeMember (p.actual s a₀) x₀ p.code w₀ (s.sym x₀ (p.actual s a₀) w₀ e₀)
    (p.put s w₀ a₀ h)

theorem casesAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (q : Fixed E M l R₀) (h : Has E (member i j F M D₀ x z) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (I ∘ m) →
      Has L (Place.right (H ∘ m) a) v →
      Has L (similar i j (F ∘ m) (M.to m) (D₀ ∘ m) (x ∘ m) (call (I ∘ m) (Name i (F ∘ m)) (g ∘ m) a)) v →
      Has L (R₀ ∘ m) v) :
    Has E R₀ w := by
  refine s.byMember x₀ p.code w₀ q h ?_
  intro Y L m v a r v₀ z' a₀ b₀ h₀
  let d := s.pull r
  let p' := p.pull r
  let t := a₀.conv p'.index
  let c := p'.actual d t
  let u := d.sub p'.code a₀
  exact k r v₀ z' t ((p.atGate r v₀ t).mp b₀)
    (d.trans (x₀.pull r) u c v₀ h₀ (d.conform u c v₀ (p'.computeChild d t)))

end Shows
end VTree

end Annotated.Layered.Mahlo
