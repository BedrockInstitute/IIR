module

public import IIR.ReflectionTruth.Extensionality

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000

section
set_option maxHeartbeats 720000

/-! Interpret bounded existence over the small type of branches of the given name.
Elimination still admits a witness name after any change of base at any future
position. -/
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

variable {R₁ : Place.Row X}

structure Statement (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (G : Grid X) :
    Prop where
  sense : Sense E i j F M D
  dataAt : Batch E M (i+1) j (Name i F) G
  same : Respects E i j F M D G

def find (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x : Obj X) (G : Grid X) :=
  someAt M (Ix i F x) (screened i j F (marks D) x G)

namespace Statement
variable (p : Statement E i j F M D₀ G)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Statement L i j (F ∘ m) (M.to m) (D₀ ∘ m) (G ∘ m) :=
  ⟨p.sense.pull r,p.dataAt.pull r,p.same.pull r⟩

theorem belowAt [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) :
    Fixed E M j (find i j F M D₀ x G) :=
  ((p.sense.core.chooseChild x₀ p.dataAt).anyRow p.sense.core.site).levelAt
    (by have := p.sense.core.width; omega)

theorem actual [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F))
    (w₀ : Here E M w) (a₀ : TermAt E a (Ix i F x))
    (g : Has E (visible i F D₀ x a) w) (d : Has E (Place.right G (below i F x a)) w) :
    Has E (find i j F M D₀ x G) w :=
  (p.sense.core.chooseChild x₀ p.dataAt).witness p.sense.core.site w₀ a₀
    ((p.sense.core.refineAt x₀ p.dataAt a₀ w₀).mpr ⟨g,d⟩)

theorem give [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (y₀ : TermAt E y (Name i F))
    (h : Has E (member i j F M D₀ y x) w) (d : Has E (Place.right G y) w) :
    Has E (find i j F M D₀ x G) w := by
  refine p.sense.byMember y₀ x₀ w₀ (p.belowAt x₀) h ?_
  intro Y L m v a r v₀ e a₀ g k
  let s := p.pull r
  let x' := x₀.pull r
  let z := (p.dataAt.part y₀).move r (w₀.pull r) v₀ e (d.pull r)
  exact s.actual x' v₀ a₀ g (p.same r (y₀.pull r) (s.sense.core.sub x' a₀) v₀ k z)

theorem useAt [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (t : Fixed E M d T) (h : Has E (find i j F M D₀ x G) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) y (x ∘ m)) v →
      Has L (Place.right (G ∘ m) y) v → Has L (T ∘ m) v) : Has E T w := by
  let s := p.sense
  refine (s.core.chooseChild x₀ p.dataAt).obtainSome s.core.site t w₀ h ?_
  intro Y L m v a r v₀ e a₀ g
  let u := s.pull r
  let x' := x₀.pull r
  let z := (u.core.refineAt x' (p.dataAt.pull r) a₀ v₀).mp g
  exact k r v₀ e (u.core.sub x' a₀) (u.given x' v₀ a₀ z.1) z.2

theorem exchange [Deep i] [Layered.Fits j] (q : Statement E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (c : Has E (similar i j F M D₀ x y) w)
    (r : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L t (Name i (F ∘ m)) →
      Has L (Place.right (G ∘ m) t) v → Has L (Place.right (H ∘ m) t) v)
    (h : Has E (find i j F M D₀ x G) w) : Has E (find i j F M D₀ y H) w := by
  refine p.useAt x₀ w₀ (q.belowAt y₀) h ?_
  intro Y L m v z d v₀ e z₀ f k
  let g := (p.sense.similarAt x₀ y₀).move d (w₀.pull d) v₀ e (c.pull d)
  let u := q.pull d
  exact u.give (y₀.pull d) v₀ z₀
    (u.sense.changeSet z₀ (x₀.pull d) (y₀.pull d) v₀ g f) (r d v₀ e z₀ k)

end Statement
end VTree.DomainTests

end Annotated.Layered.Mahlo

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

variable {N : Room X} {D₁ : Deck X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

namespace Bounded
open VTree.Bounded (Code Env change consChange)
variable {k : Nat} {ρ σ : Fin k → Obj X}

def val (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) :
    {k : Nat} → Code k → (Fin k → Obj X) → Place.Row X
  | _, .mem x y, ρ => member i j F M D (ρ x) (ρ y)
  | _, .deny t, ρ => Place.no M (val i j F M D t ρ)
  | _, .meet t u, ρ => both j (val i j F M D t ρ) (val i j F M D u ρ)
  | _, .seek y t, ρ => find i j F M D (ρ y)
      (fun r a => val i j F M D t (SetLogic.cons (hold a) ρ) r)

def openAt (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (T : Code (k+1)) (ρ : Fin k → Obj X) : Grid X :=
  fun r a => val i j F M D T (SetLogic.cons (hold a) ρ) r
omit [Book] [WithTrees] in
theorem shiftVal (A : Code k) (ρ : Fin k → Obj X) (m : Y → X) :
    val i j F M D₀ A ρ ∘ m =
      val i j (F ∘ m) (M.to m) (D₀ ∘ m) A (change ρ m) := by
  induction A with
  | mem x y => rfl
  | deny t h =>
    change Place.no (M.to m) (val i j F M D₀ t ρ ∘ m) = _
    rw [h, val]
  | meet t u h g =>
    change both j (val i j F M D₀ t ρ ∘ m) (val i j F M D₀ u ρ ∘ m) = _
    rw [h,g,val]
  | seek y t h =>
    have e : openAt i j F M D₀ t ρ ∘ m =
        openAt i j (F ∘ m) (M.to m) (D₀ ∘ m) t (change ρ m) := by
      funext r a
      have k := h (SetLogic.cons (hold a) ρ)
      rw [consChange] at k
      exact congrFun k r
    change find i j (F ∘ m) (M.to m) (D₀ ∘ m) (ρ y ∘ m)
        (openAt i j F M D₀ t ρ ∘ m) = _
    rw [e]
    rfl

omit [Book] [WithTrees] in
theorem agrees (A : Code k) (ρ σ : Fin k → Obj X) (r : X)
    (h : ∀ t, ρ t r = σ t r) : val i j F M D₀ A ρ r = val i j F M D₀ A σ r := by
  let m := fun _ : Unit => r
  have h' : change ρ m = change σ m := funext fun t => funext fun _ => h t
  have e : val i j F M D₀ A ρ ∘ m = val i j F M D₀ A σ ∘ m := by
    rw [shiftVal,shiftVal,h']
  exact congrFun e ()

omit [Book] [WithTrees] in
theorem shiftOpen (A : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) :
    openAt i j F M D₀ A ρ ∘ m =
      openAt i j (F ∘ m) (M.to m) (D₀ ∘ m) A (change ρ m) := by
  funext r a
  have k := shiftVal (i:=i) (j:=j) (F:=F) (M:=M) (D₀:=D₀) A (SetLogic.cons (hold a) ρ) m
  rw [consChange] at k
  exact congrFun k r

omit [Book] [WithTrees] in
theorem entry (A : Code (k+1)) (ρ : Fin k → Obj X) (x : Obj X) :
    Place.right (openAt i j F M D₀ A ρ) x = val i j F M D₀ A (SetLogic.cons x ρ) := by
  funext r
  apply agrees A (SetLogic.cons (hold (x r)) ρ)
  intro t
  cases t using Fin.cases <;> rfl

end Bounded
end VTree.DomainTests

end Annotated.Layered.Mahlo

/-! Form the parameter tuple one name at a time. Substitution and extension by a
bounded variable require name equality only at the current observation point. -/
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

variable {R₁ : Place.Row X}

namespace Bounded
open VTree.Bounded (Code Env change consChange)
variable {k : Nat} {ρ σ : Fin k → Obj X}

def Align (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (ρ σ : Fin k → Obj X) (w : Obj X) : Prop :=
  ∀ z, Has E (similar i j F M D (ρ z) (σ z)) w

omit [Recipes] [WithTrees] in
theorem Align.more (h : Align E i j F M D₀ ρ σ w)
    (p : Has E (similar i j F M D₀ x y) w) :
    Align E i j F M D₀ (SetLogic.cons x ρ) (SetLogic.cons y σ) w := by
  intro z
  cases z using Fin.cases with
  | zero => exact p
  | succ a => exact h a

theorem align [Deep i] [Layered.Fits j] (h : Env E i F ρ) (s : Sense E i j F M D₀) (w₀ : Here E M w) :
    Align E i j F M D₀ ρ ρ w := fun z => s.self (h z) w₀

theorem Align.symm [Layered.Fits j] [Deep i] (h : Align E i j F M D₀ ρ σ w)
    (s : Sense E i j F M D₀) (p : Env E i F ρ) (q : Env E i F σ) (w₀ : Here E M w) :
    Align E i j F M D₀ σ ρ w :=
  fun z => s.sym (p z) (q z) w₀ (h z)

omit [WithTrees] in
theorem Align.push [Deep i] [Layered.Fits j] {u : Obj Y} (h : Align E i j F M D₀ ρ σ w)
    (s : Sense E i j F M D₀) (p : Env E i F ρ) (q : Env E i F σ) (w₀ : Here E M w)
    (r : Arrow L E m) (u₀ : Here L (M.to m) u) (z : Way L (M.to m) (w ∘ m) u) :
    Align L i j (F ∘ m) (M.to m) (D₀ ∘ m) (change ρ m) (change σ m) u :=
  fun t => (s.similarAt (p t) (q t)).move r (w₀.pull r) u₀ z ((h t).pull r)

structure Works (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (A : Code k) : Prop where
  model : Sense E i j F M D
  valid : ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ : Fin k → Obj Y}, Arrow L E m →
    Env L i (F ∘ m) ρ → Fixed L (M.to m) j (val i j (F ∘ m) (M.to m) (D ∘ m) A ρ)
  cohere : ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ σ : Fin k → Obj Y} {v : Obj Y},
    Arrow L E m → Env L i (F ∘ m) ρ → Env L i (F ∘ m) σ → Here L (M.to m) v →
    Align L i j (F ∘ m) (M.to m) (D ∘ m) ρ σ v →
    Has L (val i j (F ∘ m) (M.to m) (D ∘ m) A ρ) v →
    Has L (val i j (F ∘ m) (M.to m) (D ∘ m) A σ) v

namespace Works
variable {P : Code k} {A : Code (k+1)}

omit [WithTrees] in
theorem pull (h : Works E i j F M D₀ P) (r : Arrow L E m) :
    Works L i j (F ∘ m) (M.to m) (D₀ ∘ m) P :=
  ⟨h.model.pull r,fun e => h.valid (r.comp e),fun e => h.cohere (r.comp e)⟩

omit [WithTrees] in
theorem point (h : Works E i j F M D₀ P) (p : Env E i F ρ) :
    Fixed E M j (val i j F M D₀ P ρ) := h.valid (GeneralIIR.Tight.Section.Arrow.refl E) p

theorem scope [Layered.Fits j] [Deep i] (h : Works E i j F M D₀ A) (p : Env E i F ρ) :
    Statement E i j F M D₀ (openAt i j F M D₀ A ρ) := by
  refine ⟨h.model,⟨h.model.core.namesTy,?_⟩,?_⟩
  · intro Y L m a r a₀
    rw [shiftOpen,entry]
    exact h.valid r ((p.pull r).more a₀)
  · intro Y L m v a b r a₀ b₀ v₀ h'
    rw [shiftOpen,entry,entry]
    let q := p.pull r
    exact h.cohere r (q.more a₀) (q.more b₀) v₀ ((align q (h.model.pull r) v₀).more h')
end Works

end Bounded
end VTree.DomainTests

end Annotated.Layered.Mahlo

/-! Interpret bounded formulas at any given level. Negation transports name equality
through all later contexts and positions. Each subformula gives a small assertion at
the same level, stable under double denial. -/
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

variable {R₁ : Place.Row X}

namespace Bounded
open VTree.Bounded (Code Env change consChange)
variable {k : Nat} {ρ σ : Fin k → Obj X}

namespace Works
variable {C B : Code k} {A : Code (k+1)}

theorem atom [Deep i] [Layered.Fits j] (s : Sense E i j F M D₀) (a b : Fin k) :
    Works E i j F M D₀ (.mem a b) := by
  refine ⟨s,?_,?_⟩
  · intro Y L m ρ r p
    exact (s.pull r).memberAt (p a) (p b)
  · intro Y L m ρ σ v r p q v₀ c
    exact ((s.pull r).replace (p a) (p b) (q a) (q b) v₀ (c a) (c b)).mp

omit [WithTrees] in
theorem conj [Layered.Fits j] (h : Works E i j F M D₀ C) (g : Works E i j F M D₀ B) :
    Works E i j F M D₀ (.meet C B) := by
  refine ⟨h.model,?_,?_⟩
  · intro Y L m ρ r p
    exact (h.model.core.site.pull r).meetAt (h.valid r p) (g.valid r p)
  · intro Y L m ρ σ v r p q v₀ c hh
    let z := (paired (h.valid r p) (g.valid r p) v₀).mp hh
    exact (paired (h.valid r q) (g.valid r q) v₀).mpr
      ⟨h.cohere r p q v₀ c z.1,g.cohere r p q v₀ c z.2⟩

theorem inverse [Layered.Fits j] [Deep i] (h : Works E i j F M D₀ C) :
    Works E i j F M D₀ (.deny C) := by
  refine ⟨h.model,?_,?_⟩
  · intro Y L m ρ r p
    exact (h.valid r p).flip (h.model.core.site.pull r)
  · intro Y L m ρ σ v r p q v₀ c hh
    let s := h.model.pull r
    refine s.core.site.dismiss (h.valid r q).typed v₀ ?_
    intro Z K n b t b₀ e h'
    let jh := (c.symm s p q v₀).push s q p v₀ t b₀ e
    rw [shiftVal] at h'
    refine (s.core.site.pull t).refute ((h.valid r p).typed.pull t) (v₀.pull t) (hh.pull t) b₀ e ?_
    rw [shiftVal]
    exact h.cohere (r.comp t) (q.pull t) (p.pull t) b₀ jh h'

theorem existsOf [Layered.Fits j] [Deep i] (h : Works E i j F M D₀ A) (a : Fin k) :
    Works E i j F M D₀ (.seek a A) := by
  refine ⟨h.model,?_,?_⟩
  · intro Y L m ρ r p
    exact ((h.pull r).scope p).belowAt (p a)
  · intro Y L m ρ σ v r p q v₀ c
    let s := h.model.pull r
    let g := h.pull r
    refine (g.scope p).exchange (H:=openAt i j (F ∘ m) (M.to m) (D₀ ∘ m) A σ) (g.scope q) (p a) (q a) v₀ (c a) ?_
    intro Z K n u x t u₀ e x₀
    rw [shiftOpen,shiftOpen,entry,entry]
    exact g.cohere t ((p.pull t).more x₀) ((q.pull t).more x₀) u₀
      ((c.push s p q v₀ t u₀ e).more ((s.pull t).self x₀ u₀))

end Works

theorem semantics [Deep i] [Layered.Fits j] (s : Sense E i j F M D₀) (A : Code k) : Works E i j F M D₀ A := by
  induction A with
  | mem a b => exact Works.atom s a b
  | deny _ h => exact h.inverse
  | meet _ _ h g => exact h.conj g
  | seek y _ h => exact h.existsOf y

end Bounded
end VTree.DomainTests

end Annotated.Layered.Mahlo

end

end

section
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D G H : Grid X} {P Q π : Place.Row X}
open Guard

section
/-! The source comparison and membership codes have not changed. The
target uses their stable values, taken at actual branches. -/
open VTree.Bounded (Code Env change)
variable {k : Nat}
variable (s : Model.Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))

include s x₀ y₀ in
theorem testEach [Deep i] :
    Model.Indexed E i j F M D (Ix i (Name i F) y) (memberTests i F t x y)
      (checks i j (Name i F) M (packet i F t D) false x y) := by
  refine ⟨size s.target.syntaxTy y₀,?_⟩
  intro Y L m a r a₀
  rw [memberTestsMove]
  let u := s.pull r
  exact equality u (x₀.pull r) (u.target.sub (y₀.pull r) a₀)

include s x₀ y₀ in
theorem membership [Layered.Fits j] [Deep i] :
    Model.Represents E i j F M D (containsName i F t x y)
      (member i j (Name i F) M (packet i F t D) x y) :=
  (Model.gatesRead s (size s.target.syntaxTy y₀) (gates s.target.syntaxTy y₀)).some s
    (testEach s x₀ y₀)

def MatrixHolds (i j : Nat) (c : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {F t : Obj X} {M : Room X} {D : Grid X},
    Model.Laws E i j F t M D → ∀ {ρ : Fin k → Obj X},
    Env E i (Name i F) ρ →
    Model.Represents E i j F M D (matrixAt i c F t ρ)
      (Bounded.val i j (Name i F) M (packet i F t D) c ρ)

omit [Book] [WithTrees] in
theorem belowAtArg (i j : Nat) (F t y : Obj X) (M : Room X) (D : Grid X)
    (p : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) (a : Obj Y) :
    Place.right (atChild i (Name i F) y (Bounded.openAt i j (Name i F) M (packet i F t D) p ρ) ∘ m) a =
    Bounded.val i j (Name i (F ∘ m)) (M.to m) (packet i (F ∘ m) (t ∘ m) (D ∘ m))
      p (SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m)) := by
  change Place.right (Bounded.openAt i j (Name i F) M (packet i F t D) p ρ ∘ m)
    (below i (Name i (F ∘ m)) (y ∘ m) a) = _
  rw [Bounded.shiftOpen,nameMove,packetMove,Bounded.entry]

theorem branchTest [Deep i] {c : Code (k+1)} (p : MatrixHolds i j c)
    (s : Model.Laws E i j F t M D) {ρ : Fin k → Obj X}
    (d : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Model.Indexed E i j F M D (Ix i (Name i F) y)
      (Function.curry (matrixAt i c (next F) (next t) (onBranches i F y ρ)))
      (atChild i (Name i F) y (Bounded.openAt i j (Name i F) M (packet i F t D) c ρ)) := by
  refine ⟨size s.target.syntaxTy y₀,?_⟩
  intro Y L m a r a₀
  rw [branchBody,belowAtArg]
  exact p (s.pull r) ((d.pull r).more ((s.target.pull r).sub (y₀.pull r) a₀))

theorem matrixSound (i j : Nat) [Deep i] [Layered.Fits j] (c : Code k) : MatrixHolds i j c := by
  induction c with
  | mem x y =>
    intro X E F t M D s ρ d
    exact membership s (d x) (d y)
  | deny p a =>
    intro X E F t M D s ρ d
    exact (a s d).not s
  | meet p q a b =>
    intro X E F t M D s ρ d
    exact (a s d).and s (b s d)
  | seek y c a =>
    intro X E F t M D s ρ d
    exact (Model.gatesRead s (size s.target.syntaxTy (d y)) (gates s.target.syntaxTy (d y))).some
      s (branchTest a s d (d y))

end

section
/-! The actual upper room. All matrix codes remain unchanged. -/
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
variable {a₀ : Field X} {c : Guard.Outer.Table X} {k : Nat} {ρ : Fin k → Obj X}

def localDeck (i : Nat) (M : Room X) (G : Grid X) :=
  packet i (family i M.pt) (bright i M) G

variable [WithComputation] [Charged 0] [Charged i] [Deep i]
theorem outerSense (u : Site E i M) (s : Guard.Outer.Interpretation E i M a₀ π c G) :
    Sense E i (i+1) (localNames i M) (c.room i) (localDeck i M G) :=
  read (Model.outer u s)

theorem outerMatrix (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code k) (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w) :
    Guard.Outer.Force E i M a₀ π (c.entry w) (localCode i M B ρ) ↔
      Has E (Bounded.val i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ) w := by
  have v := s.positions.actual w₀
  have d := matrixSound i (i+1) B (Model.outer v.origin.source s) h
  exact (s.here d.code w₀).symm.trans (d.atPoint w₀)

end

end Annotated.Layered.Mahlo.VTree.DomainTests

end

end

/-! The diagram reads the same bounded formulas on open substitutions.
Its equality has the old width and only the truth of a comparison uses the new room. -/
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y : w.D}
open Bounded (Code formula)
open SetLogic (cons)

def values (w : Point) (ρ : w.args k) : Fin k → Obj w.X := fun z => (ρ z).val
omit [WithTrees] in
theorem valuesAt (w : Point) (ρ : w.args k) :
    Bounded.Env w.base w.i w.F (values w ρ) := fun t => (ρ t).property

def move (a : Step w v) (ρ : w.args k) : v.args k := fun t => send a (ρ t)
def test (w : Point) (A : Code k) (ρ : w.args k) :=
  DomainTests.Bounded.val w.i (w.i+1) w.F w.room w.deck A (values w ρ)
abbrev reads (w : Point) (A : Code k) (ρ : w.args k) := w.sees (test w A ρ)

theorem fixed (w : Point) (A : Code k) (ρ : w.args k) :
    Fixed w.base w.room (w.i+1) (test w A ρ) :=
  (DomainTests.Bounded.semantics w.view A).point (valuesAt w ρ)

omit [WithTrees] in
theorem rolled {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (z : Here L (w.room.to m) t)
    (e : Way L (w.room.to m) (w.term ∘ m) t) (A : Code k) (ρ : w.args k) :
    test w A ρ ∘ m = test (w.after r z) A (move (Step.along w r z e) ρ) :=
  DomainTests.Bounded.shiftVal A (values w ρ) m

theorem pushed (A : Code k) (a : Step w v) (h : reads w A ρ) :
    reads v A (move a ρ) := by
  induction a with
  | stay => exact h
  | comp _ _ g k => exact k (g h)
  | along w r z e =>
    unfold reads
    rw [← rolled]
    exact (fixed w A ρ).move r (w.here.pull r) z e (h.pull r)
theorem contradicted (w : Point) (A : Code k) (ρ : w.args k)
    (h : reads w (.deny A) ρ) (p : reads w A ρ) : w.endAt :=
  w.site.against (fixed w A ρ).typed w.here h p

theorem absence (w : Point) (A : Code k) (ρ : w.args k) :
    reads w (.deny A) ρ ↔
      ∀ {v : Point} (a : Step w v), reads v A (move a ρ) → v.endAt := by
  constructor
  · intro p v a h
    exact contradicted v A _ (pushed _ a p) h
  · intro f
    refine w.site.dismiss (fixed w A ρ).typed w.here ?_
    intro Y L m t r z e h
    change Has L (test w A ρ ∘ m) t at h
    rw [rolled r z e] at h
    exact f (.along w r z e) h

theorem restore (A : Code k) (ρ : w.args k)
    (e : ∀ {v : Point} (a : Step w v),
      (∀ {u : Point} (b : Step v u), reads u A (move b (move a ρ)) → u.endAt) → v.endAt) :
    reads w A ρ :=
  (fixed w A ρ).extract w.here
    ((absence w (.deny A) ρ).mpr fun a h => e a ((absence _ A _).mp h))
def truth (A : Code k) : frame.Truth k where
  atW := fun {w} ρ => reads w A ρ
  push := fun {_ _} a {_} h => pushed A a h
  stable := fun {_ _} h => restore A _ h

omit [WithTrees] in
theorem valuesCons (x : w.D) (ρ : w.args k) :
    values w (cons x ρ) = cons x.val (values w ρ) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem notAt (A : Code k) :
    truth (.deny A) = (truth A).deny :=
  Frame.Truth.equal fun ρ => absence _ A ρ

theorem bothAt (A B : Code k) :
    truth (.meet A B) = (truth A).meet (truth B) :=
  Frame.Truth.equal (fun {w : Point} ρ => paired (fixed w A ρ) (fixed w B ρ) (Point.here w))

def condition (d : Fin k) (A : Code (k+1)) := Code.meet (.mem 0 d.succ) A

theorem witness (d : Fin k) (A : Code (k+1)) (x : w.D)
    (h : reads w (condition d A) (cons x ρ)) : reads w (.seek d A) ρ := by
  let p := (DomainTests.Bounded.semantics w.view A).scope (valuesAt w ρ)
  let u := (paired (fixed w (.mem 0 d.succ) (cons x ρ)) (fixed w A (cons x ρ)) w.here).mp h
  refine p.give (ρ d).property w.here x.property u.1 ?_
  rw [DomainTests.Bounded.entry,← valuesCons x]
  exact u.2

theorem use (d : Fin k) (A : Code (k+1))
    (h : reads w (.seek d A) ρ)
    (g : ∀ {v : Point} (a : Step w v) (x : v.D),
      reads v (condition d A) (cons x (move a ρ)) → v.endAt) : w.endAt := by
  let p := (DomainTests.Bounded.semantics w.view A).scope (valuesAt w ρ)
  refine p.useAt (ρ d).property w.here w.site.stopped h ?_
  intro Y L m t y r z e y₀ hy h₀
  let v := w.after r z
  let a := Step.along w r z e
  let x : v.D := ⟨y,y₀⟩
  let σ := cons x (move a ρ)
  apply g a x
  refine (paired (fixed v (.mem 0 d.succ) σ) (fixed v A σ) v.here).mpr ⟨hy,?_⟩
  rw [DomainTests.Bounded.shiftOpen,DomainTests.Bounded.entry] at h₀
  unfold test σ
  rw [valuesCons]
  exact h₀

theorem seekAt (d : Fin k) (A : Code (k+1)) :
    truth (.seek d A) = (truth (condition d A)).someAt := by
  apply Frame.Truth.equal
  intro w ρ
  constructor
  · intro h v a k₀
    exact use d A (w:=v) (ρ:=move a ρ) (pushed _ a h)
      (fun b x e => k₀ b x (Step.stay _) e)
  · intro h
    refine restore (.seek d A) ρ ?_
    intro v a e
    apply h a
    intro u b x o c jh
    have r := Frame.insert (M:=frame) c (frame.move b (frame.move a ρ)) x
    rw [r] at jh
    exact e (.comp b c) (witness d A _ jh)
def diagram (ad : frame.Truth 1) :
    Diagram frame where
  mem := truth (.mem 0 1)
  ad := ad

theorem interpretation (ad : frame.Truth 1) (A : Code k) :
    (diagram ad).val (formula A) = truth A := by
  induction A with
  | mem x y => rfl
  | deny t h => rw [formula,Diagram.opposite,h,notAt]
  | meet t u h g => rw [formula,Diagram.val,h,g,bothAt]
  | seek y t h =>
    rw [formula,SetLogic.bex,Diagram.val,Diagram.val,h,seekAt,condition,bothAt]
    rfl

abbrev Sat (ad : frame.Truth 1) (w : Point) (ρ : w.args k) (A : SetLogic.F k) :=
  (diagram ad).Holds (w:=w) ρ A

theorem matrixAt (ad : frame.Truth 1) (w : Point) (ρ : w.args k) (A : Code k) :
    Sat ad w ρ (formula A) ↔ reads w A ρ := by
  unfold Sat Diagram.Holds
  rw [interpretation]
  rfl

def blank : frame.Truth 1 where
  atW := fun {_} _ => True
  push := fun {_ _} _ {_} _ => trivial
  stable := fun {_ _} _ => trivial
abbrev related (w : Point) (x y : w.D) :=
  w.sees (DomainTests.similar w.i (w.i+1) w.F w.room w.deck x.val y.val)
abbrev inside (w : Point) (x y : w.D) :=
  w.sees (DomainTests.member w.i (w.i+1) w.F w.room w.deck x.val y.val)
theorem persist (a : Step w v) (p : inside w x y) :
    inside v (send a x) (send a y) :=
  pushed (.mem 0 1) a (ρ:=cons x (fun _ : Fin 1 => y)) p

omit [WithTrees] in
theorem relay (a : Step w v) (p : related w x y) :
    related v (send a x) (send a y) := by
  induction a with
  | stay => exact p
  | comp _ _ a b => exact b (a p)
  | along w r z e =>
    exact (w.view.similarAt x.property y.property).move r
      (w.here.pull r) z e (p.pull r)
theorem relatedRefl (x : w.D) : related w x x :=
  w.view.self x.property w.here

theorem resize {x' y' : w.D} (p : related w x x') (q : related w y y') :
    inside w x y ↔ inside w x' y' :=
  w.view.replace x.property y.property x'.property y'.property w.here p q

theorem extent (w : Point) (x y : w.D) :
    related w x y ↔ ∀ {v : Point} (a : Step w v) (z : v.D),
      (inside v z (send a x) ↔ inside v z (send a y)) := by
  constructor
  · exact fun p {_} a z => resize (relatedRefl z) (relay a p)
  · intro h
    refine (w.view.extension x.property y.property w.here).mpr ?_
    intro Y L m t u r z e u₀
    exact h (.along w r z e) ⟨u,u₀⟩

abbrev localDiagram := diagram blank
abbrev At (w : Point) (ρ : w.args k) (A : SetLogic.F k) := Sat blank w ρ A

end Annotated.Layered.Mahlo.VTree.ReflectionStep
