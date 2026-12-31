module

public import IIR.Sites.Closure

@[expose] public section

set_option autoImplicit false

section
/-! Cover all formulas admitted by SetLogic.Matrix. Decoding the four constructors
recovers the original formulas, with disjunction and bounded universal quantification
expanded using the original syntax of negation. -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

inductive Code : Nat → Type where
  | mem {k : Nat} (x y : Fin k) : Code k
  | deny {k : Nat} (t : Code k) : Code k
  | meet {k : Nat} (t u : Code k) : Code k
  | seek {k : Nat} (y : Fin k) (t : Code (k+1)) : Code k

def formula : {k : Nat} → Code k → SetLogic.F k
  | _, .mem x y => .mem x y
  | _, .deny t => SetLogic.neg (formula t)
  | _, .meet t u => .and (formula t) (formula u)
  | _, .seek y t => SetLogic.bex y (formula t)

omit [Recipes] [Book] [WithTrees] in
theorem involution (A : SetLogic.F k) : SetLogic.neg (SetLogic.neg A) = A := by
  induction A <;> simp_all only [SetLogic.neg]

omit [Recipes] [Book] [WithTrees] in
theorem reify {A : SetLogic.F k} (h : SetLogic.Matrix A) : ∃ t, formula t = A := by
  induction h with
  | @pos n x y => exact ⟨.mem x y,rfl⟩
  | @negated n x y => exact ⟨.deny (.mem x y),rfl⟩
  | both _ _ h₀ k₀ =>
    obtain ⟨t,rfl⟩ := h₀
    obtain ⟨u,rfl⟩ := k₀
    exact ⟨.meet t u,rfl⟩
  | either _ _ h₀ k₀ =>
    obtain ⟨t,rfl⟩ := h₀
    obtain ⟨u,rfl⟩ := k₀
    exact ⟨.deny (.meet (.deny t) (.deny u)),by simp only [formula,SetLogic.neg,involution]⟩
  | @every n x A _ h₀ =>
    obtain ⟨t,rfl⟩ := h₀
    exact ⟨.deny (.seek x (.deny t)),by simp only [formula,SetLogic.bex,SetLogic.ball,SetLogic.neg,involution]⟩
  | @some n x A _ h₀ =>
    obtain ⟨t,rfl⟩ := h₀
    exact ⟨.seek x t,rfl⟩

def val (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) :
    {k : Nat} → Code k → (Fin k → Obj X) → Place.Row X
  | _, .mem x y, ρ => member i j F M D (ρ x) (ρ y)
  | _, .deny t, ρ => Place.no M (val i j F M D t ρ)
  | _, .meet t u, ρ => both j (val i j F M D t ρ) (val i j F M D u ρ)
  | _, .seek y t, ρ => find i j F M D (ρ y)
      (fun r a => val i j F M D t (SetLogic.cons (hold a) ρ) r)

def openAt (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (T : Code (k+1)) (ρ : Fin k → Obj X) : Grid X :=
  fun r a => val i j F M D T (SetLogic.cons (hold a) ρ) r
def change (ρ : Fin k → Obj X) (m : Y → X) : Fin k → Obj Y := fun t => ρ t ∘ m

omit [Recipes] [Book] [WithTrees] in
theorem consChange (x : Obj X) (ρ : Fin k → Obj X) (m : Y → X) :
    change (SetLogic.cons x ρ) m = SetLogic.cons (x ∘ m) (change ρ m) := by
  funext t
  cases t using Fin.cases <;> rfl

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
end VTree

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
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

def Env (E : Base X) (i : Nat) (F : Obj X) (ρ : Fin k → Obj X) : Prop :=
  ∀ z, TermAt E (ρ z) (Name i F)

def Align (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (ρ σ : Fin k → Obj X) (w : Obj X) : Prop :=
  ∀ z, Has E (similar i j F M D (ρ z) (σ z)) w

omit [WithTrees] in
theorem Env.pull (h : Env E i F ρ) (r : Arrow L E m) :
    Env L i (F ∘ m) (change ρ m) := fun z => (h z).pull r

omit [WithTrees] in
theorem Env.more (h : Env E i F ρ) (x₀ : TermAt E x (Name i F)) :
    Env E i F (SetLogic.cons x ρ) := by
  intro z
  cases z using Fin.cases with
  | zero => exact x₀
  | succ a => exact h a

omit [WithTrees] in
theorem Align.more (h : Align E i j F M D₀ ρ σ w)
    (p : Has E (similar i j F M D₀ x y) w) :
    Align E i j F M D₀ (SetLogic.cons x ρ) (SetLogic.cons y σ) w := by
  intro z
  cases z using Fin.cases with
  | zero => exact p
  | succ a => exact h a

theorem Env.align [Deep i] [Deep j] (h : Env E i F ρ) (s : Sense E i j F M D₀) (w₀ : Here E M w) :
    Align E i j F M D₀ ρ ρ w := fun z => s.self (h z) w₀

theorem Align.symm [Deep j] [Deep i] (h : Align E i j F M D₀ ρ σ w)
    (s : Sense E i j F M D₀) (p : Env E i F ρ) (q : Env E i F σ) (w₀ : Here E M w) :
    Align E i j F M D₀ σ ρ w :=
  fun z => s.sym (p z) (q z) w₀ (h z)

theorem Align.push [Deep i] [Deep j] {u : Obj Y} (h : Align E i j F M D₀ ρ σ w)
    (s : Sense E i j F M D₀) (p : Env E i F ρ) (q : Env E i F σ) (w₀ : Here E M w)
    (r : Arrow L E m) (u₀ : Here L (M.to m) u) (z : Way L (M.to m) (w ∘ m) u) :
    Align L i j (F ∘ m) (M.to m) (D₀ ∘ m) (change ρ m) (change σ m) u :=
  fun t => (s.similarAt (p t) (q t)).move r (w₀.pull r) u₀ z ((h t).pull r)

structure Works (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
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

theorem scope [Deep j] [Deep i] (h : Works E i j F M D₀ A) (p : Env E i F ρ) :
    Statement E i j F M D₀ (openAt i j F M D₀ A ρ) := by
  refine ⟨h.model,⟨h.model.namesTy,?_⟩,?_⟩
  · intro Y L m a r a₀
    rw [shiftOpen,entry]
    exact h.valid r ((p.pull r).more a₀)
  · intro Y L m v a b r a₀ b₀ v₀ h'
    rw [shiftOpen,entry,entry]
    let q := p.pull r
    exact h.cohere r (q.more a₀) (q.more b₀) v₀ ((q.align (h.model.pull r) v₀).more h')
end Works

end Bounded
end VTree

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
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

namespace Works
variable {C B : Code k} {A : Code (k+1)}

theorem atom [Deep i] [Deep j] (s : Sense E i j F M D₀) (a b : Fin k) :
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
    exact (h.model.site.pull r).meetAt (h.valid r p) (g.valid r p)
  · intro Y L m ρ σ v r p q v₀ c hh
    let z := (paired (h.valid r p) (g.valid r p) v₀).mp hh
    exact (paired (h.valid r q) (g.valid r q) v₀).mpr
      ⟨h.cohere r p q v₀ c z.1,g.cohere r p q v₀ c z.2⟩

theorem inverse [Deep j] [Deep i] (h : Works E i j F M D₀ C) :
    Works E i j F M D₀ (.deny C) := by
  refine ⟨h.model,?_,?_⟩
  · intro Y L m ρ r p
    exact (h.valid r p).flip (h.model.site.pull r)
  · intro Y L m ρ σ v r p q v₀ c hh
    let s := h.model.pull r
    refine s.site.dismiss (h.valid r q).typed v₀ ?_
    intro Z K n b t b₀ e h'
    let jh := (c.symm s p q v₀).push s q p v₀ t b₀ e
    rw [shiftVal] at h'
    refine (s.site.pull t).refute ((h.valid r p).typed.pull t) (v₀.pull t) (hh.pull t) b₀ e ?_
    rw [shiftVal]
    exact h.cohere (r.comp t) (q.pull t) (p.pull t) b₀ jh h'

theorem existsOf [Deep j] [Deep i] (h : Works E i j F M D₀ A) (a : Fin k) :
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

theorem semantics [Deep i] [Deep j] (s : Sense E i j F M D₀) (A : Code k) : Works E i j F M D₀ A := by
  induction A with
  | mem a b => exact Works.atom s a b
  | deny _ h => exact h.inverse
  | meet _ _ h g => exact h.conj g
  | seek y _ h => exact h.existsOf y

end Bounded
end VTree

end Annotated.Layered.Mahlo

end

/-! Transport each bounded formula in both directions across a change of level
preserving small covers. The comparison is with the pullback of the old assertion
followed by the new stability operator J. The last application of J is essential. -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

def image (i : Nat) (F O e : Obj X) (ρ : Fin k → Obj X) : Fin k → Obj X := fun a => call (Name i F) (Name (i+1) O) e (ρ a)
omit [Book] [WithTrees] in
theorem imageChange (i : Nat) (F O e : Obj X) (ρ : Fin k → Obj X) (m : Y → X) :
    change (image i F O e ρ) m = image i (F ∘ m) (O ∘ m) (e ∘ m) (change ρ m) := rfl
omit [Book] [WithTrees] in
theorem imageCons (i : Nat) (F O e x : Obj X) (ρ : Fin k → Obj X) :
    image i F O e (SetLogic.cons x ρ) = SetLogic.cons (call (Name i F) (Name (i+1) O) e x) (image i F O e ρ) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem Env.imageAt [Deep i] [Deep (i + 1)] (h : Env E i F ρ) (q : Shift E i l j F O M N D₀ D₁ π φ e) :
    Env E (i+1) O (image i F O e ρ) := fun a => q.map (h a)

def Portable (i l j : Nat) (A : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {F O : Obj X} {M N : Room X} {D₀ D₁ : Grid X}
    {π : Place.Row X} {φ e : Obj X} {ρ : Fin k → Obj X},
    Shift E i l j F O M N D₀ D₁ π φ e → Reserved E l j M N π → Env E i F ρ →
    Kept E M N π l j (val i l F M D₀ A ρ) (val (i+1) j O N D₁ A (image i F O e ρ))

theorem Portable.witness [Deep i] [Deep l] [Deep j] [Deep (i + 1)] {A : Code (k+1)} (h : Portable i l j A) (y : Fin k) :
    Portable i l j (.seek y A) := by
  intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
  let v := (semantics q.target A).scope (ρ₀.imageAt q)
  refine q.existsKept (G:=openAt i l F M D₀ A ρ)
    (H:=openAt (i+1) j O N D₁ A (image i F O e ρ)) v ?_ r (ρ₀ y)
  intro Y L m a u a₀
  rw [shiftOpen,shiftOpen,entry,entry,imageChange,← imageCons]
  exact h (q.pull u) (r.pull u) ((ρ₀.pull u).more a₀)

theorem portable (i l j : Nat) [Deep j] [Deep (i + 1)] [Deep l] [Deep i] [Layered.Fits j] (A : Code k) : Portable i l j A := by
  induction A with
  | mem x y =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact q.membership r (ρ₀ x) (ρ₀ y)
  | deny _ h =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact r.negate (h q r ρ₀)
  | meet _ _ h g =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact r.combine (h q r ρ₀) (g q r ρ₀)
  | seek y _ h => exact h.witness y

end Bounded
end VTree

end Annotated.Layered.Mahlo

/-! In SetLogic.collect, variable 0 is the reply and variable 1 the input. The
remaining variables keep the old parameters in order. At each pair of names the
quantified body gives the judgement obtained by substituting those names. -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

def binary (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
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

theorem regular [Deep j] [Deep i] (s : Sense E i j F M D₀) (A : Code (k+2)) (p : Env E i F ρ) :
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
      (((q.align (s.pull r) w₀).more h).more d)

theorem reflects [Deep j] [Deep l] [Deep (i + 1)] [Deep i] (q : Shift E i l j F O M N D₀ D₁ π φ e)
    (g : Reserved E l j M N π) (A : Code (k+2)) (p : Env E i F ρ) :
    Reflects E i l j F O M N D₀ D₁ π φ e
      (binary i l F M D₀ A ρ) (binary (i+1) j O N D₁ A (image i F O e ρ)) := by
  refine ⟨q,regular q.target A (p.imageAt q),?_⟩
  intro Y L m x y r x₀ y₀
  rw [binaryChange,binaryChange,binaryAt,binaryAt,imageChange,← imageCons,← imageCons]
  exact portable i l j A (q.pull r) (g.pull r) (((p.pull r).more x₀).more y₀)
end Bounded
end VTree

end Annotated.Layered.Mahlo
