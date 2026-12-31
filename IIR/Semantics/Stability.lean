module

public import IIR.Beth.Substitution

@[expose] public section

set_option autoImplicit false

/-! Once a position is recorded, a successor table leaves its relation fixed.
The other rule discharges an arbitrary assertion in an inconsistent world. -/
namespace IIR.Table
variable {A : Type} (m : Machine A) (r₀ : Rules A) (T : Predicate A)

theorem cleanNew : Clean m (new m r₀ T) :=
  fun {_ _ _} h => (badgeNew ..).mpr ((edgeNew ..).mp h).1

theorem stableNew : Stable m T (join T (new m r₀ T)) := by
  intro a g
  refine ⟨Or.inl g,?_⟩
  funext x y
  change _ = (Q m T a x y ∨ Q m (new m r₀ T) a x y)
  rw [edgeNew]
  exact propext ⟨Or.inl,fun z => z.elim id fun t => False.elim (t.1.1 g)⟩

end IIR.Table

namespace IIR.Beth.Frame.Truth
variable {n : Nat} {M : Frame} {w : M.World}

theorem boom (P : M.Truth n) (ρ : M.Env n w) (h : M.stop w) : P.atW ρ :=
  P.stable fun a _ => M.keep a h

end IIR.Beth.Frame.Truth
