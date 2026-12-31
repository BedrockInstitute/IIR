module

public import IIR.AdmissibleModel.Readback
public import IIR.Spectrum.UnrestrictedHeight

@[expose] public section

set_option autoImplicit false

/-! A single primitive recursive order separates the new bound from
the former height-two estimate. No premise about its syntax is used. -/
namespace UniverseLevels.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

open IIR.Thin IIR.Heights IIR.Epoch IIR.RecursiveMahlo
open Stratification.FiniteBounds SetLogic.Ordinal

def separator := Scale.schedule (ax 1)

theorem named : separator = Scale.mesh 1 0 := rfl

theorem rejected : ¬ Provable theory (PR.WF separator) := by
  exact fun h => Scale.escapes (pureAx 1) (Scale.trust 1 0) (room h)

theorem accepted : Provable (Mixed.theory 0 0) (PR.WF separator) := by
  rw [← Nat.zero_add 0,Mixed.asTail]
  exact Mixed.below inDomain

theorem distinguish :
    Annotated.Wrap.Intrinsic separator ∧ Provable (Mixed.theory 0 0) (PR.WF separator) ∧
      ¬ Mixed.boundedIIR 2 0 separator :=
  ⟨Mixed.possible (includeFinite inDomain),accepted,fun z => rejected (freeBase z)⟩

theorem required {h b : Nat} (p : joint h b separator) : 3 ≤ h ∨ 1 ≤ b := by
  have v := minimum p.project.1
  by_cases g : h = 2 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := g
    exact (rejected (sameProgram p)).elim
  omega

end
end UniverseLevels.Bottom

set_option maxRecDepth 4500
set_option maxHeartbeats 560000
namespace UniverseLevels.Spectrum
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds
open Annotated.Layered.StableTest.HeightTransfer
open UniverseLevels.Mixed
variable {k b j c n : Nat} {q : PR 2}

/-- The program for one parameter-coverage axiom has derivations
at both optimal points but none at their coordinatewise minimum. -/
theorem corner : Least Bottom.separator 0 3 := by
  refine ⟨(freeRow (k:=1) (Nat.succ_pos 0) _).mpr ?_,fun _ _ => Nat.zero_le _,?_⟩
  · have a := Mixed.below (UniverseLevels.extend (Nat.le_succ 0) Bottom.inDomain)
    rw [← asTail] at a
    exact a
  · intro j f
    have s := Bottom.required f
    omega

theorem necessary (h b : Nat) :
    joint h b Bottom.separator ↔ 3 ≤ h ∨ 2 ≤ h ∧ 1 ≤ b := by
  rw [corner.region]
  omega

theorem zeroOrdinary :
    measured (joint 2 0) ≤ o Bottom.theory ∧
      o Bottom.theory < o (Mixed.theory 0 0) ∧
      o (Mixed.theory 0 0) < measured (joint 3 0) := by
  refine ⟨Bottom.jointBound, Bottom.strict, ?_⟩
  change _ < measured (joint (1+2) 0)
  rw [exactValue (.inr (by decide))]
  exact Mixed.ordered (by unfold earlier marks; omega)

end UniverseLevels.Spectrum
