module

public import IIR.Height.Calibration

@[expose] public section

set_option autoImplicit false

/-! The unbounded comparison from the finite-height theorem.
For stage k we use k+1 Mahlo members. The finite admissible tail fits
below one more member. The two implications keep the program unchanged. -/
namespace UniverseLevels.Exhaustion
open IIR IIR.RecursiveMahlo SetLogic SetLogic.Ordinal Stratification.FiniteBounds
variable {k : Nat} {q : PR 2}

theorem enter (p : Provable (stage k) (PR.WF q)) : limited (k+2) q :=
  (ExactHeight.same k q).mpr (Above.includeAll ((Above.zeroStage k).mp p))

theorem leave (p : limited (k+2) q) : Provable (stage (k+1)) (PR.WF q) := by
  apply proof_up
  apply Intervals.lift (j:=1)
  rw [Intervals.twice]
  exact fromTails ((ExactHeight.same k q).mp p)

theorem lower (p : Provable external (PR.WF q)) : Annotated.Wrap.Intrinsic q := by
  obtain ⟨n,d⟩ := (RecursiveMahlo.finite _).mp p
  exact (Stratification.FiniteBounds.union q).mpr ⟨n+2, enter d⟩

theorem upper (p : Annotated.Wrap.Intrinsic q) : Provable external (PR.WF q) := by
  obtain ⟨n,d⟩ := (Stratification.FiniteBounds.union q).mp p
  have e : n-2+2 = n := Nat.sub_add_cancel (UniverseLevels.minimum d)
  exact lift_stage (leave (k:=n-2) (by rwa [e]))

theorem sameCode (q : PR 2) :
    Annotated.Wrap.Intrinsic q ↔ Provable external (PR.WF q) := ⟨upper,lower⟩

theorem closed (p : Provable external (PR.WF q)) :
    Annotated.Model.Derives (Annotated.AccAll q) :=
  (Annotated.Wrap.translate q).mp (lower p)

theorem onSurface (q : PR 2) :
    (∃ t, Nonempty (GeneralIIR.Surface GeneralIIR.Builder.standard (.has [] t (Annotated.AccAll q)))) ↔
    Provable external (PR.WF q) :=
  (Annotated.Wrap.intrinsicSurface q).symm.trans (sameCode q)

theorem erase (p : Annotated.Wrap.Intrinsic q) : IIR.Proves q :=
  Annotated.Wrap.forget q ((Annotated.Wrap.intrinsicSurface q).mp p)

theorem both (q : PR 2) : Annotated.Wrap.Intrinsic q ↔ IIR.Proves q :=
  ⟨erase, fun p => lower (from_bundle (bundleProof p))⟩

end UniverseLevels.Exhaustion
