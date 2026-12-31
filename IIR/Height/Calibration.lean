module

public import IIR.Height.Levels

@[expose] public section

set_option autoImplicit false

/-! Height is measured on the displayed formation and typing derivations
together. The suffix of admissible sets is externally finite at each use. -/
namespace UniverseLevels.ExactHeight
open IIR SetLogic SetLogic.Ordinal Stratification.FiniteBounds
open Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (inaugural succeeding)
open MahloDomains.Tails (Theory)

theorem completeAt (k : Nat) : Installed k :=
  install (@inaugural) (@succeeding) k

theorem same (k : Nat) (q : PR 2) :
    limited (k+2) q ↔ Provable (Theory k) (PR.WF q) :=
  level (completeAt k)

theorem value (k : Nat) : Stratification.FiniteBounds.size (k+2) = o (Theory k) :=
  measuredSize (completeAt k)

theorem saturated (k b : Nat) (u : k < b) (q : PR 2) :
    joint (k+2) b q ↔ Provable (Theory k) (PR.WF q) :=
  jointAt (completeAt k) u

theorem separates (k h b : Nat) :
    joint h b (UniverseLevels.separator k) ↔ k+2 ≤ h ∧ k+1 ≤ b :=
  cost (completeAt k)

theorem increases (k : Nat) :
    Stratification.FiniteBounds.size (k+1) < Stratification.FiniteBounds.size (k+2) ∧
    measured (budget k) < measured (budget (k+1)) := ascending (completeAt k)

end UniverseLevels.ExactHeight
