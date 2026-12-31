module

public import IIR.Audit.Admissibility
public import IIR.Results.Theorems

@[expose] public section

set_option autoImplicit false

/-! The direct upper interpretation and the displayed lower construction.
    In both directions the argument q itself occurs in both end judgments. -/

namespace IIR.Audited
open SetLogic (PR)
open RecursiveMahlo (external)

theorem upper {q : PR 2} {t : Expr} (d : Checked (.has [] t (AccAll q))) :
    SetLogic.Deriv external [PR.WF q] :=
  RecursiveMahlo.from_bundle
    (FiniteTarget.toBundle (FiniteTarget.weaken realization) ⟨t,forget d⟩)

theorem lower {q : PR 2} (d : SetLogic.Deriv external [PR.WF q]) :
    ∃ t, Checked (.has [] t (AccAll q)) := by
  obtain ⟨t,b⟩ := Calibration.toIIR d
  exact ⟨t,check b⟩

theorem sameProgram (q : PR 2) :
    (∃ t, Checked (.has [] t (AccAll q))) ↔ SetLogic.Deriv external [PR.WF q] :=
  ⟨fun ⟨_,h⟩ => upper h, lower⟩

end IIR.Audited
