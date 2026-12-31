module

public import IIR.Height.Corollaries
public import IIR.Audit.Comparison

@[expose] public section

set_option autoImplicit false

namespace IIR.Universes
open SetLogic SetLogic.PR SetLogic.Ordinal
open RecursiveMahlo (stage same_stage lift_stage)
open FiniteTarget (rise_line test well)

theorem unrestricted (n : Nat) : IIR.Proves (witness n) :=
  Calibration.toIIR (lift_stage ((same_stage (n+4) _).mpr (rise_line (n+3)).2))

theorem separating (n : Nat) : IIR.Proves (witness n) ∧ ¬ access n (witness n) :=
  ⟨unrestricted n,fun p => lt_not_ge.mp (le_lt (below n) (bound n))
    (measured (linear n) (wf n) p)⟩

theorem strict (n : Nat) : strength n < IIR.ordinal := by
  refine lt_of_le (le_lt (below n) (bound n)) ?_
  exact le_sup IIR.value ⟨_, ⟨linear n,unrestricted n⟩,wf n⟩

theorem later (n : Nat) :
    ∃ m, n < m ∧ access m (witness n) ∧ o (stage (n+3)) < strength m := by
  obtain ⟨m,h⟩ := (exhaustive _).mp (unrestricted n)
  exact ⟨m, Nat.lt_of_not_le fun e => (separating n).2 (monotone e h),
    h, lt_of_le (bound n) (measured (linear n) (wf n) h)⟩

theorem steps (n : Nat) : ∃ m, n ≤ m ∧ strength m < strength (m+1) := by
  obtain ⟨k,e,_,p⟩ := later n
  have a := le_lt (below n) p
  suffices h : ∀ j, n < j → strength n < strength j →
      ∃ m, n ≤ m ∧ strength m < strength (m+1) from h k e a
  intro j
  induction j with
  | zero => intro r; exact absurd r (Nat.not_lt_zero _)
  | succ j ih =>
    intro r s
    by_cases t : strength j < strength (j+1)
    · exact ⟨j, Nat.le_of_lt_succ r,t⟩
    have b : strength (j+1) ≤ strength j :=
      Classical.byContradiction (fun g => t (lt_not_ge.mpr g))
    have u := lt_of_le s b
    exact ih (Nat.lt_of_not_le (fun f => lt_not_ge.mp u (increasing f))) u

end IIR.Universes

namespace IIR.Universes
open SetLogic SetLogic.PR SetLogic.Ordinal
open RecursiveMahlo (stage same_stage lift_stage)

theorem separatingLevel (n : Nat) :
    Line.Strict (PR.holds (Thin.line n)) ∧ WellFounded (PR.holds (Thin.line n)) ∧
    Provable (stage n) (PR.WF (Thin.line n)) ∧ IIR.Proves (Thin.line n) ∧
    ¬ Thin.Uses n (Thin.line n) ∧ ¬ access n (Thin.line n) := by
  obtain ⟨l,w,b,h⟩ := Thin.separation n
  have a := (same_stage n _).mpr b
  exact ⟨l,w,a,Calibration.toIIR (lift_stage a),h,fun t => h (byCount t)⟩

end IIR.Universes

namespace IIR.Connections
open SetLogic SetLogic.PR SetLogic.Ordinal
open RecursiveMahlo (external stage)
open Universes (access)
open MahloDomains.Three (Four)

theorem four (q : PR 2) :
    (∃ t, Audited.Checked (.has [] t (AccAll q))) ↔
    ∃ i, SetLogic.Deriv (Four i) [PR.WF q] :=
  (Audited.sameProgram q).trans (MahloDomains.Three.sameFloor q)

theorem expensive (n : Nat) :
    SetLogic.Deriv (Four n) [PR.WF (Thin.line n)] ∧
    IIR.Proves (Thin.line n) ∧ ¬ Thin.Uses n (Thin.line n) ∧ ¬access n (Thin.line n) := by
  obtain ⟨_,_,g,h,b⟩ := Universes.separatingLevel n
  exact ⟨MahloDomains.Three.wf g,h,b⟩

end IIR.Connections
