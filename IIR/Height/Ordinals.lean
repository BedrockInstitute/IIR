module

public import IIR.Height.Corollaries

@[expose] public section

set_option autoImplicit false

namespace UniverseLevels.ExactHeight

section
/-! The height sequence strictly interleaves the finite set-theory
stages. Its supremum is the full ordinal for the very same judgments. -/
open IIR SetLogic SetLogic.Ordinal Stratification.FiniteBounds
open IIR.RecursiveMahlo (external stage)
open MahloDomains.Tails (Theory)

noncomputable def atLevel (k : Nat) := Stratification.FiniteBounds.size (k+2)

theorem interleave (k : Nat) :
    o (stage k) < atLevel k ∧
    atLevel k ≤ measured (budget (k+1)) ∧
    measured (budget (k+1)) < o (stage (k+1)) := by
  refine ⟨?_,?_,le_lt (tower (k+1)).1 (tower (k+1)).2⟩
  · rw [atLevel, value]
    exact (Above.location k).1
  · apply sup_le
    intro c
    have v := (saturated k (k+1) (Nat.lt_succ_self k) c.val).mpr
      ((same k c.val).mp c.property.1.2)
    exact le_sup (fun x : LineFor (budget (k+1)) => lineType x.val x.property.1.1 x.property.2)
      ⟨_,⟨c.property.1.1,v.project.2⟩,c.property.2⟩

theorem finiteTest (q : PR 2) :
    Annotated.Wrap.Intrinsic q ↔ ∃ k, Provable (Theory k) (PR.WF q) := by
  rw [Stratification.FiniteBounds.union]
  constructor
  · rintro ⟨n,p⟩
    exact ⟨n,(same n q).mp (enlarge (Nat.le_add_right n 2) p)⟩
  · rintro ⟨n,p⟩
    exact ⟨_,(same n q).mpr p⟩

theorem gradedTest (k j m : Nat) :
    limited (k+2) (Scale.mesh j m) ↔ m < k+1 ∨ m = k+1 ∧ j = 0 :=
  (same k _).trans (Above.atTail j m k)

theorem limit : IIR.ordinal = sup atLevel := by
  rw [Calibration.finiteSupremum]
  apply le_antisymm
  · exact sup_le fun k => le_trans (lt_le (interleave k).1) (le_sup _ k)
  · exact sup_le fun k => le_trans (interleave k).2.1
      (le_trans (lt_le (interleave k).2.2) (le_sup _ (k+1)))

theorem budgetLimit : IIR.ordinal = sup (fun k => measured (budget (k+1))) := by
  rw [Calibration.finiteSupremum]
  apply le_antisymm
  · exact sup_le fun k => le_trans (lt_le (interleave k).1)
      (le_trans (interleave k).2.1 (le_sup _ k))
  · exact sup_le fun k => le_trans (lt_le (interleave k).2.2) (le_sup _ (k+1))

end

section
/-! With the number of active levels fixed, allowing arbitrary ordinary
universes still gives a strict upper bound below the next Mahlo stage. -/
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds
open IIR.RecursiveMahlo (external stage)

theorem position (k : Nat) :
    o (stage k) < atLevel k ∧
    atLevel k ≤ measured (budget (k+1)) ∧
    measured (budget (k+1)) ≤ o (External (k+1)) ∧
    o (External (k+1)) < o (Thin.theory (k+1)) ∧
    o (Thin.theory (k+1)) < o (stage (k+1)) := by
  obtain ⟨l,h,_⟩ := interleave k
  exact ⟨l,h,UniverseLevels.bound _,UniverseLevels.strict _,(tower (k+1)).2⟩

theorem absent {h : Nat} (small : h < 2) (q : PR 2) : ¬limited h q :=
  fun e => Nat.not_le.mpr small (UniverseLevels.minimum e)

theorem grows {k n : Nat} (p : k < n) : atLevel k < atLevel n := by
  have a : k+1+2 ≤ n+2 := Nat.add_le_add_right p 2
  exact lt_of_le (increases (k+1)).1 (inc a)

theorem neverFinal (k : Nat) : atLevel k < IIR.ordinal := by
  rw [limit]
  exact lt_of_le (grows (Nat.lt_succ_self k)) (le_sup _ _)

end

end UniverseLevels.ExactHeight
