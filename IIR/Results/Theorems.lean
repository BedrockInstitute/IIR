module

public import IIR.Results.Ordinal

@[expose] public section

set_option autoImplicit false

/-! The displayed calculus is the primary interface. Both presentations
prove the same closed queries. A proof need not lift with its term unchanged. -/

namespace GeneralIIR
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo

/-- A closed term at the specified accessibility type, with a formation derivation. -/
abbrev Proves := Annotated.Wrap.Intrinsic
abbrev Consistent := Annotated.Comparison.Consistent
noncomputable abbrev ordinal := Annotated.Comparison.ordinal

/-- A set-theoretic proof of induction yields a typed accessibility term. -/
theorem lower {q : PR 2} (h : Provable external (PR.WF q)) : Proves q :=
  Annotated.Comparison.lower h

/-- Interpret an accessibility term using the graph of the same program. -/
theorem upper {q : PR 2} (h : Proves q) : Provable external (PR.WF q) :=
  Annotated.Comparison.upper h

/-- Unrestricted comparison for the displayed calculus. The binary relation
is given in both tests by the zeros of q. No linearity is assumed. -/
theorem sameCode (q : PR 2) : Proves q ↔ Provable external (PR.WF q) :=
  ⟨upper,lower⟩

/-- Erasure and the unrestricted comparison give equivalence of existence
on this closed type. They need not recover the witness of an erased proof. -/
theorem sameJudgment (q : PR 2) : Proves q ↔ IIR.Proves q :=
  Annotated.Comparison.sameJudgment q

theorem atFiniteHeight (q : PR 2) :
    Proves q ↔ ∃ n, Provable (stage n) (PR.WF q) :=
  Annotated.Comparison.finiteHeight q

/-- Restrict the common provability test to actual strict well-orders on
the natural numbers, and take the supremum of their order types. -/
theorem exactOrdinal : ordinal = o external := Annotated.Comparison.exact

/-- Here stage n uses n+1 recursively Mahlo domains. The outer supremum
is over ordinary natural numbers in the metatheory. -/
theorem finiteSupremum : ordinal = sup (fun n => o (stage n)) :=
  Annotated.Comparison.finiteSupremum

/-- Equivalence in Lean's metatheory. The type-theoretic inconsistency
test is an inhabitant of the identity type between the Boolean constructors.
The set-theoretic test is an empty sequent proof. -/
theorem equiconsistency : Consistent ↔ SetLogic.Consistent external :=
  Annotated.Comparison.equiconsistency

end GeneralIIR

namespace IIR.Calibration
open SetLogic SetLogic.Ordinal
open RecursiveMahlo (external)

theorem toIIR {q : PR 2} (p : Provable external (PR.WF q)) : Proves q :=
  Annotated.Layered.Direct.toIIR p

theorem sameCode (q : PR 2) : Proves q ↔ Provable external (PR.WF q) :=
  ⟨toExternal, toIIR⟩

theorem atFiniteHeight (q : PR 2) :
    Proves q ↔ ∃ i, Provable (RecursiveMahlo.stage i) (PR.WF q) :=
  (sameCode q).trans (RecursiveMahlo.finite _)

theorem exactOrdinal : ordinal = o external := by
  apply le_antisymm
  · apply sup_le
    intro c
    exact line_le ⟨c.property.1.1, toExternal c.property.1.2⟩ c.property.2
  apply o_le
  intro q h w
  exact le_sup value ⟨q, ⟨h.1, toIIR h.2⟩, w⟩

theorem finiteSupremum :
    ordinal = sup (fun k => o (RecursiveMahlo.stage k)) :=
  exactOrdinal.trans RecursiveMahlo.stages

end IIR.Calibration

namespace IIR.Mahlo.Direct
open SetLogic RecursiveMahlo
attribute [local instance] Annotated.Model.book Annotated.Model.trees

theorem fromLoop (p : Proves .null) : Crashes :=
  Annotated.Boolean.eraseClash (Annotated.Boolean.criterion.mpr
    (UniverseLevels.Exhaustion.closed (Calibration.toExternal p)))

theorem allCodes (h : Crashes) (q : PR 2) : Proves q :=
  Annotated.Boolean.eliminateBare h q

theorem criterion : Crashes ↔ Proves .null :=
  ⟨fun h => allCodes h .null, fromLoop⟩

theorem lowerCon (h : ¬Crashes) : Consistent external :=
  Annotated.Layered.Direct.lowerCon h

theorem equalCon : (¬Crashes) ↔ Consistent external := by
  refine ⟨lowerCon,fun h p => ?_⟩
  have k := Calibration.toExternal (allCodes p .null)
  exact h (.cut (PR.WF .null) k
    (Annotated.Boolean.kill.replace fun _ s => ax_theorem ⟨0,.base s⟩))

end IIR.Mahlo.Direct
