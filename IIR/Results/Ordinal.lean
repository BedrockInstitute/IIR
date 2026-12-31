module

public import IIR.Results.Comparison

@[expose] public section

set_option autoImplicit false

/-! Take the supremum only over relations that are externally well founded.
The equality of suprema assumes no extra soundness of either presentation. -/

namespace Annotated.Comparison
open IIR.RecursiveMahlo
open SetLogic SetLogic.Ordinal

abbrev Orders := {q : PR 2 // (Line.Strict (PR.holds q) ∧ Wrap.Intrinsic q) ∧
    WellFounded (PR.holds q)}

def orderType (q : Orders) : Ord := lineType q.val q.property.1.1 q.property.2

noncomputable def ordinal := sup orderType

theorem finiteHeight (q : PR 2) :
    Wrap.Intrinsic q ↔ ∃ n, Provable (stage n) (PR.WF q) :=
  (sameCode q).trans (finite _)

theorem exact : ordinal = o external := by
  apply le_antisymm
  · apply sup_le
    intro q
    exact line_le ⟨q.property.1.1, upper q.property.1.2⟩ q.property.2
  · apply o_le
    intro q h w
    exact le_sup orderType ⟨q, ⟨h.1, lower h.2⟩, w⟩

theorem finiteSupremum : ordinal = sup (fun n => o (stage n)) :=
  exact.trans stages

theorem reliability :
    (∀ q : PR 2, Line.Strict (PR.holds q) → Wrap.Intrinsic q →
      WellFounded (PR.holds q)) ↔ Reliable external := by
  exact ⟨fun h q p => h q p.1 (lower p.2), fun h q s p => h q ⟨s, upper p⟩⟩

end Annotated.Comparison
