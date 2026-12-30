import IIR.Lower.Part03

set_option autoImplicit false

section
/-! 按同一程序双向转移。向类型论的一向只按实际证明收取所需的有限表，向外用经典模型论。 -/
namespace IIR

namespace Calibration
open SetLogic SetLogic.Ordinal
open RecursiveMahlo (external)

theorem toExternal {q : PR 2} (p : Proves q) : Provable external (PR.WF q) :=
  RecursiveMahlo.from_bundle (bundleProof p)

theorem toIIR {q : PR 2} (p : Provable external (PR.WF q)) : Proves q :=
  Mahlo.Direct.fromExternal p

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

#print axioms toIIR
#print axioms toExternal
#print axioms sameCode
#print axioms atFiniteHeight
#print axioms exactOrdinal
#print axioms finiteSupremum
end Calibration

end IIR

end
