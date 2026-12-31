module

public import IIR.Spectrum.SameDerivation

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4500
set_option maxHeartbeats 560000
namespace UniverseLevels.Spectrum
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds
open Annotated.Layered.StableTest.HeightTransfer
open UniverseLevels.Mixed
variable {k b j c n : Nat} {q : PR 2}

section
/-- At height h = k+2 and budget b, take a = min b (k+1) recursively
Mahlo domains and k+1-a recursively inaccessible domains, followed by any
externally specified finite number of admissible domains. At (2,0) only
the admissible domains remain. -/
def reference (k b : Nat) :=
  if k = 0 ∧ b = 0 then Bottom.theory else Mixed.theory k b

/-- The same q occurs on both sides. This is a provability comparison for
all binary primitive recursive programs, before any order assumptions. -/
theorem sameProgram (k b : Nat) (q : PR 2) :
    joint (k+2) b q ↔ Provable (reference k b) (PR.WF q) := by
  unfold reference
  split
  · next e => obtain ⟨rfl,rfl⟩ := e; exact Bottom.same q
  exact calibrated (by omega) q

/-- The first min b (k+1) levels suffice for the lower construction.
The conclusion concerns existence of a proof. Its indices need not match
those of a given derivation. -/
theorem samePrefix (k b : Nat) (q : PR 2) :
    front (k+2) (marks k b) q ↔ Provable (reference k b) (PR.WF q) := by
  unfold reference
  split
  · next e => obtain ⟨rfl,rfl⟩ := e; exact Bottom.noActiveLevel q
  rcases Nat.eq_zero_or_pos b with e|p
  · subst b
    rw [show marks k 0 = 0 by unfold marks; omega]
    exact freeFront (by omega) _
  exact (mixed k p q).1

open GeneralIIR.Measure in
/-- The primary finite classification, with both bounds on a single
displayed derivation. Repeated uses of the same effective level require
only one place on the list. No program test succeeds below height two. -/
theorem displayed (h b : Nat) (q : PR 2) :
    (∃ t, ∃ d : Goal q t, (∀ i ∈ levels d, i < h) ∧
      ∃ L : List Nat, L.length ≤ b ∧ ∀ i, Uses d i → i ∈ L) ↔
      2 ≤ h ∧ Provable (reference (h-2) b) (PR.WF q) := by
  rw [← sameBudget, ← sameProgram]
  constructor
  · intro p
    have r := GeneralIIR.Measure.minimum p.project.1
    exact ⟨r, by rwa [Nat.sub_add_cancel r]⟩
  rintro ⟨r,t⟩
  rwa [Nat.sub_add_cancel r] at t

theorem ordinal (k b : Nat) : measured (joint (k+2) b) = o (reference k b) :=
  congrArg measured (funext fun q => propext (sameProgram k b q))

/-- Strictness is lexicographic in the truncated effective count and the
height. In particular, extra budget above saturation has no effect. -/
theorem increases (k b j c : Nat) :
    o (reference k b) < o (reference j c) ↔ earlier k b j c := by
  rw [← ordinal,← ordinal]
  exact (ranking ..).2

end

section
/-! Ordinary MLTT and structural rules may use arbitrary finite levels.
Only IIR symbols and their equations retain a height constraint. -/
open GeneralIIR.Measure GeneralIIR.LevelSemantics

theorem naturalFamily (q : PR 2) :
    contains (.fam ⟨.plain,0,0⟩) (Annotated.AccAll q) :=
  Or.inl (Or.inl (Or.inl rfl))

theorem primitiveFloor {h : Nat} (w : boundedIIR h b q) : 2 ≤ h := by
  obtain ⟨A,e,t,L,_,w⟩ := w
  have r : contains (.fam ⟨.plain,0,0⟩) A.code := e.symm ▸ naturalFamily q
  have u := support _ t.formed (Or.inr (Or.inr r))
  rcases w.right.cap _ u with z|v
  · exact False.elim z
  exact Nat.le_of_succ_le_succ v

theorem primitiveHeight (h b : Nat) (q : PR 2) :
    boundedIIR h b q ↔ joint h b q := by
  refine ⟨fun r => ?_, allowExtra⟩
  have a := primitiveFloor r
  obtain ⟨k,rfl⟩ : ∃ k, h = k+2 := ⟨h-2,(Nat.sub_add_cancel a).symm⟩
  apply (sameProgram _ _ _).mpr
  unfold reference
  split
  · next x => obtain ⟨rfl,rfl⟩ := x; exact Bottom.freeBase r
  exact Mixed.freeBase r

/-- A variant with no height bound on ordinary rules. Imposing the
bound at the inductive-recursive primitives and their laws alone gives
the same classification of program tests. -/
theorem primitiveStrength (h b : Nat) (q : PR 2) :
    boundedIIR h b q ↔ 2 ≤ h ∧ Provable (reference (h-2) b) (PR.WF q) :=
  (primitiveHeight ..).trans ((sameBudget ..).trans (displayed ..))

end

end UniverseLevels.Spectrum
