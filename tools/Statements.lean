module

import Solution

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 720000

/- These equations identify the two submitted values. The extra checks
test the presentation against the unannotated catalogue, require legal
declarations and show formation of the target for every program. -/
example : LevelTests.tables = GeneralIIR.Builder.finished.display := rfl
example : LevelTests.target = Annotated.AccAll := rfl
example : GeneralIIR.Matches LevelTests.tables := GeneralIIR.Builder.faithful
example : Nonempty (GeneralIIR.Legal LevelTests.tables) := ⟨GeneralIIR.Builder.legal⟩
example (q : SetLogic.PR 2) :
    Nonempty (GeneralIIR.Tree LevelTests.tables (.ty [] (LevelTests.target q) 0)) := by
  obtain ⟨A,r⟩ := Annotated.Wrap.displayed q
  change Nonempty (GeneralIIR.Tree LevelTests.tables (.ty [] (Annotated.AccAll q) 0))
  rw [← r]
  exact ⟨A.formed⟩
example (h b : Nat) (q : SetLogic.PR 2) :
    Stratification.FiniteBounds.joint h b q ↔ LevelTests.accepts h b q :=
  GeneralIIR.Measure.sameBudget h b q

#print axioms LevelTests.classification
#print axioms LevelTests.unbounded
#print axioms LevelTests.inclusion
#print axioms LevelTests.shape
#print axioms LevelTests.separation
#print axioms LevelTests.tables
#print axioms LevelTests.target
