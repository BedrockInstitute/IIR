module

public import IIR.Spectrum.FiniteCosts

@[expose] public section

set_option autoImplicit false

section
/-! With no paid positions, column 0 starts with ordinary extensionality.
No marked domain is transferred to that first position. -/
set_option maxRecDepth 3000
set_option maxHeartbeats 490000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (PureRows)
open SetLogic (F Matrix)
open Rise (Root Road Names)
variable [Book] [Recipes] [WithTrees] {k n : Nat} {B : F k} {Q : Class}
variable [WithComputation] [Deep 1]

theorem ordinaryAtZero (i : Nat) [Deep i] : Host i :=
  UniverseLevels.Spectrum.ordinaryHost i

omit [WithComputation] in
theorem backwards (b : Matrix B) (q : Strip 0 n)
    (r : Roll (Root (Anchor n) (if n = 0 then Rise.columnList 0 else OrdinaryList))
      Q (if n = 0 then UniverseLevels.column 0 0 else UniverseLevels.inaccessibleTest))
    (t : EndAt Q B (UniverseLevels.column 0 n)) : Dismiss B := by
  exact descendStrip b q (by simpa only [Nat.zero_add] using r) t

theorem bottomStage [B₀ : Deep n] (b : Matrix B) : Stage B (UniverseLevels.Mixed.base n 0) := by
  unfold UniverseLevels.Mixed.base
  rw [ite_eq_right (Nat.not_lt_zero _),Nat.sub_zero]
  have q : Strip 0 n := by
    intro j h
    rw [Nat.zero_add]
    letI : Deep j := ⟨Nat.le_trans (Nat.add_le_add_right h 2) B₀.height⟩
    exact ⟨inferInstance,ordinaryAtZero _⟩
  exact stripStage b q id

end Annotated.Layered.StableTest.HeightTransfer

end

/-! The whole zero-budget row starting at height three. The terminal
admissible suffix is specified externally, one length at a time. -/
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds UniverseLevels.Mixed
variable {k : Nat}

theorem floorPlan (d : 0 < k) : Transport k 0 (base k 0) :=
  receiveWith (.inr d) (UniverseLevels.Spectrum.ordinarySpaces k 0 (.inr d)) (Nat.zero_le _)

theorem freeRow (d : 0 < k) (q : PR 2) :
    joint (k+2) 0 q ↔ Provable (theory k 0) (PR.WF q) :=
  ((floorPlan d).landing q).exact (.inr d)

theorem freeFront (d : 0 < k) (q : PR 2) :
    front (k+2) 0 q ↔ Provable (theory k 0) (PR.WF q) :=
  ⟨fun p => (freeRow d q).mp p.joint,
   fun p => Annotated.Layered.finish (((floorPlan d).landing q).real (.inr d) p)⟩

theorem freeOrdinal (d : 0 < k) : measured (joint (k+2) 0) = o (theory k 0) :=
  congrArg measured (funext fun q => propext (freeRow d q))

end Annotated.Layered.StableTest.HeightTransfer
