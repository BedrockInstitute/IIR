module

public import IIR.Spectrum.FirstCell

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
/-! What changes when height and the number of active levels are
minimized on two different derivations of the same goal? -/
def separately (h b : Nat) (q : PR 2) := limited h q ∧ budget b q

theorem separateCases (h b : Nat) (q : PR 2) :
    separately h b q ↔ if h ≤ b+1 then joint h b q else budget b q := by
  unfold separately
  split
  · exact ⟨fun t => (full t.1).relax (Nat.le_refl _) (by omega),joint.project⟩
  exact ⟨And.right,fun t => ⟨enlarge (by omega) (exchange t).project.1,t⟩⟩

theorem separateExample (d : b ≤ k) :
    ∃ q : PR 2, Line.Strict q.holds ∧ WellFounded q.holds ∧
      separately (k+2) b q ∧ ¬ joint (k+2) b q := by
  obtain ⟨x,l,w,f,g⟩ := anySaving b (k+1)
  refine ⟨x,l,w,⟨((g _).mpr (by omega)).project.1,
    ((f _).mpr (Nat.le_refl _)).project.2⟩,fun p => ?_⟩
  have := (f _).mp p
  omega

theorem sameDerivation (h b : Nat) :
    (∀ q, separately h b q → joint h b q) ↔ h ≤ b+1 := by
  refine ⟨fun f => ?_,fun d q p => (full p.1).relax (Nat.le_refl _) (by omega)⟩
  apply Classical.byContradiction
  intro d
  obtain ⟨x,_,_,u,v⟩ := separateExample (k:=h-2) (b:=b) (by omega)
  rw [Nat.sub_add_cancel (show 2 ≤ h by omega)] at u v
  exact v (f _ u)

end

section
private theorem programs {P Q : PR 2 → Prop} (f : ∀ q, P q → Q q) :
    measured P ≤ measured Q :=
  sup_le fun z =>
    le_sup (fun x : LineFor Q => lineType x.val x.property.1.1 x.property.2)
      ⟨_,⟨z.property.1.1,f z.val z.property.1.2⟩,z.property.2⟩

theorem gapAt (k b : Nat) :
    measured (joint (k+2) b) < measured (budget b) := by
  apply lt_of_le (advance (j:=k+1) (c:=b) (by unfold earlier marks; omega))
  exact programs fun _ p => p.project.2

theorem limits (b : Nat) :
    measured (budget b) = sup (fun n => measured (joint (b+n+2) b)) := by
  apply le_antisymm
  · apply sup_le
    intro z
    obtain ⟨h,t⟩ := Resources.forgetHeight.mp z.property.1.2
    exact le_trans (le_sup
      (fun x : LineFor (joint (b+h+2) b) => lineType x.val x.property.1.1 x.property.2)
      ⟨_,⟨z.property.1.1,t.relax (by omega) (Nat.le_refl _)⟩,z.property.2⟩)
      (le_sup (fun n => measured (joint (b+n+2) b)) h)
  exact sup_le fun n => programs fun _ p => p.project.2

theorem separateGap (k b : Nat) :
    measured (joint (k+2) b) < measured (separately (k+2) b) ↔ b ≤ k := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro p
    exact lt_not_ge.mp f (programs ((sameDerivation _ _).mpr (by omega)))
  intro u
  apply lt_of_le (gapAt k b)
  exact programs fun q t => (separateCases _ _ _).mpr (by rw [ite_eq_right (by omega)]; exact t)

end

end UniverseLevels.Spectrum
