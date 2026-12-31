module

public import IIR.Spectrum.FreeSteps
public import IIR.Spectrum.MinimalProofs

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
theorem calibrated (p : 0 < b ∨ 0 < k) (q : PR 2) :
    joint (k+2) b q ↔ Provable (theory k b) (PR.WF q) :=
  sameAtWith p (ordinarySpaces k b p)

/-- Bound the number of effective levels but allow arbitrary finite height.
The remaining recursively inaccessible tail has externally finite length. -/
theorem unlimited (b : Nat) (q : PR 2) :
    budget b q ↔ Provable (External b) (PR.WF q) := by
  constructor
  · exact UniverseLevels.sameCode
  intro t
  obtain ⟨n,g⟩ := UniverseLevels.compact t
  have u := UniverseLevels.extend (Nat.le_succ n) g
  have v := below u
  rw [← asTail] at v
  exact ((calibrated (.inr (by omega)) _).mpr v).project.2

theorem exactValue (p : 0 < b ∨ 0 < k) :
    measured (joint (k+2) b) = o (theory k b) :=
  congrArg measured (funext fun q => propext (calibrated p q))

theorem unlimitedValue (b : Nat) :
    measured (budget b) = o (External b) :=
  congrArg measured (funext fun q => propext (unlimited b q))

end

section
open Annotated.Layered.Script.Arithmetic (lessCode strictTwo meansLess)

theorem first : Least lessCode 0 2 :=
  ⟨strictTwo,fun _ _ => Nat.zero_le _,fun _ x => GeneralIIR.Measure.minimum x.project.1⟩

theorem firstWellFounded : WellFounded (SetLogic.PR.holds lessCode) := by
  have e : SetLogic.PR.holds lessCode = (fun x y : Nat => x < y) := funext fun x => funext fun y => propext (meansLess x y)
  rw [e]
  exact Nat.lt_wfRel.wf

theorem belowOrdinary (l : 0 < k) : Least (key k 0) 0 (k+2) := by
  refine ⟨(freeRow l _).mpr ((keyTest ..).mpr (reflexive _ _)),fun _ _ => Nat.zero_le _,?_⟩
  intro h t
  obtain ⟨v,z⟩ := noEarlier t
  unfold reaches marks at z
  omega

def witness (b s : Nat) :=
  if b = 0 ∧ s = 2 then lessCode else key (s-2) b

/-- Every feasible least pair is attained by a primitive recursive well-order.
The first comparison minimizes the count, the second the height at that count. -/
theorem witnessProperties (s b : Nat) (l : 2 ≤ s) (d : b+1 ≤ s) :
    Line.Strict (witness b s).holds ∧ WellFounded (witness b s).holds ∧ Least (witness b s) b s := by
  unfold witness
  split
  · rename_i p
    obtain ⟨rfl,rfl⟩ := p
    exact ⟨Annotated.Layered.Script.Arithmetic.strict,firstWellFounded,first⟩
  · refine ⟨linear _ _,sound _ _,?_⟩
    cases b with
    | succ b => exact realizes (Nat.succ_pos _) d
    | zero =>
      have a := belowOrdinary (show 0 < s-2 by omega)
      rwa [Nat.sub_add_cancel l] at a

end

section
theorem anySaving (b n : Nat) :
    ∃ q : PR 2, Line.Strict q.holds ∧ WellFounded q.holds ∧
      (∀ h, joint h b q ↔ b+2+n ≤ h) ∧
      (∀ h, joint h (b+1) q ↔ b+2 ≤ h) := by
  obtain ⟨x,y,p⟩ := witnessProperties (b+2+n) b (by omega) (by omega)
  refine ⟨_,x,y,?_,?_⟩ <;> intro h <;> rw [p.region] <;> omega

theorem topBound (k b : Nat) :
    measured (joint (k+2) b) ≤ o (theory k b) :=
  sup_le fun c => line_le ⟨c.property.1.1,freeBase (allowExtra c.property.1.2)⟩ c.property.2

theorem advance (u : earlier k b j c) :
    measured (joint (k+2) b) < measured (joint (j+2) c) := by
  have t : 0 < c ∨ 0 < j := by unfold earlier marks at u; omega
  rw [exactValue t]
  exact le_lt (topBound k b) (Mixed.ordered u)

theorem everyCell (t : reaches k b j c) (p : joint (k+2) b q) :
    joint (j+2) c q := by
  by_cases a : 0 < c
  · exact climbs t p a (roomFor ordinaryLevels j a)
  unfold reaches marks at t
  exact p.relax (by omega) (by omega)

end

section
/-- The classification determines both orders. Implication of the
tests quantifies over all binary programs. Strict comparison of the
suprema uses actual well-orders. -/
theorem ranking (k b j c : Nat) :
    ((∀ q, joint (k+2) b q → joint (j+2) c q) ↔ reaches k b j c) ∧
    (measured (joint (k+2) b) < measured (joint (j+2) c) ↔ earlier k b j c) := by
  have m : ∀ {k b j c}, (∀ q, joint (k+2) b q → joint (j+2) c q) →
      measured (joint (k+2) b) ≤ measured (joint (j+2) c) := by
    intro u v a r f
    apply sup_le
    intro z
    exact le_sup (fun x : LineFor (joint (a+2) r) => lineType x.val x.property.1.1 x.property.2)
      ⟨_,⟨z.property.1.1,f z.val z.property.1.2⟩,z.property.2⟩
  refine ⟨⟨?_,fun h _ => everyCell h⟩,⟨?_,advance⟩⟩
  · intro f
    apply Classical.byContradiction
    intro h
    exact lt_not_ge.mp (advance (k:=j) (b:=c) (j:=k) (c:=b)
      (by unfold reaches at h; unfold earlier; omega)) (m f)
  intro h
  apply Classical.byContradiction
  intro e
  apply lt_not_ge.mp h
  apply m
  exact fun _ => everyCell (by unfold reaches; unfold earlier at e; omega)

end

end UniverseLevels.Spectrum
