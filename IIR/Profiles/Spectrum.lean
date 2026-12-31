module

public import IIR.Profiles.Tails
public import IIR.Spectrum.Calibration

@[expose] public section

set_option autoImplicit false

namespace MahloDomains.Depth

section
/-! The fixed tail and the first level at which every separating program
is paid.  These are the set-theoretic statements only. -/
open SetLogic SetLogic.Ordinal SetLogic.PR IIR IIR.RecursiveMahlo Stratification.Finite Extra
variable {D : Type} {M : Model D} {n m : Nat} {C : F 0}

/-- This also holds for non-extensional models.  Only one and the same
witness for the longest request is needed in the forward implication. -/
theorem book (n : Nat) :
    Models M (One 0 n) ↔ Models M (AtMost n) := by
  constructor
  · intro g
    have k : Models M KP := fun _ a => g (.basic a)
    obtain ⟨x,t⟩ := (Tails.read k 0 n).mp (g .grant)
    intro a h
    cases h with
    | base h => exact k h
    | top b L P =>
      obtain ⟨y,v⟩ := Tower.shorten t b
      exact (Stratification.Finite.read ..).mpr ⟨y,Tower.map
        (fun _ r => mahlo.supports r) (fun _ r => r.interior P) v⟩
  · intro g
    have k : Models M KP := fun _ a => g (.base a)
    obtain ⟨x,t⟩ := (Stratification.Finite.read ..).mp
       (g (.top (Nat.le_refl n) Fstar Seven.table))
    intro a h
    cases h with
    | basic h => exact k h
    | grant =>
      exact (Tails.read k 0 n).mpr ⟨x,Tower.map
        (fun _ r => (atModel k).mp r) (fun _ r => (admits k).mp r) t⟩

theorem sameSentences (n : Nat) :
    Provable (One 0 n) C ↔ Provable (AtMost n) C := by
  constructor
  · intro p
    apply complete
    exact fun _ h => SetLogic.sound ((book n).mpr h) p
  · intro p
    apply complete
    exact fun _ h => SetLogic.sound ((book n).mp h) p

def level : Nat → AxSet
  | 0 => KPM
  | n+1 => One 0 n

def test : Nat → PR 2
  | 0 => TwoCosts.witness 0
  | n+1 => Shadow.testCode 0 n

theorem room {q : PR 2} :
    Provable (stage 0) (WF q) ↔ Provable (One 0 0) (WF q) :=
  (oneStep 0 q).symm.trans (oneCode 0 0 q)

theorem ascend {q : PR 2} (a : n ≤ m) (p : Provable (level n) (WF q)) :
    Provable (level m) (WF q) := by
  cases n with
  | zero =>
    cases m with
    | zero => exact p
    | succ j =>
      have h : Provable (add KPM 0) (WF q) := p.replace fun _ u => ax_theorem (.base u)
      exact more (Nat.zero_le j) (room.mp (proof_up h))
  | succ i =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero i a)
    | succ j => exact more (Nat.le_of_succ_le_succ a) p

theorem next (n : Nat) : L (level (n+1)) (test n) := by
  cases n with
  | zero => exact ⟨(TwoCosts.stagePays 0).1,room.mp (TwoCosts.stagePays 0).2⟩
  | succ j =>
    have z := Shadow.witnessIn 0 j
    exact ⟨z.1,z.2.replace fun _ h => Shadow.append h⟩

theorem denied (n : Nat) : ¬ Provable (level n) (WF (test n)) := by
  cases n with
  | zero =>
    intro p
    exact TwoCosts.notPaid 0 (p.replace fun _ b => ax_theorem (.base b))
  | succ j => exact fun p => (Shadow.split 0 j).2 ((oneCode 0 j _).mpr p)

theorem firstLevel (n m : Nat) :
    Provable (level m) (WF (test n)) ↔ n < m := by
  constructor
  · intro p
    exact Nat.lt_of_not_le fun u => denied n (ascend u p)
  · intro u
    exact ascend u (next n).2

theorem real (n : Nat) : WellFounded (PR.holds (test n)) := by
  cases n with
  | zero => exact TwoCosts.sound 0
  | succ j => exact Shadow.solid 0 j

end

section
/-! Consecutive rows of the history spectrum. Only the pure set theories are
formalized. The program from row n is above every line admitted by that row. -/
open SetLogic SetLogic.Ordinal SetLogic.PR IIR IIR.RecursiveMahlo Extra

theorem covers (n : Nat) (q : PR 2) (p : L (level n) q) :
    ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
      (∀ i j, PR.holds q i j → PR.holds (test n) (f i) (f j)) := by
  cases n with
  | zero => exact TwoCosts.includes 0 q ⟨p.1,p.2.replace fun _ h => ax_theorem (.base h)⟩
  | succ j => exact Shadow.embeddings (Tails.matrix 0 j) _ p

theorem top (n : Nat) (a : Nat) (h : a ≠ 0) : holds (test n) a 0 := by
  cases n with
  | zero => exact Increment.top _ a h
  | succ _ => exact Increment.top _ a h

def span (n : Nat) := lineType (test n) (next n).1 (real n)
def segment (n : Nat) := belowZero (test n) (next n).1 (real n)

theorem accounted (n : Nat) :
    o (level n) ≤ segment n ∧ segment n < span n ∧ span n ≤ o (level (n+1)) :=
  bounds _ (next n) (top n) (covers n) (real n)

theorem ordered (n : Nat) : o (level n) < span n ∧ span n ≤ o (level (n+1)) :=
  ⟨le_lt (accounted n).1 (accounted n).2.1, (accounted n).2.2⟩

theorem higher (n : Nat) : span n < span (n+1) :=
  le_lt (ordered n).2 (ordered (n+1)).1

theorem chain (n : Nat) : o (level n) < o (level (n+1)) :=
  lt_of_le (ordered n).1 (ordered n).2

theorem spectrum :
    o (Three.Four 0) = sup span ∧ o (Three.Four 0) = sup (fun n => o (level n)) := by
  have e : o (Three.Four 0) = sup span := by
    rw [Shadow.exactLimit 0]
    apply le_antisymm
    · exact sup_le fun n => le_sup span (n+1)
    · apply sup_le
      intro n
      cases n with
      | zero => exact le_trans (lt_le (higher 0)) (le_sup (Shadow.extent 0) 0)
      | succ j => exact le_sup (Shadow.extent 0) j
  refine ⟨e,?_⟩
  rw [e]
  apply le_antisymm
  · exact sup_le fun n => le_trans (ordered n).2 (le_sup (fun m => o (level m)) (n+1))
  · exact sup_le fun n => le_trans (lt_le (ordered n).1) (le_sup span n)

end

end MahloDomains.Depth

/-! A bridge between the modern fragment and the *set theories*
used to calibrate the historical rules. No LF judgment is assumed. -/
set_option maxRecDepth 4500
set_option maxHeartbeats 560000
namespace UniverseLevels.Spectrum
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds
open Annotated.Layered.StableTest.HeightTransfer
open UniverseLevels.Mixed
variable {k b j c n : Nat} {q : PR 2}
open IIR.RecursiveMahlo (KPM)

private theorem omitZero {q : PR 2} (p : Provable (Thin.theory 0) (PR.WF q)) :
    Provable KPM (PR.WF q) := by
  apply (Intervals.lift (j:=1) (k:=0) p).replace
  intro _ a
  cases a with
  | base h => exact ax_theorem h
  | layers e _ => cases e

theorem freeToKPM {q : PR 2} (t : budget 0 q) :
    Provable KPM (PR.WF q) := omitZero (upper t)

theorem freeBelowKPM : measured (budget 0) < o KPM :=
  lt_of_le (UniverseLevels.improves 0) (Increment.relation fun _ => omitZero)

open MahloDomains.Depth (level)
theorem firstHeight (q : PR 2) :
    joint 2 1 q ↔ ∃ n, Provable (level n) (PR.WF q) := by
  rw [ExactHeight.saturated 0 1 (by decide)]
  constructor
  · intro t
    obtain ⟨n,p⟩ := MahloDomains.Extra.witness t
    exact ⟨n+1,p⟩
  rintro ⟨n,p⟩
  exact MahloDomains.Shadow.tail (i:=0) (n:=n)
    (MahloDomains.Depth.ascend (Nat.le_succ n) p)

theorem jointSpectrum :
    measured (joint 2 1) = sup (fun n => o (level n)) ∧
    measured (joint 2 1) = sup MahloDomains.Depth.span := by
  have e : measured (joint 2 1) = o (MahloDomains.Three.Four 0) := by
    apply congrArg measured
    exact funext fun q => propext ((ExactHeight.saturated 0 1 (by decide) q).trans
      (MahloDomains.Tails.codes 0 q).symm)
  rw [e]
  exact ⟨MahloDomains.Depth.spectrum.2,MahloDomains.Depth.spectrum.1⟩

/-- All the cofinal separators have exactly the same minimal modern costs. -/
theorem separatingCosts (n h b : Nat) :
    joint h b (MahloDomains.Depth.test n) ↔ 2 ≤ h ∧ 1 ≤ b := by
  constructor
  · intro f
    refine ⟨GeneralIIR.Measure.minimum f.project.1,?_⟩
    rcases Nat.eq_zero_or_pos b with rfl|d
    · have u := freeToKPM f.project.2
      have v := (MahloDomains.Depth.firstLevel n 0).mp u
      omega
    exact d
  rintro ⟨u,v⟩
  exact ((firstHeight _).mpr ⟨n+1,(MahloDomains.Depth.next n).2⟩).relax u v

theorem between (n : Nat) :
    measured (budget 0) < o (level n) ∧
      o (level n) < measured (joint 2 1) := by
  have a : measured (budget 0) < o (level n) := by
    induction n with
    | zero => exact freeBelowKPM
    | succ n ih => exact lt_of_le ih (lt_le (MahloDomains.Depth.chain n))
  refine ⟨a,?_⟩
  rw [jointSpectrum.1]
  exact lt_of_le (MahloDomains.Depth.chain n) (le_sup (fun i => o (level i)) (n+1))

end UniverseLevels.Spectrum
