module

public import IIR.Results.Theorems

@[expose] public section

set_option autoImplicit false

namespace Stratification.FiniteBounds
open IIR SetLogic SetLogic.PR SetLogic.Ordinal GeneralIIR
open RecursiveMahlo (stage lift_stage same_stage external)

theorem barrier (n : Nat) :
    Line.Strict (PR.holds (Thin.line n)) ∧ WellFounded (PR.holds (Thin.line n)) ∧
    Provable (stage n) (PR.WF (Thin.line n)) ∧
    Annotated.Wrap.Intrinsic (Thin.line n) ∧ ¬budget n (Thin.line n) := by
  obtain ⟨l,w,p,_⟩ := Thin.separation n
  have a := (same_stage n _).mpr p
  refine ⟨l,w,a,Annotated.Comparison.lower (lift_stage a),?_⟩
  have h := (bounds _ (Thin.above n) (Increment.top _)
    (Increment.includes (Thin.pure n)) w).1
  have c := le_lt h (rank_lt _ _)
  exact fun z => lt_not_ge.mp c (line_le ⟨l,upper z⟩ w)

theorem allTrees (n : Nat) {t}
    (p : Tree Builder.finished.display (.term [] t t (Annotated.AccAll (Thin.line n))))
    (L : List Nat) (e : (heads p).flatMap dataLevels ⊆ L) : n < L.length := by
  apply Nat.lt_of_not_le
  exact fun s => (barrier n).2.2.2.2 ⟨t,p,(precise p).mpr ⟨L,s,e⟩⟩

theorem unbounded (n : Nat) {t}
    (p : Tree Builder.finished.display (.term [] t t (Annotated.AccAll (Thin.line n)))) :
    ∃ h ∈ heads p, ∃ i ∈ dataLevels h, n ≤ i := by
  apply Classical.byContradiction
  intro f
  apply Nat.lt_irrefl n
  have g := allTrees n p (List.range n)
  rw [List.length_range] at g
  apply g
  intro i e
  obtain ⟨h,t,s⟩ := List.mem_flatMap.mp e
  exact List.mem_range.mpr (Nat.lt_of_not_le fun a => f ⟨h,t,i,s,a⟩)

theorem strictRise (n : Nat) : ∃ m, n < m ∧ budget m (Thin.line n) ∧
    measured (budget n) < measured (budget m) := by
  obtain ⟨l,w,_,h,b⟩ := barrier n
  obtain ⟨m,p⟩ := (exact _).mp h
  refine ⟨m,Nat.lt_of_not_le (fun e => b (more e p)),p,?_⟩
  have g := (bounds _ (Thin.above n) (Increment.top _)
    (Increment.includes (Thin.pure n)) w).1
  have a := le_lt g (rank_lt _ _)
  have t : lineType (Thin.line n) l w ≤ measured (budget m) :=
    le_sup (fun c : LineFor (budget m) => lineType c.val c.property.1.1 c.property.2)
      ⟨_,⟨l,p⟩,w⟩
  exact lt_of_le (le_lt (tower n).1 a) t

end Stratification.FiniteBounds

namespace Stratification.FiniteBounds
open IIR GeneralIIR SetLogic SetLogic.Ordinal
open RecursiveMahlo (stage external)
variable {n m : Nat} {q : PR 2}

theorem codes (q : PR 2) : (∃ n, limited n q) ↔ ∃ n, Provable (stage n) (PR.WF q) :=
  (union q).symm.trans ((Annotated.Comparison.sameCode q).trans (RecursiveMahlo.finite _))

theorem grows (n : Nat) :
    Provable (stage n) (PR.WF (Thin.line n)) ∧
    (∃ m, limited m (Thin.line n)) ∧
    ∀ m, limited m (Thin.line n) → n < m := by
  obtain ⟨_,_,h,l,k⟩ := barrier n
  exact ⟨h,(union _).mp l,fun _ t => Nat.lt_of_not_le fun e => k (more e (cost t))⟩

theorem common (L : List (PR 2)) (h : ∀ q ∈ L, Provable external (PR.WF q)) :
    ∃ m, ∀ q ∈ L, limited m q := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons q L ih =>
    obtain ⟨a,g⟩ := (union _).mp (Annotated.Comparison.lower (h q (.head _)))
    obtain ⟨b,r⟩ := ih (fun x e => h x (List.mem_cons_of_mem _ e))
    refine ⟨max a b,?_⟩
    intro x e
    rcases List.mem_cons.mp e with rfl|t
    · exact enlarge (Nat.le_max_left _ _) g
    · exact enlarge (Nat.le_max_right _ _) (r x t)

end Stratification.FiniteBounds

namespace Stratification.FiniteBounds
open IIR SetLogic SetLogic.Ordinal SetLogic.PR
open RecursiveMahlo (stage external)
variable {k n : Nat} {Γ : Seq n}

theorem uniformLine (k : Nat) :
    ∃ h : Nat, k + 1 < h ∧ limited h (Thin.line (k+1)) ∧
      Line.Strict (PR.holds (Thin.line (k+1))) ∧ WellFounded (PR.holds (Thin.line (k+1))) ∧
      Provable (stage (k+1)) (PR.WF (Thin.line (k+1))) ∧ Collects k (Thin.line (k+1)) ∧
      o (stage k) < size h := by
  obtain ⟨l,w,p,b,_⟩ := barrier (k+1)
  obtain ⟨h,u⟩ := (union _).mp b
  refine ⟨h,(grows (k+1)).2.2 h u,u,l,w,p,contains k,?_⟩
  have r : o (stage k) ≤ o (Thin.theory (k+1)) := Increment.relation fun _ => thinNext
  have c := bounds _ (Thin.above (k+1)) (Increment.top _)
    (Increment.includes (Thin.pure (k+1))) w
  have e : lineType (Thin.line (k+1)) l w ≤ size h :=
    le_sup (fun x : LineFor (limited h) => lineType x.val x.property.1.1 x.property.2)
      ⟨_,⟨l,u⟩,w⟩
  exact lt_of_le (le_lt (le_trans r c.1) c.2.1) e

theorem cofinal : sup size = o external := by
  rw [RecursiveMahlo.stages]
  apply SetLogic.Ordinal.le_antisymm
  · apply sup_le
    intro k
    exact le_trans (lt_le (below k).2) (le_sup (fun n => o (stage n)) k)
  · apply sup_le
    intro k
    obtain ⟨h,_,_,_,_,_,_,b⟩ := uniformLine k
    exact lt_le (lt_of_le b (le_sup size h))

theorem adjacent (n : Nat) : ∃ m, n ≤ m ∧ size m < size (m+1) := by
  obtain ⟨h,_,_,_,_,_,_,b⟩ := uniformLine n
  have a := lt_of_le ((below n).2) (lt_le b)
  suffices ∀ i, size n < size i → ∃ m, n ≤ m ∧ size m < size (m+1) from this h a
  intro i
  induction i with
  | zero => exact fun x => False.elim (lt_not_ge.mp x (inc (Nat.zero_le _)))
  | succ i ih =>
    intro x
    by_cases y : size i < size (i+1)
    · exact ⟨i,Nat.le_of_lt_succ (Nat.lt_of_not_le fun z => lt_not_ge.mp x (inc z)),y⟩
    have e : size (i+1) ≤ size i :=
      Classical.byContradiction (fun t => y (lt_not_ge.mpr t))
    exact ih (lt_of_le x e)

end Stratification.FiniteBounds

namespace Stratification.Finite
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {Γ : Seq n}

theorem sameCode (q : PR 2) (p : Provable Theory (PR.WF q)) : IIR.Proves q :=
  Calibration.toIIR (lift_stage (proof_up (mono weaker (intoCovered p))))

theorem separated : IIR.Proves separating ∧ ¬ Provable Theory (PR.WF separating) := by
  exact ⟨Calibration.toIIR authorized.2,notProved⟩

theorem location : o KPM < o Theory ∧ o Theory < IIR.ordinal :=
  ⟨situated.1, Calibration.exactOrdinal.symm ▸ strict⟩

end Stratification.Finite

namespace Stratification.Finite.Program
open SetLogic IIR.RecursiveMahlo Horn Horn.Rules Horn.Raw
variable {D : Type} {M : Model D} {h : D} {n : Nat}

theorem consistent : Consistent Theory :=
  fun d => separated.2 (.sub (by simp) d)

theorem strictByCon :
    Provable external con ∧ ¬ Provable Theory con :=
  ⟨inE,second consistent⟩

end Stratification.Finite.Program

namespace Stratification.MarkedTheory
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
open Finite.Program
variable {n : Nat} {Γ : Seq n}

theorem strictByCon :
    Provable external con ∧ ¬ Provable Base con :=
  ⟨Finite.Program.inE,fun p => Finite.Program.strictByCon.2 (pureEliminate pure_con p)⟩

theorem consistent : Consistent Base :=
  fun p => Finite.Program.consistent (transport p)

theorem sameCode (q : PR 2) (p : Provable Base (PR.WF q)) : IIR.Proves q :=
  Finite.sameCode q ((wfExact q).mp p)

theorem separated :
    IIR.Proves Finite.separating ∧ ¬ Provable Base (PR.WF Finite.separating) :=
  ⟨Finite.separated.1,fun p => Finite.separated.2 ((wfExact _).mp p)⟩

theorem interval :
    o KPM < o Base ∧ o Base ≤ o (add KPl 1) ∧ o (add KPl 1) < o (add KPM 1) ∧
      o (add KPM 1) < IIR.ordinal := by
  rw [pto,IIR.Calibration.exactOrdinal]
  exact Finite.situated

theorem location : o KPM < o Base ∧ o Base < IIR.ordinal := by
  rw [pto]
  exact Finite.location

end Stratification.MarkedTheory

namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain.BaseCase
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Nova.Upper
open scoped Annotated.Layered.Nova.Paid
open Stratification.FiniteBounds (joint limited)
open SetLogic (PR Provable)
variable {q : PR 2}
attribute [local instance] account payment

open IIR SetLogic.Ordinal
open Stratification.Finite (Theory)
variable (o₀ : Offering) (a : Startable) (s : Repeatable)
include o₀ a s

theorem location :
    o IIR.RecursiveMahlo.KPM < Stratification.FiniteBounds.size 2 ∧ Stratification.FiniteBounds.size 2 < IIR.ordinal := by
  rw [levelTwo o₀ a s]
  exact Stratification.Finite.location

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain.BaseCase

namespace UniverseLevels.ExactHeight
open IIR SetLogic SetLogic.Ordinal Stratification.FiniteBounds
open Stratification.Finite (Theory)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Nova.Upper
open Annotated.Layered.Tableau (offerAll)
open scoped Annotated.Layered.Nova.Paid
attribute [local instance] BaseCase.account BaseCase.payment

variable {q : PR 2} {b : Nat}

theorem strict :
    o IIR.RecursiveMahlo.KPM < Stratification.FiniteBounds.size 2 ∧ Stratification.FiniteBounds.size 2 < IIR.ordinal :=
  BaseCase.location offerAll inaugural succeeding

end UniverseLevels.ExactHeight

/-! Genuine closed judgments of full IIR forcing height and effective
IR levels. The necessity estimates apply even with unrestricted ordinary
type theory. Sufficiency at the stated resource values is separate. -/
namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}

namespace Mixed
open GeneralIIR GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open GeneralIIR.LevelSemantics (preciseAt chargeLower billPoint inspect)
open MahloDomains IIR.RecursiveMahlo
variable {i h c : Nat}

theorem possible (u : Provable (External b) (PR.WF q)) : Annotated.Wrap.Intrinsic q :=
  Annotated.Comparison.lower (lift_stage ((steps b _).2.1 (toCover u)))

theorem forceActive (i : Nat) :
    Annotated.Wrap.Intrinsic (Scale.mesh 0 i) ∧
    ∀ k b, boundedIIR (k+2) b (Scale.mesh 0 i) → i ≤ b ∧ i+1 ≤ k+2 := by
  refine ⟨Annotated.Comparison.lower (lift_stage ((Scale.atStage 0 i i).mpr (Nat.le_refl i))),?_⟩
  intro k b p
  have z := (entry k b i).mp (freeBase p)
  unfold marks at z
  omega

theorem forceHeight (p : limited h (Scale.mesh 0 i)) : i+1 ≤ h := by
  have u := minimum p
  obtain ⟨k,rfl⟩ : ∃ k, h = k+2 := ⟨h-2,by omega⟩
  exact ((forceActive i).2 k _ (allowExtra (oneBudget p))).2

theorem forceBoth (b n : Nat) :
    Annotated.Wrap.Intrinsic (test b n) ∧
    ∀ k c, boundedIIR (k+2) c (test b n) →
      (b+1 ≤ c ∧ b+2 ≤ k+2) ∨ (b ≤ c ∧ b+n+2 ≤ k+2) := by
  refine ⟨possible (includeFinite (atSuccessor b n)),?_⟩
  intro k c h
  have t := (testAccepted _ _ _ _).mp (freeBase h)
  unfold marks at t
  omega

theorem single (n : Nat) :
    Annotated.Wrap.Intrinsic (test 1 n) ∧
    ∀ h, joint h 1 (test 1 n) → n+3 ≤ h := by
  refine ⟨(forceBoth 1 n).1,?_⟩
  intro h p
  have u := minimum p.project.1
  obtain ⟨k,rfl⟩ : ∃ k, h = k+2 := ⟨h-2,by omega⟩
  have x := (forceBoth 1 n).2 k 1 (allowExtra p)
  omega

theorem replace (n : Nat) : Provable (theory 1 2) (PR.WF (test 1 n)) ∧
    ∀ k, k ≤ n → ¬ boundedIIR (k+2) 1 (test 1 n) := by
  refine ⟨(testAccepted ..).mpr (Or.inl (by decide)),?_⟩
  intro k a p
  have z := (forceBoth 1 n).2 k 1 p
  omega

end Mixed
end UniverseLevels
