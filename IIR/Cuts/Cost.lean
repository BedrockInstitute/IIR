module

public import IIR.Cuts.Restriction
public import IIR.Paths.FullOrder

@[expose] public section

set_option autoImplicit false

/-! One exact order for the modern language, another for each
external family of admissible tails. Every specified segment is paid
in its own theory, and the whole order is paid one level outside. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

open IIR IIR.RecursiveMahlo
open Annotated.Wrap (Intrinsic)
variable {C : F 0}

theorem pureGate (a : SetLogic.Pure C) : Issuer (Increment.theory C) (Increment.approval C) :=
  ⟨fun c => .base c,fun c => Increment.pure a c,claimOfHeader,
    fun p => Increment.eventual_permit (Increment.claim_of a p)⟩

theorem pureCovered (a : SetLogic.Pure C) :
    Provable (Increment.theory (Increment.next C)) (PR.WF (whole (Increment.approval C))) :=
  Increment.in_theory (Increment.pure_next a) _ fun f h => Browse.realize f
    (Ribbon.certify f (unrestricted f (Increment.funds f a h)))

def current := whole FiniteTarget.pass
def former (i : Nat) := whole (small i)
def part := piece FiniteTarget.pass
def oldPart (i : Nat) := piece (small i)

theorem currentWF : WellFounded (PR.holds current) :=
  Capped.well big FiniteTarget.reliable

theorem formerPay (i : Nat) : Provable (Charts.middle i) (PR.WF (former i)) :=
  Increment.in_theory (Charts.pureStatement i) _ fun f h =>
    Browse.realize f (Ribbon.certify f (unrestricted f
      (Tails.pays (FiniteTarget.matrix i) f h)))

theorem formerWF (i : Nat) : WellFounded (PR.holds (former i)) :=
  Tails.reliable i _ ⟨linearity _,formerPay i⟩

theorem currentPay : Provable Heights.theory (PR.WF current) :=
  Increment.in_theory Heights.pure _ fun f h => Browse.realize f
    (Ribbon.certify f (unrestricted f (FiniteTarget.pays f h)))

theorem currentType :
    lineType current (linearity _) currentWF = o external :=
  (Capped.value big currentWF).trans RecursiveMahlo.value.symm

theorem formerType (i : Nat) :
    lineType (former i) (linearity _) (formerWF i) = o (MahloDomains.Tails.Theory i) :=
  (Capped.value (each i) (formerWF i)).trans (RecursiveMahlo.compare (fun _ => agreement i)).symm

theorem proper (i : Nat) :
    ¬Provable (MahloDomains.Tails.Theory i) (PR.WF (former i)) :=
  fun p => forbid _ _ (formerType i) (belowSome p) (identity _)

theorem absent : ¬Intrinsic current :=
  fun p => forbid _ _ currentType (belowAll (Annotated.Comparison.upper p)) (identity _)

theorem allProper (i : Nat) (c : Bool) (k : Nat) :
    Provable (MahloDomains.Tails.Theory i) (PR.WF (oldPart i c k)) :=
  (agreement i).mpr (pieces (each i) c k)

theorem present (c : Bool) (k : Nat) : Intrinsic (part c k) :=
  Annotated.Comparison.lower (from_bundle (pieces big c k))

theorem attained :
    lineType current (linearity _) currentWF = Annotated.Comparison.ordinal ∧
    ¬Intrinsic current ∧ ∀ c k, Intrinsic (part c k) :=
  ⟨currentType.trans Annotated.Comparison.exact.symm,absent,present⟩

end Stratification.FiniteBounds.Capped

/-! The cost of the actual segments is unbounded. The threshold
is a point in ONE fixed order, not a choice of unrelated programs. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

open IIR IIR.RecursiveMahlo
open Annotated.Wrap (Intrinsic)

def demanding (H : B 2) (m z : Nat) :=
  ∀ k, PR.holds (whole H) z k ∨ z = k → ∀ c q, AnyBook m q →
    ¬Answers (PR.holds (piece H c k)) (PR.holds q)

theorem expensive (z m : Nat) (p : resists H (o (Thin.theory m)) z) :
    demanding H m z :=
  fun k t c q b => p k t c q (space (Thin.pure m) (rel m) ((steps m q).1 b))

theorem growsOn (m : Nat) :
    ∃ z, o (Thin.theory m) = rank (line current (linearity _) currentWF) z ∧
      demanding FiniteTarget.pass m z := by
  have t : o (Thin.theory m) < o external :=
    lt_of_le (tower m).2 (Increment.relation fun _ p => lift_stage p)
  rw [← currentType] at t
  obtain ⟨z,e,p⟩ := boundary currentWF t
  exact ⟨z,e,expensive _ _ p⟩

theorem formerCosts (i : Nat) :
    ∃ z, o (Thin.theory i) = rank (line (former i) (linearity _) (formerWF i)) z ∧
      demanding (small i) i z := by
  have t := lt_trans (tower i).2 (Above.location i).1
  rw [← formerType] at t
  obtain ⟨z,e,p⟩ := boundary (formerWF i) t
  exact ⟨z,e,expensive _ _ p⟩

theorem allLater (m : Nat) :
    ∃ z, ∀ k, PR.holds current z k ∨ z = k → ∀ c,
      ¬AnyBook m (part c k) ∧ (∃ h, limited h (part c k)) ∧
        ∀ h, limited h (part c k) → m < h := by
  obtain ⟨z,_,p⟩ := growsOn m
  refine ⟨z,?_⟩
  intro k r c
  have a : ¬AnyBook m (part c k) := fun d => p k r c _ d (identity _)
  exact ⟨a,(union _).mp (present c k),
    fun _ h => Nat.lt_of_not_le (fun e => a (budgeted (cost (enlarge e h))))⟩

theorem noConstant (c : Bool) :
    ¬∃ h, ∀ k, limited h (part c k) := by
  rintro ⟨h,p⟩
  obtain ⟨z,a⟩ := allLater h
  exact Nat.lt_irrefl h ((a z (.inr rfl) c).2.2 h (p z))

end Stratification.FiniteBounds.Capped

/-! Both precise one-head theories prove the actual cuts of
their representing order. The modern calculus proves its whole. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

open IIR IIR.RecursiveMahlo
open Annotated.Wrap (Intrinsic)

/-- The order for i+1 Mahlo domains followed by arbitrary finite
admissible tails is provably well-founded with i+2 Mahlo domains. -/
theorem formerInStage (i : Nat) :
    Provable (RecursiveMahlo.stage (i + 1)) (PR.WF (former i)) := by
  have p := (formerPay i).replace fun _ a => by
    cases a with
    | base g => exact ax_theorem (show add KPl (i+1) _ from .base (.base g))
    | step =>
      apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ c => KPl.pure c) _)
        (Charts.pureStatement i)
      intro D M e t
      have k := (kp_rules _).mp (show Models M KP from fun _ a => t (.base (.base a)))
      exact (Charts.meaning (FiniteTarget.matrix i) e).mpr
        (Charts.stack (FiniteTarget.matrix i) k e (t (.base (.limit Seven.table))) (Charts.fullSeed t))
  exact proof_up (mono weaker p)

theorem admitted (i : Nat) : Intrinsic (former i) :=
  Annotated.Comparison.lower (lift_stage (formerInStage i))

/-- Full three-block reflection proves well-foundedness of the exact
order for the external union. -/
theorem currentInKP3 : Provable SetLogic.T (PR.WF current) :=
  SetLogic.Origin.original.lift_proof (IIR.Heights.move currentPay)

theorem twoReadings (P : AxSet)
    (h : ∀ q, Provable P (PR.WF q) ↔ Provable Finite.Theory (PR.WF q)) :
    lineType (former 0) (linearity _) (formerWF 0) = o P ∧
    Intrinsic (former 0) ∧ ¬Provable P (PR.WF (former 0)) ∧
    ∀ c k, Provable P (PR.WF (oldPart 0 c k)) := by
  refine ⟨?_,admitted 0,fun p => proper 0 (MahloDomains.Tails.zeroProof.mpr ((h _).mp p)),
    fun c k => (h _).mpr (MahloDomains.Tails.zeroProof.mp (allProper 0 c k))⟩
  rw [formerType,← MahloDomains.Tails.value,MahloDomains.Tails.finiteValue]
  exact le_antisymm (Increment.relation fun _ g => (h _).mpr g)
    (Increment.relation fun _ g => (h _).mp g)

theorem externalReading :
    lineType (former 0) (linearity _) (formerWF 0) = o MarkedTheory.Base ∧
    Intrinsic (former 0) ∧ ¬Provable MarkedTheory.Base (PR.WF (former 0)) ∧
    ∀ c k, Provable MarkedTheory.Base (PR.WF (oldPart 0 c k)) :=
  twoReadings _ MarkedTheory.wfExact

theorem namedReading :
    lineType (former 0) (linearity _) (formerWF 0) = o (MarkedTheory.Name.Theory false) ∧
    Intrinsic (former 0) ∧ ¬Provable (MarkedTheory.Name.Theory false) (PR.WF (former 0)) ∧
    ∀ c k, Provable (MarkedTheory.Name.Theory false) (PR.WF (oldPart 0 c k)) :=
  twoReadings _ (fun q => MarkedTheory.Name.pureAgreement (PR.pure_wf q))

end Stratification.FiniteBounds.Capped
