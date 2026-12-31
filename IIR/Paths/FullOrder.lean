module

public import IIR.Intermediate.Strictness

@[expose] public section

set_option autoImplicit false

/-! Actual issuers for both external unions. A single standard
header supplies a standard height and a standard KP derivation.
Its claim is then verified in every model of the full union. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}
open IIR
open IIR.FiniteTarget (bundle pass)
variable {G : F 1}

theorem useGate (t : ∀ {C}, KP C → S C) (p : ∀ {C}, S C → SetLogic.Pure C)
    (a : Provable KP (frame G i k))
    (g : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w),
      Models M S → Sat M (one (f.numeral i).val) G) :
    Provable S (claim k) := by
  apply complete_extensional (t .extAx) (fun _ h => p h) (pure_claim _)
  intro D M e u
  have v : Models M KP := fun _ c => u (t c)
  have kp := (kp_rules _).mp v
  letI := kp.nonempty
  obtain ⟨w,z⟩ := Origin.has_natural kp e
  let f : Frame M w := ⟨kp,e,z⟩
  exact obtainClaim f (SetLogic.sound v a) (g f u)

theorem big : Issuer bundle FiniteTarget.pass := by
  have b : ∀ {C}, KP C → bundle C := fun c => ⟨0,.base c⟩
  have p : ∀ {C}, bundle C → SetLogic.Pure C :=
    fun ⟨i,c⟩ => Increment.pure (FiniteTarget.pure i) c
  refine ⟨b,p,?_,?_⟩
  · intro k d h
    obtain ⟨i,r⟩ := proofAbove h
    exact useGate b p r fun f t => atLevel f (t ⟨i,.step⟩)
  · intro q h
    obtain ⟨i,r⟩ := FiniteTarget.finite h
    exact FiniteTarget.eventual (FiniteTarget.front i r)

def small (j : Nat) := Tails.pass (FiniteTarget.matrix j)

theorem each (j : Nat) : Issuer (Tails.standard j) (small j) := by
  have b : ∀ {C}, KP C → Tails.standard j C := fun c => ⟨0,.base c⟩
  have p : ∀ {C}, Tails.standard j C → SetLogic.Pure C := fun c => Tails.pure (FiniteTarget.matrix j) c
  refine ⟨b,p,?_,?_⟩
  · intro k d h
    obtain ⟨i,r⟩ := proofTail (FiniteTarget.matrix j) h
    exact useGate b p r fun f t => atTail f (t ⟨i,.step⟩)
  · intro q h
    obtain ⟨i,r⟩ := Tails.finite h
    exact Tails.eventual (FiniteTarget.matrix j) (Tails.front (FiniteTarget.matrix j) i r)

end Stratification.FiniteBounds.Series

/-! Explicit lines for the two external unions, and for the higher
theory that quantifies over all its own numbers. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}
open IIR IIR.RecursiveMahlo

def completeOrder := order FiniteTarget.pass
def tailOrder (i : Nat) := order (small i)
def chartOrder (i : Nat) := schedule (Charts.statement i)

theorem allPaid : Provable Heights.theory (PR.WF completeOrder) :=
  Increment.in_theory Heights.pure _ fun f h =>
    Browse.realize f (Ribbon.certify f (FiniteTarget.pays f h))

theorem tailsPaid (i : Nat) : Provable (Charts.middle i) (PR.WF (tailOrder i)) :=
  Increment.in_theory (Charts.pureStatement i) _ fun f h =>
    Browse.realize f (Ribbon.certify f (Tails.pays (FiniteTarget.matrix i) f h))

theorem chartPaid (i : Nat) : Provable (add KPl (i+1)) (PR.WF (chartOrder i)) := by
  apply (Scale.covered (Charts.pureStatement i)).replace
  intro _ g
  cases g with
  | base p => exact ax_theorem (.base (.base p))
  | step => exact Charts.covering i

theorem wholeWF : WellFounded (PR.holds completeOrder) :=
  founded big FiniteTarget.reliable

theorem tailsWF (i : Nat) : WellFounded (PR.holds (tailOrder i)) :=
  Tails.reliable i _ ⟨linear _,tailsPaid i⟩

theorem chartWF (i : Nat) : WellFounded (PR.holds (chartOrder i)) :=
  soundLine (Charts.pureStatement i) (Tails.reliable i)

theorem agreement (i : Nat) {l : Nat} {Γ : Seq l} :
    SetLogic.Deriv (MahloDomains.Tails.Theory i) Γ ↔ SetLogic.Deriv (Tails.standard i) Γ := by
  have both {D : Type} (M : Model D) (e : Extensional M) :
      Models M (MahloDomains.Tails.Theory i) ↔ Models M (Tails.standard i) :=
    (MahloDomains.Tails.meaning i).trans (Tails.truth i e).symm
  constructor
  · intro p
    exact p.replace fun _ a => complete_extensional ⟨0,.base .extAx⟩
      (fun _ h => (each i).pure h) (MahloDomains.Tails.pure a)
      (fun m e g => (both m e).mpr g a)
  · intro p
    exact p.replace fun _ a => complete_extensional (.base .extAx)
      (fun _ h => MahloDomains.Tails.pure h) ((each i).pure a)
      (fun m e g => (both m e).mp g a)

theorem completeType :
    lineType completeOrder (linear _) wholeWF = o external :=
  (exactType big wholeWF).trans RecursiveMahlo.value.symm

theorem tailType (i : Nat) :
    lineType (tailOrder i) (linear _) (tailsWF i) = o (MahloDomains.Tails.Theory i) :=
  (exactType (each i) (tailsWF i)).trans (RecursiveMahlo.compare (fun _ => agreement i)).symm

theorem chartType (i : Nat) :
    lineType (chartOrder i) (law _) (chartWF i) = o (Charts.middle i) :=
  exactly (Charts.pureStatement i) (chartWF i)

theorem atFirst :
    lineType (tailOrder 0) (linear _) (tailsWF 0) = o MarkedTheory.Base :=
  (exactType (each 0) (tailsWF 0)).trans Tails.value.symm

theorem gaps (i : Nat) :
    o (stage i) < o (MahloDomains.Tails.Theory i) ∧
    o (MahloDomains.Tails.Theory i) < o (Charts.middle i) ∧
    o (Charts.middle i) < o (add KPl (i+1)) := by
  refine ⟨Above.above i,?_,Charts.strict i⟩
  rw [RecursiveMahlo.compare (fun _ => agreement i)]
  exact Tails.rise i

end Stratification.FiniteBounds.Series

/-! The whole union certifies every fixed support, but no program
certified in the union can answer the entire line. The negative
assertion allows branching responses and finite nonempty paths. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}
open IIR IIR.RecursiveMahlo
open Annotated.Wrap (Intrinsic)

theorem belowAll (p : Provable external (PR.WF q)) :
    ∃ α, α < o external ∧ Short (PR.holds q) α := by
  obtain ⟨i,t⟩ := FiniteTarget.finite (in_bundle p)
  have r : Reliable (FiniteTarget.theory i) :=
    fun _ g => FiniteTarget.reliable _ ⟨g.1,FiniteTarget.install g.2⟩
  obtain ⟨α,b,v⟩ := Scale.space (FiniteTarget.pure i) r t
  exact ⟨α,lt_of_le b (Increment.relation fun _ e => from_bundle (FiniteTarget.install e)),v⟩

theorem belowSome (p : Provable (MahloDomains.Tails.Theory i) (PR.WF q)) :
    ∃ α, α < o (MahloDomains.Tails.Theory i) ∧ Short (PR.holds q) α := by
  obtain ⟨n,h⟩ := Above.fragment p
  obtain ⟨α,b,v⟩ := Scale.space (Above.pure i n) (Above.trust i n) h
  exact ⟨α,lt_trans b (Above.less i n),v⟩

theorem forbid {p : PR 2} (e : Line.Strict (PR.holds p))
    (w : WellFounded (PR.holds p))
    (h : lineType p e w = o S)
    (r : ∃ α, α < o S ∧ Short (PR.holds q) α) :
    ¬ Answers (PR.holds p) (PR.holds q) := by
  obtain ⟨α,b,v⟩ := r
  intro t
  apply lt_not_ge.mp b
  rw [← h]
  exact Ribbon.bound (shrinks t v) e w

theorem rigid (p : Intrinsic q) :
    (∃ f : Nat → Nat, ∀ y x, PR.holds q y x → PR.holds completeOrder (f y) (f x)) ∧
    ¬ Answers (PR.holds completeOrder) (PR.holds q) :=
  ⟨transfer big wholeWF (in_bundle (Annotated.Comparison.upper p)),
    forbid _ _ completeType (belowAll (Annotated.Comparison.upper p))⟩

theorem rigidAt (p : Provable (MahloDomains.Tails.Theory i) (PR.WF q)) :
    (∃ f : Nat → Nat, ∀ y x, PR.holds q y x → PR.holds (tailOrder i) (f y) (f x)) ∧
    ¬ Answers (PR.holds (tailOrder i)) (PR.holds q) :=
  ⟨transfer (each i) (tailsWF i) ((agreement i).mp p),
    forbid _ _ (tailType i) (belowSome p)⟩

theorem identity (q : PR 2) : Answers (PR.holds q) (PR.holds q) :=
  ⟨Eq,fun _ => ⟨_,rfl⟩,fun _ _ e j r => ⟨j,e ▸ Route.one r,rfl⟩⟩

theorem unproved : ¬Intrinsic completeOrder :=
  fun b => (rigid b).2 (identity _)

theorem unprovedAt (i : Nat) :
    ¬Provable (MahloDomains.Tails.Theory i) (PR.WF (tailOrder i)) :=
  fun b => (rigidAt b).2 (identity _)

theorem firstGap :
    ¬Provable MarkedTheory.Base (PR.WF (tailOrder 0)) :=
  fun b => unprovedAt 0 (MahloDomains.Tails.zeroProof.mpr ((MarkedTheory.wfExact _).mp b))

end Stratification.FiniteBounds.Series

/-! The exact full order is excluded at every finite syntax height.
Each specified segment embeds by the identity into some closed
certified order. The latter order may depend on the segment. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}
open IIR IIR.RecursiveMahlo
open Annotated.Wrap (Intrinsic)

theorem modern :
    lineType completeOrder (linear _) wholeWF = Annotated.Comparison.ordinal :=
  completeType.trans Annotated.Comparison.exact.symm

theorem approximated :
    lineType completeOrder (linear _) wholeWF = sup size :=
  completeType.trans cofinal.symm

theorem atFalse :
    lineType (tailOrder 0) (linear _) (tailsWF 0) = o (MarkedTheory.Name.Theory false) := by
  rw [tailType,← MahloDomains.Tails.value,MahloDomains.Tails.finiteValue]
  exact le_antisymm
    (Increment.relation fun _ p => (MarkedTheory.Name.pureAgreement (PR.pure_wf _)).mpr p)
    (Increment.relation fun _ p => (MarkedTheory.Name.pureAgreement (PR.pure_wf _)).mp p)

theorem historicalWitness :
    Intrinsic (tailOrder 0) ∧ ¬Provable MarkedTheory.Base (PR.WF (tailOrder 0)) ∧
    ¬Provable (MarkedTheory.Name.Theory false) (PR.WF (tailOrder 0)) := by
  have p := (tailsPaid 0).replace fun _ a => by
    cases a with
    | base g => exact ax_theorem (show add KPl 1 _ from .base (.base g))
    | step =>
      apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ c => KPl.pure c) _)
        (Charts.pureStatement 0)
      intro D M e t
      have k := (kp_rules _).mp (show Models M KP from fun _ a => t (.base (.base a)))
      exact (Charts.meaning (FiniteTarget.matrix 0) e).mpr
        (Charts.stack (FiniteTarget.matrix 0) k e (t (.base (.limit Seven.table))) (Charts.fullSeed t))
  exact ⟨Annotated.Comparison.lower (lift_stage (proof_up (mono weaker p))),firstGap,
    fun b => unprovedAt 0 (MahloDomains.Tails.zeroProof.mpr ((MarkedTheory.Name.pureAgreement (PR.pure_wf _)).mp b))⟩

theorem segment (k : Nat) :
    ∃ p, Line.Strict (PR.holds p) ∧ Intrinsic p ∧
      (∀ {u v}, PR.holds completeOrder v u → PR.holds completeOrder u k ∨ u = k →
        PR.holds p v u) := by
  obtain ⟨p,g,r⟩ := localBound big k
  exact ⟨p,g.1,Annotated.Comparison.lower (from_bundle g.2),r⟩

theorem noHeight : ¬∃ h, limited h completeOrder :=
  fun v => unproved ((union _).mpr v)

theorem higher :
    o KPM < lineType (tailOrder 0) (linear _) (tailsWF 0) ∧
    lineType (tailOrder 0) (linear _) (tailsWF 0) <
      lineType completeOrder (linear _) wholeWF := by
  rw [tailType,completeType,← MahloDomains.Tails.value,MahloDomains.Tails.finiteValue]
  exact ⟨lt_trans Above.historical.1 Above.historical.2.1,firstOrder.2⟩

end Stratification.FiniteBounds.Series
