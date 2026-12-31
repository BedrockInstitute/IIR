module

public import IIR.Audit.Separations
public import IIR.Marked.Names

@[expose] public section

set_option autoImplicit false

namespace Stratification.FiniteBounds
open SetLogic SetLogic.Ordinal SetLogic.PR IIR MahloDomains
open RecursiveMahlo (stage external)
variable {k : Nat} {q : PR 2}

def Window (S : AxSet) (k : Nat) :=
  (∀ q, budget k q → Provable S (PR.WF q)) ∧
  (∀ q, Provable S (PR.WF q) → Provable (Thin.theory (k+1)) (PR.WF q)) ∧
  Provable S (PR.WF (Thin.line k)) ∧ ¬budget k (Thin.line k) ∧
  ¬Provable S (PR.WF (Thin.line (k+1))) ∧
  Annotated.Wrap.Intrinsic (Thin.line (k+1)) ∧ ¬budget (k+1) (Thin.line (k+1))

theorem tails (k : Nat) : Window (Tails.Theory k) k := by
  obtain ⟨_,_,p,_,u⟩ := barrier k
  obtain ⟨_,_,_,h,r⟩ := barrier (k+1)
  exact ⟨fun _ => intoTails,fun _ => fromTails,(Tails.codes k _).mp (Three.wf p),
    u,(earlierTheories (s:= Tails.Theory k) (fun _ => fromTails)).2,h,r⟩

theorem first : Window Stratification.Finite.Theory 0 := by
  have e (q) : Provable Stratification.Finite.Theory (PR.WF q) ↔
      Provable (Tails.Theory 0) (PR.WF q) :=
    (Tails.finiteCodes q).symm.trans (Tails.codes 0 q)
  obtain ⟨a,b,c,d,f,g,h⟩ := tails 0
  exact ⟨fun q h => (e q).mpr (a q h),fun q h => b q ((e q).mp h),
    (e _).mpr c,d,fun p => f ((e _).mp p),g,h⟩

theorem uniform (S : AxSet) (r : Window S k) :
    ∃ h, k+1 < h ∧ limited h (Thin.line (k+1)) ∧
    o S < size h ∧ ¬Provable S (PR.WF (Thin.line (k+1))) ∧
    (∀ q, L S q → ∃ f : Nat → Nat, (∀ x, PR.holds (Thin.line (k+1)) (f x) 0) ∧
      Function.Injective f ∧
      ∀ y x, PR.holds q y x ↔ PR.holds (Thin.line (k+1)) (f y) (f x)) := by
  obtain ⟨h,a,b,l,w,_⟩ := uniformLine k
  have t := (bounds _ (Thin.above _) (Increment.top _)
    (Increment.includes (Thin.pure _)) w).1
  have e : lineType (Thin.line (k+1)) l w ≤ size h :=
    le_sup (fun x : LineFor (limited h) => lineType x.val x.property.1.1 x.property.2)
      ⟨_,⟨l,b⟩,w⟩
  obtain ⟨p,u⟩ := earlierTheories r.2.1
  exact ⟨h,a,b,lt_of_le (le_lt (le_trans (Increment.relation r.2.1) t)
    (rank_lt _ _)) e,u,p⟩

theorem noCharge (k : Nat) : ¬∀ q, Provable (Tails.Theory k) (PR.WF q) → budget k q :=
  fun f => (tails k).2.2.2.1 (f _ (tails k).2.2.1)

theorem noReverse (k : Nat) : ¬∀ q, Annotated.Wrap.Intrinsic q →
    Provable (Tails.Theory k) (PR.WF q) :=
  fun f => (tails k).2.2.2.2.1 (f _ (tails k).2.2.2.2.2.1)

end Stratification.FiniteBounds

namespace Stratification.FiniteBounds
open IIR GeneralIIR SetLogic SetLogic.PR SetLogic.Ordinal

theorem marked : Window MarkedTheory.Base 0 := by
  obtain ⟨a,b,c,d,f,g,h⟩ := first
  exact ⟨fun q h => (MarkedTheory.wfExact q).mpr (a q h),
    fun q h => b q ((MarkedTheory.wfExact q).mp h),
    (MarkedTheory.wfExact _).mpr c,d,fun t => f ((MarkedTheory.wfExact _).mp t),g,h⟩

theorem named : Window (MarkedTheory.Name.Theory false) 0 := by
  have e (q) := MarkedTheory.Name.pureAgreement (PR.pure_wf q)
  obtain ⟨a,b,c,d,f,g,h⟩ := first
  exact ⟨fun q h => (e q).mpr (a q h),fun q h => b q ((e q).mp h),
    (e _).mpr c,d,fun t => f ((e _).mp t),g,h⟩

theorem witness :
    Line.Strict (PR.holds (Thin.line 1)) ∧ WellFounded (PR.holds (Thin.line 1)) ∧
    Annotated.Wrap.Intrinsic (Thin.line 1) ∧ ¬AnyBook 1 (Thin.line 1) ∧
    ¬Provable MarkedTheory.Base (PR.WF (Thin.line 1)) ∧
    ¬Provable (MarkedTheory.Name.Theory false) (PR.WF (Thin.line 1)) := by
  obtain ⟨l,w,_,b,_⟩ := barrier 1
  exact ⟨l,w,b,negative 1,marked.2.2.2.2.1,named.2.2.2.2.1⟩

end Stratification.FiniteBounds

namespace Stratification.FiniteBounds
open IIR SetLogic SetLogic.PR SetLogic.Ordinal MahloDomains GeneralIIR
open RecursiveMahlo (stage)
variable {k : Nat} {p q : PR 2}

theorem noOriginalRecode (s : Line.Strict (PR.holds p))
    (t : Tracks (PR.holds (Thin.line 1)) (PR.holds p)) :
    ¬Provable Stratification.Finite.Theory (PR.WF p) ∧
    ¬Provable MarkedTheory.Base (PR.WF p) ∧
    ¬Provable (MarkedTheory.Name.Theory false) (PR.WF p) :=
  ⟨fun a => charged ⟨s,first.2.1 _ a⟩ t,
   fun a => charged ⟨s,marked.2.1 _ a⟩ t,
   fun a => charged ⟨s,named.2.1 _ a⟩ t⟩

end Stratification.FiniteBounds
