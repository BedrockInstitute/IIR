module

public import IIR.Bounds.Consequences

@[expose] public section

set_option autoImplicit false

/-! The programs used to show that the inclusions are strict have
a proof at an explicit height. The same proof suffices without a height cap. -/
namespace Stratification.FiniteBounds
open IIR IIR.RecursiveMahlo SetLogic

theorem atMemberHeight {m : Nat} {q : PR 2} (p : Provable (add KPM m) (PR.WF q)) :
    limited (m+2) q :=
  UniverseLevels.Exhaustion.enter (proof_up p)

theorem fromMember {m : Nat} {q : PR 2} (p : Provable (add KPM m) (PR.WF q)) :
    Annotated.Wrap.Intrinsic q :=
  (FiniteBounds.union q).mpr ⟨m+2, atMemberHeight p⟩

end Stratification.FiniteBounds

namespace Stratification.FiniteBounds.Ribbon
open IIR SetLogic SetLogic.PR
open IIR.RecursiveMahlo (add KPM stage)
variable {m : Nat} {q p : PR 2}

theorem closed (m : Nat) : Annotated.Wrap.Intrinsic (graph m) :=
  fromMember (obtained m)

theorem attained (m : Nat) : ∃ b, m < b ∧ limited b (graph m) := by
  obtain ⟨b,h⟩ := (union _).mp (closed m)
  exact ⟨b,Nat.lt_of_not_le (fun e => stiff m (enlarge e h)),h⟩

end Stratification.FiniteBounds.Ribbon

namespace Stratification.FiniteBounds.Ribbon
open IIR SetLogic SetLogic.PR MahloDomains
open IIR.RecursiveMahlo (add stage KPM)
variable {m n : Nat} {p q : PR 2}

theorem upper (m : Nat) :
    ∃ h, m < h ∧ limited h (graph m) ∧
      Provable (add KPM m) (PR.WF (graph m)) ∧
      WellFounded (PR.holds (graph m)) ∧
      ∀ q : PR 2, Provable (Thin.theory m) (PR.WF q) →
        below (graph m) q ∧ ¬Sim (PR.holds (graph m)) (PR.holds q) := by
  obtain ⟨h,e,r⟩ := attained m
  exact ⟨h,e,r,obtained m,checked m,fun _ a => ⟨simulated a,noSimulation a⟩⟩

theorem uniform (n : Nat) :
    ∃ h, n+1 < h ∧ limited h (graph (n+1)) ∧
      WellFounded (PR.holds (graph (n+1))) ∧
      ∀ q : PR 2, Provable (stage n) (PR.WF q) ∨ Provable (Tails.Theory n) (PR.WF q) →
        below (graph (n+1)) q ∧ ¬Sim (PR.holds (graph (n+1))) (PR.holds q) := by
  obtain ⟨h,e,b,_,w,l⟩ := upper (n+1)
  exact ⟨h,e,b,w,fun q p => l q (fromTails (p.elim (steps n q).2.2.1 id))⟩

theorem firstLayer (q : PR 2) (h : Provable Stratification.Finite.Theory (PR.WF q) ∨
    Provable MarkedTheory.Base (PR.WF q) ∨ Provable (MarkedTheory.Name.Theory false) (PR.WF q)) :
    below (graph 1) q ∧ ¬Sim (PR.holds (graph 1)) (PR.holds q) := by
  have p := h.elim (first.2.1 _) (fun t => t.elim (marked.2.1 _) (named.2.1 _))
  exact ⟨simulated p,noSimulation p⟩

end Stratification.FiniteBounds.Ribbon

namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.PR SetLogic.Ordinal IIR
open IIR.RecursiveMahlo (add KPM stage)
open Stratification.FiniteBounds.Ribbon

theorem displayed (m : Nat) : Annotated.Wrap.Intrinsic (serial m) :=
  fromMember (nextStage m)

theorem levels (m : Nat) :
    ∃ h, m < h ∧ limited h (serial m) ∧ o (Thin.theory m) ≤ size h := by
  obtain ⟨h,p⟩ := (union _).mp (displayed m)
  have l : m < h := Nat.lt_of_not_le (fun e =>
    escapes (Thin.pure m) (rel m) (fixed (enlarge e p)))
  refine ⟨h,l,p,?_⟩
  rw [← measure m]
  exact le_sup (fun x : LineFor (limited h) => lineType x.val x.property.1.1 x.property.2)
    ⟨_,⟨strict m,p⟩,sound m⟩

theorem pack (m : Nat) :
    ∃ r, ∃ g : Line.Strict (PR.holds r), ∃ w : WellFounded (PR.holds r),
      lineType r g w = o (Thin.theory m) ∧
      Provable (add KPM m) (PR.WF r) ∧
      ¬AnyBook m r ∧
      (∃ h, m < h ∧ limited h r) ∧
      (∀ k, supports (Thin.theory m) r k) ∧
      ∀ q, Provable (Thin.theory m) (PR.WF q) →
        Answers (PR.holds q) (PR.holds r) ∧ ¬Answers (PR.holds r) (PR.holds q) := by
  obtain ⟨h,t,hp,_⟩ := levels m
  exact ⟨serial m,strict m,sound m,measure m,nextStage m,excluded m,
    ⟨h,t,hp⟩,segments m,fun _ p =>
    ⟨handles (Thin.pure m) (rel m) p,noAnswer (Thin.pure m) (rel m) p⟩⟩

end Stratification.FiniteBounds.Scale

namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.PR SetLogic.Ordinal IIR
open IIR.RecursiveMahlo (add KPM KPl stage)
open Stratification.FiniteBounds.Ribbon

theorem actual (j m : Nat) : Annotated.Wrap.Intrinsic (mesh j m) :=
  fromMember (atMember j m)

theorem exceeds (j m : Nat) :
    ¬AnyBook m (mesh (j+2) m) ∧ ∃ h, m < h ∧ limited h (mesh (j+2) m) := by
  have z : ¬Provable (Thin.theory m) (PR.WF (mesh (j+2) m)) := by
    intro h
    have d := below (Thin.pure m) (rel m) (q:=mesh (j+2) m) ⟨linear _ _,h⟩
    apply lt_not_ge.mp d
    change o (Thin.theory m) ≤ heightAt (j+2) m
    rw [← Intervals.twice m,← precise]
    exact byCounts j m
  obtain ⟨h,p⟩ := (union _).mp (actual (j+2) m)
  exact ⟨fun b => z ((steps m _).1 b),h,Nat.lt_of_not_le (fun e =>
    z (fixed (enlarge e p))),p⟩

end Stratification.FiniteBounds.Scale
