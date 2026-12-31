module

public import IIR.Audit.Height
public import IIR.Calibration.Tails
public import IIR.Marked.Arithmetic

@[expose] public section

set_option autoImplicit false

/-!
# Bounding expensive data levels by ordinary syntactic height

An IR instance requires an exception only if its branches fill its data
level and the output level is higher. The output must then be visible
strictly above the exception in the same expression. This yields a
strict finite-stage upper bound without the three-level padding.
-/
namespace IIR.Universes
open SetLogic SetLogic.PR SetLogic.Ordinal
open RecursiveMahlo (stage same_stage lift_stage)

private theorem levelCost {n : Nat} (r : Levels) (e : r.top ≤ n) :
    Thin.Allowed (fun i => i < n) r := by
  have hj : r.j ≤ r.sig := by
    unfold Levels.sig
    cases r.shape <;> simp <;> omega
  have ht : r.sig ≤ r.top := Nat.le_max_right _ _
  by_cases a : r.j ≤ r.data
  · exact .inl (.inl a)
  · exact .inr (Nat.lt_of_lt_of_le (Nat.lt_of_not_le a)
      (Nat.le_trans hj (Nat.le_trans ht e)))

private theorem symbolCost {n : Nat} (s : Symbol) (e : s.cut - 2 ≤ n) :
    Thin.permitted (fun i => i < n) s := by
  cases s <;> first | exact True.intro | (apply levelCost; simp only [Symbol.cut] at e; omega)

private theorem equationCost {n : Nat} (r : Rule) (e : r.cut - 2 ≤ n) :
    Thin.permittedLaw (fun i => i < n) r := by
  cases r <;> first | exact True.intro | (apply levelCost; simp only [Rule.cut] at e; omega)

namespace Trace
theorem charge {n : Nat} {g : Goal} (d : Trace g) (h : d.height ≤ n) :
    Thin.Deriv (fun i => i < n) g := by
  induction d with
  | empty => exact .empty
  | @extend Γ Δ A B i _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .extend (iha ha) (ihb hb)
  | @symCtx Γ Δ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .symCtx (iha ha)
  | @transCtx Γ Δ Θ _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .transCtx (iha ha) (ihb hb)
  | @symSub Γ σ τ Δ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .symSub (iha ha)
  | @transSub Γ σ τ υ Δ _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .transSub (iha ha) (ihb hb)
  | @sym Γ t u A _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .sym (iha ha)
  | @trans Γ t u v A _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .trans (iha ha) (ihb hb)
  | @convSub Γ Γ' σ τ Δ Δ' _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .convSub (iha ha) (ihb hb) (ihc hc)
  | @convCtx Γ Δ t u A _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .convCtx (iha ha) (ihb hb)
  | @conv Γ t u A B i _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .conv (iha ha) (ihb hb)
  | @terminal Γ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .terminal (iha ha)
  | @unique Γ σ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .unique (iha ha)
  | @identity Γ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .identity (iha ha)
  | @comp Γ Δ Θ σ τ ρ θ _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .comp (iha ha) (ihb hb)
  | @leftId Γ σ Δ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .leftId (iha ha)
  | @rightId Γ σ Δ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .rightId (iha ha)
  | @assoc Γ Δ Θ Ξ σ τ ρ _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .assoc (iha ha) (ihb hb) (ihc hc)
  | @wk Γ A i _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .wk (iha ha)
  | @last Γ A i _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .last (iha ha)
  | @snoc Γ Δ A i σ τ t u _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .snoc (iha ha) (ihb hb) (ihc hc)
  | @first Γ Δ A i σ t _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .first (iha ha) (ihb hb) (ihc hc)
  | @second Γ Δ A i σ t _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .second (iha ha) (ihb hb) (ihc hc)
  | @snocComp Γ Δ Θ A i σ τ t _ _ _ _ iha ihb ihc ihd =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, hd, _⟩ := h
    exact .snocComp (iha ha) (ihb hb) (ihc hc) (ihd hd)
  | @snocId Γ A i _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .snocId (iha ha)
  | @subst Γ Δ t u A σ τ _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .subst (iha ha) (ihb hb)
  | @substId Γ t A _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .substId (iha ha)
  | @substComp Γ Δ Θ σ τ t A _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .substComp (iha ha) (ihb hb) (ihc hc)
  | @univ Γ i _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .univ i (iha ha)
  | @univSub Γ Δ σ i _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .univSub i (iha ha)
  | @pi Γ A A' B B' i j _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .pi (iha ha) (ihb hb)
  | @piSub Γ Δ A B i j σ _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .piSub (iha ha) (ihb hb) (ihc hc)
  | @lam Γ A B i j t u _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .lam (iha ha) (ihb hb) (ihc hc)
  | @app Γ A B f g t u _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact .app (iha ha) (ihb hb)
  | @applyLast Γ A B f g _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .applyLast (iha ha)
  | @beta Γ A B i j t u _ _ _ _ iha ihb ihc ihd =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, hd, _⟩ := h
    exact .beta (iha ha) (ihb hb) (ihc hc) (ihd hd)
  | @eta Γ A B f _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact .eta (iha ha)
  | @unlam Γ A B i j t _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .unlam (iha ha) (ihb hb) (ihc hc)
  | @lamSub Γ Δ A B i j t σ _ _ _ _ iha ihb ihc ihd =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, hd, _⟩ := h
    exact .lamSub (iha ha) (ihb hb) (ihc hc) (ihd hd)
  | @appSub Γ Δ A B f t σ _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact .appSub (iha ha) (ihb hb) (ihc hc)
  | @declared Γ s _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, fee⟩ := h
    exact .declared s (symbolCost s fee) (iha ha)
  | @constSub Γ Δ σ s _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, fee⟩ := h
    exact .constSub s (symbolCost s fee) (iha ha)
  | @computation Γ r _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, fee⟩ := h
    exact .computation r (equationCost r fee) (iha ha)
end Trace

theorem byLevel {n : Nat} {q : PR 2} (h : access n q) :
    Thin.Proves (fun i => i < n) q := by
  obtain ⟨t,d,b⟩ := h
  exact ⟨t,d.charge b⟩

theorem byCount {n : Nat} {q : PR 2} (h : access n q) : Thin.Uses n q :=
  ⟨fun i => i < n,⟨List.range n,by simp,fun _ e => List.mem_range.mpr e⟩,byLevel h⟩

theorem sharper (n : Nat) :
    strength n ≤ o (Thin.theory n) ∧ o (Thin.theory n) < o (stage n) := by
  constructor
  · apply sup_le
    intro c
    exact line_le ⟨c.property.1.1,Thin.same (byCount c.property.1.2)⟩ c.property.2
  · rw [RecursiveMahlo.compare (same_stage n)]
    exact Thin.strict n

end IIR.Universes

/-!
# Comparison with a four-sentence scheme

The height of the demand is external. In particular the derivation on the
right of 'four' uses just one natural number and four closed sentences.
The statement for a marked calculus is deliberately one-sided.
-/
namespace IIR.Connections
open SetLogic SetLogic.PR SetLogic.Ordinal
open RecursiveMahlo (external stage)
open Universes (access)
open MahloDomains.Three (Four)

theorem counted {q : PR 2} {n : Nat} (h : Thin.Uses n q) :
    SetLogic.Deriv (Four n) [PR.WF q] := by
  obtain ⟨F,⟨L,c,b⟩,a⟩ := h
  obtain ⟨m,v⟩ := Thin.induction a
  apply MahloDomains.Three.wf
  apply (RecursiveMahlo.same_stage n _).mpr
  apply Increment.in_theory (FiniteTarget.pure n) q
  intro D M w f t
  obtain ⟨d,u⟩ := (FiniteTarget.meaning ..).mp t
  have g : Heights.Domain M d ∧ Thin.Supply M (Thin.insideD M d) n := by
    cases n with
    | zero => exact ⟨u,trivial⟩
    | succ n => exact u
  obtain ⟨e,_,p⟩ := Thin.plan (F := F) f (Thin.withinDomain f g.1).2
    g.2 c (n := m+1) (fun i _ => b i)
  obtain ⟨T,s,_,paid,_⟩ := Thin.build f p
  exact v s (Nat.le_refl _) paid

theorem inFour {q : PR 2} {n : Nat} (h : access n q) :
    SetLogic.Deriv (Four n) [PR.WF q] := counted (Universes.byCount h)

theorem finiteTarget {L : GeneralIIR.Language} (e : GeneralIIR.Standard L)
    {q : PR 2} (p : L.proves q) : ∃ i, SetLogic.Deriv (Four i) [PR.WF q] :=
  (MahloDomains.Three.sameFloor q).mp (e.upper p)

theorem strictFinite :
    o Stratification.Finite.Theory < o MahloDomains.Three.all := by
  rw [MahloDomains.Three.fixedValue]
  exact Stratification.Finite.strict

end IIR.Connections

/-!
# Intervals between successive Mahlo domains

M counts the number of domains required to be members of the outer model.
j counts iterations of the operation "every parameter belongs to a transitive
admissible set satisfying ...". All indices are external natural numbers.
-/
namespace IIR.Intervals

open SetLogic SetLogic.Ordinal
open RecursiveMahlo (add stage KPl KPM covered pureCovered)
open Thin (ax pureAx)
variable {D : Type} {M : Model D} {n j k : Nat}

def condition (j : Nat) : Nat → F 0
  | 0 => ax j
  | k+1 => .and (ax j) (FiniteTarget.sentence k)

def system (j k : Nat) := Increment.theory (condition j k)

theorem pure (j k : Nat) : SetLogic.Pure (condition j k) := by
  cases k with
  | zero => exact pureAx j
  | succ k => exact .both (pureAx j) (FiniteTarget.pure k)

theorem twice (k : Nat) : system 2 k = Thin.theory k := by
  cases k <;> rfl

theorem above (j k : Nat) (u : KPRules M) (t : TrueIn M (condition (j+1) k)) :
    TrueIn M (Increment.next (condition j k)) := by
  cases k with
  | zero => exact t
  | succ k =>
    have z : TrueIn M (ax (j+1)) ∧ TrueIn M (FiniteTarget.sentence k) := t
    obtain ⟨d,q⟩ := (FiniteTarget.meaning ..).mp z.2
    apply (Increment.read ..).mpr
    intro x
    obtain ⟨b,a,h⟩ := u.pair x d
    obtain ⟨y,l,g,v⟩ := (Increment.read M (ax j)).mp z.1 b
    have e := g.trans l h
    exact ⟨y,g.trans l a,g,v,(true_domain ..).mp ((FiniteTarget.meaning ..).mpr
      ⟨⟨d,e⟩,(FiniteTarget.subdomain g.trans e).mpr q⟩)⟩

theorem next (j k : Nat) :
    L (system (j+1) k) (Increment.order (condition j k)) := by
  refine ⟨Increment.ordered _,Increment.paid (pure (j+1) k) _ _ ?_⟩
  exact fun f t => Increment.funds f (pure j k) (above j k f.kp t)

theorem reflected (j k : Nat) :
    Provable (add KPM k) (condition (j+1) k) := by
  have b : Provable KPM (ax (j+1)) :=
    RecursiveMahlo.atZero.mp ((RecursiveMahlo.equivalent 0).mpr (Thin.supports j))
  have q : Provable (add KPM k) (ax (j+1)) :=
    b.replace fun _ a => ax_theorem (.base a)
  cases k with
  | zero => exact q
  | succ k =>
    apply SetLogic.complete
    intro N h
    exact ⟨sound h q, RecursiveMahlo.to_old k (h (.layers rfl RecursiveMahlo.fixedPart))⟩

theorem lift {q : PR 2} (p : Provable (system (j+1) k) (PR.WF q)) :
    Provable (add KPM k) (PR.WF q) := by
  apply p.replace
  intro _ r
  cases r with
  | base c => exact ax_theorem (.base (.base c))
  | step => exact reflected j k

theorem reliable (j k : Nat) : WellFounded (PR.holds (Increment.order (condition j k))) := by
  have p := next j k
  exact FiniteTarget.reliable _ ⟨p.1,RecursiveMahlo.in_bundle
    (RecursiveMahlo.lift_stage (RecursiveMahlo.proof_up (lift p.2)))⟩

theorem increase (j k : Nat) : o (system j k) < o (system (j+1) k) :=
  gap _ (next j k) (Increment.top _) (Increment.includes (pure j k)) (reliable j k)

theorem bounded (j k : Nat) : o (system j k) < o (add KPM k) :=
  lt_of_le (increase j k) (Increment.relation fun _ => lift)

theorem zero (k : Nat) : o (system 0 (k+1)) = o (stage k) := by
  rw [RecursiveMahlo.compare (RecursiveMahlo.same_stage k)]
  apply RecursiveMahlo.compare
  intro n Γ
  constructor
  · intro h
    apply h.replace
    intro _ a
    cases a with
    | base h => exact ax_theorem (.base h)
    | step => exact complete fun _ m => ⟨m (.base .extAx),m .step⟩
  · intro h
    apply h.replace
    intro _ a
    cases a with
    | base h => exact ax_theorem (.base h)
    | step => exact complete fun _ m => (m .step).2

theorem cover (u : KPRules M) (e : Extensional M) :
    TrueIn M (RecursiveMahlo.cover Seven.table) ↔ TrueIn M (ax 1) := by
  rw [RecursiveMahlo.coverage,show ax 1 = Increment.next SetLogic.ext from rfl,Increment.read]
  constructor
  · intro p x
    obtain ⟨d,z,v⟩ := p x
    exact ⟨d,z,v,(true_domain ..).mp (Seven.all_KP u e v .extAx)⟩
  · intro p x
    obtain ⟨d,z,v,_⟩ := p x
    exact ⟨d,z,v⟩

theorem covers (u : KPRules M) (e : Extensional M) (k : Nat) :
    TrueIn M (covered k) ↔ TrueIn M (condition 1 k) := by
  cases k with
  | zero => exact cover u e
  | succ k => exact and_congr_left' (cover u e)

theorem once (k : Nat) : o (add KPl k) = o (system 1 k) := by
  rw [RecursiveMahlo.compare (fun _ => RecursiveMahlo.covered_iff k)]
  apply RecursiveMahlo.compare
  intro n Γ
  constructor
  · intro h
    apply h.replace
    intro _ a
    cases a with
    | base h => exact ax_theorem (.base h)
    | step =>
      apply complete_extensional (.base .extAx) (Increment.pure (pure 1 k)) (pureCovered k)
      exact fun _ e m => (covers (Increment.base_kp m) e k).mpr (m .step)
  · intro h
    apply h.replace
    intro _ a
    cases a with
    | base h => exact ax_theorem (.base h)
    | step =>
      apply complete_extensional (.base .extAx) (Increment.pure (pureCovered k)) (pure 1 k)
      exact fun _ e m => (covers (Increment.base_kp m) e k).mp (m .step)

theorem belowFour (n : Nat) : o (stage n) ≤ o (MahloDomains.Three.Four n) :=
  Increment.relation fun _ => MahloDomains.Three.wf

theorem fourUpper (n : Nat) : o (MahloDomains.Three.Four n) ≤ o (add KPl (n+1)) :=
  Increment.relation fun _ p =>
    RecursiveMahlo.mono (fun a => MahloDomains.Limits.larger false a) ((MahloDomains.Limits.four n _).mpr p)

theorem placement (n : Nat) :
    o (Thin.theory n) < o (stage n) ∧
    o (stage n) ≤ o (MahloDomains.Three.Four n) ∧
    o (MahloDomains.Three.Four n) ≤ o (add KPl (n+1)) ∧
    o (add KPl (n+1)) < o (Thin.theory (n+1)) ∧
    o (Thin.theory (n+1)) < o (add KPM (n+1)) := by
  refine ⟨(Universes.sharper n).2,belowFour n,fourUpper n,?_,?_⟩
  · rw [once,← twice]
    exact increase 1 (n+1)
  · rw [← twice]
    exact bounded 2 (n+1)

end IIR.Intervals
