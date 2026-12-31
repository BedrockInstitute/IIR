module

public import IIR.UniverseModels.Interpretation

@[expose] public section

set_option autoImplicit false

namespace Stratification.Finite
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo

theorem notProved : ¬ Provable Theory (PR.WF separating) := by
  intro h
  have b := line_le (S := Theory) ⟨authorized.1,h⟩ founded
  exact lt_not_ge.mp (le_lt explicit.1 explicit.2.1) b
end Stratification.Finite

/-! The activation estimate uses the formation premises of both sides
of a law. The left-hand side exposes its charged symbol even under the
full dependent abstraction used to close the law. -/
namespace GeneralIIR.LevelSemantics
open IIR Stratification.FiniteBounds

def bill : List Head → Nat
  | [] => 0
  | h :: hs => max (charge h) (bill hs)

def seen : Cell → Nat
  | .term _ t u _ => max (nose t) (nose u)
  | _ => 0

theorem billAppend (l k : List Head) : bill (l ++ k) = max (bill l) (bill k) := by
  induction l with
  | nil => exact (Nat.zero_max _).symm
  | cons i l ih => simp only [List.cons_append,bill,ih,Nat.max_assoc]

variable {g : Cell} {h : Nat}
abbrev Plot (g : Cell) := Tree Builder.finished.display g

def safe (n : Nat) {g : Cell} (p : Plot g) : Prop :=
  annotation p ≤ n → bill (heads p) ≤ n ∧ seen g ≤ n ∧ endLevels g ≤ n

set_option maxHeartbeats 600000 in
theorem inspect (n : Nat) (p : Plot g) : safe n p := by
  induction p <;>
    simp_all only [safe,annotation,heads,billAppend,bill,seen,
      endLevels,Cell.ok,Cell.map,Cell.has,Cell.ty,applyLast,pull,
      term,context,nose,Nat.max_le,Nat.zero_le,and_true,true_and] <;>
    grind only [onTypes,onLaws]

theorem chargeLower {u : Head} {i : Nat} (e : i ∈ dataLevels u) : i+2 ≤ charge u := by
  rcases u with s|r
  · cases s <;> simp only [dataLevels,List.not_mem_nil] at e <;> try contradiction
    all_goals obtain ⟨_, hj, rfl⟩ := whereActive.mp e; exact Nat.succ_le_succ hj
  · cases r <;> simp only [dataLevels,List.not_mem_nil] at e <;> try contradiction
    all_goals obtain ⟨_, hj, rfl⟩ := whereActive.mp e; exact Nat.succ_le_succ hj

theorem billPoint {u : Head} {l : List Head} (h : u ∈ l) : charge u ≤ bill l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

theorem covered (p : Plot g) (t : annotation p ≤ h) : Meets (h-1) p := by
  refine ⟨List.range (h-1),by simp,?_⟩
  intro x a i e
  have j := Nat.le_trans (chargeLower e) (Nat.le_trans (billPoint a) ((inspect h p) t).1)
  exact List.mem_range.mpr (by omega)

end GeneralIIR.LevelSemantics

/-! Simultaneous bounds refer to a single pair of formation and
inhabitation derivations. No intersection of existential statements. -/
namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}

namespace Mixed
open GeneralIIR GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open GeneralIIR.LevelSemantics (preciseAt chargeLower billPoint inspect)

theorem sameProgram (p : joint (k+2) b q) :
    Provable (theory k b) (PR.WF q) := by
  obtain ⟨A,e,t,h,j,L,l,s⟩ := p
  apply withGate (n := k) (A := fun i => i ∈ L) (pure_wf q) l (fun _ _ a => a)
  intro D M w f T g c
  have x := jointLaws g c
  have y := preciseAt Builder.faithful x A.formed s.left
    (Nat.le_trans (Nat.le_max_left ..) h)
  have z := preciseAt Builder.faithful x t.formed s.right
    (Nat.le_trans (Nat.le_max_left ..) j)
  change (Ambient.target g (exactMachine f)).Equal [] A.code.erase A.code.erase (.U 0) at y
  change (Ambient.target g (exactMachine f)).Equal [] t.code.erase t.code.erase A.code.erase at z
  rw [e,Annotated.eraseAccAll] at y z
  apply (wf_arithmetic f.kp f.ext q).mpr
  intro w' f'
  obtain rfl := Origin.omega_unique f.kp f.ext
    ((Origin.natural_iff f.kp f.ext).mp f.nat) ((Origin.natural_iff f.kp f.ext).mp f'.nat)
  have u : f' = f := Subsingleton.elim _ _
  rw [u]
  exact g.descend y z

theorem oneBudget {h : Nat} (d : limited h q) : joint h (h-1) q := by
  obtain ⟨A,e,t,i,j⟩ := d
  refine ⟨A,e,t,i,j,List.range (h-1),by simp,?_⟩
  intro x a r c
  have bound := chargeLower c
  apply List.mem_range.mpr
  rcases List.mem_append.mp a with p|p
  · have u := Nat.le_trans (billPoint p) ((inspect h A.formed)
      (Nat.le_trans (Nat.le_max_left ..) i)).1
    omega
  · have u := Nat.le_trans (billPoint p) ((inspect h t.formed)
      (Nat.le_trans (Nat.le_max_left ..) j)).1
    omega

theorem fixedHeight (p : limited (k+2) q) : Provable (MahloDomains.Tails.Theory k) (PR.WF q) := by
  rw [← atFull (Nat.lt_succ_self k)]
  exact sameProgram (oneBudget p)

theorem jointBound (k b : Nat) : measured (joint (k+2) b) ≤ o (theory k b) :=
  sup_le fun c => line_le ⟨c.property.1.1,sameProgram c.property.1.2⟩ c.property.2

theorem heightBound (k : Nat) : Stratification.FiniteBounds.size (k+2) ≤ o (MahloDomains.Tails.Theory k) :=
  sup_le fun c => line_le ⟨c.property.1.1,fixedHeight c.property.1.2⟩ c.property.2

theorem firstHeight (d : limited 2 q) : Provable Stratification.Finite.Theory (PR.WF q) :=
  MahloDomains.Tails.zeroProof.mp (fixedHeight (k := 0) d)

end Mixed
end UniverseLevels

/-! Match the upper bounds on height and number of effective levels. It remains to
construct name trees and finitely many changes of domain. This lemma gives no extra
elimination at the lowest bound with no effective levels. -/
namespace Annotated.Layered.StableTest
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Stratification.FiniteBounds (joint limited)
open UniverseLevels.Mixed (Scheme)
open SetLogic (PR F Matrix Provable)
variable {k b : Nat} {A : F 1} {q : PR 2}

def Landing (k b : Nat) (A : F 1) (q : PR 2) :=
  letI := ledger k b
  ∃ (r : Recipes) (t : @WithTrees (ledger k b) r), @Stage (ledger k b) r t _ (clash q) A

def Transport (k b : Nat) (A : F 1) :=
  letI := ledger k b
  ∃ (r : Recipes) (t : @WithTrees (ledger k b) r),
    ∀ {n} (B : F n), Matrix B → @Stage (ledger k b) r t _ B A

theorem Transport.landing (h : Transport k b A) (q : PR 2) : Landing k b A q := by
  obtain ⟨r,t,s⟩ := h
  exact ⟨r,t,s _ (bounded q)⟩

theorem Landing.real (r : Landing k b A q) (room : 0 < b ∨ 0 < k)
    (p : Provable (Scheme A) (PR.WF q)) : Obtained k b q := by
  letI := ledger k b
  obtain ⟨c,u,s⟩ := r
  letI : Recipes := c
  letI : WithTrees := u
  letI : BottomRoom := BottomRoom.ledgerRoom room
  open scoped Starting in
  exact Stage.answer s p

theorem Landing.read (r : Landing k b A q) (room : 0 < b ∨ 0 < k)
    (p : Provable (Scheme A) (PR.WF q)) : joint (k+2) b q :=
  result (r.real room p)

theorem Landing.exact (r : Landing k b (UniverseLevels.Mixed.base k b) q)
    (room : 0 < b ∨ 0 < k) :
    joint (k+2) b q ↔ Provable (UniverseLevels.Mixed.theory k b) (PR.WF q) :=
  ⟨UniverseLevels.Mixed.sameProgram, r.read room⟩

theorem Landing.height (r : Landing k (k+1) (UniverseLevels.Mixed.base k (k+1)) q) :
    limited (k+2) q ↔ Provable (MahloDomains.Tails.Theory k) (PR.WF q) := by
  rw [← UniverseLevels.Mixed.atFull (Nat.lt_succ_self k)]
  constructor
  · intro t
    exact (r.exact (Or.inl (Nat.succ_pos k))).mp (UniverseLevels.Mixed.oneBudget t)
  · intro t
    exact ((r.exact (Or.inl (Nat.succ_pos k))).mpr t).project.1

end Annotated.Layered.StableTest

/-! Test the entry to the first domain using the same separating program. If every
site reached could stop, the upper theory for finite admissible tails would prove
well-foundedness for that program, a contradiction. -/
namespace Annotated.Layered.StableTest.Entrance
open Mahlo.VTree.ReflectionStep
open Mahlo.Canopy (Recipes WithTrees)
open Rise
variable [Book] [Recipes] [WithTrees] [WithComputation] [Charged 0]

theorem immediate {Q : Class}
    (u : ∀ p, Source p → Current p (ListOf IIR.RecursiveMahlo.fixedPart))
    (h : Step Source Q (ListOf IIR.RecursiveMahlo.fixedPart)) (r : Step Q Q rates)
    {n} (B : SetLogic.F n) (b : SetLogic.Matrix B) : Stage B (UniverseLevels.Mixed.base 0 1) := by
  apply h.one r b
  intro c
  exact Mahlo.VTree.ReflectionStep.start B b (fun p s => c p ⟨s,u p s⟩)

end Annotated.Layered.StableTest.Entrance
namespace Annotated.Layered.StableTest.Entrance
open Mahlo.VTree.ReflectionStep
open scoped Annotated.Layered.Nova.Paid
open Annotated.Layered.Nova.Upper
open Stratification.Finite (separating)
local instance account : Book := ledger 0 1
local instance payment : Charged 0 := ⟨Nat.zero_lt_succ 0⟩

theorem test {q : SetLogic.PR 2} (h : Clear Source (clash q)) :
    SetLogic.Provable Stratification.Finite.Theory (SetLogic.PR.WF q) := by
  letI := Wide.Raise.ordinary
  letI : Wide.Rules := Wide.Raise.validated
  letI := Vacant.small
  letI : Vacant.Rules := Vacant.cheaper
  have d := First.firstEntrance _ (bounded q) h
  have r : Obtained 0 1 q := fromTrial d.trial
  exact UniverseLevels.Mixed.firstHeight (result r).project.1

theorem notClear : ¬Clear Source (clash separating) :=
  fun h => Stratification.Finite.notProved (test h)

theorem live : ∃ p, Source p ∧ (∃ e, p.sees e (clash separating)) ∧ ¬p.last := by
  apply Classical.byContradiction
  intro no
  apply notClear
  intro p c e x
  exact Classical.byContradiction fun y => no ⟨p,c,⟨e,x⟩,y⟩
end Annotated.Layered.StableTest.Entrance
