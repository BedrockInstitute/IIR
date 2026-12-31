module

public import IIR.AdmissibleModel.ExtraLevels
public import IIR.Successor.Iteration

@[expose] public section

set_option autoImplicit false

section
/-! Transfer the same program for any externally finite admissible tail. -/
set_option maxRecDepth 2600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}
open StableTest.Rise (Current Jobs Passage Local)
open Annotated.Layered.Mahlo.VTree
open SetLogic (F Pure)
variable {A : F k} {L : List (F 0)} {p : Scene}

theorem towers [Charged 0] (o : Offering) (a : Startable) (s : Repeatable) {n : Nat}
    (B : F n) (b : SetLogic.Matrix B) : Stage B (UniverseLevels.Mixed.base 0 1) :=
  ReflectionStep.withTail (originStep o a) (tailStep o s) B b

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

section
set_option maxRecDepth 2900
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain.BaseCase
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Nova.Upper
open scoped Annotated.Layered.Nova.Paid
open Stratification.FiniteBounds (joint limited)
open SetLogic (PR Provable)
variable {q : PR 2}

section
/-! Use the actual derivation trees at height two with effective levels in {0}. Both
the joint bound and the height bound alone preserve the program. -/
local instance account : Book := ledger 0 1
local instance payment : Charged 0 := ⟨Nat.zero_lt_succ 0⟩

variable (o : Offering) (a : Startable) (s : Repeatable)
include o a s

theorem arrival : Transport 0 1 (UniverseLevels.Mixed.base 0 1) :=
  ⟨topRecipes,available,fun {_} B p => towers o a s B p⟩

theorem exactAt : joint 2 1 q ↔ Provable (UniverseLevels.Mixed.theory 0 1) (PR.WF q) :=
  ((arrival o a s).landing q).exact (.inl (by decide))

theorem allAt : limited 2 q ↔ Provable Stratification.Finite.Theory (PR.WF q) :=
  (((arrival o a s).landing q).height).trans MahloDomains.Tails.zeroProof

end

section
attribute [local instance] account payment

section
/-! One effective level suffices for all programs at height two. The program
equivalence gives the ordinal equality. -/
open IIR SetLogic.Ordinal
open Stratification.Finite (Theory)
variable (o₀ : Offering) (a : Startable) (s : Repeatable)
include o₀ a s

theorem charged {b : Nat} (p : 0 < b) : joint 2 b q ↔ Provable Theory (PR.WF q) :=
  ⟨fun r => (allAt o₀ a s).mp r.project.1,
   fun r => (UniverseLevels.Mixed.oneBudget ((allAt o₀ a s).mpr r)).relax (Nat.le_refl 2) p⟩

theorem levelTwo : Stratification.FiniteBounds.size 2 = o Theory := by
  have h : limited 2 = fun q => Provable Theory (PR.WF q) :=
    funext fun _ => propext (allAt o₀ a s)
  unfold Stratification.FiniteBounds.size
  rw [h]
  rfl

theorem constantAfter {b : Nat} (p : 0 < b) :
    measured (joint 2 b) = o Theory := by
  have h : joint 2 b = fun q => Provable Theory (PR.WF q) :=
    funext fun _ => propext (charged o₀ a s p)
  rw [h]
  rfl

end

section
/-! Allow arbitrary height when no level is effective. A single primitive recursive
linear order witnesses the gain from one effective level. -/
open IIR SetLogic SetLogic.Ordinal Stratification.FiniteBounds
open Stratification.Finite (Theory)
variable (o₀ : Offering) (a : Startable) (s : Repeatable)

theorem toFinite (z : Provable (Thin.theory 0) (PR.WF q)) : Provable Theory (PR.WF q) :=
  MahloDomains.Tails.zeroProof.mp ((steps 0 q).2.2.1 ((steps 0 q).2.1 z))

def exampleCode := UniverseLevels.separator 0

theorem allowed : L Theory exampleCode :=
  ⟨(UniverseLevels.accepted 0).1,toFinite (UniverseLevels.accepted 0).2⟩

theorem denied : ¬budget 0 exampleCode := by
  intro k
  obtain ⟨f,h,g⟩ := Increment.includes (UniverseLevels.pureUniform 0) exampleCode
    ⟨allowed.1,UniverseLevels.pack (UniverseLevels.sameCode k)⟩
  exact (Stratification.Finite.reliable _ allowed).induction 0
    (C:=fun x => PR.holds exampleCode (f x) x → False)
    (fun x z l => z _ l (g _ _ l)) (Increment.top (UniverseLevels.uniform 0) _ (h 0))

include o₀ a s

theorem oneCharge : joint 2 1 exampleCode ∧ ¬budget 0 exampleCode :=
  ⟨(charged o₀ a s (by decide : 0 < 1)).mpr allowed.2,denied⟩

theorem strictly : measured (budget 0) < measured (joint 2 1) := by
  rw [constantAfter o₀ a s (by decide : 0 < 1)]
  exact lt_of_le (UniverseLevels.improves 0) (Increment.relation (fun _ => toFinite))

end

section
/-! Allowing arbitrary annotations on ordinary universes preserves the program
equivalence in this case. -/
open IIR SetLogic SetLogic.Ordinal Stratification.FiniteBounds UniverseLevels.Mixed
open Stratification.Finite (Theory)
variable (o₀ : Offering) (a : Startable) (s : Repeatable)
include o₀ a s

theorem cost (h b : Nat) : joint h b exampleCode ↔ 2 ≤ h ∧ 1 ≤ b := by
  constructor
  · intro r
    refine ⟨UniverseLevels.minimum r.project.1,?_⟩
    cases b with
    | zero => exact (denied r.project.2).elim
    | succ b => exact Nat.succ_le_succ (Nat.zero_le b)
  · exact fun t => (oneCharge o₀ a s).1.relax t.1 t.2

theorem ordinaryOpen {b : Nat} (t : 0 < b) :
    boundedIIR 2 b q ↔ Provable Theory (PR.WF q) := by
  constructor
  · intro r
    have z := freeBase (k:=0) r
    rw [atFull t] at z
    exact MahloDomains.Tails.zeroProof.mp z
  · exact fun r => allowExtra ((charged o₀ a s t).mpr r)

theorem compress {b : Nat} (t : 0 < b) (r : boundedIIR 2 b q) :
    joint 2 1 q :=
  (charged o₀ a s (by decide : 0 < 1)).mpr ((ordinaryOpen o₀ a s t).mp r)

end

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain.BaseCase

end

section
/-! The same proof of the two migrations works over every ledger carrying
the indicated charge. No index for the length of the tail is an object parameter. -/
set_option maxRecDepth 3600
set_option maxHeartbeats 640000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Script
open StableTest.Rise
open IIR.Beth
open Annotated.Layered.Mahlo.VTree
variable [Book] [Recipes] [WithTrees] [WithComputation] [Charged 0]

theorem inaugural : Startable := by
  intro p _ h o
  exact Ahead.migrate p h o fixedPure

theorem succeeding : Repeatable := by
  intro p _ h o
  exact Renew.migrate p h o ratesPure

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

set_option maxHeartbeats 780000
set_option maxRecDepth 3800
namespace UniverseLevels.ExactHeight
open IIR SetLogic SetLogic.Ordinal Stratification.FiniteBounds
open Stratification.Finite (Theory)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Nova.Upper
open Annotated.Layered.Tableau (offerAll)
open scoped Annotated.Layered.Nova.Paid
attribute [local instance] BaseCase.account BaseCase.payment
variable {q : PR 2} {b : Nat}

section
/-! One effective small data level. Both judgments are for the very
same binary primitive recursive program, with no linearity premise. -/
theorem two : limited 2 q ↔ Provable Theory (PR.WF q) :=
  BaseCase.allAt offerAll inaugural succeeding

theorem one : joint 2 1 q ↔ Provable Theory (PR.WF q) :=
  BaseCase.charged offerAll inaugural succeeding (by decide)

theorem positive (h : 0 < b) : joint 2 b q ↔ Provable Theory (PR.WF q) :=
  BaseCase.charged offerAll inaugural succeeding h

theorem ordinalTwo : Stratification.FiniteBounds.size 2 = o Theory :=
  BaseCase.levelTwo offerAll inaugural succeeding

end

section
/-! The witness rules out deriving the same accessibility judgment
without active data, regardless of the number of ordinary universes. -/
theorem zeroSeparate : measured (budget 0) < measured (joint 2 1) :=
  BaseCase.strictly offerAll inaugural succeeding

theorem price (h b : Nat) :
    joint h b (UniverseLevels.separator 0) ↔ 2 ≤ h ∧ 1 ≤ b :=
  BaseCase.cost offerAll inaugural succeeding h b

theorem chargedNeeded : joint 2 1 (UniverseLevels.separator 0) ∧ ¬ budget 0 (UniverseLevels.separator 0) :=
  BaseCase.oneCharge offerAll inaugural succeeding

theorem openLevels (h : 0 < b) :
    Mixed.boundedIIR 2 b q ↔ Provable Theory (PR.WF q) :=
  BaseCase.ordinaryOpen offerAll inaugural succeeding h

theorem shrink (h : 0 < b) (t : Mixed.boundedIIR 2 b q) : joint 2 1 q :=
  BaseCase.compress offerAll inaugural succeeding h t

end

end UniverseLevels.ExactHeight
