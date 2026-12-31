module

public import IIR.Ordinary.Existence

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
open Annotated.Layered Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree

/-- The same ordinary-domain construction applies both at a positive
index and at zero with room to eliminate the small tree into level one. -/
theorem ordinaryHost [Book] [Canopy.Recipes] [Canopy.WithTrees] [WithComputation]
    [Deep 1] (i : Nat) [Deep i] : Host i := by
  letI : Annotated.Layered.Zero.Up i := Annotated.Layered.Zero.room i
  obtain ⟨c,g⟩ := Bounded.reify (Increment.valid (C:=SetLogic.ext) (IIR.Thin.pureAx 0))
  exact ReflectionStep.needDomain (ReflectionStep.Admit.deliver g (Inner.houseFor c g))

/-- A noninitial layer obtains the universal coverage sentence using
only small-output operations at that layer. -/
theorem ordinaryLevels : EachHost := by
  intro book recs trees comp _ i d p
  letI : Deep 1 := ⟨by have := d.height; omega⟩
  exact ordinaryHost i

/-- At each actual ordinary index, either the index is already positive
or the height supplies the extra room. The interval may be empty. -/
theorem ordinarySpaces (k b : Nat) (room : 0 < b ∨ 0 < k) : Spaces k b := by
  letI := ledger k b
  letI : BottomRoom := BottomRoom.ledgerRoom room
  letI : Nova.Vacuum := BottomRoom.vacuum
  letI : Nova.WithVacuum := BottomRoom.valid
  refine ⟨Nova.Upper.topRecipes,Nova.Upper.available,?_⟩
  intro i start stop
  letI : Deep i := ⟨Nat.add_le_add_right stop 2⟩
  letI : Deep 1 := ⟨show 1 + 2 ≤ k + 2 by omega⟩
  exact @ordinaryHost _ Nova.Upper.topRecipes Nova.Upper.available _ _ i _

end

section
/-- Exact joint calibration, with no tower or model supplied as a hypothesis. -/
theorem same (k : Nat) (p : 0 < b) (q : PR 2) :
    joint (k+2) b q ↔ Provable (theory k b) (PR.WF q) :=
  positive ordinaryLevels p k q

theorem mixed (k : Nat) (p : 0 < b) (q : PR 2) :
    (front (k+2) (marks k b) q ↔ Provable (theory k b) (PR.WF q)) ∧
    (boundedIIR (k+2) b q ↔ Provable (theory k b) (PR.WF q)) :=
  let a := allFour p (roomFor ordinaryLevels k p) q
  ⟨a.1,a.2.2⟩

theorem budgetOnly (p : 0 < b) (q : PR 2) :
    budget b q ↔ Provable (External b) (PR.WF q) := by
  rw [singleHeight,unbounded]
  exact exists_congr fun _ => same _ p _

theorem jointValue (k : Nat) (p : 0 < b) :
    measured (joint (k+2) b) = o (theory k b) :=
  (materialize p (roomFor ordinaryLevels k p)).2.1

theorem budgetValue (p : 0 < b) : measured (budget b) = o (External b) :=
  congrArg measured (funext (fun q => propext (budgetOnly p q)))

end

section
open GeneralIIR.Measure

theorem onDerivation (k : Nat) (p : 0 < b) (q : PR 2) :
    (∃ t, ∃ d : Goal q t, (∀ i ∈ levels d, i < k+2) ∧
      ∃ L : List Nat, L.length ≤ b ∧ ∀ i, Uses d i → i ∈ L) ↔
      Provable (theory k b) (PR.WF q) :=
  (sameBudget _ _ _).symm.trans (same _ p q)

theorem strict (k j : Nat) (p : 0 < b) (r : 0 < c) :
    measured (joint (k+2) b) < measured (joint (j+2) c) ↔ earlier k b j c := by
  rw [jointValue k p,jointValue j r,lex]

theorem accepts (k : Nat) (p : 0 < b) (h c : Nat) :
    joint h c (key k b) ↔ 2 ≤ h ∧ reaches k b (h-2) c := by
  refine ⟨noEarlier,?_⟩
  rintro ⟨t,u⟩
  have l : 0 < c := by unfold reaches marks at u; omega
  have y := (same (h-2) l _).mpr ((keyTest ..).mpr u)
  rwa [Nat.sub_add_cancel t] at y

theorem compares (k : Nat) (p : 0 < b) (j c : Nat) :
    (∀ q, joint (k+2) b q → joint (j+2) c q) ↔ reaches k b j c := by
  constructor
  · intro h
    have t := (same _ p _).mpr ((keyTest ..).mpr (reflexive k b))
    exact (noEarlier (h _ t)).2
  intro h q f
  have l : 0 < c := by unfold reaches marks at h; omega
  exact climbs h f l (roomFor ordinaryLevels j l)

end

section
/-- Among derivations using as few distinct active data levels as
possible, choose one of minimum universe height. -/
structure Least (q : PR 2) (b h : Nat) : Prop where
  pays : joint h b q
  layers : ∀ c, budget c q → b ≤ c
  height : ∀ j, joint j b q → h ≤ j

private theorem leastOf (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  obtain ⟨n,v⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ k, k < n ∧ P k
    · obtain ⟨k,l,u⟩ := e
      exact ih k l u
    exact ⟨n,v,fun k u => Nat.le_of_not_gt fun t => e ⟨k,t,u⟩⟩

theorem hasLeast (h : Annotated.Wrap.Intrinsic q) : ∃ b s, Least q b s := by
  obtain ⟨b,p,l⟩ := leastOf (fun n => budget n q) ((Stratification.FiniteBounds.exact q).mp h)
  obtain ⟨k,u⟩ := Resources.forgetHeight.mp p
  obtain ⟨s,t,r⟩ := leastOf (fun n => joint n b q) ⟨_,u⟩
  exact ⟨b,s,t,l,r⟩

theorem exchange (t : budget b q) : joint (b+2) (b+1) q := by
  apply (same _ (Nat.succ_pos b) _).mpr
  exact higher (UniverseLevels.sameCode t) (by unfold marks; omega)

end

section
variable {s h : Nat}

theorem full (p : limited h q) : joint h (h-1) q := by
  have l := GeneralIIR.Measure.minimum p
  have a := (ExactHeight.saturated (h-2) (h-1) (by omega) q).trans
    (ExactHeight.same (h-2) q).symm
  rw [Nat.sub_add_cancel l] at a
  exact a.mpr p

theorem Least.limits (p : Least q b s) (x : limited h q) :
    2 ≤ h ∧ b+1 ≤ h := by
  have a := GeneralIIR.Measure.minimum x
  have v := p.layers _ (full x).project.2
  omega

/-- One additional active data level already realizes the least
possible height, and no larger active allowance can improve it. -/
theorem Least.region (p : Least q b s) (h c : Nat) :
    joint h c q ↔ b ≤ c ∧ (s ≤ h ∨ b < c ∧ b+2 ≤ h) := by
  constructor
  · intro v
    have a := p.layers _ v.project.2
    refine ⟨a,?_⟩
    by_cases z : b < c ∧ b+2 ≤ h
    · exact Or.inr z
    have j := (p.limits v.project.1).2
    rcases Nat.eq_or_lt_of_le a with rfl|l
    · exact Or.inl (p.height _ v)
    have g := full v.project.1
    exact Or.inl (p.height _ (g.relax (Nat.le_refl _) (by omega)))
  rintro ⟨u,v|⟨x,y⟩⟩
  · exact p.pays.relax v u
  · exact (exchange p.pays.project.2).relax y x

end

end UniverseLevels.Spectrum
