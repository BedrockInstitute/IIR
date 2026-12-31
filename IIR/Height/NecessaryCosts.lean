module

public import IIR.Height.Corollaries

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000
set_option maxHeartbeats 620000
namespace GeneralIIR.Measure
open Stratification.FiniteBounds GeneralIIR.LevelSemantics IIR
variable {d : Display} {g : Cell} {h : Nat}

section
/-! All level parameters of constants and equations already occur in earlier
derivations of types or terms. -/
theorem extraction (m : Matches d) (p : Tree d g)
    (l : basis h p) : exposed g ≤ h :=
  ((telescope m h p)
    (Nat.le_trans (Nat.le_max_left ..) (boundBasis h p l).1)).2.1

theorem header (m : Matches d) (s : Symbol) (p : Tree d (.ty [] (d.type s) (d.level s)))
    (v : basis h p) : sizeOfHead (.inl s) ≤ h := by
  have x := extraction m p v
  simp only [exposed, m.declaration,Nat.max_self] at x
  have y := expose s
  change s.cut-2 ≤ h
  omega

theorem sides (m : Matches d) (r : Rule) (p : Tree d (.has [] (d.lhs r) (d.lawType r)))
    (q : Tree d (.has [] (d.rhs r) (d.lawType r))) (v : basis h p) (w : basis h q) :
    sizeOfHead (.inr r) ≤ h := by
  have x := extraction m p v
  have y := extraction m q w
  simp only [exposed, m.source,m.target,Nat.max_self] at x y
  have z := ruleBound r h x y
  change r.cut-2 ≤ h
  omega

end

section
/-! Inspect just the sites of universe introduction and substitution for a universe.
At constants, equations, Π and general substitution, recurse only into the premises. -/
def levels : {g : Cell} → Tree d g → List Nat
  | _, .empty => []
  | _, .univ i p | _, .univSub i p => i :: levels p
  | _, .contextSymm p | _, .arrowSymm p | _, .symm p | _, .terminal p | _, .unique p
  | _, .identity p | _, .leftId p | _, .rightId p | _, .weaken p | _, .last p
  | _, .snocId p | _, .substId p => levels p
  | _, .extend p q | _, .contextTrans p q | _, .arrowTrans p q | _, .trans p q
  | _, .changeBase p q | _, .convert p q | _, .pi p q | _, .constant _ p q =>
    levels p ++ levels q
  | _, .changeEnds p q t | _, .comp p q t | _, .assoc p q t | _, .snoc p q t
  | _, .first p q t | _, .second p q t | _, .piSub p q t | _, .lam p q t | _, .eta p q t
  | _, .constSub _ p q t | _, .compute _ p q t =>
    levels p ++ levels q ++ levels t
  | _, .snocComp p q t u | _, .subst p q t u | _, .substComp p q t u
  | _, .app p q t u | _, .beta p q t u | _, .lamSub p q t u =>
    levels p ++ levels q ++ levels t ++ levels u

def Below (h : Nat) (p : List Nat) := ∀ i ∈ p, i < h

theorem parts (x y : List Nat) : Below h (x ++ y) ↔ Below h x ∧ Below h y := by
  unfold Below
  simp only [List.mem_append]
  constructor
  · exact fun t => ⟨fun i a => t i (.inl a),fun i a => t i (.inr a)⟩
  · exact fun t i a => a.elim (t.1 i) (t.2 i)

theorem step (i : Nat) (x : List Nat) : Below h (i :: x) ↔ Below h x ∧ i+1 ≤ h :=
  ⟨fun t => ⟨fun j a => t j (.tail _ a),t i (.head _)⟩,fun t j a =>
    (List.mem_cons.mp a).elim (fun e => e.symm ▸ t.2) (t.1 j)⟩

theorem empty : Below h [] := by intro i a; contradiction

end

section
/-! Count the two rules introducing universes in all subderivations. This gives
exactly the height computed from all displayed annotations, for each derivation tree. -/
theorem read (m : Matches d) (h : Nat) (p : Tree d g) :
    Below h (levels p) ↔ basis h p := by
  induction p <;> simp_all only [levels,basis,parts,step,empty,and_assoc]
  case constant s p q _ _ =>
    exact ⟨fun t => ⟨t.1,t.2,header m s q t.2⟩,fun t => ⟨t.1,t.2.1⟩⟩
  case constSub s p q t _ _ _ =>
    exact ⟨fun u => ⟨u.1,u.2.1,u.2.2,header m s t u.2.2⟩,fun u => ⟨u.1,u.2.1,u.2.2.1⟩⟩
  case compute r p q t _ _ _ =>
    exact ⟨fun u => ⟨u.1,u.2.1,u.2.2,sides m r q t u.2.1 u.2.2⟩,
      fun u => ⟨u.1,u.2.1,u.2.2.1⟩⟩

theorem heightIff (m : Matches d) (h : Nat) (p : Tree d g) :
    height p ≤ h ↔ ∀ j ∈ levels p, j < h :=
  (boundedIff _ _).trans (read m _ _).symm

end

end GeneralIIR.Measure

end

section
set_option maxRecDepth 2900
set_option maxHeartbeats 540000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (Offering Repeatable Startable)
open Stratification.FiniteBounds (joint limited)
open SetLogic (PR Provable)
open MahloDomains.Tails (Theory tower)
variable {q : PR 2} {k b : Nat}

section
/-! For each standard natural number use the two transfers to build the finite table
and its relativizing domain. Each level from 0 through k is effective once. -/
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain

theorem firstRoom : First := by
  intro _ _ _ _ _ p _ u o c n B t e h
  exact Ahead.migrate p u o fixedPure c t e h

theorem anyRoom : Again := by
  intro _ _ _ _ _ p _ u o c n B t e h
  exact Renew.migrate p u o ratesPure c t e h

theorem ready (k : Nat) : Installed k := install firstRoom anyRoom k

theorem precise (k : Nat) (q : PR 2) :
    limited (k+2) q ↔ Provable (Theory k) (PR.WF q) :=
  levels firstRoom anyRoom k q

end

section
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds UniverseLevels.Mixed
open UniverseLevels (separator)
variable {h j : Nat}

section
/-! All three bounds above saturation give the same accessibility formula for the
original code. -/
theorem saturated (u : k < b) (q : PR 2) :
    (limited (k+2) q ↔ Provable (Theory k) (PR.WF q)) ∧
    (joint (k+2) b q ↔ Provable (Theory k) (PR.WF q)) ∧
    (boundedIIR (k+2) b q ↔ Provable (Theory k) (PR.WF q)) :=
  ⟨precise k q, jointAt (ready k) u, openTypes (ready k) u⟩

theorem coalesce (u : k < b) (r : boundedIIR (k+2) b q) :
    joint (k+2) (k+1) q := compress (ready k) u r

theorem sharpSize (u : k < b) :
    Stratification.FiniteBounds.size (k+2) = o (Theory k) ∧
    measured (joint (k+2) b) = o (Theory k) ∧
    measured (boundedIIR (k+2) b) = o (Theory k) :=
  ⟨measuredSize (ready k),measuredJoint (ready k) u,measuredOpen (ready k) u⟩

theorem exactThree (q : PR 2) : joint 3 2 q ↔ Provable (Theory 1) (PR.WF q) :=
  atThree (ready 1)

end

section
/-! The separating program requires height k+2 and k+1 effective levels. Here a single
derivation attains both minima. -/
theorem paid (k h b : Nat) :
    joint h b (separator k) ↔ k+2 ≤ h ∧ k+1 ≤ b := cost (ready k)

theorem axes (k h b : Nat) :
    (limited h (separator k) ↔ k+2 ≤ h) ∧
    (budget b (separator k) ↔ k+1 ≤ b) ∧
    (joint h b (separator k) ↔ limited h (separator k) ∧ budget b (separator k)) := by
  refine ⟨heightCost (ready k),boundedCost (ready k),?_⟩
  rw [heightCost (ready k), boundedCost (ready k), paid]

theorem threshold (k j b : Nat) :
    (joint (j+2) b (separator k) ↔ k < marks j b) ∧
    (boundedIIR (j+2) b (separator k) ↔ k < marks j b) ∧
    (Provable (theory j b) (PR.WF (separator k)) ↔ k < marks j b) := by
  refine ⟨?_,?_,detected k j b⟩
  · rw [paid, marks]
    omega
  · rw [openCost (ready k), marks]
    omega

theorem expensive (k : Nat) :
    Stratification.FiniteBounds.size (k+1) < Stratification.FiniteBounds.size (k+2) ∧
    measured (budget k) < measured (budget (k+1)) := ascending (ready k)

end

end

end Annotated.Layered.StableTest.HeightTransfer

end

set_option maxRecDepth 3000
set_option maxHeartbeats 620000
namespace GeneralIIR.Measure
open Stratification.FiniteBounds GeneralIIR.LevelSemantics IIR
variable {d : Display} {g : Cell} {h : Nat}

section
/-! The term derivation for the separating program must itself use the effective
levels. With room for only k+2 universes, even one fewer effective level fails. -/
open Annotated.Layered.StableTest.HeightTransfer (denied)
open UniverseLevels (separator)
variable {k j : Nat}

/-- Count data levels with full-width branching and output strictly higher.
Traverse all premises, including declaration checks and computation rules. -/
def Uses (p : Tree d g) (j : Nat) := ∃ x ∈ heads p, j ∈ dataLevels x

theorem pay (p : Plot g) (t : Uses p j) : j+2 ≤ height p := by
  obtain ⟨x,r,a⟩ := t
  exact Nat.le_trans (chargeLower a) (Nat.le_trans (billPoint r)
    ((inspect _ p (Nat.le_max_left ..)).1))

theorem request (p : Plot g) (t : Uses p j) : ∃ i ∈ levels p, j < i := by
  apply Classical.byContradiction
  intro q
  have a : height p ≤ j+1 := (heightIff Builder.faithful _ p).mpr (fun i e =>
    Nat.lt_succ_of_le (Nat.le_of_not_gt (fun u => q ⟨i,e,u⟩)))
  have := pay p t
  omega

abbrev Goal (q : SetLogic.PR 2) (t : GeneralIIR.Term) := Plot (.term [] t t (Annotated.AccAll q))
variable {t : GeneralIIR.Term} {p : Goal (separator k) t}

theorem compulsory (a : height p ≤ k+2) (e : j ≤ k) : Uses p j := by
  apply Classical.byContradiction
  intro bad
  apply denied k
  refine ⟨t,p,(List.range (k+1)).erase j,?_,?_⟩
  · rw [List.length_erase_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le e)), List.length_range]
    exact Nat.le_refl _
  · intro x u i f
    have v := pay p (j:=i) ⟨x,u,f⟩
    have n : i ≠ j := fun h => bad ⟨x,u,h ▸ f⟩
    exact (List.mem_erase_of_ne n).mpr (List.mem_range.mpr (by omega))

end

section
/-! Trace each effective level back to an explicit universe parameter of the
declaration or computation rule. -/
def mentions (i : Nat) : IIR.Expr → Prop
  | .U j => i = j
  | .const s => i ∈ dataLevels (.inl s)
  | .pi a b => mentions i a ∨ mentions i b
  | .lam t | .app t _ | .sub t _ => mentions i t
  | .q => False

variable {i : Nat}

theorem declaration (s : Symbol) (e : i ∈ dataLevels (.inl s)) : mentions i s.type := by
  cases s <;> simp only [dataLevels,List.not_mem_nil] at e <;> try contradiction
  case fam r =>
    have t := (whereActive.mp e).2.2
    rcases r with ⟨_|k,a,b⟩
    · exact Or.inr (Or.inr t)
    · exact Or.inr (Or.inr (Or.inr (Or.inr t)))
  case intro r =>
    rcases r with ⟨_|k,a,b⟩
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
  case out r =>
    rcases r with ⟨_|k,a,b⟩
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  case elim r l =>
    rcases r with ⟨_|k,a,b⟩
    · exact Or.inr (Or.inr (Or.inl (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl e)))))

theorem equation (r : Rule) (e : i ∈ dataLevels (.inr r)) :
    mentions i (Write.run r.law.lhs) := by
  cases r <;> simp only [dataLevels,List.not_mem_nil] at e <;> try contradiction
  all_goals cases ‹Levels›
  all_goals cases ‹Shape›
  all_goals exact e

end

section
/-! An earlier type or term premise already witnesses the use of the level in the
declaration and in either computation rule. -/
def need (i : Nat) : Cell → Prop
  | .term _ t u _ => mentions i t.erase ∨ mentions i u.erase
  | _ => False

theorem prior (m : Matches d) (i : Nat) (p : Tree d g) :
    need i g → i ∈ levels p := by
  induction p <;>
    simp_all only [need,levels,List.mem_append,List.mem_cons,Cell.ok,Cell.map,Cell.has,Cell.ty,
      applyLast,pull,GeneralIIR.Term.erase,mentions,m.declaration,m.source,m.target] <;>
    try grind only [declaration]

theorem priorHead (m : Matches d) (i : Nat) (p : Tree d g) :
    i ∈ (heads p).flatMap dataLevels → i ∈ levels p := by
  induction p <;>
    simp_all only [levels,heads,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_append,List.mem_cons,List.not_mem_nil] <;> try grind only
  case constant s p q _ _ =>
    have u := prior m i q
    simp only [need,Cell.ty,m.declaration] at u
    grind only [declaration]
  case constSub s p q t _ _ _ =>
    have u := prior m i t
    simp only [need,Cell.ty,m.declaration] at u
    grind only [declaration]
  case compute r p q t _ _ _ =>
    have u := prior m i q
    simp only [need,Cell.has,m.source] at u
    grind only [equation]

end

section
/-! Formation of the goal for the same code has a separate derivation of height at
most two with no effective levels. -/
variable {q : SetLogic.PR 2} {b : Nat}

theorem occ {p : Plot g} {i : Nat} (u : Uses p i) : i ∈ levels p :=
  priorHead Builder.faithful i p (List.mem_flatMap.mpr u)

theorem forTerms (a : 2 ≤ h) :
    limited h q ↔ ∃ t, ∃ p : Goal q t, ∀ i ∈ levels p, i < h := by
  constructor
  · rintro ⟨A,e,t,_,v⟩
    have z : ∃ m, ∃ p : Plot (.term [] m m A.code), ∀ i ∈ levels p, i < h :=
      ⟨_,t.formed,(heightIff Builder.faithful _ _).mp v⟩
    rw [e] at z
    exact z
  · rintro ⟨t,p,u⟩
    obtain ⟨w,b,_⟩ := Annotated.Layered.formFree q
    exact ⟨⟨_,w⟩,rfl,⟨t,p⟩,Nat.le_trans b a,(heightIff Builder.faithful _ _).mpr u⟩

theorem forBoth (a : 2 ≤ h) :
    joint h b q ↔ ∃ t, ∃ p : Goal q t, (∀ i ∈ levels p, i < h) ∧
      ∃ L : List Nat, L.length ≤ b ∧ ∀ i, Uses p i → i ∈ L := by
  constructor
  · rintro ⟨A,e,t,_,v,L,r,w⟩
    have z : ∃ m, ∃ p : Plot (.term [] m m A.code), (∀ i ∈ levels p, i < h) ∧
        ∃ l : List Nat, l.length ≤ b ∧ ∀ i, Uses p i → i ∈ l := by
      refine ⟨_,t.formed,(heightIff Builder.faithful _ _).mp v,L,r,?_⟩
      rintro i ⟨x,u,s⟩
      exact w.right x u i s
    rw [e] at z
    exact z
  · rintro ⟨t,p,u,L,r,z⟩
    obtain ⟨w,b,c⟩ := Annotated.Layered.formFree q
    refine ⟨⟨_,w⟩,rfl,⟨t,p⟩,Nat.le_trans b a,(heightIff Builder.faithful _ _).mpr u,L,r,?_⟩
    intro x v i l
    rcases List.mem_append.mp v with v|v
    · exact False.elim (c x v i l)
    · exact z i ⟨x,v,l⟩

end

end GeneralIIR.Measure
