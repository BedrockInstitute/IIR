module

public import IIR.Height.NecessaryCosts

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000
set_option maxHeartbeats 620000
namespace GeneralIIR.Measure
open Stratification.FiniteBounds GeneralIIR.LevelSemantics IIR
variable {d : Display} {g : Cell} {h : Nat}

section
/-! At minimum height every derivation tree for the term uses all smaller universe
indices and every possible effective level. -/
open UniverseLevels (separator)
open Annotated.Layered.StableTest.HeightTransfer (axes)
variable {k : Nat} {t : GeneralIIR.Term} {p : Goal (separator k) t}

theorem literal (a : height p ≤ k+2) (i : Nat) :
    i ∈ levels p ↔ i < k+2 := by
  apply Iff.intro ((heightIff Builder.faithful _ p).mp a i)
  intro r
  by_cases e : i ≤ k
  · exact occ (compulsory a e)
  obtain ⟨v,s,f⟩ := request p (compulsory a (Nat.le_refl k))
  have y := (heightIff Builder.faithful _ p).mp a v s
  have g : i = v := by omega
  exact g.symm ▸ s

theorem unavoidable (k : Nat) :
    (∃ t, ∃ p : Goal (separator k) t, height p ≤ k+2) ∧
    ∀ {t} (p : Goal (separator k) t), height p ≤ k+2 →
      height p = k+2 ∧ (∀ i, i ∈ levels p ↔ i < k+2) ∧ (∀ i, Uses p i ↔ i ≤ k) := by
  constructor
  · have u := (axes k (k+2) 0).1.mpr (Nat.le_refl _)
    obtain ⟨t,p,v⟩ := (forTerms (Nat.le_add_left 2 k)).mp u
    exact ⟨t,p,(heightIff Builder.faithful _ _).mpr v⟩
  · intro t p a
    have r := pay p (compulsory a (Nat.le_refl k))
    refine ⟨Nat.le_antisymm a r,literal a,fun i => ⟨fun v => ?_,compulsory a⟩⟩
    have := pay p v
    omega

end

section
/-! Each occurrence of the goal contains the fixed natural number signature. No closed
term at this goal has height less than two. -/
def contains (s : IIR.Symbol) : Term → Prop
  | .const u => s = u
  | .pi a b | .app _ _ a b => contains s a ∨ contains s b
  | .lam _ _ t | .sub _ _ t _ => contains s t
  | .q | .U _ => False

def includes (s : IIR.Symbol) : Cell → Prop
  | .term _ t u a => contains s t ∨ contains s u ∨ contains s a
  | _ => False

theorem support (s : Symbol) (p : Tree d g) : includes s g → .inl s ∈ heads p := by
  induction p <;>
    simp_all only [includes,contains,heads,List.mem_append,List.mem_singleton,Sum.inl.injEq,
      Cell.ok,Cell.map,Cell.has,Cell.ty,applyLast,pull,inst,Display.localType] <;>
    grind only

theorem inGoal (q : SetLogic.PR 2) : contains (.cases 1) (Annotated.AccAll q) :=
  Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))

theorem floor {q : SetLogic.PR 2} {t : Term} (p : Goal q t) : 2 ≤ height p := by
  have t := support (.cases 1) p (Or.inr (Or.inr (inGoal q)))
  have b := seenHead (h:=height p) p Builder.faithful (Nat.le_max_left ..) t
  change 1 + 2 ≤ max (annotation p) (top (heads p)) + 1 at b
  exact Nat.le_of_succ_le_succ b

end

section
/-! The height bound and the joint bound can both be tested on one term derivation for
the same program, using the two universe rules and a list of effective levels. -/
variable {q : SetLogic.PR 2} {b : Nat}

theorem minimum (v : limited h q) : 2 ≤ h := by
  obtain ⟨A,e,t,_,u⟩ := v
  have r : ∃ m, ∃ p : Plot (.term [] m m A.code), height p ≤ h := ⟨_,t.formed,u⟩
  rw [e] at r
  obtain ⟨_,p,w⟩ := r
  exact Nat.le_trans (floor p) w

theorem heightOnTerm (h : Nat) (q : SetLogic.PR 2) :
    limited h q ↔ ∃ t, ∃ p : Goal q t, ∀ i ∈ levels p, i < h := by
  constructor
  · exact fun u => (forTerms (minimum u)).mp u
  · rintro u
    obtain ⟨t,p,v⟩ := u
    exact (forTerms (Nat.le_trans (floor p)
      ((heightIff Builder.faithful h p).mpr v))).mpr ⟨t,p,v⟩

theorem sameBudget (h b : Nat) (q : SetLogic.PR 2) :
    joint h b q ↔ ∃ t, ∃ p : Goal q t, (∀ i ∈ levels p, i < h) ∧
      ∃ L : List Nat, L.length ≤ b ∧ ∀ i, Uses p i → i ∈ L := by
  constructor
  · exact fun u => (forBoth (minimum u.project.1)).mp u
  · rintro ⟨t,p,v,w⟩
    exact (forBoth (Nat.le_trans (floor p)
      ((heightIff Builder.faithful h p).mpr v))).mpr ⟨t,p,v,w⟩

theorem sameTheory (k : Nat) (q : SetLogic.PR 2) :
    (∃ t, ∃ p : Goal q t, ∀ i ∈ levels p, i < k+2) ↔
      SetLogic.Provable (MahloDomains.Tails.Theory k) (SetLogic.PR.WF q) :=
  (heightOnTerm _ _).symm.trans (Annotated.Layered.StableTest.HeightTransfer.precise _ _)

end

end GeneralIIR.Measure

end

section
/-! A single request at an ordinary level consists of the current test and its
parameters. No extra level carrying all names of the world is needed. -/
set_option maxRecDepth 2900
set_option maxHeartbeats 550000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Script
open IIR.Beth
open SetLogic (F Pure)
open StableTest.Rise (Current rates)
variable [Book] [Recipes] [WithTrees]

abbrev OrdinaryList := IIR.Thin.ax 1 :: rates

def Host (i : Nat) : Prop :=
  ∀ (u : Tower.World), u.height = i →
    ∀ {k : Nat} {B : F k}, SetLogic.Matrix B → ∀ e : u.args k, Tower.At u e B →
    ∃ p : ReflectionStep.Point, p.i = i ∧ (∃ a, TermAt p.base a p.F) ∧
      (p.endAt → u.endAt) ∧ Current (ReflectionStep.scene p) OrdinaryList ∧
      (∃ f : p.args k, (ReflectionStep.scene p).sees f B)

end Annotated.Layered.StableTest.HeightTransfer

end

/-! The fixed one-parameter reflection formula orders its conjuncts differently.
Recover them in the semantics before assembling the nested syntactic formula. -/
set_option maxRecDepth 3200
set_option maxHeartbeats 130000
namespace Annotated.Layered.StableTest.HeightTransfer
open SetLogic (F Matrix Basis)
open IIR.Beth IIR.Beth.Diagram
open StableTest.Rise
variable {M : Frame} {d : Diagram M} {w : M.World}

theorem permute (a : Basis) {v} (e : M.Env 2 v)
    (p : d.Holds e (IIR.RecursiveMahlo.localAsk a.table a.delta)) :
    d.Holds e a.localTotal := ⟨p.2.1,p.1,p.2.2⟩

theorem retest (a : Basis) (s : a.table = SetLogic.Seven.table)
    {v} {x : M.D v} {e : M.Env 1 v}
    (g : Common d a.delta e x) :
    d.Holds (SetLogic.cons x e) a.localTotal := by
  have t := Common.satisfies (k:=1) (ρ:=e) (d:=d) (z:=x) (A:=a.delta) g a.bounded
  exact permute a (SetLogic.cons x e) (Eq.mp
    (congrArg (fun L => d.Holds (SetLogic.cons x e)
      (IIR.RecursiveMahlo.localAsk (n:=1) L a.delta)) s.symm) t)

theorem narrow (a : Basis) (s : a.table = SetLogic.Seven.table) (h : Reflects d w) :
    Present d w a.rule := by
  intro v j p
  apply Diagram.imply
  intro t g r u e n
  refine h (M.comp j (M.comp g e)) a.delta a.bounded _
    (stronger (A:=a.total) e r) ?_
  intro a₀ i y q
  exact Frame.Truth.clash (P:=d.val a.localTotal) (n i y) (retest a s q)

end Annotated.Layered.StableTest.HeightTransfer
