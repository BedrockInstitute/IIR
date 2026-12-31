module

public import IIR.Direct.Equations
public import IIR.Judgments.Contradiction

@[expose] public section

set_option autoImplicit false

/-! The graph of every subprogram, followed by direct extraction of a closed term without classical choice. -/

/-! Actual columns for the specified program and all its subprograms.
The finite vector of witnesses is constructed by structural induction. -/
namespace Annotated.Layered.NamesModel
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open Annotated.Layered.Script Annotated.Layered.Script.Arithmetic.Path
open Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Endpoint (Go End Index Args writeAt shift here link moveAt)
open SetLogic (PR F cons ball bex eqv)
open SetLogic.PR.Arith (Unordered PairOf Tuple up₂)
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation] {w v u : Endpoint.Place} {q : PR 2}
  {j k : Nat}
open SetLogic (Ren)
open SetLogic.PR.Arith (v₁ push first rest count counts Table Def Defs roots takeHead takeTail)

def Placed (q : PR 2) (w : Endpoint.Place) (p : PR j) : Prop :=
  ∃ V : Fin (count p+1) → Element w, ∀ {n} (ρ : Args names n w) (u : Fin n) (r : Table p n),
    ρ u = omega w → (∀ i, ρ (r i) = V i) →
      ρ (r 0) = graph p w ∧ HoldsAt q w ρ (Def p u r)

theorem putMany (gs : Fin k → PR j) (ih : ∀ i, Placed q w (gs i)) :
    ∃ W : Fin (counts gs) → Element w,
    ∀ {n} (ρ : Args names n w) (u : Fin n) (r : Ren (counts gs) n),
      ρ u = omega w → (∀ i, ρ (r i) = W i) →
      FamilyAt ρ (roots gs r) gs ∧ HoldsAt q w ρ (Defs gs u r) := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro n ρ u r _ _
    exact ⟨fun i => Fin.elim0 i, equality.mpr (refl q _)⟩
  | succ k rec =>
    obtain ⟨V, start⟩ := ih 0
    obtain ⟨W, end₀⟩ := rec (fun i => gs i.succ) (fun i => ih i.succ)
    refine ⟨push V W, ?_⟩
    intro n ρ u r o h
    obtain ⟨x,a⟩ := start ρ u (PR.Arith.first (count (gs 0)+1) r) o (takeHead h)
    obtain ⟨y,b⟩ := end₀ ρ u (rest (count (gs 0)+1) r) o (takeTail h)
    refine ⟨?_,a,b⟩
    intro i
    cases i using Fin.cases with
    | zero => exact x
    | succ i => exact y i

theorem putProgram (q : PR 2) (w : Endpoint.Place) (p : PR j) : Placed q w p := by
  induction p with
  | @null j =>
    refine ⟨fun _ => graph .null (j := j) w, ?_⟩
    intro n ρ u r o h
    exact ⟨h 0, totalFunction .null o (h 0), nullLaw j o (h 0), equality.mpr (refl q _)⟩
  | next =>
    refine ⟨fun _ => graph .next w, ?_⟩
    intro n ρ u r o h
    exact ⟨h 0, totalFunction .next o (h 0), nextLaw o (h 0), equality.mpr (refl q _)⟩
  | var i =>
    refine ⟨fun _ => graph (.var i) w, ?_⟩
    intro n ρ u r o h
    exact ⟨h 0, totalFunction (.var i) o (h 0), varLaw i o (h 0), equality.mpr (refl q _)⟩
  | comp p gs hp hg =>
    obtain ⟨V, head⟩ := hp
    obtain ⟨W, tail⟩ := putMany gs hg
    refine ⟨cons (graph (.comp p gs) w) (push V W), ?_⟩
    intro n ρ u r o h
    let s : Ren (count (.comp p gs)) n := fun i => r i.succ
    have t : ∀ i, ρ (s i) = push V W i := fun i => h i.succ
    obtain ⟨x,a⟩ := head ρ u (PR.Arith.first (count p+1) s) o (takeHead t)
    obtain ⟨y,b⟩ := tail ρ u (rest (count p+1) s) o (takeTail t)
    exact ⟨h 0, totalFunction (.comp p gs) o (h 0),
      compose (d := r 0) (f := r v₁) p y o (h 0) x, a,b⟩
  | prec z g hz hg =>
    obtain ⟨V, head⟩ := hz
    obtain ⟨W, tail⟩ := hg
    refine ⟨cons (graph (.prec z g) w) (push V W), ?_⟩
    intro n ρ u r o h
    let s : Ren (count (.prec z g)) n := fun i => r i.succ
    have t : ∀ i, ρ (s i) = push V W i := fun i => h i.succ
    obtain ⟨x,a⟩ := head ρ u (PR.Arith.first (count z+1) s) o (takeHead t)
    obtain ⟨y,b⟩ := tail ρ u (rest (count z+1) s) o (takeTail t)
    exact ⟨h 0, totalFunction (.prec z g) o (h 0),
      recursive (d := r 0) (f := r v₁) (b := rest (count z+1) s 0) z g o (h 0) x y, a,b⟩

theorem witness (q : PR 2) : Direct.Witness q := by
  let w := Endpoint.start
  obtain ⟨V,p⟩ := putProgram q w q
  let ρ := cons (omega w) V
  have t := p ρ 0 Fin.succ rfl (fun _ => rfl)
  exact ⟨ρ,rfl,t.1,natSet (q := q) (w := w) (e := ρ) (d := 0) rfl,t.2⟩

end Annotated.Layered.NamesModel

namespace Annotated.Layered.Direct
open IIR.RecursiveMahlo (external)
open SetLogic
variable {q : PR 2}

/-- A single finite proof suffices to choose all syntactic bounds.
In particular this proof does not invoke model completeness, a graph
replacement theorem, or the characterization of bounded derivability. -/
theorem lower (p : Provable external (PR.WF q)) : Annotated.Wrap.Intrinsic q :=
  lowerWith (fun {_ _ _ _ _ _ _ _} => NamesModel.witness q) p

theorem toIIR (p : Provable external (PR.WF q)) : IIR.Proves q :=
  Annotated.Wrap.forget q ((Annotated.Wrap.intrinsicSurface q).mp (lower p))

attribute [local instance] Annotated.Model.book Annotated.Model.trees

theorem lowerCon (h : ¬IIR.Mahlo.Direct.Crashes) : Consistent external := by
  intro f
  have p : Provable external (PR.WF .null) := .sub (by simp) f
  exact h (Annotated.Boolean.eraseClash
    (Annotated.Boolean.criterion.mpr ((Annotated.Wrap.translate _).mp (lower p))))

end Annotated.Layered.Direct
