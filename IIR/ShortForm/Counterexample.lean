module

public import IIR.Rules.ClosedTargets
public import IIR.ShortForm.Syntax

@[expose] public section

set_option autoImplicit false

/-!
# A non-unique lifting in a fixed fibre

No constants or special equations are needed. The two displays have
different hidden universe parameters, and are *judgementally* equal.
This is a test for how transitivity is implemented.
-/
namespace GeneralIIR.Example

def identity (i : Nat) : Term := .lam (.U i) (.U i) .q
def domain (i : Nat) : Term := .pi (.U i) (.U i)
def liftAt (i : Nat) : Term :=
  .app (domain i) (.U 1) (.lam (domain i) (.U 1) (.U 0)) (identity i)

theorem same (i j : Nat) : (liftAt i).erase = (liftAt j).erase := rfl

theorem distinct {i j : Nat} (h : i ≠ j) : liftAt i ≠ liftAt j := by
  intro e
  cases e
  exact h rfl

variable {d : Display}

def idTyped (i : Nat) : Tree d (.has [] (identity i) (domain i)) :=
  let a : Tree d (.ty [] (.U i) (i+1)) := .univ i .empty
  let c := Tree.extend .empty a
  .lam a (.univ i c) ((Tree.last a).convert (.univSub i (.weaken a)))

def collapses (i : Nat) : Tree d (.term [] (liftAt i) (.U 0) (.U 1)) :=
  let a : Tree d (.ty [] (.U i) (i+1)) := .univ i .empty
  let b := Tree.pi a (.univ i (.extend .empty a))
  let c := Tree.extend .empty b
  let x := idTyped (d := d) i
  let main := Tree.beta b (.univ 1 c) (.univ 0 c) x
  let inst := Tree.argument b x
  (main.convert (.univSub 1 inst)).trans (.univSub 0 inst)

def coherent (i j : Nat) : Tree d (.term [] (liftAt i) (liftAt j) (.U 1)) :=
  (collapses i).trans (collapses j).symm

end GeneralIIR.Example

/-! Why the quotient uses typed paths, not equality after erasure. One example admits coherence in a single fibre, while a second pair has provably different quotient codomains. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit
open GeneralIIR.Compact.Pair

theorem coherentLifts (d : Display) {i j : Nat} (neq : i ≠ j) :
    Example.liftAt i ≠ Example.liftAt j ∧
    (Example.liftAt i).erase = (Example.liftAt j).erase ∧
    ∃ u : Value (uni (empty d) 1),
      Name₃ u (Example.liftAt i) ∧ Name₃ u (Example.liftAt j) :=
  ⟨Example.distinct neq,Example.same i j,
    (values (emptyName d) (uniName (empty d) 1)).mp ⟨Example.coherent i j⟩⟩

theorem unalike : ¬ Nonempty (Tree fixed (.context (GeneralIIR.Compact.Pair.target .q) (GeneralIIR.Compact.Pair.target one))) := by
  rintro ⟨h⟩
  obtain ⟨A⟩ := formed .null
  obtain ⟨t,u⟩ := collapse h A
  exact both.2 ((hasTerm (emptyName fixed) (testName .null)).mpr ⟨t,⟨u⟩⟩)

theorem fork :
    ∃ s t : Arr, s.erase = t.erase ∧
      ∃ u v : MapAt (empty fixed), ReadsMap u s ∧ ReadsMap v t ∧ u.1 ≠ v.1 := by
  obtain ⟨Γ,p,_⟩ := contexts.mp ⟨(leftTyped fixed).toCtx⟩
  obtain ⟨Δ,q,_⟩ := contexts.mp ⟨(rightTyped fixed).toCtx⟩
  obtain ⟨a,h,_⟩ := (arrows (emptyName fixed) p).mp ⟨leftTyped fixed⟩
  obtain ⟨b,k,_⟩ := (arrows (emptyName fixed) q).mp ⟨rightTyped fixed⟩
  refine ⟨left,right,erased,⟨Γ,a⟩,⟨Δ,b⟩,h,k,?_⟩
  intro e
  change Γ = Δ at e
  cases e
  exact unalike (compare p q)

theorem noUniqueTarget {R : IIR.Sub → Ctx fixed → Prop}
    (all : ∀ {s} {u : MapAt (empty fixed)}, ReadsMap u s → R s.erase u.1)
    (functional : ∀ {σ X Y}, R σ X → R σ Y → X = Y) : False := by
  obtain ⟨s,t,h,u,v,p,q,e⟩ := fork
  have m := all p
  rw [h] at m
  exact e (functional m (all q))

end Audit

end GeneralIIR.CwF
