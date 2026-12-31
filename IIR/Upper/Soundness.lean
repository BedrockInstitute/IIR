module

public import IIR.Upper.JudgmentalLaws

@[expose] public section

set_option autoImplicit false

/-! For each derivation, construct the finite part of the interpretation it needs in
every model of the fixed theory. External well-foundedness of the model is
unnecessary. -/
namespace IIR

open SetLogic SetLogic.PR Table Numeric Ordinary
variable {D : Type} {M : Model D} {w d : D} {n : Nat} {g : Goal}

theorem hasInterpretation (f : Frame M w) (a : Heights.Nested M (n+1) d) :
    ∃ T, ∃ s : Series (machine f) (rules (machine f)) (n+1) T,
      (Ordinary.target s (exactMachine f)).Laws n := by
  obtain ⟨T,s⟩ := makeLayers f a
  exact ⟨T,s,Carrier.laws s⟩

end IIR

/-! Pass each object accessibility proof to the rank graph of the same primitive
recursive relation. The graph covers all numbers internal to the model. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Counting Write Table
variable {T G : Predicate (Digits M w)} {n d₀ : Nat}
variable {e x y z i j : Digits M w} {f : Frame M w}
variable (s : Series (machine f) (rules (machine f)) n T)

include s

theorem represented (q : PR 2) (v : Basic (actual f) G)
    (u : Settled (f.arithmetic.rel q) G) (p : Num f i x)
    (a : (Ordinary.target s (exactMachine f)).has
      ((Ordinary.target s (exactMachine f)).eval (Descent.target q)
        ((machine f).pair (machine f).zero x)) (some z) (some z)) : G i := by
  obtain ⟨c,k,l⟩ := a
  let e := (machine f).pair (machine f).zero x
  let t := origin (machine f) 1 e q
  have g : Ordinary.Eval (machine f) 1 e (atPoint q (bound 0)) = some c := k
  have j : c = t.type (machine f) x :=
    Option.some.inj (g.symm.trans
      (eval_point (exactMachine f) q (Ordinary.eval_bound _ _ _)))
  obtain rfl := j
  have a₀ : Q (machine f) T (t.type (machine f) x) z z := lifted.mp l
  rw [readCarrier s (s.checks.clean a₀)] at a₀
  exact cover s q v u p a₀

theorem reading (l : Heights.Domain M d) (q : PR 2) :
    Nonempty (Descent.Reading f (Ordinary.target s (exactMachine f)) q) := by
  have e := l.kp f.kp f.ext
  obtain ⟨h,_⟩ := holdsDigits f l.1.trans e
  obtain ⟨p,v,u⟩ := available f q l.1.trans h e
  let num := fun x => Classical.choose (num_total f x)
  have n : ∀ x, Num f x (num x) := fun x => Classical.choose_spec (num_total f x)
  exact ⟨p.reading num (fun x => has_numeral s (n x))
    (fun x _ => represented s q v u (n x))⟩

end
end Access

end IIR

/-! Preservation of well-foundedness at the same code and a strict upper bound for
standard IIR. The statement uses the deeply embedded rules, the specified primitive
recursive code and the given accessibility formula. -/
namespace IIR

open SetLogic SetLogic.PR Ordinal

theorem realization : Descent.Build := by
  intro n
  refine ⟨n+1,?_⟩
  intro D M w d f l
  obtain ⟨T,s,a⟩ := hasInterpretation f l
  exact ⟨_,a,Access.reading s l.1⟩

theorem sameCode {q : PR 2} (h : Proves q) :
    Provable Heights.theory (PR.WF q) ∧ Provable (S₀ Origin.original) (PR.WF q) :=
  Descent.same realization h

theorem strictUpper :
    ordinal < o (S₀ Origin.original) ∧ ordinal < o T :=
  Descent.strict realization

end IIR

/-! Fix an external number of levels for each accessibility derivation. Transfer at
the same code needs no prior table covering every internal numerical length. -/
namespace IIR

open SetLogic SetLogic.PR Ordinal

theorem towerBound :
    ordinal ≤ FiniteTarget.ceiling ∧
    FiniteTarget.ceiling < o Heights.theory ∧
    o Heights.theory < o (S₀ Origin.original) ∧
    o (S₀ Origin.original) < o T :=
  FiniteTarget.comparison realization

end IIR
