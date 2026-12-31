module

public import IIR.Arithmetization.Recoding

@[expose] public section

set_option autoImplicit false

/-! Compare the outputs of the two variable rules and the six bounded formula rules in
the program. -/
namespace SetLogic.World
open Seven.Graph Seven.Recode Seven.Trace81 Truth Horn
variable {D : Type} {M : Model D} {h : D} (w : World M h)
noncomputable section
include w

theorem keeps_variable : ∀ c ∈ Rules.numbers, w.keeps c := by
  simp only [Rules.numbers,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨w.keeps_bypass _ (by decide),w.keeps_bypass _ (by decide),?_,?_⟩
  · intro σ _
    let v : Fin 1 → D := σ
    exact (w.assign_var (n := w.next (v 0)) (i := w.zero)).mpr (w.slot_zero _)
  · intro σ g
    let v : Fin 2 → D := σ
    have u := (w.assign_var (n := v 0) (i := v 1)).mp (g _ (.head _))
    exact (w.assign_var (n := w.next (v 0)) (i := w.next (v 1))).mpr (w.slot_next u)

theorem keeps_formula : ∀ c ∈ Rules.boundedRules, w.keeps c := by
  simp only [Rules.boundedRules,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro σ g
    let v : Fin 3 → D := σ
    have l := (w.assign_var (n := v 0) (i := v 1)).mp (g _ (.head _))
    have r := (w.assign_var (n := v 0) (i := v 2)).mp (g _ (.tail _ (.head _)))
    exact w.assign_bound.mpr (w.matched_mem l r)
  · intro σ g
    let v : Fin 3 → D := σ
    have l := (w.assign_var (n := v 0) (i := v 1)).mp (g _ (.head _))
    have r := (w.assign_var (n := v 0) (i := v 2)).mp (g _ (.tail _ (.head _)))
    exact w.assign_bound.mpr (w.matched_nmem l r)
  · intro σ g
    let v : Fin 7 → D := σ
    have l := (w.assign_bound (n := v 0) (a := v 1) (p := v 3) (q := v 4)).mp (g _ (.head _))
    have r := (w.assign_bound (n := v 0) (a := v 2) (p := v 5) (q := v 6)).mp
      (g _ (.tail _ (.head _)))
    exact w.assign_bound.mpr (w.matched_and l r)
  · intro σ g
    let v : Fin 7 → D := σ
    have l := (w.assign_bound (n := v 0) (a := v 1) (p := v 3) (q := v 4)).mp (g _ (.head _))
    have r := (w.assign_bound (n := v 0) (a := v 2) (p := v 5) (q := v 6)).mp
      (g _ (.tail _ (.head _)))
    exact w.assign_bound.mpr (w.matched_or l r)
  · intro σ g
    let v : Fin 5 → D := σ
    have l := (w.assign_var (n := v 0) (i := v 1)).mp (g _ (.head _))
    have r := (w.assign_bound (n := w.next (v 0)) (a := v 2) (p := v 3) (q := v 4)).mp
      (g _ (.tail _ (.head _)))
    exact w.assign_bound.mpr (w.matched_ball l r)
  · intro σ g
    let v : Fin 5 → D := σ
    have l := (w.assign_var (n := v 0) (i := v 1)).mp (g _ (.head _))
    have r := (w.assign_bound (n := w.next (v 0)) (a := v 2) (p := v 3) (q := v 4)).mp
      (g _ (.tail _ (.head _)))
    exact w.assign_bound.mpr (w.matched_bex l r)

end
end SetLogic.World

/-! Check every row in either program that produces positive and negative codes for a
bounded formula. Even if R is externally ill founded, KP in the ambient domain can
induct on the membership markers carried by the rows. -/
namespace SetLogic.World
open Seven.Graph Seven.Recode Seven.Trace81 Truth Horn
variable {D : Type} {M : Model D} {h : D} (w : World M h)
noncomputable section
include w

theorem keeps_other {L : Program} (ok : L.all bypass = true) :
    ∀ c ∈ L, w.keeps c :=
  fun c hc => w.keeps_bypass c (List.all_eq_true.mp ok c hc)

theorem keeps_common : ∀ c ∈ Rules.common, w.keeps c := by
  simp only [Rules.common,List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w.keeps_variable,?_⟩,?_⟩,w.keeps_formula⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  all_goals apply w.keeps_other; decide

theorem keeps_small (b : Basis) : ∀ c ∈ Rules.small b, w.keeps c := by
  rw [Rules.small,List.forall_mem_append]
  exact ⟨w.keeps_common,w.keeps_other rfl⟩

theorem keeps_big : ∀ c ∈ Rules.big, w.keeps c := by
  simp only [Rules.big,List.forall_mem_append]
  refine ⟨⟨⟨w.keeps_common,?_⟩,?_⟩,?_⟩
  all_goals apply w.keeps_other; decide

theorem check_program {P : Program} {A R : D} (yes : ∀ c ∈ P, w.keeps c)
    (v : Rel.verify M.mem A R P) : ∀ l r, M.mem r R →
      ∀ z, ordered M.mem r z l → assigns M.mem h z :=
  rows ((kp_rules M).mpr w.base) (internal w.ext h) (w.keeps_respects yes) v

theorem matched_at {P : Program} {A R l r n a p q : D} (yes : ∀ c ∈ P, w.keeps c)
    (v : Rel.verify M.mem A R P) (hr : M.mem r R)
    (pr : ordered M.mem r (w.tag 4 n (w.pair a (w.pair p q))) l) :
    Matched M.mem h n a p q :=
  w.assign_bound.mp (w.check_program yes v l r hr _ pr)

end
end SetLogic.World

/-! Extract the prescribed pair of codes from the program's verification matrix. Row
lengths and variable codes may be nonstandard. This establishes the extra
interpretation of bounded formula rows. Preservation of whole derivations is proved
separately. -/
namespace SetLogic.World
open Seven.Graph Seven.Recode Seven.Trace81 Truth Horn
variable {D : Type} {M : Model D} {h : D} (w : World M h)
noncomputable section
include w

variable {A R r n i a p q l : D} {P : Program}

theorem record_matches (side : P = Rules.small Seven.basis ∨ P = Rules.big)
    (v : Sat M (cons A (cons R Fin.elim0)) (Form.verify 0 1 P).form)
    (hr : M.mem r R) (pr : ordered M.mem r (w.tag 4 n (w.pair a (w.pair p q))) l) :
    Matched M.mem h n a p q := by
  have yes : ∀ c ∈ P, w.keeps c := by
    rcases side with rfl | rfl
    · exact w.keeps_small _
    · exact w.keeps_big
  exact w.matched_at yes ((holds_verify M (cons A (cons R Fin.elim0)) 0 1 P).mp v) hr pr

end
end SetLogic.World

/-! Separate the object-theoretic conclusion from reliability in the surrounding
metatheory. The final instance uses the theory given by the original axiom leaves and
verification matrix. -/
namespace SetLogic.HC
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

noncomputable section

open Ordinal Horn Horn.Rules
variable (b : Basis)

theorem universal_well : WellFounded (PR.holds Uniform.universal) :=
  reliable _ Uniform.admitted_line

theorem strict_gap : o (S₀ b) < o T := Uniform.strict_of_reliable reliable b

theorem small_reliable : Reliable (S₀ b) := (Uniform.strict universal_well b).1

end
end SetLogic.HC

/-! The result about proof codes asserts existence of a standard natural number. It
cannot replace the internal provability predicate of the object theory. -/
namespace SetLogic

variable {n : Nat} {Ax Bx : AxSet}

theorem Deriv.replace (f : ∀ ⦃C⦄, Ax C → Provable Bx C)
    {Γ : Seq n} (h : Deriv Ax Γ) : Deriv Bx Γ := by
  induction h with
  | init A => exact .init A
  | @ax n C a =>
    have p : Deriv Bx [C] := f a
    exact p.rename (Fin.elim0 : Ren 0 n)
  | sub e _ ih => exact .sub e ih
  | cut A _ _ ih jh => exact .cut A ih jh
  | and _ _ ih jh => exact .and ih jh
  | or _ ih => exact .or ih
  | all _ ih => exact .all ih
  | ex A x _ ih => exact .ex A x ih
  | fresh _ ih => exact .fresh ih

theorem ax_theorem {C : F 0} (a : Ax C) : Provable Ax C := by
  have t := Deriv.ax (n := 0) a
  have eq : (Fin.elim0 : Ren 0 0) = id := funext (fun i => Fin.elim0 i)
  simpa [Provable, embed, eq] using t

theorem translate (b : Basis) {Γ : Seq n} (p : Deriv (S₀ b) Γ) : Deriv T Γ := by
  refine p.replace ?_
  intro C a
  cases a with
  | base h => exact ax_theorem (.base h)
  | extra => exact b.prove_extra

end SetLogic
