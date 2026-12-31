module

public import IIR.Verification.Quantifiers

@[expose] public section

set_option autoImplicit false

/-! Organise the row semantics by the tags of the original facts. The program still
verifies syntactic judgements with no additional semantic condition. -/
namespace SetLogic
namespace Truth
open Seven.Graph Seven.Recode Formula
variable {n : Nat}

def Verdict {D : Type} (m : D → D → Prop) (h t v : D) : Prop :=
  (numeral m 1 t → ∃ n i, ordered m v n i ∧ VarSem m h n i) ∧
  (numeral m 4 t → ∃ n z, ordered m v n z ∧ ∃ a c, ordered m z a c ∧ BoundSem m h n a) ∧
  (numeral m 5 t → ∃ a b, ordered m v a b ∧ Dual m h a b) ∧
  (numeral m 6 t → ∃ r z, ordered m v r z ∧ ∃ i j, ordered m z i j ∧ Move m h r i j) ∧
  (numeral m 7 t → ∃ r z, ordered m v r z ∧ ∃ a b, ordered m z a b ∧ Rename m h r a b) ∧
  (numeral m 8 t → ∃ n z, ordered m v n z ∧ ∃ a b, ordered m z a b ∧ Close m h n a b) ∧
  (numeral m 9 t → ∃ g f, ordered m v g f ∧ Lifted m h g f) ∧
  (numeral m 10 t → ∃ a g, ordered m v a g ∧ Present m h a g) ∧
  (numeral m 11 t → ∃ g f, ordered m v g f ∧ SubsetSeq m h g f) ∧
  (numeral m 13 t → Valid m h v) ∧
  (numeral m 14 t → Valid m h v) ∧
  (numeral m 15 t → ∃ n g, ordered m v n g ∧ HoldsSeq m h g)

def Invariant {D : Type} (m : D → D → Prop) (h x : D) : Prop :=
  ∃ t v, ordered m x t v ∧ Verdict m h t v

def dVerdict : Defines .unbounded (n := 3)
    (fun _ M ρ => Verdict M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Verdict
  repeat' first | (apply Defines.weaken; apply onNumeral) | apply onVarSem | apply onBoundSem | apply onDual | apply onMove | apply onRename | apply onClose | apply onLifted | apply onPresent | apply onSubsetSeq | apply onValid | apply onHoldsSeq | pair_step

def onVerdict {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => Verdict M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => Verdict M.mem) dVerdict a0 a1 a2

def dInvariant : Defines .unbounded (n := 2)
    (fun _ M ρ => Invariant M.mem (ρ 0) (ρ 1)) := by
  unfold Invariant
  repeat' first | apply onVerdict | pair_step

def onInvariant {x0 x1 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) :
    Defines .unbounded (n := n) (fun D M ρ => Invariant M.mem (x0 D M ρ) (x1 D M ρ)) :=
  at2 (P := fun _ M => Invariant M.mem) dInvariant a0 a1

end Truth
end SetLogic

/-! Projections for the tags of the fact table and the actual formula used for
internal induction. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

omit checking in
theorem invariant_formula : Horn.Defines M (Invariant M.mem h) := by
  let a := dInvariant.place (cons (1 : Fin 2) (cons 0 Fin.elim0))
  exact ⟨1,cons h Fin.elim0,a.form,a.valid.isPure,fun x =>
    a.spec M w.ext (cons x (cons h Fin.elim0))⟩

theorem q_fact {k : Nat} {v : D} :
    Invariant M.mem h (w.fact k v) ↔ Verdict M.mem h (w.num k) v := by
  unfold Invariant fact
  constructor
  · rintro ⟨i,z,p,f⟩
    obtain ⟨rfl,rfl⟩ := w.unpair.mp p
    exact f
  · exact fun f => ⟨_,_,w.paired _ _,f⟩

theorem payload {x y : D} {P : D → D → Prop} :
    (∃ a b, ordered M.mem (w.pair x y) a b ∧ P a b) ↔ P x y := by
  constructor
  · rintro ⟨a,b,t,e⟩
    obtain ⟨rfl,rfl⟩ := w.unpair.mp t
    exact e
  · exact fun p => ⟨x,y,w.paired x y,p⟩

theorem q_nat {z : D} :
    Invariant M.mem h (w.fact 0 z) := by
  rw [w.q_fact]
  simp [Verdict, w.numeral_iff, w.num_inj]

theorem q_var {n i : D} :
    Invariant M.mem h (w.fact 1 (w.pair n i)) ↔ VarSem M.mem h n i := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_form {z : D} :
    Invariant M.mem h (w.fact 2 z) := by
  rw [w.q_fact]
  simp [Verdict, w.numeral_iff, w.num_inj]

theorem q_pure {z : D} :
    Invariant M.mem h (w.fact 3 z) := by
  rw [w.q_fact]
  simp [Verdict, w.numeral_iff, w.num_inj]

theorem q_bound {n a c : D} :
    Invariant M.mem h (w.fact 4 (w.pair n (w.pair a c))) ↔ BoundSem M.mem h n a := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_dual {a b : D} :
    Invariant M.mem h (w.fact 5 (w.pair a b)) ↔ Dual M.mem h a b := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_move {r i j : D} :
    Invariant M.mem h (w.fact 6 (w.pair r (w.pair i j))) ↔ Move M.mem h r i j := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_rename {r a b : D} :
    Invariant M.mem h (w.fact 7 (w.pair r (w.pair a b))) ↔ Rename M.mem h r a b := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_close {n a b : D} :
    Invariant M.mem h (w.fact 8 (w.pair n (w.pair a b))) ↔ Close M.mem h n a b := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_lift {g f : D} :
    Invariant M.mem h (w.fact 9 (w.pair g f)) ↔ Lifted M.mem h g f := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_present {a g : D} :
    Invariant M.mem h (w.fact 10 (w.pair a g)) ↔ Present M.mem h a g := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_sub {g f : D} :
    Invariant M.mem h (w.fact 11 (w.pair g f)) ↔ SubsetSeq M.mem h g f := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

theorem q_many {z : D} :
    Invariant M.mem h (w.fact 12 z) := by
  rw [w.q_fact]
  simp [Verdict, w.numeral_iff, w.num_inj]

theorem q_base {a : D} :
    Invariant M.mem h (w.fact 13 a) ↔ Valid M.mem h a := by
  rw [w.q_fact]
  simp [Verdict, w.numeral_iff, w.num_inj]

theorem q_ax {a : D} :
    Invariant M.mem h (w.fact 14 a) ↔ Valid M.mem h a := by
  rw [w.q_fact]
  simp [Verdict, w.numeral_iff, w.num_inj]

theorem q_seq {n g : D} :
    Invariant M.mem h (w.fact 15 (w.pair n g)) ↔ HoldsSeq M.mem h g := by
  rw [w.q_fact]
  simp only [Verdict, w.payload]
  simp [w.numeral_iff, w.num_inj]

end World
end SetLogic

/-! Verify the commands of the original program individually. Check variables and
bounded formulas while retaining the actual operands p and q. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

open Horn Horn.Rules

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

def Stable (c : Clause) : Prop :=
  ∀ v : Fin c.arity → D, (∀ p ∈ c.args, Invariant M.mem h (w.put v p)) →
    Invariant M.mem h (w.put v c.out)

theorem numbers_ok {c : Clause} (h : c ∈ numbers) : w.Stable c := by
  simp only [numbers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · intro v _
    exact w.q_nat
  · intro v _
    exact w.q_nat
  · intro v _
    exact w.q_var.mpr (w.var_zero _)
  · intro v t
    exact w.q_var.mpr (w.var_next (w.q_var.mp (t _ (.head _))))

theorem formulaRules_ok {c : Clause} (h : c ∈ formulaRules) : w.Stable c := by
  simp only [formulaRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro v _
    exact w.q_form
  · intro v _
    exact w.q_form
  · intro v _
    exact w.q_form
  · intro v _
    exact w.q_form
  · intro v _
    exact w.q_form
  · intro v _
    exact w.q_form
  · intro v _
    exact w.q_form
  · intro v _
    exact w.q_form

theorem pureRules_ok {c : Clause} (h : c ∈ pureRules) : w.Stable c := by
  simp only [pureRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro v _
    exact w.q_pure
  · intro v _
    exact w.q_pure
  · intro v _
    exact w.q_pure
  · intro v _
    exact w.q_pure
  · intro v _
    exact w.q_pure
  · intro v _
    exact w.q_pure

theorem boundedRules_ok {c : Clause} (h : c ∈ boundedRules) : w.Stable c := by
  simp only [boundedRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro v t
    exact w.q_bound.mpr (w.bound_mem (w.q_var.mp (t _ (.head _))) (w.q_var.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_bound.mpr (w.bound_nmem (w.q_var.mp (t _ (.head _))) (w.q_var.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_bound.mpr (w.bound_and (w.q_bound.mp (t _ (.head _))) (w.q_bound.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_bound.mpr (w.bound_or (w.q_bound.mp (t _ (.head _))) (w.q_bound.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_bound.mpr (w.bound_ball (w.q_var.mp (t _ (.head _))) (w.q_bound.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_bound.mpr (w.bound_bex (w.q_var.mp (t _ (.head _))) (w.q_bound.mp (t _ (.tail _ (.head _)))))

end World
end SetLogic

/-! Verify the original operations on duals, variables, renamings and sequents. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

open Horn Horn.Rules

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem dualRules_ok {c : Clause} (h : c ∈ dualRules) : w.Stable c := by
  simp only [dualRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro v _
    exact w.q_dual.mpr (w.dual_mem _ _)
  · intro v _
    exact w.q_dual.mpr (w.dual_nmem _ _)
  · intro v _
    exact w.q_dual.mpr (w.dual_ad _)
  · intro v _
    exact w.q_dual.mpr (w.dual_nad _)
  · intro v t
    exact w.q_dual.mpr (w.dual_both (w.q_dual.mp (t _ (.head _))) (w.q_dual.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_dual.mpr (w.dual_either (w.q_dual.mp (t _ (.head _))) (w.q_dual.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_dual.mpr (w.dual_all (w.q_dual.mp (t _ (.head _))))
  · intro v t
    exact w.q_dual.mpr (w.dual_ex (w.q_dual.mp (t _ (.head _))))

theorem moveRules_ok {c : Clause} (h : c ∈ moveRules) : w.Stable c := by
  simp only [moveRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro v _
    exact w.q_move.mpr (w.move_var _)
  · intro v _
    exact w.q_move.mpr (w.move_var₂ _)
  · intro v _
    exact w.q_move.mpr (w.move_head _)
  · intro v _
    exact w.q_move.mpr (w.move_tail _ _)
  · intro v _
    exact w.q_move.mpr (w.move_bound _)
  · intro v t
    exact w.q_move.mpr (w.move_step (w.q_move.mp (t _ (.head _))))

theorem renameRules_ok {c : Clause} (h : c ∈ renameRules) : w.Stable c := by
  simp only [renameRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro v t
    exact w.q_rename.mpr (w.rename_mem (w.q_move.mp (t _ (.head _))) (w.q_move.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_rename.mpr (w.rename_nmem (w.q_move.mp (t _ (.head _))) (w.q_move.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_rename.mpr (w.rename_ad (w.q_move.mp (t _ (.head _))))
  · intro v t
    exact w.q_rename.mpr (w.rename_nad (w.q_move.mp (t _ (.head _))))
  · intro v t
    exact w.q_rename.mpr (w.rename_both (w.q_rename.mp (t _ (.head _))) (w.q_rename.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_rename.mpr (w.rename_either (w.q_rename.mp (t _ (.head _))) (w.q_rename.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_rename.mpr (w.rename_all (w.q_rename.mp (t _ (.head _))))
  · intro v t
    exact w.q_rename.mpr (w.rename_ex (w.q_rename.mp (t _ (.head _))))

theorem lists_ok {c : Clause} (h : c ∈ lists) : w.Stable c := by
  simp only [lists, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro v _
    exact w.q_close.mpr (w.close_zero _)
  · intro v t
    exact w.q_close.mpr (w.close_succ (w.q_close.mp (t _ (.head _))))
  · intro v _
    exact w.q_lift.mpr (w.lifted_empty)
  · intro v t
    exact w.q_lift.mpr (w.lifted_cons (w.q_rename.mp (t _ (.head _))) (w.q_lift.mp (t _ (.tail _ (.head _)))))
  · intro v _
    exact w.q_present.mpr (w.first_head _ _)
  · intro v t
    exact w.q_present.mpr (w.other_head _ (w.q_present.mp (t _ (.head _))))
  · intro v _
    exact w.q_sub.mpr (w.no_items _)
  · intro v t
    exact w.q_sub.mpr (w.more_items (w.q_present.mp (t _ (.head _))) (w.q_sub.mp (t _ (.tail _ (.head _)))))
  · intro v _
    exact w.q_many
  · intro v _
    exact w.q_many

end World
end SetLogic

/-! Verify the seven original axiom families, nine inference rules and the S₀ axiom
with its fixed parameter. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

open Horn Horn.Rules

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem logic_ok {c : Clause} (h : c ∈ logic) : w.Stable c := by
  simp only [logic, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro v t
    exact w.q_seq.mpr (w.valid_init (w.q_dual.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_seq.mpr (w.valid_ax (w.q_ax.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_seq.mpr (valid_sub (w.q_sub.mp (t _ (.tail _ (.head _)))) (w.q_seq.mp (t _ (.tail _ (.tail _ (.head _))))))
  · intro v t
    exact w.q_seq.mpr (w.valid_cut (w.q_dual.mp (t _ (.tail _ (.head _)))) (w.q_seq.mp (t _ (.tail _ (.tail _ (.head _))))) (w.q_seq.mp (t _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · intro v t
    exact w.q_seq.mpr (w.valid_both (w.q_seq.mp (t _ (.tail _ (.head _)))) (w.q_seq.mp (t _ (.tail _ (.tail _ (.head _))))))
  · intro v t
    exact w.q_seq.mpr (w.valid_either (w.q_seq.mp (t _ (.tail _ (.head _)))))
  · intro v t
    exact w.q_seq.mpr (w.valid_all (w.q_lift.mp (t _ (.tail _ (.head _)))) (w.q_seq.mp (t _ (.tail _ (.tail _ (.head _))))))
  · intro v t
    exact w.q_seq.mpr (w.valid_ex (w.q_rename.mp (t _ (.tail _ (.tail _ (.head _))))) (w.q_seq.mp (t _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · intro v t
    exact w.q_seq.mpr (w.valid_fresh (w.q_lift.mp (t _ (.tail _ (.head _)))) (w.q_seq.mp (t _ (.tail _ (.tail _ (.head _))))))

theorem basic_ok_of (ind : w.SignedInduction) {c : Clause} (h : c ∈ basic) : w.Stable c := by
  simp only [basic, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro v _
    change Invariant M.mem _ (w.fact 13 (w.put v (Raw.form SetLogic.ext)))
    rw [w.put_form]
    exact w.q_base.mpr w.valid_ext
  · intro v _
    change Invariant M.mem _ (w.fact 13 (w.put v (Raw.form SetLogic.pair)))
    rw [w.put_form]
    exact w.q_base.mpr w.valid_pair
  · intro v _
    change Invariant M.mem _ (w.fact 13 (w.put v (Raw.form SetLogic.unionAx)))
    rw [w.put_form]
    exact w.q_base.mpr w.valid_union
  · intro v _
    change Invariant M.mem _ (w.fact 13 (w.put v (Raw.form SetLogic.infAx)))
    rw [w.put_form]
    exact w.q_base.mpr w.valid_inf
  · intro v t
    exact w.q_base.mpr (w.valid_found_of ind (w.q_rename.mp (t _ (.tail _ (.head _)))) (w.q_dual.mp (t _ (.tail _ (.tail _ (.head _))))) (w.q_close.mp (t _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · intro v t
    exact w.q_base.mpr (w.valid_sep (w.q_bound.mp (t _ (.head _))) (w.q_rename.mp (t _ (.tail _ (.head _)))) (w.q_dual.mp (t _ (.tail _ (.tail _ (.head _))))) (w.q_close.mp (t _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · intro v t
    exact w.q_base.mpr (w.valid_col (w.q_bound.mp (t _ (.head _))) (w.q_rename.mp (t _ (.tail _ (.head _)))) (w.q_dual.mp (t _ (.tail _ (.tail _ (.head _))))) (w.q_rename.mp (t _ (.tail _ (.tail _ (.tail _ (.head _)))))) (w.q_close.mp (t _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem bridge_base : w.Stable fromBase := by
  intro v t
  exact w.q_ax.mpr (w.q_base.mp (t _ (.head _)))

theorem fixed_ok {b : Basis} (extra : Within M h b.extra) : w.Stable (fixed b) := by
  intro v _
  change Invariant M.mem _ (w.fact 14 (w.put v (Raw.form b.extra)))
  rw [w.put_form]
  exact w.q_ax.mpr (w.valid_extra extra)

end World
end SetLogic

/-! Induct inside the domain along membership between row heights. The table, heights,
substitutions and codes in the certificate are arbitrary. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

open Horn Horn.Rules

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem common_ok_of (ind : w.SignedInduction) {c : Clause} (p : c ∈ common) : w.Stable c := by
  simp only [common, List.mem_append, List.mem_singleton] at p
  rcases p with (((((((((a|a)|a)|a)|a)|a)|a)|a)|a)|a)|rfl
  · exact w.numbers_ok a
  · exact w.formulaRules_ok a
  · exact w.pureRules_ok a
  · exact w.boundedRules_ok a
  · exact w.dualRules_ok a
  · exact w.moveRules_ok a
  · exact w.renameRules_ok a
  · exact w.lists_ok a
  · exact w.basic_ok_of ind a
  · exact w.logic_ok a
  · exact w.bridge_base

theorem small_ok_of (ind : w.SignedInduction) {b : Basis} (extra : Within M h b.extra) {c : Clause}
    (p : c ∈ Rules.small b) : w.Stable c := by
  simp only [Rules.small, List.mem_append, List.mem_singleton] at p
  rcases p with a | rfl
  · exact w.common_ok_of ind a
  · exact w.fixed_ok extra

theorem respects_of (ind : w.SignedInduction) {b : Basis} (extra : Within M h b.extra) (A : D) :
    Respects M.mem A (Rules.small b) (Invariant M.mem h) := by
  intro c hc v _ x _ t p
  rw [w.fits_eq t]
  apply w.small_ok_of ind extra hc
  intro r hr
  obtain ⟨y,_,f,u⟩ := p r hr
  rwa [← w.fits_eq f]

end World

/-! Ambient KP also justifies induction on the possibly nonstandard
heights of the verifier. A bounded host uses arithmetic induction
on a separate numerical proof certificate instead. -/
namespace World
variable (w : World M h)
include w

theorem basic_ok {c : Clause} (p : c ∈ basic) : w.Stable c :=
  w.basic_ok_of w.signed p

theorem common_ok {c : Clause} (p : c ∈ common) : w.Stable c :=
  w.common_ok_of w.signed p

theorem small_ok {b : Basis} (extra : Within M h b.extra) {c : Clause}
    (p : c ∈ Rules.small b) : w.Stable c :=
  w.small_ok_of w.signed extra p

theorem respects {b : Basis} (extra : Within M h b.extra) (A : D) :
    Respects M.mem A (Rules.small b) (Invariant M.mem h) :=
  w.respects_of w.signed extra A

theorem each_row {b : Basis} (extra : Within M h b.extra) {A R : D}
    (ok : Rel.verify M.mem A R (Rules.small b)) :
    ∀ k r, M.mem r R → ∀ x, ordered M.mem r x k → Invariant M.mem h x :=
  Horn.rows ((kp_rules M).mpr w.base) w.invariant_formula (w.respects extra A) ok

end World
end SetLogic
