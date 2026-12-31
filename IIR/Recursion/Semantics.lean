module

public import IIR.Recursion.Computation

@[expose] public section

set_option autoImplicit false

/-! Read the two sublists already present in Def. For composition read the outer graph
first, then retrieve each inner graph at the start of its block. -/
namespace SetLogic.PR.Arith
variable {D : Type} {M : Model D} {w : D} {k l n : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)}
    {ρ : Fin n → D} {u : Fin n}

theorem read_roots (gs : Fin l → PR k)
    (ih : ∀ i G, Sat M ρ (Def (gs i) u G) → f.Displays (ρ (G 0)) (a.run (gs i)))
    (r : Ren (counts gs) n) (h : Sat M ρ (Defs gs u r)) :
    ∀ i, f.Displays (ρ (roots gs r i)) (a.run (gs i)) := by
  induction l with
  | zero => exact fun i => Fin.elim0 i
  | succ l rec =>
    intro i
    cases i using Fin.cases with
    | zero => exact ih 0 (first (count (gs 0)+1) r) h.1
    | succ i =>
      exact rec (fun j => gs j.succ) (fun j => ih j.succ) (rest (count (gs 0)+1) r) h.2 i

theorem decode (ha : f.Correct a) (hw : ρ u = w) (q : PR k) (G : Table q n) :
    Sat M ρ (Def q u G) ↔
      f.Displays (ρ (G 0)) (a.run q) ∧ Sat M ρ (Children q u (fun i => G i.succ)) := by
  induction q with
  | null =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    exact and_congr (null_spec ha hw _) Iff.rfl
  | next =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    exact and_congr (next_spec ha hw _) Iff.rfl
  | var i =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    exact and_congr (var_spec hw _ i) Iff.rfl
  | comp p gs hp hgs =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    apply and_congr_left
    intro kids
    let r : Ren (count (.comp p gs)) n := fun i => G i.succ
    let fr := first (count p+1) r
    let sr := rest (count p+1) r
    have outer := ((hp fr).mp kids.1).1
    have inner := read_roots gs (f := f) (a := a) (ρ := ρ) (u := u)
      (fun i R s => ((hgs i R).mp s).1) sr kids.2
    exact comp_spec hw (G 0) (fr 0) (roots gs sr) outer inner
  | prec z s hz hs =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    apply and_congr_left
    intro kids
    let r : Ren (count (.prec z s)) n := fun i => G i.succ
    let fr := first (count z+1) r
    let sr := rest (count z+1) r
    have base := ((hz fr).mp kids.1).1
    have step := ((hs sr).mp kids.2).1
    exact rec_spec ha hw (G 0) (fr 0) (sr 0) base step

end SetLogic.PR.Arith

/-! Combine the numerical graphs of the subprograms into the parameter list. The
syntactic operations first and rest verify its order. -/
namespace SetLogic.PR.Arith
variable {D : Type} {M : Model D} {w : D} {k l m n : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)}

def Fits (M : Model D) (w : D) (q : PR k) :=
  ∃ V : Fin (count q+1) → D, ∀ {n} (ρ : Fin n → D) (u : Fin n) (r : Table q n),
    ρ u = w → (∀ i, ρ (r i) = V i) → Sat M ρ (Def q u r)

theorem takeHead {ρ : Fin n → D} {r : Ren (m+k) n} {V : Fin k → D} {W : Fin m → D}
    (h : ∀ i, ρ (r i) = push V W i) : ∀ i, ρ (first k r i) = V i :=
  fun i => (h _).trans (push_front V W i)

theorem takeTail {ρ : Fin n → D} {r : Ren (m+k) n} {V : Fin k → D} {W : Fin m → D}
    (h : ∀ i, ρ (r i) = push V W i) : ∀ i, ρ (rest k r i) = W i :=
  fun i => (h _).trans (push_skip V W i)

theorem merge (gs : Fin l → PR k) (ih : ∀ i, Fits M w (gs i)) :
    ∃ W : Fin (counts gs) → D, ∀ {n} (ρ : Fin n → D) (u : Fin n) (r : Ren (counts gs) n),
      ρ u = w → (∀ i, ρ (r i) = W i) → Sat M ρ (Defs gs u r) := by
  induction l with
  | zero => exact ⟨Fin.elim0, fun ρ u _ _ _ => (satSame ρ u u).mpr (.refl ..)⟩
  | succ l rec =>
    obtain ⟨V, head⟩ := ih 0
    obtain ⟨W, tail⟩ := rec (fun i => gs i.succ) (fun i => ih i.succ)
    refine ⟨push V W, ?_⟩
    intro n ρ u r hw h
    exact ⟨head ρ u (first (count (gs 0)+1) r) hw (takeHead h),
      tail ρ u (rest (count (gs 0)+1) r) hw (takeTail h)⟩

theorem leaf (ha : f.Correct a) (q : PR k)
    (h : ∀ {n} (u : Fin n) (r : Ren (count q) n), Children q u r = eqv u u) : Fits M w q := by
  obtain ⟨g, d⟩ := ha.graphs q
  refine ⟨fun _ => g, ?_⟩
  intro n ρ u r hw h'
  rw [decode ha hw, h, h' 0]
  exact ⟨d, (satSame _ _ _).mpr (.refl ..)⟩

theorem assemble (ha : f.Correct a) (q : PR k) : Fits M w q := by
  induction q with
  | null | next | var _ =>
    exact leaf ha _ (fun _ _ => rfl)
  | comp p gs hp hgs =>
    obtain ⟨V, head⟩ := hp
    obtain ⟨W, tail⟩ := merge gs hgs
    obtain ⟨g, d⟩ := ha.graphs (.comp p gs)
    refine ⟨cons g (push V W), ?_⟩
    intro n ρ u r hw h
    refine (decode ha hw _ _).mpr ⟨by rw [h 0]; exact d, ?_⟩
    let s : Ren (count (.comp p gs)) n := fun i => r i.succ
    have t : ∀ i, ρ (s i) = push V W i := fun i => h i.succ
    exact ⟨head ρ u (first (count p+1) s) hw (takeHead t),
      tail ρ u (rest (count p+1) s) hw (takeTail t)⟩
  | prec z s hz hs =>
    obtain ⟨V, head⟩ := hz
    obtain ⟨W, tail⟩ := hs
    obtain ⟨g, d⟩ := ha.graphs (.prec z s)
    refine ⟨cons g (push V W), ?_⟩
    intro n ρ u r hw h
    refine (decode ha hw _ _).mpr ⟨by rw [h 0]; exact d, ?_⟩
    let v : Ren (count (.prec z s)) n := fun i => r i.succ
    have t : ∀ i, ρ (v i) = push V W i := fun i => h i.succ
    exact ⟨head ρ u (first (count z+1) v) hw (takeHead t),
      tail ρ u (rest (count z+1) v) hw (takeTail t)⟩

end SetLogic.PR.Arith

/-! Unpack progress, induction and search for a fixed number domain and a full
interpretation of program graphs. The induction quantifier ranges over elements of the
model. -/
namespace SetLogic.PR
def HasWitness {D : Type} {M : Model D} {w : D} (a : Algebra (Digits M w)) (q : PR 2) :=
  ∀ x, ∃ y, a.rel q x y

namespace Arith
variable {D : Type} {M : Model D} {w : D} {n : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)} (ha : f.Correct a)
    {q : PR 2} {ρ : Fin n → D} {u g : Fin n} (hw : ρ u = w) (hg : f.Displays (ρ g) (a.run q))
include ha hw hg

theorem satProgress (X : Fin n) :
    Sat M ρ (Progress u g X) ↔
      ∀ x : Digits M w, (∀ y : Digits M w, a.rel q y x → M.mem y.val (ρ X)) → M.mem x.val (ρ X) := by
  simp only [Progress, sat_ball, sat_imp, Sat, cons_zero, cons_succ, hw, allDigits f]
  refine forall_congr' (fun x => imp_congr ?_ Iff.rfl)
  refine forall_congr' (fun y => imp_congr ?_ Iff.rfl)
  exact (holdsAt f ha (ρ := cons y.val (cons x.val ρ))
      (g := up₂ g) (i := up₂ u) hw (x := 0) (y := v₁) (u := y) (v := x) rfl rfl).trans (hg _ _)

theorem satTI (X : Fin n) :
    Sat M ρ (TI u g X) ↔ Seven.Graph.sub M.mem (ρ X) w →
      (∀ x : Digits M w, (∀ y : Digits M w, a.rel q y x → M.mem y.val (ρ X)) → M.mem x.val (ρ X)) →
        ∀ x : Digits M w, M.mem x.val (ρ X) := by
  simp only [TI, sat_imp, satProgress ha hw hg, sat_ball, Sat, sat_subeq, cons_zero, cons_succ,
    hw, allDigits f, Seven.Graph.sub]

theorem satSetTI :
    Sat M ρ (SetTI u g) ↔ SetInduction M w (a.rel q) := by
  rw [SetTI, Sat, SetInduction]
  exact forall_congr' (fun X => satTI (ρ := cons X ρ) (u := u.succ) (g := g.succ) ha hw hg 0)

theorem satSearch :
    Sat M ρ (Search u g) ↔ HasWitness a q := by
  simp only [Search, sat_ball, sat_bex, cons_succ, hw, allDigits f, someDigits f]
  refine forall_congr' (fun x => exists_congr (fun y => ?_))
  exact (holdsAt f ha (ρ := cons y.val (cons x.val ρ))
      (g := up₂ g) (i := up₂ u) hw (x := v₁) (y := 0) (u := x) (v := y) rfl rfl).trans (hg _ _)
end Arith
end SetLogic.PR

/-! The number domain and the root graph in Good use indices 0 and 1. The forward
direction assembles the table directly. The converse requires graphs for every
primitive recursive program in the model on any NatSet. -/
namespace SetLogic.PR
open Arith
variable {D : Type} {M : Model D} {w : D} {k : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)}

theorem good_natural (e : Extensional M) {q : PR k} {ρ : Fin (count q + 2) → D}
    (h : Sat M ρ (Good q)) : Natural M (ρ 0) :=
  (satNatSet e _ _).mp h.1

theorem good_root {q : PR k} {ρ : Fin (count q + 2) → D}
    (ha : f.Correct a) (hw : ρ 0 = w) (h : Sat M ρ (Good q)) :
    f.Displays (ρ v₁) (a.run q) :=
  ((decode ha hw q Fin.succ).mp h.2).1

theorem good_realized (ha : f.Correct a) (q : PR k) :
    ∃ ρ : Fin (count q + 2) → D, ρ 0 = w ∧ Sat M ρ (Good q) := by
  obtain ⟨V, row⟩ := assemble ha q
  exact ⟨cons w V, rfl, (satNatSet f.ext _ _).mpr f.nat, row _ _ Fin.succ rfl (fun _ => rfl)⟩

theorem use_wf (ha : f.Correct a) {q : PR 2} (h : TrueIn M (WF q)) :
    SetInduction M w (a.rel q) := by
  obtain ⟨ρ, hw, good⟩ := good_realized ha q
  exact (satSetTI ha hw (good_root ha hw good)).mp
    ((sat_imp M ρ _ _).mp ((sat_close M _).mp h ρ) good)

theorem use_search (ha : f.Correct a) {q : PR 2} (h : TrueIn M («Π₂» q)) :
    HasWitness a q := by
  obtain ⟨ρ, hw, good⟩ := good_realized ha q
  exact (satSearch ha hw (good_root ha hw good)).mp
    ((sat_imp M ρ _ _).mp ((sat_close M _).mp h ρ) good)

theorem true_search (k : KPRules M) (e : Extensional M)
    (s : ∀ w, ∀ f : Frame M w, ∃ a, f.Correct a) (q : PR 2) :
    TrueIn M («Π₂» q) ↔
    ∀ w, ∀ f : Frame M w, ∀ a, f.Correct a → HasWitness a q := by
  refine ⟨fun h _ _ _ ha => use_search ha h, fun h => ?_⟩
  rw [«Π₂», sat_close]
  intro ρ
  rw [sat_imp]
  intro good
  let f : Frame M (ρ 0) := ⟨k, e, good_natural e good⟩
  obtain ⟨a, ha⟩ := s _ f
  exact (satSearch ha rfl (good_root ha rfl good)).mpr (h _ f a ha)

end SetLogic.PR

/-! Two admissible interpretations read the same valid list of graphs assembled in the
first interpretation. They agree on every internal input. -/
namespace SetLogic.PR
open Arith
variable {D : Type} {M : Model D} {w : D} {k : Nat}
    {f : Frame M w} {a b : Algebra (Digits M w)}

theorem Frame.Correct.runs_agree (ha : f.Correct a) (hb : f.Correct b)
    (q : PR k) (x : Fin k → Digits M w) : a.run q x = b.run q x := by
  obtain ⟨ρ, hw, good⟩ := good_realized ha q
  have e := (good_root hb hw good x (a.run q x)).mp ((good_root ha hw good x _).mpr rfl)
  exact e.symm

theorem Frame.Correct.rel_agrees (ha : f.Correct a) (hb : f.Correct b) (q : PR 2) :
    a.rel q = b.rel q := by
  have eq : a.zero = b.zero := Subtype.ext (equalZero f.ext ha.first hb.first)
  funext y x
  unfold Algebra.rel
  rw [ha.runs_agree hb, eq]

theorem wf_from_one_per_frame (k : KPRules M) (e : Extensional M) (q : PR 2)
    (s : ∀ w, ∀ f : Frame M w, ∃ a, f.Correct a ∧ SetInduction M w (a.rel q)) :
    TrueIn M (WF q) := by
  rw [WF, sat_close]
  intro ρ
  rw [sat_imp]
  intro good
  let f : Frame M (ρ 0) := ⟨k, e, good_natural e good⟩
  obtain ⟨a, ha, hi⟩ := s _ f
  exact (satSetTI ha rfl (good_root ha rfl good)).mpr hi

end SetLogic.PR

/-! On standard inputs every admissible interpretation computes the original PR.eval.
External induction on natural numbers is confined to the external arguments here. -/
namespace SetLogic.PR
open Arith
variable {D N : Type} {M : Model D} {w : D} {n k : Nat}

namespace Algebra
variable (A : Algebra N)

def numeral : Nat → N
  | 0 => A.zero
  | i+1 => A.succ (numeral i)

theorem numeral_cons (i : Nat) (x : Fin k → Nat) :
    (fun j => A.numeral (cons i x j)) = cons (A.numeral i) (fun j => A.numeral (x j)) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem numeral_prim (q : PR k) (x : Fin k → Nat) :
    A.run q (fun i => A.numeral (x i)) = A.numeral (eval q x) := by
  induction q with
  | null => exact A.null _
  | next => exact A.next _
  | var i => exact A.var i _
  | comp p gs hp hs =>
    rw [A.comp, show (fun j => A.run (gs j) (fun i => A.numeral (x i))) =
      fun j => A.numeral (eval (gs j) x) from funext (fun j => hs j x), hp]
    rfl
  | @prec m z s hz hs =>
    have h (i : Nat) (y : Fin m → Nat) :
        A.run (.prec z s) (cons (A.numeral i) (fun j => A.numeral (y j))) =
          A.numeral (eval (.prec z s) (cons i y)) := by
      induction i with
      | zero => rw [numeral, A.base, hz]; rfl
      | succ i ih =>
        rw [numeral, A.step, ih, ← numeral_cons, ← numeral_cons, hs]
        rfl
    rw [← uncons x, numeral_cons]
    exact h _ _

theorem numeral_args (q : PR 2) (y x : Nat) :
    A.run q (args (A.numeral y) (A.numeral x)) = A.numeral (eval q (args y x)) := by
  rw [← numeral_prim]
  have e : args (A.numeral y) (A.numeral x) = fun i => A.numeral (args y x i) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ l => exact Fin.elim0 l
  rw [e]

end Algebra

variable {f : Frame M w} {a : Algebra (Digits M w)}

theorem Frame.Correct.numeral_zero (ha : f.Correct a) (i : Nat) :
    a.numeral i = a.zero ↔ i = 0 := by
  cases i with
  | zero => exact iff_of_true rfl rfl
  | succ i =>
    refine iff_of_false (fun h => ?_) (Nat.succ_ne_zero _)
    rw [Algebra.numeral] at h
    have e := (ha.next (a.numeral i)).1
    rw [h] at e
    exact ha.first _ e

theorem Frame.Correct.holds_numerals (ha : f.Correct a) (q : PR 2) (y x : Nat) :
    a.rel q (a.numeral y) (a.numeral x) ↔ holds q y x := by
  rw [Algebra.rel, Algebra.numeral_args, ha.numeral_zero, holds]

end SetLogic.PR
