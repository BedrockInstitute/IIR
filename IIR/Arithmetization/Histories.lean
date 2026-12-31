module

public import IIR.Arithmetization.Uniformity

@[expose] public section

set_option autoImplicit false

/-! Encode histories in the original primitive recursive syntax. The right component
retains the preceding history and the left stores the entire result. Lookup at d
returns the value at step d, or 1 if that step has yet to occur. -/
namespace SetLogic.History
open PR PR.Algebra

def probe (first : Bool) : PR 3 :=
  equalTo (if first then binary join (.var 1) (.var 0) else binary join (.var 0) (.var 1))
    (.var 2)

def candidate (first : Bool) : PR 2 :=
  within (.var 1) (probe first)

def scan (first : Bool) : PR 2 :=
  .prec .null (switch (binary (candidate first) (.var 0) (.var 2)) (.var 0) (.var 1))

def project (first : Bool) : PR 1 :=
  binary (scan first) (.var 0) (.var 0)

def left : PR 1 := project true
def right : PR 1 := project false

def tails : PR 2 := .prec (.var 0) (unary right (.var 1))

def history (step : PR 2) : PR 1 :=
  .prec .null (binary join step (.var 1))

def lengthOf : PR 2 := unary left (.var 0)
def items : PR 2 := unary right (.var 0)
def offset : PR 2 := binary sub (inc (.var 1)) lengthOf
def select : PR 2 := unary left (binary tails offset items)
def lookup : PR 2 := switch (lower (.var 1) lengthOf) select Algebra.one

end SetLogic.History

/-! Recover both components on numbers in the image of pairing. The paired value
strictly exceeds each component and hence bounds both searches. -/
namespace SetLogic.History
open PR PR.Algebra
open scoped Classical
variable {N : Type} {a : Algebra N} {lt : N → N → Prop}

theorem start_scan (a : Algebra N) (first : Bool) (b : N) :
    a.apply₂ (scan first) a.zero b = a.zero := by
  unfold apply₂ scan args
  rw [a.base, a.null]

variable (t : Tools a lt)
include t

theorem candidate_ok (first : Bool) (i x y : N) :
    a.apply₂ (candidate first) i (a.pair x y) = a.zero ↔ i = if first then x else y := by
  unfold candidate apply₂
  rw [t.within_correct, a.var]
  cases first with
  | true =>
    simp only [probe, ite_true, t.equal_correct, a.run_binary, a.var]
    change (∃ j, lt j (a.pair x y) ∧ a.pair i j = a.pair x y) ↔ i = x
    exact ⟨fun ⟨_,_,h⟩ => (t.pair_inj h).1, fun r => ⟨y,t.pair_right _ _, r ▸ rfl⟩⟩
  | false =>
    simp only [probe, Bool.false_eq_true, ite_false, t.equal_correct, a.run_binary, a.var]
    change (∃ j, lt j (a.pair x y) ∧ a.pair j i = a.pair x y) ↔ i = y
    exact ⟨fun ⟨_,_,h⟩ => (t.pair_inj h).2, fun r => ⟨x,t.pair_left _ _, r ▸ rfl⟩⟩

theorem scan_step (first : Bool) (x y i : N) :
    a.apply₂ (scan first) (a.succ i) (a.pair x y) =
      (if i = (if first then x else y) then i else a.apply₂ (scan first) i (a.pair x y)) := by
  classical
  unfold apply₂ scan args
  rw [a.step]
  let v := cons i (cons (a.apply₂ (scan first) i (a.pair x y)) (single (a.pair x y)))
  have e : a.run (binary (candidate first) (.var 0) (.var 2)) v = a.zero ↔
      i = if first then x else y := by
    rw [a.run_binary, a.var, a.var]
    exact candidate_ok t first i x y
  change a.run (switch (binary (candidate first) (.var 0) (.var 2)) (.var 0) (.var 1)) v = _
  by_cases h : i = if first then x else y
  · rw [ite_eq_left h, a.switch_yes (e.mpr h), a.var]
    rfl
  · rw [ite_eq_right h, t.switch_no (fun eq => h (e.mp eq)), a.var]
    rfl

theorem scan_ok (first : Bool) (x y i : N) :
    let v := if first then x else y
    let z := a.apply₂ (scan first) i (a.pair x y)
    (lt v i ∧ z = v) ∨ (¬ lt v i ∧ z = a.zero) := by
  let v := if first then x else y
  let z := fun i => a.apply₂ (scan first) i (a.pair x y)
  have p : t.term z := t.binary _ t.var (t.const _)
  have q := t.lower (t.const v) t.var
  refine t.induction (P := fun i => (lt v i ∧ z i = v) ∨ (¬ lt v i ∧ z i = a.zero))
    (t.or (t.both q (t.equal p (t.const _))) (t.both (t.neg q) (t.equal p (t.const _))))
    (.inr ⟨t.least _,start_scan _ _ _⟩) ?_ i
  intro j h
  have e := scan_step t first x y j
  unfold z at *
  rw [e,t.below]
  by_cases m : j = v
  · exact .inl ⟨.inr m.symm, (ite_eq_left m).trans m⟩
  rw [ite_eq_right m]
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · exact .inl ⟨.inl l,r⟩
  · exact .inr ⟨fun u => m (u.resolve_left l).symm,r⟩

theorem project_ok (first : Bool) (x y : N) :
    a.app (project first) (a.pair x y) = if first then x else y := by
  unfold app project
  rw [a.run_binary, a.var]
  have k : lt (if first then x else y) (a.pair x y) := by
    cases first
    · exact t.pair_right x y
    · exact t.pair_left x y
  exact ((scan_ok t first x y (a.pair x y)).resolve_right fun n => n.1 k).2

theorem left_pair (x y : N) : a.app left (a.pair x y) = x := project_ok t true x y
theorem right_pair (x y : N) : a.app right (a.pair x y) = y := project_ok t false x y

end SetLogic.History

/-! The distance from the row labelled d to the end of a history of length n is n
minus the successor of d. For d < n, adding a row increases this distance by one, so
the new tail pointer can be followed first. -/
namespace SetLogic.History
open PR PR.Algebra
variable {N : Type} {a : Algebra N} {lt : N → N → Prop}

theorem tails_zero (a : Algebra N) (b : N) : a.apply₂ tails a.zero b = b := by
  unfold apply₂ tails args
  rw [a.base,a.var]
  rfl

theorem tails_succ (a : Algebra N) (i b : N) :
    a.apply₂ tails (a.succ i) b = a.app right (a.apply₂ tails i b) := by
  unfold apply₂ tails args
  rw [a.step,a.run_unary,a.var]
  rfl

theorem history_succ (a : Algebra N) (step : PR 2) (n : N) :
    a.app (history step) (a.succ n) =
      a.pair (a.apply₂ step n (a.app (history step) n)) (a.app (history step) n) := by
  unfold app history single
  rw [a.step, a.run_binary, a.var]
  rfl

variable (t : Tools a lt)
include t

theorem unroll (x y i : N) :
    a.apply₂ tails (a.succ i) (a.pair x y) = a.apply₂ tails i y := by
  refine t.induction (P := fun j => a.apply₂ tails (a.succ j) (a.pair x y) = a.apply₂ tails j y)
    (t.equal (t.binary tails (t.next t.var) (t.const _)) (t.binary tails t.var (t.const _)))
    ?_ ?_ i
  · rw [tails_succ,tails_zero,tails_zero,right_pair t]
  intro j h
  rw [tails_succ, h, tails_succ]

theorem sub_self (x : N) : a.lessby x x = a.zero := t.no_debt x x (t.irref x)

theorem sub_pos {x y : N} (h : lt x y ∨ x = y) : a.add x (a.lessby x y) = y := by
  rcases h with h|rfl
  · exact (t.sub_inv x y).resolve_left (t.debt _ _ h)
  · rw [sub_self t, t.zero_add]

theorem distance {d n : N} (h : lt d n) :
    a.lessby (a.succ d) (a.succ n) = a.succ (a.lessby (a.succ d) n) := by
  apply t.add_cancel (a.succ d)
  rw [t.succ_add, sub_pos t (.inl (t.lift h)), sub_pos t (t.succ_lower h)]

end SetLogic.History

/-! The suffix beginning at a previous step contains its result and the input history
available at that step. -/
namespace SetLogic.History
open PR PR.Algebra
variable {N : Type} {a : Algebra N} {lt : N → N → Prop}

def suffix : PR 2 := binary tails offset items

variable (t : Tools a lt)
include t

theorem size_pair (n b d : N) : a.apply₂ lengthOf (a.pair n b) d = n := by
  unfold apply₂ lengthOf
  rw [a.run_unary, a.var]
  exact left_pair t n b

theorem items_pair (n b d : N) : a.apply₂ items (a.pair n b) d = b := by
  unfold apply₂ items
  rw [a.run_unary, a.var]
  exact right_pair t n b

theorem offset_pair (n b d : N) : a.apply₂ offset (a.pair n b) d = a.lessby (a.succ d) n := by
  unfold apply₂ offset
  rw [a.run_binary, a.run_inc, a.var]
  exact congrArg (a.lessby (a.succ d)) (size_pair t n b d)

theorem suffix_pair (n b d : N) :
    a.apply₂ suffix (a.pair n b) d = a.apply₂ tails (a.lessby (a.succ d) n) b := by
  change a.run (binary tails offset items) (args (a.pair n b) d) = _
  rw [a.run_binary]
  change a.apply₂ tails (a.apply₂ offset (a.pair n b) d) (a.apply₂ items (a.pair n b) d) = _
  rw [offset_pair t, items_pair t]

theorem rewind (step : PR 2) (n d : N) (lt_d : lt d n) :
    a.apply₂ tails (a.lessby (a.succ d) n) (a.app (history step) n) =
      a.app (history step) (a.succ d) := by
  let H := fun k => a.app (history step) k
  let save := fun k => a.apply₂ tails (a.lessby (a.succ d) k) (H k)
  have all (k : N) : ¬ lt d k ∨ save k = H (a.succ d) := by
    have s : t.term save :=
      t.binary tails (t.binary Algebra.sub (t.const (a.succ d)) t.var)
        (t.unary (history step) t.var)
    refine t.induction (P := fun i => ¬ lt d i ∨ save i = H (a.succ d))
      (t.or (t.neg (t.lower (t.const d) t.var)) (t.equal s (t.const _)))
      (.inl (t.least d)) ?_ k
    intro i ih
    apply Classical.or_iff_not_imp_left.mpr
    intro h
    rcases t.below.mp (Classical.byContradiction h) with p|rfl
    · unfold save H at *
      rw [history_succ, distance t p, unroll t]
      exact ih.resolve_left (fun m => m p)
    · unfold save
      rw [sub_self t,tails_zero]
  exact (all n).resolve_left (fun m => m lt_d)

theorem suffix_ok (step : PR 2) (n d : N) (lt_d : lt d n) :
    a.apply₂ suffix (a.pair n (a.app (history step) n)) d =
      a.pair (a.apply₂ step d (a.app (history step) d)) (a.app (history step) d) := by
  rw [suffix_pair t,rewind t step n d lt_d,history_succ]

theorem select_ok (step : PR 2) (n d : N) (lt_d : lt d n) :
    a.apply₂ select (a.pair n (a.app (history step) n)) d =
      a.apply₂ step d (a.app (history step) d) := by
  change a.run (unary left suffix) (args _ _) = _
  rw [a.run_unary]
  change a.app left (a.apply₂ suffix _ _) = _
  rw [suffix_ok t step n d lt_d,left_pair t]

end SetLogic.History

/-! The recursion argument n and lookup index d may be arbitrary numbers of the model.
Lookup at an existing step d recovers its exact input history and output. -/
namespace SetLogic.History
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D}

section
variable (t : Tools a lt)
include t

theorem bound (n b d : N) :
    a.run (lower (.var 1) lengthOf) (args (a.pair n b) d) = a.zero ↔ lt d n := by
  rw [t.lower_correct,a.var]
  change lt d (a.apply₂ lengthOf (a.pair n b) d) ↔ _
  rw [size_pair t]

theorem value (step : PR 2) (n d : N) (h : lt d n) :
    a.apply₂ lookup (a.pair n (a.app (history step) n)) d =
      a.apply₂ step d (a.app (history step) d) := by
  change a.run (switch _ _ _) (args _ _) = _
  rw [a.switch_yes ((bound t n _ d).mpr h)]
  exact select_ok t step n d h

theorem outside (n b d : N) (h : ¬ lt d n) :
    a.apply₂ lookup (a.pair n b) d = a.succ a.zero := by
  change a.run (switch _ _ _) (args _ _) = _
  rw [t.switch_no (fun e => h ((bound t n b d).mp e)), a.run_one]

theorem correct (step : PR 2) (n d : N) :
    a.apply₂ lookup (a.pair n (a.app (history step) n)) d = a.zero ↔
      lt d n ∧ a.apply₂ step d (a.app (history step) d) = a.zero := by
  by_cases k : lt d n
  · rw [value t step n d k,and_iff_right k]
  · rw [outside t n _ d k]
    exact iff_of_false (t.positive _) (fun e => k e.1)

end

end SetLogic.History

/-! Interpret the markers of the bounded language by lookups at strictly earlier
steps. Each query has computation equations both in a model and on the standard
numbers. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

def ops (a : Algebra N) (lt : N → N → Prop) :=
  Tools.operations a lt (fun v i => a.apply₂ History.lookup v i = a.zero)

def check : {n : Nat} → B n → PR n
  | _, .eq x y => equalTo (code x) (code y)
  | _, .lt x y => lower (code x) (code y)
  | _, .bit x y => binary History.lookup (code x) (code y)
  | _, .both p q => switch (check p) (check q) Algebra.one
  | _, .disj p q => switch (check p) .null (check q)
  | _, .neg p => flip (check p)
  | _, .some x p => within (code x) (check p)

theorem read_term (a : Algebra N) (lt : N → N → Prop) (v : Fin n → N) (x : Tm n) :
    a.run (code x) v = x.eval (ops a lt) v := by
  induction x with
  | zero => exact a.null _
  | var i => exact a.var i _
  | succ x h => rw [code, a.run_inc, h]; rfl
  | join x y h g => rw [code, a.run_binary, h, g]; rfl

theorem same_term (a : Algebra N) (lt : N → N → Prop) (v : Fin n → N) (x : Tm n) :
    x.eval (ops a lt) v = x.eval (inputs a lt) v :=
  (read_term ..).symm.trans (a.code_ok ..)

theorem read_check (t : Tools a lt) (p : B n) (v : Fin n → N) :
    a.run (check p) v = a.zero ↔ p.eval (ops a lt) v := by
  induction p with
  | eq x y => rw [check,t.equal_correct,read_term a lt,read_term a lt]; rfl
  | lt x y => rw [check,t.lower_correct,read_term a lt,read_term a lt]; rfl
  | bit x y => rw [check,a.run_binary,read_term a lt,read_term a lt]; rfl
  | both p q h g =>
    simp only [check,t.switch_correct,t.one_ne,and_false,or_false,h,g,B.eval]
  | disj p q h g =>
    rw [check,t.switch_correct,a.null,h,g,B.eval]
    by_cases e : p.eval (ops a lt) v <;> simp [e,h]
  | neg p h => rw [check,t.flip_correct,B.eval]; exact not_congr (h _)
  | some x p h =>
    rw [check,t.within_correct,read_term a lt,B.eval]
    exact exists_congr fun _ => and_congr_right fun _ => h _

end SetLogic.Cert
