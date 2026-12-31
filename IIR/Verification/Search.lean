module

public import IIR.Verification.Embedding

@[expose] public section

set_option autoImplicit false

/-! Test strict inequality by truncated subtraction. Induct with the second argument
fixed, retaining the cases of subtraction to zero and recovery of the original value
by addition. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def pred : PR 1 := .prec .null (.var 0)
def sub : PR 2 := .prec (.var 0) (unary pred (.var 1))
abbrev lessby (a : Algebra N) := a.apply₂ sub
def switch (p q r : PR n) : PR n :=
  .comp (.prec (.var (0 : Fin 2)) (.var 3)) (cons p (args q r))
def flip (p : PR n) : PR n := switch p one .null
def lower (p r : PR n) : PR n := flip (binary sub p r)
def equalTo (p r : PR n) : PR n := switch (binary sub p r) (binary sub r p) one

theorem pred_zero (a : Algebra N) : a.app pred a.zero = a.zero := by
  unfold app pred single
  rw [a.base,a.null]
theorem pred_succ (a : Algebra N) (i : N) : a.app pred (a.succ i) = i := by
  unfold app pred single
  rw [a.step,a.var]; rfl

theorem sub_zero (a : Algebra N) (i : N) : a.lessby a.zero i = i := by
  unfold lessby apply₂ sub args
  rw [a.base,a.var]; rfl
theorem sub_succ (a : Algebra N) (i j : N) :
    a.lessby (a.succ i) j = a.app pred (a.lessby i j) := by
  unfold lessby apply₂ sub args
  rw [a.step,a.run_unary,a.var]; rfl

theorem switch_run (a : Algebra N) (p q r : PR n) (x : Fin n → N) :
    a.run (switch p q r) x =
    a.run (.prec (.var (0 : Fin 2)) (.var 3))
      (cons (a.run p x) (args (a.run q x) (a.run r x))) := by
  rw [switch, a.comp]
  apply congrArg
  funext i
  change Fin 3 at i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

theorem switch_yes (a : Algebra N) {p q r : PR n} {x : Fin n → N} (e : a.run p x = a.zero) :
    a.run (switch p q r) x = a.run q x := by
  rw [a.switch_run,e,a.base,a.var]; rfl

namespace Tools
variable (t : Tools a lt)
include t

theorem switch_no {p q r : PR n} {x : Fin n → N} (e : a.run p x ≠ a.zero) :
    a.run (switch p q r) x = a.run r x := by
  obtain ⟨i,h⟩ := (t.cases (a.run p x)).resolve_left e
  rw [a.switch_run,h,a.step,a.var]; rfl

theorem sub_inv (i j : N) : a.lessby i j = a.zero ∨ a.add i (a.lessby i j) = j := by
  refine t.induction (P := fun k => a.lessby k j = a.zero ∨ a.add k (a.lessby k j) = j)
    (t.or (t.equal (t.binary sub t.var (t.const j)) (t.const _))
      (t.equal (t.binary plus t.var (t.binary sub t.var (t.const j))) (t.const _)))
    (.inr (by rw [a.sub_zero,a.add_zero])) ?_ i
  intro k h
  rw [a.sub_succ]
  rcases t.cases (a.lessby k j) with hz|⟨u,hu⟩
  · exact .inl (by rw [hz,a.pred_zero])
  · have v := h.resolve_left (by rw [hu]; exact t.positive _)
    rw [hu,t.succ_add] at v
    exact .inr (by rw [hu,a.pred_succ,a.add_succ]; exact v)

theorem no_debt (i j : N) : ¬ lt i j → a.lessby i j = a.zero := by
  intro e
  rcases t.sub_inv i j with s|s
  · exact s
  rcases t.cases (a.lessby i j) with h|⟨u,h⟩
  · exact h
  rw [h,t.succ_add] at s
  apply False.elim ∘ e
  rw [← s]
  apply t.below.mpr
  rw [t.comm i u]
  exact t.add_left _ _

theorem debt (i j : N) : lt i j → a.lessby i j ≠ a.zero := by
  suffices u : ∀ k, ¬ lt k j ∨ a.lessby k j ≠ a.zero by
    intro h
    exact (u i).resolve_left (fun n => n h)
  refine t.induction (t.or (t.neg (t.lower t.var (t.const _)))
    (t.neg (t.equal (t.binary sub t.var (t.const j)) (t.const _)))) ?_ ?_
  · rw [a.sub_zero]
    by_cases v : j = a.zero
    · exact .inl (by rw [v]; exact t.irref _)
    · exact .inr v
  intro k h
  by_cases v : lt (a.succ k) j
  · right
    have d := h.resolve_left (fun e => e (t.trans (t.lt_succ k) v))
    have b := (t.sub_inv k j).resolve_left d
    obtain ⟨u,h⟩ := (t.cases _).resolve_left d
    rw [h,t.succ_add] at b
    rw [a.sub_succ,h,a.pred_succ]
    intro e
    rw [e,t.zero_add] at b
    rw [b] at v
    exact t.irref _ v
  · exact .inl v

theorem sub_correct (i j : N) : a.lessby i j = a.zero ↔ ¬ lt i j :=
  ⟨fun h v => t.debt i j v h, t.no_debt i j⟩

theorem one_ne (x : Fin n → N) : a.run one x ≠ a.zero := by
  rw [a.run_one]
  exact t.positive _

theorem switch_correct (p q r : PR n) (x : Fin n → N) :
    a.run (switch p q r) x = a.zero ↔
    (a.run p x = a.zero ∧ a.run q x = a.zero) ∨ (a.run p x ≠ a.zero ∧ a.run r x = a.zero) := by
  by_cases e : a.run p x = a.zero
  · rw [a.switch_yes e]; simp [e]
  · rw [t.switch_no e]; simp [e]

theorem flip_correct (p : PR n) (x : Fin n → N) :
    a.run (flip p) x = a.zero ↔ a.run p x ≠ a.zero := by
  simp [flip,t.switch_correct,t.one_ne,a.null]

theorem lower_correct (p q : PR n) (x : Fin n → N) :
    a.run (Algebra.lower p q) x = a.zero ↔ lt (a.run p x) (a.run q x) := by
  rw [Algebra.lower,t.flip_correct,a.run_binary]
  exact ⟨fun h => Classical.byContradiction (fun e => h (t.no_debt _ _ e)),t.debt _ _⟩

theorem equal_correct (p q : PR n) (x : Fin n → N) :
    a.run (equalTo p q) x = a.zero ↔ a.run p x = a.run q x := by
  rw [equalTo,t.switch_correct,a.run_binary,a.run_binary]
  simp only [t.one_ne,and_false,or_false]
  constructor
  · rintro ⟨b,c⟩
    exact t.eq_of_not ((t.sub_correct _ _).mp b) ((t.sub_correct _ _).mp c)
  · intro e
    rw [e]
    exact ⟨t.no_debt _ _ (t.irref _),t.no_debt _ _ (t.irref _)⟩

end Tools

end Algebra
end SetLogic.PR

/-! Repeated halving and parity bits. Interpret the bits only on the standard natural
number side. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def parity : PR 1 := .prec one (flip (.var 1))
def half : PR 1 :=
  .prec .null (switch (unary parity (.var 0)) (inc (.var 1)) (.var 1))
def shift : PR 2 := .prec (.var 0) (unary half (.var 1))
def bit : PR 2 := unary parity (binary shift (.var 1) (.var 0))

theorem parity_base (a : Algebra N) : a.app parity a.zero = a.succ a.zero := by
  unfold app parity single
  rw [a.base,a.run_one]

theorem parity_spec (n : Nat) : standard.app parity n = 0 ↔ n % 2 = 1 := by
  induction n with
  | zero =>
    have u : standard.app parity 0 = 1 := standard.parity_base
    rw [u]
    decide
  | succ n ih =>
    change standard.app parity (standard.succ n) = standard.zero ↔ _
    unfold app parity single
    rw [standard.step,actual.flip_correct,standard.var]
    change ¬standard.app parity n = 0 ↔ _
    rw [ih]
    omega

theorem half_spec (n : Nat) : standard.app half n = n / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change standard.app half (standard.succ n) = _
    unfold app half single
    rw [standard.step]
    let v := cons n (cons (standard.app half n) Fin.elim0)
    have u : standard.run (unary parity (.var 0)) v = standard.zero ↔ n%2 = 1 := by
      rw [standard.run_unary, standard.var]
      exact parity_spec n
    change standard.run (switch (unary parity (.var 0)) (inc (.var 1)) (.var 1)) v = _
    by_cases b : n % 2 = 1
    · rw [standard.switch_yes (u.mpr b),standard.run_inc,standard.var]
      change (standard.app half n).succ = n.succ / 2
      omega
    · rw [actual.switch_no (p := unary parity (.var 0)) (x := v) (fun e => b (u.mp e)),standard.var]
      change standard.app half n = n.succ / 2
      omega

theorem shift_test (i x k : Nat) :
    (standard.apply₂ shift i x).testBit k = x.testBit (i+k) := by
  induction i generalizing k with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ i ih =>
    have s : standard.apply₂ shift i.succ x =
        standard.app half (standard.apply₂ shift i x) := by
      change standard.apply₂ shift (standard.succ i) x = _
      unfold apply₂ shift args
      rw [standard.step, standard.run_unary, standard.var]
      rfl
    rw [s, half_spec, ← Nat.testBit_succ, ih, show i+k.succ = i.succ+k by omega]

theorem standard_bit (v i : Nat) :
    standard.apply₂ bit v i = standard.zero ↔ v.testBit i = true := by
  have h : standard.apply₂ bit v i = standard.app parity (standard.apply₂ shift i v) := by
    unfold apply₂ bit
    rw [standard.run_unary,standard.run_binary,standard.var,standard.var]
    rfl
  rw [h]
  change standard.app parity _ = 0 ↔ _
  rw [parity_spec, ← show (standard.apply₂ shift i v).testBit 0 = v.testBit i from shift_test i v 0,
    Nat.testBit_zero,decide_eq_true_eq]

end Algebra
end SetLogic.PR

/-! Search below the bound for an input yielding zero and keep a numerical flag
indicating whether a hit has occurred. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def seek (p : PR (n+1)) : PR (n+1) :=
  .prec one (switch (.var 1) .null (.comp p (cons (.var 0) (fun i => .var i.succ.succ))))
def within (x : PR n) (p : PR (n+1)) : PR n :=
  .comp (seek p) (cons x PR.var)

theorem start_seek (a : Algebra N) (p : PR (n+1)) (v : Fin n → N) :
    a.run (seek p) (cons a.zero v) = a.succ a.zero := by
  rw [seek,a.base,a.run_one]

theorem within_run (a : Algebra N) (x : PR n) (p : PR (n+1)) (v : Fin n → N) :
    a.run (within x p) v = a.run (seek p) (cons (a.run x v) v) := by
  rw [within,a.comp]
  apply congrArg
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [cons_succ,a.var]

namespace Tools
variable (t : Tools a lt)
include t

theorem seek_step (p : PR (n+1)) (v : Fin n → N) (i : N) :
    a.run (seek p) (cons (a.succ i) v) = a.zero ↔
    a.run (seek p) (cons i v) = a.zero ∨ a.run p (cons i v) = a.zero := by
  rw [seek,a.step,t.switch_correct,a.var,a.null,a.comp]
  let r := a.run (seek p) (cons i v)
  have h :
      (fun j => a.run (cons (.var (0 : Fin (n+2))) (fun k : Fin n => .var k.succ.succ) j)
        (cons i (cons r v))) = cons i v := by
    funext j
    cases j using Fin.cases with
    | zero => rw [cons_zero,a.var]; rfl
    | succ j => rw [cons_succ,a.var]; rfl
  change (r = a.zero ∧ a.zero = a.zero) ∨
    (r ≠ a.zero ∧ a.run p (fun j => a.run (cons (.var (0 : Fin (n+2))) (fun k : Fin n =>
      .var k.succ.succ) j) (cons i (cons r v))) = a.zero) ↔ r = a.zero ∨ _
  rw [h]
  by_cases e : r = a.zero <;> simp [e]

theorem seek_correct (p : PR (n+1)) (v : Fin n → N) (i : N) :
    a.run (seek p) (cons i v) = a.zero ↔
    ∃ j, lt j i ∧ a.run p (cons j v) = a.zero := by
  refine t.induction (P := fun u => a.run (seek p) (cons u v) = a.zero ↔
    ∃ j, lt j u ∧ a.run p (cons j v) = a.zero)
    (t.iff (t.equal (t.test (seek p) v) (t.const _)) (t.some p v)) ?_ ?_ i
  · simp [a.start_seek,t.positive,t.least]
  intro u h
  rw [t.seek_step,h]
  constructor
  · rintro (⟨j,m,e⟩|e)
    · exact ⟨j,t.below.mpr (.inl m),e⟩
    · exact ⟨u,t.lt_succ u,e⟩
  · rintro ⟨j,m,e⟩
    rcases t.below.mp m with b|rfl
    · exact .inl ⟨_,b,e⟩
    · exact .inr e

theorem within_correct (x : PR n) (p : PR (n+1)) (v : Fin n → N) :
    a.run (within x p) v = a.zero ↔
    ∃ j, lt j (a.run x v) ∧ a.run p (cons j v) = a.zero := by
  rw [a.within_run,t.seek_correct]

end Tools

end Algebra
end SetLogic.PR

/-! Compile the testing language for finite rule tables into the original primitive
recursive syntax. One correctness theorem covers both the standard numbers and
arbitrary internal numerical domains. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

open Test

def inputs (a : Algebra N) (lt : N → N → Prop) :=
  Tools.operations a lt (fun v i => a.apply₂ bit v i = a.zero)

def code {n : Nat} : Tm n → PR n
  | .zero => .null
  | .var i => .var i
  | .succ x => inc (code x)
  | .join x y => binary join (code x) (code y)

def compile : {n : Nat} → B n → PR n
  | _, .eq x y => equalTo (code x) (code y)
  | _, .lt x y => lower (code x) (code y)
  | _, .bit x y => binary bit (code x) (code y)
  | _, .both p q => switch (compile p) (compile q) one
  | _, .disj p q => switch (compile p) .null (compile q)
  | _, .neg p => flip (compile p)
  | _, .some x p => within (code x) (compile p)

theorem code_ok (a : Algebra N) (lt : N → N → Prop) (v : Fin n → N) (x : Tm n) :
    a.run (code x) v = x.eval (inputs a lt) v := by
  induction x with
  | zero => exact a.null _
  | var i => exact a.var _ _
  | succ x h => rw [code, a.run_inc, h]; rfl
  | join x y h g => rw [code, a.run_binary, h, g]; rfl

namespace Tools
variable (t : Tools a lt)
include t

theorem compile_ok (p : B n) (v : Fin n → N) :
    a.run (compile p) v = a.zero ↔ p.eval (inputs a lt) v := by
  induction p with
  | eq x y => rw [compile,t.equal_correct,a.code_ok lt,a.code_ok lt]; rfl
  | lt x y => rw [compile,t.lower_correct,a.code_ok lt,a.code_ok lt]; rfl
  | bit x y => rw [compile,a.run_binary,a.code_ok lt,a.code_ok lt]; rfl
  | both p q h g =>
    simp only [compile,t.switch_correct,t.one_ne,and_false,or_false,h,g,B.eval]
  | disj p q h g =>
    rw [compile,t.switch_correct,a.null,h,g,B.eval]
    by_cases e : p.eval (inputs a lt) v <;> simp [e,h]
  | neg p h => rw [compile,t.flip_correct,B.eval]; exact not_congr (h _)
  | some x p h =>
    rw [compile,t.within_correct,a.code_ok lt,B.eval]
    exact exists_congr fun _ => and_congr_right fun _ => h _
end Tools

theorem add_nat (i j : Nat) : standard.add i j = i+j := by
  induction i with
  | zero => exact Eq.trans (standard.add_zero j) (Nat.zero_add j).symm
  | succ i h =>
    rw [show standard.add (i+1) j = (standard.add i j).succ from standard.add_succ i j,h,Nat.succ_add]

theorem tri_nat (i : Nat) : standard.triangle i = Test.triangle i := by
  induction i with
  | zero => rfl
  | succ i h =>
    change standard.triangle (standard.succ i) = _
    rw [standard.tri_succ, add_nat, h, Test.triangle]
    rfl

theorem pair_nat (i j : Nat) : standard.pair i j = Test.joinNat i j := by
  rw [standard.pair_formula,add_nat,tri_nat,add_nat]; rfl

theorem inputs_nat : inputs standard (· < ·) = usual := by
  have e : standard.pair = joinNat := funext fun i => funext (pair_nat i)
  have g : (fun v i => standard.apply₂ bit v i = standard.zero) =
      (fun v i : Nat => v.testBit i = true) := funext fun v => funext fun i => propext (standard_bit v i)
  unfold inputs Tools.operations
  rw [g,e]; rfl

theorem eval_compile (p : B n) (v : Fin n → Nat) :
    (compile p).eval v = 0 ↔ p.eval usual v := by
  rw [← inputs_nat]
  exact actual.compile_ok _ _

end Algebra
end SetLogic.PR

/-! Use the same finite verification for proof tables, numerical formula codes and
numerical operations. The predecessor is the left argument of comparison. -/
namespace SetLogic.Uniform
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open Test PR PR.Arith Horn
variable {N : Type} {h w : D}

def entry (b : Basis) := ofHorn (Rules.small b)
def checkpoint (p : Test.Program) (t r : Tm n) : Test.B n :=
  (hit p).sub (args t r)

def packFinish (x : Tm n) :=
  (ofPat (completeCode (.var (0 : Fin 1)))).sub (Algebra.single x)

theorem pack_finish (a : Ops N) (v : Fin n → N) (x : Tm n) :
    (packFinish x).eval a v = finish a (x.eval a v) := by
  rw [packFinish,Tm.eval_sub]
  exact congrArg (fun u => (ofPat (completeCode (.var (0 : Fin 1)))).eval a u)
    (Algebra.single_eq _)

def permit (b : Basis) : Test.B 2 :=
  .some (.var 1) (.both (checkpoint quoted (.var 2) (.join (.var 1) (.var 0)))
    (checkpoint (entry b) (.var 2) (packFinish (.var 0))))

def actionEdge : Test.B 4 :=
  checkpoint Action.action (.var 1) (.join (.var 0)
    (.join (.join (.var 2) (.join (.var 3) .zero)) .zero))

def machine (b : Basis) := Algebra.compile (Line.U (permit b) actionEdge)

theorem read_checkpoint (a : Ops N) (v : Fin n → N) (P : Test.Program) (t r : Tm n) :
    (checkpoint P t r).eval a v ↔ (hit P).eval a (args (t.eval a v) (r.eval a v)) := by
  rw [checkpoint,B.eval_sub,Algebra.args_eq (fun i => (args t r i).eval a v)]
  rfl

theorem read_edge (a : Ops N) (k t y x : N) :
    Line.edge actionEdge a k t y x ↔
      (hit Action.action).eval a (args t (Action.cell a k (Action.pack a (args y x)) a.zero)) := by
  rw [Line.edge,actionEdge,read_checkpoint]
  rfl

theorem read_permit (b : Basis) (a : Ops N) (k t : N) :
    Line.header (permit b) a k t ↔
    ∃ r, a.less r t ∧ (hit quoted).eval a (args t (a.join k r)) ∧
        (hit (entry b)).eval a (args t (finish a r)) := by
  rw [Line.header, permit, B.eval]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  rw [B.eval,read_checkpoint,read_checkpoint,pack_finish]
  exact .rfl

theorem edge_iff (q : PR 2) (y x : Nat) :
    PR.holds q y x ↔ ∃ b, Line.edge actionEdge usual (Action.compile q) b y x := by
  simp only [read_edge,hit_iff]
  exact ⟨Action.forward q _, Action.backward q _⟩

theorem eventual_permit {b : Basis} {k : Nat} (p : Provable (S₀ b) (claim k)) :
    ∃ u, ∀ t ≥ u, Line.header (permit b) usual k t := by
  obtain ⟨s,a⟩ := eventually_hit (quote_success k)
  obtain ⟨j,d⟩ := eventually_hit (encoded ((Check.small_iff_deriv b [claim k]).mpr p))
  refine ⟨s+j+numCode k+1, ?_⟩
  intro t e
  apply (read_permit b usual k t).mpr
  refine ⟨numCode k, show numCode k < t by omega, a t (by omega), ?_⟩
  rw [finish_nat]
  exact d t (by omega)

theorem reads (b : Basis) (u v : Nat) :
    PR.holds (machine b) u v ↔ Line.r (permit b) actionEdge usual u v :=
  (Algebra.eval_compile _ _).trans (Line.eval_U _ _ _ _ _)

theorem ordered (b : Basis) : Line.Strict (PR.holds (machine b)) := by
  have e : PR.holds (machine b) = Line.r (permit b) actionEdge usual :=
    funext fun u => funext fun v => propext (reads b u v)
  rw [e]
  exact Line.strict _ _

theorem top (b : Basis) (u : Nat) (h : u ≠ 0) : PR.holds (machine b) u 0 :=
  (reads _ _ _).mpr (Line.below_top _ _ _ h)

theorem contains {b : Basis} {q : PR 2} (s : Line.Strict (PR.holds q))
    (p : Provable (S₀ b) (PR.WF q)) :
    ∃ f : Nat → Nat, (∀ u, f u ≠ 0) ∧ Function.Injective f ∧
      ∀ y x, PR.holds q y x ↔ PR.holds (machine b) (f y) (f x) := by
  obtain ⟨f,h,i,d⟩ := Line.copy (permit b) actionEdge (Action.compile q) (PR.holds q)
    (eventual_permit (from_wf p)) s (edge_iff q)
  exact ⟨f,h,i,fun y x => (d y x).trans (reads b _ _).symm⟩

end SetLogic.Uniform

/-! Names of internal numbers can move under bounded quantifiers. Replace composite
terms by actual witnesses from their graphs. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w : D} {s : Scope D X} {t : Scope D Y}
def Named (s : Scope D X) (u : X → Digits M w) :=
  ∀ {Y : Type} {t : Scope D Y} {π : Y → X} (_d : s.map t π) (z : Y → Digits M w),
    t.available (fun y => (z y).val) → Express M .bounded t (fun y => u (π y) = z y)

namespace Named
variable {p q : X → Digits M w}
theorem of_var (e : Extensional M) (v : s.available (fun x => (p x).val)) : Named s p := by
  intro Y t π d z h
  exact (Express.eq e (d v) h).transport fun _ => Subtype.ext_iff.symm

theorem fixed (e : Extensional M) (i : Digits M w) : Named s (fun _ => i) :=
  of_var e (s.const _)

theorem under (h : Named s p) (z : Y → D) : Named (s.extend z) (fun y => p y.1) :=
  fun {_ _ _} d => h (Scope.chain (s.pull _ _) d)

theorem use {P : X → Digits M w → Prop} (h : Named s p)
    (k : Express M c (s.extend Subtype.val) (fun y => P y.1 y.2)) :
    Express M c s (fun x => P x (p x)) := by
  have b := h (π := Prod.fst) (t := s.extend (Subtype.val : Digits M w → D)) (s.pull _ _) Prod.snd
    (s.extend_last Subtype.val)
  have v : Express M c (s.extend Subtype.val) (fun y : X × Digits M w => p y.1 = y.2) := by
    cases c
    · exact b
    · exact b.pure
  refine (Express.bex (p := fun x y => p x = y ∧ P x y) (v.and k)).transport ?_
  intro x
  simp

theorem equal (b : Named s p) (d : Named s q) :
    Express M .bounded s (fun x => p x = q x) := by
  apply d.use (P := fun x z => p x = z)
  exact b (s.pull _ _) Prod.snd (s.extend_last _)

theorem lower (b : Named s p) (d : Named s q) :
    Express M .bounded s (fun x => M.mem (p x).val (q x).val) := by
  apply d.use (P := fun x z => M.mem (p x).val z.val)
  apply Named.use (b.under (Subtype.val : Digits M w → D)) (P := fun (x : X × Digits M w) z => M.mem z.val x.2.val)
  exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_last _ _))

theorem lift {v : X → Fin n → Digits M w} {r : (Fin n → Digits M w) → Digits M w}
    (a : Frame.Numeric M w r) (b : ∀ i, Named s (fun x => v x i)) :
    Named s (fun x => r (v x)) := by
  intro Y t π d z h
  let P (y : Y) (u : Fin n → Digits M w) := (∀ i, v (π y) i = u i) ∧ r u = z y
  have g : Express M .bounded t (fun y => ∃ u, P y u) := by
    unfold P
    apply Express.someVec
    apply Express.and
    · apply Express.finite _ w
      exact fun i => b i (Scope.chain d (t.before w M n)) (fun x => x.2 i) (t.coordinate i)
    · exact a Prod.snd (fun x => z x.1) t.coordinate (t.before w M n h)
  refine g.transport ?_
  intro y
  constructor
  · rintro ⟨u,k,l⟩
    exact (congrArg r (funext k)).trans l
  · exact fun r => ⟨_,fun _ => rfl,r⟩

theorem run (f : Frame M w) (q : PR n) {v : X → Fin n → Digits M w}
    (r : ∀ i, Named s (fun x => v x i)) : Named s (fun x => f.arithmetic.run q (v x)) :=
  lift (f.calculate q).spec r
end Named
end SetLogic.PR
