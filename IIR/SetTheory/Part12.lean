import IIR.SetTheory.Part11

set_option autoImplicit false

section
/-! 利用有界记录及母域收集，在给定 NatSet 的任意 KP 模型中求出每个固定程序的数值图。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

structure Operation (f : Frame M w) (n : Nat) where
  val : (Fin n → Digits M w) → Digits M w
  spec : Numeric M w val

variable (r : f.Operation n) (s : f.Operation (n+2))
def loop (x : Fin (n+1) → Digits M w) : Digits M w :=
  (f.computes_total r.spec s.spec (fun i => x i.succ) (x 0)).choose

theorem loop_spec (x : Fin (n+1) → Digits M w) :
    f.Computes r.val s.val (x 0) (fun i => x i.succ) (f.loop r s x) :=
  (f.computes_total r.spec s.spec _ _).choose_spec

theorem loop_cons (i : Digits M w) (v : Fin n → Digits M w) :
    f.Computes r.val s.val i v (f.loop r s (cons i v)) := by
  simpa only [cons_zero,cons_succ] using f.loop_spec r s (cons i v)

theorem loop_base (v : Fin n → Digits M w) : f.loop r s (cons f.zero v) = r.val v :=
  f.computes_unique r.spec s.spec (f.loop_cons r s _ _) (f.computes_zero _ _ _)

theorem loop_step (i : Digits M w) (v : Fin n → Digits M w) :
    f.loop r s (cons (f.succ i) v) = s.val (cons i (cons (f.loop r s (cons i v)) v)) :=
  f.computes_unique r.spec s.spec (f.loop_cons r s _ _) (f.computes_step (f.loop_cons r s _ _))

theorem loop_numeric : Numeric M w (f.loop r s) := by
  let P (v : Fin (n+1) → Digits M w) (R : D) := f.Trace r.val s.val R ∧ ∃ y, f.At R v y
  obtain ⟨S,seen⟩ := f.tuple_collection (P := P) (by
    intro X a x b u t
    unfold P
    apply Express.and
    · exact f.trace_exp r.spec s.spec t
    · apply Express.bex
      apply f.at_def
      · exact Scope.extend_prev _ t
      · exact fun i => Scope.extend_prev _ (u i)
      · exact Scope.extend_last _ _) (by
    intro v
    obtain ⟨R,a,g⟩ := f.loop_spec r s v
    rw [vec_eta] at g
    exact ⟨R,a,_,g⟩)
  intro X a x b u t
  have h : Express M .bounded a (fun z => ∃ R : Digits M S,
      f.Trace r.val s.val R.val ∧ f.At R.val (x z) (b z)) := by
    apply Express.bex
    apply Express.and
    · exact f.trace_exp r.spec s.spec (Scope.extend_last _ _)
    · apply f.at_def
      · exact Scope.extend_last _ _
      · exact fun i => Scope.extend_prev _ (u i)
      · exact Scope.extend_prev _ t
  have uniq (z : X) (y : Digits M w) (R : D) (p : f.Trace r.val s.val R)
      (v : f.At R (x z) y) : f.loop r s (x z) = y :=
    f.computes_unique r.spec s.spec (f.loop_spec r s (x z)) ⟨R,p,by rw [vec_eta]; exact v⟩
  refine h.transport ?_
  intro z
  constructor
  · rintro ⟨R,p,v⟩
    exact uniq z _ _ p v
  · intro e
    obtain ⟨R,k,p,y,v⟩ := seen (x z)
    have eq := (uniq z y R p v).symm.trans e
    exact ⟨⟨R,k⟩,p,eq ▸ v⟩

def calculate : {n : Nat} → PR n → f.Operation n
  | _, .null => ⟨fun _ => f.zero, by
      intro X a x b _ t
      exact (f.zero_expr (v := b) t).transport fun _ => eq_comm⟩
  | _, .next => ⟨fun x => f.succ (x 0), by
      intro X a x b u t
      exact f.succ_expr (v := fun z => x z 0) (t := b) (u 0) t⟩
  | _, .var i => ⟨fun x => x i, by
      intro X a x b u t
      exact (Express.eq f.ext (u i) t).transport fun _ => Subtype.ext_iff.symm⟩
  | _, .comp p q => ⟨fun x => (calculate p).val (fun i => (calculate (q i)).val x),
      numeric_comp (calculate p).spec (fun i => (calculate (q i)).spec)⟩
  | _, .prec z s => ⟨_, f.loop_numeric (calculate z) (calculate s)⟩

def arithmetic : Algebra (Digits M w) where
  zero := f.zero
  succ := f.succ
  run q := (f.calculate q).val
  null _ := rfl
  next _ := rfl
  var _ _ := rfl
  comp _ _ _ := rfl
  base z s x := f.loop_base (f.calculate z) (f.calculate s) x
  step z s i x := f.loop_step (f.calculate z) (f.calculate s) i x

theorem correct : f.Correct f.arithmetic :=
  ⟨f.emp,f.follows,fun q => f.numeric_iff.mp (f.calculate q).spec⟩

end
end Frame
end SetLogic.PR

end

section
/-! 代入 KP 内构造的全部程序图，消去图存在参数。 -/
namespace SetLogic.PR
variable {D : Type} {M : Model D}

theorem wf_arithmetic (k : KPRules M) (e : Extensional M) (q : PR 2) :
    TrueIn M (WF q) ↔
      ∀ w, ∀ f : Frame M w, SetInduction M w (f.arithmetic.rel q) :=
  ⟨fun h _ f => use_wf f.correct h,
   fun h => wf_from_one_per_frame k e q (fun w f => ⟨_, f.correct, h w f⟩)⟩

end SetLogic.PR

end

section
/-! 原理论的序数取原始递归严格线序中，原 WF 句可证且外部确实良基者的上确界。
另给对该类良基句可靠时可以直接量化全部可证线序的定理。 -/
namespace SetLogic.Ordinal

def L (S : AxSet) (q : PR 2) : Prop :=
  Line.Strict (PR.holds q) ∧ Provable S (PR.WF q)

def line (q : PR 2) (l : Line.Strict (PR.holds q)) (w : WellFounded (PR.holds q)) : WO :=
  ⟨Nat, PR.holds q, l, w⟩

def lineType (q : PR 2) (l : Line.Strict (PR.holds q)) (w : WellFounded (PR.holds q)) : Ord :=
  typeOf (line q l w)

abbrev Certified (S : AxSet) := {q : PR 2 // L S q ∧ WellFounded (PR.holds q)}

def value (S : AxSet) (c : Certified S) : Ord :=
  lineType c.val c.property.1.1 c.property.2

noncomputable def o (S : AxSet) : Ord := sup (value S)

variable {S : AxSet} {q : PR 2} {α : Ord}

theorem line_le (h : L S q) (w : WellFounded (PR.holds q)) :
    lineType q h.1 w ≤ o S :=
  le_sup (value S) ⟨q,h,w⟩

theorem o_le (p : ∀ q, ∀ h : L S q, ∀ w : WellFounded (PR.holds q), lineType q h.1 w ≤ α) :
    o S ≤ α :=
  sup_le fun c => p c.val c.property.1 c.property.2

end SetLogic.Ordinal

end

section
/-! 所需的数归纳只覆盖原始递归项的比较、逻辑组合及一次有界查找。可定义性分别在标准数和模型内验证。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def single (i : N) := cons i (Fin.elim0 : Fin 0 → N)
def app (a : Algebra N) (p : PR 1) (i : N) := a.run p (single i)
def apply₂ (a : Algebra N) (p : PR 2) (i j : N) := a.run p (args i j)

def unary (q : PR 1) (p : PR n) : PR n := .comp q (single p)
def binary (q : PR 2) (p r : PR n) : PR n := .comp q (args p r)
def inc (p : PR n) := unary .next p
def one : PR n := inc .null

theorem single_eq (x : Fin 1 → N) : x = single (x 0) := by
  funext i
  have : i = 0 := by omega
  subst i
  rfl
theorem args_eq (x : Fin 2 → N) : x = args (x 0) (x 1) := by
  funext i
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> rfl

variable (a) in
theorem run_unary (q : PR 1) (p : PR n) (x : Fin n → N) :
    a.run (unary q p) x = a.app q (a.run p x) := by
  rw [unary, a.comp]
  exact congrArg _ (single_eq _)

variable (a) in
theorem run_binary (q : PR 2) (p r : PR n) (x : Fin n → N) :
    a.run (binary q p r) x = a.apply₂ q (a.run p x) (a.run r x) := by
  rw [binary, a.comp]
  exact congrArg _ (args_eq _)

variable (a) in
theorem run_inc (p : PR n) (x : Fin n → N) :
    a.run (inc p) x = a.succ (a.run p x) := by
  rw [inc, a.run_unary, app, a.next]
  rfl

variable (a) in

structure Tools {N : Type} (a : Algebra N) (lt : N → N → Prop) where
  term : (N → N) → Prop
  showP : (N → Prop) → Prop
  var : term id
  const : ∀ i, term (fun _ => i)
  unary {p : N → N} : ∀ q, term p → term (fun i => a.app q (p i))
  binary {p r : N → N} : ∀ q, term p → term r → term (fun i => a.apply₂ q (p i) (r i))
  test {n : Nat} (q : PR (n+1)) (v : Fin n → N) : term (fun i => a.run q (cons i v))
  equal {p r : N → N} : term p → term r → showP (fun i => p i = r i)
  lower {p r : N → N} : term p → term r → showP (fun i => lt (p i) (r i))
  both {p r : N → Prop} : showP p → showP r → showP (fun i => p i ∧ r i)
  or {p r : N → Prop} : showP p → showP r → showP (fun i => p i ∨ r i)
  iff {p r : N → Prop} : showP p → showP r → showP (fun i => p i ↔ r i)
  neg {p : N → Prop} : showP p → showP (fun i => ¬p i)
  some {n : Nat} (q : PR (n+1)) (v : Fin n → N) :
    showP (fun i => ∃ j, lt j i ∧ a.run q (cons j v) = a.zero)
  induction {P : N → Prop} : showP P → P a.zero → (∀ i, P i → P (a.succ i)) → ∀ i, P i
  cases : ∀ i, i = a.zero ∨ ∃ j, i = a.succ j
  positive : ∀ i, a.succ i ≠ a.zero
  inj : ∀ {i j}, a.succ i = a.succ j → i = j
  least : ∀ i, ¬lt i a.zero
  irref : ∀ i, ¬lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  linear : ∀ i j, lt i j ∨ i = j ∨ lt j i
  below : ∀ {i j}, lt i (a.succ j) ↔ lt i j ∨ i = j

end Algebra
end SetLogic.PR

end

section
/-! 配对在两个标准输入上可用三条等式逐步算回其数字。 -/
namespace SetLogic.Action
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

structure Law {N : Type} (a : Test.Ops N) : Prop where
  positive : ∀ i j, a.join i j ≠ a.zero
  inject : ∀ {i j u v}, a.join i j = a.join u v → i = u ∧ j = v
  start : a.join a.zero a.zero = a.succ a.zero
  left : ∀ i, a.join (a.succ i) a.zero = a.succ (a.join a.zero i)
  right : ∀ i j, a.join i (a.succ j) = a.succ (a.join (a.succ i) j)

end SetLogic.Action
namespace SetLogic.PR
open Action
variable {D : Type} {M : Model D} {w : D}
namespace Frame
noncomputable section
variable (f : Frame M w)

def numeral : Nat → Digits M w
  | 0 => f.zero
  | n+1 => f.succ (numeral n)

end
end Frame
end SetLogic.PR

end

section
/-! 数值操作的九条固定规则。输入向量右结合，终点为零。标签 7 的递归输入先放旧首数，步规则再插入旧值。 -/
namespace SetLogic.Action
open Test
variable {N : Type} {n : Nat}

def cell (a : Ops N) (k x y : N) := a.join k (a.join x y)

def digit (a : Ops N) : Nat → N
  | 0 => a.zero
  | i+1 => a.succ (digit a i)

def tag (a : Ops N) (d : Nat) (p q : N) := cell a (digit a d) p q
def basic (a : Ops N) (d : Nat) := tag a d a.zero a.zero

namespace Rules

def syntaxOps (n : Nat) : Ops (Tm n) :=
  ⟨.zero, .succ, .join, fun _ _ => False, fun _ _ => False⟩

def out (k x y : Tm n) := cell (syntaxOps n) k x y
def name (d : Nat) (x y : Tm n) := tag (syntaxOps n) d x y
def constant (d : Nat) : Tm n := basic (syntaxOps n) d

-- p、q、x、y、z。分别取两支的值，或把首个结果交给外层 p。

-- 初值 p、步 q。初始行用尾参 x 和结果 y，步行用 i、x、旧值 y、新值 z。

end Rules

end SetLogic.Action

end

section
/-! 在任意数域 w 上逐项读取规则的项。只有 0、变量、后继和由 G 指定的配对，无高阶量化。 -/
namespace SetLogic.Action
open PR Test PR.Arith
variable {D : Type} {M : Model D} {m n : Nat} {w G : D}
    {f : Frame M w} {a : Ops (Digits M w)}

structure Given (f : Frame M w) (a : Ops (Digits M w)) (G : D) : Prop where
  zero : a.zero = f.zero
  succ : a.succ = f.succ
  represents : ∀ i r v, f.At G (PR.args i r) v ↔ a.join i r = v

namespace Object

end Object
end SetLogic.Action

end

section
/-! 每个外部标签的局部逆读只拆开本次规则产生的数。
在非标准输入上，递归步的前驱和旧值均保留为内部数字。 -/
namespace SetLogic.Action
open PR Test

variable {N D : Type} {M : Model D} {w G : D} {f : Frame M w}
    {a : Ops (Digits M w)} {m n : Nat}

theorem digit_numeral (h : Given f a G) (i : Nat) : digit a i = f.numeral i := by
  induction i with
  | zero => exact h.zero
  | succ i ih => rw [digit, ih, h.succ, Frame.numeral]

theorem digit_inj (h : Given f a G) (e : digit a m = digit a n) : m = n := by
  rw [digit_numeral h, digit_numeral h] at e
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ j => exact (f.succ_ne_zero _ e.symm).elim
  | succ i ih =>
    cases n with
    | zero => exact (f.succ_ne_zero _ e).elim
    | succ j => exact congrArg Nat.succ (ih (f.succ_inj e))

theorem cell_inj {b : Ops N} (h : Law b) {p x y p' x' y' : N}
    (e : cell b p x y = cell b p' x' y') : p = p' ∧ x = x' ∧ y = y' :=
  ⟨(h.inject e).1, h.inject (h.inject e).2⟩

end SetLogic.Action

end

section
/-! 内部数域上的次序、加法与三角数。所有归纳式都给出其可定义性。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def plus : PR 2 := .prec (.var 0) (inc (.var 1))
def tri : PR 1 := .prec .null (binary plus (.var 1) (inc (.var 0)))
def join : PR 2 := inc (binary plus (unary tri plus) (.var 1))

abbrev add (a : Algebra N) := a.apply₂ plus
abbrev triangle (a : Algebra N) := a.app tri
abbrev pair (a : Algebra N) := a.apply₂ join

theorem add_zero (a : Algebra N) (i : N) : a.add a.zero i = i := by
  unfold add apply₂ plus args
  rw [a.base, a.var]
  rfl
theorem add_succ (a : Algebra N) (i j : N) :
    a.add (a.succ i) j = a.succ (a.add i j) := by
  unfold add apply₂ plus args
  rw [a.step, a.run_inc, a.var]
  rfl
theorem tri_zero (a : Algebra N) : a.triangle a.zero = a.zero := by
  unfold triangle app tri single
  rw [a.base, a.null]
theorem tri_succ (a : Algebra N) (i : N) :
    a.triangle (a.succ i) = a.add (a.triangle i) (a.succ i) := by
  unfold triangle app tri single
  rw [a.step, a.run_binary, a.run_inc, a.var, a.var]
  rfl
theorem pair_formula (a : Algebra N) (i j : N) :
    a.pair i j = a.succ (a.add (a.triangle (a.add i j)) j) := by
  unfold pair apply₂ join
  rw [a.run_inc, a.run_binary, a.run_unary, a.var]
  rfl

namespace Tools
variable (t : Tools a lt)
include t

theorem lift {i j : N} (u : lt i j) : lt (a.succ i) (a.succ j) := by
  have h := t.below (i:=i) (j:=j) |>.mpr (.inl u)
  rcases t.linear (a.succ i) (a.succ j) with r|r|r
  · exact r
  · exact (t.irref j (t.inj r ▸ u)).elim
  · rcases t.below.mp r with q|q
    · exact (t.irref i (t.trans h q)).elim
    · subst i; exact (t.irref _ h).elim

theorem succ_lower {i j : N} (u : lt i j) : lt (a.succ i) j ∨ a.succ i = j := by
  rcases t.linear (a.succ i) j with v|v|v
  · exact .inl v
  · exact .inr v
  · rcases t.below.mp v with q|q
    · exact (t.irref _ (t.trans u q)).elim
    · subst j; exact (t.irref _ u).elim

theorem next {p : N → N} (e : t.term p) : t.term (fun i => a.succ (p i)) := by
  have h := t.unary .next e
  simp only [app, a.next,single,cons_zero] at h
  exact h

theorem zero_add (i : N) : a.add i a.zero = i := by
  refine t.induction (P := fun j => a.add j a.zero = j)
    (t.equal (t.binary plus t.var (t.const _)) t.var) (a.add_zero _) ?_ i
  intro j h
  rw [a.add_succ, h]

theorem succ_add (i j : N) : a.add i (a.succ j) = a.succ (a.add i j) := by
  refine t.induction (P := fun x => a.add x (a.succ j) = a.succ (a.add x j))
    (t.equal (t.binary plus t.var (t.const _)) (t.next (t.binary plus t.var (t.const _))))
    (by rw [a.add_zero,a.add_zero]) ?_ i
  intro x h
  rw [a.add_succ, a.add_succ, h]

theorem comm (i j : N) : a.add i j = a.add j i := by
  refine t.induction (P := fun x => a.add x j = a.add j x)
    (t.equal (t.binary plus t.var (t.const _)) (t.binary plus (t.const _) t.var))
    (by rw [a.add_zero,t.zero_add]) ?_ i
  intro x h
  rw [a.add_succ,t.succ_add,h]

theorem add_lt (i : N) {j k : N} (e : lt j k) : lt (a.add i j) (a.add i k) := by
  refine t.induction (P := fun x => lt (a.add x j) (a.add x k))
    (t.lower (t.binary plus t.var (t.const _)) (t.binary plus t.var (t.const _)))
    (by rw [a.add_zero,a.add_zero]; exact e) ?_ i
  intro x h
  rw [a.add_succ, a.add_succ]
  exact t.lift h

theorem add_left (i j : N) : lt j (a.add i j) ∨ j = a.add i j := by
  rcases t.linear a.zero i with u|u|u
  · exact .inl (by simpa only [t.comm j a.zero,a.add_zero,t.comm j i] using t.add_lt j u)
  · rw [← u,a.add_zero]; exact .inr rfl
  · exact (t.least _ u).elim

end Tools

end Algebra
end SetLogic.PR

end

section
/-! 配对严格大于两个分量，单射，满足数字递归方程。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

namespace Tools
variable (t : Tools a lt)
include t

theorem tri_big (i : N) : lt i (a.triangle i) ∨ i = a.triangle i := by
  rcases t.cases i with rfl|⟨j,rfl⟩
  · rw [a.tri_zero]; exact .inr rfl
  · rw [a.tri_succ]; exact t.add_left _ _

theorem tri_lt {i j : N} (v : lt i j) : lt (a.triangle i) (a.triangle j) := by
  have d : ∀ u, ¬ lt i u ∨ lt (a.triangle i) (a.triangle u) := by
    refine t.induction (t.or (t.neg (t.lower (t.const i) t.var))
      (t.lower (t.const _) (t.unary tri t.var))) (.inl (t.least _)) ?_
    intro u h
    by_cases l : lt i (a.succ u)
    · right
      have step : lt (a.triangle u) (a.triangle (a.succ u)) := by
        rw [a.tri_succ,t.succ_add]
        exact t.below.mpr (by rw [t.comm _ u]; exact t.add_left _ _)
      rcases t.below.mp l with k|rfl
      · exact t.trans (h.resolve_left (fun bad => bad k)) step
      · exact step
    · exact .inl l
  exact (d j).resolve_left (fun bad => bad v)

theorem pair_right (i j : N) : lt j (a.pair i j) := by
  rw [a.pair_formula]
  exact t.below.mpr (t.add_left _ _)

theorem lower_if {i j k : N} (e : lt i j ∨ i = j) (l : lt j k) : lt i k := by
  rcases e with r|rfl
  · exact t.trans r l
  · exact l

theorem tri_pair (i j : N) : lt (a.triangle (a.add i j)) (a.pair i j) := by
  rw [a.pair_formula,t.comm (a.triangle _) j]
  exact t.below.mpr (t.add_left _ _)

theorem pair_left (i j : N) : lt i (a.pair i j) := by
  have u := t.lower_if (t.tri_big _) (t.tri_pair i j)
  rw [t.comm i j] at u
  exact t.lower_if (t.add_left j i) u

theorem pair_lt {i j k l : N} (h : lt (a.add i j) (a.add k l)) :
    lt (a.pair i j) (a.pair k l) := by
  have u : lt (a.pair i j) (a.triangle (a.succ (a.add i j))) ∨
      a.pair i j = a.triangle (a.succ (a.add i j)) := by
    rw [a.pair_formula,a.tri_succ,t.succ_add]
    rcases t.add_left i j with v|v
    · exact .inl (t.lift (t.add_lt _ v))
    · exact .inr (congrArg a.succ (congrArg (a.add _) v))
  apply t.lower_if u
  have b := t.tri_pair k l
  rcases t.succ_lower h with v|v
  · exact t.trans (t.tri_lt v) b
  · rw [v]; exact b

theorem eq_of_not {i j : N} (u : ¬lt i j) (v : ¬lt j i) : i = j :=
  ((t.linear i j).resolve_left u).resolve_right v

theorem add_cancel {i j : N} (k : N) (u : a.add k i = a.add k j) : i = j := by
  apply t.eq_of_not
  · intro h; have w := t.add_lt k h; rw [u] at w; exact t.irref _ w
  · intro h; have w := t.add_lt k h; rw [u] at w; exact t.irref _ w

theorem pair_inj {i j k l : N} (h : a.pair i j = a.pair k l) : i = k ∧ j = l := by
  have e : a.add i j = a.add k l := by
    apply t.eq_of_not
    · intro v; have c := t.pair_lt v; rw [h] at c; exact t.irref _ c
    · intro v; have c := t.pair_lt v; rw [h] at c; exact t.irref _ c
  rw [a.pair_formula,a.pair_formula,e] at h
  have v := t.add_cancel _ (t.inj h)
  subst l
  rw [t.comm i j,t.comm k j] at e
  exact ⟨t.add_cancel _ e,rfl⟩

def operations (a : Algebra N) (lt : N → N → Prop) (mark : N → N → Prop) :
    Test.Ops N := ⟨a.zero,a.succ,a.pair,lt,mark⟩

theorem law (mark : N → N → Prop) : Action.Law (operations a lt mark) where
  positive i j := by change a.pair i j ≠ a.zero; rw [a.pair_formula]; exact t.positive _
  inject := t.pair_inj
  start := by
    change a.pair a.zero a.zero = a.succ a.zero
    rw [a.pair_formula,a.add_zero,a.tri_zero,a.add_zero]
  left i := by
    change a.pair (a.succ i) a.zero = a.succ (a.pair a.zero i)
    rw [a.pair_formula,a.pair_formula,a.add_zero,t.zero_add,t.zero_add,a.tri_succ,t.succ_add]
  right i j := by
    change a.pair i (a.succ j) = a.succ (a.pair (a.succ i) j)
    rw [a.pair_formula,a.pair_formula,a.add_succ,t.succ_add i,t.succ_add]

end Tools

end Algebra
end SetLogic.PR

end
