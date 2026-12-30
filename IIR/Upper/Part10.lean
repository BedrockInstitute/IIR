import IIR.Upper.Part09

set_option autoImplicit false

section
/-! 路径消去取传入的初值。类型按最后实到的 y 和 e 计算。 -/
namespace IIR.Ordinary
open Table Write SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B} {n : Nat}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact) {i j : Nat}
  {a c x y x' y' b d e f : Digits M w}

include s h

theorem path_form (l : max i j < n) (e f : Digits M w) :
    Form m T 0 e f (pathType i j) (AtProof m T i j (Continue m T)) := by
  apply at_proof_form s h l (fun A x P => pi A fun y => pi (ident i A x y) fun u => P ⬝ y ⬝ u)
  intro a c t x x' q P P' g u v _
  unfold Continue
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [Eval,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q]
    exact Describes.known (decode s t)
  intro y y' z
  unfold Maps
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [Eval,Write.ident,Write.app,C,bound,Nat.reduceAdd,Nat.reduceSub,Expr.var,
      Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first,
      Realize.closed,Realize.code,Realize.eq_at,Realize.eq_next,Realize.eq_end h]
    exact ident_read s t q z
  intro b d k
  apply Form.intro
  simp only [Eval,Write.app,bound,Nat.reduceAdd,Nat.reduceSub,Expr.var,
    Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first]
  exact motive_target s g z k

theorem path_valid (l : max i j < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.path i j)) (.const (.path i j)) (Symbol.path i j).type := by
  apply constant s h (b := .path i j) (R := AtProof m T i j (Continue m T)) (path_form s h l)
  intro a c _
  simp only [Realize.code,Realize.path_at,lifted]
  intro x x' _
  rw [Realize.path_base,Realize.path_base,lifted]
  intro P P' _
  rw [Realize.path_motive,Realize.path_motive,lifted]
  intro u v t
  rw [Realize.path_given,Realize.path_given,lifted]
  intro y y' _
  rw [Realize.path_other,Realize.path_other,lifted]
  intro b d _
  rw [Realize.path_end,Realize.path_end,lifted]
  exact t

theorem path_beta (l : max i j < n) (Γ : Ctx) :
    (target s h).trueAt ((Rule.transport i j).law.goal Γ) := by
  apply equation s h (r := .transport i j)
    (R := AtProof m T i j fun _ x P => Result m T P x)
  · intro e f
    apply at_proof_form s h l (fun A x P => P ⬝ x ⬝ refl i A x)
    intro a c _ x x' q P P' g u v _
    apply Form.intro
    simp only [Eval,Write.refl,Write.app,C,bound,Nat.reduceSub,Expr.var,
      Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first,
      Realize.closed,Realize.code,Realize.refl_at,Realize.refl_end]
    exact motive_base s g q
  intro e f
  simp only [Rule.law,pathEq,Write.bind,AtProof,AtPoint,Maps]
  apply relate_lam h
  intro a c _
  apply relate_lam h
  intro x x' _
  apply relate_lam h
  intro P P' _
  apply relate_lam h
  intro u v t
  simp only [Eval,Write.refl,Write.app,C,bound,Nat.reduceAdd,Nat.reduceSub,Expr.var,
    Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first,
    Realize.closed,Realize.code,Realize.refl_at,Realize.path_at,Realize.path_given,
    m.kxy,lifted]
  exact t

end IIR.Ordinary

end

section
/-! 普通十三个常项族和六个方程族的统一入口。
另外给出只需签名及载体诸判断的装配定理。 -/
namespace IIR.Ordinary
open Table Write SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B} {n : Nat}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p (n+1) T) (h : m.Exact) {i j : Nat}
  {a c x y x' y' b d e f : Digits M w}

def standard : Symbol → Prop
  | .sigma .. | .pair .. | .fst .. | .snd .. | .unit .. | .star ..
  | .bool | .yes | .no | .cases .. | .eq .. | .refl .. | .path .. => True
  | .sig .. | .stop .. | .arg .. | .recField .. | .fold ..
  | .fam .. | .intro .. | .out .. | .elim .. => False

def computational : Rule → Prop
  | .proj₁ .. | .proj₂ .. | .surjective .. | .singleton ..
  | .boolean .. | .transport .. => True
  | .stop .. | .arg .. | .recField .. | .out .. | .elim .. => False

include s h

theorem symbols (b : Symbol) (a : standard b) (l : b.cut ≤ n) (Γ : Ctx) :
    (target s h).Equal Γ (.const b) (.const b) b.type := by
  cases b <;> simp only [standard] at a <;> try contradiction
  all_goals simp only [Symbol.cut] at l
  case sigma i j => exact sigma_valid s h (by omega) Γ
  case pair i j => exact pair_valid s h (by omega) Γ
  case fst i j => exact fst_valid s h (by omega) Γ
  case snd i j => exact snd_valid s h (by omega) Γ
  case unit i => exact unit_valid s h (by omega) Γ
  case star i => exact star_valid s h i Γ
  case bool => exact bool_valid s h (by omega) Γ
  case yes => exact yes_valid s h Γ
  case no => exact no_valid s h Γ
  case cases i => exact cases_valid s h (by omega) Γ
  case eq i => exact eq_valid s h (by omega) Γ
  case refl i => exact refl_valid s h (by omega) Γ
  case path i j => exact path_valid s h (by omega) Γ

theorem equations (r : Rule) (a : computational r) (l : r.cut ≤ n) (Γ : Ctx) :
    (target s h).trueAt (r.law.goal Γ) := by
  cases r <;> simp only [computational] at a <;> try contradiction
  all_goals simp only [Rule.cut] at l
  case proj₁ i j => exact fst_beta s h (by omega) Γ
  case proj₂ i j => exact snd_beta s h (by omega) Γ
  case surjective i j => exact pair_eta s h (by omega) Γ
  case singleton i => exact sole_valid s h i Γ
  case boolean i b => exact boolean_valid s h (by omega) b Γ
  case transport i j => exact path_beta s h (by omega) Γ

theorem assemble
    (sy : ∀ b, ¬ standard b → b.cut ≤ n →
      ∀ Γ, (target s h).Equal Γ (.const b) (.const b) b.type)
    (eq : ∀ r, ¬ computational r → r.cut ≤ n →
      ∀ Γ, (target s h).trueAt (r.law.goal Γ)) :
    (target s h).Laws n where
  levels _ l := s.level (Nat.lt_succ_of_le l)
  products _ _ l := s.piForm h _ (Nat.lt_succ_of_le l)
  functions i _ := s.piIntro h (Realize.code m) i
  symbols b := by
    have branches : standard b ∨ ¬standard b := by cases b <;> simp [standard]
    exact branches.elim (symbols s h b) (sy b)
  equations r := by
    have branches : computational r ∨ ¬computational r := by cases r <;> simp [computational]
    exact branches.elim (equations s h r) (eq r)

end IIR.Ordinary

end

section
/-! 参数列的共同 Π 规则。普通形状只接受 O，实参环境不增添
指标。用 pt 统一关系的记法。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def Inputs (m : Machine A) (T : Predicate A) (r : Levels) (I I' O O' : A) :=
  match r.shape with
  | .plain => I = pt m ∧ I' = pt m ∧ Univ m T r.j O O'
  | .indexed k => Univ m T k I I' ∧ Family m T I r.j O O'

def Parameters (m : Machine A) (T : Predicate A) (r : Levels)
    (R : A → A → Relation A) : Relation A :=
  match r.shape with
  | .plain => All m (Univ m T r.j) fun O _ => R (pt m) O
  | .indexed k => Ordinary.After m T k r.j R

def fields (r : Levels) : Write.Params :=
  match r.shape with
  | .plain => ⟨r, Write.unit 0, bound 0⟩
  | .indexed _ => ⟨r, bound 0, bound 1⟩

def width (r : Levels) : Nat :=
  match r.shape with
  | .plain => 1
  | .indexed _ => 2

def extend (m : Machine A) (r : Levels) (e I O : A) :=
  match r.shape with
  | .plain => m.pair e O
  | .indexed _ => m.pair (m.pair e I) O

open SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B} 
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact) 
  {a c x y x' y' b d e f : Digits M w}

variable {r : Levels} {R : Digits M w → Digits M w → Relation (Digits M w)}

include s h in
theorem parameters_form (l : r.top < n) {k : Write.Params → Term}
    (tail : ∀ I I' O O', Inputs m T r I I' O O' →
      Form m T (width r) (extend m r e I O) (extend m r f I' O') (k (fields r)) (R I O)) :
    Form m T 0 e f (params r k) (Parameters m T r R) := by
  rcases r with ⟨_ | a,i,j⟩
  · simp only [Levels.top,Levels.sig] at l
    simp only [params,Parameters]
    apply Form.prod h s.checks (Form.level s.checks (show j < n by omega))
    exact fun O O' q => tail _ _ O O' ⟨rfl,rfl,q⟩
  · simp only [Levels.top,Levels.sig] at l
    have u : max a j < n := by omega
    apply Ordinary.sums_form s h u (k := fun t => k ⟨⟨.indexed a,i,j⟩,t.A,t.B⟩)
    exact fun I I' t O O' q => tail _ _ _ _ ⟨t,q⟩

include h in
theorem over_related {k : Write.Params → Law}
    (tail : ∀ I I' O O', Inputs m T r I I' O O' → LiftRel (R I O)
      (Eval m (width r) (extend m r e I O) (k (fields r)).lhs)
      (Eval m (width r) (extend m r f I' O') (k (fields r)).rhs)) :
    LiftRel (Parameters m T r R) (Eval m 0 e (Write.over r k).lhs)
      (Eval m 0 f (Write.over r k).rhs) := by
  rcases r with ⟨_ | a,i,j⟩
  · simp only [Write.over,Write.bind,Parameters]
    apply relate_lam h
    exact fun O O' q => tail _ _ O O' ⟨rfl,rfl,q⟩
  · simp only [Write.over,Write.bind,Parameters,Ordinary.After]
    apply relate_lam h
    intro I I' t
    apply relate_lam h
    exact fun O O' q => tail _ _ _ _ ⟨t,q⟩

include s h in
theorem over_form (l : r.top < n) {k : Write.Params → Law}
    (tail : ∀ I I' O O', Inputs m T r I I' O O' →
      Form m T (width r) (extend m r e I O) (extend m r f I' O')
        (k (fields r)).ty (R I O)) :
    Form m T 0 e f (Write.over r k).ty (Parameters m T r R) := by
  have z := parameters_form s h (e := e) (f := f) (R := R) l (k := fun p => (k p).ty) tail
  rcases r with ⟨_ | a,i,j⟩ <;> exact z

section
variable {A : Type} {m : Machine A} {T : Predicate A} {R : A → A → Relation A}

theorem dropped {u v : A}
    (q : ∀ I I' O O', Inputs m T r I I' O O' → R I O u v) :
    Parameters m T r R (Realize.dropIO m r.shape u) (Realize.dropIO m r.shape v) := by
  rcases r with ⟨_ | a,i,j⟩
  · intro O O' t
    exact ⟨u,v,m.kxy ..,m.kxy ..,q _ (pt m) _ _ ⟨rfl,rfl,t⟩⟩
  intro I I' t
  exact ⟨_,_,m.kxy ..,m.kxy ..,fun O O' g =>
    ⟨u,v,m.kxy ..,m.kxy ..,q _ _ _ _ ⟨t,g⟩⟩⟩

end

end IIR.Schema

end

section
/-! 环境增长后，实参名仍读回同一数码。只对能读出这种
数码的项给出结论，λ 的闭包一般随环境改变。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

inductive Later (m : Machine A) (d : Nat) (e : A) : Nat → A → Prop
  | here : Later m d e d e
  | more {k y} (p : Later m d e k y) (x : A) : Later m d e (k+1) (m.pair y x)

structure Present (m : Machine A) (d : Nat) (e : A) (t : Term) (x : A) : Prop where
  get : ∀ {k y}, Later m d e k y → Eval m k y t = some x

variable {d k : Nat} {e f x y u v : A} {t w : Term} {r : Levels}

theorem Later.extend (q : Later m d e k f) {l g} (p : Later m k f l g) :
    Later m d e l g := by
  induction p with
  | here => exact q
  | more _ x ih => exact .more ih x

theorem Later.le (q : Later m d e k f) : d ≤ k := by
  induction q with
  | here => exact Nat.le_refl _
  | more _ x ih => exact Nat.le.step ih

namespace Present

theorem now (q : Present m d e t x) : Eval m d e t = some x := q.get .here

theorem later (q : Present m d e t x) (p : Later m d e k f) :
    Present m k f t x := ⟨fun v => q.get (p.extend v)⟩

theorem next (q : Present m d e t x) (u : A) :
    Present m (d+1) (m.pair e u) t x := q.later (.more .here u)

theorem last (h : m.Exact) :
    Present m (d+1) (m.pair e x) (bound d) x := by
  constructor
  intro k f v
  induction v with
  | here => exact Ordinary.eval_bound ..
  | more p u ih =>
    rw [Ordinary.eval_older h p.le]
    exact ih

theorem symbol (a : Symbol) : Present m d e (C a) (Realize.code m a) :=
  ⟨fun _ => Ordinary.eval_const _⟩

theorem call (q : Present m d e t x) (h : m.Exact) (p : Present m d e w y)
    (l : m.ap x y = some u) : Present m d e (t ⬝ w) u := by
  constructor
  intro k f g
  rw [Ordinary.eval_call h (q.get g) (p.get g)]
  exact l

end Present

structure Names (m : Machine A) (d : Nat) (e : A) (q : Write.Params) (I O : A) : Prop where
  index : Present m d e q.I I
  output : Present m d e q.O O

variable {q : Write.Params} {I O : A}

theorem Names.next (z : Names m d e q I O) (x : A) :
    Names m (d+1) (m.pair e x) q I O :=
  ⟨z.index.next _,z.output.next _⟩

theorem Names.later (z : Names m d e q I O) (p : Later m d e k f) :
    Names m k f q I O :=
  ⟨z.index.later p,z.output.later p⟩

theorem fields_levels (r : Levels) : (fields r).r = r := by
  rcases r with ⟨_ | i,j,k⟩ <;> rfl

theorem names (h : m.Exact) (z : Inputs m T r I x O y) :
    Names m (width r) (extend m r e I O) (fields r) I O ∧
    Names m (width r) (extend m r f x y) (fields r) x y := by
  rcases r with ⟨_ | i,j,k⟩
  · obtain ⟨rfl,rfl,_⟩ := z
    exact ⟨⟨Present.symbol (.unit 0),Present.last h⟩,⟨Present.symbol (.unit 0),Present.last h⟩⟩
  exact ⟨⟨(Present.last h).next _,Present.last h⟩,⟨(Present.last h).next _,Present.last h⟩⟩

end IIR.Schema

end

section
/-! 展开 G、W 得到两条开计算式。后继处保留 J 生成的真实程序，
原载荷与 J 在任意扩张环境仍可用同一地址分别读取。 -/
namespace IIR.Counting
open Write
open Ordinary (Eval eval_app eval_bound eval_call eval_const eval_lam eval_pi)
open Realize (call_first code)
noncomputable section
variable {A : Type} {m : Machine A} (h : m.Exact)
  {d : Nat} {e x y z : A}

open Realize (G G₁ W J G_at G_end W_arg W_stop W_more)
open Schema (Present Later)

def machineIH (m : Machine A) (d : Nat) (e : A) (a : Term) (s : Step) (g : A) :=
  J m (G m (signatureCode m d e) (m.k₁ (actCode m d e a s))) (m.k₁ m.zero) g

def stepCtx (m : Machine A) (d : Nat) (e : A) (a : Term) (s : Step) (g : A) :=
  m.pair (stepEnv m e g) (m.pair (machineIH m d e a s g) m.zero)

variable (a : Term) (s : Step)

include h

theorem run_zero (d : Nat) (e : A) :
    m.ap (recursive m d e a s) (startPayload m) =
      Eval m (d+3) (m.pair (baseEnv m e) m.zero) a := by
  have k (r : A) : m.ap (W m (signatureCode m d e) r (signatureCode m d e)) (startPayload m)
      = some m.zero :=
    (W_arg h _ r _ _ (eval_either_zero h d e)).trans (W_stop h ..)
  rw [recursive,G_end h (m.kxy ..) (act_zero h a s d e) (k _),bundle_run _ _ _ _ h]

theorem run_next (d : Nat) (e g : A) :
    m.ap (recursive m d e a s) (morePayload m g) =
      Eval m (d+3) (stepCtx m d e a s g)
        (s (valAt (bound (d+1))) (valAt (bound (d+2)))) := by
  have k (r : A) : m.ap (W m (signatureCode m d e) r (signatureCode m d e)) (morePayload m g)
      = some (m.pair (J m r (m.k₁ m.zero) g) m.zero) := by
    unfold morePayload signatureCode
    rw [W_arg h _ _ _ _ (eval_either_next h d e),nextCode]
    exact W_more h _ _ _ _ _ (tail_run h _ _ _) (W_stop h ..)
  rw [recursive,G_end h (m.kxy ..) (act_next h a s d e g) (k _),bundle_run _ _ _ _ h]
  rfl

theorem machineIH_at {g : A} (k : m.ap g m.zero = some x)
    (j : m.ap (recursive m d e a s) x = some y) :
    m.ap (machineIH m d e a s g) m.zero = some y :=
  Realize.J_more h (m.kxy ..) (G_at h ..) k j

theorem first_read {g : A} (k : m.ap g m.zero = some x) :
    Present m (d+3) (stepCtx m d e a s g) (valAt (bound (d+1))) x := by
  constructor
  intro i r l
  exact eval_step_at h (((Present.last h).next _).get l) k

theorem second_read {g : A} (k : m.ap g m.zero = some x)
    (j : m.ap (recursive m d e a s) x = some y) :
    Present m (d+3) (stepCtx m d e a s g) (valAt (bound (d+2))) y := by
  constructor
  intro i r l
  exact eval_step_at h ((Present.last h).get l) (machineIH_at h a s k j)

omit h in
theorem base_later (m : Machine A) (d : Nat) (e : A) :
    Later m d e (d+3) (m.pair (baseEnv m e) m.zero) :=
  .more (.more (.more .here _) _) _

omit h in
theorem step_later (m : Machine A) (d : Nat) (e : A) (g : A) :
    Later m d e (d+3) (stepCtx m d e a s g) :=
  .more (.more (.more .here _) _) _

end
end IIR.Counting

end

section
/-! 开放实参的解释仅固定代表的数字，允许每次扩张更换载荷。
在固定递归程序处，有界地询问一行中所有可能载荷的计算。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

open Write Ordinary Schema

def Represents (d : Nat) (e : Digits M w) (t : Term) (n : Digits M w) : Prop :=
  ∀ {k y}, Later (machine f) d e k y → ∃ u, Eval (machine f) k y t = some u ∧ Num f n u

variable {f} {d i : Nat} {e x y n : Digits M w} {t : Term}

theorem Represents.now (h : Represents f d e t n) :
    ∃ u, Eval (machine f) d e t = some u ∧ Num f n u := h .here

theorem Represents.later (h : Represents f d e t n) (l : Later (machine f) d e i x) :
    Represents f i x t n := fun a => h (l.extend a)

theorem constant_rep (h : Present (machine f) d e t x) (a : Num f n x) :
    Represents f d e t n := fun p => ⟨x,h.get p,a⟩

theorem Represents.next (u : Represents f d e t n) :
    Represents f d e (Counting.next t) ((machine f).succ n) := by
  intro k y a
  obtain ⟨z,p,l⟩ := u (.more a (machine f).zero)
  refine ⟨_,eval_next (exactMachine f) _ _ _,(num_next f).mpr ⟨_,z,rfl,?_,l⟩⟩
  rw [bundle_run _ _ _ _ (exactMachine f)]
  exact p

variable (f)
def ProgramLine (p : Digits M w) (r : Digits M w → Digits M w) (i : Digits M w) :=
  ∀ x, Num f i x → ∃ y, (machine f).ap p x = some y ∧ Num f (r i) y

theorem program_line (p : Digits M w) {r : Digits M w → Digits M w}
    (q : Basic (actual f) r) : Basic (actual f) (ProgramLine f p r) := by
  apply Seen.lam
  intro X s π _ i b
  unfold ProgramLine
  apply Seen.all
  apply Seen.imp
  · exact ((((num_basic f).any s).use b).down).use (Seen.new _ _)
  have k := ((num_basic f).any s).use ((q.any s).use b)
  apply Seen.ex
  exact ((Seen.fixed _ p).act (Seen.new s _).down (Seen.new _ _)).and
    (k.down.down.use (Seen.new _ _))

theorem run_basic {k} (p : PR (k+1)) (v : Fin k → Digits M w) :
    Basic (actual f) (fun i => f.arithmetic.run p (cons i v)) := by
  apply Seen.lam
  intro X s π _ i b
  constructor
  show Named s (fun x => f.arithmetic.run p (cons (i x) v))
  exact f.first_name p v (p := i) b.ok

end
end IIR.Counting

end

section
/-! 先固定环境和程序，再作模型中的数字归纳。
对每次输入，下一步可重新求值其所有尾参。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

open Write Ordinary Schema
variable {f} {d : Nat} {e : Digits M w} {a : Term} {s : Step}
  {r : Digits M w → Digits M w}

def Progress (f : Frame M w) (d : Nat) (e : Digits M w) (s : Step)
    (r : Digits M w → Digits M w) :=
  ∀ {n i y t u}, Later (machine f) d e i y →
    Represents f i y t n → Represents f i y u (r n) →
    Represents f i y (s t u) (r ((machine f).succ n))

theorem Progress.later (h : Progress f d e s r) {i y} (b : Later (machine f) d e i y) :
    Progress f i y s r := fun l => h (b.extend l)

theorem program (b : Basic (actual f) r)
    (z : Represents f d e a (r (machine f).zero)) (w : Progress f d e s r) :
    ∀ n, ProgramLine f (recursive (machine f) d e a s) r n := by
  refine num_induction f (program_line f _ b) ?_ ?_
  · intro x u
    obtain rfl := (num_zero f).mp u
    erw [run_zero (exactMachine f) a s d e]
    exact z (base_later (machine f) d e)
  intro i ih x p
  obtain ⟨g,y,rfl,l,k⟩ := (num_next f).mp p
  obtain ⟨v,t,q⟩ := ih _ k
  erw [run_next (exactMachine f) a s d e g]
  exact Represents.now (w (step_later a s (machine f) d e g)
    (constant_rep (first_read (exactMachine f) a s l) k) (constant_rep (second_read (exactMachine f) a s l t) q))

theorem represents_recurse {n : Digits M w} {t : Term} (b : Basic (actual f) r)
    (z : Represents f d e a (r (machine f).zero)) (w : Progress f d e s r)
    (u : Represents f d e t n) :
    Represents f d e (recurse a s t) (r n) := by
  intro i y l
  obtain ⟨x,h,v⟩ := u l
  rw [recursor_at (exactMachine f) a s h]
  exact program b (z.later l) (w.later l) n x v

end
end IIR.Counting

end

section
/-! 语法按外部固定的原始递归表达式展开。每次 .prec 的
内部递归都在原模型的全数字域中证明，无需标准数假设。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

open Write Ordinary Schema

theorem interpret_rep {n} (q : PR n) {d : Nat} {e : Digits M w}
    (ρ : Fin n → Term) (xs : Fin n → Digits M w)
    (r : ∀ i, Represents f d e (ρ i) (xs i)) :
    Represents f d e (interpret q ρ) (f.arithmetic.run q xs) := by
  induction q generalizing d e with
  | null =>
    rw [interpret,f.arithmetic.null]
    exact fun _ => ⟨_,eval_zero (exactMachine f) _ _,(num_zero f).mpr rfl⟩
  | next =>
    rw [interpret,f.arithmetic.next]
    exact Represents.next (r 0)
  | var i =>
    rw [interpret,f.arithmetic.var]
    exact r i
  | comp p q hp hq =>
    rw [interpret,f.arithmetic.comp]
    exact hp _ _ fun i => hq i _ _ r
  | @prec n z s hz hs =>
    let v : Fin n → Digits M w := fun i => xs i.succ
    rw [interpret,← vec_eta xs]
    intro d' e' d₀
    refine represents_recurse (run_basic f (.prec z s) v) ?_ ?_ (r 0) d₀
    · change Represents f d e _ (f.arithmetic.run (.prec z s) (cons f.arithmetic.zero v))
      rw [f.arithmetic.base]
      exact hz _ v (fun i => r i.succ)
    intro k u y t j a c p
    change Represents f u y _ (f.arithmetic.run (.prec z s) (cons (f.arithmetic.succ k) v))
    rw [f.arithmetic.step]
    apply hs
    intro i
    cases i using Fin.cases with
    | zero => exact c
    | succ i =>
      cases i using Fin.cases with
      | zero => exact p
      | succ i => exact Represents.later (r i.succ) a

end
end IIR.Counting

end

section
/-! 在有见证的实际旧段里取首次命中。成员归纳限于一张已有履历上有界可表达的条件。
即使母模型从外部看不良基，结论仍给一个模型内序数。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {F : Operator (Digits M w)} {a i j : D} {z : Digits M w}
variable {G : D → (Digits M w → Prop) → Prop}
variable (f : Frame M w)

include f in
theorem Bounded.firstWhere (v : Bounded M w F) (e : Origin.Ordinal M a)
    (g : Question M w G) (l : ∃ i, M.mem i a ∧ G i (U M F i)) :
    ∃ i, M.mem i a ∧ G i (U M F i) ∧ ∀ j, M.mem j i → ¬ G j (U M F j) := by
  obtain ⟨R,r⟩ := v.records f a e
  let B i := M.mem i a → ¬G i (Prior M R i)
  have b : Express M .bounded (Scope.one id) B := by
    unfold B
    apply Express.imp (Express.mem (Scope.only _) (Scope.const _ _))
    apply Express.not
    exact g (Scope.only _) (priorE f.ext (Scope.const _ _) (Scope.only _))
  apply Classical.byContradiction
  intro bad
  have all : ∀ i, B i := by
    apply b.induction f.kp
    intro i ih p q
    rw [(r.below e p).prior f (e.lower p)] at q
    apply bad
    refine ⟨i,p,q,?_⟩
    intro j u
    have m := e.1 _ p _ u
    rw [← (r.below e m).prior f (e.lower m)]
    exact ih j u m
  obtain ⟨i,m,q⟩ := l
  rw [← (r.below e m).prior f (e.lower m)] at q
  exact all i m q

structure First (M : Model D) {w : D} (F : Operator (Digits M w))
    (z : Digits M w) (i : D) : Prop where
  ord : Origin.Ordinal M i
  new : F (U M F i) z
  absent : ¬ U M F i z

include f in
theorem Bounded.first (v : Bounded M w F) (e : Origin.Ordinal M a) (u : U M F a z) :
    ∃ i, M.mem i a ∧ First M F z i := by
  have g : Question M w (fun _ R => F R z) := by
    intro X s i R _ r
    exact v r (i := fun _ => z) (Named.of_var f.ext (Scope.const _ _))
  obtain ⟨i,p,q,n⟩ := v.firstWhere f e (G := fun _ R => F R z) g ((v.stage f e z).mp u)
  refine ⟨i,p,e.lower p,q,?_⟩
  intro b
  obtain ⟨j,m,c⟩ := (v.stage f (e.lower p) z).mp b
  exact n j m c

include f in
theorem First.before (h : First M F z i) (v : Bounded M w F)
    (e : Origin.Ordinal M j) : U M F j z ↔ M.mem i j := by
  constructor
  · intro p
    rcases Origin.compare f.kp f.ext i j h.ord e with a|rfl|a
    · exact a
    · exact (h.absent p).elim
    · exact (h.absent (v.later f h.ord a p)).elim
  · exact fun a => (v.stage f e z).mpr ⟨i,a,h.new⟩

end
end IIR.Epoch

end
