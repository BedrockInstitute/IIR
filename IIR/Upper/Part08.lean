import IIR.Upper.Part07

set_option autoImplicit false

section
/-! 消去程序。程序体收到尚未调用的核以及根、代数、实际指标，
生成 G 的闭包并传给 W。在任意 z 上先得到程序 G₁。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

namespace Eliminate

def self := hold m m.left (leftOf m m.right)
def table := m.thenRun
  (m.push (m.push (Inspect.data m) (self m)) (Inspect.data m)) (pW m)
def action := m.s₂ (Inspect.current m) (Inspect.arg m)
def body := m.s₂ (m.s₂ (m.thenRun m.left (action m)) m.right)
                  (m.s₂ (m.thenRun m.left (table m)) m.right)

def kernel := loop m (m.close (body m))

end Eliminate

def G (S H : A) := m.curry (Eliminate.kernel m) (m.pair S H)
def G₁ (S H z : A) :=
  m.curry (Eliminate.body m) (Inspect.env m (Eliminate.kernel m) S H z)
def pG := m.close (Eliminate.kernel m)

theorem pG_at (S H : A) : m.ap (pG m) (m.pair S H) = some (G m S H) := m.closure ..

namespace Eliminate

theorem self_at (S H z : A) :
    m.ap (self m) (Inspect.env m (kernel m) S H z) = some (G m S H) :=
  hold_at (Inspect.self_at ..) (read_left (m.snd (kernel m) (m.pair (m.pair S H) z)))

theorem table_at (S H z : A) :
    m.ap (table m) (Inspect.env m (kernel m) S H z) = some (W m S (G m S H) S) :=
  m.sxyz (m.kxy ..)
    (push_at (push_at (Inspect.data_at ..) (self_at ..)) (Inspect.data_at ..)) (pW_at ..)

theorem action_run {m : Machine A} (h : m.Exact) (S H z : A) :
    m.ap (action m) (Inspect.env m (kernel m) S H z) = m.ap H z :=
  app_at h (Inspect.current_at ..) (Inspect.arg_at ..)

end Eliminate

variable {m} (h : m.Exact)
include h

theorem G_at (S H z : A) : m.ap (G m S H) z = some (G₁ m S H z) := by
  rw [G,h.curried,Eliminate.kernel,loop_at h,m.closure]
  rfl

theorem G_run (S H z x : A) : m.ap (G₁ m S H z) x =
    m.call (give m (m.ap H z) x) (m.ap (W m S (G m S H) S) x) := by
  rw [G₁,h.curried,Eliminate.body,h.apply,h.apply,h.seq,m.fst,Option.bind_some,
      Eliminate.action_run h,m.snd,call_value,h.apply,h.seq,m.fst,Option.bind_some,
      Eliminate.table_at,m.snd,call_first]

theorem G_end {S H z x u k w : A} (s : m.ap H z = some u) (t : m.ap u x = some k)
    (e : m.ap (W m S (G m S H) S) x = some w) :
    m.ap (G₁ m S H z) x = m.ap k w := by
  rw [G_run h,s,give_some,t,e,call_first]

end IIR.Realize

end

section
/-! 消去在 S 后接受动机和代数。普通版的常值提升与零指标
都在程序内生成，带指标版按原调用等待 z。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def handler : Shape → A → A
  | .plain, b => m.k₁ b
  | .indexed _, b => b

def elimAction : Shape → A
  | .plain => m.thenRun (m.push m.left (m.thenRun m.right m.k))
      (m.thenRun (pG m) (fill m m.zero))
  | .indexed _ => pG m

def elimCore (p : Shape) := m.thenRun (two m (elimAction m p)) m.k
def elimAt (p : Shape) (S : A) := two₁ m (elimAction m p) S
def elim (p : Shape) := dropIO m p (elimCore m p)

theorem elim_signature (p : Shape) (S : A) :
    m.ap (elimCore m p) S = some (m.k₁ (elimAt m p S)) :=
  m.sxyz (m.kxy ..) (two_at ..) (m.kx _)

theorem elim_motive (p : Shape) (S P : A) :
    m.ap (m.k₁ (elimAt m p S)) P = some (elimAt m p S) := m.kxy ..

variable {m} (h : m.Exact)
include h

theorem elim_indexed (k : Nat) (S b : A) :
    m.ap (elimAt m (.indexed k) S) b = some (G m S b) := by
  rw [elimAt,two_end h,elimAction,pG_at]

theorem elim_plain (S b : A) :
    m.ap (elimAt m .plain S) b = some (G₁ m S (m.k₁ b) m.zero) := by
  rw [elimAt,two_end h,elimAction,h.seq,h.push,h.seq,m.fst,m.snd,Option.bind_some,m.kx]
  change m.ap (m.thenRun (pG m) (fill m m.zero)) (m.pair S (m.k₁ b)) = _
  rw [h.seq,pG_at,Option.bind_some,fill_at h,G_at h]

end IIR.Realize

end

section
/-! 对每个对象常项指定实际闭程序。宇宙和 Π 采用地址表的标签。
本件给出计算语义，尚未提供每个常项的关系保持证。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def code : Symbol → A
  | .sigma _ _ => sigma m
  | .pair _ _ => pair m
  | .fst _ _ => fst m
  | .snd _ _ => snd m
  | .unit _ => unit m
  | .star _ => star m
  | .bool => bool m
  | .yes => yes m
  | .no => no m
  | .cases _ => cases m
  | .eq _ => eq m
  | .refl _ => refl m
  | .path _ _ => path m
  | .sig r => sig m r.i r.shape
  | .stop r => stop m r.shape
  | .arg r => arg m r.shape
  | .recField r => recField m r.shape
  | .fold r _ => fold m r.shape
  | .fam r => markedFam m r.shape
  | .intro r => intro m r.shape
  | .out r => out m r.shape
  | .elim r _ => elim m r.shape

def language : Language A where
  toMachine := m
  univ := Table.tower m
  piTag := Table.label m 1
  sym := code m

theorem closed (s : Symbol) (r : A) :
    (language m).eval (.const s) r = some (code m s) := (language m).decl ..

variable {m} (h : m.Exact)
include h

theorem eval_app (r : A) (t u : Expr) :
    (language m).eval (.app t u) r =
      m.call ((language m).eval t r) ((language m).eval u r) :=
  Language.app (L := language m) h t u r

end IIR.Realize

end

section
/-! 直接对由 Write 生成的表达式解释 Π。类型项两边允许
不同环境，纤维检查只读取相关实参。 -/
namespace IIR.Ordinary
open Table
variable {A : Type} {m : Machine A} {T : A → Prop} {p : Rules A} {n : Nat}
  {R : Relation A} {S : A → A → Relation A} {x y : A}
  {l r : Option A}

open Write

def Form (m : Machine A) (T : A → Prop) (d : Nat) (x y : A)
    (a : Term) (R : Relation A) :=
  Describes m T ((Realize.language m).eval (a d) x) ((Realize.language m).eval (a d) y) R

def Eval (m : Machine A) (d : Nat) (x : A) (a : Term) :=
  (Realize.language m).eval (a d) x

variable {a b : Term} {d : Nat}

theorem eval_app (h : m.Exact) :
    Eval m d x (a ⬝ b) = m.call (Eval m d x a) (Eval m d x b) :=
  Realize.eval_app h ..

theorem eval_lam (b : Term → Term) :
    Eval m d x (lam b) =
      some (m.curry ((Realize.language m).compile (b (bound d) (d+1))) x) :=
  Language.abs ..

theorem eval_bound (x v : A) (d : Nat) :
    Eval m (d+1) (m.pair x v) (bound d) = some v := by
  have f : bound d (d+1) = .q := by unfold bound; rw [Nat.add_sub_cancel_left]; rfl
  unfold Eval
  rw [f]
  exact Language.last ..

theorem eval_older (h : m.Exact) {i : Nat} (u : i < d) (v : A) :
    Eval m (d+1) (m.pair x v) (bound i) = Eval m d x (bound i) := by
  unfold Eval bound
  rw [show d + 1 - i - 1 = (d - i - 1) + 1 by omega]
  exact Language.weak (L := Realize.language m) h .. 

theorem eval_const (s : Symbol) :
    Eval m d x (C s) = some (Realize.code m s) := Realize.closed ..

theorem eval_U (i : Nat) :
    Eval m d x (U i) = some (tower m i) := Language.level ..

theorem eval_call {u v : A} (h : m.Exact) (e : Eval m d x a = some u)
    (f : Eval m d x b = some v) : Eval m d x (a ⬝ b) = m.ap u v := by
  rw [eval_app h,e,f,Realize.call_first]

theorem eval_pi (h : m.Exact) (b : Term → Term) :
    Eval m d x (pi a b) = (Eval m d x a).map
      (fun c => Table.arrow m c (m.curry ((Realize.language m).compile (b (bound d) (d+1))) x)) :=
  Language.prod (L := Realize.language m) h .. 

namespace Form

theorem intro (q : Describes m T (Eval m d x a) (Eval m d y a) R) :
    Form m T d x y a R := q

theorem read (q : Form m T d x y a R) :
    Describes m T (Eval m d x a) (Eval m d y a) R := q

theorem per (q : Form m T d x y a R) (s : Checks m p n T) : Per R := q.read.per s

theorem rev (q : Form m T d x y a R) : Form m T d y x a R := q.read.rev

theorem prod (h : m.Exact) (s : Checks m p n T)
    {b : Term → Term} (dom : Form m T d x y a R)
    (cod : ∀ u v, R u v →
      Form m T (d+1) (m.pair x u) (m.pair y v) (b (bound d)) (S u v)) :
    Form m T d x y (pi a b) (All m R S) := by
  apply intro
  rw [eval_pi h,eval_pi h]
  apply Describes.product s dom.read
  intro u v t
  rw [h.curried,h.curried]
  exact cod _ _ t

theorem level (s : Checks m p n T) {i : Nat} (h : i < n) :
    Form m T d x y (U i) (Q m T (tower m i)) := by
  apply intro
  rw [eval_U,eval_U]
  exact Describes.self ((s.below i).mpr h)

end Form

end IIR.Ordinary

end

section
/-! 逐项运行普通 IR 数字的实际签名。递归尾题总返回 done，
闭包保留绑定深度和环境，因而可用于原始开放项。 -/
namespace IIR.Counting
open Write
open Ordinary (Eval eval_app eval_bound eval_call eval_const eval_lam eval_pi)
open Realize (call_first code)
noncomputable section
variable {A : Type} {m : Machine A} (h : m.Exact)
  {d : Nat} {e x y z : A}

def bundle (m : Machine A) (d : Nat) (e : A) (b : Term → Term) :=
  m.curry ((Realize.language m).compile (b (bound d) (d+1))) e

theorem bundle_eval (m : Machine A) (d : Nat) (e : A) (b : Term → Term) :
    Eval m d e (lam b) = some (bundle m d e b) := eval_lam b

theorem bundle_run (b : Term → Term) (x : A) (d : Nat) (e : A) (h : m.Exact) :
    m.ap (bundle m d e b) x = Eval m (d+1) (m.pair e x) (b (bound d)) :=
  h.curried ..

def seed (m : Machine A) := Table.stopAt m m.zero m.zero
def tailCode (m : Machine A) (d : Nat) (e : A) := bundle m d e (fun _ => done)
def nextCode (m : Machine A) (d : Nat) (e : A) :=
  Table.recAt m (Table.pt m) (m.k₁ m.zero) (tailCode m d e)
def signatureCode (m : Machine A) (d : Nat) (e : A) :=
  Table.argAt m (Table.two m) (bundle m d e either)
def numberCode (m : Machine A) (d : Nat) (e : A) :=
  Table.family m (Table.plainKey m (signatureCode m d e)) m.zero

include h

theorem eval_done (d : Nat) (e : A) : Eval m d e done = some (seed m) := by
  change Eval m d e (C (.stop _) ⬝ unit 0 ⬝ star 0) = _
  simp only [plain,unit,star,eval_app h,eval_const,code,call_first,Realize.stop,
    Realize.drop_one,Realize.stop_plain h]
  rfl

theorem tail_run (d : Nat) (e x : A) : m.ap (tailCode m d e) x = some (seed m) := by
  rw [tailCode,bundle_run _ _ _ _ h,eval_done h]

theorem eval_branch (d : Nat) (e : A) : Eval m d e branch = some (nextCode m d e) := by
  change Eval m d e (C (.recField _) ⬝ unit 0 ⬝ unit 0 ⬝ lam (fun _ => done)) = _
  simp only [plain,unit,eval_app h,eval_const,code,call_first,Realize.recField,
    Realize.drop_one,Realize.rec_plain h,bundle_eval,Realize.rec_end h]
  rfl

theorem eval_signature (d : Nat) (e : A) :
    Eval m d e signature = some (signatureCode m d e) := by
  change Eval m d e (C (.arg _) ⬝ unit 0 ⬝ C .bool ⬝ lam either) = _
  simp only [plain,unit,eval_app h,eval_const,code,call_first,Realize.arg,
    Realize.drop_one,Realize.arg_at,bundle_eval,Realize.arg_end h]
  rfl

theorem eval_numbers (d : Nat) (e : A) : Eval m d e ℕᵢ = some (numberCode m d e) := by
  change Eval m d e (C (.fam _) ⬝ unit 0 ⬝ signature) = _
  simp only [plain,unit,eval_app h,eval_const,code,call_first,Realize.markedFam_plain,
    eval_signature h,Realize.markedFam_plain_end h]
  rfl

theorem eval_either_zero (d : Nat) (e : A) :
    m.ap (bundle m d e either) m.zero = some (seed m) := by
  rw [bundle_run _ _ _ _ h]
  simp only [either,eval_app h,eval_const,code,call_first,Realize.cases_at,
    Realize.cases_left,Realize.cases_right,eval_done h,eval_branch h,eval_bound,bundle_eval,
    m.zcase]

theorem eval_either_next (d : Nat) (e : A) :
    m.ap (bundle m d e either) (m.succ m.zero) =
      some (nextCode m (d+1) (m.pair e (m.succ m.zero))) := by
  rw [bundle_run _ _ _ _ h]
  simp only [either,eval_app h,eval_const,code,call_first,Realize.cases_at,
    Realize.cases_left,Realize.cases_right,eval_done h,eval_branch h,eval_bound,bundle_eval,
    m.scase]

end
end IIR.Counting

end

section
/-! 原数字构造子和其真实二级配对。旧值字段由环境生成，
只有应用到单位后才读取传入的开放项。 -/
namespace IIR.Counting
open Write
open Ordinary (Eval eval_app eval_bound eval_call eval_const eval_lam eval_pi)
open Realize (call_first code)
noncomputable section
variable {A : Type} {m : Machine A} (h : m.Exact)
  {d : Nat} {e x y z : A}

def startPayload (m : Machine A) := m.pair m.zero m.zero
def morePayload (m : Machine A) (g : A) :=
  m.pair (m.succ m.zero) (m.pair g m.zero)

include h

theorem eval_entry {u : Term} (a : Eval m d e u = some x) :
    Eval m d e (plain.intro signature (star 0) u) = some x := by
  change Eval m d e (C (.intro _) ⬝ unit 0 ⬝ signature ⬝ u) = _
  simp only [plain,unit,eval_app h,eval_const,code,call_first,Realize.intro,Realize.drop_one,
    Realize.intro_plain,Realize.intro_end,eval_signature h,a]

theorem eval_payload {u v : Term} (a : Eval m d e u = some x) (b : Eval m d e v = some y) :
    Eval m d e (choices.pair u v) = some (m.pair x y) := by
  change Eval m d e (C (.pair 0 0) ⬝ C .bool ⬝ lam entry ⬝ u ⬝ v) = _
  simp only [eval_app h,eval_const,code,call_first,bundle_eval,Realize.pair_at,
    Realize.pair_next,Realize.pair_left,Realize.pair_end,a,b]

theorem eval_zero (d : Nat) (e : A) :
    Eval m d e zero = some (startPayload m) := by
  apply eval_entry h
  exact eval_payload h (eval_const .yes) (eval_const (.star 0))

theorem eval_next (d : Nat) (e : A) (u : Term) :
    Eval m d e (next u) = some (morePayload m (bundle m d e (fun _ => u))) := by
  apply eval_entry h
  refine eval_payload h (eval_const .no) ?_
  simp only [step,SumTy.pair,Write.arrow,unit,star,eval_pi h,eval_app h,eval_const,code,
    call_first,bundle_eval,Option.map_some,Realize.pair_at,Realize.pair_next,
    Realize.pair_left,Realize.pair_end,Realize.star]

theorem eval_step_fst {g t : A} {u : Term}
    (a : Eval m d e u = some (m.pair g t)) :
    Eval m d e (step.fst u) = some g := by
  simp only [step,SumTy.fst,Write.arrow,unit,eval_pi h,eval_app h,eval_const,code,
    call_first,bundle_eval,Option.map_some,Realize.fst_at,Realize.fst_next,Realize.fst_end,a]

theorem eval_step_at {g t v : A} {u : Term}
    (a : Eval m d e u = some (m.pair g t)) (b : m.ap g m.zero = some v) :
    Eval m d e (step.fst u ⬝ star 0) = some v := by
  rw [star,eval_call h (eval_step_fst h a) (eval_const (.star 0))]
  exact b

end
end IIR.Counting

end

section
/-! 数字消去所用的实际程序。把三个局部 λ 分别保留，
以便在后继分枝将旧数字和递归结果放入不同的参数位置。 -/
namespace IIR.Counting
open Write
open Ordinary (Eval eval_app eval_bound eval_call eval_const eval_lam eval_pi)
open Realize (call_first code)
noncomputable section
variable {A : Type} {m : Machine A} (h : m.Exact)
  {d : Nat} {e x y z : A}

abbrev Step := Term → Term → Term
def action (z : Term) (s : Step) (x : Term) :=
  C (.cases 0) ⬝ lam result ⬝ first z ⬝ more s ⬝ choices.fst x ⬝ choices.snd x
def actCode (m : Machine A) (d : Nat) (e : A) (z : Term) (s : Step) :=
  bundle m d e (action z s)
def recursive (m : Machine A) (d : Nat) (e : A) (z : Term) (s : Step) :=
  Realize.G₁ m (signatureCode m d e) (m.k₁ (actCode m d e z s)) m.zero

def valAt (x : Term) := step.fst x ⬝ star 0
def branchBody (s : Step) (x k : Term) := s (valAt x) (valAt k)
def localEnv (m : Machine A) (e x y : A) := m.pair (m.pair e x) y
def baseEnv (m : Machine A) (e : A) := localEnv m e (startPayload m) m.zero
def stepEnv (m : Machine A) (e g : A) := localEnv m e (morePayload m g) (m.pair g m.zero)

variable (a : Term) (s : Step)

theorem eval_alg (d : Nat) (e : A) :
    Eval m d e (alg a s) = some (actCode m d e a s) :=
  bundle_eval ..

include h

theorem eval_recursor (d : Nat) (e : A) :
    Eval m d e (plain.elim 0 signature motive (alg a s)) = some (recursive m d e a s) := by
  change Eval m d e (C (.elim _ 0) ⬝ unit 0 ⬝ signature ⬝ motive ⬝ alg a s) = _
  simp only [plain,unit,motive,eval_app h,eval_const,code,call_first,Realize.elim,
    Realize.drop_one,eval_signature h,Realize.elim_signature,bundle_eval,Realize.elim_motive,
    eval_alg,Realize.elim_plain h]
  rfl

theorem recursor_at {u : Term} (p : Eval m d e u = some x) :
    Eval m d e (recurse a s u) = m.ap (recursive m d e a s) x :=
  eval_call h (eval_recursor h a s d e) p

theorem act_zero (d : Nat) (e : A) :
    m.ap (actCode m d e a s) (startPayload m) =
      some (bundle m (d+2) (baseEnv m e) (fun _ => a)) := by
  rw [actCode,bundle_run _ _ _ _ h]
  simp only [action,choices,SumTy.fst,SumTy.snd,first,more,Write.bool,
    startPayload,eval_app h,eval_const,code,call_first,Realize.fst_at,Realize.fst_next,
    Realize.fst_end,Realize.snd_at,Realize.snd_next,Realize.snd_end,bundle_eval,
    eval_bound,Realize.cases_at,Realize.cases_left,Realize.cases_right,m.zcase]
  rw [bundle_run _ _ _ _ h,bundle_eval]
  rfl

theorem act_next (d : Nat) (e g : A) :
    m.ap (actCode m d e a s) (morePayload m g) =
      some (bundle m (d+2) (stepEnv m e g) (branchBody s (bound (d+1)))) := by
  rw [actCode,bundle_run _ _ _ _ h]
  simp only [action,choices,SumTy.fst,SumTy.snd,first,more,Write.bool,
    morePayload,eval_app h,eval_const,code,call_first,Realize.fst_at,Realize.fst_next,
    Realize.fst_end,Realize.snd_at,Realize.snd_next,Realize.snd_end,bundle_eval,
    eval_bound,Realize.cases_at,Realize.cases_left,Realize.cases_right,m.scase]
  rw [bundle_run _ _ _ _ h,bundle_eval]
  rfl

end
end IIR.Counting

end

section
/-! Π 外延证据接回实际世界的任意上下文。常项用自相关，
判断等式两端可直接从实参列的关系取得。 -/
namespace IIR.Ordinary
open Table
variable {A : Type} {m : Machine A} {T : A → Prop} {p : Rules A} {n : Nat}
  {R : Relation A} {S : A → A → Relation A} {x y : A}
  {l r : Option A}

open Write

theorem relate_lam (h : m.Exact) {a b : Term → Term} {d : Nat}
    (f : ∀ u v, R u v →
      LiftRel (S u v) (Eval m (d+1) (m.pair x u) (a (bound d)))
        (Eval m (d+1) (m.pair y v) (b (bound d)))) :
    LiftRel (All m R S) (Eval m d x (lam a)) (Eval m d y (lam b)) := by
  rw [eval_lam,eval_lam,lifted]
  intro u v q
  rw [h.curried,h.curried]
  exact f u v q

section
open SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact)

abbrev target := s.world h (Realize.code m)

theorem form_equal {a t u : Term}
    (f : ∀ x y, ∃ r, Form m T 0 x y a r ∧
      LiftRel r (Eval m 0 x t) (Eval m 0 y u))
    (Γ : Ctx) : (target s h).Equal Γ (run t) (run u) (run a) := by
  constructor
  · intro x y _
    obtain ⟨_,d,v⟩ := f x y
    obtain ⟨i,_,e,_,_,rfl⟩ := d.read
    exact ⟨i,e,v⟩
  · intro x y _
    obtain ⟨_,d,v⟩ := f y x
    obtain ⟨i,_,e,_,_,rfl⟩ := d.rev.read
    obtain ⟨i',j',a',b',w'⟩ := v
    exact ⟨i,e,j',i',b',a',s.checks.symmetry w'⟩

theorem constant {b : Symbol} {R : Relation (Digits M w)}
    (f : ∀ x y, Form m T 0 x y b.schema R)
    (g : R (Realize.code m b) (Realize.code m b)) (Γ : Ctx) :
    (target s h).Equal Γ (.const b) (.const b) b.type := by
  apply form_equal s h (a := b.schema) (t := C b) (u := C b)
  intro x y
  exact ⟨R,f x y,_,_,eval_const _,eval_const _,g⟩

theorem equation {r : Rule} {R : Relation (Digits M w)}
    (f : ∀ x y, Form m T 0 x y r.law.ty R)
    (g : ∀ x y, LiftRel R (Eval m 0 x r.law.lhs) (Eval m 0 y r.law.rhs))
    (Γ : Ctx) : (target s h).trueAt (r.law.goal Γ) :=
  form_equal s h (a := r.law.ty) (t := r.law.lhs) (u := r.law.rhs)
    (fun x y => ⟨_,f x y,g x y⟩) Γ

end

end IIR.Ordinary

end

section
/-! 宇宙中的关联码在末表给同一外延。和码回到两层的较大者，
等同码保留原层。 -/
namespace IIR.Ordinary
open Table
variable {A : Type} {m : Machine A} {T : A → Prop} {p : Rules A} {n : Nat}
  {R : Relation A} {S : A → A → Relation A} {x y : A}
  {l r : Option A}

abbrev Univ (m : Machine A) (T : A → Prop) (i : Nat) := Q m T (tower m i)
abbrev Maps (m : Machine A) (R S : Relation A) := All m R fun _ _ => S
abbrev Family (m : Machine A) (T : A → Prop) (a : A) (i : Nat) :=
  Maps m (Q m T a) (Univ m T i)

def Through (m : Machine A) (T : A → Prop) (l : Option A) : Relation A :=
  fun x y => ∃ a, l = some a ∧ Q m T a x y

theorem Describes.through (d : Describes m T l r R) : Through m T l = R := by
  obtain ⟨_,_,e,_,_,rfl⟩ := d
  funext u v
  simp [Through,e]

theorem path_eq (s : Checks m p n T) {a c x' y' : A} (t : TypeEq m T a c)
    (u : Q m T a x x') (v : Q m T a y y') :
    TypeEq m T (path m a x y) (path m c x' y') := by
  have g := s.sound t.1
  have l := s.closed.path t.1 (g.left u) (g.left v)
  have r := s.closed.path t.2.1 (t.2.2 ▸ g.right u) (t.2.2 ▸ g.right v)
  refine ⟨l,r,?_⟩
  rw [(s.origin.correct.identity _ _ _ l).2.2.2,(s.origin.correct.identity _ _ _ r).2.2.2]
  unfold Identity
  rw [← t.2.2]
  have e : Q m T a x y ↔ Q m T a x' y' :=
    ⟨fun h => g.comp (g.rev u) (g.comp h v), fun h => g.comp u (g.comp h (g.rev v))⟩
  rw [e]

open SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) {i j : Nat} {a c x y x' y' b d : Digits M w}
  {l r : Option (Digits M w)}
include s

theorem decode (t : Univ m T i a c) : TypeEq m T a c := by
  obtain ⟨_,_,j,k⟩ := s.lower i ((s.checks.below i).mp (s.checks.clean t))
  unfold Univ at t
  rw [k] at t
  exact Stable.eq j.stable t

theorem decode_lift (t : LiftRel (Univ m T i) l r) :
    Describes m T l r (Through m T l) := by
  obtain ⟨u,v,rfl,rfl,t⟩ := t
  have g := Describes.known (decode s t)
  rw [g.through]
  exact g

theorem use_family (t : Family m T a i b d) (e : Q m T a x y) :
    Describes m T (m.ap b x) (m.ap d y) (Fiber m T b x) :=
  decode_lift s (t _ _ e)

theorem encode_sum (l : max i j < n) (t : Univ m T i a c) (e : Family m T a j b d) :
    Univ m T (max i j) (sum m a b) (sum m c d) := by
  obtain ⟨_,v,_,z,k,o⟩ := s.align l (Nat.le_max_left ..) a c b d t (by
    intro x y r
    obtain ⟨u,w,f,g,p⟩ := e _ _ r
    exact ⟨_,_,f,g,s.subtype (Nat.le_max_right ..) l p⟩)
  unfold Univ
  rw [z]
  exact v.checks.sigmaForm k o

theorem encode_path (t : Univ m T i a c) (u : Q m T a x x') (v : Q m T a y y') :
    Univ m T i (path m a x y) (path m c x' y') := by
  obtain ⟨_,g,d,k⟩ := s.lower i ((s.checks.below i).mp (s.checks.clean t))
  unfold Univ at t ⊢
  rw [k] at t ⊢
  rw [← (d.stable t.1).2] at u v
  exact path_eq g.checks t u v

theorem encode_unit (l : i < n) : Univ m T i (pt m) (pt m) := by
  obtain ⟨_,g,_,k⟩ := s.lower i l
  unfold Univ
  rw [k]
  exact ⟨g.checks.closed.unit,g.checks.closed.unit,rfl⟩

theorem encode_bool (l : 0 < n) : Univ m T 0 (two m) (two m) := by
  obtain ⟨_,g,_,k⟩ := s.lower 0 l
  unfold Univ
  rw [k]
  exact ⟨g.checks.closed.bit,g.checks.closed.bit,rfl⟩

end IIR.Ordinary

end
