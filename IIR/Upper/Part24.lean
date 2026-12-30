import IIR.Upper.Part23

set_option autoImplicit false

section
/-! 终止判断式。实到终止值的左端展开一次折叠，
右端保留实际形状和实参。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def stop_body (l : Nat) (q : Write.Params) (t : Ops Term) :=
  q.ixLaw fun z => Write.bind (q.output z) fun o =>
    let u := q.stop z o
    ⟨t.pred ⬝ u,q.fold l t.pred t.stop t.arg t.recField ⬝ u,q.atIndex t.stop z ⬝ o⟩

theorem stop_eq (l : Nat) (r : Levels) :
    (Rule.stop r l).law = Arrange r l (stop_body l) := by
  rcases r with ⟨_ | i,j,k⟩ <;> rfl

open Realize
theorem stop_run (h : m.Exact) (r : Levels) (x : Ops A) (z o : A) :
    m.ap (run m r x) (stopAt m z o) = send m x.stop (atIx r.shape z [o]) := by
  unfold run
  cases r.shape with
  | plain => exact fold_plain_stop h ..
  | indexed k => exact fold_indexed_stop h ..

theorem stop_rhs (h : m.Exact) {d : Nat} {e i x y : A} {u v w : Term}
    (q : Write.Params) (a : Present m d e u i) (b : Present m d e v x) (c : Present m d e w y) :
    Eval m d e (q.atIndex u v ⬝ w) = send m i (atIx q.r.shape x [y]) := by
  unfold Write.Params.atIndex
  cases q.r.shape with
  | plain => exact Ordinary.eval_call h a.now c.now
  | indexed k =>
    simp only [Ordinary.eval_app h,a.now,b.now,c.now,Realize.call_first]
    rfl

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem check_stop (l : Nat) :
    Body (machine f) T n l (AtStop (machine f) T) (stop_body l) := by
  intro q d e e' I I' O O' t x y h z L R w
  unfold AtStop stop_body
  apply Checked.index s z
  intro i u v α a b k k' Z Z' j
  have p := z.later k k'
  apply Checked.bind (exactMachine f) s.checks (output_form s p j Z Z')
  intro o o' r
  have A := (p.left.next o).terminal (exactMachine f) (Z.next _)
    (fun g => (index_unique s z.args g j).1) (Present.last (exactMachine f))
  have B := (p.right.next o').terminal (exactMachine f) (Z'.next _)
    (fun g => (index_unique s z.args g j).2) (Present.last (exactMachine f))
  have r₀ := stop_head s g h z.args j r
  have L' := (L.later k).next o
  have R' := (R.later k').next o'
  constructor
  · exact return_form s L'.pred R'.pred w.pred A B r₀
  change LiftRel _ (Eval _ _ _ (_ ⬝ _)) (Eval _ _ _ (_ ⬝ _))
  rw [Ordinary.eval_call (exactMachine f) (L'.fold (p.left.next _) (exactMachine f) l).now A.now,
    stop_run (exactMachine f),stop_rhs (exactMachine f) q R'.stop (Z'.next _) (Present.last (exactMachine f))]
  exact (branches s g h z.args w.pred w.stop w.arg w.recField).stop a o b o' ⟨j,r⟩

theorem stop_law (a : r.top < n) (b : l < n) (Γ : Ctx) :
    (target s (exactMachine f)).trueAt ((Rule.stop r l).law.goal Γ) := by
  rw [stop_eq]
  exact check_law s g a b (check_stop s g l) Γ

end IIR.Schema

end

section
/-! 取得原始方程右端的实际 λ 闭包。左侧传递手写 delay，
右侧传递该闭包，直接满足依赖假设，不要求两闭包程序相等。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

open Realize

def resume (a b : Term) := lam fun x => a ⬝ (b ⬝ x)
def suspended (m : Machine A) (d : Nat) (e : A) (a b : Term) :=
  m.curry ((language m).compile ((a ⬝ (b ⬝ bound d)) (d+1))) e

theorem invoke_resume (m : Machine A) (d : Nat) (e : A) (a b : Term) :
    Eval m d e (resume a b) = some (suspended m d e a b) :=
  Ordinary.eval_lam ..

theorem force (h : m.Exact) {d : Nat} {e f u : A} {a b : Term}
    (s : Present m d e a f) (q : Present m d e b u) (x : A) :
    m.ap (suspended m d e a b) x = (m.ap u x).bind (m.ap f) := by
  unfold suspended
  rw [h.curried]
  change Eval m (d+1) (m.pair e x) (a ⬝ (b ⬝ bound d)) = _
  rw [Ordinary.eval_app h,(s.next _).now,
    Ordinary.eval_call h (q.next _).now (Ordinary.eval_bound ..)]
  rfl

theorem actual_section (h : m.Exact) {d : Nat} {e f u v w P : A} {t b : Term}
    {R : Relation A} {r : Levels} {I O : A}
    (s : Present m d e t f) (q : Present m d e b u)
    (a : Calls m R (Codes m T r I O) v u) (res : Result m T r I O P w f) :
    Section m T P R v (delay m w v) (suspended m d e t b) := by
  intro x y p
  obtain ⟨z,z',g,g',k⟩ := a _ _ p
  refine ⟨z,g,?_⟩
  rw [delay_at h,force h s q,g,g',Option.bind_some,Option.bind_some]
  exact res _ _ k

theorem arg_rhs (h : m.Exact) {d : Nat} {e s a b : A} {t α β u : Term}
    (j : Present m d e t s) (q : Present m d e α a) (p : Present m d e β b) :
    Eval m d e (t ⬝ α ⬝ β ⬝ resume u β) =
      send m s [a,b,suspended m d e u β] := by
  simp only [Ordinary.eval_app h,j.now,q.now,p.now,invoke_resume,call_first]
  rfl

theorem rec_rhs (h : m.Exact) {d : Nat} {e s a j b : A} {t α ι β u : Term}
    {q : Write.Params} (k : Present m d e t s) (r : Present m d e α a)
    (x : MapName m d e q.r ι j) (p : Present m d e β b) :
    Eval m d e (q.atIndex (t ⬝ α) ι ⬝ β ⬝ resume u β) =
      send m s (a :: atIx q.r.shape j [b,suspended m d e u β]) := by
  unfold Write.Params.atIndex
  cases l : q.r.shape with
  | plain =>
    simp only [Ordinary.eval_app h,k.now,r.now,p.now,invoke_resume,call_first]
    rfl
  | indexed _ =>
    simp only [Ordinary.eval_app h,k.now,r.now,p.now,(x.present l).now,invoke_resume,call_first]
    rfl

theorem rec_run (h : m.Exact) (r : Levels) (x : Ops A) (a j b : A) :
    m.ap (run m r x) (recAt m a j b) =
      send m x.recField (a :: atIx r.shape j [b,delay m (run m r x) b]) := by
  unfold run
  cases r.shape with
  | plain => exact fold_plain_rec h ..
  | indexed _ => exact fold_indexed_rec h ..

end IIR.Schema

end

section
/-! 普通字段的折叠判断方程。移动到两个相关输入，
由归纳假设核实原式右端 λ，再让第三实参进入代数。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev ArgResult (m : Machine A) (T : Predicate A) (r : Levels) (I O P : A) :=
  All m (Univ m T r.i) fun a _ =>
    All m (Maps m (Q m T a) (Codes m T r I O)) fun b _ =>
      Fiber m T P (argAt m a b)

def arg_body (l : Nat) (q : Write.Params) (t : Ops Term) :=
  Write.bind (U q.r.i) fun a => Write.bind (a ⟶ q.sig) fun b =>
    let w := q.arg a b
    let u := q.fold l t.pred t.stop t.arg t.recField
    ⟨t.pred ⬝ w,u ⬝ w,t.arg ⬝ a ⬝ b ⬝ resume u b⟩

theorem arg_eq (l : Nat) (r : Levels) :
    (Rule.arg r l).law = Arrange r l (arg_body l) := by
  rcases r with ⟨_ | i,j,k⟩ <;> rfl

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem check_arg (l : Nat) :
    Body (machine f) T n l (ArgResult (machine f) T) (arg_body l) := by
  intro q d e e' I I' O O' t x y h z L R w
  unfold ArgResult arg_body
  apply Checked.bind (exactMachine f) s.checks (Form.level s.checks (lower h))
  intro a a' u
  apply Checked.bind (exactMachine f) s.checks (ordinary_form s g h (z.next a a') u
    (Present.last (exactMachine f)) (Present.last (exactMachine f)))
  intro b b' v
  have z' := (z.next a a').next b b'
  have L' := (L.next a).next b
  have R' := (R.next a').next b'
  have A := z'.left.ordinary (exactMachine f) ((Present.last (exactMachine f)).next b) (Present.last (exactMachine f))
  have B := z'.right.ordinary (exactMachine f) ((Present.last (exactMachine f)).next b') (Present.last (exactMachine f))
  have j := arg_head s g h z.args u v
  constructor
  · exact return_form s L'.pred R'.pred w.pred A B j
  change LiftRel _ (Eval _ _ _ (_ ⬝ _)) (Eval _ _ _ (_ ⬝ _))
  rw [Ordinary.eval_call (exactMachine f) (L'.fold z'.left (exactMachine f) l).now A.now,
    arg_rhs (exactMachine f) R'.arg ((Present.last (exactMachine f)).next b') (Present.last (exactMachine f))]
  have p := actual_section (exactMachine f) (R'.fold z'.right (exactMachine f) l) (Present.last (exactMachine f)) v
    (result s g h z.args w)
  unfold run
  rw [Realize.fold_arg (exactMachine f)]
  exact (branches s g h z.args w.pred w.stop w.arg w.recField).arg a b a' b' _ _ u v p

theorem arg_law (a : r.top < n) (b : l < n) (Γ : Ctx) :
    (target s (exactMachine f)).trueAt ((Rule.arg r l).law.goal Γ) := by
  rw [arg_eq]
  exact check_law s g a b (check_arg s g l) Γ

end IIR.Schema

end

section
/-! 递归字段计算。普通形状在原语法中不调用指标图，
带指标形状直接读取实参图。动机和归纳假设都按实到尾签名解释。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev RecResult (m : Machine A) (T : Predicate A) (r : Levels) (I O P : A) :=
  All m (Univ m T r.i) fun a _ =>
    Mapped m T r I a fun j =>
    All m (Maps m (Vals m T (packet m r I O) a j) (Codes m T r I O)) fun b _ =>
      Fiber m T P (recAt m a j b)

def rec_body (l : Nat) (q : Write.Params) (t : Ops Term) :=
  Write.bind (U q.r.i) fun a => q.mapLaw a fun j => Write.bind (q.results a j ⟶ q.sig) fun b =>
    let w := q.recField a j b
    let u := q.fold l t.pred t.stop t.arg t.recField
    ⟨t.pred ⬝ w,u ⬝ w,q.atIndex (t.recField ⬝ a) j ⬝ b ⬝ resume u b⟩

theorem rec_eq (l : Nat) (r : Levels) :
    (Rule.recField r l).law = Arrange r l (rec_body l) := by
  rcases r with ⟨_ | i,j,k⟩ <;> rfl

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem check_rec (l : Nat) :
    Body (machine f) T n l (RecResult (machine f) T) (rec_body l) := by
  intro q d e e' I I' O O' t x y h z L R w
  unfold RecResult rec_body
  apply Checked.bind (exactMachine f) s.checks (Form.level s.checks (lower h))
  intro a a' u
  apply Checked.map s (z.next a a') u (Present.last (exactMachine f)) (Present.last (exactMachine f))
  intro i p p' ι j j' α α' J J' m
  have z₀ := (z.next a a').later α α'
  have U := (Present.last (exactMachine f)).later α
  have U' := (Present.last (exactMachine f)).later α'
  apply Checked.bind (exactMachine f) s.checks (later_form s g h z₀ u U U' J J' m)
  intro b b' v
  have z' := z₀.next b b'
  have L' := ((L.next a).later α).next b
  have R' := ((R.next a').later α').next b'
  have A := z'.left.recursive (exactMachine f) (U.next b) (J.next b) (Present.last (exactMachine f))
  have B := z'.right.recursive (exactMachine f) (U'.next b') (J'.next b') (Present.last (exactMachine f))
  have k := rec_head s g h z.args u m v
  constructor
  · exact return_form s L'.pred R'.pred w.pred A B k
  change LiftRel _ (Eval _ _ _ (_ ⬝ _)) (Eval _ _ _ (_ ⬝ _))
  rw [Ordinary.eval_call (exactMachine f) (L'.fold z'.left (exactMachine f) l).now A.now,
    rec_run (exactMachine f), rec_rhs (exactMachine f) (q := q) R'.recField (U'.next b') (J'.next b') (Present.last (exactMachine f))]
  have p := actual_section (exactMachine f) (R'.fold z'.right (exactMachine f) l) (Present.last (exactMachine f)) v
    (result s g h z.args w)
  exact (branches s g h z.args w.pred w.stop w.arg w.recField).recField a j b a' j' b' _ _ u m v p

theorem rec_law (a : r.top < n) (b : l < n) (Γ : Ctx) :
    (target s (exactMachine f)).trueAt ((Rule.recField r l).law.goal Γ) := by
  rw [rec_eq]
  exact check_law s g a b (check_rec s g l) Γ

end IIR.Schema

end

section
/-! 一等签名五族常项及三族判断方程。与普通部分合并后，
使用者只须另付载体的四族常项及两族判断。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}
open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p (n+1) T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

def isSymbol : Symbol → Prop
  | .sig .. | .stop .. | .arg .. | .recField .. | .fold .. => True
  | .sigma .. | .pair .. | .fst .. | .snd .. | .unit .. | .star ..
  | .bool | .yes | .no | .cases .. | .eq .. | .refl .. | .path ..
  | .fam .. | .intro .. | .out .. | .elim .. => False

def isRule : Rule → Prop
  | .stop .. | .arg .. | .recField .. => True
  | .proj₁ .. | .proj₂ .. | .surjective .. | .singleton ..
  | .boolean .. | .transport .. | .out .. | .elim .. => False

include s g

theorem symbols (b : Symbol) (a : isSymbol b) (l : b.cut ≤ n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const b) (.const b) b.type := by
  cases b <;> simp only [isSymbol] at a <;> try contradiction
  all_goals simp only [Symbol.cut] at l
  case sig r => exact sig_valid s g (by omega) Γ
  case stop r => exact stop_valid s g (by omega) Γ
  case arg r => exact arg_valid s g (by omega) Γ
  case recField r => exact rec_valid s g (by omega) Γ
  case fold r i => exact fold_valid s g (by omega) (by omega) Γ

theorem equations (r : Rule) (a : isRule r) (l : r.cut ≤ n) (Γ : Ctx) :
    (target s (exactMachine f)).trueAt (r.law.goal Γ) := by
  cases r <;> simp only [isRule] at a <;> try contradiction
  all_goals simp only [Rule.cut] at l
  case stop r i => exact stop_law s g (by omega) (by omega) Γ
  case arg r i => exact arg_law s g (by omega) (by omega) Γ
  case recField r i => exact rec_law s g (by omega) (by omega) Γ

theorem assemble
    (sy : ∀ b, ¬ Ordinary.standard b → ¬ isSymbol b → b.cut ≤ n →
      ∀ Γ, (target s (exactMachine f)).Equal Γ (.const b) (.const b) b.type)
    (eq : ∀ r, ¬ Ordinary.computational r → ¬ isRule r → r.cut ≤ n →
      ∀ Γ, (target s (exactMachine f)).trueAt (r.law.goal Γ)) :
    (target s (exactMachine f)).Laws n := by
  apply Ordinary.assemble
  · intro b a
    have cases : isSymbol b ∨ ¬ isSymbol b := by cases b <;> simp [isSymbol]
    exact cases.elim (symbols s g b) (sy b a)
  intro r a
  have cases : isRule r ∨ ¬ isRule r := by cases r <;> simp [isRule]
  exact cases.elim (equations s g r) (eq r a)

end IIR.Schema

end

section
/-! 原对象的剩余两条语义判断为依赖消去和它的判断计算。 -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) (n+1) T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

include s
theorem assemble
    (sy : ∀ r l, (Symbol.elim r l).cut ≤ n → ∀ Γ,
      (target s (exactMachine f)).Equal Γ (.const (.elim r l)) (.const (.elim r l))
        (Symbol.elim r l).type)
    (eq : ∀ r l, (Rule.elim r l).cut ≤ n → ∀ Γ,
      (target s (exactMachine f)).trueAt ((Rule.elim r l).law.goal Γ)) :
    (target s (exactMachine f)).Laws n := by
  apply Schema.assemble s (supports ..)
  · intro b a e h Γ
    cases b <;> simp only [Ordinary.standard,Schema.isSymbol,not_true_eq_false] at a e <;>
      try contradiction
    case elim r l => exact sy r l h Γ
    all_goals simp only [Symbol.cut] at h
    case fam r => exact fam_valid s (by omega) Γ
    case intro r => exact intro_valid s (by omega) Γ
    case out r => exact out_valid s (by omega) Γ
  intro b a e h Γ
  cases b <;> simp only [computational,Schema.isRule,not_true_eq_false] at a e <;>
    try contradiction
  case out r =>
    simp only [Rule.cut] at h
    exact out_beta s (by omega) Γ
  case elim r l => exact eq r l h Γ

end Carrier

end IIR

end

section
/-! 动机对相关指标、相关实子给出外延相等的类型。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable {P P' W W' H₁ H₂ : A}
variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

def image (m : Machine A) (P i x : A) := give m (m.ap P i) x

def Respects (m : Machine A) (T : Predicate A) (c : Params A)
    (p : Key A) (P P' : A) :=
  ∀ i j x y, Q m T c.index i j → Node m T p i x y →
    LiftRel (TypeEq m T) (image m P i x) (image m P' j y)

def At (m : Machine A) (T : Predicate A) (P i x : A) :=
  Through m T (image m P i x)

def Hyp (m : Machine A) (T : Predicate A) (sh : Shape) (H s i x : A) :=
  Through m T (runAt m sh H s i x)

theorem interpreted {l r : Option A} (e : LiftRel (TypeEq m T) l r) :
    Describes m T l r (Through m T l) := by
  obtain ⟨u,v,rfl,rfl,t⟩ := e
  have g := Describes.known t
  rw [g.through]
  exact g

theorem Through.equal {l r : Option A} (e : LiftRel (TypeEq m T) l r) :
    Through m T l = Through m T r := (interpreted e).rev.through.symm

include r₀
theorem Bridge.positionPer : Per (Q m T c.index) := by
  rw [← r₀.first.index]
  exact r₀.first.sound r₀.index.1

theorem Bridge.onLeft (t : Respects m T c p P P') : Respects m T c p P P := by
  intro i j x y u v
  have w := t _ _ _ _ (r₀.positionPer.right u)
    (r₀.closed.move (r₀.fixed u) ((r₀.closed.per _).right v))
  exact (typeEqPer m T).lift.comp (t _ _ _ _ u v) ((typeEqPer m T).lift.rev w)

theorem Bridge.same : Bridge m T c p p sh := by
  refine ⟨⟨r₀.first,r₀.first.index,rfl,r₀.first.root⟩,r₀.mode,r₀.mode,
    (typeEqPer m T).left r₀.index,?_,r₀.closed,r₀.arrangement,r₀.decoding,r₀.equivalent⟩
  intro z z' e
  have a := (r₀.domain _ _ e).both
  have b := (r₀.domain _ _ (r₀.positionPer.right e)).both
  exact ⟨_,_,rfl,rfl,(typeEqPer m T).comp a.1 ((typeEqPer m T).rev b.1),a.2⟩

include h in
theorem Bridge.branchType (a₀ : Q m T c.small a a') (k : Pairs m T c a j j')
    (v : Many m T (Node m T p) a j f g)
    (t : Respects m T c p P P')
    (l : ResultMap m j f P b) (r : ResultMap m j' g P' b') :
    TypeEq m T (arrow m a b) (arrow m a' b') := by
  apply h.arrowForm (r₀.inPlace a₀)
  intro x y e
  obtain ⟨i,i',u,w,d⟩ := k _ _ e
  obtain ⟨i₀,u₀,g,g',s,s',o⟩ := v _ _ e
  obtain rfl := Option.some.inj (u₀.symm.trans u)
  rw [l _ _ _ u s,r _ _ _ w s']
  exact t _ _ _ _ d o

end Table

end IIR

end

section
/-! 原 IH 折叠在相关载荷上给等码。续签名可依赖所收全批实子。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable {P P' W W' H₁ H₂ : A}
variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

def HypMatch (m : Machine A) (T : Predicate A) (c : Params A)
    (p : Key A) (sh : Shape) (H₁ H₂ : A) : Relation A :=
  fun s t => Sig m T c s t ∧ ∀ z z' x y, Q m T c.index z z' → Pay m T p s z x y →
    LiftRel (TypeEq m T) (runAt m sh H₁ s z x) (runAt m sh H₂ t z' y)

include h r₀
theorem Bridge.hypStep (e : Respects m T c p P P')
    (l : HypCode m sh p P H₁) (r : HypCode m sh q P' H₂)
    (w : Roll m T c (HypMatch m T c p sh H₁ H₂) s t)
    (k : Q m T c.index z z') (v : Pay m T p s z x y) :
    LiftRel (TypeEq m T) (runAt m sh H₁ s z x) (runAt m sh H₂ t z' y) := by
  rcases w with ⟨i,o,i',o',rfl,rfl,g⟩|⟨a,b,a',b',rfl,rfl,g,d⟩|
    ⟨a,j,b,a',j',b',rfl,rfl,g,u,d⟩
  · rw [l.stop,r.stop,lifted]
    exact ⟨h.closed.unit,h.closed.unit,rfl⟩
  · rw [r₀.arrangement.argument (r₀.inPlace g).1] at v
    obtain ⟨f,g,v,w,rfl,rfl,a₁,t,k',l'⟩ := v
    obtain ⟨t₀,t₁,o,o',_,hs⟩ := d _ _ a₁
    obtain rfl := Option.some.inj (k'.symm.trans o)
    rw [l.arg _ _ _ _ _ _ o,r.arg _ _ _ _ _ _ o']
    exact hs _ _ _ _ k l'
  rw [r₀.arrangement.recursion (r₀.inPlace g).1] at v
  obtain ⟨f,y,v,w,rfl,rfl,a₁,t,k',l'⟩ := v
  obtain ⟨b₀,u₀,i,g₀,more₀⟩ := l.recField a j b z f v
  obtain ⟨b₁,u₁,i',g₁,more₁⟩ := r.recField a' j' b' z' y w
  rw [i,i',lifted]
  apply h.sigmaForm (r₀.branchType h g u a₁ e g₀ g₁)
  intro x y _
  obtain ⟨vl,ui,h₀⟩ := more₀ x
  obtain ⟨vr,uj,h₁⟩ := more₁ y
  obtain ⟨s,t,o,o',j,hs⟩ := d _ _ (r₀.versions g u a₁ ui uj)
  obtain ⟨t₀,i₀,r⟩ := r₀.realTail g u a₁ uj (d.map fun _ _ => And.left) o'
  obtain rfl := Option.some.inj (k'.symm.trans i₀)
  rw [h₀ _ o,h₁ _ o']
  rw [r₀.equivalent _ _ (r₀.first.signatures.comp r (r₀.first.signatures.rev j))] at l'
  exact hs _ _ _ _ k l'

end Table

end IIR

end

section
/-! 把动机及折叠结果的相等检验写成目标模型的有界式。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

open Realize IIR.Ordinary
variable {o b₀ : X → Option A} {E F : X → A} {p : X → Key A}
variable {sh : Shape} {D₀ : X → Relation A}

theorem Basic.matchHyp {T : Predicate A} (q : Basic v T) (c : Params A) (p : Key A)
    (sh : Shape) (H₁ H₂ : A) : Basic v (HypMatch m T c p sh H₁ H₂) := by
  apply seen2
  intro X s a b h l
  have u := q.any s
  unfold HypMatch LiftRel
  repeat' eval_fact

end
end Arithmetic

end IIR

end

section
/-! 实际 IH 与同一动机的一份固定程序在一切相关输入上读出同一关系。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic Numeric
variable {T S H : Predicate (Digits M w)} {n : Nat} {p q : Key (Digits M w)}
variable {f : Frame M w} {B : Motive (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)

variable {c : Params (Digits M w)} {j l : Nat}
variable (ctx : Authorized (machine f) T c p)

variable (al : Allied (machine f) T c p q)

open IIR.Ordinary
variable {sh : Shape} {E F x' y' z' t t' u v : Digits M w}
variable (h : Bridge (machine f) T c p q sh)

variable {P P' H₁ H₂ H₀ : Digits M w}

include s h
theorem hypEquivalent (e : Respects (machine f) T c p P P')
    (l : HypCode (machine f) sh p P H₁) (r : HypCode (machine f) sh q P' H₂)
    (d : Sig (machine f) T c t t') (u : Q (machine f) T c.index z z')
    (v : Pay (machine f) T p t z x y) :
    LiftRel (TypeEq (machine f) T) (runAt (machine f) sh H₁ t z x)
      (runAt (machine f) sh H₂ t' z' y) := by
  have g := supports (machine f) (payloads (machine f))
  refine (deriveSig s g (s.basic.matchHyp c p sh H₁ H₂) ?_ d).2 _ _ _ _ u v
  intro a b t i
  exact ⟨(completeSig s g t).2 _ _ (i.map fun _ _ => And.left),
    fun _ _ _ _ k j => h.hypStep s.checks e l r i k j⟩

theorem hypDescribes (e : Respects (machine f) T c p P P')
    (l : HypCode (machine f) sh p P H₁) (r : HypCode (machine f) sh q P' H₂)
    (base : HypCode (machine f) sh p P H₀)
    (u : Q (machine f) T c.index z z') (v : Node (machine f) T p z x y) :
    Describes (machine f) T (runAt (machine f) sh H₁ p.root z x)
      (runAt (machine f) sh H₂ q.root z' y) (Hyp (machine f) T sh H₀ p.root z x) := by
  rw [unpack s h.first] at v
  have a := hypEquivalent s h e l r h.pair.roots u v
  have b := hypEquivalent s h e base r h.pair.roots u v
  rw [Hyp,Through.equal b,← Through.equal a]
  exact interpreted a

end
end Table

end IIR

end

section
/-! 一次联合归纳同时比较两个消去程序及三份递归遍历。第三份由原判断计算的右侧提供。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable {P P' W W' H₁ H₂ : A}

structure Runs (A : Type) where
  first : A
  second : A
  left : A
  right : A
  object : A

def Runs.used (u : Runs A) (g : A) := g = u.first ∨ g = u.second
def Runs.walks (u : Runs A) (g : A) := g = u.left ∨ g = u.right ∨ g = u.object

variable (m T c sh H₁ P) (u : Runs A)

def Result (z x y : A) :=
  ∀ i j g g', Q m T c.index z i → Q m T c.index z j → u.used g → u.used g' →
    LiftRel (At m T P z x) (image m g i x) (image m g' j y)

def Mapped (s z x y : A) :=
  ∀ t t' i j L L', Sig m T c s t → Sig m T c s t' → u.walks L → u.walks L' →
    LiftRel (Hyp m T sh H₁ s z x) (runAt m sh L t i x) (runAt m sh L' t' j y)

def eliminate : Motive A :=
  ⟨fun _ => True,Mapped m T c sh H₁ u,Result m T c P u⟩

variable (p)
def Admissible (B B' : A) :=
  ∀ i j x y, Q m T c.index i j → Node m T p i x y →
    LiftRel (Maps m (Hyp m T sh H₁ p.root i x) (At m T P i x))
      (image m B i x) (image m B' j y)

def Select (g r b : A) :=
  g = Realize.G m r b ∧ Sig m T c p.root r ∧ u.walks (wrap m sh r g)

structure ValidRuns : Prop where
  pair : ∀ g g', u.used g → u.used g' → ∃ r r' b b',
    Select m T c p sh u g r b ∧ Select m T c p sh u g' r' b' ∧
    Admissible m T c p sh P H₁ b b'
  maps : ∀ l, u.walks l → ∃ r g, Sig m T c p.root r ∧ u.used g ∧
    MapCode m sh { p with root := r } g l

structure ReadyRuns (U : Rules A) (n : Nat) : Prop where
  bridge : Bridge m T c p p sh
  point : Checks m U n T
  motive : Respects m T c p P P
  program : HypCode m sh p P H₁
  fixed : ∀ s t z i x y, Sig m T c s t → Q m T c.index z i → Pay m T p s z x y →
    Hyp m T sh H₁ s z x = Hyp m T sh H₁ t i x
  typed : ∀ s z x y a, Sig m T c s s → Pay m T p s z x y →
    runAt m sh H₁ s z x = some a → Has m T a
  valid : ValidRuns m T c p sh P H₁ u

end Table

end IIR

end
