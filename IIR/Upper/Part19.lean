import IIR.Upper.Part18

set_option autoImplicit false

section
/-! 两种参数列的签名形成。带指标版以原指标层和输出层
分别提升，普通版使用常值输出。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}
open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem high (l : r.top < n) (a : Inputs (machine f) T r I I' O O') :
    Univ (machine f) T r.sig ((packet (machine f) r I O).code (machine f)) ((packet (machine f) r I' O').code (machine f)) := by
  rcases r with ⟨_ | k,i,j⟩
  · obtain ⟨rfl,rfl,u⟩ := a
    simp only [Levels.top,Levels.sig,Levels.data] at l
    have b : max (i+1) j < n := by omega
    apply highSig s g (i := i) (j := max (i+1) j) (by omega) b
    · exact Ordinary.encode_unit s b
    intro x y _
    simp only [packet,(machine f).kxy,lifted]
    exact s.subtype (Nat.le_max_right ..) b u
  obtain ⟨t,v⟩ := a
  simp only [Levels.top,Levels.sig,Levels.data] at l
  have b : max (max (i+1) j) k < n := by omega
  apply highSig s g (i := i) (j := max (max (i+1) j) k) (by omega) b
  · exact s.subtype (Nat.le_max_right ..) b t
  intro x y z
  obtain ⟨c,u,e,e',a⟩ := v x y z
  exact ⟨_,_,e,e',s.subtype (show j ≤ max (max (i+1) j) k by omega) b a⟩

theorem read (l : r.top < n) (a : Inputs (machine f) T r I I' O O') :
    Describes (machine f) T (some ((packet (machine f) r I O).code (machine f))) (some ((packet (machine f) r I' O').code (machine f)))
      (Codes (machine f) T r I O) := by
  have b := decode s (high s g l a)
  exact ⟨_,_,rfl,rfl,b,(readSig s g b.1).2⟩

theorem solid (l : r.top < n) (a : Inputs (machine f) T r I I' O O') :
    Solid (machine f) T (packet (machine f) r I O) :=
  completeSig s g (readSig s g (decode s (high s g l a)).1).1

theorem sig_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' q.sig (Codes (machine f) T q.r I O) := by
  apply Form.intro
  rw [(z.signature (exactMachine f)).1.now,(z.signature (exactMachine f)).2.now]
  exact read s g l z.args

theorem sig_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.sig r)) (.const (.sig r)) (Symbol.sig r).type := by
  apply constant s (exactMachine f) (b := .sig r) (R := Parameters (machine f) T r fun _ _ => Univ (machine f) T r.sig)
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := fun _ => U r.sig)
    exact fun _ _ _ _ _ => Form.level s.checks (Nat.lt_of_le_of_lt (Nat.le_max_right ..) l)
  rcases r with ⟨_ | k,i,j⟩
  · intro O O' u
    simp only [Realize.code,Realize.sig_plain (exactMachine f),lifted]
    exact high s g l (I := pt (machine f)) (I' := pt (machine f)) (O := O) (O' := O') ⟨rfl,rfl,u⟩
  intro I I' t
  simp only [Realize.code,Realize.sig_index,lifted]
  intro O O' u
  rw [Realize.sig_end (exactMachine f),Realize.sig_end (exactMachine f),lifted]
  exact high s g l (I := I) (I' := I') (O := O) (O' := O') ⟨t,u⟩

end IIR.Schema

end

section
/-! 参数所给的指标与输出类型。普通形状只有一个对象输出 O。
同一引理允许后续环境已延伸任意次。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Out (m : Machine A) (T : Predicate A) (r : Levels) (O x : A) :=
  Fiber m T (packet m r (pt m) O).output x

theorem plain_out (m : Machine A) (T : Predicate A) (r : Levels)
    (a : r.shape = .plain) (O x : A) : Out m T r O x = Q m T O := by
  funext i j
  simp [Out,Fiber,packet,a,m.kxy]

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {x y : Digits M w} {t : Term}
include s

theorem index_form (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' q.I (Q (machine f) T I) := by
  apply Form.intro
  rw [z.left.index.now,z.right.index.now]
  apply Describes.known
  cases a : q.r.shape with
  | plain =>
    obtain ⟨rfl,rfl,_⟩ := z.args.plain a
    have u := s.checks.closed.unit
    exact ⟨u,u,rfl⟩
  | indexed _ => exact decode s (z.args.indexed a).1

theorem index_zero (z : Inputs (machine f) T r I I' O O') (a : r.shape = .plain) :
    Q (machine f) T I (machine f).zero (machine f).zero := by
  obtain ⟨rfl,_,_⟩ := z.plain a
  rw [s.checks.origin.correct.unit s.checks.closed.unit]
  exact ⟨rfl,rfl⟩

theorem index_unique (z : Inputs (machine f) T r I I' O O') (a : r.shape = .plain)
    (u : Q (machine f) T I x y) : x = (machine f).zero ∧ y = (machine f).zero := by
  obtain ⟨rfl,_,_⟩ := z.plain a
  rw [s.checks.origin.correct.unit s.checks.closed.unit] at u
  exact u

theorem output_form (z : Data (machine f) T d e e' q I I' O O')
    (u : Q (machine f) T I x y) (a : Present (machine f) d e t x) (b : Present (machine f) d e' t y) :
    Form (machine f) T d e e' (q.output t) (Out (machine f) T q.r O x) := by
  apply Form.intro
  cases sh : q.r.shape with
  | plain =>
    simp only [Write.Params.output,Write.Params.atIndex,sh]
    rw [z.left.output.now,z.right.output.now,plain_out _ _ _ sh]
    exact Describes.known (decode s (z.args.plain sh).2.2)
  | indexed _ =>
    simp only [Write.Params.output,Write.Params.atIndex,sh,Out,packet]
    rw [Ordinary.eval_call (exactMachine f) z.left.output.now a.now,
      Ordinary.eval_call (exactMachine f) z.right.output.now b.now]
    exact Ordinary.use_family s (z.args.indexed sh).2 u

end IIR.Schema

end

section
/-! 按形状合成指标前缀。附带两个环境各自的延伸证，
以便体内继续读取原参数。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def Indexed (m : Machine A) (T : Predicate A) (r : Levels) (I : A)
    (R : A → Relation A) : Relation A :=
  match r.shape with
  | .plain => R m.zero
  | .indexed _ => All m (Q m T I) fun z _ => R z

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s

theorem bind_index (z : Data (machine f) T d e e' q I I' O O')
    {R : Digits M w → Relation (Digits M w)}
    {k : Term → Term}
    (body : ∀ {i u v t x y}, Later (machine f) d e i u → Later (machine f) d e' i v →
      Present (machine f) i u t x → Present (machine f) i v t y → Q (machine f) T I x y →
      Form (machine f) T i u v (k t) (R x)) :
    Form (machine f) T d e e' (q.bindIx k) (Indexed (machine f) T q.r I R) := by
  cases a : q.r.shape with
  | plain =>
    simp only [Write.Params.bindIx,Indexed,a]
    exact body .here .here (Present.symbol (.star 0)) (Present.symbol (.star 0))
      (index_zero s z.args a)
  | indexed _ =>
    simp only [Write.Params.bindIx,Indexed,a]
    apply Form.prod (exactMachine f) s.checks (index_form s z)
    intro x y v
    exact body (.more .here _) (.more .here _) (Present.last (exactMachine f)) (Present.last (exactMachine f)) v

theorem index_related (z : Data (machine f) T d e e' q I I' O O')
    {R : Digits M w → Relation (Digits M w)} {k : Term → Law}
    (body : ∀ {i u v t x y}, Later (machine f) d e i u → Later (machine f) d e' i v →
      Present (machine f) i u t x → Present (machine f) i v t y → Q (machine f) T I x y →
      LiftRel (R x) (Eval (machine f) i u (k t).lhs) (Eval (machine f) i v (k t).rhs)) :
    LiftRel (Indexed (machine f) T q.r I R) (Eval (machine f) d e (q.ixLaw k).lhs)
      (Eval (machine f) d e' (q.ixLaw k).rhs) := by
  cases a : q.r.shape with
  | plain =>
    simp only [Write.Params.ixLaw,Indexed,a]
    exact body .here .here (Present.symbol (.star 0)) (Present.symbol (.star 0))
      (index_zero s z.args a)
  | indexed _ =>
    simp only [Write.Params.ixLaw,Indexed,a,Write.bind]
    apply relate_lam (exactMachine f)
    intro x y v
    exact body (.more .here _) (.more .here _) (Present.last (exactMachine f)) (Present.last (exactMachine f)) v

omit s in
theorem Data.later {m : Machine A} {T : Predicate A} {e e' u v I I' O O' : A}
    (z : Data m T d e e' q I I' O O') (a : Later m d e i u) (b : Later m d e' i v) :
    Data m T i u v q I I' O O' :=
  ⟨z.args,z.left.later a,z.right.later b⟩

end IIR.Schema

end

section
/-! 对象折叠沿用签名形成时的实参保持证。 -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

abbrev Keep {A : Type} (m : Machine A) := Schema.Present m

theorem _root_.IIR.Schema.Present.up (h : Schema.Present m d r X x) (y : A) :
    Schema.Present m (d+1) (m.pair r y) X x := h.next y

theorem Keep.new (h : m.Exact) (d : Nat) (r x : A) :
    Schema.Present m (d+1) (m.pair r x) (bound d) x := Schema.Present.last h
end Evaluate

end IIR

end

section
/-! 对象 λ 的代码随环境而变。只在指定的实参上使用其求值式。 -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

def close (m : Machine A) (d : Nat) (r : A) (f : Term → Term) :=
  m.curry ((Realize.language m).compile (f (bound d) (d+1))) r

theorem lam_code (f : Term → Term) :
    Eval m d r (lam f) = some (close m d r f) := eval_lam _

theorem eval_close (h : m.Exact) {f : Term → Term} :
    m.ap (close m d r f) x = Eval m (d+1) (m.pair r x) (f (bound d)) := h.curried ..

theorem pi_code (h : m.Exact) (f : Term → Term) (t : Eval m d r X = some a) :
    Eval m d r (pi X f) = some (Table.arrow m a (close m d r f)) := by
  rw [eval_pi h,t]
  rfl

def ParamEval (m : Machine A) (d : Nat) (r : A) (p : Write.Params) (i o : A) :=
  Keep m d r p.I i ∧ Keep m d r p.O o

open Realize

theorem runFold (h : m.Exact) (e : ParamEval m d r p i o)
    {n : Nat} {I B C₀ : Term} {b a c : A}
    (q : Eval m d r P = some x) (s : Eval m d r I = some a)
    (t : Eval m d r B = some b) (u : Eval m d r C₀ = some c) :
    Eval m d r (p.fold n P I B C₀) = some (foldAt m p.r.shape a b c) := by
  obtain ⟨j,l⟩ := e
  have o' := l.now
  have i' := j.now
  rcases p with ⟨⟨_ | k,g,v⟩,U,O⟩ <;>
    simp only [Write.Params.fold,Write.Params.tag,Write.Params.atIndex,Ordinary.eval_app h,
      eval_const,code,fold,dropIO,q,s,t,u] at * <;>
    simp only [o',i',call_first,m.kxy,fold_stopAlg,fold_argAlg,fold_recAlg h]
end Evaluate

end IIR

end

section
/-! 折叠用的三个闭包沿用对象定义的对应子项。 -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

def baseE (p : Write.Params) := p.lamIx fun z => lam fun _ => p.lamIx fun y => p.lastTy z y
def argE (p : Write.Params) :=
  lam fun A => lam fun _ => lam fun h => p.lamIx fun z =>
    SumTy.ty ⟨p.r.i,p.r.data,A,lam fun a => p.atIndex (h ⬝ a) z⟩
def recE (p : Write.Params) (X v : Term) :=
  lam fun A => p.lamMap fun idx => lam fun _ => lam fun h => p.lamIx fun z =>
    SumTy.ty ⟨p.r.data,p.r.data,p.field X A idx,
      lam fun f => p.atIndex (h ⬝ p.values v idx f) z⟩

def before (m : Machine A) (d : Nat) (r : A) (p : Write.Params) :=
  match p.r.shape with
  | .plain => close m d r (fun _ => Write.unit p.r.i)
  | .indexed k => close m d r (fun x => lam fun _ => lam fun y =>
      (Write.lift k p.r.i (ident k p.I x y)).ty)

theorem before_at (m : Machine A) (d : Nat) (r : A) (p : Write.Params) :
    Eval m d r (baseE p) = some (before m d r p) := by
  rcases p with ⟨⟨_ | k,n,l⟩,I,O⟩ <;>
    simp only [baseE,Write.Params.lamIx,Write.Params.lastTy,before,lam_code]

theorem base_step (h : m.Exact) (a : Keep m d r p.I key.index)
    (s f i o z : A) :
    DoneType m p.r.shape key i z
      (fetch m p.r.shape (foldAt m p.r.shape (before m d r p) s f) (stopAt m i o) z) := by
  rcases p with ⟨⟨_ | k,n,l⟩,I,O⟩
  · simp only [DoneType,fetch,before,fold_plain_stop h,eval_close h]
    exact eval_const _
  simp only [DoneType,fetch,before,fold_indexed_stop h,eval_close h,
    lam_code,give_some,SumTy.ty,Write.lift,times,ident,Ordinary.eval_app h,eval_const,
    code,eval_bound]
  have l₁ := (((a.up i).up o).up z).now
  simp only at l₁
  simp only [l₁,(((Keep.new h d r i).up o).up z).now,call_first,eq_at,eq_next,
    eq_end h,sigma_at,sigma_end h]
  refine ⟨_,rfl,?_⟩
  intro y
  rw [eval_close h]
  exact eval_const _
end Evaluate

end IIR

end

section
/-! 普通字段只延迟续签名，不改变域。 -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

theorem arg_step (h : m.Exact) (k : Eval m d r (argE p) = some x) (i f a b z : A) :
    let E := foldAt m p.r.shape i x f
    ∃ u, fetch m p.r.shape E (argAt m a b) z = some (sum m a u) ∧
      ∀ y t, m.ap b y = some t → m.ap u y = fetch m p.r.shape E t z := by
  simp only [argE,lam_code,Option.some.injEq] at k
  subst x
  rcases p with ⟨⟨_ | l,n,g⟩,I,O⟩ <;>
    simp (disch := omega) only [fetch,fold_arg h,eval_close h,lam_code,give_some,
      Write.Params.lamIx,SumTy.ty,Ordinary.eval_app h,eval_const,code,eval_bound,
      eval_older h,call_first,sigma_at,sigma_end h]
  all_goals
    refine ⟨_,rfl,?_⟩
    intro y t eq
    simp (disch := omega) only [eval_close h,Write.Params.atIndex,Ordinary.eval_app h,
      eval_bound,eval_older h,call_first,delay_at h,eq,Option.bind_some]
  rfl
end Evaluate

end IIR

end

section
/-! 当分枝指标有值时，实编码的读值函数与延迟解码在该分枝一致。 -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

def AtFam (m : Machine A) (sh : Shape) (p : Key A) (x : A) :=
  match sh with
  | .plain => x = p.type m m.zero
  | .indexed _ => ∀ z, m.ap x z = some (p.type m z)

theorem fields (h : m.Exact) (e : Keep m d r X X₀)
    (q : AtFam m p.r.shape key X₀) (a' : Eval m d r B = some a)
    (k : p.r.shape ≠ .plain → Keep m d r Y j) :
    ∃ u, Eval m d r (p.field X B Y) = some (Table.arrow m a u) ∧
      ∀ x i, m.ap j x = some i → m.ap u x = some (key.type m (indexOf m p.r.shape i)) := by
  unfold Write.Params.field
  refine ⟨_,pi_code h _ a',?_⟩
  intro x i z
  rw [eval_close h]
  rcases p with ⟨⟨_ | l,n,g⟩,I,O⟩
  · exact (e.up x).now.trans (congrArg some q)
  have i' := eval_call h ((k (by simp)).up x).now (eval_bound _ _ _)
  rw [z] at i'
  exact (eval_call h (e.up x).now i').trans (q i)

theorem version (h : m.Exact)
    (l : Keep m d r O (decoder m p.r.shape k))
    (idx : p.r.shape ≠ .plain → Keep m d r Y j) (t : Keep m d r B a) :
    ∃ v, Eval m d r (p.values O Y B) = some v ∧ Version m k j a v := by
  refine ⟨objectValues m p O Y B d r,objectValues_at ..,?_⟩
  intro x i w
  refine values_decode h (j := j) (l.up x).now ?_ (t.up x).now ?_
  · cases hp : p.r.shape
    · trivial
    exact ((idx (by simp [hp])).up x).now
  cases p.r.shape
  · trivial
  exact ⟨_,w⟩
end Evaluate

end IIR

end

section
/-! 递归字段的依赖和在收到整批实子后才执行续签名。 -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

theorem eval_family (h : m.Exact) {f : Term → Term} {n l : Nat}
    (e : Eval m d r X = some x) :
    Eval m d r (SumTy.ty ⟨n,l,X,lam f⟩) =
      some (sum m x (close m d r f)) := by
  simp only [SumTy.ty,Ordinary.eval_app h,eval_const,code,e,lam_code,
    call_first,sigma_at,sigma_end h]

def Propagate (m : Machine A) (p : Write.Params) (key : Key A) (E a j b z : A)
    (r : Option A) :=
  ∃ d u, r = some (sum m (Table.arrow m a d) u) ∧
    (∀ x i, m.ap j x = some i → m.ap d x = some (key.type m (indexOf m p.r.shape i))) ∧
    ∀ g, ∃ v, Version m key.root j g v ∧
      ∀ t, m.ap b v = some t → m.ap u g = fetch m p.r.shape E t z

theorem propagate (h : m.Exact)
    (ex : Keep m d r X X₀) (q : AtFam m p.r.shape key X₀)
    (ev : Keep m d r O (decoder m p.r.shape key.root))
    (ea : Eval m d r B = some a) (ej : p.r.shape ≠ .plain → Keep m d r Y j)
    (eg : Keep m d r P (delay m F₀ b)) (ez : p.r.shape ≠ .plain → Keep m d r Z z) :
    Propagate m p key F₀ a j b z (Eval m d r (SumTy.ty ⟨p.r.data,p.r.data,p.field X B Y,
      lam fun f => p.atIndex (P ⬝ p.values O Y f) Z⟩)) := by
  obtain ⟨w,l,c⟩ := fields h ex q ea ej
  refine ⟨_,_,eval_family h l,c,?_⟩
  intro g
  obtain ⟨v,t,u⟩ := version h (p := p) (ev.up g) (fun i => (ej i).up g) (Keep.new h d r g)
  refine ⟨_,u,?_⟩
  intro y k
  rw [eval_close h]
  have e := eval_call h (eg.up g).now t
  rw [delay_at h,k,Option.bind_some] at e
  rcases p with ⟨⟨_ | l,n,o⟩,I,O'⟩
  · exact e
  simp only [Write.Params.atIndex]
  rw [Ordinary.eval_app h,e,((ez (by simp)).up g).now]
  rfl
end Evaluate

end IIR

end

section
/-! 递归字段两种调用次序的核对。 -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

theorem rec_step (h : m.Exact)
    (ex : Keep m d r X X₀) (q : AtFam m p.r.shape key X₀)
    (ev : Keep m d r O (decoder m p.r.shape key.root))
    (c : Eval m d r (recE p X O) = some x) (i s a j b z : A) :
    let E := foldAt m p.r.shape i s x
    Propagate m p key E a j b z (fetch m p.r.shape E (recAt m a j b) z) := by
  simp only [recE,lam_code,Option.some.injEq] at c
  subst x
  rcases p with ⟨⟨_ | l,n,g⟩,I,O'⟩ <;>
    simp only [fetch,Write.Params.lamMap,Write.Params.lamIx,fold_plain_rec h,
      fold_indexed_rec h,eval_close h,lam_code,give_some]
  · refine propagate h (((ex.up _).up _).up _) q (((ev.up _).up _).up _) ?_
      (by simp) (Keep.new h ..) (by simp)
    simp (disch := omega) only [eval_older h,eval_bound]
  refine propagate h (((((ex.up _).up _).up _).up _).up _) q
    (((((ev.up _).up _).up _).up _).up _) ?_ (fun _ => (((Keep.new h ..).up _).up _).up _)
    ((Keep.new h ..).up _) (fun _ => Keep.new h ..)
  simp (disch := omega) only [eval_older h,eval_bound]
end Evaluate

end IIR

end

section
/-! 对原语法的 E 取出折叠程序。签名对象只需给出求值，允许为中性项。 -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

structure Parameters (m : Machine A) (d : Nat) (r : A) (p : Write.Params)
    (X O : Term) (key : Key A) : Prop where
  input : ∃ o, ParamEval m d r p key.index o
  atFam : ∃ u, Keep m d r X u ∧ AtFam m p.r.shape key u
  decoder : Keep m d r O (Realize.decoder m p.r.shape key.root)

theorem from_lambda (m : Machine A) (d : Nat) (r : A) (v : Term → Term) :
    ∃ a, Eval m d r (lam v) = some a := ⟨_,lam_code _⟩

theorem expansion (h : m.Exact) (e : Parameters m d r p X O key)
    (t : Eval m d r S = some x) :
    ∃ E, Eval m d r (p.E X O S) = m.ap E x ∧ ExtCode m p.r.shape key E := by
  obtain ⟨⟨o,q⟩,⟨_,u,v⟩,w⟩ := e
  obtain ⟨j,k⟩ : ∃ j, Eval m d r (argE p) = some j := from_lambda .. 
  obtain ⟨l,b⟩ : ∃ l, Eval m d r (recE p X O) = some l := from_lambda ..
  let P := fun _ : Term => p.bindIx fun _ => U p.r.data
  have z := runFold h q (n := p.r.data+1) (lam_code P)
    (before_at m d r p) k b
  refine ⟨_,eval_call h z t,base_step h q.1 j l,arg_step h k _ _,?_⟩
  exact rec_step h u v w b _ _

theorem evaluateIx (h : m.Exact) (e : Eval m d r X = m.ap x y)
    (g : p.r.shape ≠ .plain → Eval m d r Z = some z) :
    Eval m d r (p.atIndex X Z) = fetch m p.r.shape x y z := by
  rcases p with ⟨⟨_ | l,n,q⟩,I,O'⟩
  · exact e
  simp only [Write.Params.atIndex]
  rw [Ordinary.eval_app h,e,g (by simp)]
  rfl

theorem extension (h : m.Exact) (e : Parameters m d r p X O key)
    (t : Eval m d r S = some x) (g : p.r.shape ≠ .plain → Eval m d r Z = some z) :
    ∃ E, Eval m d r (p.shapeType X O S Z) = fetch m p.r.shape E x z ∧
      ExtCode m p.r.shape key E := by
  obtain ⟨E,l,w⟩ := expansion h e t
  exact ⟨E,evaluateIx h l g,w⟩

end Evaluate

end IIR

end

section
/-! 将两边的载体、解码与指标等式一起用于原语法的解释。 -/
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

structure Bridge (m : Machine A) (T : Predicate A) (c : Params A) (p q : Key A)
    (sh : Shape) : Prop where
  pair : Allied m T c p q
  mode : Labelled m sh p
  other : Labelled m sh q
  index : TypeEq m T p.index q.index
  domain : ∀ z z', Q m T c.index z z' →
    Describes m T (some (p.type m z)) (some (q.type m z')) (Node m T p z)
  closed : Full m T p
  arrangement : Layout m T p
  decoding : Covers m T p (Table.decoding m T c p)
  equivalent : SamePay m T c p

variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

theorem point (m : Machine A) {U : Rules A} {n : Nat} (w : Checks m U n T) :
    Describes m T (some (pt m)) (some (pt m)) (Apart m.zero) :=
  ⟨_,_,rfl,rfl,⟨w.closed.unit,w.closed.unit,rfl⟩,w.origin.correct.unit w.closed.unit⟩

namespace Bridge
include r₀
theorem first : Authorized m T c p := r₀.pair.first

include h in
theorem indexOf_eq (e : Q m T c.index z z') :
    indexOf m sh z = z ∧ indexOf m sh z' = z' := by
  have k := r₀.mode
  cases sh with
  | indexed _ => exact ⟨rfl,rfl⟩
  | plain =>
    rw [← r₀.first.index,k.2] at e
    have a := h.origin.correct.unit h.closed.unit
    rw [a] at e
    exact ⟨e.1.symm,e.2.symm⟩

theorem fixed (e : Q m T c.index z z') : Q m T p.index z z' := by
  rwa [r₀.first.index]

theorem inPlace (l : Q m T c.small a a') : TypeEq m T a a' :=
  r₀.first.based.1.2 _ _ l

end Bridge
end Table

end IIR

end

section
/-! 一个依赖和的码，只须按左侧的实输入说明余下的关系。 -/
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

variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

include h
theorem describeSum {D : A → Relation A}
    (dom : Describes m T (some a) (some a') R)
    (cod : ∀ x y, R x y → Describes m T (m.ap b x) (m.ap b' y) (D x)) :
    Describes m T (some (sum m a b)) (some (sum m a' b')) (Paired m R D) :=
  Describes.sigma (S := fun x _ => D x) h dom cod

def Tuple (m : Machine A) (R : Relation A) (D : A → Relation A) : Relation A :=
  fun f g => ∀ x y, R x y → LiftRel (D x) (m.ap f x) (m.ap g y)

theorem describePi {D : A → Relation A}
    (dom : Describes m T (some a) (some a') R)
    (cod : ∀ x y, R x y → Describes m T (m.ap b x) (m.ap b' y) (D x)) :
    Describes m T (some (arrow m a b)) (some (arrow m a' b')) (Tuple m R D) :=
  Describes.product (S := fun x _ => D x) h dom cod

omit h in
theorem many_tuple (e : Pairs m T c a j j') :
    Many m T (Node m T p) a j =
      Tuple m (Q m T a) (fun u x y => ∃ i, m.ap j u = some i ∧ Node m T p i x y) := by
  funext f g
  apply propext
  unfold Many Tuple
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun t => ?_
  obtain ⟨i,_,h,_⟩ := e _ _ t
  simp [h,LiftRel]

include r₀
theorem Bridge.domainList
    (a₀ : Q m T c.small a a') (k : Pairs m T c a j j')
    (l : ∀ x i, m.ap j x = some i → m.ap b x = some (p.type m (indexOf m sh i)))
    (r : ∀ x i, m.ap j' x = some i → m.ap b' x = some (q.type m (indexOf m sh i))) :
    Describes m T (some (arrow m a b)) (some (arrow m a' b'))
      (Many m T (Node m T p) a j) := by
  rw [many_tuple k]
  apply describePi h (.known (r₀.inPlace a₀))
  intro x y t
  obtain ⟨i,i',u,v,g⟩ := k _ _ t
  obtain ⟨e,o⟩ := r₀.indexOf_eq h g
  rw [l _ _ u,r _ _ v,e,o]
  simp only [u,Option.some.injEq,exists_eq_left']
  exact r₀.domain _ _ g

end Table

end IIR

end
