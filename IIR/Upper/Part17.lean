import IIR.Upper.Part16

set_option autoImplicit false

section
/-! 数字载体在第零层已精确解码。反向在每个内数上给出该行
任意两个真实载荷的关联，量词覆盖非标准行。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)
open Table
variable {f} {T S : Predicate (Digits M w)} {n d : Nat}
    {e x y z : Digits M w} (s : Series (machine f) (rules (machine f)) n T)

theorem seal_seen {B : Type} {m : Machine B} {v : View m M w}
    {N : Relation B} {T : Predicate B} (u : Basic v N) (h : Basic v T) (k : Key B) :
    Basic v (fun i => ∀ x y, N i x → N i y → Node m T k m.zero x y) := by
  apply seen1
  intro X s a p
  have g := (u.any _).use p
  apply Seen.all
  apply Seen.all
  exact (g.down.down.use (Seen.new s v).down).imp
    ((g.down.down.use (Seen.new _ _)).imp
      ((h.any _).node (.address _ k) (.fixed _ _) (Seen.new s v).down (Seen.new _ _)))

include s

theorem as_node (d : Nat) (e : Digits M w) : ∀ i x y,
    Num f i x → Num f i y → Node (machine f) T (numeralKey (machine f) d e) (machine f).zero x y := by
  refine num_induction f (seal_seen (num_basic f) s.basic _) ?_ ?_
  · intro x y h k
    obtain rfl := (num_zero f).mp h
    obtain rfl := (num_zero f).mp k
    exact node_zero s d e
  intro i ih x y h k
  obtain ⟨g,u,rfl,a,p⟩ := (num_next f).mp h
  obtain ⟨g',v,rfl,b,q⟩ := (num_next f).mp k
  exact node_next s a b (ih _ _ p q)

theorem number_relation (d : Nat) (e : Digits M w) :
    Q (machine f) T (numberCode (machine f) d e) = Same (Num f) := by
  funext x y
  apply propext
  refine ⟨read_number s,?_⟩
  rintro ⟨i,h,k⟩
  have u := has_number s d e
  rw [key_eq] at u ⊢
  rw [readCarrier s u]
  exact as_node s d e i x y h k

theorem number_form (d : Nat) (e e' : Digits M w) :
    Ordinary.Form (machine f) T d e e' ℕᵢ (Same (Num f)) := by
  apply Ordinary.Form.intro
  rw [eval_numbers (exactMachine f),eval_numbers (exactMachine f)]
  exact ⟨_,_,rfl,rfl,⟨has_number s d e,has_number s d e',
    (number_relation s d e).trans (number_relation s d e').symm⟩,number_relation s d e⟩

end
end IIR.Counting

end

section
/-! 真实二元 PR 边只在程序返回模型的零时可居住。
两边的实参项可在未来环境中改换载荷，判定不改。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

open Table Write Ordinary Schema

theorem eval_edge {A : Type} {m : Machine A} (h : m.Exact)
    {d : Nat} {e t : A} {q : PR 2} {a b : Term}
    (g : Eval m d e (interpret q (PR.args a b)) = some t) :
    Eval m d e (edge q a b) = some (Table.path m (numberCode m d e) t (startPayload m)) := by
  simp only [edge,ident,eval_app h,eval_const,Realize.code,eval_numbers h,
    Realize.call_first,Realize.eq_at,g,Realize.eq_next,eval_zero h,Realize.eq_end h]

variable {f} {q : PR 2} {d : Nat} {e e' x y i j : Digits M w} {a b : Term}

theorem binary_run (q : PR 2)
    (p : Represents f d e a i) (r : Represents f d e b j) :
    Represents f d e (interpret q (PR.args a b)) (f.arithmetic.run q (PR.args i j)) := by
  apply interpret_rep
  intro k
  cases k using Fin.cases with
  | zero => exact p
  | succ k =>
    cases k using Fin.cases with
    | zero => exact r
    | succ k => exact Fin.elim0 k

def Evidence (f : Frame M w) (q : PR 2) (i j : Digits M w) : Relation (Digits M w) :=
  fun u v => f.arithmetic.rel q i j ∧ Apart (machine f).zero u v

theorem num_start (f : Frame M w) : Num f f.arithmetic.zero (startPayload (machine f)) :=
  (num_zero f).mpr rfl

theorem aligned_zero (p : Num f i x) :
    Same (Num f) x (startPayload (machine f)) ↔ i = f.arithmetic.zero := by
  constructor
  · rintro ⟨k,u,v⟩
    exact (num_unique f p u).trans (num_unique f v (num_start f))
  intro h
  exact ⟨_,p,h.symm ▸ num_start f⟩

variable {T : Predicate (Digits M w)} {n : Nat} (s : Series (machine f) (rules (machine f)) n T)
include s

theorem edge_form (q : PR 2)
    (p : Represents f d e a i) (r : Represents f d e b j)
    (p' : Represents f d e' a i) (r' : Represents f d e' b j) :
    Form (machine f) T d e e' (edge q a b) (Evidence f q i j) := by
  obtain ⟨u,hu,pu⟩ := binary_run q p r .here
  obtain ⟨v,hv,pv⟩ := binary_run q p' r' .here
  apply Form.intro
  rw [eval_edge (exactMachine f) hu,eval_edge (exactMachine f) hv]
  have a₀ : TypeEq (machine f) T (numberCode (machine f) d e) (numberCode (machine f) d e') :=
    ⟨has_number s d e,has_number s d e',
      (number_relation s d e).trans (number_relation s d e').symm⟩
  have a₁ : Q (machine f) T (numberCode (machine f) d e) u v := by
    rw [number_relation s d e]
    exact ⟨_,pu,pv⟩
  have a₂ : Q (machine f) T (numberCode (machine f) d e) (startPayload (machine f)) (startPayload (machine f)) := by
    rw [number_relation s d e]
    exact ⟨_,num_start f,num_start f⟩
  have h := path_eq s.checks a₀ a₁ a₂
  refine ⟨_,_,rfl,rfl,h,?_⟩
  rw [(s.checks.origin.correct.identity _ _ _ h.1).2.2.2]
  unfold Table.Identity
  rw [number_relation s d e,aligned_zero pu]
  rfl

end
end IIR.Counting

end

section
/-! 展开对象前驱域，读回两个数载荷、同一个前驱内数
以及一条真实 PR 边。反向也给每个内数和每对任意载荷的入域证。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

open Table Write Ordinary Schema

def PriorEdge (q : PR 2) (j : Digits M w) : Relation (Digits M w) := fun x y =>
  ∃ i a b, Num f i a ∧ Num f i b ∧ f.arithmetic.rel q i j ∧
    x = (machine f).pair a (machine f).zero ∧ y = (machine f).pair b (machine f).zero

def PriorEdgeTail (q : PR 2) (j a b : Digits M w) : Relation (Digits M w) :=
  fun x y => ∃ i, Num f i a ∧ Num f i b ∧ Evidence f q i j x y

variable {f} {q : PR 2} {d : Nat} {e e' i j a b : Digits M w} {t : Term}

theorem tail_edge (q : PR 2) (j : Digits M w) (x : Num f i a) (y : Num f i b) :
    PriorEdgeTail f q j a b = Evidence f q i j := by
  funext u v
  apply propext
  constructor
  · rintro ⟨n,p,_,h⟩
    exact num_unique f p x ▸ h
  exact fun h => ⟨_,x,y,h⟩

theorem earlier_both (f : Frame M w) (q : PR 2) (j : Digits M w) :
    PriorEdge f q j = Both (machine f) (Same (Num f)) (PriorEdgeTail f q j) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨i,u,v,h,k,c,rfl,rfl⟩
    exact ⟨u,v,_,_,rfl,rfl,⟨i,h,k⟩,i,h,k,c,rfl,rfl⟩
  rintro ⟨u,v,z,w₁,rfl,rfl,_,i,h,k,c,rfl,rfl⟩
  exact ⟨i,u,v,h,k,c,rfl,rfl⟩

def earlierCode {A : Type} (m : Machine A) (d : Nat) (e : A) (q : PR 2) (t : Term) :=
  Table.sum m (numberCode m d e) (bundle m d e (fun y => edge q y t))

theorem eval_earlier {A : Type} {m : Machine A} (h : m.Exact)
    (d : Nat) (e : A) (q : PR 2) (t : Term) :
    Eval m d e (earlier q t).ty = some (earlierCode m d e q t) := by
  simp only [earlier,SumTy.ty,eval_app h,eval_const,Realize.code,eval_numbers h,
    Realize.call_first,Realize.sigma_at,bundle_eval,Realize.sigma_end h]
  rfl

variable {T : Predicate (Digits M w)} {n : Nat} (s : Series (machine f) (rules (machine f)) n T)
include s

theorem earlier_form (q : PR 2) (r : Represents f d e t j) (r' : Represents f d e' t j) :
    Form (machine f) T d e e' (earlier q t).ty (PriorEdge f q j) := by
  apply Form.intro
  rw [eval_earlier (exactMachine f),eval_earlier (exactMachine f),earlier_both]
  have u := (number_form s d e e').read
  rw [eval_numbers (exactMachine f),eval_numbers (exactMachine f)] at u
  apply Describes.sigma (b := bundle (machine f) d e (fun y => edge q y t))
    (d := bundle (machine f) d e' (fun y => edge q y t)) s.checks u
  intro x y k
  obtain ⟨i,h,g⟩ := k
  rw [bundle_run _ _ _ _ (exactMachine f),bundle_run _ _ _ _ (exactMachine f),tail_edge q j h g]
  exact (edge_form s q (constant_rep (Present.last (exactMachine f)) h) (r.later (.more .here x))
    (constant_rep (Present.last (exactMachine f)) g) (r'.later (.more .here y))).read

theorem earlier_read (q : PR 2) (r : Represents f d e t j) :
    Has (machine f) T (earlierCode (machine f) d e q t) ∧ Q (machine f) T (earlierCode (machine f) d e q t) = PriorEdge f q j := by
  have u := (earlier_form s q r r).read
  rw [eval_earlier (exactMachine f)] at u
  exact ⟨u.both.1.1,u.both.2⟩

end
end IIR.Counting

end

section
/-! 前驱检验在原模型内有界。给定任意真实前驱可发放一条
实际参数，第一投影如实交还前驱的载荷。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

open Table Write Ordinary

theorem visible_order (q : PR 2) {X : Type} {s : Scope D X}
    {x y : X → Digits M w} (a : Seen (actual f) s x) (b : Seen (actual f) s y) :
    Seen (actual f) s (fun t => f.arithmetic.rel q (x t) (y t)) :=
  ⟨Named.equal (f.name₂ q (p := x) (r := y) a.ok b.ok)
     (Named.fixed f.ext f.arithmetic.zero)⟩

variable {f} {q : PR 2} {i j : Digits M w}

theorem issue_prior (p : f.arithmetic.rel q i j) :
    ∃ x, Num f i x ∧ PriorEdge f q j ((machine f).pair x (machine f).zero) ((machine f).pair x (machine f).zero) := by
  obtain ⟨x,h⟩ := num_total f i
  exact ⟨x,h,i,x,x,h,h,p,rfl,rfl⟩

def projection {A : Type} (m : Machine A) (d : Nat) (e : A) (q : PR 2) (t : Term) :=
  bundle m d e (earlier q t).fst

theorem run_projection {A : Type} {m : Machine A} (h : m.Exact)
    (d : Nat) (e : A) (q : PR 2) (t : Term) (x u : A) :
    m.ap (projection m d e q t) (m.pair x u) = some x := by
  rw [projection,bundle_run _ _ _ _ h]
  simp only [earlier,SumTy.fst,eval_app h,eval_const,Realize.code,eval_numbers h,
    Realize.call_first,Realize.fst_at,bundle_eval,Realize.fst_next,eval_bound,Realize.fst_end]

variable {T : Predicate (Digits M w)} {n : Nat} (s : Series (machine f) (rules (machine f)) n T)
include s

theorem has_numeral {x : Digits M w} (r : Num f i x) :
    (Ordinary.target s (exactMachine f)).has
      ((Ordinary.target s (exactMachine f)).eval Descent.root (machine f).zero) (some x) (some x) := by
  refine ⟨_,eval_numbers (exactMachine f) 0 (machine f).zero,lifted.mpr ?_⟩
  change Q (machine f) T (numberCode (machine f) 0 (machine f).zero) x x
  rw [number_relation s]
  exact ⟨_,r,r⟩

end
end IIR.Counting

end

section
/-! 按观测到的数取秩。在同类中最早的见证上，若每个前驱仍有更早的见证，
则精确的模型内最小秩图满足全体前驱下降。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {N : Type} {F : Operator (Digits M w)} {a i j T : D}
variable {C L : Digits M w → Digits M w → Prop}
variable {x y : Digits M w}
variable (f : Frame M w)

theorem pointE (e : Extensional M) (T : D) {i : X → D} {x : X → Digits M w}
    (m : s.available i) (u : Named s x) :
    Express M .bounded s (fun y => Point M T (x y) (i y)) := by
  letI : Nonempty D := ⟨w⟩
  apply u.use (P := fun y z => Point M T z (i y))
  unfold Point
  apply Express.some (Scope.const _ T)
  exact Express.ord e (Scope.extend_last _ _)
    (Scope.extend_prev _ (Scope.extend_last _ _))
    (Scope.extend_prev _ (Scope.extend_prev _ m))

include f

end
end IIR.Epoch

end

section
/-! 一层读回只须覆盖自己的真实可及树。下一层可继续使用已有界的全部旧秩。
秩关系可由纯式表示，外部关系 L 不必预先给内部的良序证。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open Seven.Recode Seven.Graph
variable {N : Type} {F : Operator (Digits M w)} {a i j T R b : D}
variable {C L : Digits M w → Digits M w → Prop}
variable {x y : Digits M w}
variable (f : Frame M w)

structure Book (M : Model D) (w : D) (L : Digits M w → Digits M w → Prop) where
  bound : D
  node : D → Digits M w → Prop
  bounded : ∀ i x, node i x → M.mem i bound
  visible : ∀ {X : Type} {s : Scope D X} {i : X → D} {x : X → Digits M w},
    s.available i → Named s x → Express M .unbounded s (fun z => node (i z) (x z))
  next : ∀ i x, node i x → ∀ y, L y x → ∃ j, M.mem j i ∧ node j y

def Book.ready (b : Book M w L) (x : Digits M w) := ∃ i, b.node i x

include f

end
end IIR.Epoch

end

section
/-! 接到实际良序读回。可逐层给出可观察点的节点秩证明，
最后需要从已解释的标准自然数和自相关根值取得相应点的覆盖。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {A : Type} {V : Space A} {f : Frame M w} {q : PR 2}
variable {F : Operator (Digits M w)} {a : D}
variable {C : Digits M w → Digits M w → Prop}
open Descent

theorem Book.readable {L} (b : Book M w L) : Readable M w b.node :=
  fun {_ _ _ _} m p => b.visible m p

theorem Book.drops (b : Book M w (f.arithmetic.rel q)) : Drops f q b.node := b.next

def Book.reading (b : Book M w (f.arithmetic.rel q)) (num : Digits M w → A)
    (n : ∀ x, V.has (V.eval root V.zero) (some (num x)) (some (num x)))
    (r : ∀ x z, V.has (V.eval (target q) (V.pair V.zero (num x))) (some z) (some z) →
      b.ready x) : Reading f V q :=
  ⟨num,b.node,b.readable,b.drops,n,r⟩

end
end IIR.Epoch

end

section
/-! 用内数上的真实 PR 关系取得一张秩表。表的定义同时适用于模型中的非标准输入。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

theorem check {R : A → A → Prop} (p : Basic v R) : Check v (required R) := by
  intro X s P i e l
  unfold required
  apply Seen.all
  exact (((p.any s).down.use (Seen.new ..)).use l.down).imp (e.down.use (Seen.new ..))

theorem ask {R : A → A → Prop} (p : Basic v R) (x : A) :
    Arithmetic.Select v (fun y P => R y x → P y) := by
  intro X s P i e l
  exact (((p.any s).use e).use (.fixed ..)).imp (l.use e)

variable {R : Digits M w → Digits M w → Prop} (f : Frame M w)
variable (t : Transitive M d) (h : M.mem w d) (k : KPRules (onDomain M d))

include f

theorem real (q : PR 2) : Basic (actual f) (f.arithmetic.rel q) := by
  apply seen2
  intro X s x y i j
  exact Counting.visible_order f q i j

theorem inside (q : PR 2) (u : Frame (onDomain M d) ⟨w,h⟩) :
    Basic (within f t h u) (f.arithmetic.rel q) := by
  apply seen2
  intro X s x y i j
  refine ⟨(Named.equal (s := s) (w := ⟨w,h⟩)
    (p := fun z => u.arithmetic.apply₂ q (down t h (x z)) (down t h (y z)))
    (q := fun _ => down t h f.arithmetic.zero)
    (u.name₂ q (p := down t h ∘ x) (r := down t h ∘ y) i.ok j.ok) (Named.fixed u.ext (down t h f.arithmetic.zero))).transport ?_⟩
  intro z
  have a := sameRun f u t q (PR.args (x z) (y z))
  rw [args_down] at a
  change u.arithmetic.run q (PR.args (down t h (x z)) (down t h (y z))) = _ ↔ _
  rw [a,(down_inj t).eq_iff]
  rfl

theorem pointBook (b : Basic (actual f) R) (e : Origin.Ordinal M a) :
    ∃ p : Book M w R, ∀ x, p.ready x ↔ U M (required R) a x := by
  have v : Bounded M w (required R) := parent f (check b)
  obtain ⟨T,r⟩ := v.ranks f e
  let p : Book M w R := {
    bound := a
    node := fun i x => Point M T x i
    bounded := fun i x g => ((r.point f v).mp g).1
    visible := fun {_ _ _ _} h u => (pointE f.ext T h u).pure
    next := fun i x g y k => (r.earlier f v e g).mp (((r.point f v).mp g).2.new y k) }
  exact ⟨p,fun _ => (r.total f v e).symm⟩

end
end Access

end IIR

end

section
/-! 母域可用的进步集与严格下降的秩同时取得。无须指定任何外部良序。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

variable {R : Digits M w → Digits M w → Prop} (f : Frame M w)
variable (t : Transitive M d) (h : M.mem w d) (k : KPRules (onDomain M d))

def Settled (R : A → A → Prop) (G : A → Prop) := ∀ x, required R G x → G x

include f
theorem available (q : PR 2) (t : Transitive M d) (h : M.mem w d)
    (k : KPRules (onDomain M d)) :
    ∃ p : Book M w (f.arithmetic.rel q),
      Basic (actual f) p.ready ∧ Settled (f.arithmetic.rel q) p.ready := by
  let R := f.arithmetic.rel q
  let a := height f d
  have b := real f q
  have e := ordinal_height f t
  have u := inside f t h q (localFrame t h f k)
  have v : Bounded M w (required R) := parent f (check b)
  obtain ⟨p,g⟩ := pointBook f b e
  have same : p.ready = U M (required R) a := funext fun x => propext (g x)
  refine ⟨p,?_⟩
  rw [same]
  refine ⟨Seen.table (actual f) (v.within f e (Scope.const _ a) (fun _ => .inr rfl)),?_⟩
  exact close f t h k v (child f t h _ (check u)) (fun x => subject f t h _ (ask u x))

end
end Access

end IIR

end

section
/-! 对象可及树有一个数字字段、一批真前驱及一个携带原指标的终结字段。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Table Counting Write Realize
variable {n d₀ : Nat} {e x y z : A}

def origin (m : Machine A) (d : Nat) (e : A) (q : PR 2) : Key A :=
  ⟨m.succ m.zero,numberCode m d e,
    argAt m (numberCode m d e) (bundle m d e (Counting.node q))⟩

def endField (m : Machine A) (d : Nat) (e : A) (t : Write.Term) :=
  bundle m d e (fun _ => acc.stop t (star 0))

def branchAt (m : Machine A) (d : Nat) (e : A) (q : PR 2) (t : Write.Term) :=
  recAt m (earlierCode m d e q t) (projection m d e q t) (endField m d e t)

variable (h : m.Exact)
include h

theorem eval_end (d : Nat) (e x u : A) :
    m.ap (endField m (d+1) (m.pair e x) (bound d)) u =
      some (stopAt m x m.zero) := by
  rw [endField,bundle_run _ _ _ _ h]
  simp only [acc,Write.Params.stop,Write.Params.tag,Write.Params.atIndex,Write.star,Realize.star,
    Ordinary.eval_app h,Ordinary.eval_const,code,stop,eval_numbers h,bundle_eval,call_first,
    drop_index,drop_output,stop_index,stop_end h,Ordinary.eval_older h (Nat.lt_succ_self d),
    Ordinary.eval_bound]

theorem eval_node (d : Nat) (e x : A) (q : PR 2) :
    m.ap (bundle m d e (Counting.node q)) x =
      some (branchAt m (d+1) (m.pair e x) q (bound d)) := by
  rw [bundle_run _ _ _ _ h]
  simp only [Counting.node,acc,Write.Params.recField,Write.Params.tag,Write.Params.atIndex,
    Ordinary.eval_app h,Ordinary.eval_const,code,recField,eval_numbers h,eval_earlier h,
    bundle_eval,call_first,drop_index,drop_output,rec_at,rec_index,rec_end h]
  rfl

theorem eval_tree (d : Nat) (e : A) (q : PR 2) :
    Ordinary.Eval m d e (tree q) = some (origin m d e q).root := by
  simp only [tree,acc,Write.Params.arg,Write.Params.tag,Write.Params.atIndex,
    Ordinary.eval_app h,Ordinary.eval_const,code,arg,eval_numbers h,bundle_eval,call_first,
    drop_index,drop_output,arg_at,arg_end h]
  rfl

theorem eval_point {t : Write.Term} (q : PR 2)
    (g : Ordinary.Eval m d₀ e t = some x) :
    Ordinary.Eval m d₀ e (atPoint q t) = some ((origin m d₀ e q).type m x) := by
  rw [atPoint,Write.Params.family,Write.Params.tag]
  simp only [acc,Write.Params.atIndex,Ordinary.eval_app h,Ordinary.eval_const,code,
    eval_tree h,eval_numbers h,bundle_eval,g,call_first,markedFam_index,
    markedFam_output,markedFam_signature h,fam_end h]
  rfl

end
end Access

end IIR

end

section
/-! 载荷分三处核对。递归字段只要求能给每个真前驱发放一个实际分枝参数。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Table
variable {T S G : Predicate A} {N R : Relation A} {p : Key A}
variable {x y z u i j l r b a o k t : A}

def Good (N : Relation A) (G : Predicate A) (z : A) := ∀ i, N i z → G i

def Lists (m : Machine A) (T : Predicate A) (N R : Relation A) (a j i : A) :=
  ∀ k, R k i → ∃ y u, N k y ∧ Q m T a u u ∧ m.ap j u = some y

def certifies (m : Machine A) (T : Predicate A) (N R : Relation A)
    (G : Predicate A) (p : Key A) : Table.Motive A where
  visit _ := True
  payload t z _ _ :=
    (t = p.root → Good N G z) ∧
    (∀ y, t = stopAt m y m.zero → Q m T p.index y z) ∧
    (∀ a j b x i, t = recAt m a j b → N i x → Lists m T N R a j i →
      (∀ u, m.ap b u = some (stopAt m x m.zero)) → Good N G z)
  atNode z _ _ := Good N G z

theorem good_visible {X : Type} {s : Scope D X} {z : X → A}
    (h : Basic v N) (p : Basic v G) (a : Seen v s z) :
    Seen v s (fun x => Good N G (z x)) := by
  unfold Good
  apply Seen.all
  exact (((h.any s).down.use (Seen.new ..)).use a.down).imp
    ((p.any s).down.use (Seen.new ..))

theorem lists_visible {X : Type} {s : Scope D X} {a j i : X → A}
    (e : Basic v T) (h : Basic v N) (q : Basic v R)
    (l : Seen v s a) (r : Seen v s j) (t : Seen v s i) :
    Seen v s (fun x => Lists m T N R (a x) (j x) (i x)) := by
  unfold Lists
  have u := e.any s
  apply Seen.all
  refine ((((q.any s).down.use (Seen.new ..)).use t.down).imp ?_)
  apply Seen.ex
  have a₀ := ((h.any s).down.down.use (Seen.new ..).down).use (Seen.new ..)
  apply Seen.ex
  exact a₀.down.and ((u.down.down.down.rel l.down.down.down (Seen.new ..) (Seen.new ..)).and
    (r.down.down.down.act (Seen.new ..) (Seen.new ..).down))

theorem visible (e : Basic v T) (h : Basic v N) (q : Basic v R) (u : Basic v G) (p : Key A) :
    MotiveOK v (certifies m T N R G p) := by
  refine ⟨?_,?_,?_⟩
  · apply seen1
    intro X s a _
    exact Seen.truth ..
  · apply seen4
    intro X s a b c d t z _ _
    have k := e.any s
    have n := h.any s
    simp only [certifies,stopAt,recAt,Table.mark]
    repeat' first | apply good_visible h u | apply lists_visible e h q
                  | apply Seen.rel | arithmetic_fact | apply Seen.use
  apply seen3
  intro X s a b c o _ _
  exact good_visible h u o

end
end Access

end IIR

end
