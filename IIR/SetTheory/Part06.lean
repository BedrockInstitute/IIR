import IIR.SetTheory.Part05

set_option autoImplicit false

section
/-! 把域外的行形要求写成纯标签和序对。不预设拆解用的辅助集。 -/

namespace SetLogic.Seven
variable {D : Type}

namespace Graph
variable (m : D → D → Prop)

/-- 固定有限标签。内部的一般变量下标在 lookup_next 中不受此外部编号限制。 -/
def glyph : Nat → D → Prop
  | 0, t => empty m t
  | k+1, t => ∃ u, single m t u ∧ glyph k u

def shape (k : Nat) (e i j : D) : Prop :=
  ∃ t q, glyph m k t ∧ ordered m e t q ∧ ordered m q i j

theorem glyph_of_tag {k : Nat} {A t : D} (h : tag m k A t) : glyph m k t := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih =>
    obtain ⟨u, _, hu, g⟩ := h
    exact ⟨u, hu, ih g⟩

end Graph
open Graph

namespace Valid
variable {M : Model D} (v : Valid M) {t e i j d : D} {k : Nat}
include v

theorem bound_glyph (h : glyph M.mem k t) : ∃ A, Graph.tag M.mem k A t := by
  induction k generalizing t with
  | zero => exact ⟨t, h⟩
  | succ k ih =>
    obtain ⟨u, hu, g⟩ := h
    obtain ⟨A, a⟩ := ih g
    obtain ⟨B, b, ub⟩ := v.put A u
    exact ⟨B, u, ub, hu, tag_up b a⟩

theorem bounded_shape :
    shape M.mem k e i j ↔ ∃ A, Graph.tagged M.mem k A e i j := by
  constructor
  · rintro ⟨t, q, ht, p, u⟩
    obtain ⟨A, g⟩ := v.bound_glyph ht
    obtain ⟨B, b, w⟩ := v.put_list A [t,q]
    exact ⟨B, t, w _ (by simp), q, w _ (by simp), tag_up b g, p, u⟩
  · rintro ⟨_, t, _, q, _, ht, p, u⟩
    exact ⟨t, q, glyph_of_tag _ ht, p, u⟩

theorem eval_shape (E : LeftSubst M.mem) (p : shape M.mem k e i j) :
    proved M.mem e d ↔ effect M.mem i j d k := by
  obtain ⟨_, g⟩ := v.bounded_shape.mp p
  exact v.evaluation E g

theorem divide (E : LeftSubst M.mem) (X e f a : D)
    (disjoint : ∀ x, M.mem x X → (answer M.mem e x a ↔ ¬answer M.mem f x a)) :
    ∃ Z, sub M.mem Z X ∧ ∀ x, M.mem x X → (M.mem x Z ↔ answer M.mem e x a) := by
  have joint (x : D) (hx : M.mem x X) : answer M.mem e x a ∨ answer M.mem f x a := by
    by_cases h : answer M.mem f x a
    · exact .inr h
    · exact .inl ((disjoint x hx).mpr h)
  obtain ⟨Z, z⟩ := v.complementary E X e f a joint (fun x hx g => (disjoint x hx).mp g)
  exact ⟨Z, fun x h => ((z x).mp h).1,
    fun x hx => ⟨fun h => ((z x).mp h).2, fun h => (z x).mpr ⟨hx,h⟩⟩⟩

end Valid
end SetLogic.Seven

end

section
/-! 由母域的 KP 和原 inside(d,L⋆) 在 d 中得到 所有语义条件。 -/

namespace SetLogic.Seven
open Graph
variable {D : Type}

/-- 仅包含第一节的有限运算、逐行方程和两条统一条件。 -/
structure LocalRules (M : Model D) : Prop where
  subst : LeftSubst M.mem
  zero : ∃ z, Graph.empty M.mem z
  pair : ∀ x y, ∃ z, Graph.exactPair M.mem z x y
  union : ∀ b, ∃ u, ∀ x, M.mem x u ↔ ∃ z, M.mem z b ∧ M.mem x z
  inf : ∃ x, Infinite M x
  read_zero : ∀ {z d x b a}, Graph.empty M.mem z → Graph.ordered M.mem d b a →
    (readAt M.mem z d x ↔ same M.mem x b)
  read_next : ∀ {k i d x b a}, Graph.single M.mem k i → Graph.ordered M.mem d b a →
    (readAt M.mem k d x ↔ readAt M.mem i a x)
  eval : ∀ {n e i j d}, shape M.mem n e i j →
    (proved M.mem e d ↔ effect M.mem i j d n)
  separate : ∀ X e f a,
    (∀ x, M.mem x X → (answer M.mem e x a ↔ ¬answer M.mem f x a)) →
      ∃ Z, sub M.mem Z X ∧ ∀ x, M.mem x X → (M.mem x Z ↔ answer M.mem e x a)
  collect : ∀ X e a, (∀ x, M.mem x X → ∃ y, reply M.mem e y x a) →
    ∃ B, ∀ x, M.mem x X → ∃ y, M.mem y B ∧ reply M.mem e y x a

variable {M : Model D} {d : D}

theorem Valid.local_rules (v : Valid M) (E : LeftSubst M.mem)
    (z : ∃ x, Graph.empty M.mem x) (i : ∃ x, Infinite M x) : LocalRules M :=
  ⟨E, z, v.exact_pair, v.exact_union, i, fun h p => v.lookup_zero E h p,
    fun h p => v.lookup_next E h p, fun h => v.eval_shape E h, v.divide E, v.collect_replies E⟩

/-- 双向包含在传递域的内外一致。 -/
theorem same_domain (tr : Transitive M d) {x y : {x // M.mem x d}} :
    same (onDomain M d).mem x y ↔ Same M x.val y.val := by
  constructor
  · intro h z
    exact ⟨fun f => h.1 ⟨z, tr x.property f⟩ f, fun f => h.2 ⟨z, tr y.property f⟩ f⟩
  · intro h
    exact ⟨fun z f => (h z.val).mp f, fun z f => (h z.val).mpr f⟩

theorem domain_subst (ext : BaseExt M) (tr : Transitive M d) : LeftSubst (onDomain M d).mem :=
  fun x y z h => ext x.val y.val z.val ((same_domain tr).mp h)

theorem domain_valid (h : Interior M d table) : Valid (onDomain M d) :=
  fun c hc => (true_domain M d c.val).mpr (h.2.2 c hc)

theorem domain_inf (h : Interior M d table) : ∃ x, Infinite (onDomain M d) x := by
  obtain ⟨x, hx, ⟨y, hy⟩, step⟩ := h.2.1
  refine ⟨⟨x,hx⟩, ⟨⟨y,h.trans hx hy⟩, hy⟩, fun a ha => ?_⟩
  obtain ⟨b, hb, ab⟩ := step a.val ha
  exact ⟨⟨b, h.trans hx hb⟩, hb, ab⟩

/-- 只用母域对 x∉d 的归纳取得 d 内空集。 -/
theorem domain_zero (k : KPRules M) (h : Interior M d table) :
    ∃ z, Graph.empty (onDomain M d).mem z := by
  apply Classical.byContradiction
  intro bad
  have g : SetInd M (fun x => ¬M.mem x d) :=
    k.induction (.nmem 0 1) .negative (cons d Fin.elim0)
  obtain ⟨x, hx⟩ := h.inhabited
  exact g (fun a ih ha => bad ⟨⟨a,ha⟩, fun y f => ih y.val f y.property⟩) x hx

theorem domain_rules (k : KPRules M) (h : Interior M d table) :
    LocalRules (onDomain M d) :=
  (domain_valid h).local_rules (domain_subst k.ext h.trans) (domain_zero k h) (domain_inf h)

end SetLogic.Seven

end

section
/-! 将内域 L、H 直接表示为母域的纯有界式，供母域逐式集合归纳与分离使用。 -/

namespace SetLogic.Seven
open Expr
variable {D : Type} {M : Model D} {n : Nat} {h : D}

theorem absolute_expr (tr : Transitive M h) (ρ : Fin n → {x // M.mem x h}) (e : Expr n) :
    Holds (onDomain M h) ρ e ↔ Holds M (Subtype.val ∘ ρ) e :=
  (sat_domain M h ρ e.form).trans (e.cert.absolute tr (fun i => (ρ i).property))

theorem ordered_domain (tr : Transitive M h) (p x y : {x // M.mem x h}) :
    Graph.ordered (onDomain M h).mem p x y ↔ Graph.ordered M.mem p.val x.val y.val := by
  let ρ := cons p (cons x (cons y Fin.elim0))
  exact (holds_ordered _ ρ 0 1 2).symm.trans
    ((absolute_expr tr ρ _).trans (holds_ordered M _ 0 1 2))

end SetLogic.Seven

end

section
namespace SetLogic.Formula

macro "formula_step" : tactic =>
  `(tactic| first
    | apply Defines.mem
    | apply Index.var
    | apply Defines.eq
    | apply Defines.conj
    | apply Defines.disj
    | apply Defines.iff
    | apply Defines.not
    | apply Defines.ball
    | apply Defines.bex
    | apply Defines.implies
    | apply Defines.all
    | apply Defines.ex
    | unfold enter)

macro "compile_formula" : tactic =>
  `(tactic| repeat' formula_step)
end SetLogic.Formula

/-! 已核验谓词的参数代入和有序对的有界拆解。 -/
namespace SetLogic.Formula
open Seven
variable {n : Nat} {c : Class}

def at1 {P : (D : Type) → Model D → D → Prop}
    (d : Defines c (n := 1) (fun D M ρ => P D M (ρ 0)))
    {v0 : Val n} (i0 : Index v0) :
    Defines c (n := n) (fun D M ρ => P D M (v0 D M ρ)) := by
  refine (d.place (cons i0.pos Fin.elim0)).change ?_
  intro D M _ ρ
  rw [i0.read]
  rfl

def dPair (c : Class) :
    Defines c (n := 3) (fun _ M ρ => Graph.ordered M.mem (ρ 0) (ρ 1) (ρ 2)) :=
  ⟨(Seven.ordered 0 1 2).form, by
    have a := (Seven.ordered (n := 3) 0 1 2).cert
    cases c with
    | bounded => exact a
    | unbounded => exact a.pure, fun M _ ρ => holds_ordered M ρ 0 1 2⟩

def dEmpty (c : Class) :
    Defines c (n := 1) (fun _ M ρ => Graph.empty M.mem (ρ 0)) :=
  ⟨(Seven.empty 0).form, by
    have a := (Seven.empty (n := 1) 0).cert
    cases c with
    | bounded => exact a
    | unbounded => exact a.pure, fun M _ ρ => holds_empty M ρ 0⟩

macro "pair_step" : tactic =>
  `(tactic| first | apply SetLogic.Formula.project | apply SetLogic.Formula.op | apply SetLogic.Formula.nil | formula_step)

end SetLogic.Formula

end

section
/-! 项目原始递归程序。复合的有限向量用 Fin 函数表示。递归步按旧首数、旧值、尾参的顺序取值。 -/
namespace SetLogic

inductive PR : Nat → Type
  | null {n : Nat} : PR n
  | next : PR 1
  | var {n : Nat} (i : Fin n) : PR n
  | comp {m n : Nat} (f : PR m) (g : Fin m → PR n) : PR n
  | prec {n : Nat} (z : PR n) (s : PR (n+2)) : PR (n+1)

namespace PR
variable {D N : Type} {M : Model D} {w : D} {k m n : Nat}

def eval : {n : Nat} → PR n → (Fin n → Nat) → Nat
  | _, .null, _ => 0
  | _, .next, x => (x 0).succ
  | _, .var i, x => x i
  | _, .comp f g, x => eval f (fun i => eval (g i) x)
  | _, .prec z s, x =>
    let tail := fun i => x i.succ
    Nat.rec (eval z tail) (fun i u => eval s (cons i (cons u tail))) (x 0)

def args (y x : N) : Fin 2 → N := cons y (cons x Fin.elim0)
def holds (q : PR 2) (y x : Nat) : Prop := eval q (args y x) = 0

/-- 同一语法在外部自然数和模型的内部自然数上分别满足计算方程。 -/
structure Algebra (N : Type) where
  zero : N
  succ : N → N
  run : {n : Nat} → PR n → (Fin n → N) → N
  null {n : Nat} (x : Fin n → N) : run .null x = zero
  next (x : Fin 1 → N) : run .next x = succ (x 0)
  var {n : Nat} (i : Fin n) (x : Fin n → N) : run (.var i) x = x i
  comp {m n : Nat} (f : PR m) (g : Fin m → PR n) (x : Fin n → N) :
    run (.comp f g) x = run f (fun i => run (g i) x)
  base {n : Nat} (z : PR n) (s : PR (n+2)) (x : Fin n → N) : run (.prec z s) (cons zero x) = run z x
  step {n : Nat} (z : PR n) (s : PR (n+2)) (i : N) (x : Fin n → N) :
    run (.prec z s) (cons (succ i) x) =
      run s (cons i (cons (run (.prec z s) (cons i x)) x))

open Seven.Graph
abbrev Digits (M : Model D) (w : D) := {x // M.mem x w}
def Follows (M : Model D) (x y : D) :=
  M.mem x y ∧ sub M.mem x y ∧ ∀ z, M.mem z y → M.mem z x ∨ z = x
structure Natural (M : Model D) (w : D) : Prop where
  trans : Transitive M w
  hereditary : ∀ x, M.mem x w → Transitive M x
  linear : ∀ x, M.mem x w → ∀ y, M.mem y w → M.mem x y ∨ x = y ∨ M.mem y x
  first : ∃ x, M.mem x w ∧ Seven.Graph.empty M.mem x
  closed : ∀ x, M.mem x w → ∃ y, M.mem y w ∧ Follows M x y
  cases : ∀ x, M.mem x w → Seven.Graph.empty M.mem x ∨ ∃ y, M.mem y x ∧ Follows M y x

structure Frame (M : Model D) (w : D) : Prop where
  kp : KPRules M
  ext : Extensional M
  nat : Natural M w

namespace Frame
noncomputable section
variable (f : Frame M w)

def pair (a b : D) := (Horn.modelStock f.kp).mkPair a b

def tuple : {n : Nat} → (Fin n → D) → D → D
  | 0, _, y => y
  | _+1, x, y => f.pair (x 0) (tuple (fun i => x i.succ) y)

def At (g : D) (x : Fin n → Digits M w) (y : Digits M w) :=
  M.mem (f.tuple (fun i => (x i).val) y.val) g

def HasGraph (r : (Fin n → Digits M w) → Digits M w) :=
  ∃ g, ∀ x y, f.At g x y ↔ r x = y

structure Correct (a : Algebra (Digits M w)) : Prop where
  first : Seven.Graph.empty M.mem a.zero.val
  next : ∀ i, Follows M i.val (a.succ i).val
  graphs : ∀ {n : Nat} (q : PR n), f.HasGraph (a.run q)

end
end Frame

def SetInduction (M : Model D) (w : D) (r : Digits M w → Digits M w → Prop) : Prop :=
  ∀ X, sub M.mem X w →
    (∀ x : Digits M w, (∀ y : Digits M w, r y x → M.mem y.val X) → M.mem x.val X) →
    ∀ x : Digits M w, M.mem x.val X

def Algebra.rel (a : Algebra N) (q : PR 2) (y x : N) := a.run q (args y x) = a.zero

end PR
end SetLogic

end

section
/-! 给定模型中的可定义族。只向原语法添有限多个参数，使实际数域和图都可在参数位出现。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

structure Scope (D X : Type) where
  available : (X → D) → Prop
  const (x : D) : available (fun _ => x)

variable {s : Scope D X} {t : Scope D Y} {π : Y → X} {z : Y → D}
variable {P Q : X → Prop} {u v : X → D}

def Scope.bind (s : Scope D X) (π : Y → X) (z : Y → D) : Scope D Y where
  available a := a = z ∨ ∃ b, s.available b ∧ ∀ y, a y = b (π y)
  const x := .inr ⟨_,s.const x,fun _ => rfl⟩

def Scope.fixed (D : Type) : Scope D Unit where
  available _ := True
  const _ := trivial

def Scope.one (z : X → D) : Scope D X := (Scope.fixed D).bind (fun _ => ()) z

def Scope.map (s : Scope D X) (t : Scope D Y) (π : Y → X) :=
  ∀ {a : X → D}, s.available a → t.available (a ∘ π)

theorem Scope.top (s : Scope D X) (π : Y → X) (z : Y → D) : (s.bind π z).available z :=
  .inl rfl

theorem Scope.pull (s : Scope D X) (π : Y → X) (z : Y → D) : s.map (s.bind π z) π :=
  fun {_} a => .inr ⟨_,a,fun _ => rfl⟩

def Express (M : Model D) (c : Formula.Class) (s : Scope D X) (P : X → Prop) : Prop :=
  ∃ n, ∃ ρ : Fin n → X → D, (∀ i, s.available (ρ i)) ∧
    ∃ A : F n, Good c A ∧ ∀ x, Sat M (fun i => ρ i x) A ↔ P x

namespace Express

theorem transport (a : Express M c s P) (h : ∀ x, P x ↔ Q x) : Express M c s Q := by
  rw [← show P = Q from funext fun x => propext (h x)]
  exact a

theorem reindex (a : Express M c s P) (f : s.map t π) : Express M c t (fun y => P (π y)) := by
  obtain ⟨n,ρ,v,B,b,e⟩ := a
  exact ⟨n,fun i => ρ i ∘ π,fun i => f (v i),B,b,fun y => e (π y)⟩

theorem pure (a : Express M c s P) : Express M .unbounded s P := by
  obtain ⟨n,ρ,v,B,b,e⟩ := a
  exact ⟨n,ρ,v,B,b.isPure,e⟩

theorem two (a : Express M c s P) (b : Express M c s Q) :
    ∃ n, ∃ ρ : Fin n → X → D, (∀ i, s.available (ρ i)) ∧
      ∃ A B : F n, Good c A ∧ Good c B ∧
        (∀ x, Sat M (fun i => ρ i x) A ↔ P x) ∧ (∀ x, Sat M (fun i => ρ i x) B ↔ Q x) := by
  obtain ⟨m,σ,r,A,a,e⟩ := a
  obtain ⟨n,τ,l,B,b,d⟩ := b
  let ρ : Fin (m+n) → X → D := Fin.addCases σ τ
  have left : ∀ i, ρ (Fin.castAdd n i) = σ i := Fin.addCases_left
  have right : ∀ i, ρ (Fin.natAdd m i) = τ i := Fin.addCases_right
  refine ⟨_,ρ,?_,ren (Fin.castAdd n) A,ren (Fin.natAdd m) B,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [left]; exact r _
    | right i => rw [right]; exact l _
  · cases c
    · exact Matrix.rename a _
    · exact Pure.rename a _
  · cases c
    · exact Matrix.rename b _
    · exact Pure.rename b _
  · intro x
    rw [sat_ren]
    simpa only [Function.comp_def,left] using e x
  · intro x
    rw [sat_ren]
    simpa only [Function.comp_def,right] using d x

theorem and (a : Express M c s P) (b : Express M c s Q) :
    Express M c s (fun x => P x ∧ Q x) := by
  obtain ⟨n,ρ,r,A,B,p,q,e,d⟩ := a.two b
  refine ⟨n,ρ,r,.and A B,?_,fun x => by rw [Sat,e x,d x]⟩
  cases c
  · exact Matrix.both p q
  · exact Pure.both p q

theorem or (a : Express M c s P) (b : Express M c s Q) :
    Express M c s (fun x => P x ∨ Q x) := by
  obtain ⟨n,ρ,r,A,B,p,q,e,d⟩ := a.two b
  refine ⟨n,ρ,r,.or A B,?_,fun x => by rw [Sat,e x,d x]⟩
  cases c
  · exact Matrix.either p q
  · exact Pure.join p q

theorem not (a : Express M c s P) : Express M c s (fun x => ¬P x) := by
  obtain ⟨n,ρ,r,A,p,e⟩ := a
  refine ⟨n,ρ,r,neg A,?_,fun x => by rw [sat_neg,e x]⟩
  cases c
  · exact Matrix.dual p
  · exact Pure.dual p

theorem imp (a : Express M c s P) (b : Express M c s Q) :
    Express M c s (fun x => P x → Q x) :=
  (a.not.or b).transport fun _ => Classical.or_iff_not_imp_left.trans (by simp)

theorem iff (a : Express M c s P) (b : Express M c s Q) :
    Express M c s (fun x => P x ↔ Q x) :=
  ((a.imp b).and (b.imp a)).transport fun _ => iff_iff_implies_and_implies.symm

theorem mem (a : s.available u) (b : s.available v) :
    Express M c s (fun x => M.mem (u x) (v x)) := by
  refine ⟨2,args u v,?_,.mem 0 1,?_,fun _ => Iff.rfl⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact a
    | succ i =>
      cases i using Fin.cases with
      | zero => exact b
      | succ j => exact Fin.elim0 j
  · cases c <;> constructor

theorem eq (e : Extensional M) (a : s.available u) (b : s.available v) :
    Express M c s (fun x => u x = v x) := by
  refine ⟨2,args u v,?_,eqv 0 1,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact a
    | succ i =>
      cases i using Fin.cases with
      | zero => exact b
      | succ j => exact Fin.elim0 j
  · have q : Matrix (eqv (0 : Fin 2) 1) := .both (matrix_subeq ..) (matrix_subeq ..)
    cases c
    · exact q
    · exact q.pure
  · intro x
    rw [sat_eqv]
    exact ⟨e _ _,fun h _ => by change M.mem _ (u x) ↔ M.mem _ (v x); rw [h]⟩

/-- 把某一自由坐标提至首位，支持重复和未使用的坐标。 -/
theorem pop {Q' : Y → Prop} (a : Express M c (s.bind π z) Q') (x₀ : D) :
    ∃ n, ∃ ρ : Fin n → X → D, (∀ i, s.available (ρ i)) ∧
    ∃ A : F (n+1), Good c A ∧
      ∀ y, Sat M (cons (z y) (fun i => ρ i (π y))) A ↔ Q' y := by
  obtain ⟨n,σ,b,B,e,h⟩ := a
  have r (i : Fin n) : ∃ v, s.available v ∧ ∃ j : Fin (n+1),
      ∀ y, σ i y = cons (z y) (fun _ : Fin n => v (π y)) j ∧ (j = 0 ∨ j = i.succ) := by
    rcases b i with f|⟨v,hv,h⟩
    · exact ⟨_,s.const x₀,0,fun y => ⟨congrFun f y,.inl rfl⟩⟩
    · exact ⟨v,hv,i.succ,fun y => ⟨by rw [cons_succ,h y],.inr rfl⟩⟩
  let ρ (i : Fin n) := (r i).choose
  have u (i : Fin n) : s.available (ρ i) := (r i).choose_spec.1
  let j (i : Fin n) := (r i).choose_spec.2.choose
  have t (i : Fin n) (y : Y) : σ i y = cons (z y) (fun _ : Fin n => ρ i (π y)) (j i) ∧
      (j i = 0 ∨ j i = i.succ) := (r i).choose_spec.2.choose_spec y
  refine ⟨n,ρ,u,ren j B,?_,?_⟩
  · cases c
    · exact Matrix.rename e _
    · exact Pure.rename e _
  · intro y
    rw [sat_ren]
    have same : (cons (z y) (fun i => ρ i (π y))) ∘ j = (fun i => σ i y) := by
      funext i
      obtain ⟨v,b⟩ := t i y
      simp only [Function.comp_apply]
      rw [v]
      rcases b with f|f <;> rw [f] <;> simp only [cons_zero, cons_succ]
    rw [same]
    exact h y

end Express

def Scope.extend (s : Scope D X) (z : Y → D) : Scope D (X × Y) :=
  s.bind Prod.fst (z ∘ Prod.snd)

theorem Scope.extend_last (s : Scope D X) (z : Y → D) :
    (s.extend z).available (fun x => z x.2) := s.top _ _

theorem Scope.extend_prev (z : Y → D) (p : s.available u) :
    (s.extend z).available (fun x => u x.1) := s.pull _ _ p

namespace Express
variable {B : D}

theorem all [Nonempty D] {p : X → D → Prop}
    (a : Express M .unbounded (s.extend id) (fun t => p t.1 t.2)) :
    Express M .unbounded s (fun x => ∀ y, p x y) := by
  obtain ⟨n,ρ,u,A,b,t⟩ := a.pop (Classical.choice (inferInstance : Nonempty D))
  exact ⟨_,ρ,u,.all A,Pure.each b,fun x => forall_congr' fun y => t (x,y)⟩

theorem ex [Nonempty D] {p : X → D → Prop}
    (a : Express M .unbounded (s.extend id) (fun t => p t.1 t.2)) :
    Express M .unbounded s (fun x => ∃ y, p x y) := by
  obtain ⟨n,ρ,u,A,b,t⟩ := a.pop (Classical.choice (inferInstance : Nonempty D))
  exact ⟨_,ρ,u,.ex A,Pure.some b,fun x => exists_congr fun y => t (x,y)⟩

theorem ball {p : X → Digits M B → Prop}
    (a : Express M c (s.extend Subtype.val) (fun t => p t.1 t.2)) :
    Express M c s (fun x => ∀ y, p x y) := by
  obtain ⟨n,ρ,u,A,b,t⟩ := a.pop B
  let j : Ren (n+1) (n+2) := up Fin.succ
  refine ⟨n+1,cons (fun _ => B) ρ,?_,SetLogic.ball 0 (ren j A),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact s.const B
    | succ i => rw [cons_succ]; exact u _
  · cases c
    · exact Matrix.every (Matrix.rename b j)
    · exact Pure.each (.join .negative (Pure.rename b j))
  · intro x
    rw [sat_ball]
    have e (y : Digits M B) :
        Sat M (cons y.val (fun i => cons (fun _ => B) ρ i x)) (ren j A) ↔ p x y := by
      rw [sat_ren]
      have h : cons y.val (fun i => cons (fun _ => B) ρ i x) ∘ j =
          cons y.val (fun i => ρ i x) := by
        funext i
        cases i using Fin.cases <;> simp [j,up]
      rw [h]
      exact t (x,y)
    exact ⟨fun h y => (e y).mp (h y.val y.property),
      fun h y hy => (e ⟨y,hy⟩).mpr (h _)⟩

theorem bex {p : X → Digits M B → Prop}
    (a : Express M c (s.extend Subtype.val) (fun t => p t.1 t.2)) :
    Express M c s (fun x => ∃ y, p x y) :=
  (ball (p := fun x y => ¬p x y) a.not).not.transport fun _ => by simp

theorem expose {p : Y → Prop} (a : Express M c (Scope.one z) p) (x₀ : D) :
    ∃ n, ∃ ρ : Fin n → D, ∃ A : F (n+1), Good c A ∧ ∀ y, Sat M (cons (z y) ρ) A ↔ p y := by
  obtain ⟨n,u,_,A,b,f⟩ := a.pop x₀
  exact ⟨_,fun i => u i (),A,b,f⟩

theorem induction {p : D → Prop} (a : Express M c (Scope.one id) p)
    (k : KPRules M) : SetInd M p := by
  obtain ⟨n,ρ,A,b,f⟩ := a.expose (Classical.choice k.nonempty)
  have r := k.induction A b.isPure ρ
  rw [show (fun x => Sat M (cons x ρ) A) = p from funext fun x => propext (f x)] at r
  exact r

theorem sep {p : Digits M B → Prop} (a : Express M .bounded (Scope.one Subtype.val) p)
    (k : KPRules M) : ∃ b, sub M.mem b B ∧ ∀ x, M.mem x.val b ↔ p x := by
  obtain ⟨n,ρ,A,b,f⟩ := a.expose B
  obtain ⟨z,t⟩ := k.sep A b ρ B
  exact ⟨z,fun x hx => ((t x).mp hx).1,fun x =>
    (t x.val).trans ((and_iff_right x.property).trans (f x))⟩

theorem collect {p : Digits M B → D → Prop}
    (a : Express M .bounded ((Scope.one Subtype.val).extend id) (fun t => p t.1 t.2))
    (k : KPRules M) (total : ∀ x, ∃ y, p x y) : ∃ b, ∀ x, ∃ y, M.mem y b ∧ p x y := by
  obtain ⟨n,ρ,v,A,b,f⟩ := a.pop B
  have alt (i : Fin n) : ∃ d, ∃ j : Fin (n+1), ∀ x, ρ i x = cons x.val (fun _ : Fin n => d) j ∧
      (j = 0 ∨ j = i.succ) := by
    rcases v i with e|⟨a,_,u⟩
    · exact ⟨B,0,fun x => ⟨congrFun e x,.inl rfl⟩⟩
    · exact ⟨a (),i.succ,fun x => ⟨by rw [cons_succ,u],.inr rfl⟩⟩
  let τ i := (alt i).choose
  let j i := (alt i).choose_spec.choose
  have col (x : Digits M B) (y : D) :
      Sat M (cons y (cons x.val τ)) (ren (up j) A) ↔ p x y := by
    rw [sat_ren]
    have e : cons y (cons x.val τ) ∘ up j = cons y (fun i => ρ i x) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [Function.comp_apply, up, cons_succ]
        have s : ρ i x = cons x.val (fun _ : Fin n => τ i) (j i) ∧
            (j i = 0 ∨ j i = i.succ) := (alt i).choose_spec.choose_spec x
        rw [s.1]
        rcases s.2 with e|e <;> simp only [e,cons_zero,cons_succ]
    rw [e]
    exact f (x,y)
  obtain ⟨t,h⟩ := k.col _ (Matrix.rename b (up j)) τ B (fun x hx => by
    obtain ⟨y,hy⟩ := total ⟨x,hx⟩
    exact ⟨y,(col ⟨x,hx⟩ y).mpr hy⟩)
  refine ⟨t,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := h x.val x.property
  exact ⟨y,hy,(col x y).mp hxy⟩

end Express
end SetLogic.PR

end
