import IIR.Upper.Part08

set_option autoImplicit false

section
/-! 直接观察对象方程的原始两端。任取初始环境和实参列，
逐个消去原式已有的外层 λ。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

theorem eval_q (e x : A) : (language m).eval .q (m.pair e x) = some x :=
  (language m).last ..

variable {m} (h : m.Exact)
include h

theorem wk_at (u : Expr) (e x : A) :
    (language m).eval u.wk (m.pair e x) = (language m).eval u e :=
  Language.weak (L := language m) h u e x

end IIR.Realize

end

section
/-! 写法为绑定变量、常项、应用时使用同一对读数。
单位和布尔的基本项直接回到末表。 -/
namespace IIR.Ordinary
open Table Write
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

theorem unit_form (s : Checks m p n T) (u v : A) (d : Nat) (i : Nat) :
    Form m T d u v (Write.unit i) (Apart m.zero) := by
  apply Form.intro
  have q := s.closed.unit
  exact ⟨_,_,eval_const _,eval_const _,⟨q,q,rfl⟩,s.origin.correct.unit q⟩

theorem bool_form (s : Checks m p n T) (u v : A) (d : Nat) :
    Form m T d u v Write.bool (Boolean m) := by
  apply Form.intro
  have q := s.closed.bit
  exact ⟨_,_,eval_const _,eval_const _,⟨q,q,rfl⟩,s.origin.correct.bit q⟩

theorem yes_self (m : Machine A) : Boolean m (Realize.yes m) (Realize.yes m) :=
  ⟨rfl,.inl rfl⟩

theorem no_self (m : Machine A) : Boolean m (Realize.no m) (Realize.no m) :=
  ⟨rfl,.inr rfl⟩

open SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact)
include s h

theorem unit_valid (l : i < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.unit i)) (.const (.unit i)) (Symbol.unit i).type :=
  constant s h (fun _ _ => Form.level s.checks l) (encode_unit s l) Γ

theorem star_valid (i : Nat) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.star i)) (.const (.star i)) (Symbol.star i).type :=
  constant s h (b := .star i) (R := Apart m.zero) (fun x y => unit_form s.checks x y 0 i) ⟨rfl,rfl⟩ Γ

theorem bool_valid (l : 0 < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const .bool) (.const .bool) Symbol.bool.type :=
  constant s h (fun _ _ => Form.level s.checks l) (encode_bool s l) Γ

theorem yes_valid (Γ : Ctx) :
    (target s h).Equal Γ (.const .yes) (.const .yes) Symbol.yes.type :=
  constant s h (b := .yes) (R := Boolean m) (fun x y => bool_form s.checks x y 0) (yes_self _) Γ

theorem no_valid (Γ : Ctx) :
    (target s h).Equal Γ (.const .no) (.const .no) Symbol.no.type :=
  constant s h (b := .no) (R := Boolean m) (fun x y => bool_form s.checks x y 0) (no_self _) Γ

theorem sole_valid (i : Nat) (Γ : Ctx) :
    (target s h).trueAt ((Rule.singleton i).law.goal Γ) := by
  apply equation s h (R := Maps m (Apart m.zero) (Apart m.zero))
  · intro u v
    simp only [Rule.law,sole,Write.bind,Maps]
    apply Form.prod h s.checks (unit_form s.checks u v 0 i)
    exact fun _ _ _ => unit_form s.checks _ _ _ i
  intro u v
  simp only [Rule.law,sole,Write.bind,Maps]
  apply relate_lam h
  intro x y e
  unfold star
  rw [eval_bound,eval_const,lifted]
  exact ⟨e.1,rfl⟩

end IIR.Ordinary

end

section
/-! 依赖布尔消去。每一支的结果关系按实际命中的布尔值取出。 -/
namespace IIR.Ordinary
open Table Write
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Test (m : Machine A) (T : A → Prop) (i : Nat) :=
  Maps m (Boolean m) (Univ m T i)

def Tests (m : Machine A) (T : A → Prop) (i : Nat)
    (R : A → Relation A) : Relation A :=
  All m (Test m T i) fun P _ =>
    Maps m (Fiber m T P (Realize.yes m)) <|
      Maps m (Fiber m T P (Realize.no m)) (R P)

abbrev Branches (m : Machine A) (T : A → Prop) (P : A) :=
  All m (Boolean m) fun z _ => Fiber m T P z

theorem test_form (h : m.Exact) (s : Checks m p n T) (l : i < n) (u v : A) :
    Form m T 0 u v (Write.bool ⟶ U i) (Test m T i) := by
  unfold Write.arrow Test Maps
  apply Form.prod h s (bool_form s u v 0)
  exact fun _ _ _ => Form.level s l

open SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact) {e f : Digits M w}
include s h

theorem tests_form {R : Digits M w → Relation (Digits M w)}
    {k : Term → Term} (l : i < n)
    (tail : ∀ P P', Test m T i P P' → ∀ x x', Fiber m T P (Realize.yes m) x x' →
      ∀ y y', Fiber m T P (Realize.no m) y y' →
      Form m T 3 (m.pair (m.pair (m.pair e P) x) y)
        (m.pair (m.pair (m.pair f P') x') y') (k (bound 0)) (R P)) :
    Form m T 0 e f
      (pi (Write.bool ⟶ U i) fun P => P ⬝ yes ⟶ P ⬝ no ⟶ k P)
      (Tests m T i R) := by
  unfold Tests Write.arrow Maps
  apply Form.prod h s.checks (test_form h s.checks l _ _)
  intro P P' t
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [eval_app h,Write.yes,eval_bound,eval_const,Realize.call_first]
    exact decode_lift s (t _ _ (yes_self _))
  intro x x' a
  apply Form.prod h s.checks
  · apply Form.intro
    rw [eval_app h,eval_app h,eval_older h (Nat.zero_lt_succ _),eval_older h (Nat.zero_lt_succ _)]
    simp only [Write.no,eval_bound,eval_const,Realize.call_first]
    exact decode_lift s (t _ _ (no_self _))
  exact tail P P' t x x' a

theorem cases_form (l : i < n) (e f : Digits M w) :
    Form m T 0 e f (Symbol.cases i).schema (Tests m T i (Branches m T)) := by
  simp only [Symbol.schema]
  apply tests_form s h (k := fun P => pi Write.bool fun b => P ⬝ b) l
  intro P P' t x x' _ y y' _
  unfold Branches
  apply Form.prod h s.checks (bool_form s.checks _ _ _)
  intro z z' v
  apply Form.intro
  simp only [Eval,Write.app,bound,Nat.reduceAdd,Nat.reduceSub,Expr.var,Realize.wk_at h,
    Realize.eval_q,Realize.eval_app h,Realize.call_first]
  exact decode_lift s (t _ _ v)

theorem cases_valid (l : i < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.cases i)) (.const (.cases i)) (Symbol.cases i).type := by
  apply constant s h (b := .cases i) (R := Tests m T i (Branches m T)) (cases_form s h l)
  intro P P' _
  simp only [Realize.code,Realize.cases_at,lifted]
  intro x x' g
  rw [Realize.cases_left,Realize.cases_left,lifted]
  intro y y' k
  rw [Realize.cases_right,Realize.cases_right,lifted]
  intro z z' v
  rcases v with ⟨rfl,rfl|rfl⟩
  · rw [m.zcase,m.zcase,lifted]
    exact g
  · rw [m.scase,m.scase,lifted]
    exact k

abbrev answer (m : Machine A) (t : Bool) :=
  if t then Realize.yes m else Realize.no m

theorem boolean_form (l : i < n) (t : Bool) (e f : Digits M w) :
    Form m T 0 e f (Rule.boolean i t).law.ty
      (Tests m T i fun P => Fiber m T P (answer m t)) := by
  simp only [Rule.law,boolEq,Write.bind]
  apply tests_form s h (k := fun P => P ⬝ (if t then yes else no)) l
  intro P P' j x x' _ y y' _
  apply Form.intro
  cases t <;> simp only [Bool.false_eq_true,↓reduceIte,Eval,Write.app,bound,
    Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Write.yes,Write.no,
    C,Realize.closed,Realize.call_first]
  · exact decode_lift s (j _ _ (no_self _))
  · exact decode_lift s (j _ _ (yes_self _))

theorem boolean_valid (l : i < n) (t : Bool) (Γ : Ctx) :
    (target s h).trueAt ((Rule.boolean i t).law.goal Γ) := by
  apply equation s h (r := .boolean i t) (R := Tests m T i fun P => Fiber m T P (answer m t))
    (boolean_form s h l t)
  intro e f
  simp only [Rule.law,boolEq,Write.bind,Tests,Maps]
  apply relate_lam h
  intro P P' _
  apply relate_lam h
  intro x x' g
  apply relate_lam h
  intro y y' k
  cases t <;> simp only [Bool.false_eq_true,↓reduceIte,Eval,Write.app,bound,Nat.reduceAdd,
    Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Write.yes,Write.no,
    C,Realize.closed,Realize.call_first,Realize.code,Realize.cases_at,Realize.cases_left,
    Realize.cases_right,Realize.cases_yes,Realize.cases_no,lifted]
  · exact k
  · exact g

end IIR.Ordinary

end

section
/-! 依赖和的两层参数。子类型留在末表，第二投影只在实取到的第一分量上读取纤维。 -/
namespace IIR.Ordinary
open Table Write
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def After (m : Machine A) (T : A → Prop) (i j : Nat) (R : A → A → Relation A) :=
  All m (Univ m T i) fun a _ => All m (Family m T a j) fun b _ => R a b

abbrev Pairs (m : Machine A) (T : A → Prop) (a b : A) :=
  Both m (Q m T a) fun x _ => Fiber m T b x

abbrev PairsOf (m : Machine A) (T : A → Prop) (R : A → A → A → Relation A) (a b : A) :=
  All m (Q m T a) fun x _ => Maps m (Fiber m T b x) (R a b x)

abbrev AtFirst (m : Machine A) (T : A → Prop) (b z : A) :=
  Through m T (m.call (some b) (m.ap m.left z))

theorem at_first (m : Machine A) (T : A → Prop) (b x y : A) :
    AtFirst m T b (m.pair x y) = Fiber m T b x := by
  unfold AtFirst
  rw [m.fst,Realize.call_first]
  rfl

open SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B} 
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact) 
  {a c x y x' y' b d e f : Digits M w}

include s

theorem sum_read (u : Univ m T i a c) (v : Family m T a j b d) :
    Describes m T (some (sum m a b)) (some (sum m c d)) (Pairs m T a b) :=
  Describes.sigma (b := b) (d := d) (S := fun x _ => Fiber m T b x)
    s.checks (Describes.known (decode s u)) fun _ _ q => use_family s v q

include h

theorem sums_form (l : max i j < n)
    {R : Digits M w → Digits M w → Relation (Digits M w)}
    {k : SumTy → Term}
    (tail : ∀ a c, Univ m T i a c → ∀ b d, Family m T a j b d →
      Form m T 2 (m.pair (m.pair e a) b) (m.pair (m.pair f c) d)
        (k ⟨i,j,bound 0,bound 1⟩) (R a b)) :
    Form m T 0 e f (sums i j k) (After m T i j R) := by
  unfold sums After
  apply Form.prod h s.checks (Form.level s.checks (show i < n by omega))
  intro a c u
  apply Form.prod h s.checks
  · unfold Family Maps Write.arrow
    apply Form.prod h s.checks
    · apply Form.intro
      rw [eval_bound,eval_bound]
      exact Describes.known (decode s u)
    exact fun _ _ _ => Form.level s.checks (show j < n by omega)
  exact tail _ _ u

theorem sigma_valid (l : max i j < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.sigma i j)) (.const (.sigma i j)) (Symbol.sigma i j).type := by
  apply constant s h (b := .sigma i j) (R := After m T i j fun _ _ => Univ m T (max i j))
  · intro e f
    simp only [Symbol.schema]
    apply sums_form s h l
    exact fun _ _ _ _ _ _ => Form.level s.checks l
  intro a c u
  simp only [Realize.code,Realize.sigma_at,lifted]
  intro b d v
  rw [Realize.sigma_end h,Realize.sigma_end h,lifted]
  exact encode_sum s l u v

theorem pairs_form (l : max i j < n)
    {R : Digits M w → Digits M w → Digits M w → Relation (Digits M w)}
    (k : SumTy → Term → Term → Term)
    (tail : ∀ a c, Univ m T i a c → ∀ b d, Family m T a j b d →
      ∀ x x', Q m T a x x' → ∀ y y', Fiber m T b x y y' →
      Form m T 4 (m.pair (m.pair (m.pair (m.pair e a) b) x) y)
        (m.pair (m.pair (m.pair (m.pair f c) d) x') y')
        (k ⟨i,j,bound 0,bound 1⟩ (bound 2) (bound 3)) (R a b x)) :
    Form m T 0 e f (sums i j fun t => pi t.A fun x => pi (t.B ⬝ x) (k t x))
      (After m T i j (PairsOf m T R)) := by
  apply sums_form s h l
  intro a c u b d v
  unfold PairsOf Maps
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [Eval,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q]
    exact Describes.known (decode s u)
  intro x x' g
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [Eval,Write.app,bound,Nat.reduceAdd,Nat.reduceSub,Expr.var,Realize.wk_at h,
      Realize.eval_q,Realize.eval_app h,Realize.call_first]
    exact use_family s v g
  exact tail _ _ u _ _ v _ _ g

theorem projection_form (l : max i j < n)
    {R : Digits M w → Digits M w → Digits M w → Relation (Digits M w)}
    (k : SumTy → Term → Term)
    (tail : ∀ a c, Univ m T i a c → ∀ b d, Family m T a j b d →
      ∀ z z', Pairs m T a b z z' →
      Form m T 3 (m.pair (m.pair (m.pair e a) b) z)
        (m.pair (m.pair (m.pair f c) d) z')
        (k ⟨i,j,bound 0,bound 1⟩ (bound 2)) (R a b z)) :
    Form m T 0 e f (sums i j fun t => pi t.ty (k t))
      (After m T i j fun a b => All m (Pairs m T a b) fun z _ => R a b z) := by
  apply sums_form s h l
  intro a c u b d v
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [Eval,SumTy.ty,Write.app,C,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,
      Realize.eval_q,Realize.eval_app h,Realize.call_first,Realize.closed,Realize.code,
      Realize.sigma_at,Realize.sigma_end h]
    exact sum_read s u v
  exact tail _ _ u _ _ v

end IIR.Ordinary

end

section
/-! 依赖配对和两次投影保持关系。第二分量的类型用第一分量的实值取得。 -/
namespace IIR.Ordinary
open Table Write SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B} {n : Nat}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact) {i j : Nat}
  {a c x y x' y' b d e f : Digits M w}

include s h

theorem pair_valid (l : max i j < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.pair i j)) (.const (.pair i j)) (Symbol.pair i j).type := by
  apply constant s h (b := .pair i j)
    (R := After m T i j (PairsOf m T fun a b _ => Pairs m T a b))
  · intro e f
    apply pairs_form s h l (R := fun a b _ => Pairs m T a b) (fun t _ _ => t.ty)
    intro a c u b d v x x' _ y y' _
    apply Form.intro
    simp only [Eval,SumTy.ty,Write.app,C,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,
      Realize.eval_q,Realize.eval_app h,Realize.call_first,Realize.closed,Realize.code,
      Realize.sigma_at,Realize.sigma_end h]
    exact sum_read s u v
  intro a c _
  simp only [Realize.code,Realize.pair_at,lifted]
  intro b d _
  rw [Realize.pair_next,Realize.pair_next,lifted]
  intro x x' g
  rw [Realize.pair_left,Realize.pair_left,lifted]
  intro y y' k
  rw [Realize.pair_end,Realize.pair_end,lifted]
  exact ⟨x,x',y,y',rfl,rfl,g,k⟩

theorem fst_valid (l : max i j < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.fst i j)) (.const (.fst i j)) (Symbol.fst i j).type := by
  apply constant s h (b := .fst i j)
    (R := After m T i j fun a b => Maps m (Pairs m T a b) (Q m T a))
  · intro e f
    apply projection_form s h l (R := fun a _ _ => Q m T a) (fun t _ => t.A)
    intro a c u b d _ z z' _
    apply Form.intro
    simp only [Eval,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q]
    exact Describes.known (decode s u)
  intro a c _
  simp only [Realize.code,Realize.fst_at,lifted]
  intro b d _
  rw [Realize.fst_next,Realize.fst_next,lifted]
  intro z z' q
  obtain ⟨x,x',y,y',rfl,rfl,g,_⟩ := q
  rw [m.fst,m.fst,lifted]
  exact g

theorem snd_valid (l : max i j < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.snd i j)) (.const (.snd i j)) (Symbol.snd i j).type := by
  apply constant s h (b := .snd i j)
    (R := After m T i j fun a b => All m (Pairs m T a b) fun z _ => AtFirst m T b z)
  · intro e f
    apply projection_form s h l (R := fun _ b z => AtFirst m T b z) (fun t z => t.B ⬝ t.fst z)
    intro a c _ b d v z z' q
    obtain ⟨x,x',y,y',rfl,rfl,g,_⟩ := q
    apply Form.intro
    simp only [Eval,SumTy.fst,Write.app,C,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,
      Realize.eval_q,Realize.eval_app h,Realize.call_first,Realize.closed,Realize.code,
      Realize.fst_at,Realize.fst_next,m.fst,at_first]
    exact use_family s v g
  intro a c _
  simp only [Realize.code,Realize.snd_at,lifted]
  intro b d _
  rw [Realize.snd_next,Realize.snd_next,lifted]
  intro z z' q
  obtain ⟨x,x',y,y',rfl,rfl,_,k⟩ := q
  simp only [m.snd,lifted,at_first]
  exact k

end IIR.Ordinary

end

section
/-! 普通和的两条 β 与 η。左右两套环境不必相同。 -/
namespace IIR.Ordinary
open Table Write SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B} {n : Nat}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact) {i j : Nat}
  {a c x y x' y' b d e f : Digits M w}

include s h

theorem fst_beta (l : max i j < n) (Γ : Ctx) :
    (target s h).trueAt ((Rule.proj₁ i j).law.goal Γ) := by
  apply equation s h (r := .proj₁ i j) (R := After m T i j (PairsOf m T (fun a _ _ => Q m T a)))
  · intro e f
    apply pairs_form s h l (R := (fun a _ _ => Q m T a)) (fun t _ _ => t.A)
    intro a c u b d _ x x' _ y y' _
    apply Form.intro
    simp only [Eval,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q]
    exact Describes.known (decode s u)
  intro e f
  simp only [Rule.law,leftEq,sumLaw,Write.bind,After,PairsOf,Maps]
  apply relate_lam h
  intro a c _
  apply relate_lam h
  intro b d _
  apply relate_lam h
  intro x x' g
  apply relate_lam h
  intro y y' _
  simp only [Eval,SumTy.pair,SumTy.fst,Write.app,C,bound,Nat.reduceAdd,Nat.reduceSub,
    Expr.var,Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first,
    Realize.closed,Realize.code,Realize.pair_at,Realize.pair_next,Realize.pair_left,
    Realize.pair_end,Realize.fst_at,Realize.fst_next,m.fst,lifted]
  exact g

theorem snd_beta (l : max i j < n) (Γ : Ctx) :
    (target s h).trueAt ((Rule.proj₂ i j).law.goal Γ) := by
  apply equation s h (r := .proj₂ i j) (R := After m T i j (PairsOf m T (fun _ b x => Fiber m T b x)))
  · intro e f
    apply pairs_form s h l (R := (fun _ b x => Fiber m T b x)) (fun t x _ => t.B ⬝ x)
    intro a c _ b d v x x' g y y' _
    apply Form.intro
    simp only [Eval,Write.app,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q,
      Realize.eval_app h,Realize.call_first]
    exact use_family s v g
  intro e f
  simp only [Rule.law,rightEq,sumLaw,Write.bind,After,PairsOf,Maps]
  apply relate_lam h
  intro a c _
  apply relate_lam h
  intro b d _
  apply relate_lam h
  intro x x' _
  apply relate_lam h
  intro y y' g
  simp only [Eval,SumTy.pair,SumTy.snd,Write.app,C,bound,Nat.reduceAdd,Nat.reduceSub,
    Expr.var,Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first,
    Realize.closed,Realize.code,Realize.pair_at,Realize.pair_next,Realize.pair_left,
    Realize.pair_end,Realize.snd_at,Realize.snd_next,m.snd,lifted]
  exact g

theorem pair_eta (l : max i j < n) (Γ : Ctx) :
    (target s h).trueAt ((Rule.surjective i j).law.goal Γ) := by
  apply equation s h (r := .surjective i j)
    (R := After m T i j fun a b => Maps m (Pairs m T a b) (Pairs m T a b))
  · intro e f
    apply projection_form s h l (R := fun a b _ => Pairs m T a b) (fun t _ => t.ty)
    intro a c u b d v z z' _
    apply Form.intro
    simp only [Eval,SumTy.ty,Write.app,C,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,
      Realize.eval_q,Realize.eval_app h,Realize.call_first,Realize.closed,Realize.code,
      Realize.sigma_at,Realize.sigma_end h]
    exact sum_read s u v
  intro e f
  simp only [Rule.law,sumEta,sumLaw,Write.bind,After,Maps]
  apply relate_lam h
  intro a c _
  apply relate_lam h
  intro b d _
  apply relate_lam h
  intro z z' g
  obtain ⟨x,x',y,y',rfl,rfl,r,t⟩ := g
  simp only [Eval,SumTy.pair,SumTy.fst,SumTy.snd,Write.app,C,bound,Nat.reduceAdd,Nat.reduceSub,
    Expr.var,Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first,
    Realize.closed,Realize.code,Realize.pair_at,Realize.pair_next,Realize.pair_left,
    Realize.pair_end,Realize.fst_at,Realize.fst_next,m.fst,Realize.snd_at,Realize.snd_next,
    m.snd,lifted]
  exact ⟨x,x',y,y',rfl,rfl,r,t⟩

end IIR.Ordinary

end

section
/-! 等同型与自反项。两端参数分列求值，路径码的解码取第一侧。
等同型的成员判据仍保留端点间的实际关系。 -/
namespace IIR.Ordinary
open Table Write
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def AtPoint (m : Machine A) (T : A → Prop) (i : Nat)
    (R : A → A → Relation A) :=
  All m (Univ m T i) fun a _ => All m (Q m T a) fun x _ => R a x

open SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B} 
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact) 
  {a c x y x' y' b d e f : Digits M w}

include s

theorem ident_read (t : Univ m T i a c) (u : Q m T a x x') (v : Q m T a y y') :
    Describes m T (some (path m a x y)) (some (path m c x' y')) (Identity m T a x y) := by
  have l := path_eq s.checks (decode s t) u v
  exact ⟨_,_,rfl,rfl,l,(s.checks.origin.correct.identity _ _ _ l.1).2.2.2⟩

include h
theorem at_point_form (l : i < n)
    {R : Digits M w → Digits M w → Relation (Digits M w)}
    (k : Term → Term → Term)
    (tail : ∀ a c, Univ m T i a c → ∀ x x', Q m T a x x' →
      Form m T 2 (m.pair (m.pair e a) x) (m.pair (m.pair f c) x')
        (k (bound 0) (bound 1)) (R a x)) :
    Form m T 0 e f (pi (U i) fun A => pi A (k A)) (AtPoint m T i R) := by
  unfold AtPoint
  apply Form.prod h s.checks (Form.level s.checks l)
  intro a c t
  apply Form.prod h s.checks
  · apply Form.intro
    rw [eval_bound,eval_bound]
    exact Describes.known (decode s t)
  exact tail _ _ t

theorem eq_valid (l : i < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.eq i)) (.const (.eq i)) (Symbol.eq i).type := by
  apply constant s h (b := .eq i)
    (R := AtPoint m T i fun a _ => Maps m (Q m T a) (Univ m T i))
  · intro e f
    apply at_point_form s h l (fun A _ => A ⟶ U i)
    intro a c t x x' _
    unfold Maps Write.arrow
    apply Form.prod h s.checks
    · apply Form.intro
      simp only [Eval,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q]
      exact Describes.known (decode s t)
    exact fun _ _ _ => Form.level s.checks l
  intro a c t
  simp only [Realize.code,Realize.eq_at,lifted]
  intro x x' u
  rw [Realize.eq_next,Realize.eq_next,lifted]
  intro y y' v
  rw [Realize.eq_end h,Realize.eq_end h,lifted]
  exact encode_path s t u v

theorem refl_valid (l : i < n) (Γ : Ctx) :
    (target s h).Equal Γ (.const (.refl i)) (.const (.refl i)) (Symbol.refl i).type := by
  apply constant s h (b := .refl i)
    (R := AtPoint m T i fun a x => Identity m T a x x)
  · intro e f
    apply at_point_form s h l (fun A x => ident i A x x)
    intro a c t x x' u
    apply Form.intro
    simp only [Eval,Write.ident,Write.app,C,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,
      Realize.eval_q,Realize.eval_app h,Realize.call_first,Realize.closed,Realize.code,
      Realize.eq_at,Realize.eq_next,Realize.eq_end h]
    exact ident_read s t u u
  intro a c _
  simp only [Realize.code,Realize.refl_at,lifted]
  intro x x' u
  rw [Realize.refl_end,Realize.refl_end,lifted]
  exact ⟨s.checks.transitive u (s.checks.symmetry u),rfl,rfl⟩

end IIR.Ordinary

end

section
/-! 依赖动机作用。两个不同的左实参与同一个右实参比较，
就在实际关系中取得结果纤维的相等。 -/
namespace IIR.Ordinary
open Table Write
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Motive (m : Machine A) (T : A → Prop) (j : Nat) (a x : A) :=
  All m (Q m T a) fun y _ => Maps m (Identity m T a x y) (Univ m T j)

abbrev Result (m : Machine A) (T : A → Prop) (P x : A) :=
  Through m T (m.call (m.ap P x) (some m.zero))

def AtProof (m : Machine A) (T : A → Prop) (i j : Nat)
    (R : A → A → A → Relation A) :=
  AtPoint m T i fun a x => All m (Motive m T j a x) fun P _ =>
    Maps m (Result m T P x) (R a x P)

abbrev Continue (m : Machine A) (T : A → Prop) (a x P : A) :=
  All m (Q m T a) fun y _ => Maps m (Identity m T a x y) (Result m T P x)

open SetLogic SetLogic.PR
variable {B : Type} {M : Model B} {w : B} 
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series m p n T) (h : m.Exact) 
  {a c x y x' y' b d e f : Digits M w}

variable {P P' : Digits M w}
include s

theorem motive_read (g : Motive m T j a x P P') (u : Q m T a y y')
    (k : Identity m T a x y b d) :
    Describes m T (m.call (m.ap P y) (some b)) (m.call (m.ap P' y') (some d))
      (Through m T (m.call (m.ap P y) (some b))) := by
  obtain ⟨l,r,e,f,t⟩ := g _ _ u
  rw [e,f,Realize.call_first,Realize.call_first]
  exact decode_lift s (t _ _ k)

theorem motive_base (g : Motive m T j a x P P') (u : Q m T a x x') :
    Describes m T (m.call (m.ap P x) (some m.zero)) (m.call (m.ap P' x') (some m.zero))
      (Result m T P x) :=
  motive_read s g u ⟨s.checks.transitive u (s.checks.symmetry u),rfl,rfl⟩

theorem motive_target (g : Motive m T j a x P P') (u : Q m T a y y')
    (k : Identity m T a x y b d) :
    Describes m T (m.call (m.ap P y) (some b)) (m.call (m.ap P' y') (some d))
      (Result m T P x) := by
  obtain rfl := k.2.2
  have q := motive_read s g u k
  have z := motive_base s g (s.checks.transitive k.1 u)
  rw [← z.rev.through,q.rev.through]
  exact q

include h

theorem motive_form (l : j < n) (t : Univ m T i a c) (u : Q m T a x x') :
    Form m T 2 (m.pair (m.pair e a) x) (m.pair (m.pair f c) x')
      (Write.motive i j (bound 0) (bound 1)) (Motive m T j a x) := by
  unfold Write.motive Write.arrow Motive Maps
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [Eval,bound,Nat.reduceSub,Expr.var,Realize.wk_at h,Realize.eval_q]
    exact Describes.known (decode s t)
  intro y y' v
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [Eval,Write.ident,Write.app,C,bound,Nat.reduceAdd,Nat.reduceSub,Expr.var,
      Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first,
      Realize.closed,Realize.code,Realize.eq_at,Realize.eq_next,Realize.eq_end h]
    exact ident_read s t u v
  exact fun _ _ _ => Form.level s.checks l

theorem at_proof_form (l : max i j < n)
    {R : Digits M w → Digits M w → Digits M w → Relation (Digits M w)}
    (k : Term → Term → Term → Term)
    (tail : ∀ a c, Univ m T i a c → ∀ x x', Q m T a x x' →
      ∀ P P', Motive m T j a x P P' → ∀ u v, Result m T P x u v →
      Form m T 4 (m.pair (m.pair (m.pair (m.pair e a) x) P) u)
        (m.pair (m.pair (m.pair (m.pair f c) x') P') v)
        (k (bound 0) (bound 1) (bound 2)) (R a x P)) :
    Form m T 0 e f (pi (U i) fun A => pi A fun x => pi (motive i j A x) fun P =>
      P ⬝ x ⬝ refl i A x ⟶ k A x P) (AtProof m T i j R) := by
  unfold AtProof
  apply at_point_form s h (show i < n by omega)
    (fun A x => pi (motive i j A x) fun P => P ⬝ x ⬝ refl i A x ⟶ k A x P)
  intro a c t x x' q
  apply Form.prod h s.checks (motive_form s h (show j < n by omega) t q)
  intro P P' g
  unfold Maps Write.arrow
  apply Form.prod h s.checks
  · apply Form.intro
    simp only [Eval,Write.refl,Write.app,C,bound,Nat.reduceAdd,Nat.reduceSub,Expr.var,
      Realize.wk_at h,Realize.eval_q,Realize.eval_app h,Realize.call_first,
      Realize.closed,Realize.code,Realize.refl_at,Realize.refl_end]
    exact motive_base s g q
  exact tail _ _ t _ _ q _ _ g

end IIR.Ordinary

end
