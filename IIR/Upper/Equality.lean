module

public import IIR.Upper.DependentPairs

@[expose] public section

set_option autoImplicit false

/-! Path elimination returns the given initial value. The final arguments y and e
determine its type. -/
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

/-! Combine the thirteen ordinary constant families and six equation families. A
further assembly lemma leaves only the judgements for signatures and carriers to be
supplied. -/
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

/-! A common Π-rule for parameter lists. The ordinary shape takes only O and adds no
index to the argument environment. Use pt to give a uniform notation for the
relations. -/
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

/-! Argument names still yield the same numerical codes after extension of the
environment. The conclusion applies only to terms with this property, since a
λ-closure can change with its environment. -/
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
