module

public import IIR.Upper.FoldEquations

@[expose] public section

set_option autoImplicit false

/-! Obtain the actual λ-closure on the right of the original equation. The left side
passes an explicit delay and the right side passes this closure. They satisfy the
dependent hypothesis directly, without equality of their programs. -/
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

/-! Judgemental fold equation for an ordinary field. Move to two related inputs, use
the induction hypothesis to verify the λ on the original right side, and pass the
third argument to the algebra. -/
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

/-! Computation at a recursive field. The ordinary syntax omits the index map, while
the indexed syntax reads the supplied map directly. Interpret both motive and
induction hypothesis at the actual continuation signature. -/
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

/-! Five families of constants and three families of judgemental equations for
first-class signatures. Once these and the ordinary laws are in place, the carrier
contributes four remaining families of constants and two of equations. -/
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

/-! The remaining two semantic judgements for the object theory concern dependent
elimination and its judgemental computation rule. -/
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

/-! At related indices and related children, the motive yields extensionally equal
types. -/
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
