module

public import IIR.Upper.SignatureCases

@[expose] public section

set_option autoImplicit false

/-! Full types of the motive and terminal branch required by the fold. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev GoalMap (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) (l : Nat) :=
  Maps m (Codes m T r I O) (Univ m T l)

abbrev AtStop (m : Machine A) (T : Predicate A) (r : Levels) (I O P : A) :=
  Indexed m T r I fun x => All m (Out m T r O x) fun o _ =>
    Fiber m T P (stopAt m x o)

abbrev AtArg (m : Machine A) (T : Predicate A) (r : Levels) (I O P : A) :=
  All m (Univ m T r.i) fun a _ =>
    All m (Maps m (Q m T a) (Codes m T r I O)) fun b _ =>
    Maps m (Section m T P (Q m T a) b) (Fiber m T P (argAt m a b))

abbrev AtRec (m : Machine A) (T : Predicate A) (r : Levels) (I O P : A) :=
  All m (Univ m T r.i) fun a _ =>
    Mapped m T r I a fun j =>
    All m (Maps m (Vals m T (packet m r I O) a j) (Codes m T r I O)) fun b _ =>
    Maps m (Section m T P (Vals m T (packet m r I O) a j) b) (Fiber m T P (recAt m a j b))

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {u v : Digits M w} {P : Term}
include s g

theorem goal_form (a : q.r.top < n) (c : l < n) (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' (q.sig ⟶ U l) (GoalMap (machine f) T q.r I O l) := by
  unfold GoalMap Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks (sig_form s g a z)
  exact fun _ _ _ => Form.level s.checks c

theorem at_stop (a : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O')
    (L : Present (machine f) d e P u) (R : Present (machine f) d e' P v)
    (w : GoalMap (machine f) T q.r I O l u v) :
    Form (machine f) T d e e' (q.stopCase P) (AtStop (machine f) T q.r I O u) := by
  unfold Write.Params.stopCase AtStop
  apply bind_index s z
  intro i f₀ f₁ t x y k j U V b
  have m := z.later k j
  apply Form.prod (exactMachine f) s.checks (output_form s m b U V)
  intro o o' h
  apply return_form s ((L.later k).next _) ((R.later j).next _) w _ _ (stop_head s g a z.args b h)
  · exact (m.left.next o).terminal (exactMachine f) (U.next _) (fun t => (index_unique s z.args t b).1) (Present.last (exactMachine f))
  exact (m.right.next o').terminal (exactMachine f) (V.next _) (fun t => (index_unique s z.args t b).2) (Present.last (exactMachine f))

theorem at_arg_case (a : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O')
    (L : Present (machine f) d e P u) (R : Present (machine f) d e' P v)
    (w : GoalMap (machine f) T q.r I O l u v) :
    Form (machine f) T d e e' (q.argCase P) (AtArg (machine f) T q.r I O u) := by
  unfold Write.Params.argCase AtArg
  apply Form.prod (exactMachine f) s.checks (Form.level s.checks (lower a))
  intro c c' i
  apply Form.prod (exactMachine f) s.checks (ordinary_form s g a (z.next c c') i
    (Present.last (exactMachine f)) (Present.last (exactMachine f)))
  intro b b' j
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks
  · exact section_form s ((L.next _).next _) ((R.next _).next _) w (Present.last (exactMachine f))
      (Present.last (exactMachine f)) (form_at s i ((Present.last (exactMachine f)).next _) ((Present.last (exactMachine f)).next _)) j
  intro h k _
  exact return_form s (((L.next _).next _).next _) (((R.next _).next _).next _) w
    ((((z.left.next _).next _).next _).ordinary (exactMachine f)
      (((Present.last (exactMachine f)).next _).next _) ((Present.last (exactMachine f)).next _))
    ((((z.right.next _).next _).next _).ordinary (exactMachine f)
      (((Present.last (exactMachine f)).next _).next _) ((Present.last (exactMachine f)).next _))
    (arg_head s g a z.args i j)

theorem at_rec (a : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O')
    (L : Present (machine f) d e P u) (R : Present (machine f) d e' P v)
    (w : GoalMap (machine f) T q.r I O l u v) :
    Form (machine f) T d e e' (q.recCase P) (AtRec (machine f) T q.r I O u) := by
  unfold Write.Params.recCase AtRec
  apply Form.prod (exactMachine f) s.checks (Form.level s.checks (lower a))
  intro c c' i
  apply bind_map s (z.next c c') i (Present.last (exactMachine f)) (Present.last (exactMachine f))
  intro t g₀ g₁ k j j' D D' J J' h
  have q₀ := (z.next c c').later D D'
  have x := (Present.last (exactMachine f)).later D
  have x' := (Present.last (exactMachine f)).later D'
  have p := (L.next _).later D
  have p' := (R.next _).later D'
  apply Form.prod (exactMachine f) s.checks (later_form s g a q₀ i x x' J J' h)
  intro b b' z'
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks
  · exact section_form s (p.next _) (p'.next _) w (Present.last (exactMachine f))
      (Present.last (exactMachine f)) (results_form s (q₀.next b b') i (x.next _) (x'.next _)
        (J.next _) (J'.next _) h) z'
  intro _ _ _
  exact return_form s ((p.next _).next _) ((p'.next _).next _) w
    (((q₀.left.next _).next _).recursive (exactMachine f) ((x.next _).next _)
      ((J.next _).next _) ((Present.last (exactMachine f)).next _))
    (((q₀.right.next _).next _).recursive (exactMachine f) ((x'.next _).next _)
      ((J'.next _).next _) ((Present.last (exactMachine f)).next _))
    (rec_head s g a z.args i h z')

end IIR.Schema

/-! The ordinary recursive constructor writes only a constant zero index, while the
signature table may supply any related program. Compare its values with those of the
constant zero program before transferring fibres along the motive. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}
open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {P P' x y v a a' b b' j₀ j₁ : Digits M w}
include s

theorem goal_change (h : GoalMap (machine f) T r I O l P P')
    (u : Codes (machine f) T r I O x v) (t : Codes (machine f) T r I O y v) :
    Fiber (machine f) T P x = Fiber (machine f) T P y := by
  have m := decode_lift s (h _ _ u)
  have k := decode_lift s (h _ _ t)
  exact m.rev.through.symm.trans k.rev.through

theorem compare_map (z : Inputs (machine f) T r I I' O O')
    (sh : r.shape = .plain) (t : Pairs (machine f) T (packet (machine f) r I O) a j₀ j₁) :
    Pairs (machine f) T (packet (machine f) r I O) a j₀ ((machine f).k₁ (machine f).zero) := by
  intro x y p
  obtain ⟨i,i',h,_,q⟩ := t _ _ p
  obtain ⟨rfl,rfl⟩ := index_unique s z sh q
  exact ⟨_,_,h,(machine f).kxy ..,q⟩

include g

theorem plain_normal (c : r.top < n) (z : Inputs (machine f) T r I I' O O') (sh : r.shape = .plain)
    (h : GoalMap (machine f) T r I O l P P') (u : Univ (machine f) T r.i a a')
    (t : Pairs (machine f) T (packet (machine f) r I O) a j₀ j₁)
    (k : Calls (machine f) (Vals (machine f) T (packet (machine f) r I O) a j₀) (Codes (machine f) T r I O) b b') :
    Vals (machine f) T (packet (machine f) r I O) a j₀ = Vals (machine f) T (packet (machine f) r I O) a ((machine f).k₁ (machine f).zero) ∧
    Fiber (machine f) T P (recAt (machine f) a j₀ b) = Fiber (machine f) T P (recAt (machine f) a ((machine f).k₁ (machine f).zero) b) := by
  have v := compare_map s z sh t
  have e := (typeEqPer (machine f) T).left (decode s u)
  have b₀ := (solid s g c z).1
  have hl := Vals.change b₀ e v (s.checks.sound e.1)
  refine ⟨hl,?_⟩
  have p := rec_head s g c z u v k
  rw [hl] at k
  exact goal_change s h p (rec_head s g c z u (default_map s z sh _) k)

end IIR.Schema

/-! Read the three algebra conditions for induction over registrations from the
Π-types of the given branches. The Π-relations guarantee success of the required
partial calls without assuming totality of the fold. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}
open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

open Realize
variable {P P' A₀ A₁ A₂ B₀ B₁ B₂ : Digits M w}
include s g

theorem branches (l : r.top < n) (z : Inputs (machine f) T r I I' O O')
    (u : GoalMap (machine f) T r I O i P P')
    (stop : AtStop (machine f) T r I O P A₀ B₀)
    (arg : AtArg (machine f) T r I O P A₁ B₁)
    (recField : AtRec (machine f) T r I O P A₂ B₂) :
    Branches (machine f) T (packet (machine f) r I O) P r.shape A₀ A₁ A₂ B₀ B₁ B₂ where
  stop x v y w q := by
    cases sh : r.shape with
    | plain =>
      obtain ⟨rfl,rfl⟩ := index_unique s z sh q.1
      simp only [AtStop,Indexed,sh] at stop
      exact stop _ _ q.2
    | indexed k =>
      simp only [AtStop,Indexed,sh] at stop
      obtain ⟨_,_,a,b,l⟩ := stop _ _ q.1
      simp only [atIx,send_at a,send_at b]
      exact l _ _ q.2
  arg a b a' b' h k t v w := by
    obtain ⟨_,_,i,j,u⟩ := arg _ _ t
    obtain ⟨_,_,o,p,q⟩ := u _ _ v
    rw [send_at i,send_at j,send_at o,send_at p]
    exact q _ _ w
  recField a j b a' j' b' h k t v w α := by
    obtain ⟨_,_,e,e',p⟩ := recField _ _ t
    rw [send_at e,send_at e']
    cases sh : r.shape with
    | plain =>
      obtain ⟨f₀,q⟩ := plain_normal s g l z sh u t v w
      rw [f₀] at w α
      rw [q]
      simp only [Mapped,sh] at p
      obtain ⟨_,_,m,n,r⟩ := p _ _ w
      simp only [atIx,send_at m,send_at n]
      exact r _ _ α
    | indexed l =>
      simp only [Mapped,sh] at p
      obtain ⟨_,_,c,d,q⟩ := p _ _ v
      obtain ⟨_,_,m,n,r⟩ := q _ _ w
      simp only [atIx,send_at c,send_at d,send_at m,send_at n]
      exact r _ _ α

end IIR.Schema

/-! The four arguments of the fold. All three branches refer to the same motive and
keep their original interpretations in later environments. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

structure Ops (A : Type) where
  pred : A
  stop : A
  arg : A
  recField : A

structure Acts (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) (l : Nat)
    (x y : Ops A) : Prop where
  pred : GoalMap m T r I O l x.pred y.pred
  stop : AtStop m T r I O x.pred x.stop y.stop
  arg : AtArg m T r I O x.pred x.arg y.arg
  recField : AtRec m T r I O x.pred x.recField y.recField

structure Read (m : Machine A) (d : Nat) (e : A) (t : Ops Term) (x : Ops A) : Prop where
  pred : Present m d e t.pred x.pred
  stop : Present m d e t.stop x.stop
  arg : Present m d e t.arg x.arg
  recField : Present m d e t.recField x.recField

def Algebra (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) (l : Nat)
    (R : A → Relation A) :=
  All m (GoalMap m T r I O l) fun P _ =>
    Maps m (AtStop m T r I O P) <|
    Maps m (AtArg m T r I O P) <|
    Maps m (AtRec m T r I O P) (R P)

def four (q : Write.Params) (l : Nat) (k : Ops Term → Term) :=
  pi (q.sig ⟶ U l) fun P => pi (q.stopCase P) fun i => pi (q.argCase P) fun s =>
    pi (q.recCase P) fun d => k ⟨P,i,s,d⟩

variable {u e : A} {d : Nat} {t : Ops Term} {x : Ops A}

theorem Read.later (h : Read m d e t x) (q : Later m d e i u) :
    Read m i u t x :=
  ⟨h.pred.later q,h.stop.later q,h.arg.later q,h.recField.later q⟩

theorem Read.next (h : Read m d e t x) (a : A) : Read m (d+1) (m.pair e a) t x :=
  h.later (.more .here a)

theorem read_four (h : m.Exact) (e : A) (d : Nat) (x : Ops A) :
    Read m (d+4) (m.pair (m.pair (m.pair (m.pair e x.pred) x.stop) x.arg) x.recField)
      ⟨bound d,bound (d+1),bound (d+2),bound (d+3)⟩ x :=
  ⟨(((Present.last h).next _).next _).next _,((Present.last h).next _).next _,
    (Present.last h).next _, Present.last h⟩

def run (m : Machine A) (r : Levels) (x : Ops A) :=
  Realize.foldAt m r.shape x.stop x.arg x.recField

theorem Read.fold (h : Read m d e t x) {q : Write.Params} {I O : A}
    (z : Names m d e q I O) (j : m.Exact) (l : Nat) :
    Present m d e (q.fold l t.pred t.stop t.arg t.recField) (run m q.r x) :=
  z.folding j l h.pred h.stop h.arg h.recField

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem four_form (a : q.r.top < n) (b : l < n) (z : Data (machine f) T d e e' q I I' O O')
    {R : Digits M w → Relation (Digits M w)}
    (k : Ops Term → Term)
    (tail : ∀ {i u v t x y}, Data (machine f) T i u v q I I' O O' →
      Read (machine f) i u t x → Read (machine f) i v t y → Acts (machine f) T q.r I O l x y →
      Form (machine f) T i u v (k t) (R x.pred)) :
    Form (machine f) T d e e' (four q l k) (Algebra (machine f) T q.r I O l R) := by
  unfold four Algebra
  apply Form.prod (exactMachine f) s.checks (goal_form s g a b z)
  intro P P' r
  unfold Maps
  apply Form.prod (exactMachine f) s.checks (at_stop s g a (z.next P P') (Present.last (exactMachine f)) (Present.last (exactMachine f)) r)
  intro x x' t
  have z₀ := (z.next P P').next x x'
  apply Form.prod (exactMachine f) s.checks (at_arg_case s g a z₀
    ((Present.last (exactMachine f)).next _) ((Present.last (exactMachine f)).next _) r)
  intro y y' j
  have z₁ := z₀.next y y'
  apply Form.prod (exactMachine f) s.checks (at_rec s g a z₁
    (((Present.last (exactMachine f)).next _).next _) (((Present.last (exactMachine f)).next _).next _) r)
  intro v v' p
  exact tail (z₁.next v v') (read_four (exactMachine f) e d ⟨P,x,y,v⟩) (read_four (exactMachine f) e' d ⟨P',x',y',v'⟩)
    ⟨r,t,j,p⟩

end IIR.Schema

/-! The dependent fold constant. Use the three branch relations to obtain joint
induction over the table and then interpret every related pair of signatures. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Result (m : Machine A) (T : Predicate A) (r : Levels) (I O P : A) :=
  All m (Codes m T r I O) fun b _ => Fiber m T P b

abbrev Fold (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) (l : Nat) :=
  Algebra m T r I O l (Result m T r I O)

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem result (a : r.top < n) (z : Inputs (machine f) T r I I' O O') {x y : Ops (Digits M w)}
    (v : Acts (machine f) T r I O l x y) :
    Result (machine f) T r I O x.pred (run (machine f) r x) (run (machine f) r y) :=
  fun _ _ t => foldSig s g (branches s g a z v.pred v.stop v.arg v.recField) t

theorem fold_form (a : q.r.top < n) (b : l < n) (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' (q.foldType l) (Fold (machine f) T q.r I O l) := by
  unfold Fold
  apply four_form s g a b z (fun t => pi q.sig fun S => t.pred ⬝ S)
  intro d u v t x y k L R h
  unfold Result
  apply Form.prod (exactMachine f) s.checks (sig_form s g a k)
  exact fun _ _ w => return_form s (L.pred.next _) (R.pred.next _) h.pred (Present.last (exactMachine f))
    (Present.last (exactMachine f)) w

theorem fold_valid (a : r.top < n) (b : l < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.fold r l)) (.const (.fold r l))
      (Symbol.fold r l).type := by
  apply constant s (exactMachine f) (b := .fold r l)
    (R := Parameters (machine f) T r fun I O => Fold (machine f) T r I O l)
  · intro e e'
    apply parameters_form s (exactMachine f) a (k := fun q => q.foldType l)
    intro I I' O O' z
    have k := fold_form s g (by rw [fields_levels]; exact a) b
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' z P P' p
  rw [Realize.fold_motive,Realize.fold_motive,lifted]
  intro i i' t
  rw [Realize.fold_stopAlg,Realize.fold_stopAlg,lifted]
  intro j j' o
  rw [Realize.fold_argAlg,Realize.fold_argAlg,lifted]
  intro k k' v
  rw [Realize.fold_recAlg (exactMachine f),Realize.fold_recAlg (exactMachine f),lifted]
  exact result s g a z (l := l) (x := ⟨P,i,j,k⟩) (y := ⟨P',i',j',k'⟩) ⟨p,t,o,v⟩

end IIR.Schema

/-! Each equation carries both its type and the relation between its sides. Use
evidence for the current arguments to close the remaining Π-type and the two
λ-abstractions together. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

structure Checked (m : Machine A) (T : Predicate A) (d : Nat) (e v : A)
    (k : Law) (R : Relation A) : Prop where
  form : Form m T d e v k.ty R
  holds : LiftRel R (Eval m d e k.lhs) (Eval m d v k.rhs)

theorem Checked.bind (h : m.Exact) (s : Checks m p n T)
    {d : Nat} {e e' : A} {R : Relation A} {S : A → A → Relation A}
    {Y : Term} {k : Term → Law}
    (y : Form m T d e e' Y R)
    (f : ∀ x x', R x x' → Checked m T (d+1) (m.pair e x) (m.pair e' x')
        (k (bound d)) (S x x')) :
    Checked m T d e e' (Write.bind Y k) (All m R S) where
  form := by
    simp only [Write.bind]
    apply Form.prod h s y
    exact fun x x' t => (f x x' t).form
  holds := by
    simp only [Write.bind]
    apply relate_lam h
    exact fun x x' t => (f x x' t).holds

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s

theorem Checked.index (z : Data (machine f) T d e e' q I I' O O')
    {R : Digits M w → Relation (Digits M w)} {k : Term → Law}
    (body : ∀ {i u v t x y}, Later (machine f) d e i u → Later (machine f) d e' i v →
      Present (machine f) i u t x → Present (machine f) i v t y → Q (machine f) T I x y →
      Checked (machine f) T i u v (k t) (R x)) :
    Checked (machine f) T d e e' (q.ixLaw k) (Indexed (machine f) T q.r I R) where
  form := by
    have c := bind_index s z (R := R) (k := fun x => (k x).ty)
      fun a b x y h => (body a b x y h).form
    cases sh : q.r.shape <;>
      simp only [Write.Params.ixLaw,Write.Params.bindIx,Write.bind,sh] at c ⊢ <;> exact c
  holds := index_related s z fun a b x y h => (body a b x y h).holds

theorem Checked.map (z : Data (machine f) T d e e' q I I' O O')
    {a a' : Digits M w} {α : Term} (t : Univ (machine f) T q.r.i a a')
    (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a')
    {S : Digits M w → Relation (Digits M w)} {k : Term → Law}
    (body : ∀ {i u v b x y}, Later (machine f) d e i u → Later (machine f) d e' i v →
      MapName (machine f) i u q.r b x → MapName (machine f) i v q.r b y →
      Pairs (machine f) T (packet (machine f) q.r I O) a x y →
      Checked (machine f) T i u v (k b) (S x)) :
    Checked (machine f) T d e e' (q.mapLaw α k) (Mapped (machine f) T q.r I a S) where
  form := by
    have c := bind_map s z t L R (S := S) (k := fun x => (k x).ty)
      fun a b x y h => (body a b x y h).form
    cases sh : q.r.shape <;>
      simp only [Write.Params.mapLaw,Write.Params.bindMap,Write.bind,sh] at c ⊢ <;> exact c
  holds := map_related s z fun a b x y h => (body a b x y h).holds

end IIR.Schema

/-! Close the parameters, motive and three branches together. For each equation the
corresponding terminal, ordinary or recursive branch verifies the last argument and
the computation. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def close (q : Write.Params) (l : Nat) (k : Ops Term → Law) :=
  Write.bind (q.sig ⟶ U l) fun P => Write.bind (q.stopCase P) fun i =>
  Write.bind (q.argCase P) fun s => Write.bind (q.recCase P) fun d => k ⟨P,i,s,d⟩

def Arrange (r : Levels) (l : Nat) (k : Write.Params → Ops Term → Law) :=
  Write.over r fun q => close q l (k q)

abbrev Request (A : Type) := Levels → A → A → A → Relation A

def Body (m : Machine A) (T : Predicate A) (n l : Nat) (R : Request A)
    (k : Write.Params → Ops Term → Law) :=
  ∀ {q : Write.Params} {d e e' I I' O O' t x y}, q.r.top < n →
    Data m T d e e' q I I' O O' → Read m d e t x → Read m d e' t y →
    Acts m T q.r I O l x y → Checked m T d e e' (k q t) (R q.r I O x.pred)

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {k : Write.Params → Ops Term → Law} {R : Request (Digits M w)}
include s g

theorem checked_close (l₀ : q.r.top < n) (l₁ : l < n)
    (z : Data (machine f) T d e e' q I I' O O') (tail : Body (machine f) T n l R k) :
    Checked (machine f) T d e e' (close q l (k q)) (Algebra (machine f) T q.r I O l (R q.r I O)) := by
  unfold close Algebra
  apply Checked.bind (exactMachine f) s.checks (goal_form s g l₀ l₁ z)
  intro P P' r
  unfold Maps
  apply Checked.bind (exactMachine f) s.checks (at_stop s g l₀ (z.next P P') (Present.last (exactMachine f)) (Present.last (exactMachine f)) r)
  intro x x' t
  have z₀ := (z.next P P').next x x'
  apply Checked.bind (exactMachine f) s.checks (at_arg_case s g l₀ z₀
    ((Present.last (exactMachine f)).next _) ((Present.last (exactMachine f)).next _) r)
  intro y y' j
  have z₁ := z₀.next y y'
  apply Checked.bind (exactMachine f) s.checks (at_rec s g l₀ z₁
    (((Present.last (exactMachine f)).next _).next _) (((Present.last (exactMachine f)).next _).next _) r)
  intro v v' p
  exact tail l₀ (z₁.next v v') (read_four (exactMachine f) e d ⟨P,x,y,v⟩)
    (read_four (exactMachine f) e' d ⟨P',x',y',v'⟩) ⟨r,t,j,p⟩

omit g in
theorem checked_over (l₀ : r.top < n) {K : Write.Params → Law}
    {L : Levels → Digits M w → Digits M w → Relation (Digits M w)}
    (body : ∀ {q : Write.Params} {d e e' I I' O O'}, q.r.top < n →
      Data (machine f) T d e e' q I I' O O' →
      Checked (machine f) T d e e' (K q) (L q.r I O)) (Γ : Ctx) :
    (target s (exactMachine f)).trueAt ((Write.over r K).goal Γ) := by
  apply Ordinary.form_equal s (exactMachine f) (a := (Write.over r K).ty)
    (t := (Write.over r K).lhs) (u := (Write.over r K).rhs)
  intro e e'
  have t (I I' O O') (z : Inputs (machine f) T r I I' O O') :
      Checked (machine f) T (width r) (extend (machine f) r e I O) (extend (machine f) r e' I' O') (K (fields r)) (L r I O) := by
    have q := body (by rw [fields_levels]; exact l₀) (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at q
    exact q
  exact ⟨Parameters (machine f) T r (L r),over_form s (exactMachine f) l₀ (k := K)
    (fun _ _ _ _ z => (t _ _ _ _ z).form),
    over_related (exactMachine f) (k := K) (fun _ _ _ _ z => (t _ _ _ _ z).holds)⟩

theorem check_law (l₀ : r.top < n) (l₁ : l < n) (tail : Body (machine f) T n l R k) (Γ : Ctx) :
    (target s (exactMachine f)).trueAt ((Arrange r l k).goal Γ) := by
  apply checked_over s l₀ (K := fun q => close q l (k q))
    (L := fun r I O => Algebra (machine f) T r I O l (R r I O))
  exact fun {_ _ _ _ _ _ _ _} a z => checked_close s g a l₁ z tail

end IIR.Schema

/-! The terminal judgemental equation. Unfold the fold once on the left at the given
terminal value. The right side retains the actual shape and arguments. -/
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
