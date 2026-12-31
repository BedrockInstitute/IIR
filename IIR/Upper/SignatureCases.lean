module

public import IIR.Upper.DependentAction

@[expose] public section

set_option autoImplicit false

/-! The object constant for terminal signatures. The ordinary shape consumes just one
output value. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Stop (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  Indexed m T r I fun x => Maps m (Out m T r O x) (Codes m T r I O)

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem stop_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' q.stopType (Stop (machine f) T q.r I O) := by
  unfold Write.Params.stopType Stop
  apply bind_index s z
  intro i u v t x y p₀ p₁ a b h
  have k := z.later p₀ p₁
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks (output_form s k h a b)
  exact fun _ _ _ => sig_form s g l (k.next _ _)

theorem stop_head (l : r.top < n) (z : Inputs (machine f) T r I I' O O')
    {x y u v} (h : Q (machine f) T I x y) (b : Out (machine f) T r O x u v) :
    Codes (machine f) T r I O (stopAt (machine f) x u) (stopAt (machine f) y v) :=
  (solid s g l z).2 _ _ (.inl ⟨x,u,y,v,rfl,rfl,h,b⟩)

theorem stop_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.stop r)) (.const (.stop r)) (Symbol.stop r).type := by
  apply constant s (exactMachine f) (b := .stop r) (R := Parameters (machine f) T r (Stop (machine f) T r))
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := Write.Params.stopType)
    intro I I' O O' z
    have k := stop_form s g (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' z
  cases sh : r.shape with
  | plain =>
    simp only [sh,Stop,Indexed]
    intro u v t
    rw [Realize.stop_plain (exactMachine f),Realize.stop_plain (exactMachine f),lifted]
    exact stop_head s g l z (index_zero s z sh) t
  | indexed k =>
    simp only [sh,Stop,Indexed]
    intro x y h
    rw [Realize.stop_index,Realize.stop_index,lifted]
    intro u v t
    rw [Realize.stop_end (exactMachine f),Realize.stop_end (exactMachine f),lifted]
    exact stop_head s g l z h t

end IIR.Schema

/-! The domain and continuation of an ordinary field. Record the actual arguments for
use in dependent branches. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Arg (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  All m (Univ m T r.i) fun a _ =>
    Maps m (Maps m (Q m T a) (Codes m T r I O)) (Codes m T r I O)

theorem lower {r : Levels} (l : r.top < n) : r.i < n := by
  rcases r with ⟨_ | _,_,_⟩ <;>
    simp only [Levels.top,Levels.sig,Levels.data] at l ⊢ <;> omega

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {a a' b b' : Digits M w} {α : Term}
include s

theorem form_at (u : Univ (machine f) T i a a') (L : Present (machine f) d e α a)
    (R : Present (machine f) d e' α a') : Form (machine f) T d e e' α (Q (machine f) T a) := by
  apply Form.intro
  rw [L.now,R.now]
  exact Describes.known (decode s u)

include g

theorem ordinary_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O')
    (u : Univ (machine f) T i a a') (L : Present (machine f) d e α a)
    (R : Present (machine f) d e' α a') :
    Form (machine f) T d e e' (α ⟶ q.sig) (Maps (machine f) (Q (machine f) T a) (Codes (machine f) T q.r I O)) := by
  unfold Write.arrow Maps
  apply Form.prod (exactMachine f) s.checks (form_at s u L R)
  exact fun _ _ _ => sig_form s g l (z.next _ _)

theorem arg_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' q.argType (Arg (machine f) T q.r I O) := by
  unfold Write.Params.argType Arg
  apply Form.prod (exactMachine f) s.checks (Form.level s.checks (lower l))
  intro a a' u
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks (ordinary_form s g l (z.next a a') u (Present.last (exactMachine f)) (Present.last (exactMachine f)))
  exact fun _ _ _ => sig_form s g l ((z.next _ _).next _ _)

theorem arg_head (l : r.top < n) (z : Inputs (machine f) T r I I' O O')
    (u : Univ (machine f) T r.i a a') (v : Calls (machine f) (Q (machine f) T a) (Codes (machine f) T r I O) b b') :
    Codes (machine f) T r I O (argAt (machine f) a b) (argAt (machine f) a' b') :=
  (solid s g l z).2 _ _ (.inr (.inl ⟨a,b,a',b',rfl,rfl,u,v⟩))

theorem arg_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.arg r)) (.const (.arg r)) (Symbol.arg r).type := by
  apply constant s (exactMachine f) (b := .arg r) (R := Parameters (machine f) T r (Arg (machine f) T r))
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := Write.Params.argType)
    intro I I' O O' z
    have k := arg_form s g (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' z a a' u
  rw [Realize.arg_at,Realize.arg_at,lifted]
  intro b b' v
  rw [Realize.arg_end (exactMachine f),Realize.arg_end (exactMachine f),lifted]
  exact arg_head s g l z u v

end IIR.Schema

/-! The index map of a recursive field. In the ordinary syntax the unit index of the
output alone determines the map. In the indexed syntax the map is an actual argument
whose interpretation must be retained. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def Mapped (m : Machine A) (T : Predicate A) (r : Levels) (I a : A)
    (R : A → Relation A) : Relation A :=
  match r.shape with
  | .plain => R (m.k₁ m.zero)
  | .indexed _ => All m (Maps m (Q m T a) (Q m T I)) fun z _ => R z

def MapName (m : Machine A) (d : Nat) (e : A) (r : Levels) (t : Term) (j : A) :=
  match r.shape with
  | .plain => j = m.k₁ m.zero
  | .indexed _ => Present m d e t j

theorem MapName.present {d : Nat} {e a : A} {r : Levels} {t : Term}
    (z : MapName m d e r t a) (c : r.shape = .indexed i) :
    Present m d e t a := by
  unfold MapName at z
  rwa [c] at z

theorem MapName.later {d : Nat} {e a u : A} {r : Levels} {t : Term}
    (z : MapName m d e r t a) (c : Later m d e i u) :
    MapName m i u r t a := by
  cases h : r.shape <;> simp only [MapName,h] at z ⊢
  · exact z
  exact z.later c

theorem MapName.next {d : Nat} {e a : A} {r : Levels} {t : Term}
    (z : MapName m d e r t a) (v : A) :
    MapName m (d+1) (m.pair e v) r t a := z.later (.more .here v)

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {a a' : Digits M w} {α : Term}
include s

theorem default_map (z : Inputs (machine f) T r I I' O O') (u : r.shape = .plain)
    (a : Digits M w) : Pairs (machine f) T (packet (machine f) r I O) a ((machine f).k₁ (machine f).zero) ((machine f).k₁ (machine f).zero) := by
  intro x y _
  exact ⟨_,_,(machine f).kxy ..,(machine f).kxy ..,index_zero s z u⟩

theorem map_form (z : Data (machine f) T d e e' q I I' O O') (t : Univ (machine f) T q.r.i a a')
    (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a') :
    Form (machine f) T d e e' (α ⟶ q.I) (Maps (machine f) (Q (machine f) T a) (Q (machine f) T I)) := by
  unfold Write.arrow Maps
  apply Form.prod (exactMachine f) s.checks (form_at s t L R)
  exact fun _ _ _ => index_form s (z.next _ _)

theorem bind_map (z : Data (machine f) T d e e' q I I' O O') (t : Univ (machine f) T q.r.i a a')
    (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a')
    {S : Digits M w → Relation (Digits M w)}
    {k : Term → Term}
    (body : ∀ {i u v b x y}, Later (machine f) d e i u → Later (machine f) d e' i v →
      MapName (machine f) i u q.r b x → MapName (machine f) i v q.r b y →
      Pairs (machine f) T (packet (machine f) q.r I O) a x y →
      Form (machine f) T i u v (k b) (S x)) :
    Form (machine f) T d e e' (q.bindMap α k) (Mapped (machine f) T q.r I a S) := by
  cases sh : q.r.shape with
  | plain =>
    simp only [Write.Params.bindMap,Mapped,sh]
    exact body .here .here (by simp only [MapName,sh]) (by simp only [MapName,sh])
      (default_map s z.args sh a)
  | indexed _ =>
    simp only [Write.Params.bindMap,Mapped,sh]
    apply Form.prod (exactMachine f) s.checks (map_form s z t L R)
    intro x y g
    apply body (.more .here _) (.more .here _) _ _ g
    all_goals simp only [MapName,sh]; exact Present.last (exactMachine f)

theorem map_related (z : Data (machine f) T d e e' q I I' O O')
    {S : Digits M w → Relation (Digits M w)} {k : Term → Law}
    (body : ∀ {i u v b x y}, Later (machine f) d e i u → Later (machine f) d e' i v →
      MapName (machine f) i u q.r b x → MapName (machine f) i v q.r b y →
      Pairs (machine f) T (packet (machine f) q.r I O) a x y →
      LiftRel (S x) (Eval (machine f) i u (k b).lhs) (Eval (machine f) i v (k b).rhs)) :
    LiftRel (Mapped (machine f) T q.r I a S) (Eval (machine f) d e (q.mapLaw α k).lhs)
      (Eval (machine f) d e' (q.mapLaw α k).rhs) := by
  cases sh : q.r.shape with
  | plain =>
    simp only [Write.Params.mapLaw,Mapped,sh]
    exact body .here .here (by simp only [MapName,sh]) (by simp only [MapName,sh])
      (default_map s z.args sh a)
  | indexed _ =>
    simp only [Write.Params.mapLaw,Mapped,sh,Write.bind]
    apply relate_lam (exactMachine f)
    intro x y g
    apply body (.more .here _) (.more .here _) _ _ g
    all_goals simp only [MapName,sh]; exact Present.last (exactMachine f)

end IIR.Schema

/-! The result function must work on every related pair of arguments. Evaluate the
indices pointwise to pass from the object Π-type to Vals in the registration table. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def AtMap (m : Machine A) (T : Predicate A) (r : Levels) (O j x : A) :=
  Through m T (m.call (some (packet m r (pt m) O).output) (m.ap j x))

theorem at_arg {j x z : A} (T : Predicate A) (r : Levels) (O : A) (h : m.ap j x = some z) :
    AtMap m T r O j x = Out m T r O z := by
  unfold AtMap
  rw [h,Realize.call_first]
  rfl

theorem vals {r : Levels} {I O a b b' : A} (k : Pairs m T (packet m r I O) a b b') :
    Vals m T (packet m r I O) a b = All m (Q m T a) fun x _ => AtMap m T r O b x := by
  funext u v
  unfold Vals All
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun q => ?_
  obtain ⟨z,z',g,_,_⟩ := k _ _ q
  simp only [at_arg T r O g]
  constructor
  · rintro ⟨i,h,p⟩
    obtain rfl := Option.some.inj (g.symm.trans h)
    exact p
  exact fun p => ⟨z,g,p⟩

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {a a' b b' : Digits M w} {α β : Term}
include s

theorem results_form (z : Data (machine f) T d e e' q I I' O O') (t : Univ (machine f) T q.r.i a a')
    (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a')
    (B : MapName (machine f) d e q.r β b) (B' : MapName (machine f) d e' q.r β b')
    (u : Pairs (machine f) T (packet (machine f) q.r I O) a b b') :
    Form (machine f) T d e e' (q.results α β) (Vals (machine f) T (packet (machine f) q.r I O) a b) := by
  rw [vals u]
  unfold Write.Params.results
  apply Form.prod (exactMachine f) s.checks (form_at s t L R)
  intro x y g
  obtain ⟨v,v',e₀,e₁,h⟩ := u x y g
  rw [at_arg T q.r O e₀]
  cases sh : q.r.shape with
  | plain =>
    apply Form.intro
    simp only [Write.Params.output,Write.Params.atIndex,sh]
    rw [(z.left.output.next _).now,(z.right.output.next _).now,plain_out _ _ _ sh]
    exact Describes.known (decode s (z.args.plain sh).2.2)
  | indexed _ =>
    apply output_form s (z.next x y) h
    · exact ((B.present sh).next x).call (exactMachine f) (Present.last (exactMachine f)) e₀
    · exact ((B'.present sh).next y).call (exactMachine f) (Present.last (exactMachine f)) e₁

include g
theorem later_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O')
    (t : Univ (machine f) T q.r.i a a') (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a')
    (B : MapName (machine f) d e q.r β b) (B' : MapName (machine f) d e' q.r β b')
    (u : Pairs (machine f) T (packet (machine f) q.r I O) a b b') :
    Form (machine f) T d e e' (q.results α β ⟶ q.sig)
      (Maps (machine f) (Vals (machine f) T (packet (machine f) q.r I O) a b) (Codes (machine f) T q.r I O)) := by
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks (results_form s z t L R B B' u)
  exact fun _ _ _ => sig_form s g l (z.next _ _)

end IIR.Schema

/-! A recursive field retains quantification over all valid output functions. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Rec (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  All m (Univ m T r.i) fun a _ =>
    Mapped m T r I a fun j => Maps m
      (Maps m (Vals m T (packet m r I O) a j) (Codes m T r I O)) (Codes m T r I O)

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem rec_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' q.recType (Rec (machine f) T q.r I O) := by
  unfold Write.Params.recType Rec
  apply Form.prod (exactMachine f) s.checks (Form.level s.checks (lower l))
  intro a a' t
  apply bind_map s (z.next a a') t (Present.last (exactMachine f)) (Present.last (exactMachine f))
  intro i u v b j j' p₀ p₁ B B' g₀
  have k := (z.next a a').later p₀ p₁
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks (later_form s g l k t
    ((Present.last (exactMachine f)).later p₀) ((Present.last (exactMachine f)).later p₁) B B' g₀)
  exact fun _ _ _ => sig_form s g l (k.next _ _)

theorem rec_head (l : r.top < n) (z : Inputs (machine f) T r I I' O O')
    {a a' j j' b b'} (u : Univ (machine f) T r.i a a')
    (t : Pairs (machine f) T (packet (machine f) r I O) a j j')
    (v : Calls (machine f) (Vals (machine f) T (packet (machine f) r I O) a j) (Codes (machine f) T r I O) b b') :
    Codes (machine f) T r I O (recAt (machine f) a j b) (recAt (machine f) a' j' b') :=
  (solid s g l z).2 _ _ (.inr (.inr ⟨a,j,b,a',j',b',rfl,rfl,u,t,v⟩))

theorem rec_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.recField r)) (.const (.recField r))
      (Symbol.recField r).type := by
  apply constant s (exactMachine f) (b := .recField r) (R := Parameters (machine f) T r (Rec (machine f) T r))
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := Write.Params.recType)
    intro I I' O O' z
    have k := rec_form s g (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' z a a' u
  cases sh : r.shape with
  | plain =>
    simp only [sh,Mapped,Realize.rec_plain (exactMachine f),lifted]
    intro b b' v
    rw [Realize.rec_end (exactMachine f),Realize.rec_end (exactMachine f),lifted]
    exact rec_head s g l z u (default_map s z sh _) v
  | indexed k =>
    simp only [sh,Mapped,Realize.rec_at,lifted]
    intro j j' t
    rw [Realize.rec_index,Realize.rec_index,lifted]
    intro b b' v
    rw [Realize.rec_end (exactMachine f),Realize.rec_end (exactMachine f),lifted]
    exact rec_head s g l z u t v

end IIR.Schema

/-! Evaluation of the object terms persists in every extended environment. The fourth
argument of the fold gives the closure without first computing the result of the fold. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

variable {e I O x a b k o : A} {d : Nat} {q : Write.Params} {u v t : Term}
namespace Names
variable (z : Names m d e q I O) (h : m.Exact)
include z h

theorem terminal (r : Present m d e t x) (p : q.r.shape = .plain → x = m.zero)
    (s : Present m d e v o) :
    Present m d e (q.stop t v) (stopAt m x o) := by
  have w := z.tag h (b := .stop q.r) (u := Realize.stopCore m q.r.shape) rfl
  unfold Write.Params.stop Write.Params.atIndex
  cases l : q.r.shape with
  | plain =>
    obtain rfl := p l
    rw [l] at w
    exact w.call h s (Realize.stop_plain h ..)
  | indexed i =>
    rw [l] at w
    exact (w.call h r (Realize.stop_index m i x)).call h s (Realize.stop_end h ..)

theorem ordinary (r : Present m d e u a) (s : Present m d e v b) :
    Present m d e (q.arg u v) (argAt m a b) := by
  have w := z.tag h (b := .arg q.r) (u := Realize.two m (Realize.tag m 1)) rfl
  exact (w.call h r (Realize.arg_at ..)).call h s (Realize.arg_end h ..)

theorem recursive (r : Present m d e u a) (j : MapName m d e q.r t k)
    (s : Present m d e v b) : Present m d e (q.recField u t v) (recAt m a k b) := by
  have w := z.tag h (b := .recField q.r) (u := Realize.recCore m q.r.shape) rfl
  unfold Write.Params.recField Write.Params.atIndex
  cases l : q.r.shape with
  | plain =>
    simp only [MapName,l] at j
    subst k
    rw [l] at w
    exact (w.call h r (Realize.rec_plain h _)).call h s (Realize.rec_end h ..)
  | indexed i =>
    rw [l] at w
    have g := (w.call h r (Realize.rec_at ..)).call h (j.present l) (Realize.rec_index ..)
    exact g.call h s (Realize.rec_end h ..)

theorem folding {P c : Term} {p : A} (l : Nat) (w : Present m d e P p)
    (r : Present m d e u a) (j : Present m d e t k) (s : Present m d e c b) :
    Present m d e (q.fold l P u t c) (Realize.foldAt m q.r.shape a k b) := by
  have d := z.tag h (b := .fold q.r l) (u := m.k₁ (Realize.foldCore m q.r.shape)) rfl
  have g := (d.call h w (Realize.fold_motive ..)).call h r (Realize.fold_stopAlg ..)
  exact (g.call h j (Realize.fold_argAlg ..)).call h s (Realize.fold_recAlg h ..)

end Names

end IIR.Schema

/-! The induction hypothesis takes the actual continuation S a as its argument.
Reading Section as the dependent Π-type of the object syntax requires the continuation
to return values on related inputs. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def AfterCall (m : Machine A) (T : Predicate A) (P S x : A) :=
  Through m T (m.call (some P) (m.ap S x))

theorem at_call {S x z : A} (T : Predicate A) (P : A) (h : m.ap S x = some z) :
    AfterCall m T P S x = Fiber m T P z := by
  unfold AfterCall
  rw [h,Realize.call_first]
  rfl

theorem section_eq {X Y : Relation A} {b b' : A}
    (T : Predicate A) (P : A) (e : Calls m X Y b b') :
    Section m T P X b = All m X fun x _ => AfterCall m T P b x := by
  funext u v
  unfold Section All
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun q => ?_
  obtain ⟨z,z',g,_,_⟩ := e _ _ q
  simp only [at_call T P g]
  constructor
  · rintro ⟨i,h,p⟩
    obtain rfl := Option.some.inj (g.symm.trans h)
    exact p
  exact fun p => ⟨z,g,p⟩

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {P b : Term} {u v x y : Digits M w}
  {X Y : Relation (Digits M w)}

include s

theorem return_form (L : Present (machine f) d e P u) (R : Present (machine f) d e' P v)
    (g : Maps (machine f) X (Univ (machine f) T l) u v)
    (H : Present (machine f) d e b x) (K : Present (machine f) d e' b y) (t : X x y) :
    Form (machine f) T d e e' (P ⬝ b) (Fiber (machine f) T u x) := by
  apply Form.intro
  rw [Ordinary.eval_call (exactMachine f) L.now H.now, Ordinary.eval_call (exactMachine f) R.now K.now]
  exact decode_lift s (g x y t)

theorem section_form (L : Present (machine f) d e P u) (R : Present (machine f) d e' P v)
    (g : Maps (machine f) X (Univ (machine f) T l) u v)
    (H : Present (machine f) d e b x) (K : Present (machine f) d e' b y)
    {A : Term} (t : Form (machine f) T d e e' A Y) (c : Calls (machine f) Y X x y) :
    Form (machine f) T d e e' (pi A fun z => P ⬝ (b ⬝ z)) (Section (machine f) T u Y x) := by
  rw [section_eq T u c]
  apply Form.prod (exactMachine f) s.checks t
  intro i j p
  obtain ⟨z,w,q,r,a⟩ := c _ _ p
  rw [at_call T u q]
  exact return_form s (L.next _) (R.next _) g
    ((H.next _).call (exactMachine f) (Present.last (exactMachine f)) q) ((K.next _).call (exactMachine f) (Present.last (exactMachine f)) r) a

end IIR.Schema
