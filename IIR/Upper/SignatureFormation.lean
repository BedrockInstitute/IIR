module

public import IIR.Upper.Folds

@[expose] public section

set_option autoImplicit false

/-! Align the parameters of the object syntax with registration keys. The ordinary
output is a constant program over the unit index domain. No extra index enters the
environment. -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def packet (m : Machine A) (r : Levels) (I O : A) : Table.Params A :=
  ⟨tower m r.i,I,match r.shape with
      | .plain => m.k₁ O
      | .indexed _ => O⟩

abbrev Codes (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  Sig m T (packet m r I O)

structure Data (m : Machine A) (T : Predicate A) (d : Nat) (e f : A)
    (q : Write.Params) (I I' O O' : A) : Prop where
  args : Inputs m T q.r I I' O O'
  left : Names m d e q I O
  right : Names m d f q I' O'

variable {e f I I' O O' : A} {d : Nat} {q : Write.Params} {r : Levels}

theorem Data.next (z : Data m T d e f q I I' O O') (x y : A) :
    Data m T (d+1) (m.pair e x) (m.pair f y) q I I' O O' :=
  ⟨z.args,z.left.next _,z.right.next _⟩

theorem data (h : m.Exact) (z : Inputs m T r I I' O O') :
    Data m T (width r) (extend m r e I O) (extend m r f I' O') (fields r) I I' O O' :=
  ⟨by rw [fields_levels]; exact z,(names (e := e) (f := f) h z).1,(names (e := e) (f := f) h z).2⟩

theorem Names.tag (z : Names m d e q I O) (h : m.Exact) {b : Symbol} {u : A}
    (k : Realize.code m b = Realize.dropIO m q.r.shape u) : Present m d e (q.tag b) u := by
  have g := Present.symbol (m := m) (d := d) (e := e) b
  rw [k] at g
  rcases q with ⟨⟨_ | l,i,j⟩,p,r⟩
  · exact g.call h z.output (m.kxy ..)
  exact (g.call h z.index (m.kxy ..)).call h z.output (m.kxy ..)

theorem Names.signature (z : Names m d e q I O) (h : m.Exact)
    (o : q.r.shape = .plain → I = pt m) :
    Present m d e q.sig ((packet m q.r I O).code m) := by
  have g := Present.symbol (m := m) (d := d) (e := e) (.sig q.r)
  rcases q with ⟨⟨_ | l,i,j⟩,p,r⟩
  · obtain rfl := o rfl
    exact g.call h z.output (Realize.sig_plain h ..)
  exact (g.call h z.index (Realize.sig_index m i l _)).call h z.output (Realize.sig_end h ..)

theorem Inputs.plain (q : Inputs m T r I I' O O') (g : r.shape = .plain) :
    I = pt m ∧ I' = pt m ∧ Univ m T r.j O O' := by
  unfold Inputs at q
  rw [g] at q
  exact q

theorem Data.signature (z : Data m T d e f q I I' O O') (h : m.Exact) :
    Present m d e q.sig ((packet m q.r I O).code m) ∧
    Present m d f q.sig ((packet m q.r I' O').code m) :=
  ⟨z.left.signature h (fun g => (z.args.plain g).1),
   z.right.signature h (fun g => (z.args.plain g).2.1)⟩

theorem Inputs.indexed (q : Inputs m T r I I' O O') (g : r.shape = .indexed i) :
    Univ m T i I I' ∧ Family m T I r.j O O' := by
  unfold Inputs at q
  rw [g] at q
  exact q

end IIR.Schema

/-! Signature formation for the two parameter lists. The indexed case lifts the index
and output levels separately, and the ordinary case uses a constant output. -/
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

/-! Index and output types determined by the parameters. The ordinary shape has just
one object output O. The lemma applies after arbitrarily many extensions of the
environment. -/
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

/-! Assemble the index prefix according to the shape. Carry extension evidence for
each environment so that the body can still read the original parameters. -/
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

/-! The object fold reuses the proof that arguments persist from signature formation. -/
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

/-! The code of an object λ depends on the environment. Use its evaluation equation
only at the specified arguments. -/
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

/-! The three closures for the fold use the corresponding subterms of the object
definition. -/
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
