module

public import IIR.Upper.SignatureFormation

@[expose] public section

set_option autoImplicit false

/-! An ordinary field delays only the signature continuation and leaves the domain
unchanged. -/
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

/-! When the branch index is defined, the encoded value function agrees with delayed
decoding on that branch. -/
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

/-! At a recursive field the dependent sum runs the signature continuation only after
receiving the entire family of children. -/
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

/-! Check the two calling orders for the recursive field. -/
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

/-! Extract the fold program for E in the original syntax. The signature object need
only evaluate and may be a neutral term. -/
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

/-! Interpret the original syntax using the equalities of the two carriers, decoders
and indices together. -/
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

/-! To describe the remaining relation for a dependent sum code it suffices to
consider the actual input on the left. -/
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
