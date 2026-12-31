module

public import IIR.Upper.NumeralInduction

@[expose] public section

set_option autoImplicit false

/-! Unpack the object predecessor domain to recover two numerical payloads for the
same internal predecessor and an actual primitive recursive edge. Conversely, give
membership evidence for every such internal predecessor and every pair of its
payloads. -/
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

/-! The predecessor test is bounded in the original model. Each actual predecessor
supplies an argument whose first projection recovers its payload. -/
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

/-! Assign ranks by observed number. If at the earliest witness in each class every
predecessor has a still earlier witness, the exact internal graph of least ranks
decreases along every predecessor step. -/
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

/-! Each level need only cover its own accessibility tree. The next level can reuse
all previously bounded ranks. A pure formula expresses the rank relation, and the
external relation L requires no prior internal well-ordering proof. -/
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

/-! Connect the rank argument to well-foundedness. Supply node ranks for observable
points one level at a time. The final step requires coverage of the corresponding
points from interpreted standard numerals and self-related root values. -/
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
