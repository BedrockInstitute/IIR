module

public import IIR.Upper.Payload

@[expose] public section

set_option autoImplicit false

/-! Joint induction motive for the numeral carrier. It permits exactly three signature
positions and specifies the payload relation at each registered position. -/
namespace IIR.Counting
open Table
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {A : Type} {m : Machine A} {T S : Predicate A} {d : Nat} {e : A}
  {N : Relation A} {x y z u v t : A}

def numeralKey (m : Machine A) (d : Nat) (e : A) : Key A :=
  ⟨m.zero,pt m,signatureCode m d e⟩

def growth (m : Machine A) (d : Nat) (e : A) :=
  nextCode m (d+1) (m.pair e (m.succ m.zero))

def via (m : Machine A) (r b t : A) := t = r ∨ t = b ∨ t = seed m

def Same (N : Relation A) : Relation A := fun x y => ∃ i, N i x ∧ N i y
def OpenStep (m : Machine A) (N : Relation A) (x y : A) :=
  ∃ g h, x = m.pair g m.zero ∧ y = m.pair h m.zero ∧
    LiftRel (Same N) (m.ap g m.zero) (m.ap h m.zero)

def readDigits (m : Machine A) (N : Relation A) (r b : A) : Table.Motive A where
  visit := via m r b
  payload t _ x y :=
    (t = seed m → Apart m.zero x y) ∧ (t = b → OpenStep m N x y) ∧ (t = r → Same N x y)
  atNode _ := Same N

theorem visible_same {D X : Type} {M : Model D} {w : D}
    {v : View m M w} {s : Scope D X} {x y : X → A}
    (b : Basic v N) (h : Seen v s x) (k : Seen v s y) :
    Seen v s (fun j => Same N (x j) (y j)) := by
  unfold Same
  apply Seen.ex
  have g := (b.any _).use (Seen.new s v)
  exact (g.use h.down).and (g.use k.down)

theorem visible_open {D X : Type} {M : Model D} {w : D}
    {v : View m M w} {s : Scope D X} {x y : X → A}
    (b : Basic v N) (h : Seen v s x) (k : Seen v s y) :
    Seen v s (fun j => OpenStep m N (x j) (y j)) := by
  unfold OpenStep LiftRel
  repeat' first | apply visible_same b | arithmetic_fact

theorem visible_digits {D : Type} {M : Model D} {w : D}
    {v : View m M w} (n : Basic v N) (r b : A) :
    MotiveOK v (readDigits m N r b) := by
  constructor
  · apply seen1
    intro X s a h
    simp only [readDigits,via]
    check_arithmetic
  constructor
  · apply seen4
    intro X s a y c d t _ g k
    simp only [readDigits,Apart]
    repeat' first | apply visible_open n | apply visible_same n | arithmetic_fact
  apply seen3
  intro X s a y c _ h k
  exact visible_same n h k

end
end IIR.Counting

/-! Unfold the three actual numeral signature addresses by one step, distinguishing
ordinary fields from recursive ones. The input table is an earlier one and may lack
closure under any carrier. -/
namespace IIR.Counting
open Table
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {A : Type} {m : Machine A} {T S : Predicate A} {d : Nat} {e : A}
  {N : Relation A} {x y z u v t : A}

variable {p : Key A}

theorem key_eq (m : Machine A) (d : Nat) (e : A) :
    numberCode m d e = (numeralKey m d e).type m m.zero := rfl

theorem field_seed : ¬ Field m S p (seed m) x y t := by
  simp [Field,seed,stopAt,argAt,recAt,markEq]

theorem field_root :
    Field m S p (signatureCode m d e) x y t ↔
      Has m S (Table.two m) ∧ Q m S (Table.two m) x y ∧ m.ap (bundle m d e either) x = some t := by
  simp [Field,signatureCode,argAt,recAt,markEq,pairEq,and_assoc]

theorem field_growth :
    Field m S p (growth m d e) x y t ↔
      Has m S (pt m) ∧ Many m S (Node m S p) (pt m) (m.k₁ m.zero) x y ∧
      m.ap (tailCode m (d+1) (m.pair e (m.succ m.zero))) (Realize.V m p.root x) = some t := by
  simp [Field,growth,nextCode,argAt,recAt,markEq,pairEq,and_assoc]

theorem pay_seed (a : PayStep m S (numeralKey m d e) (seed m) z x y) :
    Apart m.zero x y := by
  rcases a with ⟨_,_,_,_,⟨_,k⟩|⟨q,_⟩⟩|⟨_,_,_,_,_,_,_,k,_⟩
  · exact k
  · exact False.elim (m.nonzero _ q.symm)
  exact False.elim (field_seed k)

def PairStep (m : Machine A) (S : Predicate A) (p : Key A) (s z x y : A) :=
  ∃ f g v w t, x = m.pair f v ∧ y = m.pair g w ∧
    Field m S p s f g t ∧ Pay m S p t z v w

theorem pay_root (a : PayStep m S p (signatureCode m d e) z x y) :
    PairStep m S p (signatureCode m d e) z x y := by
  rcases a with ⟨i,o,j,_⟩|k
  · simp [signatureCode,stopAt,argAt,markEq] at j
  exact k

theorem pay_growth (a : PayStep m S p (growth m d e) z x y) :
    PairStep m S p (growth m d e) z x y := by
  rcases a with ⟨i,o,j,_⟩|k
  · simp [growth,nextCode,stopAt,recAt,markEq] at j
  exact k

theorem asks (c : via m (signatureCode m d e) (growth m d e) t) (h : Request m t x) :
    x = Table.two m ∨ x = pt m := by
  rcases c with rfl|rfl|rfl <;>
    simp [Request,signatureCode,growth,nextCode,seed,stopAt,argAt,recAt,markEq,pairEq] at h <;>
    simp [h]

end
end IIR.Counting

/-! Reached positions and fields with replies. The ordinary branch reads a Boolean
code. The successor branch requires the unit code in the original table and uses
preservation to recover the unit argument. -/
namespace IIR.Counting
open Table
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {A : Type} {m : Machine A} {T S : Predicate A} {d : Nat} {e : A}
  {N : Relation A} {x y z u v t : A}
variable {r : Rules A} {n : Nat} (h : m.Exact) (k : Checks m r n T)
  (a : Extends m S T) {p : Key A}
include h k a

theorem root_value (b : Field m S p (signatureCode m d e) x y t) :
    (x = m.zero ∧ y = m.zero ∧ t = seed m) ∨
    (x = m.succ m.zero ∧ y = m.succ m.zero ∧ t = growth m d e) := by
  obtain ⟨_,q,v⟩ := field_root.mp b
  have u : Q m T (Table.two m) x y := a.grows q
  rw [k.origin.correct.bit k.closed.bit] at u
  rcases u with ⟨rfl,rfl|rfl⟩
  · exact .inl ⟨rfl,rfl,Option.some.inj (v.symm.trans (eval_either_zero h d e))⟩
  exact .inr ⟨rfl,rfl,Option.some.inj (v.symm.trans (eval_either_next h d e))⟩

theorem growth_value (b : Field m S p (growth m d e) x y t) :
    t = seed m ∧ LiftRel (Node m S p m.zero) (m.ap x m.zero) (m.ap y m.zero) := by
  obtain ⟨i,q,v⟩ := field_growth.mp b
  refine ⟨Option.some.inj (v.symm.trans (tail_run h ..)),?_⟩
  have z : Q m S (pt m) m.zero m.zero := by
    rw [(a.stable i).2,k.origin.correct.unit k.closed.unit]
    exact ⟨rfl,rfl⟩
  obtain ⟨j,l,g⟩ := q _ _ z
  obtain rfl := Option.some.inj (l.symm.trans (m.kxy ..))
  exact g

theorem via_step
    (w : Covers m S (numeralKey m d e) (readDigits m N (signatureCode m d e) (growth m d e)))
    (j : ReachStep m S (numeralKey m d e) t) :
    via m (signatureCode m d e) (growth m d e) t := by
  rcases j with rfl | ⟨s,x,y,l,b⟩
  · exact .inl rfl
  have g : via m (signatureCode m d e) (growth m d e) s := w.1 _ l
  rcases g with rfl|rfl|rfl
  · rcases root_value h k a b with ⟨_,_,r⟩|⟨_,_,r⟩
    · exact .inr (.inr r)
    exact .inr (.inl r)
  · exact .inr (.inr (growth_value h k a b).1)
  exact (field_seed b).elim

theorem open_step
    (w : Covers m S (numeralKey m d e) (readDigits m N (signatureCode m d e) (growth m d e)))
    (j : PayStep m S (numeralKey m d e) (growth m d e) z x y) :
    OpenStep m N x y := by
  obtain ⟨f,g,u,v,t,rfl,rfl,b,q⟩ := pay_growth j
  obtain ⟨r,α,β,s,l,i⟩ := growth_value h k a b
  obtain ⟨rfl,rfl⟩ := (w.2.1 t z u v q).1 r
  exact ⟨f,g,rfl,rfl,α,β,s,l,w.2.2 _ _ _ i⟩

end
end IIR.Counting

/-! Interpret two payloads at the same internal number. Uniqueness of the number
handles composition of the node relation. Issuing the code uses only lower-level unit
and Booleans, without a higher-level signature code already in the table. -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)
open Table
variable {f} {T S : Predicate (Digits M w)} {n d : Nat}
    {e x y z : Digits M w} (s : Series (machine f) (rules (machine f)) n T)

def countMotive (f : Frame M w) (d : Nat) (e : Digits M w) :=
  readDigits (machine f) (Num f) (signatureCode (machine f) d e) (growth (machine f) d e)

include s in
theorem root_step (a : Extends (machine f) S T)
    (w : Covers (machine f) S (numeralKey (machine f) d e) (countMotive f d e))
    (j : PayStep (machine f) S (numeralKey (machine f) d e) (signatureCode (machine f) d e) z x y) :
    Same (Num f) x y := by
  obtain ⟨u,v,b,c,t,rfl,rfl,h,q⟩ := pay_root j
  rcases root_value (exactMachine f) s.checks a h with ⟨rfl,rfl,r⟩|⟨rfl,rfl,r⟩
  · obtain ⟨rfl,rfl⟩ := (w.2.1 _ _ _ _ q).1 r
    exact ⟨(machine f).zero,(num_zero f).mpr rfl,(num_zero f).mpr rfl⟩
  obtain ⟨g,g',rfl,rfl,x,y,k,l,i,o,u⟩ := (w.2.1 _ _ _ _ q).2.1 r
  exact ⟨(machine f).succ i,(num_next f).mpr ⟨_,_,rfl,k,o⟩,(num_next f).mpr ⟨_,_,rfl,l,u⟩⟩

theorem node_step (w : Covers (machine f) S (numeralKey (machine f) d e) (countMotive f d e))
    (j : NodeStep (machine f) S (numeralKey (machine f) d e) z x y) :
    Same (Num f) x y := by
  rcases j with q|q|⟨u,b,c⟩|⟨i,_,q⟩
  · exact (w.2.1 _ _ _ _ q).2.2 rfl
  · obtain ⟨i,h,g⟩ := w.2.2 _ _ _ q
    exact ⟨i,g,h⟩
  · obtain ⟨i,h,g⟩ := w.2.2 _ _ _ b
    obtain ⟨k,l,t⟩ := w.2.2 _ _ _ c
    obtain rfl := num_unique f g l
    exact ⟨i,h,t⟩
  exact w.2.2 _ _ _ q

include s

theorem full_recognition (d : Nat) (e : Digits M w) :
    Covers (machine f) T (numeralKey (machine f) d e) (countMotive f d e) := by
  apply Table.jointly s (visible_digits (num_basic f) _ _)
  intro S a w
  refine ⟨fun _ j => via_step (exactMachine f) s.checks a w j,?_,fun _ _ _ j => node_step w j⟩
  intro t z x y k
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact pay_seed k
  · rintro rfl
    exact open_step (exactMachine f) s.checks a w k
  rintro rfl
  exact root_step s a w k

theorem has_number (d : Nat) (e : Digits M w) :
    Has (machine f) T (numberCode (machine f) d e) := by
  rw [key_eq]
  apply issueCarrier s
  refine ⟨s.checks.closed.unit,?_⟩
  intro t a h k
  rcases asks ((full_recognition s d e).1 _ h) k with rfl|rfl
  · exact s.checks.closed.bit
  exact s.checks.closed.unit

theorem read_number {d : Nat} {e : Digits M w} (h : Q (machine f) T (numberCode (machine f) d e) x y) :
    Same (Num f) x y := by
  have u := has_number s d e
  rw [key_eq] at u h
  rw [readCarrier s u] at h
  exact (full_recognition s d e).2.2 _ _ _ h

end
end IIR.Counting

/-! Supply payloads row by row in the converse direction. A successor needs only the
values of two codes at the unit argument. The programs may differ and may be undefined
elsewhere. -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)
open Table
variable {f} {T S : Predicate (Digits M w)} {n d : Nat}
    {e x y z : Digits M w} (s : Series (machine f) (rules (machine f)) n T)

include s

theorem pay_done (d : Nat) (e : Digits M w) :
    Pay (machine f) T (numeralKey (machine f) d e) (seed (machine f)) (machine f).zero (machine f).zero (machine f).zero := by
  apply (closedCarrier s _).2.1
  refine .inl ⟨(machine f).zero,(machine f).zero,rfl,?_,.inl ⟨rfl,rfl,rfl⟩⟩
  change Q (machine f) T (pt (machine f)) _ _
  rw [s.checks.origin.correct.unit s.checks.closed.unit]
  exact ⟨rfl,rfl⟩

theorem node_zero (d : Nat) (e : Digits M w) :
    Node (machine f) T (numeralKey (machine f) d e) (machine f).zero (startPayload (machine f)) (startPayload (machine f)) := by
  apply (closedCarrier s _).2.2
  apply Or.inl
  apply (closedCarrier s _).2.1
  refine .inr ⟨(machine f).zero,(machine f).zero,(machine f).zero,(machine f).zero,seed (machine f),rfl,rfl,?_,pay_done s d e⟩
  apply field_root.mpr
  refine ⟨s.checks.closed.bit,?_,eval_either_zero (exactMachine f) d e⟩
  rw [s.checks.origin.correct.bit s.checks.closed.bit]
  exact ⟨rfl,.inl rfl⟩

theorem node_next {g h : Digits M w}
    (u : (machine f).ap g (machine f).zero = some x) (v : (machine f).ap h (machine f).zero = some y)
    (p : Node (machine f) T (numeralKey (machine f) d e) (machine f).zero x y) :
    Node (machine f) T (numeralKey (machine f) d e) (machine f).zero (morePayload (machine f) g) (morePayload (machine f) h) := by
  apply (closedCarrier s _).2.2
  apply Or.inl
  apply (closedCarrier s _).2.1
  refine .inr ⟨(machine f).succ (machine f).zero,(machine f).succ (machine f).zero,_,_,growth (machine f) d e,rfl,rfl,?_,?_⟩
  · apply field_root.mpr
    refine ⟨s.checks.closed.bit,?_,eval_either_next (exactMachine f) d e⟩
    rw [s.checks.origin.correct.bit s.checks.closed.bit]
    exact ⟨rfl,.inr rfl⟩
  apply (closedCarrier s _).2.1
  refine .inr ⟨g,h,_,_,seed (machine f),rfl,rfl,?_,pay_done s d e⟩
  apply field_growth.mpr
  refine ⟨s.checks.closed.unit,?_,tail_run (exactMachine f) ..⟩
  intro i j a
  rw [s.checks.origin.correct.unit s.checks.closed.unit] at a
  obtain ⟨rfl,rfl⟩ := a
  exact ⟨(machine f).zero,(machine f).kxy ..,x,y,u,v,p⟩

end
end IIR.Counting

/-! The numeral carrier already has its exact decoding at level zero. Conversely, for
each internal number, any two actual payloads of its row are related, including at
nonstandard rows. -/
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

/-! The type of a binary primitive recursive edge can be inhabited only when the
program returns the model's zero. Both arguments may change payloads in later
environments without changing the test. -/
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
