module

public import IIR.Upper.FiniteBounds

@[expose] public section

set_option autoImplicit false

/-! Unfold numeral payloads row by row on internal numbers. A successor must call its
stored function. The one earlier witness needed for this call can be registered again
directly from an earlier row. -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

def digitsStep {A : Type} (m : Machine A) (P : A → Prop) (z : A) :=
    z = m.pair m.zero (m.pair m.zero m.zero) ∨
    ∃ n i g y,
      z = m.pair i (m.pair (m.succ m.zero) (m.pair g m.zero)) ∧
      m.ap m.next n = some i ∧ m.ap g m.zero = some y ∧ P (m.pair n y)

theorem digits_seen {A X : Type} {m : Machine A} {v : View m M w} {s : Scope D X}
    {P : X → A → Prop} {z : X → A} (u : Seen v s P) (b : Seen v s z) :
    Seen v s (fun x => digitsStep m (P x) (z x)) := by
  unfold digitsStep
  check_arithmetic

abbrev numeralStep := digitsStep (machine f)

theorem numeral_step : Visible f (numeralStep f) := by
  intro X s R i z hR hi hz
  have Z : Seen (actual f) s z := ⟨hz⟩
  have H : Seen (actual f) s (fun x => Earlier f (R x) (i x)) := by
    apply Seen.lam
    intro Y t π a j r
    exact ⟨visibleEarlier f (a hR) (fun {_ _ _} k => hi (Scope.chain a k)) r.ok⟩
  exact (digits_seen H Z).atFact

def numeralBook : D :=
  (Visible.build (f := f) (F := numeralStep f) (numeral_step f)).choose

theorem numeral_full : Full f (numeralStep f) (numeralBook f) :=
  (Visible.build (f := f) (F := numeralStep f) (numeral_step f)).choose_spec

theorem numeral_fixed (z : Digits M w) :
    Done f (numeralBook f) z ↔ numeralStep f (Done f (numeralBook f)) z := by
  constructor
  · rintro ⟨i,p⟩
    rcases (numeral_full f i z).mp p with q|⟨n,l,g,y,e,a,b,j,_,u⟩
    · exact .inl q
    exact .inr ⟨n,l,g,y,e,a,b,j,u⟩
  rintro (q|⟨n,l,g,y,e,a,b,j,u⟩)
  · exact ⟨f.zero,(numeral_full f _ _).mpr (.inl q)⟩
  exact ⟨f.succ j,(numeral_full f _ _).mpr (.inr ⟨n,l,g,y,e,a,b,j,(f.follows j).1,u⟩)⟩

def Num (n x : Digits M w) := Done f (numeralBook f) ((machine f).pair n x)

theorem num_basic : Basic (actual f) (Num f) := by
  apply Seen.lam
  intro X s π _ n p
  apply Seen.lam
  intro Y t κ a x r
  exact ⟨visibleDone f (numeralBook f) (((p.map a).pair r).atAtom)⟩

end
end IIR.Counting

/-! A successor payload stores only a function code. The payload determines a unique
number, although different functions may witness that number. Induct on internal
numbers. -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

variable {n x : Digits M w}

theorem num_zero : Num f (machine f).zero x ↔ x = (machine f).pair (machine f).zero (machine f).zero := by
  rw [Num,numeral_fixed]
  constructor
  · rintro (e|⟨a,i,g,y,e,h,u,t⟩)
    · exact ((machine f).pair_inj e).2
    have p := Option.some.inj (((machine f).inc a).symm.trans h)
    exact False.elim ((machine f).nonzero _ (p.trans ((machine f).pair_inj e).1.symm))
  rintro rfl
  exact .inl rfl

theorem num_next : Num f ((machine f).succ n) x ↔
    ∃ g y, x = (machine f).pair ((machine f).succ (machine f).zero) ((machine f).pair g (machine f).zero) ∧
      (machine f).ap g (machine f).zero = some y ∧ Num f n y := by
  rw [Num,numeral_fixed]
  constructor
  · rintro (e|⟨a,i,g,y,e,h,u,t⟩)
    · exact False.elim ((machine f).nonzero _ ((machine f).pair_inj e).1)
    have p := Option.some.inj (((machine f).inc a).symm.trans h)
    obtain rfl := f.succ_inj (i := n) (j := a) (((machine f).pair_inj e).1.trans p.symm)
    exact ⟨g,y,((machine f).pair_inj e).2,u,t⟩
  rintro ⟨g,y,rfl,h,t⟩
  exact .inr ⟨n,_,g,y,rfl,(machine f).inc _,h,t⟩

theorem num_induction {P : Digits M w → Prop} (b : Basic (actual f) P)
    (h : P (machine f).zero) (k : ∀ i, P i → P ((machine f).succ i)) : ∀ n, P n := by
  refine f.induction (c := .bounded) ?_ h k
  have u : Seen (actual f) (Scope.one Subtype.val) (id : Digits M w → Digits M w) :=
    by
      constructor
      show Named (Scope.one Subtype.val) (id : Digits M w → Digits M w)
      apply Named.of_var f.ext
      exact Scope.only _
  exact ((b.any _).use u).atFact

theorem num_total : ∀ n, ∃ x, Num f n x := by
  refine num_induction f (P := fun n => ∃ x, Num f n x) ?_ ?_ ?_
  · apply Seen.lam
    intro X s π _ i hi
    exact ((num_basic f).any _ |>.use hi).existential
  · exact ⟨_,(num_zero f).mpr rfl⟩
  rintro i ⟨x,h⟩
  exact ⟨_,(num_next f).mpr ⟨(machine f).k₁ x,x,rfl,(machine f).kxy ..,h⟩⟩

theorem unique_seen {A : Type} {m : Machine A} {v : View m M w} {N : A → A → Prop}
    (p : Basic v N) : Basic v (fun n => ∀ b x, N n x → N b x → n = b) := by
  apply Seen.lam
  intro X s π t n r
  apply Seen.all
  apply Seen.all
  have l := (p.any _) |>.use r.down.down
  have k := (p.any _) |>.use (Seen.new s v).down
  exact (l.use (Seen.new _ _)).imp ((k.use (Seen.new _ _)).imp (r.down.down.eq (Seen.new s v).down))

theorem num_unique {b : Digits M w} (a : Num f n x) (d : Num f b x) : n = b := by
  suffices ∀ n b x, Num f n x → Num f b x → n = b from this n b x a d
  refine num_induction f (unique_seen (num_basic f)) ?_ ?_
  · intro p x h u
    obtain rfl := (num_zero f).mp h
    rcases f.cases p with rfl|⟨j,rfl⟩
    · rfl
    obtain ⟨g,y,e,_⟩ := (num_next f).mp u
    exact ((machine f).nonzero _ ((machine f).pair_inj e).1.symm).elim
  intro i ih p x h u
  obtain ⟨g,y,rfl,x',q⟩ := (num_next f).mp h
  rcases f.cases p with rfl|⟨j,rfl⟩
  · exact ((machine f).nonzero _ ((machine f).pair_inj ((num_zero f).mp u)).1).elim
  obtain ⟨l,z,e,t,v⟩ := (num_next f).mp u
  obtain rfl := ((machine f).pair_inj ((machine f).pair_inj e).2).1
  obtain rfl := Option.some.inj (x'.symm.trans t)
  exact congrArg (machine f).succ (ih _ _ q v)

end
end IIR.Counting

/-! Add a single universe code between levels. It relates valid codes of the preceding
level by extensional equality of their decodings. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable (m : Machine A) (T : Predicate A) (n : Nat)

def raise (z : A) :=
  T z ∨ z = badge m (tower m n) ∨
  ∃ x y, z = edge m (tower m n) x y ∧ TypeEq m T x y

theorem hasRaise (k : A) : Has m (raise m T n) k ↔ Has m T k ∨ k = tower m n := by
  simp [raise,Has,badge,edge,markEq]

theorem edgeRaise (k x y : A) :
    Q m (raise m T n) k x y ↔ Q m T k x y ∨ k = tower m n ∧ TypeEq m T x y := by
  simp [raise,Q,badge,edge,markEq,pairEq,and_assoc]

theorem auxRaise (k : A) : Aux m (raise m T n) k ↔ Aux m T k := by
  simp [raise,Aux,badge,edge,markEq]

variable {m T n} {r₀ : Rules A}

theorem Clean.raise (q : Clean m T) (n : Nat) : Clean m (Table.raise m T n) := by
  intro k x y h
  rw [edgeRaise] at h
  rw [hasRaise]
  exact h.imp (fun e => q e) And.left

theorem raiseStable (p : ¬ Has m T (tower m n)) : Stable m T (raise m T n) := by
  intro k h
  refine ⟨Or.inl h,?_⟩
  have t : k ≠ tower m n := by rintro rfl; exact p h
  funext x y
  simp [edgeRaise,t]

theorem raised (c : Clean m T) (p : ¬ Has m T (tower m n)) :
    Q m (raise m T n) (tower m n) = TypeEq m T := by
  funext x y
  rw [edgeRaise]
  exact propext ⟨fun h => h.elim (fun v => False.elim (p (c v))) And.right,
    fun h => Or.inr ⟨rfl,h⟩⟩

theorem raiseSound (c : Clean m T) (s : Sound m T) (p : ¬ Has m T (tower m n)) :
    Sound m (raise m T n) := by
  intro k h
  rcases (hasRaise ..).mp h with e|rfl
  · rw [← (raiseStable p e).2]
    exact s e
  rw [raised c p]
  exact typeEqPer ..

theorem Witness.raise (u : Witness m T r₀) (p : ¬ Has m T (tower m n)) :
    Witness m (Table.raise m T n) r₀ := by
  intro k e h
  rcases (hasRaise ..).mp h with o|o
  · obtain ⟨S,g,i,t⟩ := u k e o
    exact ⟨S,Stable.chain g (raiseStable p),i,(raiseStable p o).2.symm.trans t⟩
  exact False.elim (e ⟨_,o⟩)

theorem towerEq {n l : Nat} : tower m n = tower m l ↔ n = l := by
  simp [tower,markEq,labels]

end Table

end IIR

/-! When a numerical predicate has a bounded definition in the given domain,
separation in that domain yields its whole table. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

theorem Basic.raise {T : Predicate A} (h : Basic v T) (n : Nat) :
    Basic v (Table.raise m T n) := by
  unfold Basic
  apply Seen.lam
  intro X s π _ i a
  have t := h.any s
  unfold Table.raise Table.badge edge mark
  repeat' first | apply Seen.types | arithmetic_fact

theorem Basic.union {T S : Predicate A} (p : Basic v T) (q : Basic v S) :
    Basic v (Table.join T S) := Seen.unite p q

theorem Basic.empty (v : View m M w) : Basic v (Table.Empty (A := A)) := by
  unfold Basic
  apply Seen.lam
  intro X s π _ i a
  exact Seen.truth v False

theorem Basic.store {T : Predicate A} (h : Basic v T) :
    ∃ b, Seven.Graph.sub M.mem b w ∧ ∀ x, M.mem (v.code x).val b ↔ T x := by
  have e : Seen v (Scope.one (Subtype.val : Digits M w → D)) v.read :=
    reader v (i := id) (Named.of_var v.frame.ext (Scope.only _))
  obtain ⟨b,l,p⟩ := Express.sep ((h.any _).use e).atFact v.frame.kp
  refine ⟨b,l,fun x => ?_⟩
  simpa only [v.back] using p (v.code x)

theorem Basic.load {T : Predicate A} (v : View m M w) (b : D)
    (p : ∀ x, M.mem (v.code x).val b ↔ T x) : Basic v T := by
  rw [← show (fun x => M.mem (v.code x).val b) = T from funext fun x => propext (p x)]
  exact Seen.table (s := Scope.fixed D) (R := fun _ => Epoch.Lookup (w := w) M b) v
    (Epoch.E.fixed b)

end
end Arithmetic

end IIR

/-! Apply collection only to universal tests already shown to be visible. For finite
conjunctions and positive entries, use the stages of occurrence to obtain a common
bound. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r : Run M w m} {P Q₀ : Predicate (Digits M w) → Prop}
variable {H : Digits M w → Predicate (Digits M w) → Prop}

structure Compact (r : Run M w m) (a : D) (P : Predicate (Digits M w) → Prop) : Prop where
  up : ∀ {i j}, M.mem j a → M.mem i j → P (r.state i) → P (r.state j)
  early : P (r.state a) → ∃ i, M.mem i a ∧ P (r.state i)

namespace Limit
variable (l : Limit r a)
include l

theorem fact (k : Digits M w) : Compact r a (fun S => S k) where
  up j i := r.later (l.ordinal.lower j) i
  early h := by
    rcases (r.row l.ordinal _).mp h with v|⟨i,j,p⟩
    · obtain ⟨i,j⟩ := l.some
      exact ⟨i,j,Or.inl v⟩
    obtain ⟨b,g,t⟩ := l.rise j
    exact ⟨b,g,(r.row (l.ordinal.lower g) _).mpr (Or.inr ⟨i,t,p⟩)⟩

theorem badge (k : Digits M w) : Compact r a (fun S => Has m S k) := l.fact _

theorem const (p : Prop) : Compact r a (fun _ => p) where
  up _ _ h := h
  early h := by obtain ⟨i,o⟩ := l.some; exact ⟨i,o,h⟩

theorem and (p : Compact r a P) (q : Compact r a Q₀) :
    Compact r a (fun S => P S ∧ Q₀ S) where
  up j i o := ⟨p.up j i o.1,q.up j i o.2⟩
  early h := by
    obtain ⟨i,k,x⟩ := p.early h.1
    obtain ⟨j,y,z⟩ := q.early h.2
    rcases Origin.compare r.frame.kp r.frame.ext _ _ (l.ordinal.lower k) (l.ordinal.lower y)
        with s|rfl|s
    · exact ⟨j,y,p.up y s x,z⟩
    · exact ⟨i,k,x,z⟩
    exact ⟨i,k,x,q.up k s z⟩

theorem all (f : Algorithm m H) (p : ∀ x, Compact r a (H x)) :
    Compact r a (fun S => ∀ x, H x S) where
  up j i v x := (p x).up j i (v x)
  early h := by
    obtain ⟨j,q,u⟩ := l.collect f (fun x => (p x).early (h x))
    refine ⟨j,q,fun x => ?_⟩
    obtain ⟨i,t,v⟩ := u x
    exact (p x).up q t v

end Limit

theorem Compact.ex {K : Type} {G : K → Predicate (Digits M w) → Prop}
    (p : ∀ x, Compact r a (G x)) : Compact r a (fun S => ∃ x, G x S) where
  up j i := by
    rintro ⟨x,f⟩
    exact ⟨x,(p x).up j i f⟩
  early := by
    rintro ⟨x,h⟩
    obtain ⟨i,t,f⟩ := (p x).early h
    exact ⟨i,t,x,f⟩

end
end Table

end IIR

/-! Apply negation or universal quantification to a domain relation after its code has
been issued. Earlier premises lacking a domain code do not use negation. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r : Run M w m} {P Q₀ : Predicate (Digits M w) → Prop}
variable {H : Digits M w → Predicate (Digits M w) → Prop}

namespace Limit
variable (l : Limit r a)
include l

theorem guard (k x y : Digits M w) (p : Compact r a P) :
    Compact r a (fun S => Has m S k ∧ (Q m S k x y → P S)) where
  up j i h := by
    obtain ⟨b,t⟩ := r.keep (l.ordinal.lower j) i h.1
    exact ⟨b,fun v => p.up j i (h.2 (t.symm ▸ v))⟩
  early h := by
    by_cases t : Q m (r.state a) k x y
    · obtain ⟨i,g,u,v⟩ := (l.and (l.badge k) p).early ⟨h.1,h.2 t⟩
      exact ⟨i,g,u,fun _ => v⟩
    obtain ⟨i,g,u⟩ := (l.badge k).early h.1
    exact ⟨i,g,u,fun v => False.elim (t ((r.keep l.ordinal g u).2 ▸ v))⟩

theorem types (x y : Digits M w) : Compact r a (fun S => TypeEq m S x y) where
  up j i h := Stable.eq (r.keep (l.ordinal.lower j) i) h
  early h := by
    obtain ⟨i,g,u,v⟩ := (l.and (l.badge x) (l.badge y)).early ⟨h.1,h.2.1⟩
    refine ⟨i,g,u,v,?_⟩
    rw [(r.keep l.ordinal g u).2,(r.keep l.ordinal g v).2,h.2.2]

theorem positive (k x y : Digits M w) :
    Compact r a (fun S => Has m S k ∧ Q m S k x y) :=
  l.and (l.badge k) (l.fact _)

theorem familyPoint (k g f x y : Digits M w) :
    Compact r a (fun S => Has m S k ∧ (Q m S k x y →
      ∃ u v, m.ap g x = Option.some u ∧ m.ap f y = Option.some v ∧ TypeEq m S u v)) := by
  apply l.guard
  apply Compact.ex
  intro u
  apply Compact.ex
  intro v
  exact l.and (l.const _) (l.and (l.const _) (l.types _ _))

end Limit
end
end Table

end IIR

/-! Every dependent family valid in the union table was already valid at some stage in
the domain. Both applications of collection over numbers use fixed bounded formulas. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r : Run M w m} {P Q₀ : Predicate (Digits M w) → Prop}
variable {H : Digits M w → Predicate (Digits M w) → Prop}

open Arithmetic
namespace Limit
variable (l : Limit r a)
include l

theorem pairs {p : Digits M w → Digits M w → Predicate (Digits M w) → Prop}
    (f : ∀ {D' : Type} {M' : Model D'} {w' : D'} (v : View m M' w')
      {X : Type} {s : Scope D' X} {x y : X → Digits M w} {T : X → Predicate (Digits M w)},
      Seen v s x → Seen v s y → Seen v s T →
      Seen v s (fun z => p (x z) (y z) (T z)))
    (q : ∀ x y, Compact r a (p x y)) : Compact r a (fun S => ∀ x y, p x y S) := by
  apply l.all
  · intro D' M' w' v X s T i b h
    apply Seen.all
    exact f v b.down (Seen.new _ _) h.down
  intro x
  apply l.all
  · intro D' M' w' v X s T i b h
    exact f v (Seen.fixed _ _) b h
  exact q _

theorem ready (k b : Digits M w) : Compact r a (fun S => Ready m S k b) where
  up j i h := Stable.ready (r.keep (l.ordinal.lower j) i) h
  early h := by
    have v : Compact r a (fun S => ∀ x y, Has m S k ∧ (Q m S k x y →
        ∃ u v, m.ap b x = Option.some u ∧ m.ap b y = Option.some v ∧ TypeEq m S u v)) := by
      apply l.pairs _ (l.familyPoint k b b)
      intro D' M' w' g X s x y T e f t
      repeat' first | apply Seen.types | apply Seen.badge | apply Seen.rel | arithmetic_fact
    obtain ⟨i,u,p⟩ := v.early (fun x y => ⟨h.1.1,h.2 x y⟩)
    have c := (p k k).1
    exact ⟨i,u,⟨c,r.soundAt (l.ordinal.lower u) c⟩,fun x y => (p x y).2⟩

end Limit

end
end Table

end IIR
