module

public import IIR.Upper.PrimitiveRecursion

@[expose] public section

set_option autoImplicit false

/-! Several kinds of conclusions share one induction hypothesis. A may be an external
index type. It suffices to express in the model that all interpretations hold at each
registered address, without an internal code for every element of A. -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {A N : Type} {F : Operator (Digits M w)} {a : D}
variable (f : Frame M w)

def Checks {D : Type} (M : Model D) (w : D) (Q : (Digits M w → Prop) → Prop) :=
  ∀ {X : Type} {s : Scope D X} {R : X → Digits M w → Prop},
    E s R → Express M .unbounded s (fun x => Q (R x))

def Rows (key : A → N) (P : A → Prop) (R : N → Prop) :=
  ∀ x, R (key x) → P x

variable {Q : (Digits M w → Prop) → Prop}
variable {key : A → Digits M w} {P : A → Prop}
include f

theorem Bounded.byAddress (v : Bounded M w F) (c : Checks M w Q)
    (e : Origin.Ordinal M a)
    (build : ∀ R, Rows key P R → Q R)
    (step : ∀ i, M.mem i a → Q (U M F i) →
      ∀ x, First M F (key x) i → P x) : Q (U M F a) := by
  let V (j : D) R := (M.mem j a ∨ j = a) → Q R
  have main : ∀ i, Origin.Ordinal M i → V i (U M F i) := by
    apply v.induction f V
    · intro X s i R m r
      unfold V
      apply Express.imp _ (c r)
      exact (Express.mem m (Scope.const _ _)).or (Express.eq f.ext m (Scope.const _ _))
    · intro i d ih t
      apply build
      intro x n
      obtain ⟨j,m,r⟩ := v.first f d n
      have b : M.mem j a := t.elim (fun z => e.1 _ z _ m) (fun z => z ▸ m)
      exact step j b (ih j m (.inl b)) x r
  exact main a e (.inr rfl)

theorem Bounded.byRows (v : Bounded M w F) (c : Checks M w (Rows key P))
    (e : Origin.Ordinal M a)
    (step : ∀ i, M.mem i a → Rows key P (U M F i) →
      ∀ x, First M F (key x) i → P x) : Rows key P (U M F a) :=
  v.byAddress f (Q := Rows key P) c e (fun _ => id) step

end
end IIR.Epoch

/-! The result at any level has a bounded definition in the ambient model without
assuming its ordinals are externally well-founded. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

open Arithmetic Numeric
variable {f : Frame M w}
variable {P : Predicate (Digits M w)}

theorem Run.basic {r : Run M w (machine f)}
    (q : Basic (actual f) r.seed) (e : Origin.Ordinal M a) :
    Basic (actual f) (r.state a) :=
  q.union (Seen.table (actual f)
    (Bounded.within f r.shown e (Scope.const _ a) (fun _ => Or.inr rfl)))

theorem Series.basic (s : Series (machine f) p n T) :
    Basic (actual f) T := by
  induction s with
  | first _ l e =>
    apply Run.basic _ l.ordinal
    rw [e]
    exact Basic.empty _
  | next _ _ l e h =>
    apply Run.basic _ l.ordinal
    rw [e]
    exact h.raise _

def validOn {A : Type} (m : Machine A) (P T : Predicate A) :=
  ∀ z, Aux m T z → P z

theorem visibleOn {A B X : Type} {N : Model B} {b : B} {m : Machine A}
    {v : View m N b} {s : Scope B X} {R P : X → Predicate A}
    (t : Seen v s R) (u : Seen v s P) :
    Seen v s (fun x => validOn m (P x) (R x)) := by
  apply Seen.all
  exact (t.down.use ((Seen.fixed v (label m 2)).pair (Seen.new _ _))).imp
    (u.down.use (Seen.new _ _))

theorem visibleAux (f : Frame M w) (u : Basic (actual f) P) :
    Epoch.Checks M w (validOn (machine f) P) := by
  intro X s R q
  have t : Seen (actual f) s R := Seen.table _ q
  have b := u.any s
  exact (visibleOn t b).atFact.pure

end
end Table

end IIR

/-! Induction on auxiliary addresses uses only motives expressible in the ambient
model. At each new entry the conclusion is available for every earlier one. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

open Arithmetic Numeric
variable {f : Frame M w}
variable {P : Predicate (Digits M w)}

def StepOn {A : Type} (m : Machine A) (p : Rules A) (P T : Predicate A) :=
  ∀ S, Extends m S T → Sound m S → Clean m S → validOn m P S →
    ∀ z, p.more S z → P z

theorem StepOn.restrict {A : Type} {m : Machine A} {p : Rules A} {T S P : Predicate A}
    (h : StepOn m p P T) (i : Extends m S T) : StepOn m p P S :=
  fun L b => h L (b.chain i)

theorem Run.derive (v : Epoch.Checks M w (validOn m P)) (g : r.rules = base m p)
    (e : Origin.Ordinal M a) (t : validOn m P r.seed)
    (h : StepOn m p P (r.state a)) : validOn m P (r.state a) := by
  have u : validOn m P (U M (step m r.rules r.seed) a) := by
    apply Bounded.byRows (key := mark m 2) (P := P) r.frame r.shown v e
    intro i j b z l
    have d : Extends m (r.state i) (r.state a) := ⟨r.keep e j,fun {_} q => r.later e j q⟩
    have c : validOn m P (r.state i) := fun k q => q.elim (t k) (b k)
    apply h _ d (r.soundAt l.ord) (r.cleanAt l.ord) c z
    have y : r.rules.more (r.state i) z := (auxNew ..).mp l.new
    rw [g] at y
    exact y
  exact fun z k => k.elim (t z) (u z)

theorem Series.derive (s : Series m p n T) (v : Epoch.Checks M w (validOn m P))
    (h : StepOn m p P T) : validOn m P T := by
  induction s with
  | first g l e =>
    refine Run.derive v g l.ordinal ?_ h
    rw [e]
    exact fun _ o => False.elim o
  | @next r a n S t g l e ih =>
    refine Run.derive v g l.ordinal ?_ h
    have b : Extends m S (r.state a) := by
      refine ⟨(extendsSeed e l t.checks).1,?_⟩
      intro z x
      apply Or.inl
      rw [e]
      exact Or.inl x
    rw [e]
    exact fun z q => ih (StepOn.restrict h b) _ ((auxRaise ..).mp q)

theorem Series.induct (s : Series (machine f) p n T) (v : Basic (actual f) P)
    (h : StepOn (machine f) p P T) : validOn (machine f) P T :=
  s.derive (visibleAux f v) h

end
end Table

end IIR

/-! A first-class signature environment consists of a universe code for small domains,
an index domain and an output family. Quantify only over registered domains. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

structure Params (A : Type) where
  small : A
  index : A
  output : A

variable (m T) (c : Params A)

def Usable (u : A) := Has m T u ∧ ∀ a b, Q m T u a b → TypeEq m T a b

def Based := Usable m T c.small ∧ Ready m T c.index c.output

def Params.code (c : Params A) (m : Machine A) := schema m c.small c.index c.output

def Params.entry (x y : A) := mark m 0 (m.pair (c.code m) (m.pair x y))
def Sig (x y : A) := Aux m T (c.entry m x y)

def Pairs (a j k : A) :=
  ∀ x y, Q m T a x y → LiftRel (Q m T c.index) (m.ap j x) (m.ap k y)

def Vals (a j : A) : Relation A := fun f g =>
  ∀ x y, Q m T a x y → ∃ i, m.ap j x = some i ∧
    LiftRel (Fiber m T c.output i) (m.ap f x) (m.ap g y)

def Ended (z o i u : A) := Q m T c.index z i ∧ Fiber m T c.output z o u

variable {m T c} {l : Params A}

end Table

end IIR

/-! Compare delayed programs pointwise in the supplied relation. Composition uses only
self-relatedness of the left input and uniqueness of the middle value. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

def Calls (m : Machine A) (R L : Relation A) (b d : A) :=
  ∀ x y, R x y → LiftRel L (m.ap b x) (m.ap d y)

theorem Calls.map {h : Relation A} (p : Calls m R L₀ f g)
    (q : ∀ u v, L₀ u v → h u v) : Calls m R h f g := by
  intro x y r
  obtain ⟨u,v,a,b,w⟩ := p _ _ r
  exact ⟨u,v,a,b,q _ _ w⟩

theorem Calls.flip (p : Calls m R L₀ f g) (e : Per R)
    (q : ∀ u v, L₀ u v → L₀ v u) : Calls m R L₀ g f := by
  intro x y r
  obtain ⟨u,v,a,b,w⟩ := p _ _ (e.rev r)
  exact ⟨v,u,b,a,q _ _ w⟩

theorem Calls.chain (p : Calls m R L₀ f g) (t : Calls m R L₀ g k)
    (e : Per R) (q : ∀ u v w, L₀ u v → L₀ v w → L₀ u w) : Calls m R L₀ f k := by
  intro x y r
  obtain ⟨u,v,a,b,w⟩ := p _ _ (e.left r)
  obtain ⟨v',z,b',g,o⟩ := t _ _ r
  obtain rfl := Option.some.inj (b.symm.trans b')
  exact ⟨u,z,a,g,q _ _ _ w o⟩

theorem callsPer (m : Machine A) (e : Per R) (q : Per L₀) : Per (Calls m R L₀) where
  rev p := Calls.flip p e (fun _ _ => q.rev)
  comp p t := Calls.chain p t e (fun _ _ _ => q.comp)

theorem Pairs.per (u : Based m T c) (p : Per (Q m T a)) :
    Per (Pairs m T c a) := callsPer m p u.2.1.2

theorem Vals.change (t : Based m T c) (h : TypeEq m T a b) (k : Pairs m T c a i j)
    (p : Per (Q m T a)) : Vals m T c a i = Vals m T c b j := by
  funext f g
  unfold Vals
  rw [← h.2.2]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  obtain ⟨u,v,e,l,w⟩ := k _ _ (p.left r)
  simp [e,l,t.2.2.fiber w]

theorem Vals.per (t : Based m T c) (s : Sound m T) (p : Per (Q m T a))
    (k : Pairs m T c a i i) : Per (Vals m T c a i) where
  rev h := by
    intro x y r
    obtain ⟨u,v,e,l,w⟩ := k _ _ r
    obtain ⟨v',b,j,d,i,g,z⟩ := h _ _ (p.rev r)
    obtain rfl := Option.some.inj (l.symm.trans b)
    rw [← t.2.2.fiber w] at z
    exact ⟨u,e,d,j,g,i,(t.2.per s (t.2.1.2.left w)).rev z⟩
  comp h l := by
    intro x y r
    obtain ⟨u,_,e,_,w⟩ := k _ _ (p.left r)
    obtain ⟨v,b,j,d,i,g,z⟩ := h _ _ (p.left r)
    obtain ⟨v',b',d',o,g',k',z'⟩ := l _ _ r
    obtain rfl := Option.some.inj (e.symm.trans b)
    obtain rfl := Option.some.inj (e.symm.trans b')
    obtain rfl := Option.some.inj (g.symm.trans g')
    exact ⟨_,e,j,o,i,k',(t.2.per s (t.2.1.2.left w)).comp z z'⟩

end Table

end IIR

/-! Unfold a signature by one step. Ordinary fields range over domain elements and
recursive fields over all valid output functions. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

variable (m T c) (R : Relation A)

def Roll (s t : A) :=
  (∃ z o z' o', s = stopAt m z o ∧ t = stopAt m z' o' ∧ Ended m T c z o z' o') ∨
  (∃ a b a' b', s = argAt m a b ∧ t = argAt m a' b' ∧
    Q m T c.small a a' ∧ Calls m (Q m T a) R b b') ∨
  (∃ a j b a' j' b', s = recAt m a j b ∧ t = recAt m a' j' b' ∧
    Q m T c.small a a' ∧ Pairs m T c a j j' ∧ Calls m (Vals m T c a j) R b b')

def SigStep (x y : A) := Based m T c ∧ Roll m T c (Sig m T c) x y

def Solid := Based m T c ∧ ∀ x y, Roll m T c (Sig m T c) x y → Sig m T c x y

variable {m T c R}

theorem Roll.map (e : Roll m T c R x y)
    (k : ∀ x y, R x y → L₀ x y) : Roll m T c L₀ x y := by
  rcases e with a|⟨a,b,u,v,rfl,rfl,t,p⟩|⟨a,j,b,u,l,v,rfl,rfl,t,p,q⟩
  · exact .inl a
  · exact .inr (.inl ⟨a,b,u,v,rfl,rfl,t,p.map k⟩)
  exact .inr (.inr ⟨a,j,b,u,l,v,rfl,rfl,t,p,q.map k⟩)

end Table

end IIR

/-! First transfer symmetry from each reached child signature to its parent. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

def Back (R : Relation A) : Relation A := fun x y => R x y ∧ R y x
def Follow (R : Relation A) : Relation A := fun x y => R x y ∧ ∀ z, R y z → R x z

theorem Ended.rev (s : Sound m T) (t : Based m T c) (e : Ended m T c x a y b) :
    Ended m T c y b x a :=
  ⟨t.2.1.2.rev e.1, (t.2.2.fiber e.1) ▸
    (show Fiber m T c.output x b a from by
      obtain ⟨u,g,q⟩ := e.2
      exact ⟨u,g,by
        obtain ⟨u',v,g',_,h⟩ := t.2.2 _ _ e.1
        obtain rfl := Option.some.inj (g.symm.trans g')
        exact (s h.1).rev q⟩)⟩

theorem Roll.rev (s : Sound m T) (t : Based m T c)
    (e : Roll m T c (Back R) x y) : Roll m T c R y x := by
  have h := s t.1.1
  rcases e with ⟨a,b,u,v,rfl,rfl,p⟩|⟨a,b,u,v,rfl,rfl,q,p⟩|⟨a,j,b,u,l,v,rfl,rfl,q,p,o⟩
  · exact .inl ⟨u,v,a,b,rfl,rfl,Ended.rev s t p⟩
  · have k := t.1.2 _ _ q
    refine .inr (.inl ⟨u,v,a,b,rfl,rfl,h.rev q,?_⟩)
    rw [← k.2.2]
    intro x y i
    obtain ⟨z,w,g,r,l⟩ := p _ _ ((s k.1).rev i)
    exact ⟨w,z,r,g,l.2⟩
  have k := t.1.2 _ _ q
  have i := s k.1
  have d := Pairs.per t i
  refine .inr (.inr ⟨u,l,v,a,j,b,rfl,rfl,h.rev q,?_,?_⟩)
  · unfold Pairs
    rw [← k.2.2]
    exact d.rev p
  rw [← Vals.change t k p i]
  intro x y r
  obtain ⟨z,w,g,l,h⟩ := o _ _ ((Vals.per t s i (d.left p)).rev r)
  exact ⟨w,z,l,g,h.2⟩

end Table

end IIR
