module

public import IIR.Upper.Carriers

@[expose] public section

set_option autoImplicit false

/-! The joint operator generating signatures and carriers remains boundedly definable,
including in models with nonstandard natural numbers. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

open Realize
variable {p : X → Key A} {k f g o : X → A}

set_option maxHeartbeats 600000 in
theorem localPayloads (v : View m M w) : Local v (payloads m) where
  valid := by
    intro X s T k q t
    simp only [payloads,Key.type,family,Table.mark,Key.code]
    repeat' first | apply Seen.sealed | apply Seen.eq | key_fact | apply Seen.key
  rel := by
    intro X s T k x y q t u b
    simp only [payloads,Key.type,family,Table.mark,Key.code]
    repeat' first | apply Seen.eq | key_fact | apply Seen.key
  more := by
    intro X s T k q t
    simp only [payloads,Key.node,Key.tail,Key.payload,Table.mark,Key.code]
    repeat' first | apply Seen.nodeStep | apply Seen.reachStep | apply Seen.payStep |
      apply Seen.eq | key_fact | apply Seen.key

theorem finite (m : Machine A) : FiniteRules m (rules m) :=
  extend (fun v => localPayloads v)

end
end Arithmetic

end IIR

/-! The three positive carrier conclusions persist as the table grows. The premise
covering all branches tests only registered domains. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {B : A → Relation A}

theorem Many.map (h : Many m T R a j f g) (e : Q m T a = Q m S a)
    (k : ∀ i x y, R i x y → B i x y) : Many m S B a j f g := by
  intro x y r
  rw [← e] at r
  obtain ⟨i,u,v,w,p,q,z⟩ := h _ _ r
  exact ⟨i,u,v,w,p,q,k i _ _ z⟩

theorem Extends.field (h : Extends m T S) (l : Field m T p s x y t) :
    Field m S p s x y t := by
  rcases l with ⟨a,b,rfl,e,r,k⟩|⟨a,j,b,rfl,e,r,k⟩
  · exact .inl ⟨a,b,rfl,h.grows e,h.grows r,k⟩
  exact .inr ⟨a,j,b,rfl,h.grows e,r.map (h.stable e).2 (fun _ _ _ => h.grows),k⟩

theorem Extends.reachStep (h : Extends m T S) (l : ReachStep m T p t) :
    ReachStep m S p t := by
  rcases l with r|⟨s,x,y,k,u⟩
  · exact .inl r
  exact .inr ⟨s,x,y,h.grows k,h.field u⟩

theorem Extends.payStep (h : Extends m T S) (l : PayStep m T p s z x y) :
    PayStep m S p s z x y := by
  rcases l with ⟨i,o,rfl,g,e⟩|⟨f,g,v,w,t,rfl,rfl,u,k⟩
  · exact .inl ⟨i,o,rfl,h.grows g,e⟩
  exact .inr ⟨f,g,v,w,t,rfl,rfl,h.field u,h.grows k⟩

theorem Extends.nodeStep (h : Extends m T S) (l : NodeStep m T p z x y) :
    NodeStep m S p z x y := by
  rcases l with r|q|⟨i,u,v⟩|⟨i,u,v⟩
  · exact .inl (h.grows r)
  · exact .inr (.inl (h.grows q))
  · exact .inr (.inr (.inl ⟨i,h.grows u,h.grows v⟩))
  exact .inr (.inr (.inr ⟨i,h.grows u,h.grows v⟩))

end Table

end IIR

/-! All node pairs required by the recursive branches are already registered at one
common earlier stage. Comparisons range only over registered domains. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r : Run M w m} {P Q₀ : Predicate (Digits M w) → Prop}
variable {H : Digits M w → Predicate (Digits M w) → Prop}

open Arithmetic
variable {p : Key (Digits M w)}
namespace Limit
variable (l : Limit r a)
include l

theorem children (p : Key (Digits M w)) (d j f g : Digits M w) :
    Compact r a (fun T => Has m T d ∧ Many m T (Node m T p) d j f g) := by
  have h : Compact r a (fun T => ∀ x y, Has m T d ∧ (Q m T d x y →
      ∃ i, m.ap j x = Option.some i ∧ LiftRel (Node m T p i) (m.ap f x) (m.ap g y))) := by
    apply l.pairs
    · intro _ _ _ v X s x y R u w q
      unfold LiftRel
      repeat' first | apply Seen.act | key_fact
    intro x y
    apply l.guard
    apply Compact.ex
    intro i
    apply l.and (l.const _)
    apply Compact.ex
    intro u
    apply Compact.ex
    intro v
    exact l.and (l.const _) (l.and (l.const _) (l.fact _))
  refine ⟨?_,?_⟩
  · intro i j b e v
    have t := h.up b e (fun x y => ⟨v.1,v.2 x y⟩)
    exact ⟨(t d d).1,fun x y => (t x y).2⟩
  intro v
  obtain ⟨i,u,t⟩ := h.early (fun x y => ⟨v.1,v.2 x y⟩)
  exact ⟨i,u,(t d d).1,fun x y => (t x y).2⟩

end Limit

theorem Compact.or (k : Compact r a P) (h : Compact r a Q₀) :
    Compact r a (fun T => P T ∨ Q₀ T) where
  up e t g := g.imp (k.up e t) (h.up e t)
  early g := by
    rcases g with b|b
    · obtain ⟨i,t,z⟩ := k.early b
      exact ⟨i,t,.inl z⟩
    obtain ⟨i,t,z⟩ := h.early b
    exact ⟨i,t,.inr z⟩

namespace Limit
variable (l : Limit r a)
include l

theorem field (p : Key (Digits M w)) (s x y u : Digits M w) :
    Compact r a (fun T => Field m T p s x y u) where
  up j i h := (r.extendsAt (l.ordinal.lower j) i).field h
  early h := by
    rcases h with ⟨k,b,rfl,o,e,g⟩|⟨k,j,b,rfl,o,e,g⟩
    · obtain ⟨i,t,v,d⟩ := (l.positive k x y).early ⟨o,e⟩
      exact ⟨i,t,.inl ⟨k,b,rfl,v,d,g⟩⟩
    obtain ⟨i,t,v,d⟩ := (l.children p k j x y).early ⟨o,e⟩
    exact ⟨i,t,.inr ⟨k,j,b,rfl,v,d,g⟩⟩

end Limit
end
end Table

end IIR

/-! Every limit table is closed under the three carrier rules without a prior typing
assumption on the root signature. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r : Run M w m} {P Q₀ : Predicate (Digits M w) → Prop}
variable {H : Digits M w → Predicate (Digits M w) → Prop}

open Arithmetic
variable {p : Key (Digits M w)}
namespace Limit
variable (l : Limit r a)
include l

theorem steps (p : Key (Digits M w)) (s z x y : Digits M w) :
    Compact r a (fun T => ReachStep m T p s) ∧
    Compact r a (fun T => PayStep m T p s z x y) ∧
    Compact r a (fun T => NodeStep m T p z x y) := by
  refine ⟨?_,?_,?_⟩
  · unfold ReachStep
    repeat' first | apply l.const | apply l.field | apply Compact.or | apply Compact.ex | (intro w) |
      apply l.and | apply l.fact
  · unfold PayStep
    repeat' first | apply l.const | apply l.field | apply Compact.or | apply Compact.ex | (intro w) |
      apply l.and | apply l.fact
  · unfold NodeStep
    repeat' first | apply l.const | apply l.field | apply Compact.or | apply Compact.ex | (intro w) |
      apply l.and | apply l.fact

theorem full (h : r.rules = base m (rules m)) (p : Key (Digits M w)) :
    Full m (r.state a) p := by
  have grant {z} (q : ∃ i, M.mem i a ∧ (rules m).more (r.state i) z) :
      Aux m (r.state a) z := by
    rw [r.extra l.ordinal,h]
    exact Or.inr q
  refine ⟨?_,?_,?_⟩
  · intro s t
    obtain ⟨i,b,c⟩ := (l.steps p s s s s).1.early t
    exact grant ⟨_,b,reachStep.mpr c⟩
  · intro s z x y q
    obtain ⟨i,b,c⟩ := (l.steps p s z x y).2.1.early q
    exact grant ⟨_,b,payStep.mpr c⟩
  intro z x y q
  obtain ⟨i,b,c⟩ := (l.steps p z z x y).2.2.early q
  exact grant ⟨_,b,nodeStep.mpr c⟩

end Limit

end
end Table

end IIR

/-! One induction can assert properties of reached prefixes, successful payloads and
root nodes together. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p q : Key A} {s t : A} {R : A → Relation A}

structure Motive (A : Type) where
  visit : Predicate A
  payload : A → A → Relation A
  atNode : A → Relation A

variable (m p T) (B : Motive A)

def Covers :=
  (∀ t, Reached m T p t → B.visit t) ∧
  (∀ t z x y, Pay m T p t z x y → B.payload t z x y) ∧
  (∀ z x y, Node m T p z x y → B.atNode z x y)

def Needed :=
  (∀ t, ReachStep m T p t → B.visit t) ∧
  (∀ t z x y, PayStep m T p t z x y → B.payload t z x y) ∧
  (∀ z x y, NodeStep m T p z x y → B.atNode z x y)

def accepts (v : A) :=
  (∀ t, v = mark m 1 (p.tail m t) → B.visit t) ∧
  (∀ t z x y, v = mark m 1 (p.payload m t z x y) → B.payload t z x y) ∧
  (∀ z x y, v = mark m 1 (p.node m z x y) → B.atNode z x y)

variable {m p T B}

theorem tracks :
    validOn m (accepts m p B) T ↔ Covers m T p B := by
  constructor
  · intro h
    exact ⟨fun t r => (h _ r).1 t rfl,
      fun t z x y r => (h _ r).2.1 t z x y rfl,
      fun z x y r => (h _ r).2.2 z x y rfl⟩
  intro h k e
  refine ⟨?_,?_,?_⟩
  · rintro t rfl
    exact h.1 _ e
  · rintro t z x y rfl
    exact h.2.1 _ _ _ _ e
  rintro z x y rfl
  exact h.2.2 _ _ _ e

theorem progress (h : ∀ S, Extends m S T → Covers m S p B → Needed m S p B) :
    StepOn m (rules m) (accepts m p B) T := by
  intro S d _ _ k v g
  have e := h S d (tracks.mp k)
  refine ⟨?_,?_,?_⟩
  · rintro t rfl
    exact e.1 t (reachStep.mp g)
  · rintro t z x y rfl
    exact e.2.1 t z x y (payStep.mp g)
  rintro z x y rfl
  exact e.2.2 z x y (nodeStep.mp g)

end Table

end IIR

/-! Separate definability of the three conclusions in the ambient domain suffices to
combine them into one motive on registration addresses. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

open Realize
variable {p : X → Key A} {k f g o : X → A}

def MotiveOK (v : View m M w) (B : Motive A) :=
  Basic v B.visit ∧ Basic v B.payload ∧ Basic v B.atNode

theorem MotiveOK.shape {B : Motive A} (h : MotiveOK v B) (p : Key A) :
    Basic v (accepts m p B) := by
  apply Seen.lam
  intro X s π _ a z
  have r := h.1.any s
  have b := h.2.1.any s
  have e := h.2.2.any s
  unfold accepts Key.node Key.tail Key.payload Table.mark
  repeat' first | arithmetic_fact | apply Seen.use

end
end Arithmetic

end IIR

/-! Induct jointly on the three kinds of carrier addresses. All premises of each new
entry hold in a single earlier table. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic Numeric
variable {T S H : Predicate (Digits M w)} {n : Nat} {p q : Key (Digits M w)}
variable {f : Frame M w} {B : Motive (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)

include s

theorem jointly (b : MotiveOK (actual f) B)
    (h : ∀ S, Extends (machine f) S T → Covers (machine f) S p B → Needed (machine f) S p B) :
    Covers (machine f) T p B :=
  tracks.mp (s.induct (b.shape p) (progress h))

theorem closedCarrier (p : Key (Digits M w)) : Full (machine f) T p := by
  obtain ⟨_,_,g,_,l,rfl⟩ := s.last
  exact l.full g p

omit s in
theorem makeLayers (f : Frame M w) (l : Heights.Nested M n d) :
    ∃ T, Series (machine f) (rules (machine f)) n T := by
  obtain ⟨T,v,_⟩ := assemble f (Arithmetic.finite _) l
  exact ⟨_,v⟩

end
end Table

end IIR
