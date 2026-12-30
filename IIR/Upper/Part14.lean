import IIR.Upper.Part13

set_option autoImplicit false

section
/-! 完整签名与载体共同生成的算子保有界性，允许模型中有非标准内数。 -/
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

end

section
/-! 载体的三类正结论随表增长。全分枝的前件只看已登记域。 -/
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

end

section
/-! 全体递归分枝所需的节点对在某个同一早阶段已经登记。比较只在已登记域上进行。 -/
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

end

section
/-! 任何极限表对载体的三条规则都已封闭。无需预先假设根签名有型。 -/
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

end

section
/-! 同一归纳可同时陈述已达前缀、成功载荷及根节点的性质。 -/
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

end

section
/-! 三类结论分别能在母域表达，即可合成一个关于登记地址的动机。 -/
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

end

section
/-! 载体三类地址直接作联合归纳；每个新位的全部前件均在一份先行表中。 -/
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

end

section
/-! 早表只要已经为所有实际可达的字段提供域码，就能接住大表后来增加的每个节点。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p q : Key A} {s t : A} {R : A → Relation A}

def Save (m : Machine A) (S : Predicate A) (p : Key A) : Motive A :=
  ⟨Reached m S p, fun t z x y => Reached m S p t → Pay m S p t z x y, Node m S p⟩

theorem Sealed.weaken (q : Sealed m S p) (b : Extends m H T)
    (e : Extends m S T) (k : Covers m H p (Save m S p))
    (r : Reached m S p s) (g : Field m H p s x y t) : Field m S p s x y t := by
  rcases g with ⟨a,l,rfl,h,o,u⟩|⟨a,j,l,rfl,h,z,u⟩
  · have v := q.1.2 _ a r (.inl ⟨l,rfl⟩)
    have i := (b.stable h).2.trans (e.stable v).2.symm
    exact .inl ⟨a,l,rfl,v,i ▸ o,u⟩
  have v := q.1.2 _ a r (.inr ⟨j,l,rfl⟩)
  have i := (b.stable h).2.trans (e.stable v).2.symm
  exact .inr ⟨a,j,l,rfl,v,z.map i k.2.2,u⟩

theorem Sealed.lift (q : Sealed m S p) (b : Extends m H T)
    (e : Extends m S T) (k : Covers m H p (Save m S p)) :
    Needed m H p (Save m S p) := by
  have old {x y} (z : Q m H p.index x y) : Q m S p.index x y := by
    rw [(e.stable q.1.1).2]
    exact b.grows z
  refine ⟨?_,?_,?_⟩
  · rintro t (rfl|⟨s,x,y,r,g⟩)
    · exact q.2.1 _ (.inl rfl)
    have l := k.1 s r
    exact q.2.1 _ (.inr ⟨s,x,y,l,q.weaken b e k l g⟩)
  · intro s z x y h
    change Reached m S p s → Pay m S p s z x y
    intro r
    apply q.2.2.1
    rcases h with ⟨i,o,rfl,l,d⟩|⟨f,g,v,w,t,rfl,rfl,u,d⟩
    · exact .inl ⟨i,o,rfl,old l,d⟩
    have field := q.weaken b e k r u
    have t' := q.2.1 _ (.inr ⟨s,f,g,r,field⟩)
    exact .inr ⟨f,g,v,w,t,rfl,rfl,field,k.2.1 _ _ _ _ d t'⟩
  · intro z x y h
    apply q.2.2.2
    rcases h with u|u|⟨i,o,w⟩|⟨i,o,w⟩
    · exact .inl (k.2.1 _ _ _ _ u (q.2.1 _ (.inl rfl)))
    · exact .inr (.inl (k.2.2 _ _ _ u))
    · exact .inr (.inr (.inl ⟨i,k.2.2 _ _ _ o,k.2.2 _ _ _ w⟩))
    exact .inr (.inr (.inr ⟨i,old o,k.2.2 _ _ _ w⟩))

end Table

end IIR

end

section
/-! 退回早表的联合归纳只需把早表当作母域中的一个参数。 -/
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

theorem seen1 {F : A → Prop}
    (h : ∀ {X : Type} {s : Scope D X} {a : X → A},
      Seen v s a → 
      Seen v s (fun t => F (a t))) : Basic v F := by
  apply Seen.lam
  intro Xa sa πa ka a a'
  exact h a'

theorem seen2 {F : A → A → Prop}
    (h : ∀ {X : Type} {s : Scope D X} {a b : X → A},
      Seen v s a → Seen v s b → 
      Seen v s (fun t => F (a t) (b t))) : Basic v F := by
  apply Seen.lam
  intro Xa sa πa ka a a'
  apply Seen.lam
  intro Xb sb πb kb b b'
  exact h (a'.map kb) b'

theorem seen3 {F : A → A → A → Prop}
    (h : ∀ {X : Type} {s : Scope D X} {a b c : X → A},
      Seen v s a → Seen v s b → Seen v s c → 
      Seen v s (fun t => F (a t) (b t) (c t))) : Basic v F := by
  apply Seen.lam
  intro Xa sa πa ka a a'
  apply Seen.lam
  intro Xb sb πb kb b b'
  apply Seen.lam
  intro Xc sc πc kc c c'
  exact h ((a'.map kb).map kc) (b'.map kc) c'

theorem seen4 {F : A → A → A → A → Prop}
    (h : ∀ {X : Type} {s : Scope D X} {a b c d : X → A},
      Seen v s a → Seen v s b → Seen v s c → Seen v s d → 
      Seen v s (fun t => F (a t) (b t) (c t) (d t))) : Basic v F := by
  apply Seen.lam
  intro Xa sa πa ka a a'
  apply Seen.lam
  intro Xb sb πb kb b b'
  apply Seen.lam
  intro Xc sc πc kc c c'
  apply Seen.lam
  intro Xd sd πd kd d d'
  exact h (((a'.map kb).map kc).map kd) ((b'.map kc).map kd) (c'.map kd) d'

theorem Basic.saving {T : Predicate A} (q : Basic v T) (p : Key A) :
    MotiveOK v (Save m T p) := by
  unfold MotiveOK Save
  refine ⟨?_,?_,?_⟩
  · apply seen1
    intro X s a h
    exact (q.any _).reached (.address ..) h
  · apply seen4
    intro X s a b c d h i j k
    repeat' first | apply q.any | key_fact
  apply seen3
  intro X s a b c h i j
  repeat' first | apply q.any | key_fact

end
end Arithmetic

end IIR

end

section
/-! 任何已发载体码都解作最后一张表中的节点关系。对根签名预先不给有型假设。 -/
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

theorem saveNode (e : Extends (machine f) S T) (v : Basic (actual f) S)
    (k : Sealed (machine f) S p) (z : Digits M w) :
    Node (machine f) S p z = Node (machine f) T p z := by
  have l := jointly s (p := p) (v.saving p) (fun _ b h => k.lift b e h)
  funext x y
  exact propext ⟨e.grows,l.2.2 z x y⟩

theorem readCarrier (h : Has (machine f) T (p.type (machine f) z)) :
    Q (machine f) T (p.type (machine f) z) = Node (machine f) T p z := by
  obtain ⟨U,v,e,d,q⟩ := s.retained (k := p.type (machine f) z) (Or.inr ⟨_,rfl⟩) h
  rw [keyValid] at d
  rw [keyRelation] at q
  exact q.trans (saveNode s e v d z)

end
end Table

end IIR

end

section
/-! 将某一阶段的所有已达字段和下一阶段的全体域码写成一个两表判据。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p q : Key A} {s t : A} {R : A → Relation A}

def Supplies (m : Machine A) (p : Key A) (T S : Predicate A) :=
  Has m S p.index ∧ ∀ s a, Reached m T p s → Request m s a → Has m S a

open Arithmetic

theorem requestable (m : Machine A) (p : Key A) : Condition₂ m (Supplies m p) := by
  intro _ _ _ v X s R S a b
  unfold Supplies
  repeat' first | apply Seen.ask | key_fact

def answer (m : Machine A) (p : Key A) (d a : A) (T : Predicate A) :=
  T d ∧ Has m T p.index ∧ ∀ s, Reached m T p s → Request m s a → Has m T a

theorem answerable (m : Machine A) (p : Key A) (d : A) : Algorithm m (answer m p d) := by
  intro _ _ _ v X s R i b h
  unfold answer
  repeat' first | apply Seen.ask | key_fact

end Table

end IIR

end

section
/-! 若某阶段尚未收齐，选一枚后出现的数字，要求每份答复都已见该数字。这样不用把序数参数编码成自然数。 -/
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

theorem answerAt (e : Sufficient m (r.state a) p)
    (k : r.state a z) (d : Digits M w) :
    ∃ j, M.mem j a ∧ answer m p z d (r.state j) := by
  by_cases v : Has m (r.state a) d
  · obtain ⟨j,h,b,u,w⟩ := (l.and (l.fact z)
      (l.and (l.badge p.index) (l.badge d))).early ⟨k,e.1,v⟩
    exact ⟨j,h,b,u,fun _ _ _ => w⟩
  obtain ⟨j,h,b,u⟩ := (l.and (l.fact z) (l.badge p.index)).early ⟨k,e.1⟩
  exact ⟨j,h,b,u,fun s t q => False.elim (v (e.2 s d (r.later l.ordinal h t) q))⟩

theorem allRequests (e : Sufficient m (r.state a) p) : Pass r a (Supplies m p) := by
  intro i u
  by_cases full : ∀ z, r.state a z → r.state i z
  · exact ⟨i,u,full _ e.1,fun t d h q => full _ (e.2 _ _ (r.later l.ordinal u h) q)⟩
  obtain ⟨d,v⟩ := Classical.not_forall.mp full
  have y := Classical.not_imp.mp v
  obtain ⟨j,g,h⟩ := l.collect (answerable m p d) (l.answerAt e y.1)
  have o := l.ordinal.lower g
  obtain ⟨b,k,_,t,_⟩ := h p.index
  refine ⟨j,g,r.later o k t,?_⟩
  intro s x reached ask
  obtain ⟨b,k,z,_,t⟩ := h x
  apply r.later o k
  apply t s _ ask
  rcases Origin.compare r.frame.kp r.frame.ext _ _ (l.ordinal.lower u) (o.lower k)
      with b'|rfl|b'
  · exact r.later (o.lower k) b' reached
  · exact reached
  exact False.elim (y.2 (r.later (l.ordinal.lower u) b' z))

end Limit

end
end Table

end IIR

end

section
/-! 从逐次有答反射到更早极限。足够小的实到字段允许发载体码，未要求高层签名码已存在。 -/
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

theorem enoughAtLimit {r : Run M w m} (l : Limit r a)
    (e : Pass r a (Supplies m p)) : Sufficient m (r.state a) p := by
  obtain ⟨i,u⟩ := l.some
  obtain ⟨j,v,k,_⟩ := e i u
  refine ⟨r.later l.ordinal v k,?_⟩
  intro t d reached z
  obtain ⟨i,u,r'⟩ := (l.fact _).early reached
  obtain ⟨j,v,_,k⟩ := e i u
  exact r.later l.ordinal v (k t d r' z)

theorem issueCarrier (s : Series m (rules m) n T) (e : Sufficient m T p)
    (z : Digits M w) : Has m T (p.type m z) := by
  have h (r : Run M w m) {a} (g : r.rules = base m (rules m)) (l : Mahlo r a)
      (v : Sufficient m (r.state a) p) : Has m (r.state a) (p.type m z) := by
    obtain ⟨b,u,w,x⟩ := l.reflect (requestable m p) (l.allRequests v)
    have c := w.full g p
    have k : Additional m (p.type m z) := Or.inr ⟨_,rfl⟩
    apply r.accept l.ordinal u
    rw [g,Grants,moreYes _ _ _ k,moreRel _ _ _ k,keyValid,keyRelation]
    exact ⟨⟨enoughAtLimit w x,c⟩,c.per z⟩
  cases s with
  | first g l _ => exact h _ g l e
  | next _ g l _ => exact h _ g l e

end
end Table

end IIR

end
