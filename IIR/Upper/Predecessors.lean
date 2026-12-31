module

public import IIR.Upper.Closure

@[expose] public section

set_option autoImplicit false

/-! An earlier table that supplies domain codes for all actually reachable fields
accommodates every node added later by the larger table. -/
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

/-! Joint induction back to an earlier table needs that table only as a parameter in
the ambient domain. -/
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

/-! Every issued carrier code decodes to the node relation of the final table. No
prior typing assumption on the root signature is needed. -/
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

/-! A two-table criterion compares all fields reached at one stage with the domain
codes available at the next. -/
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

/-! If a stage is incomplete, choose a number that appears later and require every
reply to have seen it. This avoids encoding ordinal parameters as natural numbers. -/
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

/-! Reflect the stepwise existence of replies to an earlier limit. Sufficiently small
fields at the positions actually reached allow the carrier code to be issued without a
pre-existing higher-level signature code. -/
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
