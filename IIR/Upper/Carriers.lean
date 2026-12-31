module

public import IIR.Upper.Signatures

@[expose] public section

set_option autoImplicit false

/-! The carrier address omits the higher-level output family. Nodes, reached
signatures and payloads have separate auxiliary addresses. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

structure Key (A : Type) where
  flag : A
  index : A
  root : A

variable (m T) (p : Key A)
def Key.code := m.pair p.flag (m.pair p.index p.root)
def Key.type (z : A) := family m (p.code m) z
def Key.node (z x y : A) := mark m 0 (m.pair (p.code m) (m.pair z (m.pair x y)))
def Key.tail (s : A) := mark m 1 (m.pair (p.code m) s)
def Key.payload (s z x y : A) :=
  mark m 2 (m.pair (p.code m) (m.pair s (m.pair z (m.pair x y))))

def Notice (z : A) := Aux m T (mark m 1 z)
def Node (z : A) : Relation A := fun x y => Notice m T (p.node m z x y)
def Reached (s : A) := Notice m T (p.tail m s)
def Pay (s z : A) : Relation A := fun x y => Notice m T (p.payload m s z x y)
def Last (x y : A) :=
  (p.flag = m.zero ∧ Apart m.zero x y) ∨
  (p.flag = m.succ m.zero ∧ Apart (m.pair m.zero m.zero) x y)

def Many (R : A → Relation A) (a j : A) : Relation A := fun f g =>
  ∀ x y, Q m T a x y → ∃ i, m.ap j x = some i ∧ LiftRel (R i) (m.ap f x) (m.ap g y)

variable {m T p} {q : Key A}

end Table

end IIR

/-! Advance through the reached signatures along the left input. A payload whose
reverse computation succeeds consults the node relation only at recursive fields. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p q : Key A} {s t : A} {R : A → Relation A}

open Realize
variable (m T p)

def Field (s x y t : A) :=
  (∃ a b, s = argAt m a b ∧ Has m T a ∧ Q m T a x y ∧ m.ap b x = some t) ∨
  (∃ a j b, s = recAt m a j b ∧ Has m T a ∧
    Many m T (Node m T p) a j x y ∧ m.ap b (V m p.root x) = some t)

def ReachStep (t : A) :=
  t = p.root ∨ ∃ s x y, Reached m T p s ∧ Field m T p s x y t

def PayStep (s z x y : A) :=
  (∃ i o, s = stopAt m i o ∧ Q m T p.index i z ∧ Last m p x y) ∨
  (∃ f g v w t, x = m.pair f v ∧ y = m.pair g w ∧
    Field m T p s f g t ∧ Pay m T p t z v w)

def NodeStep (z x y : A) :=
  Pay m T p p.root z x y ∨ Node m T p z y x ∨
  (∃ u, Node m T p z x u ∧ Node m T p z u y) ∨
  (∃ i, Q m T p.index i z ∧ Node m T p i x y)

def Request (s a : A) := (∃ b, s = argAt m a b) ∨ ∃ j b, s = recAt m a j b

def Sufficient :=
  Has m T p.index ∧ ∀ s a, Reached m T p s → Request m s a → Has m T a

def Full :=
  (∀ t, ReachStep m T p t → Reached m T p t) ∧
  (∀ s z x y, PayStep m T p s z x y → Pay m T p s z x y) ∧
  (∀ z x y, NodeStep m T p z x y → Node m T p z x y)

def Sealed := Sufficient m T p ∧ Full m T p

end Table

end IIR

/-! Add the three carrier rules to a common table. The criterion for issuing a carrier
code involves only lower-level addresses and actual program behaviour. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p q : Key A} {s t : A} {R : A → Relation A}

variable (m)
def payloads : Rules A where
  valid T k := ∃ f i s z, k = Key.type m ⟨f,i,s⟩ z ∧ Sealed m T ⟨f,i,s⟩
  relation T k x y := ∃ f i s z, k = Key.type m ⟨f,i,s⟩ z ∧ Node m T ⟨f,i,s⟩ z x y
  more T k :=
    (∃ f i s z x y, k = Key.node m ⟨f,i,s⟩ z x y ∧ NodeStep m T ⟨f,i,s⟩ z x y) ∨
    (∃ f i s t, k = Key.tail m ⟨f,i,s⟩ t ∧ ReachStep m T ⟨f,i,s⟩ t) ∨
    (∃ f i s t z x y, k = Key.payload m ⟨f,i,s⟩ t z x y ∧ PayStep m T ⟨f,i,s⟩ t z x y)

def rules := inject m (payloads m)
variable {m}

theorem keyValid {z : A} : (rules m).valid T (p.type m z) ↔ Sealed m T p := by
  rw [rules,Key.type,injectValid]
  cases p
  simp [payloads,Key.type,family,markEq,pairEq,Key.code,and_assoc]

theorem keyRelation {z : A} : (rules m).relation T (p.type m z) = Node m T p z := by
  rw [rules,Key.type,injectRelation]
  cases p
  funext x y
  simp [payloads,Key.type,family,markEq,pairEq,Key.code,and_assoc]

theorem nodeStep :
    (rules m).more T (mark m 1 (p.node m z x y)) ↔ NodeStep m T p z x y := by
  rw [rules,injectStep]
  cases p
  simp [payloads,Key.payload,Key.node,Key.tail,markEq,pairEq,Key.code,and_assoc]

theorem reachStep :
    (rules m).more T (mark m 1 (p.tail m t)) ↔ ReachStep m T p t := by
  rw [rules,injectStep]
  cases p
  simp [payloads,Key.payload,Key.node,Key.tail,markEq,pairEq,Key.code,and_assoc]

theorem payStep :
    (rules m).more T (mark m 1 (p.payload m t z x y)) ↔ PayStep m T p t z x y := by
  rw [rules,injectStep]
  cases p
  simp [payloads,Key.payload,Key.node,Key.tail,markEq,pairEq,Key.code,and_assoc]

theorem Full.per (l : Full m T p) (z : A) : Per (Node m T p z) where
  rev h := l.2.2 _ _ _ (.inr (.inl h))
  comp h g := l.2.2 _ _ _ (.inr (.inr (.inl ⟨_,h,g⟩)))

theorem Full.move (l : Full m T p) (e : Q m T p.index i j) (h : Node m T p i x y) :
    Node m T p j x y :=
  l.2.2 _ _ _ (.inr (.inr (.inr ⟨i,e,h⟩)))

end Table

end IIR

/-! Treat the result of a defined application as a named parameter in the numerical
domain. The output program V for the subfamily is such a value. -/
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

theorem Seen.returns (r : Seen v s f) (b' : Seen v s a)
    (h : ∀ t, m.ap (f t) (a t) = some (b t)) : Seen v s b := by
  constructor
  show Term v s b
  intro Y t π q z p
  have e : Seen v t (fun y => v.read (z y)) := reader v (Named.of_var v.frame.ext p)
  apply ((r.map q).act (b'.map q) e).atFact.transport
  intro y
  rw [h]
  exact Option.some.injEq .. |>.to_iff.trans
    ⟨fun g => (congrArg v.code g).trans (v.forth _),
     fun g => (v.back _).symm.trans (congrArg v.read g)⟩

theorem Seen.delayed (r : Seen v s x) (b' : Seen v s y) :
    Seen v s (fun t => V m (x t) (y t)) :=
  Seen.returns (.fixed v (pV m)) (r.pair b') (fun _ => pV_at ..)

theorem Seen.decode (r : Seen v s x) (b' : Seen v s y) :
    Seen v s (fun t => F m (x t) (y t)) :=
  Seen.returns (.fixed v (pF m)) (r.pair b') (fun _ => pF_at ..)

end
end Arithmetic

end IIR

/-! Locate each of the three record kinds by a key and a finite tuple. -/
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

instance recordKey (v : View m M w) : Kind v (Key A) where
  seen {_} s p := Seen v s (fun x => (p x).flag) ∧ Seen v s (fun x => (p x).index) ∧
    Seen v s (fun x => (p x).root)
  shift e h := ⟨e.1.map h,e.2.1.map h,e.2.2.map h⟩

theorem Seen.key (a' : Seen v s a) (b' : Seen v s b) (d' : Seen v s d) :
    Seen v s (fun t => Key.mk (a t) (b t) (d t)) := ⟨a',b',d'⟩

theorem Seen.address (v : View m M w) (k : Key A) : Seen v s (fun _ => k) :=
  ⟨Seen.fixed v _,Seen.fixed v _,Seen.fixed v _⟩

theorem Seen.keyCode (h : Seen v s p) : Seen v s (fun x => (p x).code m) :=
  Seen.pair h.ok.1 (Seen.pair h.ok.2.1 h.ok.2.2)

theorem Seen.root (h : Seen v s p) : Seen v s (fun x => (p x).root) := h.ok.2.2

theorem Seen.mark (n : Nat) (h : Seen v s x) :
    Seen v s (fun t => Table.mark m n (x t)) := (Seen.fixed v _).pair h

theorem Seen.notice (q : Seen v s R) (h : Seen v s x) :
    Seen v s (fun t => Notice m (R t) (x t)) :=
  q.use (Seen.mark 2 (Seen.mark 1 h))

theorem Seen.reached (q : Seen v s R) (h : Seen v s p) (k : Seen v s x) :
    Seen v s (fun t => Reached m (R t) (p t) (x t)) :=
  q.notice (Seen.mark 1 (h.keyCode.pair k))

theorem Seen.node (q : Seen v s R) (h : Seen v s p)
    (k : Seen v s z) (l : Seen v s x) (n : Seen v s y) :
    Seen v s (fun t => Node m (R t) (p t) (z t) (x t) (y t)) :=
  q.notice (Seen.mark 0 (h.keyCode.pair (k.pair (l.pair n))))

theorem Seen.pay (q : Seen v s R) (h : Seen v s p) (a' : Seen v s a)
    (k : Seen v s z) (l : Seen v s x) (n : Seen v s y) :
    Seen v s (fun t => Pay m (R t) (p t) (a t) (z t) (x t) (y t)) :=
  q.notice (Seen.mark 2 (h.keyCode.pair (a'.pair (k.pair (l.pair n)))))

end
end Arithmetic

end IIR

/-! Once the program determines the decoding of the children, the signature
continuation takes just one numerical argument. -/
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

macro "key_fact" : tactic => `(tactic|
  first
  | assumption
  | apply Seen.reached
  | apply Seen.node
  | apply Seen.pay
  | apply Seen.rel
  | apply Seen.badge
  | apply Seen.address
  | apply Seen.root
  | apply Seen.delayed
  | arithmetic_fact)

theorem Seen.many (q : Seen v s R) (h : Seen v s p)
    (l : Seen v s a) (t : Seen v s j) (e : Seen v s x) (r : Seen v s y) :
    Seen v s (fun u => Many m (R u) (Node m (R u) (p u)) (a u) (j u) (x u) (y u)) := by
  unfold Many LiftRel
  repeat' key_fact

theorem Seen.field (q : Seen v s R) (h : Seen v s p) (o : Seen v s a)
    (l : Seen v s x) (t : Seen v s y) (e : Seen v s z) :
    Seen v s (fun u => Field m (R u) (p u) (a u) (x u) (y u) (z u)) := by
  unfold Field argAt recAt Table.mark
  repeat' first | apply Seen.many | key_fact

theorem Seen.lastValue (h : Seen v s p) (l : Seen v s x) (t : Seen v s y) :
    Seen v s (fun u => Last m (p u) (x u) (y u)) := by
  have b : Seen v s (fun u => (p u).flag) := h.ok.1
  unfold Last Apart
  check_arithmetic

theorem Seen.ask (l : Seen v s x) (t : Seen v s y) :
    Seen v s (fun u => Request m (x u) (y u)) := by
  unfold Request argAt recAt Table.mark
  check_arithmetic

end
end Arithmetic

end IIR

/-! Check the syntactic bounds for each new registration and closure test. -/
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

theorem Seen.reachStep (q : Seen v s R) (h : Seen v s p) (l : Seen v s x) :
    Seen v s (fun u => ReachStep m (R u) (p u) (x u)) := by
  unfold ReachStep
  repeat' first | apply Seen.field | key_fact

theorem Seen.payStep (q : Seen v s R) (h : Seen v s p) (o : Seen v s a)
    (l : Seen v s z) (t : Seen v s x) (e : Seen v s y) :
    Seen v s (fun u => PayStep m (R u) (p u) (a u) (z u) (x u) (y u)) := by
  have j : Seen v s (fun u => (p u).index) := h.ok.2.1
  unfold PayStep stopAt Table.mark
  repeat' first | apply Seen.field | apply Seen.lastValue | apply Seen.eq | key_fact

theorem Seen.nodeStep (q : Seen v s R) (h : Seen v s p)
    (l : Seen v s z) (t : Seen v s x) (e : Seen v s y) :
    Seen v s (fun u => NodeStep m (R u) (p u) (z u) (x u) (y u)) := by
  have j : Seen v s (fun u => (p u).index) := h.ok.2.1
  unfold NodeStep
  repeat' key_fact

theorem Seen.sealed (q : Seen v s R) (h : Seen v s p) :
    Seen v s (fun u => Sealed m (R u) (p u)) := by
  have j : Seen v s (fun u => (p u).index) := h.ok.2.1
  unfold Sealed Sufficient Table.Full
  repeat' first | apply Seen.reachStep | apply Seen.payStep | apply Seen.nodeStep |
    apply Seen.ask | key_fact

end
end Arithmetic

end IIR
