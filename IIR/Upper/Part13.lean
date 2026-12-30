import IIR.Upper.Part12

set_option autoImplicit false

section
/-! 任一经发出的签名码解作最终表上生成的签名关系。对齐的两组参数有相同外延。 -/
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

variable {u : Params (Digits M w)} {R : Relation (Digits M w)}
variable (series : Series (machine f) p n T) (law : SupportsSig (machine f) p)

include series law

theorem completeSig (h : Based (machine f) T u) : Solid (machine f) T u := by
  obtain ⟨r,a,g,_,l,rfl⟩ := series.last
  exact l.solid g law h

theorem sameSig {v : Params (Digits M w)} (h : Based (machine f) T u)
    (j : Based (machine f) T v) (z : Align (machine f) T T u v) :
    Sig (machine f) T u = Sig (machine f) T v := by
  funext x y
  exact propext ⟨signatureMin series law series.basic z (completeSig series law j),
    signatureMin series law series.basic z.rev (completeSig series law h)⟩

theorem earlierSig (g : Basic (actual f) S) (h : Extends (machine f) S T)
    (z : Solid (machine f) S u) :
    Sig (machine f) S u = Sig (machine f) T u := by
  funext x y
  exact propext ⟨h.sig,signatureMin series law g (Stable.align h.stable z.1).rev z⟩

theorem readSig (a : Has (machine f) T (u.code (machine f))) :
    Based (machine f) T u ∧ Q (machine f) T (u.code (machine f)) = Sig (machine f) T u := by
  obtain ⟨S,g,h,z,k⟩ := series.retained (Params.additional ..) a
  rw [law.valid] at z
  rw [law.relation] at k
  exact ⟨Stable.based h.stable z.1,k.trans (earlierSig series law g h z)⟩

end
end Table

end IIR

end

section
/-! 反射签名环境，先在域内较低的极限表上得到同一个签名关系，再实际发码。 -/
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

variable {u : Params (Digits M w)} {R : Relation (Digits M w)}
variable (series : Series (machine f) p n T) (law : SupportsSig (machine f) p)

theorem Mahlo.basedBefore {u : Params (Digits M w)} (l : Mahlo r a)
    (h : Based m (r.state a) u) : ∃ i, M.mem i a ∧ Limit r i ∧ Based m (r.state i) u := by
  obtain ⟨j,q,e⟩ := (l.based u).early h
  have b : Condition₂ m (fun _ T => Based m T u) := by
    intro _ _ _ v X s R T _ t
    exact t.based (.packet ..)
  obtain ⟨i,t,x,z⟩ := l.reflect b (fun _ _ => ⟨j,q,e⟩)
  obtain ⟨d,g⟩ := x.some
  obtain ⟨k,u',p⟩ := z d g
  exact ⟨_,t,x,Stable.based (r.keep x.ordinal u') p⟩

include series law

theorem issueSig (h : Based (machine f) T u) : Has (machine f) T (u.code (machine f)) := by
  obtain ⟨r,a,g,b,l,rfl⟩ := series.last
  obtain ⟨i,t,x,z⟩ := l.basedBefore h
  have v := x.solid g law z
  have y := earlierSig series law (Run.basic b x.ordinal) (r.extendsAt l.ordinal t) v
  apply r.accept l.ordinal t
  rw [g,Grants,moreYes _ _ _ (Params.additional ..),moreRel _ _ _ (Params.additional ..),
    law.valid,law.relation,y]
  exact ⟨v,signaturePer series law (l.solid g law h)⟩

theorem formSig {v : Params (Digits M w)} (h : Based (machine f) T u)
    (j : Based (machine f) T v) (z : Align (machine f) T T u v) :
    TypeEq (machine f) T (u.code (machine f)) (v.code (machine f)) := by
  have a := issueSig series law h
  have b := issueSig series law j
  exact ⟨a,b,(readSig series law a).2.trans
    ((sameSig series law h j z).trans (readSig series law b).2.symm)⟩

end
end Table

end IIR

end

section
/-! 把三个签名构造子和与之无关的载体规则放入同一张表，辅助地址按首位分开。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

variable (m)
def inject (p : Rules A) : Rules A where
  valid T k :=
    (∃ u i o, k = schema m u i o ∧ Solid m T ⟨u,i,o⟩) ∨
    (∃ t, k = mark m 7 t) ∧ p.valid T k
  relation T k x y :=
    (∃ u i o, k = schema m u i o ∧ Sig m T ⟨u,i,o⟩ x y) ∨
    (∃ t, k = mark m 7 t) ∧ p.relation T k x y
  more T z :=
    (∃ u i o x y, z = Params.entry m ⟨u,i,o⟩ x y ∧ SigStep m T ⟨u,i,o⟩ x y) ∨
    (∃ w, z = mark m 1 w ∧ p.more T w)

theorem supports (p : Rules A) : SupportsSig m (inject m p) where
  valid T c := by
    cases c
    simp [inject,Params.code,schema,markEq,pairEq,and_assoc]
  relation T c := by
    cases c
    funext x y
    simp [inject,Params.code,schema,markEq,pairEq,and_assoc]
  step T c x y := by
    cases c
    simp [inject,Params.entry,Params.code,schema,markEq,pairEq,and_assoc]

theorem injectValid (p : Rules A) (T : Predicate A) (a x : A) :
    (inject m p).valid T (family m a x) ↔ p.valid T (family m a x) := by
  simp [inject,schema,family,markEq]

theorem injectRelation (p : Rules A) (T : Predicate A) (a x : A) :
    (inject m p).relation T (family m a x) = p.relation T (family m a x) := by
  funext u v
  simp [inject,schema,family,markEq]

theorem injectStep (p : Rules A) (T : Predicate A) (z : A) :
    (inject m p).more T (mark m 1 z) ↔ p.more T z := by
  simp [inject,Params.entry,markEq]

end Table

end IIR

end

section
/-! 签名三个构造子、前不动点检验和登记规则全是模型中的有界检验。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

variable {k : X → A} {c : X → Params A} {F G : X → Relation A}

theorem Seen.solid (q : Seen v s R) (h : Seen v s c) :
    Seen v s (fun t => Solid m (R t) (c t)) := by
  refine (q.based h).and ?_
  apply Seen.all
  apply Seen.all
  have r := q.down.down
  have k := h.down.down
  exact (r.roll k (r.sigRel k) (Seen.new _ _).down (Seen.new ..)).imp
    (r.sig k (Seen.new _ _).down (Seen.new ..))

theorem Seen.stepSig (q : Seen v s R) (h : Seen v s c) (e : Seen v s x) (t : Seen v s y) :
    Seen v s (fun z => SigStep m (R z) (c z) (x z) (y z)) :=
  (q.based h).and (q.roll h (q.sigRel h) e t)

theorem Local.inject {p : Rules A} (h : Local v p) : Local v (Table.inject m p) where
  valid := by
    intro X s T k b q
    simp only [Table.inject,schema,mark]
    repeat' first | apply h.valid | apply Seen.solid | arithmetic_fact | apply Seen.params
  rel := by
    intro X s T k x y b q l r
    simp only [Table.inject,schema,mark]
    repeat' first | apply h.rel | apply Seen.sig | arithmetic_fact | apply Seen.params
  more := by
    intro X s T k b q
    simp only [Table.inject,Params.entry,Params.code,schema,mark]
    repeat' first | apply h.more | apply Seen.stepSig | arithmetic_fact | apply Seen.params

theorem extend {p : Rules A} (t : FiniteRules m p) : FiniteRules m (Table.inject m p) :=
  fun v => (t v).inject

end
end Arithmetic

end IIR

end

section
/-! 任意给定小域层的宇宙和已备输出族均可形成签名码。以发出的码重新核实其外延。 -/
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

variable {u : Params (Digits M w)} {R : Relation (Digits M w)}
variable (series : Series (machine f) p n T) (law : SupportsSig (machine f) p)

theorem Series.usable (s : Series m p n T) (i : Nat) (b : i < n) :
    Usable m T (tower m i) := by
  obtain ⟨R,h,q,e⟩ := s.lower i b
  refine ⟨(s.checks.below _).mpr b,?_⟩
  rw [e]
  exact fun _ _ h => Stable.eq q.stable h

theorem matchOutput {A : Type} {m : Machine A} {T : Predicate A} {i j u x y : A}
    (h : Same m T i j) (g : Over m T i x y) :
    Align m T T ⟨u,i,x⟩ ⟨u,j,y⟩ where
  small := rfl
  data _ := rfl
  index := h.1.2.2
  output a := g.fiber (h.2.left a)

include series law in
theorem sigAt {i : Nat} (b : i < n) {I J O P}
    (h : TypeEq (machine f) T I J) (g : Over (machine f) T I O P) :
    TypeEq (machine f) T
      (schema (machine f) (tower (machine f) i) I O)
      (schema (machine f) (tower (machine f) i) J P) := by
  have s := series.checks.sound h.1
  have v := series.usable _ b
  exact formSig (u := ⟨tower (machine f) i,I,O⟩) (v := ⟨tower (machine f) i,J,P⟩)
    series law ⟨v,g.left ⟨h.1,s⟩⟩ ⟨v,g.right ⟨h,s⟩⟩ (matchOutput ⟨h,s⟩ g)

end
end Table

end IIR

end

section
/-! 在实际层列的指定宇宙中，互相等价的指标与输出族形成相等的签名类型。 -/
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

variable {u : Params (Digits M w)} {R : Relation (Digits M w)}
variable (series : Series (machine f) p n T) (law : SupportsSig (machine f) p)

include series law

theorem highSig {i j : Nat} (b : i < j) (l : j < n)
    {I J O P : Digits M w}
    (h : Q (machine f) T (tower (machine f) j) I J)
    (g : ∀ x y, Q (machine f) T I x y → LiftRel (Q (machine f) T (tower (machine f) j))
      ((machine f).ap O x) ((machine f).ap P y)) :
    Q (machine f) T (tower (machine f) j)
      (schema (machine f) (tower (machine f) i) I O)
      (schema (machine f) (tower (machine f) i) J P) := by
  obtain ⟨S,s,_,q,k,o⟩ := series.align l (Nat.le_refl j) _ _ _ _ h g
  rw [q]
  exact sigAt s law b k o

end
end Table

end IIR

end

section
/-! 载体的地址不含高层输出族。节点、已达签名与载荷各占独立的辅助地址。 -/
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

end

section
/-! 已达签名沿左输入前进。反向计算成功的载荷只在递归字段处读取节点关系。 -/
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

end

section
/-! 在同一表里加入三个载体规则。载体发码的条件只含低层地址和真实程序行为。 -/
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

end

section
/-! 对确定有值的应用，把其结果当作数域中的有名参数。子族的输出程序 V 正是这样的值。 -/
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

end

section
/-! 三种记录以键和有限元组定位。 -/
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

end

section
/-! 程序确定子解码后，下一段签名只需对一个数值作用。 -/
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

end

section
/-! 逐项验证新登记与封闭判据的语法范围。 -/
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

end
