import IIR.Upper.Part04

set_option autoImplicit false

section
/-! 层间只添一个新宇宙码。该码赋予上一层全部有效码按解码外延相等的关系。 -/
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

end

section
/-! 内数谓词在给定域中有界可读时，可按本域的分离公理取得整张表。 -/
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

end

section
/-! 只对已证可见的全称检验收集。有限合取和正位以出现阶段为共同界。 -/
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

end

section
/-! 域码发出后，在它的关系上取否定或全称。否定不放在尚无域码的前件中使用。 -/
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

end

section
/-! 任意依赖族一经在并表有效，即已在域内某个阶段当场有效。两重数域收集均有固定有界式。 -/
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

end

section
/-! 实际同层形成规则。对依赖积及和，先把分散在并表中的纤维收齐，再按发码规则给出新码。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

structure Closed {A : Type} (m : Machine A) (S : Predicate A) : Prop where
  unit : Has m S (pt m)
  bit : Has m S (two m)
  product : ∀ {a b}, Ready m S a b → Has m S (arrow m a b)
  sum : ∀ {a b}, Ready m S a b → Has m S (sum m a b)
  path : ∀ {a x y}, Has m S a → Q m S a x x → Q m S a y y → Has m S (path m a x y)

namespace Limit
variable {r : Run M w m} {p : Rules (Digits M w)}
variable (l : Limit r a)
include l

theorem ordinary (e : r.rules = base m p) : Closed m (r.state a) where
  unit := by
    obtain ⟨i,g⟩ := l.some
    apply r.accept l.ordinal g
    rw [e,Grants,ptRel]
    exact ⟨ptYes .., single _⟩
  bit := by
    obtain ⟨i,g⟩ := l.some
    apply r.accept l.ordinal g
    rw [e,Grants,twoRel]
    exact ⟨twoYes ..,boolPer _⟩
  product z := by
    obtain ⟨i,g,v⟩ := (l.ready _ _).early z
    apply r.accept l.ordinal g
    rw [e,Grants,arrowRel,piYes]
    exact ⟨v,v.pi (r.soundAt (l.ordinal.lower g))⟩
  sum z := by
    obtain ⟨i,g,v⟩ := (l.ready _ _).early z
    apply r.accept l.ordinal g
    rw [e,Grants,sumRel,sumYes]
    exact ⟨v,v.sigma (r.soundAt (l.ordinal.lower g))⟩
  path {k x y} u h q := by
    obtain ⟨i,g,⟨o,v⟩,_,w⟩ := (l.and (l.positive k x x) (l.positive k y y)).early
      ⟨⟨u,h⟩,u,q⟩
    apply r.accept l.ordinal g
    rw [e,Grants,pathRel,pathYes]
    exact ⟨⟨o,v,w⟩,pathPer ..⟩

end Limit

end
end Table

end IIR

end

section
/-! 域内作成集合的表在母域及更大域中按同一批数字读取。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic Numeric
variable {T : Predicate (Digits M w)}

def Stored (M : Model D) (d : D) {w : D} (T : Predicate (Digits M w)) :=
  ∃ b, M.mem b d ∧ ∀ x, M.mem x.val b ↔ T x

theorem Stored.up (p : Stored M a T) (t : Transitive M d) (l : M.mem a d) :
    Stored M d T := by
  obtain ⟨b,j,h⟩ := p
  exact ⟨b,t l j,h⟩

theorem Stored.actual (p : Stored M a T) (f : Frame M w) : Basic (actual f) T := by
  obtain ⟨b,_,h⟩ := p
  exact Basic.load _ b h

structure Place (M : Model D) (w d : D) : Prop where
  trans : Transitive M d
  owner : M.mem w d
  rules : KPRules (onDomain M d)

theorem inside (f : Frame M w) (h : Interior M d Seven.table) : Place M w d := by
  have k := (kp_rules _).mp (Seven.all_KP f.kp f.ext h)
  obtain ⟨e,_⟩ := holdsDigits f h.1 k
  exact ⟨h.1,e,k⟩

def Place.view (p : Place M w d) (f : Frame M w) :=
  localView f p.trans p.owner p.rules

theorem Stored.localize (p : Stored M d T) (f : Frame M w) (u : Place M w d) :
    Basic (u.view f) T := by
  obtain ⟨b,t,h⟩ := p
  exact Basic.load (u.view f) ⟨b,t⟩ h

theorem Place.store (u : Place M w d) (f : Frame M w) (h : Basic (u.view f) T) :
    Stored M d T := by
  obtain ⟨b,_,p⟩ := h.store
  exact ⟨b.val,b.property,p⟩

theorem Stored.raise (p : Stored M d T) (f : Frame M w) (u : Place M w d) (n : Nat) :
    Stored M d (Table.raise (machine f) T n) :=
  u.store f ((p.localize f u).raise n)

theorem Stored.union {S : Predicate (Digits M w)}
    (p : Stored M d T) (q : Stored M d S) (f : Frame M w) (u : Place M w d) :
    Stored M d (join T S) :=
  u.store f ((p.localize f u).union (q.localize f u))

theorem Place.zero (p : Place M w d) (f : Frame M w) : Stored M (w := w) d Empty :=
  p.store f (Basic.empty _)

end
end Table

end IIR

end

section
/-! 直接取原理论中的嵌套域。反射在数值上保留整张底表、当前读法和两阶段检验。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic Numeric

def FiniteRules {A : Type} (m : Machine A) (p : Rules A) :=
  ∀ {D : Type} {M : Model D} {w : D} (v : View m M w), Local v p

def Condition₂ {A : Type} (m : Machine A) (P : Predicate A → Predicate A → Prop) :=
  ∀ {D : Type} {M : Model D} {w : D} (v : View m M w), Dual v P

def Pass (r : Run M w m) (a : D) (P : Predicate (Digits M w) → Predicate (Digits M w) → Prop) :=
  ∀ i, M.mem i a → ∃ j, M.mem j a ∧ P (r.state i) (r.state j)

structure Mahlo (r : Run M w m) (a : D) : Prop extends Limit r a where
  reflect : ∀ {P}, Condition₂ m P → Pass r a P →
    ∃ b, M.mem b a ∧ Limit r b ∧ Pass r b P

variable (f : Frame M w) (r : Run M w (machine f))
variable (g : FiniteRules (machine f) r.rules)

include g in
theorem localLimit (s : Stored M d r.seed) (u : Place M w d) :
    Limit r (height f d) := by
  have q := s.localize f u
  exact fullLimit f r u.trans u.owner u.rules (Local.step (g _) q) q

include g in
theorem reflected (s : Stored M d r.seed) (t : Heights.Domain M d) :
    Mahlo r (height f d) := by
  have u := inside f t.1
  refine ⟨localLimit f r g s u,?_⟩
  intro P l h
  let R T S := P (join r.seed T) (join r.seed S)
  let v := u.view f
  have q := s.localize f u
  have e : Dual v R := by
    intro X σ T S a b
    exact l v ((q.any σ).unite a) ((q.any σ).unite b)
  have j : Reflects (onDomain M d) :=
    fun {B} c => t.reflect f.kp f.ext ⟨Seven.table,B,c⟩
  have y : Serves M (step (machine f) r.rules r.seed) R d := by
    intro i b o
    obtain ⟨k,n,z⟩ := h i ((mem_height f).mpr ⟨b,o⟩)
    exact ⟨k,((mem_height f).mp n).1,((mem_height f).mp n).2,z⟩
  have k := localFrame u.trans u.owner f u.rules
  obtain ⟨p,b,c⟩ := s
  obtain ⟨a,o⟩ := reflectCut u.trans u.owner f u.rules
    (child f u.trans u.owner k (Local.step (g _) q))
    (request f u.trans u.owner k e) j b y
  exact ⟨height f a,o.earlier,localLimit f r g ⟨p,o.carries,c⟩ (inside f o.rules),o.steps⟩

end
end Table

end IIR

end

section
/-! 每个内域的结果都在任意容纳它的下一域内作成同一张表。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic Numeric

variable {f : Frame M w} {p : Rules (Digits M w)} {T : Predicate (Digits M w)}

theorem FiniteRules.base (q : FiniteRules m p) : FiniteRules m (Table.base m p) :=
  fun v => (q v).basic

def start (f : Frame M w) (q : FiniteRules (machine f) p)
    (e : Stored M d T) (c : Clean (machine f) T) (s : Sound (machine f) T) :
    Run M w (machine f) :=
  ⟨f, base (machine f) p, T, c, s, parent f (Local.step ((q _).basic) (e.actual f))⟩

theorem exportTable (f : Frame M w) (r : Run M w (machine f))
    (q : FiniteRules (machine f) r.rules) (s : Stored M a r.seed)
    (t : Transitive M a) (u : Place M w d) (h : M.mem a d) :
    Stored M d (r.state (height f a)) := by
  have v := s.up u.trans h
  have g : Bounded (onDomain M d) ⟨w,u.owner⟩
      (toInner u.trans u.owner (step (machine f) r.rules r.seed)) := child f u.trans u.owner (localFrame u.trans u.owner f u.rules)
    (Local.step (q _) (v.localize f u))
  have y : M.mem (height f a) d := by
    change M.mem (height f (⟨a,h⟩ : Digits M d).val) d
    rw [← sameHeight u.trans u.owner f u.rules]
    exact (height (localFrame u.trans u.owner f u.rules) ⟨a,h⟩).property
  obtain ⟨B,e,_,l⟩ := tableInside u.trans u.owner f u.rules g y (ordinal_height f t)
  exact v.union ⟨B,e,l⟩ f u

end
end Table

end IIR

end

section
/-! 有限宇宙层列。每一层的起表恰好承接前层，并加上一项描述前层的宇宙码。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

inductive Series (m : Machine (Digits M w)) (p : Rules (Digits M w)) :
    Nat → Predicate (Digits M w) → Prop
  | first {r : Run M w m} {a : D}
      (g : r.rules = base m p) (l : Mahlo r a) (e : r.seed = Empty) :
      Series m p 0 (r.state a)
  | next {r : Run M w m} {a n T} (prev : Series m p n T)
      (g : r.rules = base m p) (l : Mahlo r a) (e : r.seed = raise m T n) :
      Series m p (n+1) (r.state a)

structure Checks {A : Type} (m : Machine A) (p : Rules A) (n : Nat)
    (T : Predicate A) : Prop where
  clean : Clean m T
  sound : Sound m T
  origin : Witness m T p
  closed : Closed m T
  below : ∀ j, Has m T (tower m j) ↔ j < n

theorem Checks.fresh {A : Type} {m : Machine A} {p : Rules A} {T : Predicate A}
    (s : Checks m p n T) : ¬ Has m T (tower m n) :=
  fun h => Nat.lt_irrefl _ ((s.below _).mp h)

theorem Series.checks (v : Series m p n T) : Checks m p n T := by
  induction v with
  | @first r a g l e =>
    refine ⟨r.cleanAt l.ordinal,r.soundAt l.ordinal,r.witness g ?_ l.ordinal,l.ordinary g,?_⟩
    · rw [e]; exact fun _ _ h => False.elim h
    intro j
    rw [r.tower_iff g l.ordinal,e]
    exact ⟨fun h => False.elim h,fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | @next r a n S t g l e ih =>
    refine ⟨r.cleanAt l.ordinal,r.soundAt l.ordinal,r.witness g ?_ l.ordinal,l.ordinary g,?_⟩
    · rw [e]; exact ih.origin.raise ih.fresh
    intro j
    rw [r.tower_iff g l.ordinal,e,hasRaise,ih.below,towerEq]
    omega

theorem extendsSeed (e : r.seed = raise m T n) (l : Mahlo r a) (v : Checks m p n T) :
    Stable m T (r.state a) ∧ Q m (r.state a) (tower m n) = TypeEq m T := by
  have h : Stable m (raise m T n) (r.state a) := by rw [← e]; exact r.before l.ordinal
  exact ⟨Stable.chain (raiseStable v.fresh) h,
    (h ((hasRaise ..).mpr (Or.inr rfl))).2.symm.trans (raised v.clean v.fresh)⟩

end
end Table

end IIR

end

section
/-! 任意给定的有限嵌套域直接产出对应的宇宙层列。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

open Numeric Heights

def Storable (M : Model D) (w d : D) (T : Predicate (Digits M w)) :=
  ∀ e, Place M w e → M.mem d e → Stored M e T

theorem assemble (f : Frame M w) (q : FiniteRules (machine f) p) (t : Nested M n d) :
    ∃ T, Series (machine f) p n T ∧ Storable M w d T := by
  induction n generalizing d with
  | zero =>
    change Heights.Domain M d at t
    have h := (inside f t.1).zero f
    let r := start f q h (fun {_ _ _} g => False.elim g) (fun {_} g => False.elim g)
    exact ⟨_,.first (r := r) rfl (reflected f r q.base h t) rfl,
      fun _ u l => exportTable f r q.base h t.1.trans u l⟩
  | succ n ih =>
    obtain ⟨b,e,l,t⟩ := (show Heights.Domain M d ∧ ∃ e, M.mem e d ∧ Nested M n e from t)
    obtain ⟨S,v,h⟩ := ih t
    have u := inside f b.1
    have y := (h d u l).raise f u n
    have a := v.checks
    let r := start f q y (Clean.raise a.clean n) (raiseSound a.clean a.sound a.fresh)
    exact ⟨_,.next (r := r) v rfl (reflected f r q.base y b) rfl,
      fun _ i j => exportTable f r q.base y b.1.trans i j⟩

end
end Table

end IIR

end

section
/-! 同一有限列中，早层表逐位嵌入后层表。后层中早层宇宙的解码是早层码按解码外延给出的等价关系。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

structure Extends {A : Type} (m : Machine A) (T S : Predicate A) : Prop where
  stable : Stable m T S
  grows : ∀ {z}, T z → S z

theorem Extends.chain {A : Type} {m : Machine A} {T S R : Predicate A}
    (a : Extends m T S) (b : Extends m S R) : Extends m T R :=
  ⟨Stable.chain a.stable b.stable,fun {_} v => b.grows (a.grows v)⟩

theorem Series.lower (s : Series m p n T) (i : Nat) (h : i < n) :
    ∃ R, Series m p i R ∧ Extends m R T ∧ Q m T (tower m i) = TypeEq m R := by
  induction s with
  | first => omega
  | @next r a n S t g l e ih =>
    obtain ⟨k,z⟩ := extendsSeed e l t.checks
    have v : Extends m S (r.state a) := by
      refine ⟨k,?_⟩
      intro u b
      apply Or.inl
      rw [e]
      exact Or.inl b
    by_cases x : i = n
    · subst i; exact ⟨_,t,v,z⟩
    have y : i < n := by omega
    obtain ⟨R,w,b,o⟩ := ih y
    exact ⟨_,w,b.chain v,(k ((t.checks.below i).mpr y)).2.symm.trans o⟩

theorem Series.subtype (s : Series m p n T) {i j : Nat} (l : i ≤ j) (h : j < n) :
    ∀ {x y}, Q m T (tower m i) x y → Q m T (tower m j) x y := by
  rcases Nat.eq_or_lt_of_le l with rfl|d
  · exact fun e => e
  obtain ⟨S,v,p,q⟩ := s.lower j h
  obtain ⟨R,_,a,b⟩ := v.lower i d
  rw [q,← (p.stable ((v.checks.below i).mpr d)).2,b]
  exact fun e => Stable.eq a.stable e

end
end Table

end IIR

end
