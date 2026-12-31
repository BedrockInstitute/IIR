module

public import IIR.Upper.Interpretation

@[expose] public section

set_option autoImplicit false

/-! Same-level formation rules. For dependent products and sums first collect the
fibres distributed over the union table, then apply the rule issuing the new code. -/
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

/-! A table formed as a set in a domain is read on the same numbers in the ambient
domain and in larger domains. -/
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

/-! Use the nested domains of the original theory directly. Reflection preserves the
entire base table, the current numerical interpretation and the two-stage test. -/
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

/-! The result of each inner domain can be formed as the same table in every
subsequent domain containing it. -/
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

/-! A finite sequence of universes. Each new level starts with the preceding table and
a single universe code describing the preceding level. -/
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

/-! Construct the corresponding sequence of universes directly from any given finite
sequence of nested domains. -/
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

/-! In one finite sequence, earlier tables embed entry by entry into later tables. A
later table decodes an earlier universe as equivalence of its codes under extensional
equality of decodings. -/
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

/-! Read off application, extensionality and introduction for issued function codes,
together with comparison of function codes across levels. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p : Rules A} {n : Nat}
variable (s : Checks m p n T)
include s

namespace Checks

theorem symmetry (h : Q m T k x y) : Q m T k y x :=
  (s.sound (s.clean h)).rev h

theorem transitive (h : Q m T k x y) (g : Q m T k y z) : Q m T k x z :=
  (s.sound (s.clean h)).comp h g

theorem action (h : Q m T (arrow m a b) f g) (q : Q m T a x y) :
    ∃ c, m.ap b x = some c ∧ LiftRel (Q m T c) (m.ap f x) (m.ap g y) := by
  rw [(s.origin.correct.product a b (s.clean h)).2] at h
  obtain ⟨u,v,l,r,c,k,e⟩ := h _ _ q
  exact ⟨c,k,u,v,l,r,e⟩

theorem pointwise {f' g'} (h : Q m T (arrow m a b) f g)
    (u : ∀ x, Q m T a x x → m.ap f' x = m.ap f x)
    (v : ∀ y, Q m T a y y → m.ap g' y = m.ap g y) :
    Q m T (arrow m a b) f' g' := by
  obtain ⟨k,t⟩ := s.origin.correct.product a b (s.clean h)
  rw [t] at h ⊢
  intro x y r
  rw [u x (k.1.2.left r),v y (k.1.2.right r)]
  exact h x y r

theorem arrowForm (h : TypeEq m T a c) (g : Over m T a b d) :
    TypeEq m T (arrow m a b) (arrow m c d) := by
  have p := s.sound h.1
  have q := s.closed.product (g.left ⟨h.1,p⟩)
  have r := s.closed.product (g.right ⟨h,p⟩)
  exact ⟨q,r,(s.origin.correct.product a b q).2.trans
    ((g.pi ⟨h,p⟩).trans (s.origin.correct.product c d r).2.symm)⟩

theorem sigmaForm (h : TypeEq m T a c) (g : Over m T a b d) :
    TypeEq m T (sum m a b) (sum m c d) := by
  have p := s.sound h.1
  have q := s.closed.sum (g.left ⟨h.1,p⟩)
  have r := s.closed.sum (g.right ⟨h,p⟩)
  exact ⟨q,r,(s.origin.correct.sigma a b q).2.trans
    ((g.sigma ⟨h,p⟩).trans (s.origin.correct.sigma c d r).2.symm)⟩

end Checks
end Table

end IIR
