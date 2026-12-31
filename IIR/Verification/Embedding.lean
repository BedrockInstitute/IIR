module

public import IIR.Verification.Order

@[expose] public section

set_option autoImplicit false

/-! Drop the time bound only between coordinates with actual valid points. No input
program is required to decide all natural numbers. -/
namespace SetLogic.Line
open Test
variable {H : B 2} {E : B 4} {k m s u l n t v i j d w : Nat}

theorem g.read (p : g H E usual k m s u) (q : g H E usual l n t v) :
    r H E usual u v ↔ k < l ∨ k = l ∧ ((m = n ∧ u < v) ∨ leads E k m n) := by
  have h : before E usual k m s u l n t v ↔
      k < l ∨ k = l ∧ ((m = n ∧ u < v) ∨ leads E k m n) := by
    by_cases eq : k = l
    · subst l
      unfold before
      rw [p.block.either q.block]
      rfl
    · simp only [before,eq,false_and,or_false]
      rfl
  refine ⟨?_,fun f => ⟨p.nonzero,.inr (.inr ⟨k,m,s,l,n,t,p,q,h.mpr f⟩)⟩⟩
  intro f
  rcases f.2 with z | b | ⟨_,_,_,_,_,_,x,y,d⟩
  · exact False.elim (q.nonzero z)
  · exact False.elim (b.1.2 ⟨l,n,t,q⟩)
  · obtain ⟨rfl,rfl,rfl⟩ := x.same p
    obtain ⟨rfl,rfl,rfl⟩ := y.same q
    exact h.mp d

theorem g.no_loop (p : g H E usual k m s u) : ¬ r H E usual u u := by
  intro f
  rcases (p.read p).mp f with h | ⟨_,⟨_,h⟩|h⟩
  · exact Nat.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h
  · exact h.ne rfl

theorem g.compare (p : g H E usual k m s u) (q : g H E usual l n t v) (e : u ≠ v) :
    r H E usual u v ∨ r H E usual v u := by
  rw [p.read q,q.read p]
  rcases Nat.lt_trichotomy k l with h | rfl | h
  · exact .inl (.inl h)
  · by_cases f : m = n
    · rcases Nat.lt_or_gt_of_ne e with h | h
      · exact .inl (.inr ⟨rfl,.inl ⟨f,h⟩⟩)
      · exact .inr (.inr ⟨rfl,.inl ⟨f.symm,h⟩⟩)
    · rcases p.block.cmp q.block f with h | h
      · exact .inl (.inr ⟨rfl,.inr h⟩)
      · exact .inr (.inr ⟨rfl,.inr h⟩)
  · exact .inr (.inl h)

theorem g.trans (p : g H E usual k m s u) (q : g H E usual l n t v)
    (z : g H E usual i j d w) (f : r H E usual u v) (e : r H E usual v w) :
    r H E usual u w := by
  rw [p.read q] at f
  rw [q.read z] at e
  rw [p.read z]
  rcases f with h | ⟨rfl,h⟩
  · exact .inl (by rcases e with a|⟨a,_⟩ <;> omega)
  rcases e with y | ⟨rfl,y⟩
  · exact .inl y
  refine .inr ⟨rfl,?_⟩
  rcases h with ⟨rfl,a⟩ | h <;> rcases y with ⟨rfl,b⟩ | y
  · exact .inl ⟨rfl,Nat.lt_trans a b⟩
  · exact .inr y
  · exact .inr h
  · exact .inr (p.block.three q.block z.block h y)

end SetLogic.Line

/-! Valid points come first, followed by rejected nonzero points in natural order,
with zero last. Linearity uses only standard arithmetic and assumes no external
soundness of the two input formulas. -/
namespace SetLogic.Line
open Test
variable {H : B 2} {E : B 4} {u v w : Nat}

theorem valid.down (p : valid H E usual v) (h : r H E usual u v) : valid H E usual u := by
  obtain ⟨_,_,_,q⟩ := p
  obtain ⟨k,m,s,t,_⟩ := good_step q h
  exact ⟨k,m,s,t⟩

theorem miss (p : ¬ valid H E usual v) (e : v ≠ 0) :
    r H E usual u v ↔ u ≠ 0 ∧ (valid H E usual u ∨ u < v) :=
  ⟨bad_step p e,fun ⟨z,f⟩ => ⟨z,.inr (.inl ⟨⟨e,p⟩,f⟩)⟩⟩

theorem no_loop (u : Nat) : ¬ r H E usual u u := by
  intro h
  by_cases p : valid H E usual u
  · obtain ⟨_,_,_,q⟩ := p
    exact q.no_loop h
  · exact Nat.lt_irrefl u (((miss p h.1).mp h).2.resolve_left p)

theorem total (e : u ≠ v) : r H E usual u v ∨ r H E usual v u := by
  by_cases p : u = 0
  · subst u
    exact .inr (below_top H E usual (Ne.symm e))
  by_cases q : v = 0
  · subst v
    exact .inl (below_top H E usual e)
  by_cases f : valid H E usual u
  · by_cases d : valid H E usual v
    · obtain ⟨_,_,_,x⟩ := f
      obtain ⟨_,_,_,y⟩ := d
      exact x.compare y e
    · exact .inl ((miss d q).mpr ⟨p,.inl f⟩)
  · by_cases d : valid H E usual v
    · exact .inr ((miss f p).mpr ⟨q,.inl d⟩)
    · rcases Nat.lt_or_gt_of_ne e with h | h
      · exact .inl ((miss d q).mpr ⟨p,.inr h⟩)
      · exact .inr ((miss f p).mpr ⟨q,.inr h⟩)

theorem trans (f : r H E usual u v) (h : r H E usual v w) : r H E usual u w := by
  by_cases e : w = 0
  · subst w
    exact below_top H E usual f.1
  by_cases p : valid H E usual w
  · have q := p.down h
    have d := q.down f
    obtain ⟨_,_,_,x⟩ := d
    obtain ⟨_,_,_,y⟩ := q
    obtain ⟨_,_,_,z⟩ := p
    exact x.trans y z f h
  · refine (miss p e).mpr ⟨f.1,?_⟩
    by_cases q : valid H E usual v
    · exact .inl (q.down f)
    · have vw := ((miss p e).mp h).2.resolve_left q
      exact ((miss q h.1).mp f).2.imp_right (fun uv => Nat.lt_trans uv vw)

theorem strict (H : B 2) (E : B 4) : Strict (r H E usual) :=
  ⟨no_loop,trans,total⟩

end SetLogic.Line

/-! If column k is eventually accepted and its actual edge relation is a strict linear
order, the column contains an order-preserving and order-reflecting copy. Each edge
need only be detected at one time bound. The test need not be monotone in the bound. -/
namespace SetLogic.Line
open Test
variable {H : B 2} {E : B 4} {k x y n t : Nat} {R : Nat → Nat → Prop}

def Eventually (P : Nat → Prop) : Prop := ∃ b, ∀ t ≥ b, P t

theorem interval (n : Nat) (p : Nat → Nat → Prop)
    (h : ∀ x < n, Eventually (p x)) : Eventually (fun t => ∀ x < n, p x t) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨b,f⟩ := ih (fun x hx => h x (by omega))
    obtain ⟨d,e⟩ := h n (by omega)
    refine ⟨max b d,?_⟩
    intro t ht x hx
    by_cases a : x = n
    · subst x
      exact e t (by omega)
    · exact f t (by omega) x (by omega)

def Exact (E : B 4) (k : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ y x, R y x ↔ ∃ b, edge E usual k b y x

theorem Exact.forward (e : Exact E k R) (p : Strict R) (h : R y x) :
    leads E k y x := by
  obtain ⟨b,m⟩ := (e y x).mp h
  have nr : ∀ d, ¬ edge E usual k d x y := fun d q =>
    p.irrefl _ (p.trans h ((e x y).mpr ⟨d,q⟩))
  exact ⟨b,fun eq => p.irrefl _ (eq ▸ h),m,.inr (nr b),fun d _ => nr d⟩

theorem Exact.backward (e : Exact E k R) (h : leads E k y x) : R y x := by
  obtain ⟨b,_,m,_⟩ := h
  exact (e y x).mpr ⟨b,m⟩

theorem Exact.eventual (e : Exact E k R) (p : Strict R) (y x : Nat) :
    Eventually (fun t => R y x ↔ seen E usual k t y x) := by
  by_cases d : R y x
  · obtain ⟨b,q⟩ := e.forward p d
    exact ⟨b+1,fun _ h => ⟨fun _ => ⟨b,h,q⟩,fun _ => d⟩⟩
  · exact ⟨0,fun _ _ => ⟨fun h => False.elim (d h),fun h => e.backward h.forget⟩⟩

theorem Exact.squares (e : Exact E k R) (p : Strict R) (n : Nat) :
    Eventually (square E usual k n) := by
  obtain ⟨b,q⟩ := interval (n+1)
    (fun x t => ∀ y < n+1, R x y ↔ seen E usual k t x y)
    (fun x _ => interval (n+1) (fun y t => R x y ↔ seen E usual k t x y)
      (fun y _ => e.eventual p x y))
  refine ⟨b,?_⟩
  intro t ht
  have s := q t ht
  constructor
  · intro x hx y hy ne
    exact (p.total ne).imp (s x hx y hy).mp (s y hy x hx).mp
  · intro x hx y hy z hz a b
    exact (s x hx z hz).mp (p.trans ((s x hx y hy).mpr a) ((s y hy z hz).mpr b))

theorem build (h : header H usual k t) (d : square E usual k n t) :
    g H E usual k n t (joinNat k (joinNat n t)) := by
  have small := join_right k (joinNat n t)
  refine ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) small),rfl,join_left _ _,
    Nat.lt_trans (join_left _ _) small,Nat.lt_trans (join_right _ _) small,?_,h,d⟩
  intro i _ j _ s _ f
  obtain ⟨a,b⟩ := join_inj f.symm
  exact ⟨a,join_inj b⟩

theorem points (a : Eventually (header H usual k)) (p : Strict R) (e : Exact E k R) (x : Nat) :
    ∃ t, g H E usual k x t (joinNat k (joinNat x t)) := by
  obtain ⟨b,q⟩ := a
  obtain ⟨c,f⟩ := e.squares p x
  exact ⟨max b c,build (q _ (Nat.le_max_left _ _)) (f _ (Nat.le_max_right _ _))⟩

theorem copy (H : B 2) (E : B 4) (k : Nat) (R : Nat → Nat → Prop)
    (a : Eventually (header H usual k)) (p : Strict R) (e : Exact E k R) :
    ∃ f : Nat → Nat, (∀ x, f x ≠ 0) ∧ Function.Injective f ∧
      ∀ y x, R y x ↔ r H E usual (f y) (f x) := by
  let t := fun x => Classical.choose (points a p e x)
  let f := fun x => joinNat k (joinNat x (t x))
  have d : ∀ x, g H E usual k x (t x) (f x) := fun x => Classical.choose_spec (points a p e x)
  refine ⟨f,fun x => (d x).nonzero,?_,?_⟩
  · intro x y eq
    exact (join_inj (join_inj eq).2).1
  · intro y x
    rw [(d y).read (d x)]
    refine ⟨fun h => .inr ⟨rfl,.inr (e.forward p h)⟩,?_⟩
    rintro (h|⟨_,⟨rfl,h⟩|h⟩)
    · exact False.elim (Nat.lt_irrefl _ h)
    · exact False.elim (Nat.lt_irrefl _ h)
    · exact e.backward h

end SetLogic.Line

/-! Order, addition and triangular numbers on the internal numerical domain. Each
induction formula comes with a proof of definability. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def plus : PR 2 := .prec (.var 0) (inc (.var 1))
def tri : PR 1 := .prec .null (binary plus (.var 1) (inc (.var 0)))
def join : PR 2 := inc (binary plus (unary tri plus) (.var 1))

abbrev add (a : Algebra N) := a.apply₂ plus
abbrev triangle (a : Algebra N) := a.app tri
abbrev pair (a : Algebra N) := a.apply₂ join

theorem add_zero (a : Algebra N) (i : N) : a.add a.zero i = i := by
  unfold add apply₂ plus args
  rw [a.base, a.var]
  rfl
theorem add_succ (a : Algebra N) (i j : N) :
    a.add (a.succ i) j = a.succ (a.add i j) := by
  unfold add apply₂ plus args
  rw [a.step, a.run_inc, a.var]
  rfl
theorem tri_zero (a : Algebra N) : a.triangle a.zero = a.zero := by
  unfold triangle app tri single
  rw [a.base, a.null]
theorem tri_succ (a : Algebra N) (i : N) :
    a.triangle (a.succ i) = a.add (a.triangle i) (a.succ i) := by
  unfold triangle app tri single
  rw [a.step, a.run_binary, a.run_inc, a.var, a.var]
  rfl
theorem pair_formula (a : Algebra N) (i j : N) :
    a.pair i j = a.succ (a.add (a.triangle (a.add i j)) j) := by
  unfold pair apply₂ join
  rw [a.run_inc, a.run_binary, a.run_unary, a.var]
  rfl

namespace Tools
variable (t : Tools a lt)
include t

theorem lift {i j : N} (u : lt i j) : lt (a.succ i) (a.succ j) := by
  have h := t.below (i:=i) (j:=j) |>.mpr (.inl u)
  rcases t.linear (a.succ i) (a.succ j) with r|r|r
  · exact r
  · exact (t.irref j (t.inj r ▸ u)).elim
  · rcases t.below.mp r with q|q
    · exact (t.irref i (t.trans h q)).elim
    · subst i; exact (t.irref _ h).elim

theorem succ_lower {i j : N} (u : lt i j) : lt (a.succ i) j ∨ a.succ i = j := by
  rcases t.linear (a.succ i) j with v|v|v
  · exact .inl v
  · exact .inr v
  · rcases t.below.mp v with q|q
    · exact (t.irref _ (t.trans u q)).elim
    · subst j; exact (t.irref _ u).elim

theorem lt_succ (i : N) : lt i (a.succ i) := t.below.mpr (.inr rfl)

theorem next {p : N → N} (e : t.term p) : t.term (fun i => a.succ (p i)) := by
  have h := t.unary .next e
  simp only [app, a.next,single,cons_zero] at h
  exact h

theorem zero_add (i : N) : a.add i a.zero = i := by
  refine t.induction (P := fun j => a.add j a.zero = j)
    (t.equal (t.binary plus t.var (t.const _)) t.var) (a.add_zero _) ?_ i
  intro j h
  rw [a.add_succ, h]

theorem succ_add (i j : N) : a.add i (a.succ j) = a.succ (a.add i j) := by
  refine t.induction (P := fun x => a.add x (a.succ j) = a.succ (a.add x j))
    (t.equal (t.binary plus t.var (t.const _)) (t.next (t.binary plus t.var (t.const _))))
    (by rw [a.add_zero,a.add_zero]) ?_ i
  intro x h
  rw [a.add_succ, a.add_succ, h]

theorem comm (i j : N) : a.add i j = a.add j i := by
  refine t.induction (P := fun x => a.add x j = a.add j x)
    (t.equal (t.binary plus t.var (t.const _)) (t.binary plus (t.const _) t.var))
    (by rw [a.add_zero,t.zero_add]) ?_ i
  intro x h
  rw [a.add_succ,t.succ_add,h]

theorem add_lt (i : N) {j k : N} (e : lt j k) : lt (a.add i j) (a.add i k) := by
  refine t.induction (P := fun x => lt (a.add x j) (a.add x k))
    (t.lower (t.binary plus t.var (t.const _)) (t.binary plus t.var (t.const _)))
    (by rw [a.add_zero,a.add_zero]; exact e) ?_ i
  intro x h
  rw [a.add_succ, a.add_succ]
  exact t.lift h

theorem add_left (i j : N) : lt j (a.add i j) ∨ j = a.add i j := by
  rcases t.linear a.zero i with u|u|u
  · exact .inl (by simpa only [t.comm j a.zero,a.add_zero,t.comm j i] using t.add_lt j u)
  · rw [← u,a.add_zero]; exact .inr rfl
  · exact (t.least _ u).elim

end Tools

end Algebra
end SetLogic.PR

/-! Pairing strictly exceeds both coordinates, is injective and satisfies the
numerical recursion equations. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

namespace Tools
variable (t : Tools a lt)
include t

theorem tri_big (i : N) : lt i (a.triangle i) ∨ i = a.triangle i := by
  rcases t.cases i with rfl|⟨j,rfl⟩
  · rw [a.tri_zero]; exact .inr rfl
  · rw [a.tri_succ]; exact t.add_left _ _

theorem tri_lt {i j : N} (v : lt i j) : lt (a.triangle i) (a.triangle j) := by
  have d : ∀ u, ¬ lt i u ∨ lt (a.triangle i) (a.triangle u) := by
    refine t.induction (t.or (t.neg (t.lower (t.const i) t.var))
      (t.lower (t.const _) (t.unary tri t.var))) (.inl (t.least _)) ?_
    intro u h
    by_cases l : lt i (a.succ u)
    · right
      have step : lt (a.triangle u) (a.triangle (a.succ u)) := by
        rw [a.tri_succ,t.succ_add]
        exact t.below.mpr (by rw [t.comm _ u]; exact t.add_left _ _)
      rcases t.below.mp l with k|rfl
      · exact t.trans (h.resolve_left (fun bad => bad k)) step
      · exact step
    · exact .inl l
  exact (d j).resolve_left (fun bad => bad v)

theorem pair_right (i j : N) : lt j (a.pair i j) := by
  rw [a.pair_formula]
  exact t.below.mpr (t.add_left _ _)

theorem lower_if {i j k : N} (e : lt i j ∨ i = j) (l : lt j k) : lt i k := by
  rcases e with r|rfl
  · exact t.trans r l
  · exact l

theorem tri_pair (i j : N) : lt (a.triangle (a.add i j)) (a.pair i j) := by
  rw [a.pair_formula,t.comm (a.triangle _) j]
  exact t.below.mpr (t.add_left _ _)

theorem pair_left (i j : N) : lt i (a.pair i j) := by
  have u := t.lower_if (t.tri_big _) (t.tri_pair i j)
  rw [t.comm i j] at u
  exact t.lower_if (t.add_left j i) u

theorem pair_lt {i j k l : N} (h : lt (a.add i j) (a.add k l)) :
    lt (a.pair i j) (a.pair k l) := by
  have u : lt (a.pair i j) (a.triangle (a.succ (a.add i j))) ∨
      a.pair i j = a.triangle (a.succ (a.add i j)) := by
    rw [a.pair_formula,a.tri_succ,t.succ_add]
    rcases t.add_left i j with v|v
    · exact .inl (t.lift (t.add_lt _ v))
    · exact .inr (congrArg a.succ (congrArg (a.add _) v))
  apply t.lower_if u
  have b := t.tri_pair k l
  rcases t.succ_lower h with v|v
  · exact t.trans (t.tri_lt v) b
  · rw [v]; exact b

theorem eq_of_not {i j : N} (u : ¬lt i j) (v : ¬lt j i) : i = j :=
  ((t.linear i j).resolve_left u).resolve_right v

theorem add_cancel {i j : N} (k : N) (u : a.add k i = a.add k j) : i = j := by
  apply t.eq_of_not
  · intro h; have w := t.add_lt k h; rw [u] at w; exact t.irref _ w
  · intro h; have w := t.add_lt k h; rw [u] at w; exact t.irref _ w

theorem pair_inj {i j k l : N} (h : a.pair i j = a.pair k l) : i = k ∧ j = l := by
  have e : a.add i j = a.add k l := by
    apply t.eq_of_not
    · intro v; have c := t.pair_lt v; rw [h] at c; exact t.irref _ c
    · intro v; have c := t.pair_lt v; rw [h] at c; exact t.irref _ c
  rw [a.pair_formula,a.pair_formula,e] at h
  have v := t.add_cancel _ (t.inj h)
  subst l
  rw [t.comm i j,t.comm k j] at e
  exact ⟨t.add_cancel _ e,rfl⟩

def operations (a : Algebra N) (lt : N → N → Prop) (mark : N → N → Prop) :
    Test.Ops N := ⟨a.zero,a.succ,a.pair,lt,mark⟩

theorem law (mark : N → N → Prop) : Action.Law (operations a lt mark) where
  positive i j := by change a.pair i j ≠ a.zero; rw [a.pair_formula]; exact t.positive _
  inject := t.pair_inj
  start := by
    change a.pair a.zero a.zero = a.succ a.zero
    rw [a.pair_formula,a.add_zero,a.tri_zero,a.add_zero]
  left i := by
    change a.pair (a.succ i) a.zero = a.succ (a.pair a.zero i)
    rw [a.pair_formula,a.pair_formula,a.add_zero,t.zero_add,t.zero_add,a.tri_succ,t.succ_add]
  right i j := by
    change a.pair i (a.succ j) = a.succ (a.pair (a.succ i) j)
    rw [a.pair_formula,a.pair_formula,a.add_succ,t.succ_add i,t.succ_add]

end Tools

end Algebra
end SetLogic.PR
