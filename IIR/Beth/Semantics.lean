module

public import IIR.Upper.External

@[expose] public section

set_option autoImplicit false

/-! The external semantics allows contexts to grow and the domain of names to vary.
Stopping can mean that the object calculus derives a particular accessibility
judgement. -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

structure Frame where
  World : Type 1
  D : World → Type
  Map : World → World → Type 1
  stay : ∀ {w}, Map w w
  comp : ∀ {w v u}, Map w v → Map v u → Map w u
  send : ∀ {w v}, Map w v → D w → D v
  here : ∀ {w} (x : D w), send stay x = x
  path : ∀ {w v u} (a : Map w v) (b : Map v u) (x : D w),
    send (comp a b) x = send b (send a x)
  stop : World → Prop
  keep : ∀ {w v}, Map w v → stop w → stop v
  seed : ∀ w, D w

namespace Frame
variable {M : Frame} {w v u : M.World}
abbrev Env (M : Frame) (n : Nat) (w : M.World) := Fin n → M.D w
def move (M : Frame) {w v} (a : M.Map w v) (ρ : M.Env n w) : M.Env n v :=
  fun i => M.send a (ρ i)

theorem still (ρ : M.Env n w) : M.move M.stay ρ = ρ := funext fun i => M.here (ρ i)
theorem past (a : M.Map w v) (b : M.Map v u) (ρ : M.Env n w) :
    M.move (M.comp a b) ρ = M.move b (M.move a ρ) :=
  funext fun i => M.path a b (ρ i)
theorem insert (a : M.Map w v) (ρ : M.Env n w) (x : M.D w) :
    M.move a (cons x ρ) = cons (M.send a x) (M.move a ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

abbrev Pred (M : Frame) (n : Nat) := {w : M.World} → M.Env n w → Prop
def Not (M : Frame) (P : M.Pred n) : M.Pred n :=
  fun {w} ρ => ∀ {v} (a : M.Map w v), P (M.move a ρ) → M.stop v

structure Truth (M : Frame) (n : Nat) where
  atW : M.Pred n
  push : ∀ {w v} (a : M.Map w v) {ρ : M.Env n w}, atW ρ → atW (M.move a ρ)
  stable : ∀ {w} {ρ : M.Env n w}, M.Not (M.Not atW) ρ → atW ρ

namespace Truth
variable {P Q : M.Truth n} {ρ : M.Env n w}

theorem clash (p : M.Not P.atW ρ) (t : P.atW ρ) : M.stop w :=
  p M.stay (by rw [still]; exact t)

theorem notMove (P : M.Pred n) (a : M.Map w v) (p : M.Not P ρ) :
    M.Not P (M.move a ρ) := by
  intro u b h
  exact p (M.comp a b) (by rw [past]; exact h)

def deny (P : M.Truth n) : M.Truth n where
  atW := M.Not P.atW
  push := by intro w v a ρ h; exact notMove P.atW a h
  stable := by
    intro w ρ h v a r
    exact h a (fun b k => clash (P := P) k (P.push b r))

theorem denyDeny (P : M.Truth n) (ρ : M.Env n w) :
    P.deny.deny.atW ρ ↔ P.atW ρ :=
  ⟨P.stable,fun t {_} a k => clash (P := P) k (P.push a t)⟩

end Truth
end Frame

end Beth

end IIR

/-! Truth is stable relative to stopping. Since an extension may introduce names,
universal quantification ranges over the full name domain at every successor. -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

namespace Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

def meet (P Q : M.Truth n) : M.Truth n where
  atW ρ := P.atW ρ ∧ Q.atW ρ
  push := by
    intro w v a ρ h
    exact ⟨P.push a h.1,Q.push a h.2⟩
  stable := by
    intro w ρ h
    constructor
    · exact P.stable fun a r => h a fun b t => r b t.1
    · exact Q.stable fun a r => h a fun b t => r b t.2

def join (P Q : M.Truth n) : M.Truth n := (P.deny.meet Q.deny).deny

def each (P : M.Truth (n+1)) : M.Truth n where
  atW := fun {w} ρ => ∀ {v} (a : M.Map w v) (x : M.D v), P.atW (cons x (M.move a ρ))
  push := by
    intro w v a ρ h u b x
    rw [← past]
    exact h (M.comp a b) x
  stable := by
    intro w ρ h v a x
    apply P.stable
    intro u b r
    refine h (M.comp a b) ?_
    intro y c e
    have t := e M.stay (M.send c (M.send b x))
    rw [still, past] at t
    apply r c
    rw [insert, insert]
    exact t

def someAt (P : M.Truth (n+1)) : M.Truth n := P.deny.each.deny

theorem every (P : M.Truth (n+1)) (e : P.each.atW ρ) (x : M.D w) :
    P.atW (cons x ρ) := by
  have t := e M.stay x
  rw [still] at t
  exact t

theorem pack (P : M.Truth (n+1)) (x : M.D w) (e : P.atW (cons x ρ)) :
    P.someAt.atW ρ := by
  intro v a h
  have t := P.push a e
  rw [insert] at t
  exact clash (P := P) (every _ h (M.send a x)) t

theorem equal {P Q : M.Truth n}
    (h : ∀ {w : M.World} (ρ : M.Env n w), P.atW ρ ↔ Q.atW ρ) : P = Q := by
  cases P
  cases Q
  congr 1
  funext w ρ
  exact propext (h ρ)

theorem involution (P : M.Truth n) : P.deny.deny = P := equal (denyDeny P)
theorem negAnd (P Q : M.Truth n) : P.deny.join Q.deny = (P.meet Q).deny := by
  unfold join
  rw [involution,involution]
theorem negOr (P Q : M.Truth n) : P.deny.meet Q.deny = (P.join Q).deny :=
  (involution _).symm
theorem negAll (P : M.Truth (n+1)) : P.deny.someAt = P.each.deny := by
  unfold someAt
  rw [involution]
theorem negEx (P : M.Truth (n+1)) : P.deny.each = P.someAt.deny :=
  (involution _).symm

end Frame.Truth
end Beth

end IIR

/-! Rename the finitely many variables of a stable predicate. A change of base
transports every old name, while newly bound variables range over the new domain. -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

namespace Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

def subst (P : M.Truth m) (f : Ren m n) : M.Truth n where
  atW ρ := P.atW (ρ ∘ f)
  push := by
    intro w v a ρ h
    exact P.push (ρ := ρ ∘ f) a h
  stable := by
    intro w ρ h
    apply P.stable
    intro v a k
    exact h a k

theorem substSubst (P : M.Truth k) (g : Ren k m) (f : Ren m n) :
    (P.subst g).subst f = P.subst (f ∘ g) := rfl
theorem substDeny (P : M.Truth m) (f : Ren m n) :
    P.deny.subst f = (P.subst f).deny := rfl
theorem substMeet (P Q : M.Truth m) (f : Ren m n) :
    (P.meet Q).subst f = (P.subst f).meet (Q.subst f) := rfl
theorem substJoin (P Q : M.Truth m) (f : Ren m n) :
    (P.join Q).subst f = (P.subst f).join (Q.subst f) := rfl
theorem shift (x : M.D v) (a : M.Map w v) (f : Ren m n) :
    cons x (M.move a ρ) ∘ up f = cons x (M.move a (ρ ∘ f)) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem substEach (P : M.Truth (m+1)) (f : Ren m n) :
    P.each.subst f = (P.subst (up f)).each := by
  apply equal
  intro w ρ
  constructor
  · intro h v a x
    change P.atW (cons x (M.move a ρ) ∘ up f)
    rw [shift]
    exact h a x
  · intro h v a x
    change P.atW (cons x (M.move a (ρ ∘ f)))
    rw [← shift]
    exact h a x

theorem substSome (P : M.Truth (m+1)) (f : Ren m n) :
    P.someAt.subst f = (P.subst (up f)).someAt := by
  unfold someAt
  rw [substDeny,substEach,substDeny]

end Frame.Truth
end Beth

end IIR

/-! Interpret the syntax of SetLogic, including polarity, ad and variable
substitution. Each model supplies its own interpretation of ad. -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

structure Diagram (M : Frame) where
  mem : M.Truth 2
  ad : M.Truth 1

def two (x y : Fin n) : Ren 2 n := cons x (fun _ => y)
theorem pairSub (f : Ren m n) (x y : Fin m) : f ∘ two x y = two (f x) (f y) := by
  funext i
  cases i using Fin.cases <;> rfl

namespace Diagram
variable (d : Diagram M)

def val : {n : Nat} → F n → M.Truth n
  | _, .mem x y => d.mem.subst (two x y)
  | _, .nmem x y => (d.mem.subst (two x y)).deny
  | _, .ad x => d.ad.subst (fun _ => x)
  | _, .nad x => (d.ad.subst (fun _ => x)).deny
  | _, .and A B => (val A).meet (val B)
  | _, .or A B => (val A).join (val B)
  | _, .all A => (val A).each
  | _, .ex A => (val A).someAt

theorem opposite (A : F n) : d.val (neg A) = (d.val A).deny := by
  induction A with
  | mem | ad => rfl
  | nmem | nad => exact (involution _).symm
  | and _ _ h k => simp only [neg,val,h,k,negAnd]
  | or _ _ h k => simp only [neg,val,h,k,negOr]
  | all _ h => simp only [neg,val,h,negAll]
  | ex _ h => simp only [neg,val,h,negEx]

theorem renamed (f : Ren m n) (A : F m) : d.val (ren f A) = (d.val A).subst f := by
  induction A generalizing n with
  | mem | nmem => simp only [ren,val,substDeny,substSubst,pairSub]
  | ad | nad => rfl
  | and _ _ h k => simp only [ren,val,substMeet,h,k]
  | or _ _ h k => simp only [ren,val,substJoin,h,k]
  | all _ h => simp only [ren,val,substEach,h]
  | ex _ h => simp only [ren,val,substSome,h]

abbrev Holds (ρ : M.Env n w) (A : F n) := (d.val A).atW ρ

theorem replace (A : F (n+1)) (x : Fin n) :
    d.Holds ρ (inst A x) ↔ d.Holds (cons (ρ x) ρ) A := by
  have e : ρ ∘ cons x id = cons (ρ x) ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold Holds inst
  rw [renamed]
  exact iff_of_eq (congrArg (fun t => (d.val A).atW t) e)

end Diagram

end Beth

end IIR

/-! A refutation of a sequent persists at every successor. For a single conclusion,
ruling out refutation gives double denial, from which stability recovers truth. -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

namespace Diagram
variable {Γ Δ : Seq n} {A B : F n} {T : AxSet} {d : Diagram M}

def Refute (d : Diagram M) (ρ : M.Env n w) (Γ : Seq n) :=
  ∀ ⦃A : F n⦄, A ∈ Γ → (d.val A).deny.atW ρ

def Sound (d : Diagram M) (Γ : Seq n) :=
  ∀ {w} (ρ : M.Env n w), d.Refute ρ Γ → M.stop w

def Honors (d : Diagram M) (T : AxSet) :=
  ∀ ⦃A : F 0⦄, T A → ∀ ⦃w : M.World⦄ (ρ : M.Env 0 w), d.Holds ρ A

theorem Refute.head (e : d.Refute ρ (A :: Γ)) : (d.val A).deny.atW ρ :=
  e List.mem_cons_self
theorem Refute.tail (e : d.Refute ρ (A :: Γ)) : d.Refute ρ Γ :=
  fun _ h => e (List.mem_cons_of_mem _ h)
theorem Refute.more (e : d.Refute ρ Γ) (h : (d.val A).deny.atW ρ) :
    d.Refute ρ (A :: Γ) := by
  intro C c
  cases List.mem_cons.mp c with
  | inl p => exact p.symm ▸ h
  | inr p => exact e p

theorem Refute.push (e : d.Refute ρ Γ) (a : M.Map w v) : d.Refute (M.move a ρ) Γ :=
  fun C p => (d.val C).deny.push a (e p)

theorem Refute.weaken (e : d.Refute ρ Γ) (x : M.D w) :
    d.Refute (cons x ρ) (SetLogic.lift Γ) := by
  intro B h
  obtain ⟨C,p,rfl⟩ := List.mem_map.mp h
  unfold wk
  rw [renamed]
  exact e p

theorem Refute.select (e : d.Refute ρ Δ) (s : Γ ⊆ Δ) : d.Refute ρ Γ :=
  fun _ p => e (s p)

theorem Sound.take (h : d.Sound (A :: Γ)) (e : d.Refute ρ Γ) : d.Holds ρ A :=
  (d.val A).stable fun a p => h _ ((e.push a).more p)

theorem evacuate (d : Diagram M) (ρ : M.Env n w) : d.Refute ρ [] := by
  intro A a
  cases a

theorem Sound.one (h : d.Sound [A]) (ρ : M.Env n w) : d.Holds ρ A :=
  h.take (evacuate d ρ)

end Diagram
end Beth

end IIR
