module

public import IIR.Beth.Semantics

@[expose] public section

set_option autoImplicit false

/-! Induct over all rules of SetLogic.Deriv. Cuts may use arbitrary formulas, and
quantifiers may take new names at later positions. -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

namespace Diagram
variable {Γ Δ : Seq n} {A B : F n} {T : AxSet} {d : Diagram M}

theorem sound (a : d.Honors T) (p : SetLogic.Deriv T Γ) : d.Sound Γ := by
  induction p with
  | init A =>
    intro w ρ h
    have u : (d.val (neg A)).deny.atW ρ := h.tail.head
    rw [opposite,involution] at u
    exact clash (P := d.val A) h.head u
  | @ax _ C c =>
    intro w ρ h
    refine clash (P := d.val (embed C)) h.head ?_
    unfold embed
    rw [renamed]
    exact a c (ρ ∘ Fin.elim0)
  | sub s _ h =>
    intro w ρ e
    exact h ρ (e.select s)
  | cut A _ _ h g =>
    intro w ρ e
    have t : d.Holds ρ (neg A) := Sound.take g e
    unfold Holds at t
    rw [opposite] at t
    exact h ρ (e.more t)
  | @and _ A B _ _ _ h g =>
    intro w ρ e
    exact clash (P := (d.val A).meet (d.val B)) e.head ⟨h.take e.tail,g.take e.tail⟩
  | @or _ A B _ _ h =>
    intro w ρ e
    have k : ((d.val A).deny.meet (d.val B).deny).atW ρ :=
      (denyDeny _ ρ).mp e.head
    exact h ρ ((e.tail.more k.2).more k.1)
  | @all _ A _ _ h =>
    intro w ρ e
    refine clash (P := (d.val A).each) e.head ?_
    intro v b x
    exact h.take ((e.tail.push b).weaken x)
  | ex A x _ h =>
    intro w ρ e
    have r := (d.replace A x).mp (h.take e.tail)
    exact clash (P := (d.val A).someAt) e.head (pack _ (ρ x) r)
  | fresh _ h =>
    intro w ρ e
    exact h _ (e.weaken (M.seed w))

theorem transfer (h : d.Honors T) {C : F 0} (p : Provable T C) (e : M.Env 0 w) :
    d.Holds e C :=
  Sound.one (sound h p) e

end Diagram
end Beth

end IIR

/-! Unfold negation, implication, bounded universal quantification and universal
closure. Implication must hold at every reachable position. -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

namespace Diagram
variable {Γ Δ : Seq n} {A B : F n} {T : AxSet} {d : Diagram M}

theorem applyAt (e : d.Holds ρ (imp A B)) (t : d.Holds ρ A) : d.Holds ρ B := by
  unfold Holds imp at e
  rw [val, opposite] at e
  apply (d.val B).stable
  intro v a r
  exact e a ⟨(denyDeny _ _).mpr ((d.val A).push a t),r⟩

theorem imply (f : ∀ {v} (a : M.Map w v), d.Holds (M.move a ρ) A → d.Holds (M.move a ρ) B) :
    d.Holds ρ (imp A B) := by
  unfold Holds imp
  rw [val,opposite]
  intro v a p
  exact clash (P := d.val B) p.2 (f a ((denyDeny _ _).mp p.1))

theorem stronger (a : M.Map w v) (p : d.Holds ρ A) : d.Holds (M.move a ρ) A :=
  (d.val A).push a p

theorem allAt {B : F (n+1)} (e : d.Holds ρ (.all B)) (x : M.D w) :
    d.Holds (cons x ρ) B := every (d.val B) e x

def Pair (x y : M.D w) : M.Env 2 w := cons x (fun _ => y)
def Has (d : Diagram M) (x y : M.D w) := d.mem.atW (Pair x y)

theorem lookup (ρ : M.Env n w) (x y : Fin n) :
    d.Holds ρ (.mem x y) ↔ d.Has (ρ x) (ρ y) := by
  have e : ρ ∘ two x y = Pair (ρ x) (ρ y) := by
    funext i
    cases i using Fin.cases <;> rfl
  change d.mem.atW (ρ ∘ two x y) ↔ _
  rw [e]
  rfl

theorem ship (a : M.Map w v) {x y : M.D w} (h : d.Has x y) :
    d.Has (M.send a x) (M.send a y) := by
  have e := d.mem.push a h
  rw [Pair, insert] at e
  exact e

theorem read {B : F (n+1)} {x : Fin n} (e : d.Holds ρ (ball x B)) (u : M.D w)
    (p : d.Has u (ρ x)) : d.Holds (cons u ρ) B := by
  have k : d.Holds ρ (.all (imp (.mem 0 x.succ) B)) := e
  refine applyAt (A := .mem 0 x.succ) ?_ ((lookup (cons u ρ) 0 x.succ).mpr p)
  exact allAt (d := d) (B := imp (.mem 0 x.succ) B) (ρ := ρ) k u

theorem bounded {B : F (n+1)} {x : Fin n}
    (f : ∀ {v} (a : M.Map w v) (u : M.D v), d.Has u (M.send a (ρ x)) →
      d.Holds (cons u (M.move a ρ)) B) : d.Holds ρ (ball x B) := by
  change d.Holds ρ (.all (imp (.mem 0 x.succ) B))
  intro v a u
  apply imply
  intro z b h
  rw [insert, ← past]
  have p := (lookup _ _ _).mp h
  change d.Has (M.send b u) (M.send b (M.send a (ρ x))) at p
  exact f (M.comp a b) _ (by rw [M.path]; exact p)

theorem openAll (e : d.Holds (w := w) Fin.elim0 (close A)) (σ : M.Env n w) :
    d.Holds σ A := by
  induction n with
  | zero =>
    have : σ = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [this]
    exact e
  | succ n ih =>
    let r := fun i : Fin n => σ i.succ
    have k : d.Holds (cons (σ 0) r) A := allAt (d := d) (B := A) (ρ := r) (ih (A := .all A) e r) (σ 0)
    have p : cons (σ 0) r = σ := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [p] at k
    exact k

end Diagram
end Beth

end IIR

/-! Coordinatewise equivalence preserves every formula. At a quantifier we need
reflexivity for the new name only at the extension where it is introduced. -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

structure EqualityLaw (d : Diagram M) where
  rel : ∀ {w}, M.D w → M.D w → Prop
  self : ∀ {w} (x : M.D w), rel x x
  push : ∀ {w v} (a : M.Map w v) {x y}, rel x y → rel (M.send a x) (M.send a y)
  mem : ∀ {w} {x y x' y' : M.D w}, rel x x' → rel y y' → (d.Has x y ↔ d.Has x' y')
  ad : ∀ {w} {x y : M.D w}, rel x y →
    (d.ad.atW (fun _ => x) ↔ d.ad.atW (fun _ => y))

namespace EqualityLaw

variable {d : Diagram M} (e : EqualityLaw d) {P Q : M.Truth n}

def Respects (P : M.Truth n) : Prop :=
  ∀ ⦃w : M.World⦄ {ρ σ : M.Env n w}, (∀ i, e.rel (ρ i) (σ i)) → (P.atW ρ ↔ P.atW σ)

theorem deny (p : e.Respects P) : e.Respects P.deny := by
  intro w ρ σ h
  exact ⟨fun k _ a t => k a ((p (fun i => e.push a (h i))).mpr t),
         fun k _ a t => k a ((p (fun i => e.push a (h i))).mp t)⟩

theorem meet (p : e.Respects P) (q : e.Respects Q) : e.Respects (P.meet Q) :=
  fun {_ _ _} h => and_congr (p h) (q h)

theorem each {P : M.Truth (n+1)} (p : e.Respects P) : e.Respects P.each := by
  intro w ρ σ h
  have sub : ∀ {v} (a : M.Map w v) (x : M.D v),
      P.atW (cons x (M.move a ρ)) ↔ P.atW (cons x (M.move a σ)) := by
    intro v a x
    apply p
    intro i
    cases i using Fin.cases
    · exact e.self x
    · exact e.push a (h _)
  exact ⟨fun k _ a x => (sub a x).mp (k a x),fun k _ a x => (sub a x).mpr (k a x)⟩

theorem atomic (i j : Fin n) : e.Respects ((d.mem).subst (two i j)) := by
  intro w ρ σ h
  exact (Diagram.lookup ρ i j).trans
    ((e.mem (h i) (h j)).trans (Diagram.lookup σ i j).symm)

theorem formula (A : F n) : e.Respects (d.val A) := by
  induction A with
  | mem x y => exact e.atomic x y
  | nmem x y => exact e.deny (e.atomic x y)
  | ad x => exact fun {_ _ _} h => e.ad (h x)
  | nad x => exact e.deny (P := d.ad.subst (fun _ => x)) (fun {_ _ _} h => e.ad (h x))
  | and _ _ p q => exact e.meet p q
  | or _ _ p q => exact e.deny (e.meet (e.deny p) (e.deny q))
  | all _ p => exact e.each p
  | ex _ p => exact e.deny (e.each (e.deny p))

end EqualityLaw
end Beth

end IIR
