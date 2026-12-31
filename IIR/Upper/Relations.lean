module

public import IIR.Upper.Coherence

@[expose] public section

set_option autoImplicit false

/-! The motives for proving symmetry and transitivity by induction on signatures read
only the numerical table. -/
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

theorem Basic.back {L : Relation A} (h : Basic v L) : Basic v (Back L) := by
  apply Seen.lam
  intro X s π _ x p
  apply Seen.lam
  intro Y t τ g y q
  exact ((h.any t).relation (p.map g) q).and ((h.any t).relation q (p.map g))

theorem Basic.follow {L : Relation A} (h : Basic v L) : Basic v (Follow L) := by
  apply Seen.lam
  intro X s π _ x p
  apply Seen.lam
  intro Y t τ g y q
  have b := p.map g
  have r := h.any t
  apply Seen.and (r.relation b q)
  apply Seen.all
  exact (r.down.relation q.down (Seen.new ..)).imp
    (r.down.relation b.down (Seen.new ..))

end
end Arithmetic

end IIR

/-! If the final level is closed under one step, its signature relation is a partial
equivalence relation contained in every definable pre-fixed point. -/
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

theorem signaturePer (q : Solid (machine f) T u) :
    Per (Sig (machine f) T u) := by
  have h : Basic (actual f) (Sig (machine f) T u) := series.basic.sigRel (Seen.packet ..)
  have s : Sound (machine f) T := series.checks.sound
  constructor
  · intro x y g
    refine (deriveSig series law h.back ?_ g).2
    intro x y t p
    exact ⟨q.2 _ _ (p.map fun _ _ => And.left),q.2 _ _ (p.rev s t)⟩
  intro x y z g r
  refine (deriveSig series law h.follow ?_ g).2 z r
  intro x y t p
  exact ⟨q.2 _ _ (p.map fun _ _ => And.left),fun z h =>
    q.2 _ _ (p.comp s t (unroll series law h).2)⟩

theorem signatureMin {v : Params (Digits M w)}
    (b : Basic (actual f) S) (h : Align (machine f) T S u v) (q : Solid (machine f) S v)
    {x y} (g : Sig (machine f) T u x y) : Sig (machine f) S v x y :=
  deriveSig series law (b.sigRel (Seen.packet ..))
    (fun i j _ a => q.2 i j (h.roll a)) g

end
end Table

end IIR

/-! A guarded test may use negative information. Once the guard holds, the test must
agree in both directions with its value at every later stage. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r : Run M w m} {P Q₀ : Predicate (Digits M w) → Prop}
variable {H : Digits M w → Predicate (Digits M w) → Prop}

variable {R : Predicate (Digits M w) → Prop}
variable (l : Limit r a)
include l

theorem Limit.check (p : Compact r a P)
    (fixed : ∀ {T S}, Stable m T S → P T → (Q₀ T ↔ Q₀ S)) :
    Compact r a (fun T => P T ∧ Q₀ T) where
  up j i h := ⟨p.up j i h.1,(fixed (r.keep (l.ordinal.lower j) i) h.1).mp h.2⟩
  early h := by
    obtain ⟨i,g,u⟩ := p.early h.1
    exact ⟨i,g,u,(fixed (r.keep l.ordinal g) u).mpr h.2⟩

theorem Limit.when (p : Compact r a P)
    (fixed : ∀ {T S}, Stable m T S → P T → (Q₀ T ↔ Q₀ S))
    (v : Compact r a R) : Compact r a (fun T => P T ∧ (Q₀ T → R T)) where
  up j i h := by
    refine ⟨p.up j i h.1,fun k => v.up j i (h.2 ?_)⟩
    exact (fixed (r.keep (l.ordinal.lower j) i) h.1).mpr k
  early h := by
    by_cases t : Q₀ (r.state a)
    · obtain ⟨i,g,u,w⟩ := (l.and p v).early ⟨h.1,h.2 t⟩
      exact ⟨i,g,u,fun _ => w⟩
    obtain ⟨i,g,u⟩ := p.early h.1
    exact ⟨i,g,u,fun v => False.elim (t ((fixed (r.keep l.ordinal g) u).mp v))⟩

open Arithmetic

theorem Limit.usable (u : Digits M w) : Compact r a (fun T => Usable m T u) where
  up j i h := Stable.usable (r.keep (l.ordinal.lower j) i) h
  early h := by
    have v : Compact r a (fun T => ∀ x y, Has m T u ∧ (Q m T u x y → TypeEq m T x y)) := by
      apply l.pairs _ (fun x y => l.guard u x y (l.types x y))
      intro D' M' w' v X s x y T b c t
      exact (t.badge (.fixed ..)).and ((t.rel (.fixed ..) b c).imp (t.types b c))
    obtain ⟨i,g,t⟩ := v.early (fun x y => ⟨h.1,h.2 x y⟩)
    exact ⟨i,g,(t u u).1,fun x y => (t x y).2⟩

theorem Limit.based (c : Params (Digits M w)) : Compact r a (fun T => Based m T c) :=
  l.and (l.usable _) (l.ready _ _)

end
end Table

end IIR

/-! Give uniform bounded tests for the full table and for the numerical relation it
defines. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

open Arithmetic

def Decoded (m : Machine A) (P : Predicate A → Prop) :=
  ∀ {D : Type} {M : SetLogic.Model D} {w : D} (v : View m M w), Basic v P

def Indexed (m : Machine A) (F : Predicate A → Relation A) :=
  ∀ {D : Type} {M : SetLogic.Model D} {w : D} (v : View m M w), Basic v F

def FixedAt (m : Machine A) (P : Predicate A → Prop) (F : Predicate A → Relation A) :=
  ∀ {T S}, Stable m T S → P T → F T = F S

theorem showCode (m : Machine A) (a : A) : Indexed m (fun T => Q m T a) := by
  intro D M w v
  apply Seen.lam
  intro X s π _ R h
  exact h.onCode (.fixed ..)

theorem showSig (m : Machine A) (c : Params A) : Indexed m (fun T => Sig m T c) := by
  intro D M w v
  apply Seen.lam
  intro X s π _ R h
  exact h.sigRel (.packet ..)

theorem showVals (m : Machine A) (c : Params A) (a j : A) :
    Indexed m (fun T => Vals m T c a j) := by
  intro D M w v
  apply Seen.lam
  intro X s π _ R h
  exact h.valRel (.packet ..) (.fixed ..) (.fixed ..)

end Table

end IIR

/-! Once the input domain is fixed, one use of bounded collection yields an early
stage satisfying all the program output requirements together. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r : Run M w m} {P Q₀ : Predicate (Digits M w) → Prop}
variable {H : Digits M w → Predicate (Digits M w) → Prop}

open Arithmetic
variable {U V : Predicate (Digits M w) → Relation (Digits M w)}
variable {c₀ : Params (Digits M w)}
namespace Limit
variable (l : Limit r a)
include l

theorem calls (guard : Decoded m P) (key : Indexed m U) (body : Indexed m V)
    (fixed : FixedAt m P U) (old : Compact r a P)
    (target : ∀ x y, Compact r a (fun T => V T x y)) (f g : Digits M w) :
    Compact r a (fun T => P T ∧ Calls m (U T) (V T) f g) := by
  have t : Compact r a (fun T => ∀ x y, P T ∧ (U T x y →
      LiftRel (V T) (m.ap f x) (m.ap g y))) := by
    apply l.pairs
    · intro D' M' w' v X s x y T e b u
      refine ((guard v).any s |>.use u).and
        ((((key v).any s).use u).relation e b |>.imp ?_)
      have h := ((body v).any s).use u
      unfold LiftRel
      repeat' first | apply Seen.act | apply Seen.relation | arithmetic_fact
    intro x y
    apply l.when old
    · intro T S k g
      rw [fixed k g]
    apply Compact.ex
    intro i
    apply Compact.ex
    intro j
    exact l.and (l.const _) (l.and (l.const _) (target i j))
  refine ⟨?_,?_⟩
  · intro i j h b p
    have w := t.up h b (fun x y => ⟨p.1,p.2 x y⟩)
    exact ⟨(w f g).1,fun x y => (w x y).2⟩
  intro p
  obtain ⟨i,g,w⟩ := t.early (fun x y => ⟨p.1,p.2 x y⟩)
  exact ⟨i,g,(w f f).1,fun x y => (w x y).2⟩

end Limit

end
end Table

end IIR

/-! Establish closure under all three signature constructors at a limit stage. The
recursive branch ranges over all related output functions. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r : Run M w m} {P Q₀ : Predicate (Digits M w) → Prop}
variable {H : Digits M w → Predicate (Digits M w) → Prop}

open Arithmetic
variable {U V : Predicate (Digits M w) → Relation (Digits M w)}
variable {c₀ : Params (Digits M w)}
namespace Limit
variable (l : Limit r a)
include l

variable (c₁ : Params (Digits M w))

theorem ordinaryHead (x y : Digits M w) : Compact r a (fun T =>
    Based m T c₁ ∧ Q m T c₁.small x y) :=
  l.check (l.based c₁) (fun {_ _} k h => by rw [(k h.1.1).2])

theorem recursiveHead (x y i j : Digits M w) : Compact r a (fun T =>
    (Based m T c₁ ∧ Q m T c₁.small x y) ∧ Pairs m T c₁ x i j) :=
  l.check (l.ordinaryHead c₁ x y)
    (fun {_ _} k h => by rw [(Stable.align k h.1).pairs h.2])

theorem argEarly (x y b d : Digits M w) : Compact r a (fun T =>
    (Based m T c₁ ∧ Q m T c₁.small x y) ∧ Calls m (Q m T x) (Sig m T c₁) b d) := by
  refine l.calls ?_ (showCode m x) (showSig m c₁) ?_ (l.ordinaryHead c₁ x y)
    (fun _ _ => l.fact _) b d
  · intro _ _ _ v
    apply Seen.lam
    intro _ _ _ _ T q
    exact (q.based (.packet ..)).and (q.rel (.fixed ..) (.fixed ..) (.fixed ..))
  intro T S k h
  exact (Stable.align k h.1).data h.2

theorem recEarly (x y i j b d : Digits M w) : Compact r a (fun T =>
    ((Based m T c₁ ∧ Q m T c₁.small x y) ∧ Pairs m T c₁ x i j) ∧
      Calls m (Vals m T c₁ x i) (Sig m T c₁) b d) := by
  refine l.calls ?_ (showVals m c₁ x i) (showSig m c₁) ?_ (l.recursiveHead c₁ x y i j)
    (fun _ _ => l.fact _) b d
  · intro _ _ _ v
    apply Seen.lam
    intro _ _ _ _ T q
    exact ((q.based (.packet ..)).and (q.rel (.fixed ..) (.fixed ..) (.fixed ..))).and
      (q.pairs (.packet ..) (.fixed ..) (.fixed ..) (.fixed ..))
  intro T S k h
  exact (Stable.align k h.1.1).vals h.1.2 h.2

end Limit
theorem Limit.solid {p} (l : Limit r a)
    (g : r.rules = base m p) (law : SupportsSig m p)
    (q : Based m (r.state a) c₀) : Solid m (r.state a) c₀ := by
  refine ⟨q,?_⟩
  intro x y h
  have issue {i x y} (e : M.mem i a) (t : SigStep m (r.state i) c₀ x y) :
      Sig m (r.state a) c₀ x y := by
    apply (r.extra l.ordinal _).mpr
    refine .inr ⟨_,e,?_⟩
    rw [g]
    exact (law.step ..).mpr t
  rcases h with ⟨x,b,y,d,rfl,rfl,k,z⟩|⟨x,b,y,d,rfl,rfl,k,z⟩|
    ⟨x,i,b,y,j,d,rfl,rfl,k,t,z⟩
  · obtain ⟨i,u,v⟩ := (l.based c₀).early q
    have c := Stable.align (r.keep l.ordinal u) v
    rw [← c.index] at k
    rw [← c.output k] at z
    exact issue u ⟨v,.inl ⟨x,b,y,d,rfl,rfl,k,z⟩⟩
  · obtain ⟨i,h,⟨v,o⟩,t⟩ := (l.argEarly c₀ x y b d).early ⟨⟨q,k⟩,z⟩
    exact issue h ⟨v,.inr (.inl ⟨x,b,y,d,rfl,rfl,o,t⟩)⟩
  obtain ⟨i',h,⟨⟨v,o⟩,g⟩,u⟩ := (l.recEarly c₀ x y i j b d).early ⟨⟨⟨q,k⟩,t⟩,z⟩
  exact issue h ⟨v,.inr (.inr ⟨x,i,b,y,j,d,rfl,rfl,o,g,u⟩)⟩

end
end Table

end IIR
