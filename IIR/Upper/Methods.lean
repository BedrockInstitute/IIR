module

public import IIR.Upper.Elimination

@[expose] public section

set_option autoImplicit false

/-! Assemble a dependent function on the whole branch family from the elimination
values at individual genuine branches. The three index functions may differ. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable {P P' W W' H₁ H₂ : A}

variable {run : Runs A}
namespace ReadyRuns
variable (h : ReadyRuns m T c p sh P H₁ run U n)
include h

theorem branches (d : Covers m S p (eliminate m T c sh P H₁ run))
    (e : Extends m S T) (ha : Has m S a)
    (v : Many m S (Node m S p) a j x y)
    (k₁ : Pairs m T c a j j') (k₂ : Pairs m T c a j i)
    (q : ResultMap m j x P b)
    (h₁ : ResultMap m j' x g l) (h₂ : ResultMap m i y g' r)
    (b₁ : run.used g) (b₂ : run.used g') (ty : Has m T (arrow m a b)) :
    Q m T (arrow m a b) l r := by
  rw [(h.point.origin.correct.product a b ty).2]
  intro f f' t
  obtain ⟨z,j₀,j₁,o₁,p₁⟩ := k₁ _ _ ((h.point.sound (e.stable ha).1).left t)
  obtain ⟨z',j₂,j₃,o₂,p₂⟩ := k₂ _ _ t
  obtain rfl := Option.some.inj (j₃.symm.trans j₁)
  rw [← (e.stable ha).2] at t
  obtain ⟨z₀,j₄,u,w,x₀,y₀,rs⟩ := v _ _ t
  obtain rfl := Option.some.inj (j₄.symm.trans j₁)
  rw [h₁ _ _ _ o₁ x₀,h₂ _ _ _ o₂ y₀]
  have out := d.2.2 _ _ _ rs _ _ _ _ p₁ p₂ b₁ b₂
  unfold Fiber
  rw [q _ _ _ j₁ x₀]
  exact out

end ReadyRuns

end Table

end IIR

/-! Pass the recomputed decoding function to the continuation signature. Use pointwise
equality only on genuine branches with an index. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable {P P' W W' H₁ H₂ : A}

variable {run : Runs A}
namespace ReadyRuns
variable (h : ReadyRuns m T c p sh P H₁ run U n)
include h

omit h in
theorem varyRight (k : Pairs m T c a j j')
    (f : Vals m T c a j (V m p.root x) (V m r y))
    (l : Version m r j' y w) :
    Vals m T c a j (V m p.root x) w := by
  intro u v e
  obtain ⟨_,_,_,i,_⟩ := k _ _ e
  rw [l _ _ i]
  exact f u v e

theorem versions (u : Q m T c.small a a') (k : Pairs m T c a j j')
    (v : Many m T (Node m T p) a j x y)
    (g : Sig m T c p.root r) (w' : Version m r j' x w) :
    Vals m T c a j (V m p.root x) w :=
  varyRight k (h.bridge.first.vary h.bridge.decoding (.same ..)
    (h.bridge.inPlace u).1 v g (h.bridge.first.values u k)) w'

theorem rightVersion (u : Q m T c.small a a') (k : Pairs m T c a j j')
    (v : Many m T (Node m T p) a j x y)
    (g : Sig m T c p.root r) (w' : Version m r j' y w) :
    Vals m T c a j (V m p.root x) w :=
  varyRight k (h.bridge.first.children h.bridge.decoding (.same ..)
    (h.bridge.inPlace u).1 v h.bridge.first.root g) w'

omit h in
theorem next {C : Relation A} (c : Calls m C R b b')
    (d : C x y) (t : m.ap b x = some w) : ∃ v, m.ap b' y = some v ∧ R w v := by
  obtain ⟨u,v,r,s,h⟩ := c _ _ d
  obtain rfl := Option.some.inj (t.symm.trans r)
  exact ⟨_,s,h⟩

end ReadyRuns

end Table

end IIR

/-! Pair the branch function with the evidence for the continuation obtained by
induction. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable {P P' W W' H₁ H₂ : A}

variable {run : Runs A}
namespace ReadyRuns
variable (h : ReadyRuns m T c p sh P H₁ run U n)
include h

omit h in
theorem satisfy (t : Has m T (sum m a b)) (k : Checks m U n T)
    (q : Q m T a x y) {l r : Option A}
    (d : LiftRel (Fiber m T b x) l r) :
    LiftRel (Through m T (some (sum m a b))) (l.map (m.pair x)) (r.map (m.pair y)) := by
  obtain ⟨v,w,rfl,rfl,p⟩ := d
  simp only [Option.map_some,lifted,(Describes.self t).through,
    (k.origin.correct.sigma a b t).2]
  exact ⟨_,_,_,_,rfl,rfl,q,p⟩

theorem continuation (v : Many m T (Node m T p) a j x y)
    (w : Pay m T p t z f' g')
    (i : m.ap b (V m p.root x) = some t)
    (u : Sig m T c (recAt m a j b) (recAt m a j b))
    (e : ∀ o, ∃ v, Version m p.root j x v ∧
      ∀ s, m.ap b v = some s → m.ap l o = runAt m sh H₁ s z f') :
    Fiber m T l r = Hyp m T sh H₁ t z f' := by
  obtain ⟨a',j',b',q,k,p₀,d⟩ := headRec (h.bridge.first.look u)
  obtain ⟨rfl,rfl,rfl⟩ := (show a = a' ∧ j = j' ∧ b = b' by simpa [recAt,markEq,pairEq] using q)
  obtain ⟨vl,el,apply₀⟩ := e r
  obtain ⟨s,app,o⟩ := next d (h.versions k p₀ v h.bridge.first.root el) i
  have pos := (h.bridge.decoding.2.1 _ _ _ _ w _ _ o o).1
  rw [h.fixed _ _ _ _ _ _ o pos w]
  unfold Fiber Hyp Through
  rw [apply₀ _ app]

end ReadyRuns

end Table

end IIR

/-! At a recursive field the two sides may use different traversal programs and
different representatives of the continuation signature. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable {P P' W W' H₁ H₂ : A}

variable {run : Runs A}
namespace ReadyRuns
variable (h : ReadyRuns m T c p sh P H₁ run U n)
include h

theorem recursive (d : Covers m S p (eliminate m T c sh P H₁ run))
    (e : Extends m S T) (ha : Has m S a)
    (v : Many m S (Node m S p) a j x y)
    (t : m.ap b (V m p.root x) = some w) (q : Pay m S p w z f' g') :
    Mapped m T c sh H₁ run (recAt m a j b) z (m.pair x f') (m.pair y g') := by
  intro t₁ t₂ i k u v' h₁ h₂ x₁ y₁
  obtain ⟨r₁,g₁,o₁,m₁,l⟩ := h.valid.maps _ x₁
  obtain ⟨r₂,g₂,o₂,m₂,r⟩ := h.valid.maps _ y₁
  have a₀ := h.bridge.first.signatures.left h₁
  obtain ⟨a₁,j₁,b₁,rfl,q₁,k₁,c₁⟩ := headRec (h.bridge.first.look h₁)
  obtain ⟨a₂,j₂,b₂,rfl,q₂,k₂,c₂⟩ := headRec (h.bridge.first.look h₂)
  obtain ⟨d₀,l₀,p₀,s₀,z₀⟩ := h.program.recField a j b z x f'
  obtain ⟨d₁,l₁,s₁,z₁,e₁⟩ := l.recField a₁ j₁ b₁ i x f'
  obtain ⟨d₂,l₂,s₂,z₂,e₂⟩ := r.recField a₂ j₂ b₂ k y g'
  have v₀ : Many m T (Node m T p) a j x y :=
    v.map (e.stable ha).2 (fun _ _ _ => e.grows)
  obtain ⟨w₁,i₁,r₁⟩ := next c₁ (h.versions q₁ k₁ v₀ o₁ z₁) t
  obtain ⟨w₂,i₂,r₂⟩ := next c₂ (h.rightVersion q₂ k₂ v₀ o₂ z₂) t
  have pa : Pay m T p w z f' g' := e.grows q
  have pc := h.bridge.closed.2.1 _ _ _ _
    (.inr ⟨_,_,_,_,_,rfl,rfl,.inr ⟨_,_,_,rfl,(e.stable ha).1,v₀,t⟩,pa⟩)
  have ty := h.typed _ _ _ _ _ a₀ pc p₀
  have pair := h.point.origin.correct.sigma _ _ ty
  have bs := h.branches d e ha v k₁ k₂ s₀ s₁ s₂ m₁ m₂ pair.1.1.1
  rw [Hyp,p₀,e₁ _ i₁,e₂ _ i₂]
  apply satisfy ty h.point bs
  rw [h.continuation v₀ pa t a₀ z₀]
  exact d.2.1 _ _ _ _ q _ _ _ _ _ _ r₁ r₂ x₁ y₁

end ReadyRuns

end Table

end IIR

/-! Joint induction step for elimination and the induction hypotheses. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable {P P' W W' H₁ H₂ : A}

variable {run : Runs A}
namespace ReadyRuns
variable (h : ReadyRuns m T c p sh P H₁ run U n)
include h

theorem step (d : Covers m S p (eliminate m T c sh P H₁ run))
    (e : Extends m S T) : Needed m S p (eliminate m T c sh P H₁ run) := by
  refine ⟨fun _ _ => True.intro,?_,fun _ _ _ => h.node d e⟩
  intro t z x y v
  rcases v with ⟨i,o,rfl,_⟩|⟨x,y,k,l,w,rfl,rfl,u,q⟩
  · exact h.stop
  rcases u with ⟨a,b,rfl,_,u,t⟩|⟨a,j,b,rfl,v,u,t⟩
  · exact h.argument (e.grows u) t (d.2.1 _ _ _ _ q)
  exact h.recursive d e v u t q

end ReadyRuns

end Table

end IIR

/-! The joint induction needs only five actual program codes as additional numerical
parameters. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

open Realize IIR.Ordinary
variable {o b₀ : X → Option A} {E F : X → A} {p : X → Key A}
variable {sh : Shape} {D₀ : X → Relation A}

set_option maxHeartbeats 900000 in
theorem Basic.eliminate {T : Predicate A} (q : Basic v T) (c : Params A)
    (sh : Shape) (P H : A) (u : Runs A) :
    MotiveOK v (Table.eliminate m T c sh P H u) := by
  unfold MotiveOK Table.eliminate
  refine ⟨?_,?_,?_⟩
  · apply seen1
    intro X s x _
    exact Seen.truth ..
  · apply seen4
    intro X s a b c' d l o k h
    have i := q.any s
    change Seen v s (fun t => Mapped m T c sh H u (a t) (b t) (c' t) (d t))
    unfold Mapped Runs.walks LiftRel Hyp Through
    repeat' eval_fact
  apply seen3
  intro X s a b c' l o k
  have i := q.any s
  change Seen v s (fun t => Result m T c P u (a t) (b t) (c' t))
  unfold Table.Result Runs.used LiftRel At Through image
  repeat' eval_fact

end
end Arithmetic

end IIR

/-! Induct simultaneously over registered nodes and payloads in the given level
sequence to prove existence of elimination values and recursive traversals. -/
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

variable {c : Params (Digits M w)} {j l : Nat}
variable (ctx : Authorized (machine f) T c p)

variable (al : Allied (machine f) T c p q)

open IIR.Ordinary
variable {sh : Shape} {E F x' y' z' t t' u v : Digits M w}
variable (h : Bridge (machine f) T c p q sh)

variable {P P' H₁ H₂ H₀ : Digits M w}

include s h
theorem elimination {u : Runs (Digits M w)}
    (e : Respects (machine f) T c p P P)
    (d : HypCode (machine f) sh p P H₁)
    (r : ValidRuns (machine f) T c p sh P H₁ u) :
    Covers (machine f) T p (eliminate (machine f) T c sh P H₁ u) := by
  have w : ReadyRuns (machine f) T c p sh P H₁ u (rules (machine f)) n := by
    refine ⟨h.same,s.checks,e,d,?_,?_,r⟩
    · intro t t' z i x y k l v
      exact Through.equal (hypEquivalent s h.same e d d k l
        (((agreesPay s h.first k).per z).left v))
    intro t z x y a k v w
    have l := (h.decoding.2.1 _ _ _ _ v _ _ k k).1
    obtain ⟨a',_,b,_,g⟩ := hypEquivalent s h.same e d d k l v
    obtain rfl := Option.some.inj (w.symm.trans b)
    exact g.1
  exact jointly s (s.basic.eliminate c sh P H₁ u) (fun _ g l => w.step l g)

end
end Table

end IIR
