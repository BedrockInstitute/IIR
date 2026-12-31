module

public import IIR.Upper.Computation

@[expose] public section

set_option autoImplicit false

/-! The original IH fold gives equal codes on related payloads. Its signature
continuation may depend on the entire family of children received. -/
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
variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

def HypMatch (m : Machine A) (T : Predicate A) (c : Params A)
    (p : Key A) (sh : Shape) (H₁ H₂ : A) : Relation A :=
  fun s t => Sig m T c s t ∧ ∀ z z' x y, Q m T c.index z z' → Pay m T p s z x y →
    LiftRel (TypeEq m T) (runAt m sh H₁ s z x) (runAt m sh H₂ t z' y)

include h r₀
theorem Bridge.hypStep (e : Respects m T c p P P')
    (l : HypCode m sh p P H₁) (r : HypCode m sh q P' H₂)
    (w : Roll m T c (HypMatch m T c p sh H₁ H₂) s t)
    (k : Q m T c.index z z') (v : Pay m T p s z x y) :
    LiftRel (TypeEq m T) (runAt m sh H₁ s z x) (runAt m sh H₂ t z' y) := by
  rcases w with ⟨i,o,i',o',rfl,rfl,g⟩|⟨a,b,a',b',rfl,rfl,g,d⟩|
    ⟨a,j,b,a',j',b',rfl,rfl,g,u,d⟩
  · rw [l.stop,r.stop,lifted]
    exact ⟨h.closed.unit,h.closed.unit,rfl⟩
  · rw [r₀.arrangement.argument (r₀.inPlace g).1] at v
    obtain ⟨f,g,v,w,rfl,rfl,a₁,t,k',l'⟩ := v
    obtain ⟨t₀,t₁,o,o',_,hs⟩ := d _ _ a₁
    obtain rfl := Option.some.inj (k'.symm.trans o)
    rw [l.arg _ _ _ _ _ _ o,r.arg _ _ _ _ _ _ o']
    exact hs _ _ _ _ k l'
  rw [r₀.arrangement.recursion (r₀.inPlace g).1] at v
  obtain ⟨f,y,v,w,rfl,rfl,a₁,t,k',l'⟩ := v
  obtain ⟨b₀,u₀,i,g₀,more₀⟩ := l.recField a j b z f v
  obtain ⟨b₁,u₁,i',g₁,more₁⟩ := r.recField a' j' b' z' y w
  rw [i,i',lifted]
  apply h.sigmaForm (r₀.branchType h g u a₁ e g₀ g₁)
  intro x y _
  obtain ⟨vl,ui,h₀⟩ := more₀ x
  obtain ⟨vr,uj,h₁⟩ := more₁ y
  obtain ⟨s,t,o,o',j,hs⟩ := d _ _ (r₀.versions g u a₁ ui uj)
  obtain ⟨t₀,i₀,r⟩ := r₀.realTail g u a₁ uj (d.map fun _ _ => And.left) o'
  obtain rfl := Option.some.inj (k'.symm.trans i₀)
  rw [h₀ _ o,h₁ _ o']
  rw [r₀.equivalent _ _ (r₀.first.signatures.comp r (r₀.first.signatures.rev j))] at l'
  exact hs _ _ _ _ k l'

end Table

end IIR

/-! Express the equality tests for motives and fold results by bounded formulas of the
target model. -/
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

theorem Basic.matchHyp {T : Predicate A} (q : Basic v T) (c : Params A) (p : Key A)
    (sh : Shape) (H₁ H₂ : A) : Basic v (HypMatch m T c p sh H₁ H₂) := by
  apply seen2
  intro X s a b h l
  have u := q.any s
  unfold HypMatch LiftRel
  repeat' eval_fact

end
end Arithmetic

end IIR

/-! On all related inputs the actual IH and a fixed program for the same motive decode
to the same relation. -/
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
theorem hypEquivalent (e : Respects (machine f) T c p P P')
    (l : HypCode (machine f) sh p P H₁) (r : HypCode (machine f) sh q P' H₂)
    (d : Sig (machine f) T c t t') (u : Q (machine f) T c.index z z')
    (v : Pay (machine f) T p t z x y) :
    LiftRel (TypeEq (machine f) T) (runAt (machine f) sh H₁ t z x)
      (runAt (machine f) sh H₂ t' z' y) := by
  have g := supports (machine f) (payloads (machine f))
  refine (deriveSig s g (s.basic.matchHyp c p sh H₁ H₂) ?_ d).2 _ _ _ _ u v
  intro a b t i
  exact ⟨(completeSig s g t).2 _ _ (i.map fun _ _ => And.left),
    fun _ _ _ _ k j => h.hypStep s.checks e l r i k j⟩

theorem hypDescribes (e : Respects (machine f) T c p P P')
    (l : HypCode (machine f) sh p P H₁) (r : HypCode (machine f) sh q P' H₂)
    (base : HypCode (machine f) sh p P H₀)
    (u : Q (machine f) T c.index z z') (v : Node (machine f) T p z x y) :
    Describes (machine f) T (runAt (machine f) sh H₁ p.root z x)
      (runAt (machine f) sh H₂ q.root z' y) (Hyp (machine f) T sh H₀ p.root z x) := by
  rw [unpack s h.first] at v
  have a := hypEquivalent s h e l r h.pair.roots u v
  have b := hypEquivalent s h e base r h.pair.roots u v
  rw [Hyp,Through.equal b,← Through.equal a]
  exact interpreted a

end
end Table

end IIR

/-! A single joint induction compares two elimination programs and three recursive
traversals. The third traversal comes from the right side of the original judgemental
computation rule. -/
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

structure Runs (A : Type) where
  first : A
  second : A
  left : A
  right : A
  object : A

def Runs.used (u : Runs A) (g : A) := g = u.first ∨ g = u.second
def Runs.walks (u : Runs A) (g : A) := g = u.left ∨ g = u.right ∨ g = u.object

variable (m T c sh H₁ P) (u : Runs A)

def Result (z x y : A) :=
  ∀ i j g g', Q m T c.index z i → Q m T c.index z j → u.used g → u.used g' →
    LiftRel (At m T P z x) (image m g i x) (image m g' j y)

def Mapped (s z x y : A) :=
  ∀ t t' i j L L', Sig m T c s t → Sig m T c s t' → u.walks L → u.walks L' →
    LiftRel (Hyp m T sh H₁ s z x) (runAt m sh L t i x) (runAt m sh L' t' j y)

def eliminate : Motive A :=
  ⟨fun _ => True,Mapped m T c sh H₁ u,Result m T c P u⟩

variable (p)
def Admissible (B B' : A) :=
  ∀ i j x y, Q m T c.index i j → Node m T p i x y →
    LiftRel (Maps m (Hyp m T sh H₁ p.root i x) (At m T P i x))
      (image m B i x) (image m B' j y)

def Select (g r b : A) :=
  g = Realize.G m r b ∧ Sig m T c p.root r ∧ u.walks (wrap m sh r g)

structure ValidRuns : Prop where
  pair : ∀ g g', u.used g → u.used g' → ∃ r r' b b',
    Select m T c p sh u g r b ∧ Select m T c p sh u g' r' b' ∧
    Admissible m T c p sh P H₁ b b'
  maps : ∀ l, u.walks l → ∃ r g, Sig m T c p.root r ∧ u.used g ∧
    MapCode m sh { p with root := r } g l

structure ReadyRuns (U : Rules A) (n : Nat) : Prop where
  bridge : Bridge m T c p p sh
  point : Checks m U n T
  motive : Respects m T c p P P
  program : HypCode m sh p P H₁
  fixed : ∀ s t z i x y, Sig m T c s t → Q m T c.index z i → Pay m T p s z x y →
    Hyp m T sh H₁ s z x = Hyp m T sh H₁ t i x
  typed : ∀ s z x y a, Sig m T c s s → Pay m T p s z x y →
    runAt m sh H₁ s z x = some a → Has m T a
  valid : ValidRuns m T c p sh P H₁ u

end Table

end IIR

/-! Compare the two families of induction hypotheses passed to the algebra using
payloads at a common root. -/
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
theorem act {v w l r : Option A} (d : LiftRel (Maps m R B) v w)
    (z : LiftRel R l r) : LiftRel B (m.call v l) (m.call w r) := by
  obtain ⟨a,b,rfl,rfl,t⟩ := d
  obtain ⟨x,y,rfl,rfl,y'⟩ := z
  rw [call_first,call_first]
  exact t _ _ y'

theorem atPer (k : Q m T c.index z i) (v : Node m T p z x y) :
    Per (At m T P z x) :=
  (interpreted (h.motive _ _ _ _ (h.bridge.positionPer.left k) v)).per h.point

theorem change (k : Q m T c.index z i) (v : Node m T p z x y) :
    At m T P z x = At m T P i y := Through.equal (h.motive _ _ _ _ k v)

theorem enter (v : Pay m T p p.root z x y) (d : Mapped m T c sh H₁ run p.root z x y) :
    Result m T c P run z x y := by
  intro i j g g' l r e f
  have n := h.bridge.closed.2.2 _ _ _ (.inl v)
  have w := h.bridge.closed.move (h.bridge.fixed l) n
  obtain ⟨u,u',b,b',⟨rfl,ul,gl⟩,⟨rfl,ur,gr⟩,al⟩ := h.valid.pair _ _ e f
  have step := al _ _ _ _ (h.bridge.positionPer.comp (h.bridge.positionPer.rev l) r) w
  have u₀ := d _ _ i j _ _ ul ur gl gr
  rw [h.fixed _ _ _ _ _ _ h.bridge.first.root l v,wrap_run h.bridge.first.exactApp,
    wrap_run h.bridge.first.exactApp] at u₀
  have a := h.change l ((h.bridge.closed.per _).left n)
  have ex : m.Exact := h.bridge.first.exactApp
  rw [a,image,image,G_at ex,G_at ex,give_some,give_some,G_run ex,G_run ex]
  exact act step u₀

end ReadyRuns

end Table

end IIR

/-! Reversal, composition and change of index each preserve elimination values without
requiring equality of node codes. -/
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

theorem node (d : Covers m S p (eliminate m T c sh P H₁ run))
    (e : Extends m S T) (k : NodeStep m S p z x y) :
    Result m T c P run z x y := by
  rcases k with v|v|⟨u,v,w⟩|⟨i,v,w⟩
  · exact h.enter (e.grows v) (d.2.1 _ _ _ _ v)
  · intro i j g g' l r a b
    have t : Node m T p z y x := e.grows v
    have o := h.change (h.bridge.positionPer.left l) t
    rw [← o]
    exact (h.atPer l t).lift.rev (d.2.2 _ _ _ v _ _ _ _ r l b a)
  · intro i j g g' l r a b
    have t : Node m T p z x u := e.grows v
    have o := d.2.2 _ _ _ w _ _ _ _ l r a b
    change LiftRel (At m T P z u) _ _ at o
    rw [← h.change (h.bridge.positionPer.left l) t] at o
    exact (h.atPer l t).lift.comp (d.2.2 _ _ _ v _ _ _ _ l l a a) o
  intro j j' g g' l r a b
  have t : Node m T p i x y := e.grows w
  have q := h.bridge.first.position (e.grows v)
  rw [← h.change q ((h.bridge.closed.per _).left t)]
  exact d.2.2 _ _ _ w _ _ _ _ (h.bridge.positionPer.comp q l)
    (h.bridge.positionPer.comp q r) a b

end ReadyRuns

end Table

end IIR

/-! The induction hypotheses at the terminal and ordinary fields are defined. -/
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

theorem stop : Mapped m T c sh H₁ run (stopAt m i o) z x y := by
  intro t t' l r u v e f x₁ y₁
  obtain ⟨_,_,rfl,_⟩ := headStop (h.bridge.first.look e)
  obtain ⟨_,_,rfl,_⟩ := headStop (h.bridge.first.look f)
  obtain ⟨_,_,_,_,a⟩ := h.valid.maps _ x₁
  obtain ⟨_,_,_,_,b⟩ := h.valid.maps _ y₁
  rw [Hyp,h.program.stop,a.stop,b.stop,lifted,(Table.point m h.point).through]
  exact ⟨rfl,rfl⟩

theorem argument (e : Q m T a x y) (t : m.ap b x = some w)
    (ih : Mapped m T c sh H₁ run w z f' g') :
    Mapped m T c sh H₁ run (argAt m a b) z (m.pair x f') (m.pair y g') := by
  intro t₁ t₂ i j u v h₁ h₂ x₁ y₁
  obtain ⟨_,_,_,_,l⟩ := h.valid.maps _ x₁
  obtain ⟨_,_,_,_,r⟩ := h.valid.maps _ y₁
  obtain ⟨a₁,b₁,rfl,q,c₁⟩ := headArg (h.bridge.first.look h₁)
  obtain ⟨a₂,b₂,rfl,_,c₂⟩ := headArg (h.bridge.first.look h₂)
  obtain ⟨w₁,l₁,k₁,r₁,i₁⟩ := c₁ _ _ ((h.bridge.first.argSort q).left e)
  obtain ⟨w₂,l₂,k₂,r₂,i₂⟩ := c₂ _ _ e
  obtain rfl := Option.some.inj (t.symm.trans k₁)
  obtain rfl := Option.some.inj (t.symm.trans k₂)
  rw [Hyp,h.program.arg _ _ _ _ _ _ t,l.arg _ _ _ _ _ _ r₁,r.arg _ _ _ _ _ _ r₂]
  exact ih _ _ _ _ _ _ i₁ i₂ x₁ y₁

end ReadyRuns

end Table

end IIR
