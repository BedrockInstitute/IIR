import IIR.Upper.Part24

set_option autoImplicit false

section
/-! 以同一个根的载荷比较提供给代数的两批归纳假设。 -/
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

end

section
/-! 反向、合成与换指标各自保持消去值，不要求节点码相等。 -/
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

end

section
/-! 终点与普通字段上的归纳假设有定义。 -/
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

end

section
/-! 由每个真分枝的消去值建立整批分枝的依赖函数。允许三份指标函数不同。 -/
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

end

section
/-! 把重算的解码函数送给续签名。只在有指标的真实分枝上使用逐点等式。 -/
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

end

section
/-! 把分枝函数和已由归纳所得的后续证据组成一对。 -/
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

end

section
/-! 递归字段两侧可运行不同的遍历程序和不同代表的续签名。 -/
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

end

section
/-! 消去与归纳假设的联合归纳步。 -/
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

end

section
/-! 联合归纳只以五个实际程序码作为额外的自然数参数。 -/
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

end

section
/-! 在实际层列中沿已发出的节点与载荷同时证明消去和递归遍历的存在性。 -/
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

end

section
/-! 两个相关代数及判断式右侧的额外遍历组成联合归纳所需的五份程序。 -/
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

def programs (m : Machine A) (sh : Shape) (r r' b b' W : A) : Runs A :=
  let g := Realize.G m r b
  let g' := Realize.G m r' b'
  ⟨g,g',wrap m sh r g,wrap m sh r' g',W⟩

def Together (m : Machine A) (T : Predicate A) (c : Params A) (p : Key A)
    (sh : Shape) (P H b b' : A) :=
  let R := Admissible m T c p sh P H
  R b b ∧ R b b' ∧ R b' b ∧ R b' b'

theorem prepare (r₀ : Bridge m T c p q sh) (b₀ : Together m T c p sh P H₁ b b')
    (k : MapCode m sh q (Realize.G m q.root b') W) :
    ValidRuns m T c p sh P H₁ (programs m sh p.root q.root b b' W) := by
  let u := programs m sh p.root q.root b b' W
  have l : Select m T c p sh u u.first p.root b := ⟨rfl,r₀.first.root,.inl rfl⟩
  have r : Select m T c p sh u u.second q.root b' := ⟨rfl,r₀.pair.roots,.inr (.inl rfl)⟩
  constructor
  · rintro g g' (rfl|rfl) (rfl|rfl)
    · exact ⟨_,_,_,_,l,l,b₀.1⟩
    · exact ⟨_,_,_,_,l,r,b₀.2.1⟩
    · exact ⟨_,_,_,_,r,l,b₀.2.2.1⟩
    exact ⟨_,_,_,_,r,r,b₀.2.2.2⟩
  rintro w (rfl|rfl|rfl)
  · exact ⟨_,_,r₀.first.root,.inl rfl,wrap_code r₀.first.exactApp ..⟩
  · exact ⟨_,_,r₀.pair.roots,.inr rfl,wrap_code r₀.first.exactApp ..⟩
  exact ⟨_,_,r₀.pair.roots,.inr rfl,k.stop,k.arg,k.recField⟩

end Table

end IIR

end

section
/-! 依赖消去的值定律与实际 mapIH 的判断式，共用一次联合归纳。 -/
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

open Realize
variable {b b' W : Digits M w}
variable (e₀ : Respects (machine f) T c p P P')
variable (d₀ : HypCode (machine f) sh p P H₁)
variable (b₀ : Together (machine f) T c p sh P H₁ b b')
include s h e₀ d₀ b₀

theorem sections (k : Q (machine f) T c.index z z')
    (r : Node (machine f) T p z x y) :
    LiftRel (At (machine f) T P z x)
      (image (machine f) (G (machine f) p.root b) z x)
      (image (machine f) (G (machine f) q.root b') z' y) := by
  have extra := wrap_code h.first.exactApp q sh (G (machine f) q.root b')
  have u := elimination s h (h.onLeft e₀) d₀ (prepare h b₀ extra)
  exact u.2.2 _ _ _ r _ _ _ _ (h.positionPer.left k) k (.inl rfl) (.inr rfl)

theorem computation (extra : MapCode (machine f) sh q (G (machine f) q.root b') W)
    (k : Q (machine f) T c.index z z') (r : Node (machine f) T p z x y) :
    LiftRel (At (machine f) T P z x)
      (image (machine f) (G (machine f) p.root b) z x)
      ((machine f).call (image (machine f) b' z' y) (runAt (machine f) sh W q.root z' y)) := by
  have u := elimination s h (h.onLeft e₀) d₀ (prepare h b₀ extra)
  have a := b₀.2.1 _ _ _ _ k r
  rw [unpack s h.first] at r
  have l := u.2.1 _ _ _ _ r _ _ z z' _ _ h.first.root h.pair.roots (.inl rfl)
    (.inr (.inr rfl))
  change LiftRel _ (runAt (machine f) sh (wrap (machine f) sh p.root
    (G (machine f) p.root b)) p.root z x) _ at l
  rw [wrap_run (exactMachine f)] at l
  rw [image,G_at (exactMachine f),give_some,G_run (exactMachine f)]
  exact ReadyRuns.act a l

end
end Table

end IIR

end
