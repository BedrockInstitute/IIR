import IIR.Upper.Part10

set_option autoImplicit false

section
/-! 在阶段 a 以前按数字 z 查询检验 G 首次成功的阶段 i。
G 可读 i 本身、全部既有数字及其否定。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open Seven.Graph
variable {F : Operator (Digits M w)} {a i j R : D} {z : Digits M w}
variable {G : D → (Digits M w → Prop) → Digits M w → Prop}
variable (f : Frame M w)

def Scan {D : Type} (M : Model D) (w : D)
    (G : D → (Digits M w → Prop) → Digits M w → Prop) :=
  ∀ {X : Type} {s : Scope D X} {i : X → D} {V : X → Digits M w → Prop},
    s.available i → E s V → E s (fun x => G (i x) (V x))

structure Earliest (M : Model D) {w : D} (F : Operator (Digits M w))
    (G : D → (Digits M w → Prop) → Digits M w → Prop) (z : Digits M w) (i : D) : Prop where
  ord : Origin.Ordinal M i
  ready : G i (U M F i) z
  earlier : ∀ j, M.mem j i → ¬ G j (U M F j) z

def Identify (M : Model D) {w : D}
    (G : D → (Digits M w → Prop) → Digits M w → Prop) (R i : D) (z : Digits M w) :=
  G i (Prior M R i) z ∧ ∀ j, M.mem j i → ¬ G j (Prior M R j) z

theorem Scan.identify (e : Extensional M) (r : Scan M w G)
    {a : X → D} (v : s.available a) (R : D) :
    E s (fun x => Identify M G R (a x)) := by
  letI : Nonempty D := ⟨w⟩
  intro Y t π m i n
  unfold Identify
  apply Express.and
  · exact (r (V := fun x => Prior M (w := w) R (a x)) v (priorE e (Scope.const _ R) v)) m _ n
  · apply Express.every (m v)
    apply Express.not
    apply E.use
    · apply r (Scope.extend_last _ _)
      exact priorE e (Scope.const _ _) (Scope.extend_last _ _)
    · exact n.under _

include f in
theorem Record.identified (r : Record M F R a) (e : Origin.Ordinal M a)
    (m : M.mem i a) :
    Identify M G R i z ↔ Earliest M F G z i := by
  have b : (∀ j, M.mem j i → ¬ G j (Prior M R j) z) ↔
      ∀ j, M.mem j i → ¬ G j (U M F j) z := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro u
    have l := e.1 i m j u
    rw [(r.below e l).prior f (e.lower l)]
  unfold Identify
  rw [(r.below e m).prior f (e.lower m),b]
  exact ⟨fun h => ⟨e.lower m,h.1,h.2⟩,fun h => ⟨h.ready,h.earlier⟩⟩

include f in
theorem Scan.found (r : Scan M w G) (v : Bounded M w F)
    (e : Origin.Ordinal M a) (q : ∃ i, M.mem i a ∧ G i (U M F i) z) :
    ∃ i, M.mem i a ∧ Earliest M F G z i := by
  have g : Question M w (fun i R => G i R z) := by
    intro X s i R b h
    exact E.use (r b h) (i := fun _ => z) (Named.of_var f.ext (Scope.const _ _))
  obtain ⟨i,m,p,c⟩ := v.firstWhere f e (G := fun i R => G i R z) g q
  exact ⟨i,m,e.lower m,p,c⟩

end
end IIR.Epoch

end

section
/-! 取模型内有序对 (z,i) 的精确集合，每个已成功的数对应唯一的首阶段。
同一图也能在传递小域中实现并在母域逐项读回。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open Seven.Graph
variable {F : Operator (Digits M w)} {a i j R T : D} {z : Digits M w}
variable {G : D → (Digits M w → Prop) → Digits M w → Prop}
variable (f : Frame M w)

def RankGraph (M : Model D) {w : D} (F : Operator (Digits M w))
    (G : D → (Digits M w → Prop) → Digits M w → Prop) (a T : D) :=
  ∀ p, M.mem p T ↔ ∃ z : Digits M w, ∃ i, M.mem i a ∧
    ordered M.mem p z.val i ∧ Earliest M F G z i

def Point (M : Model D) {w : D} (T : D) (z : Digits M w) (i : D) :=
  ∃ p, M.mem p T ∧ ordered M.mem p z.val i

include f
theorem Scan.rankGraph (r : Scan M w G) (v : Bounded M w F) (e : Origin.Ordinal M a) :
    ∃ T, RankGraph M F G a T := by
  obtain ⟨R,g⟩ := v.records f a e
  obtain ⟨B,u⟩ := f.pairs w a
  let Good (p : Digits M B) := ∃ z : Digits M w, ∃ i, M.mem i a ∧
      ordered M.mem p.val z.val i ∧ Identify M G R i z
  letI := f.kp.nonempty
  have h : Express M .bounded (Scope.one Subtype.val) Good := by
    unfold Good
    apply Express.bex
    apply Express.some (Scope.const _ a)
    apply Express.and
    · exact Express.ord f.ext
        (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _)))
        (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
    · apply E.use
      · exact r.identify f.ext (Scope.extend_last _ _) R
      · exact Named.under (Named.of_var f.ext (Scope.extend_last _ _)) id
  obtain ⟨T,c,q⟩ := h.sep f.kp
  refine ⟨T,?_⟩
  intro p
  constructor
  · intro l
    obtain ⟨z,i,m,o,d⟩ := (q ⟨p,c p l⟩).mp l
    exact ⟨z,i,m,o,(g.identified f e m).mp d⟩
  · rintro ⟨z,i,m,o,d⟩
    have b : M.mem p B := (f.pair_iff.mp o).symm ▸ u _ z.property _ m
    exact (q ⟨p,b⟩).mpr ⟨z,i,m,o,(g.identified f e m).mpr d⟩

theorem RankGraph.point (q : RankGraph M F G a T) :
    Point M T z i ↔ M.mem i a ∧ Earliest M F G z i := by
  constructor
  · rintro ⟨p,m,o⟩
    obtain ⟨y,j,b,c,e⟩ := (q p).mp m
    obtain ⟨h,rfl⟩ := f.inject ((f.pair_iff.mp o).symm.trans (f.pair_iff.mp c))
    obtain rfl := (show z = y from Subtype.ext h)
    exact ⟨b,e⟩
  · rintro ⟨m,g⟩
    exact ⟨_,(q _).mpr ⟨z,i,m,f.paired _ _,g⟩,f.paired _ _⟩

theorem RankGraph.total (q : RankGraph M F G a T) (r : Scan M w G)
    (v : Bounded M w F) (e : Origin.Ordinal M a) :
    (∃ i, M.mem i a ∧ G i (U M F i) z) ↔ ∃ i, Point M T z i := by
  constructor
  · intro h
    obtain ⟨i,m,t⟩ := r.found f v e h
    exact ⟨i,(q.point f).mpr ⟨m,t⟩⟩
  · rintro ⟨i,y⟩
    obtain ⟨m,t⟩ := (q.point f).mp y
    exact ⟨i,m,t.ready⟩

end
end IIR.Epoch

end

section
/-! 对生产出的位取登记秩。若某个子位在父位的首次生成时已在旧表中，
它在同一张最小秩图上的秩严格更低，也允许一个节点依赖任意多位。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {a d i j T : D} {x y : Digits M w}
variable (f : Frame M w) {F : Operator (Digits M w)}

def DigitRanks (M : Model D) {w : D} (F : Operator (Digits M w)) (a T : D) :=
  RankGraph M F (fun _ R => F R) a T

theorem Bounded.scan (v : Bounded M w F) : Scan M w (fun _ R => F R) := by
  intro X s i R _ r
  exact v.act r

include f
theorem Bounded.ranks (v : Bounded M w F) (e : Origin.Ordinal M a) :
    ∃ T, DigitRanks M F a T := by
  exact Scan.rankGraph f (G := fun _ R => F R) v.scan v e

theorem DigitRanks.point (r : DigitRanks M F a T) (v : Bounded M w F) :
    Point M T x i ↔ M.mem i a ∧ First M F x i := by
  have b : RankGraph M F (fun _ R => F R) a T := r
  rw [b.point f]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e,q,l⟩
    exact ⟨e,q,fun g => by
      obtain ⟨k,m,p⟩ := (v.stage f e x).mp g
      exact l k m p⟩
  · rintro ⟨e,q,l⟩
    exact ⟨e,q,fun k m p => l ((v.stage f e x).mpr ⟨k,m,p⟩)⟩

theorem DigitRanks.total (r : DigitRanks M F a T) (v : Bounded M w F)
    (e : Origin.Ordinal M a) : U M F a x ↔ ∃ i, Point M T x i := by
  rw [v.stage f e x]
  exact RankGraph.total f (G := fun _ R => F R) r v.scan v e

theorem DigitRanks.earlier (r : DigitRanks M F a T) (v : Bounded M w F)
    (e : Origin.Ordinal M a) (p : Point M T x i) :
    U M F i y ↔ ∃ j, M.mem j i ∧ Point M T y j := by
  obtain ⟨m,l⟩ := (r.point f v).mp p
  constructor
  · intro b
    obtain ⟨j,q,n⟩ := v.first f l.ord b
    exact ⟨j,q,(r.point f v).mpr ⟨e.1 _ m _ q,n⟩⟩
  · rintro ⟨j,q,n⟩
    exact ((((r.point f v).mp n).2).before f v l.ord).mpr q

end
end IIR.Epoch

end

section
/-! 多类结论共享一份归纳假设。参数 A 可为外部索引类型，模型公式只须表达整项
“每个已登记地址的所有解释均成立”，无须给 A 的每个元素另配模型内编码。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {A N : Type} {F : Operator (Digits M w)} {a : D}
variable (f : Frame M w)

def Checks {D : Type} (M : Model D) (w : D) (Q : (Digits M w → Prop) → Prop) :=
  ∀ {X : Type} {s : Scope D X} {R : X → Digits M w → Prop},
    E s R → Express M .unbounded s (fun x => Q (R x))

def Rows (key : A → N) (P : A → Prop) (R : N → Prop) :=
  ∀ x, R (key x) → P x

variable {Q : (Digits M w → Prop) → Prop}
variable {key : A → Digits M w} {P : A → Prop}
include f

theorem Bounded.byAddress (v : Bounded M w F) (c : Checks M w Q)
    (e : Origin.Ordinal M a)
    (build : ∀ R, Rows key P R → Q R)
    (step : ∀ i, M.mem i a → Q (U M F i) →
      ∀ x, First M F (key x) i → P x) : Q (U M F a) := by
  let V (j : D) R := (M.mem j a ∨ j = a) → Q R
  have main : ∀ i, Origin.Ordinal M i → V i (U M F i) := by
    apply v.induction f V
    · intro X s i R m r
      unfold V
      apply Express.imp _ (c r)
      exact (Express.mem m (Scope.const _ _)).or (Express.eq f.ext m (Scope.const _ _))
    · intro i d ih t
      apply build
      intro x n
      obtain ⟨j,m,r⟩ := v.first f d n
      have b : M.mem j a := t.elim (fun z => e.1 _ z _ m) (fun z => z ▸ m)
      exact step j b (ih j m (.inl b)) x r
  exact main a e (.inr rfl)

theorem Bounded.byRows (v : Bounded M w F) (c : Checks M w (Rows key P))
    (e : Origin.Ordinal M a)
    (step : ∀ i, M.mem i a → Rows key P (U M F i) →
      ∀ x, First M F (key x) i → P x) : Rows key P (U M F a) :=
  v.byAddress f (Q := Rows key P) c e (fun _ => id) step

end
end IIR.Epoch

end

section
/-! 任一层的结果在母模型中有界可读，无需外部断言该模型的序数良基。 -/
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

theorem Run.basic {r : Run M w (machine f)}
    (q : Basic (actual f) r.seed) (e : Origin.Ordinal M a) :
    Basic (actual f) (r.state a) :=
  q.union (Seen.table (actual f)
    (Bounded.within f r.shown e (Scope.const _ a) (fun _ => Or.inr rfl)))

theorem Series.basic (s : Series (machine f) p n T) :
    Basic (actual f) T := by
  induction s with
  | first _ l e =>
    apply Run.basic _ l.ordinal
    rw [e]
    exact Basic.empty _
  | next _ _ l e h =>
    apply Run.basic _ l.ordinal
    rw [e]
    exact h.raise _

def validOn {A : Type} (m : Machine A) (P T : Predicate A) :=
  ∀ z, Aux m T z → P z

theorem visibleOn {A B X : Type} {N : Model B} {b : B} {m : Machine A}
    {v : View m N b} {s : Scope B X} {R P : X → Predicate A}
    (t : Seen v s R) (u : Seen v s P) :
    Seen v s (fun x => validOn m (P x) (R x)) := by
  apply Seen.all
  exact (t.down.use ((Seen.fixed v (label m 2)).pair (Seen.new _ _))).imp
    (u.down.use (Seen.new _ _))

theorem visibleAux (f : Frame M w) (u : Basic (actual f) P) :
    Epoch.Checks M w (validOn (machine f) P) := by
  intro X s R q
  have t : Seen (actual f) s R := Seen.table _ q
  have b := u.any s
  exact (visibleOn t b).atFact.pure

end
end Table

end IIR

end

section
/-! 辅助地址的归纳只读母模型能表达的动机。对任一新位，所有旧位已有结论。 -/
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

def StepOn {A : Type} (m : Machine A) (p : Rules A) (P T : Predicate A) :=
  ∀ S, Extends m S T → Sound m S → Clean m S → validOn m P S →
    ∀ z, p.more S z → P z

theorem StepOn.restrict {A : Type} {m : Machine A} {p : Rules A} {T S P : Predicate A}
    (h : StepOn m p P T) (i : Extends m S T) : StepOn m p P S :=
  fun L b => h L (b.chain i)

theorem Run.derive (v : Epoch.Checks M w (validOn m P)) (g : r.rules = base m p)
    (e : Origin.Ordinal M a) (t : validOn m P r.seed)
    (h : StepOn m p P (r.state a)) : validOn m P (r.state a) := by
  have u : validOn m P (U M (step m r.rules r.seed) a) := by
    apply Bounded.byRows (key := mark m 2) (P := P) r.frame r.shown v e
    intro i j b z l
    have d : Extends m (r.state i) (r.state a) := ⟨r.keep e j,fun {_} q => r.later e j q⟩
    have c : validOn m P (r.state i) := fun k q => q.elim (t k) (b k)
    apply h _ d (r.soundAt l.ord) (r.cleanAt l.ord) c z
    have y : r.rules.more (r.state i) z := (auxNew ..).mp l.new
    rw [g] at y
    exact y
  exact fun z k => k.elim (t z) (u z)

theorem Series.derive (s : Series m p n T) (v : Epoch.Checks M w (validOn m P))
    (h : StepOn m p P T) : validOn m P T := by
  induction s with
  | first g l e =>
    refine Run.derive v g l.ordinal ?_ h
    rw [e]
    exact fun _ o => False.elim o
  | @next r a n S t g l e ih =>
    refine Run.derive v g l.ordinal ?_ h
    have b : Extends m S (r.state a) := by
      refine ⟨(extendsSeed e l t.checks).1,?_⟩
      intro z x
      apply Or.inl
      rw [e]
      exact Or.inl x
    rw [e]
    exact fun z q => ih (StepOn.restrict h b) _ ((auxRaise ..).mp q)

theorem Series.induct (s : Series (machine f) p n T) (v : Basic (actual f) P)
    (h : StepOn (machine f) p P T) : validOn (machine f) P T :=
  s.derive (visibleAux f v) h

end
end Table

end IIR

end

section
/-! 一等签名的环境由小域宇宙码、指标域和输出族组成。只用已登记的域作量词范围。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

structure Params (A : Type) where
  small : A
  index : A
  output : A

variable (m T) (c : Params A)

def Usable (u : A) := Has m T u ∧ ∀ a b, Q m T u a b → TypeEq m T a b

def Based := Usable m T c.small ∧ Ready m T c.index c.output

def Params.code (c : Params A) (m : Machine A) := schema m c.small c.index c.output

def Params.entry (x y : A) := mark m 0 (m.pair (c.code m) (m.pair x y))
def Sig (x y : A) := Aux m T (c.entry m x y)

def Pairs (a j k : A) :=
  ∀ x y, Q m T a x y → LiftRel (Q m T c.index) (m.ap j x) (m.ap k y)

def Vals (a j : A) : Relation A := fun f g =>
  ∀ x y, Q m T a x y → ∃ i, m.ap j x = some i ∧
    LiftRel (Fiber m T c.output i) (m.ap f x) (m.ap g y)

def Ended (z o i u : A) := Q m T c.index z i ∧ Fiber m T c.output z o u

variable {m T c} {l : Params A}

end Table

end IIR

end

section
/-! 按调用者的关系逐点比较延迟程序。合成只需要左边输入的自相关和中点值的唯一性。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

def Calls (m : Machine A) (R L : Relation A) (b d : A) :=
  ∀ x y, R x y → LiftRel L (m.ap b x) (m.ap d y)

theorem Calls.map {h : Relation A} (p : Calls m R L₀ f g)
    (q : ∀ u v, L₀ u v → h u v) : Calls m R h f g := by
  intro x y r
  obtain ⟨u,v,a,b,w⟩ := p _ _ r
  exact ⟨u,v,a,b,q _ _ w⟩

theorem Calls.flip (p : Calls m R L₀ f g) (e : Per R)
    (q : ∀ u v, L₀ u v → L₀ v u) : Calls m R L₀ g f := by
  intro x y r
  obtain ⟨u,v,a,b,w⟩ := p _ _ (e.rev r)
  exact ⟨v,u,b,a,q _ _ w⟩

theorem Calls.chain (p : Calls m R L₀ f g) (t : Calls m R L₀ g k)
    (e : Per R) (q : ∀ u v w, L₀ u v → L₀ v w → L₀ u w) : Calls m R L₀ f k := by
  intro x y r
  obtain ⟨u,v,a,b,w⟩ := p _ _ (e.left r)
  obtain ⟨v',z,b',g,o⟩ := t _ _ r
  obtain rfl := Option.some.inj (b.symm.trans b')
  exact ⟨u,z,a,g,q _ _ _ w o⟩

theorem callsPer (m : Machine A) (e : Per R) (q : Per L₀) : Per (Calls m R L₀) where
  rev p := Calls.flip p e (fun _ _ => q.rev)
  comp p t := Calls.chain p t e (fun _ _ _ => q.comp)

theorem Pairs.per (u : Based m T c) (p : Per (Q m T a)) :
    Per (Pairs m T c a) := callsPer m p u.2.1.2

theorem Vals.change (t : Based m T c) (h : TypeEq m T a b) (k : Pairs m T c a i j)
    (p : Per (Q m T a)) : Vals m T c a i = Vals m T c b j := by
  funext f g
  unfold Vals
  rw [← h.2.2]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  obtain ⟨u,v,e,l,w⟩ := k _ _ (p.left r)
  simp [e,l,t.2.2.fiber w]

theorem Vals.per (t : Based m T c) (s : Sound m T) (p : Per (Q m T a))
    (k : Pairs m T c a i i) : Per (Vals m T c a i) where
  rev h := by
    intro x y r
    obtain ⟨u,v,e,l,w⟩ := k _ _ r
    obtain ⟨v',b,j,d,i,g,z⟩ := h _ _ (p.rev r)
    obtain rfl := Option.some.inj (l.symm.trans b)
    rw [← t.2.2.fiber w] at z
    exact ⟨u,e,d,j,g,i,(t.2.per s (t.2.1.2.left w)).rev z⟩
  comp h l := by
    intro x y r
    obtain ⟨u,_,e,_,w⟩ := k _ _ (p.left r)
    obtain ⟨v,b,j,d,i,g,z⟩ := h _ _ (p.left r)
    obtain ⟨v',b',d',o,g',k',z'⟩ := l _ _ r
    obtain rfl := Option.some.inj (e.symm.trans b)
    obtain rfl := Option.some.inj (e.symm.trans b')
    obtain rfl := Option.some.inj (g.symm.trans g')
    exact ⟨_,e,j,o,i,k',(t.2.per s (t.2.1.2.left w)).comp z z'⟩

end Table

end IIR

end

section
/-! 签名的一次展开。普通字段遍历域元素，递归字段遍历所有合格的输出函数。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

variable (m T c) (R : Relation A)

def Roll (s t : A) :=
  (∃ z o z' o', s = stopAt m z o ∧ t = stopAt m z' o' ∧ Ended m T c z o z' o') ∨
  (∃ a b a' b', s = argAt m a b ∧ t = argAt m a' b' ∧
    Q m T c.small a a' ∧ Calls m (Q m T a) R b b') ∨
  (∃ a j b a' j' b', s = recAt m a j b ∧ t = recAt m a' j' b' ∧
    Q m T c.small a a' ∧ Pairs m T c a j j' ∧ Calls m (Vals m T c a j) R b b')

def SigStep (x y : A) := Based m T c ∧ Roll m T c (Sig m T c) x y

def Solid := Based m T c ∧ ∀ x y, Roll m T c (Sig m T c) x y → Sig m T c x y

variable {m T c R}

theorem Roll.map (e : Roll m T c R x y)
    (k : ∀ x y, R x y → L₀ x y) : Roll m T c L₀ x y := by
  rcases e with a|⟨a,b,u,v,rfl,rfl,t,p⟩|⟨a,j,b,u,l,v,rfl,rfl,t,p,q⟩
  · exact .inl a
  · exact .inr (.inl ⟨a,b,u,v,rfl,rfl,t,p.map k⟩)
  exact .inr (.inr ⟨a,j,b,u,l,v,rfl,rfl,t,p,q.map k⟩)

end Table

end IIR

end

section
/-! 先把对称性沿各个实到的子签名送回其父签名。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

def Back (R : Relation A) : Relation A := fun x y => R x y ∧ R y x
def Follow (R : Relation A) : Relation A := fun x y => R x y ∧ ∀ z, R y z → R x z

theorem Ended.rev (s : Sound m T) (t : Based m T c) (e : Ended m T c x a y b) :
    Ended m T c y b x a :=
  ⟨t.2.1.2.rev e.1, (t.2.2.fiber e.1) ▸
    (show Fiber m T c.output x b a from by
      obtain ⟨u,g,q⟩ := e.2
      exact ⟨u,g,by
        obtain ⟨u',v,g',_,h⟩ := t.2.2 _ _ e.1
        obtain rfl := Option.some.inj (g.symm.trans g')
        exact (s h.1).rev q⟩)⟩

theorem Roll.rev (s : Sound m T) (t : Based m T c)
    (e : Roll m T c (Back R) x y) : Roll m T c R y x := by
  have h := s t.1.1
  rcases e with ⟨a,b,u,v,rfl,rfl,p⟩|⟨a,b,u,v,rfl,rfl,q,p⟩|⟨a,j,b,u,l,v,rfl,rfl,q,p,o⟩
  · exact .inl ⟨u,v,a,b,rfl,rfl,Ended.rev s t p⟩
  · have k := t.1.2 _ _ q
    refine .inr (.inl ⟨u,v,a,b,rfl,rfl,h.rev q,?_⟩)
    rw [← k.2.2]
    intro x y i
    obtain ⟨z,w,g,r,l⟩ := p _ _ ((s k.1).rev i)
    exact ⟨w,z,r,g,l.2⟩
  have k := t.1.2 _ _ q
  have i := s k.1
  have d := Pairs.per t i
  refine .inr (.inr ⟨u,l,v,a,j,b,rfl,rfl,h.rev q,?_,?_⟩)
  · unfold Pairs
    rw [← k.2.2]
    exact d.rev p
  rw [← Vals.change t k p i]
  intro x y r
  obtain ⟨z,w,g,l,h⟩ := o _ _ ((Vals.per t s i (d.left p)).rev r)
  exact ⟨w,z,l,g,h.2⟩

end Table

end IIR

end

section
/-! 三个签名标签各自反演，不要求续签名程序的码相同。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

theorem headStop {o : A} (e : Roll m T c R (stopAt m z o) y) :
    ∃ i u, y = stopAt m i u ∧ Ended m T c z o i u := by
  rcases e with ⟨a,b,i,u,h,rfl,q⟩|⟨a,b,i,u,h,_⟩|⟨a,j,b,i,k,u,h,_⟩
  · obtain ⟨rfl,rfl⟩ := (show z = a ∧ o = b by simpa [stopAt,markEq,pairEq] using h)
    exact ⟨_,_,rfl,q⟩
  · simp [stopAt,argAt,markEq] at h
  simp [stopAt,recAt,markEq] at h

theorem headArg (e : Roll m T c R (argAt m a b) y) :
    ∃ i u, y = argAt m i u ∧ Q m T c.small a i ∧ Calls m (Q m T a) R b u := by
  rcases e with ⟨a',b',i,u,h,_⟩|⟨a',b',i,u,h,rfl,q⟩|⟨a',j,b',i,k,u,h,_⟩
  · simp [stopAt,argAt,markEq] at h
  · obtain ⟨rfl,rfl⟩ := (show a = a' ∧ b = b' by simpa [argAt,markEq,pairEq] using h)
    exact ⟨_,_,rfl,q⟩
  simp [argAt,recAt,markEq] at h

theorem headRec (e : Roll m T c R (recAt m a j b) y) :
    ∃ i k u, y = recAt m i k u ∧ Q m T c.small a i ∧ Pairs m T c a j k ∧
      Calls m (Vals m T c a j) R b u := by
  rcases e with ⟨a',b',i,u,h,_⟩|⟨a',b',i,u,h,_⟩|⟨a',j',b',i,k,u,h,rfl,q⟩
  · simp [stopAt,recAt,markEq] at h
  · simp [argAt,recAt,markEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := (show a = a' ∧ j = j' ∧ b = b' by simpa [recAt,markEq,pairEq] using h)
  exact ⟨_,_,_,rfl,q⟩

end Table

end IIR

end

section
/-! 先反演右签名一层，在左签名上用每个子项的传递假设取出中点。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

theorem Calls.follow (g : Per R)
    (p : Calls m R (Follow L₀) f k) (q : Calls m R L₀ k i) :
    Calls m R L₀ f i := by
  intro x y r
  obtain ⟨u,v,b,d,t⟩ := p _ _ (g.left r)
  obtain ⟨v',w,d',l,h⟩ := q _ _ r
  obtain rfl := Option.some.inj (d.symm.trans d')
  exact ⟨u,w,b,l,t.2 _ h⟩

theorem Ended.comp (s : Sound m T) (t : Based m T c)
    (u : Ended m T c x a y b) (v : Ended m T c y b z e) :
    Ended m T c x a z e := by
  have p := v.2
  rw [← t.2.2.fiber u.1] at p
  exact ⟨t.2.1.2.comp u.1 v.1,(t.2.per s (t.2.1.2.left u.1)).comp u.2 p⟩

theorem Roll.comp (s : Sound m T) (t : Based m T c)
    (e : Roll m T c (Follow R) x y) (b : Roll m T c R y z) : Roll m T c R x z := by
  have h := s t.1.1
  rcases e with ⟨a,b',u,v,rfl,rfl,p⟩|⟨a,b',u,v,rfl,rfl,q,p⟩|⟨a,j,b',u,l,v,rfl,rfl,q,p,o⟩
  · obtain ⟨i,d,rfl,g⟩ := headStop b
    exact .inl ⟨a,b',i,d,rfl,rfl,Ended.comp s t p g⟩
  · obtain ⟨i,d,rfl,g,r⟩ := headArg b
    have k := t.1.2 _ _ q
    rw [← k.2.2] at r
    exact .inr (.inl ⟨a,b',i,d,rfl,rfl,h.comp q g,Calls.follow (s k.1) p r⟩)
  obtain ⟨i,k,d,rfl,g,e,r⟩ := headRec b
  have v := t.1.2 _ _ q
  have u := s v.1
  have m' := Pairs.per t u
  rw [← Vals.change t v p u] at r
  unfold Pairs at e
  rw [← v.2.2] at e
  exact .inr (.inr ⟨a,j,b',i,k,d,rfl,rfl,h.comp q g,m'.comp p e,
    Calls.follow (Vals.per t s u (m'.left p)) o r⟩)

end Table

end IIR

end
