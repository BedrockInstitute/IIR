import IIR.Upper.Part11

set_option autoImplicit false

section
/-! 在域表间传递签名所能看到的四类关系。两个输出程序可以不同。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

structure Align (m : Machine A) (T S : Predicate A) (c d : Params A) : Prop where
  small : Q m T c.small = Q m S d.small
  data : ∀ {a b}, Q m T c.small a b → Q m T a = Q m S a
  index : Q m T c.index = Q m S d.index
  output : ∀ {x y}, Q m T c.index x y → Fiber m T c.output x = Fiber m S d.output x

theorem Stable.usable (t : Stable m T S) (e : Usable m T u) : Usable m S u := by
  refine ⟨(t e.1).1,?_⟩
  intro a b h
  rw [← (t e.1).2] at h
  exact Stable.eq t (e.2 _ _ h)

theorem Stable.based (t : Stable m T S) (e : Based m T c) : Based m S c :=
  ⟨Stable.usable t e.1,Stable.ready t e.2⟩

theorem Stable.align (t : Stable m T S) (e : Based m T c) :
    Align m T S c c where
  small := (t e.1.1).2
  data p := (t (e.1.2 _ _ p).1).2
  index := (t e.2.1.1).2
  output p := Stable.fiber t e.2 p

namespace Align
theorem rev (t : Align m T S c d) : Align m S T d c where
  small := t.small.symm
  data h := (t.data (t.small.symm ▸ h)).symm
  index := t.index.symm
  output h := (t.output (t.index.symm ▸ h)).symm

end Align

namespace Align
theorem pairs (t : Align m T S c d) (h : Q m T c.small a b) :
    Pairs m T c a = Pairs m S d a := by
  unfold Pairs
  rw [t.index,t.data h]

theorem vals (t : Align m T S c d) (h : Q m T c.small a b)
    (p : Pairs m T c a i j) : Vals m T c a i = Vals m S d a i := by
  funext f g
  unfold Vals
  rw [← t.data h]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  obtain ⟨u,v,l,_,q⟩ := p _ _ r
  simp [l,t.output q]

theorem roll (t : Align m T S c d) (p : Roll m T c R x y) : Roll m S d R x y := by
  rcases p with ⟨a,b,u,v,rfl,rfl,h,q⟩|⟨a,b,u,v,rfl,rfl,h,p⟩|⟨a,j,b,u,l,v,rfl,rfl,h,p,q⟩
  · exact .inl ⟨a,b,u,v,rfl,rfl,t.index ▸ h,t.output h ▸ q⟩
  · exact .inr (.inl ⟨a,b,u,v,rfl,rfl,t.small ▸ h,t.data h ▸ p⟩)
  exact .inr (.inr ⟨a,j,b,u,l,v,rfl,rfl,t.small ▸ h,t.pairs h ▸ p,t.vals h p ▸ q⟩)
end Align

theorem Extends.sig (h : Extends m T S) (g : Sig m T c a b) : Sig m S c a b :=
  h.grows g

theorem Extends.sigStep (h : Extends m T S) (p : SigStep m T c a b) :
    SigStep m S c a b :=
  ⟨Stable.based h.stable p.1,(Stable.align h.stable p.1).roll
    (p.2.map fun _ _ => h.sig)⟩

end Table

end IIR

end

section
/-! 签名环境只携带三个数，输出族是一份程序。 -/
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

instance bundle (v : View m M w) : Kind v (Params A) where
  seen {_} s c := Seen v s (fun x => (c x).small) ∧ Seen v s (fun x => (c x).index) ∧
    Seen v s (fun x => (c x).output)
  shift e h := ⟨e.1.map h,e.2.1.map h,e.2.2.map h⟩

theorem Seen.small (z : Seen v s c) : Seen v s (fun t => (c t).small) := z.ok.1
theorem Seen.index (z : Seen v s c) : Seen v s (fun t => (c t).index) := z.ok.2.1
theorem Seen.output (z : Seen v s c) : Seen v s (fun t => (c t).output) := z.ok.2.2

theorem Seen.params (a' : Seen v s a) (b' : Seen v s b) (d' : Seen v s d) :
    Seen v s (fun t => Params.mk (a t) (b t) (d t)) := ⟨a',b',d'⟩

theorem Seen.packet (v : View m M w) (c : Params A) : Seen v s (fun _ => c) :=
  ⟨Seen.fixed v _,Seen.fixed v _,Seen.fixed v _⟩

theorem Seen.based (q : Seen v s R) (h : Seen v s c) :
    Seen v s (fun t => Based m (R t) (c t)) := by
  refine Seen.and (Seen.and (q.badge h.small) ?_) (q.ready h.index h.output)
  have b := h.small
  repeat' first | apply Seen.rel | apply Seen.types | arithmetic_fact

theorem Seen.sig (q : Seen v s R) (h : Seen v s c) (e : Seen v s x) (t : Seen v s y) :
    Seen v s (fun z => Sig m (R z) (c z) (x z) (y z)) := by
  unfold Sig Aux Params.entry Params.code schema mark
  have i := h.small
  have j := h.index
  have k := h.output
  check_arithmetic

theorem Seen.pairs (q : Seen v s R) (h : Seen v s c) (r : Seen v s a)
    (d : Seen v s x) (u : Seen v s y) :
    Seen v s (fun t => Pairs m (R t) (c t) (a t) (x t) (y t)) := by
  have i := h.index
  unfold Pairs LiftRel
  repeat' first | apply Seen.rel | arithmetic_fact

theorem Seen.vals (q : Seen v s R) (h : Seen v s c) (r : Seen v s a) (l : Seen v s j)
    (d : Seen v s x) (u : Seen v s y) :
    Seen v s (fun t => Vals m (R t) (c t) (a t) (j t) (x t) (y t)) := by
  have e := h.output
  unfold Vals LiftRel
  repeat' first | apply Seen.rel | apply Seen.fiber | arithmetic_fact

theorem Seen.relation {p : X → Relation A} (q : Seen v s p)
    (e : Seen v s x) (t : Seen v s y) : Seen v s (fun z => p z (x z) (y z)) :=
  (q.use e).use t

end
end Arithmetic

end IIR

end

section
/-! 在元素和索引程序组成的同一数域内读取签名对及其一步展开。 -/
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

theorem Seen.sigRel (q : Seen v s R) (h : Seen v s c) :
    Seen v s (fun t => Sig m (R t) (c t)) := by
  apply Seen.lam
  intro Y u π i a b
  apply Seen.lam
  intro Z l τ j x d
  exact (q.map (Scope.chain i j)).sig (h.map (Scope.chain i j)) (b.map j) d

theorem Seen.valRel (q : Seen v s R) (h : Seen v s c) (r : Seen v s a) (f : Seen v s j) :
    Seen v s (fun t => Vals m (R t) (c t) (a t) (j t)) := by
  apply Seen.lam
  intro Y u π i a b
  apply Seen.lam
  intro Z l τ j x d
  have k : s.map l (fun z => π (τ z)) := Scope.chain i j
  exact (q.map k).vals (h.map k) (r.map k) (f.map k) (b.map j) d

theorem Seen.calls (q : Seen v s F) (h : Seen v s G)
    (a' : Seen v s a) (b' : Seen v s b) :
    Seen v s (fun t => Calls m (F t) (G t) (a t) (b t)) := by
  unfold Calls LiftRel
  repeat' first | apply Seen.relation | arithmetic_fact

macro "sig_fact" : tactic => `(tactic|
  first
  | assumption
  | apply Seen.based
  | apply Seen.sig
  | apply Seen.calls
  | apply Seen.onCode
  | apply Seen.valRel
  | apply Seen.pairs
  | apply Seen.vals
  | apply Seen.fiber
  | apply Seen.rel
  | apply Seen.packet
  | apply Seen.small
  | apply Seen.index
  | apply Seen.output
  | arithmetic_fact)

set_option maxHeartbeats 600000 in
theorem Seen.roll (q : Seen v s R) (h : Seen v s c) (g : Seen v s F)
    (a' : Seen v s a) (b' : Seen v s b) :
    Seen v s (fun t => Roll m (R t) (c t) (F t) (a t) (b t)) := by
  unfold Roll stopAt argAt recAt mark Ended
  repeat' sig_fact

end
end Arithmetic

end IIR

end

section
/-! 对额外规则只指定签名地址上的实际行为。其他辅助位留给载体。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

structure SupportsSig (m : Machine A) (p : Rules A) : Prop where
  step : ∀ T (c : Params A) x y, p.more T (c.entry m x y) ↔ SigStep m T c x y
  valid : ∀ T (c : Params A), p.valid T (c.code m) ↔ Solid m T c
  relation : ∀ T (c : Params A), p.relation T (c.code m) = Sig m T c

def Claims (m : Machine A) (c : Params A) (R : Relation A) (z : A) :=
  ∀ x y, z = c.entry m x y → R x y

theorem claims_iff :
    validOn m (Claims m c R) T ↔ (∀ x y, Sig m T c x y → R x y) := by
  constructor
  · exact fun h x y u => h _ u x y rfl
  rintro h _ p x y rfl
  exact h x y p

theorem Params.additional (m : Machine A) (c : Params A) : Additional m (c.code m) :=
  .inl ⟨_,rfl⟩

theorem Claims.visible {D : Type} {M : SetLogic.Model D} {w : D}
    {v : Arithmetic.View m M w} (c : Params A)
    (h : Arithmetic.Basic v R) : Arithmetic.Basic v (Claims m c R) := by
  unfold Arithmetic.Basic
  apply Arithmetic.Seen.lam
  intro X s π u x t
  have q := Arithmetic.Basic.any h s
  unfold Claims Params.entry mark
  repeat' first | apply Arithmetic.Seen.eq | apply Arithmetic.Seen.relation | arithmetic_fact

end Table

end IIR

end

section
/-! 对实际签名对做结构归纳。动机可以读整张末表，需在母模型的数域有界可表达。 -/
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

theorem deriveSig (q : Basic (actual f) R)
    (step : ∀ x y, Based (machine f) T u → Roll (machine f) T u R x y → R x y)
    {x y} (g : Sig (machine f) T u x y) : R x y := by
  refine claims_iff.mp (series.induct (Claims.visible u q) ?_) x y g
  intro S a _ _ b z h i j e
  subst z
  obtain ⟨t,v⟩ := (law.step ..).mp h
  exact step _ _ (Stable.based a.stable t)
    ((Stable.align a.stable t).roll (v.map (claims_iff.mp b)))

theorem unroll {x y} (g : Sig (machine f) T u x y) :
    SigStep (machine f) T u x y := by
  have q : Basic (actual f) (Sig (machine f) T u) :=
    (series.basic).sigRel (Seen.packet ..)
  refine claims_iff.mp (series.induct (Claims.visible u ?_) ?_) x y g
  · apply Seen.lam
    intro X s π _ a h
    apply Seen.lam
    intro Y t ρ e b v
    exact ((series.basic.any t).based (Seen.packet ..)).and
      ((series.basic.any t).roll (Seen.packet ..) (q.any t) (h.map e) v)
  rintro S a _ _ _ z h i j rfl
  exact a.sigStep ((law.step ..).mp h)

end
end Table

end IIR

end

section
/-! 反向和推移的签名归纳动机都只读数字表。 -/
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

end

section
/-! 只要最后一层在一步下封闭，其签名关系即为部分等价关系，且包含于每个可读的前不动点。 -/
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

end

section
/-! 受保护的检验可以读取负信息。只要保护条件成立，检验值必须对后继阶段双向保持。 -/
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

end

section
/-! 统一的有界检验分别针对整表与它所给出的数值关系。 -/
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

end

section
/-! 当输入域已不再改变，用一次有界收集取到同时满足所有程序输出要求的早阶段。 -/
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

end

section
/-! 在实际极限阶段封闭三个签名构造子。递归分枝使用全体相关的输出函数。 -/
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

end

section
/-! 追查实际首次登记表。除了解码保持，还给出登记前整张表在母域中的表达及逐位包含。 -/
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

theorem Series.last (h : Series (machine f) p n T) :
    ∃ (r : Run M w (machine f)) (a : D), r.rules = base (machine f) p ∧
      Basic (actual f) r.seed ∧ Mahlo r a ∧ T = r.state a := by
  cases h with
  | first g l e => exact ⟨_,_,g,by rw [e]; exact Basic.empty _,l,rfl⟩
  | next s g l e => exact ⟨_,_,g,by rw [e]; exact s.basic.raise _,l,rfl⟩

theorem Run.extendsAt (r : Run M w m) (e : Origin.Ordinal M a) (h : M.mem i a) :
    Extends m (r.state i) (r.state a) :=
  ⟨r.keep e h,fun {_} p => r.later e h p⟩

theorem Series.retained (s : Series (machine f) p n T) (e : Additional (machine f) k)
    (h : Has (machine f) T k) :
    ∃ S, Basic (actual f) S ∧ Extends (machine f) S T ∧ p.valid S k ∧
      Q (machine f) T k = p.relation S k := by
  have l (r : Run M w (machine f)) (a : D) (g : r.rules = base (machine f) p)
      (u : Basic (actual f) r.seed) (o : Origin.Ordinal M a)
      (b : ∃ i, M.mem i a ∧ r.award i k) :
      ∃ S, Basic (actual f) S ∧ Extends (machine f) S (r.state a) ∧ p.valid S k ∧
        Q (machine f) (r.state a) k = p.relation S k := by
    obtain ⟨i,x,v⟩ := b
    have d := v.2.1
    have c := r.decode o x v
    rw [g,moreYes _ _ _ e] at d
    rw [g,moreRel _ _ _ e] at c
    exact ⟨_,Run.basic u (o.lower x),r.extendsAt o x,d,c⟩
  induction s with
  | @first r a g o y =>
    rcases (r.has o.ordinal _).mp h with b|b
    · rw [y] at b; exact False.elim b
    exact l r a g (by rw [y]; exact Basic.empty _) o.ordinal b
  | @next r a n B v g o y ih =>
    rcases (r.has o.ordinal _).mp h with b|b
    · rw [y,hasRaise] at b
      rcases b with b|rfl
      · obtain ⟨U,u,z,d,t⟩ := ih b
        have j : Extends (machine f) B (r.state a) := by
          refine ⟨(extendsSeed y o v.checks).1,?_⟩
          intro z h
          apply Or.inl
          rw [y]
          exact Or.inl h
        exact ⟨_,u,z.chain j,d,(j.stable b).2.symm.trans t⟩
      simp [Additional,tower,markEq] at e
    exact l r a g (by rw [y]; exact v.basic.raise _) o.ordinal b

end
end Table

end IIR

end
