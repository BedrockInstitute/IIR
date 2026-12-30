import IIR.Upper.Part14

set_option autoImplicit false

section
/-! 高层给出已准许的根签名以及实际输出族；载体本身只要求指标码在外延上相合。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {c : Params A} {o h l : A}

structure Authorized (m : Machine A) (T : Predicate A) (c : Params A) (p : Key A) : Prop where
  exactApp : m.Exact
  sound : Sound m T
  based : Based m T c
  index : Q m T p.index = Q m T c.index
  root : Sig m T c p.root p.root
  signatures : Per (Sig m T c)
  look : ∀ {s t}, Sig m T c s t → Roll m T c (Sig m T c) s t

theorem Per.lift {L : Relation A} (h : Per L) : Per (LiftRel L) := by
  constructor
  · rintro x y ⟨u,v,rfl,rfl,p⟩
    exact ⟨_,_,rfl,rfl,h.rev p⟩
  rintro x y z ⟨u,v,rfl,rfl,p⟩ ⟨v',w,q,rfl,t⟩
  obtain rfl := Option.some.inj q
  exact ⟨_,_,rfl,rfl,h.comp p t⟩

namespace Authorized
variable (ctx : Authorized m T c p)
include ctx

theorem fiber (t : Q m T c.index x x) : Per (Fiber m T c.output x) :=
  ctx.based.2.per ctx.sound t

theorem position (t : Q m T p.index x y) : Q m T c.index x y := ctx.index ▸ t

theorem argSort (t : Q m T c.small a b) : Per (Q m T a) :=
  ctx.sound (ctx.based.1.2 _ _ t).1

theorem values (t : Q m T c.small a b) (u : Pairs m T c a i j) :
    Per (Vals m T c a i) :=
  Vals.per ctx.based ctx.sound (ctx.argSort t) ((Pairs.per ctx.based (ctx.argSort t)).left u)

end Authorized

end Table

end IIR

end

section
/-! 同一载荷可交给任意两份与原签名相合的解码程序。这样逆边和合成边也保留读值。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {o h l : A}

open Realize
variable (m T c p)

def Cross (z x y : A) :=
  Q m T c.index z z ∧ ∀ r r', Sig m T c p.root r → Sig m T c p.root r' →
    LiftRel (Fiber m T c.output z) (m.ap (D m r) x) (m.ap (D m r') y)

def AtTail (s z x y : A) :=
  ∀ t t', Sig m T c s t → Sig m T c s t' → Q m T c.index z z ∧
    ∀ r r', Sig m T c p.root r → Sig m T c p.root r' →
      LiftRel (Fiber m T c.output z) (m.ap (F m r t) x) (m.ap (F m r' t') y)

def decoding : Motive A :=
  ⟨fun s => Sig m T c s s, AtTail m T c p, Cross m T c p⟩

variable {m T c p}

namespace Authorized
variable (ctx : Authorized m T c p)
include ctx

theorem node (d : Covers m S p (decoding m T c p))
    (g : Extends m S T) (h : NodeStep m S p z x y) : Cross m T c p z x y := by
  rcases h with t|t|⟨u,r,l⟩|⟨i,r,l⟩
  · have k := d.2.1 _ _ _ _ t
    exact ⟨(k _ _ ctx.root ctx.root).1,fun r r' u v => (k _ _ u v).2 _ _ u v⟩
  · obtain ⟨e,v⟩ := d.2.2 _ _ _ t
    exact ⟨e,fun a b s t => (ctx.fiber e).lift.rev (v b a t s)⟩
  · obtain ⟨e,v⟩ := d.2.2 _ _ _ r
    obtain ⟨_,w⟩ := d.2.2 _ _ _ l
    exact ⟨e,fun a b s t => (ctx.fiber e).lift.comp
      (v _ _ s ctx.root) (w _ _ ctx.root t)⟩
  obtain ⟨_,w⟩ := d.2.2 _ _ _ l
  have u := ctx.position (g.grows r)
  refine ⟨ctx.based.2.1.2.right u,?_⟩
  rw [← ctx.based.2.2.fiber u]
  exact w
end Authorized
end Table

end IIR

end

section
/-! 用先已成立的节点结论，得到作为递归字段输入的整批解码值。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {o h l : A}

open Realize
variable {r' : A}

namespace Authorized
variable (ctx : Authorized m T c p)
include ctx

theorem children (d : Covers m S p (decoding m T c p))
    (g : Extends m S T) (e : Has m S a) (v : Many m S (Node m S p) a j x y)
    (l : Sig m T c p.root r) (l' : Sig m T c p.root r') :
    Vals m T c a j (V m r x) (V m r' y) := by
  intro i k t
  rw [← (g.stable e).2] at t
  obtain ⟨z,u,b,w,h,n,q⟩ := v _ _ t
  rw [V_at ctx.exactApp _ h,V_at ctx.exactApp _ n]
  exact ⟨_,u,(d.2.2 _ _ _ q).2 _ _ l l'⟩

theorem vary (d : Covers m S p (decoding m T c p))
    (g : Extends m S T) (e : Has m S a) (v : Many m S (Node m S p) a j x y)
    (l : Sig m T c p.root r) (w : Per (Vals m T c a j)) :
    Vals m T c a j (V m p.root x) (V m r x) :=
  w.comp (ctx.children d g e v ctx.root ctx.root)
    (w.rev (ctx.children d g e v l ctx.root))

theorem followField (d : Covers m S p (decoding m T c p))
    (g : Extends m S T) (l : Sig m T c s s) (h : Field m S p s x y t) :
    Sig m T c t t := by
  rcases h with ⟨a,b,rfl,u,k,z⟩|⟨a,j,b,rfl,u,w,z⟩
  · obtain ⟨_,_,_,q,r⟩ := headArg (ctx.look l)
    obtain ⟨t',_,v,_,k⟩ := r _ _ (g.grows k)
    obtain rfl := Option.some.inj (z.symm.trans v)
    exact ctx.signatures.left k
  obtain ⟨_,_,_,_,q,_,r⟩ := headRec (ctx.look l)
  obtain ⟨t',_,v,_,k⟩ := r _ _ (ctx.children d g u w ctx.root ctx.root)
  obtain rfl := Option.some.inj (z.symm.trans v)
  exact ctx.signatures.left k

end Authorized
end Table

end IIR

end

section
/-! 终点沿指标相等运输输出；不同代表的两条路径均给出同一纤维关系。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {o h l : A}

open Realize
variable {r' : A}

namespace Authorized
variable (ctx : Authorized m T c p)
include ctx

theorem terminal (e : Q m T p.index i z) : AtTail m T c p (stopAt m i o) z x y := by
  intro t t' g h
  obtain ⟨a,b,rfl,u⟩ := headStop (ctx.look g)
  obtain ⟨a',b',rfl,v⟩ := headStop (ctx.look h)
  have l := ctx.position e
  refine ⟨ctx.based.2.1.2.right l,?_⟩
  intro r r' _ _
  rw [F_stop ctx.exactApp,F_stop ctx.exactApp,lifted,← ctx.based.2.2.fiber l]
  have k := ctx.fiber (ctx.based.2.1.2.left l)
  exact k.comp (k.rev u.2) v.2

theorem argument {b w f' g' : A}
    (e : Q m T a x y) (t : m.ap b x = some w)
    (ih : AtTail m T c p w z f' g') :
    AtTail m T c p (argAt m a b) z (m.pair x f') (m.pair y g') := by
  intro t₁ t₂ h₁ h₂
  obtain ⟨a₁,b₁,rfl,q,u⟩ := headArg (ctx.look h₁)
  obtain ⟨a₂,b₂,rfl,_,v⟩ := headArg (ctx.look h₂)
  obtain ⟨w₁,l,k,r,i⟩ := u _ _ ((ctx.argSort q).left e)
  obtain ⟨w₂,l',k',r',j⟩ := v _ _ e
  obtain rfl := Option.some.inj (t.symm.trans k)
  obtain rfl := Option.some.inj (t.symm.trans k')
  have h := ih _ _ i j
  refine ⟨h.1,?_⟩
  intro R R' L L'
  rw [F_arg ctx.exactApp _ _ _ r,F_arg ctx.exactApp _ _ _ r']
  exact h.2 _ _ L L'

end Authorized
end Table

end IIR

end

section
/-! 一批实子解码决定后续签名。左右两边使用的解码根与尾签名均可不同。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {o h l : A}

open Realize
variable {r' : A}

namespace Authorized
variable (ctx : Authorized m T c p)
include ctx

theorem recursive {w f' g' : A} (d : Covers m S p (decoding m T c p))
    (g : Extends m S T) (e : Has m S a) (v : Many m S (Node m S p) a j x y)
    (t : m.ap b (V m p.root x) = some w) (ih : AtTail m T c p w z f' g') :
    AtTail m T c p (recAt m a j b) z (m.pair x f') (m.pair y g') := by
  intro t₁ t₂ h₁ h₂
  obtain ⟨a₁,j₁,b₁,rfl,q,k,u⟩ := headRec (ctx.look h₁)
  obtain ⟨a₂,j₂,b₂,rfl,_,_,l⟩ := headRec (ctx.look h₂)
  have both {r r'} (o : Sig m T c p.root r) (o' : Sig m T c p.root r') :
      Q m T c.index z z ∧ LiftRel (Fiber m T c.output z)
        (m.ap (F m r (recAt m a₁ j₁ b₁)) (m.pair x f'))
        (m.ap (F m r' (recAt m a₂ j₂ b₂)) (m.pair y g')) := by
    obtain ⟨w₁,l₁,k₁,r₁,i⟩ := u _ _ (ctx.vary d g e v o (ctx.values q k))
    obtain ⟨w₂,l₂,k₂,r₂,k⟩ := l _ _ (ctx.children d g e v ctx.root o')
    obtain rfl := Option.some.inj (t.symm.trans k₁)
    obtain rfl := Option.some.inj (t.symm.trans k₂)
    have h := ih _ _ i k
    rw [F_rec ctx.exactApp _ _ _ _ r₁,F_rec ctx.exactApp _ _ _ _ r₂]
    exact ⟨h.1,h.2 _ _ o o'⟩
  exact ⟨(both ctx.root ctx.root).1,fun _ _ k l => (both k l).2⟩

end Authorized

namespace Authorized
variable (ctx : Authorized m T c p)
include ctx

theorem decodingStep (d : Covers m S p (decoding m T c p)) (g : Extends m S T) :
    Needed m S p (decoding m T c p) := by
  refine ⟨?_,?_,fun _ _ _ => ctx.node d g⟩
  · rintro t (rfl|⟨s,x,y,r,h⟩)
    · exact ctx.root
    exact ctx.followField d g (d.1 _ r) h
  intro s z x y h
  rcases h with ⟨i,o,rfl,l,_⟩|⟨f,g',r,l,t,rfl,rfl,h,q⟩
  · exact ctx.terminal (g.grows l)
  rcases h with ⟨a,b,rfl,_,e,k⟩|⟨a,j,b,rfl,w,e,k⟩
  · exact ctx.argument (g.grows e) k (d.2.1 _ _ _ _ q)
  exact ctx.recursive d g w e k (d.2.1 _ _ _ _ q)

end Authorized
end Table

end IIR

end

section
/-! 沿实际阶段的归纳只把高层表当作母域中已有的集合参数。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

open Realize
variable {p : X → Key A} {k f g o : X → A}

macro "read_fact" : tactic => `(tactic|
  first
  | assumption
  | apply Seen.act
  | apply Seen.eq
  | apply Seen.decode
  | apply Seen.rootOut
  | apply Seen.sig
  | apply Seen.fiber
  | apply Seen.packet
  | key_fact)

set_option maxHeartbeats 600000 in
theorem Basic.decodingOK {T : Predicate A} (q : Basic v T) (p : Key A) (c : Params A) :
    MotiveOK v (decoding m T c p) := by
  unfold MotiveOK decoding
  refine ⟨?_,?_,?_⟩
  · apply seen1
    intro X s x h
    exact (q.any s).sig (.packet ..) h h
  · apply seen4
    intro X s a b c' d l o k h
    have i := q.any s
    unfold AtTail LiftRel
    repeat' read_fact
  apply seen3
  intro X s a b c' l o k
  have i := q.any s
  unfold Cross LiftRel
  repeat' read_fact

end
end Arithmetic

end IIR

end

section
/-! 实际载体层次中的联合归纳完成解码。可达前缀均有型，每个根节点在任何相关解码下产生相关输出。 -/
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

include s
theorem authorized (v : Sig (machine f) T c p.root p.root)
    (index : Q (machine f) T p.index = Q (machine f) T c.index) :
    Authorized (machine f) T c p := by
  have g := supports (machine f) (payloads (machine f))
  have t := (unroll s g v).1
  exact ⟨exactMachine f,s.checks.sound,t,index,v,signaturePer s g (completeSig s g t),
    fun {_ _} h => (unroll s g h).2⟩

include ctx
theorem reads : Covers (machine f) T p (decoding (machine f) T c p) :=
  jointly s (s.basic.decodingOK p c) (fun _ h e => ctx.decodingStep e h)

theorem typedTail (r : Reached (machine f) T p x) : Sig (machine f) T c x x :=
  (reads s ctx).1 _ r

theorem decodeNode (r : Node (machine f) T p z x y) :
    Cross (machine f) T c p z x y :=
  (reads s ctx).2.2 _ _ _ r

end
end Table

end IIR

end

section
/-! 小层只需容纳指标和实际字段域。当高层的输出改变后续签名时，仍在原定数据层发出载体码。 -/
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

def Fits {A : Type} (m : Machine A) (T S : Predicate A) (c : Params A) (p : Key A) :=
  Has m S p.index ∧ ∀ x y, Q m T c.small x y → Has m S x

include s ctx in
theorem fill (e : Extends (machine f) S T) (h : Fits (machine f) T S c p) :
    Sufficient (machine f) S p := by
  refine ⟨h.1,?_⟩
  intro u a r t
  have k := ctx.look (typedTail s ctx (e.grows r))
  rcases t with ⟨b,rfl⟩|⟨j,b,rfl⟩
  · obtain ⟨a',_,_,q,_⟩ := headArg k
    exact h.2 _ _ q
  obtain ⟨a',_,_,_,q,_⟩ := headRec k
  exact h.2 _ _ q

include s ctx in
theorem lowCarrier (lo : Series (machine f) (rules (machine f)) j S)
    (e : Extends (machine f) S T) (h : Fits (machine f) T S c p)
    (z : Digits M w) : Has (machine f) S (p.type (machine f) z) :=
  issueCarrier lo (fill s ctx e h) z

include s ctx in
theorem inUniverse {i : Nat} (small : c.small = tower (machine f) i)
    (b : i ≤ j) (g : j < n) (v : Q (machine f) T (tower (machine f) j) p.index k)
    (z : Digits M w) :
    Q (machine f) T (tower (machine f) j) (p.type (machine f) z) (p.type (machine f) z) := by
  obtain ⟨S,t,e,h⟩ := s.lower _ g
  rw [h] at v ⊢
  have l : Fits (machine f) T S c p := by
    refine ⟨v.1,?_⟩
    intro x y q
    rw [small] at q
    have m := s.subtype b g q
    rw [h] at m
    exact m.1
  have a := lowCarrier s ctx t e l z
  exact ⟨a,a,rfl⟩

end
end Table

end IIR

end

section
/-! 相关根的等价指标与解码值允许更换载体程序。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {o h l : A}

open Realize

structure Allied (m : Machine A) (T : Predicate A) (c : Params A) (p q : Key A) : Prop where
  first : Authorized m T c p
  target : Q m T q.index = Q m T c.index
  flag : p.flag = q.flag
  roots : Sig m T c p.root q.root

def transfer (m : Machine A) (T : Predicate A) (c : Params A) (q : Key A) : Motive A :=
  ⟨fun _ => True, fun s z x y => ∀ t, Sig m T c s t → Pay m T q t z x y, Node m T q⟩

namespace Allied
variable (u : Allied m T c p q)
include u

theorem reverse : Allied m T c q p := by
  have h := u.first
  exact ⟨{ h with index := u.target, root := h.signatures.right u.roots },
    h.index,u.flag.symm,h.signatures.rev u.roots⟩

omit u in
theorem here (h : Authorized m T c p) : Allied m T c p p :=
  ⟨h,h.index,rfl,h.root⟩

theorem later (b : Full m T q) (d : Covers m S p (transfer m T c q))
    (g : Extends m S T) (h : NodeStep m S p z x y) : Node m T q z x y := by
  rcases h with t|t|⟨i,r,l⟩|⟨i,r,l⟩
  · exact b.2.2 _ _ _ (.inl (d.2.1 _ _ _ _ t _ u.roots))
  · exact (b.per z).rev (d.2.2 _ _ _ t)
  · exact (b.per z).comp (d.2.2 _ _ _ r) (d.2.2 _ _ _ l)
  apply b.move _ (d.2.2 _ _ _ l)
  rw [u.target]
  exact u.first.position (g.grows r)

theorem branches (b : Full m T q) (d : Covers m S p (transfer m T c q))
    (g : Extends m S T) (e : Has m S a) (v : Many m S (Node m S p) a j x y)
    (r : Q m T c.small a i) (l : Pairs m T c a j k) :
    Many m T (Node m T q) i k x y := by
  intro X Y h
  rw [← (u.first.based.1.2 _ _ r).2.2] at h
  obtain ⟨a₀,a₁,jx,kx,rel⟩ := l _ _ ((u.first.argSort r).left h)
  rw [← (g.stable e).2] at h
  obtain ⟨a₂,w,f₁,f₂,q₁,q₂,node⟩ := v _ _ h
  obtain rfl := Option.some.inj (jx.symm.trans w)
  rw [← u.target] at rel
  exact ⟨_,kx,_,_,q₁,q₂,b.move rel (d.2.2 _ _ _ node)⟩

end Allied
end Table

end IIR

end

section
/-! 比较递归尾时先以同一个实子换根，再转移载荷。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {o h l : A}

open Realize

namespace Allied
variable (al : Allied m T c p q)
include al

theorem field (cl : Full m T q) (d : Covers m S p (transfer m T c q))
    (g : Extends m S T) (h : Covers m S p (decoding m T c p))
    (v : Field m S p s x y w) (r : Sig m T c s t) :
    ∃ w', Field m T q t x y w' ∧ Sig m T c w w' := by
  have ctx := al.first
  rcases v with ⟨a,b,rfl,_,v,j⟩|⟨a,j,b,rfl,e,v,k⟩
  · obtain ⟨i,b',rfl,l,o⟩ := headArg (ctx.look r)
    have vx : Q m T a x y := g.grows v
    obtain ⟨w₀,w',h₁,h₂,rel⟩ := o _ _ ((ctx.argSort l).left vx)
    obtain rfl := Option.some.inj (j.symm.trans h₁)
    have qt := ctx.based.1.2 _ _ l
    rw [qt.2.2] at vx
    exact ⟨_,.inl ⟨_,_,rfl,qt.2.1,vx,h₂⟩,rel⟩
  obtain ⟨i,j',b',rfl,l,u,o⟩ := headRec (ctx.look r)
  obtain ⟨w₀,w',h₁,h₂,rel⟩ := o _ _ (ctx.vary h g e v al.roots (ctx.values l u))
  obtain rfl := Option.some.inj (k.symm.trans h₁)
  have qt := ctx.based.1.2 _ _ l
  exact ⟨_,.inr ⟨_,_,_,rfl,qt.2.1,al.branches cl d g e v l u,h₂⟩,rel⟩

theorem next (cl : Full m T q) (g : Extends m S T)
    (h : Covers m S p (decoding m T c p)) (d : Covers m S p (transfer m T c q)) :
    Needed m S p (transfer m T c q) := by
  refine ⟨fun _ _ => True.intro,?_,fun _ _ _ => al.later cl d g⟩
  intro s z x y step t rel
  apply cl.2.1
  rcases step with ⟨i,o,rfl,k,yes⟩|⟨f,g',r,l,w,rfl,rfl,v,u⟩
  · obtain ⟨i',o',rfl,u⟩ := headStop (al.first.look rel)
    have pe := al.first.based.2.1.2
    refine .inl ⟨_,_,rfl,?_,?_⟩
    · rw [al.target]
      exact pe.comp (pe.rev u.1) (al.first.position (g.grows k))
    unfold Last at *
    rwa [← al.flag]
  obtain ⟨w',e,q⟩ := al.field cl d g h v rel
  exact .inr ⟨_,_,_,_,_,rfl,rfl,e,d.2.1 _ _ _ _ u _ q⟩

end Allied
end Table

end IIR

end

section
/-! 载体、载荷和可达判断都能反演一步。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {o h l : A}

variable {B : Motive A}

def inspection (m : Machine A) (T : Predicate A) (p : Key A) : Motive A :=
  ⟨ReachStep m T p,PayStep m T p, NodeStep m T p⟩

theorem Covers.earlier (h : Covers m T p B) (e : Extends m S T) : Covers m S p B :=
  ⟨fun _ k => h.1 _ (e.grows k),fun _ _ _ _ k => h.2.1 _ _ _ _ (e.grows k),
    fun _ _ _ k => h.2.2 _ _ _ (e.grows k)⟩

theorem Extends.same (m : Machine A) (T : Predicate A) : Extends m T T :=
  ⟨fun {_} h => ⟨h,rfl⟩,fun h => h⟩

theorem examine (e : Extends m S T) : Needed m S p (inspection m T p) :=
  ⟨fun _ => e.reachStep,fun _ _ _ _ => e.payStep,fun _ _ _ => e.nodeStep⟩
end Table

end IIR

end

section
/-! 两种归纳动机仅量化数值。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

theorem Basic.inspection {T : Predicate A} (q : Basic v T) (p : Key A) :
    MotiveOK v (Table.inspection m T p) := by
  unfold MotiveOK Table.inspection
  refine ⟨?_,?_,?_⟩
  · apply seen1
    intro X s x h
    exact (q.any _).reachStep (.address ..) h
  · apply seen4
    intro X s x y z w h i j k
    exact (q.any _).payStep (.address ..) h i j k
  apply seen3
  intro X s x y z h i j
  exact (q.any _).nodeStep (.address ..) h i j

theorem Basic.transfer {T : Predicate A} (q : Basic v T) (p : Key A) (c : Params A) :
    MotiveOK v (Table.transfer m T c p) := by
  unfold MotiveOK Table.transfer
  refine ⟨?_,?_,?_⟩
  · apply seen1
    intro X s x h
    check_arithmetic
  · apply seen4
    intro X s x y z w h i j k
    have u := q.any s
    repeat' read_fact
  apply seen3
  intro X s x y z h i j
  exact (q.any _).node (.address ..) h i j
end
end Arithmetic

end IIR

end

section
/-! 相关签名给出同一个节点关系。任一合格尾签名的载荷也能换根。 -/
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

include s

theorem inspectCarrier (p : Key (Digits M w)) :
    Covers (machine f) T p (inspection (machine f) T p) :=
  jointly s (s.basic.inspection p) (fun _ e _ => examine e)

theorem payIff (r t : Digits M w) : Pay (machine f) T p r z x t ↔
    PayStep (machine f) T p r z x t :=
  ⟨(inspectCarrier s p).2.1 r z x t,(closedCarrier s p).2.1 r z x t⟩

include al
theorem shifted : Covers (machine f) T p (transfer (machine f) T c q) :=
  jointly s (s.basic.transfer q c) (fun _ e h =>
    al.next (closedCarrier s q) e ((reads s al.first).earlier e) h)

theorem payEq {r t : Digits M w} (h : Sig (machine f) T c r t)
    (z : Digits M w) : Pay (machine f) T p r z = Pay (machine f) T q t z := by
  funext x y
  exact propext ⟨fun k => (shifted s al).2.1 _ _ _ _ k _ h,
    fun k => (shifted s al.reverse).2.1 _ _ _ _ k _ (al.first.signatures.rev h)⟩

theorem nodeEq (h : Q (machine f) T c.index z k) :
    Node (machine f) T p z = Node (machine f) T q k := by
  funext x y
  refine propext ⟨fun r => (closedCarrier s q).move ?_ ((shifted s al).2.2 _ _ _ r),
    fun r => (closedCarrier s p).move ?_ ((shifted s al.reverse).2.2 _ _ _ r)⟩
  · rwa [al.target]
  rw [al.first.index]
  exact al.first.based.2.1.2.rev h

theorem carrierEq (h : Q (machine f) T c.index z k)
    (g : Has (machine f) T (p.type (machine f) z))
    (v : Has (machine f) T (q.type (machine f) k)) :
    TypeEq (machine f) T (p.type (machine f) z) (q.type (machine f) k) :=
  ⟨g,v,by rw [readCarrier s g,readCarrier s v,nodeEq s al h]⟩

end
end Table

end IIR

end
