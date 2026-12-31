module

public import IIR.Upper.Decoding

@[expose] public section

set_option autoImplicit false

/-! Joint induction in the carrier hierarchy establishes decoding. Reached prefixes
are well typed, and every root node yields related outputs under any related decoders. -/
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

/-! The smaller level need contain only the indices and actual field domains. Even
when higher-level outputs change the continuation signature, the carrier code is
issued at the specified data level. -/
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

/-! Equivalent indices and decoded values at related roots permit a change of carrier
program. -/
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

/-! To compare recursive continuations, first change the root at the same child and
then transfer the payload. -/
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

/-! Invert the carrier, payload and reachability judgements by one step. -/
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

/-! Both induction motives quantify only over numbers. -/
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

/-! Related signatures give the same node relation. Payloads at any valid continuation
signature also admit a change of root. -/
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
