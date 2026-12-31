module

public import IIR.Upper.Predecessors

@[expose] public section

set_option autoImplicit false

/-! The higher level supplies an admissible root signature and the actual output
family. The carrier itself requires only extensional agreement of index codes. -/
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

/-! Any two decoding programs compatible with the original signature can receive the
same payload. The decoded values are thus preserved on reversed and composed edges as
well. -/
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

/-! Use the node results already proved to obtain the entire family of decoded inputs
to a recursive field. -/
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

/-! At the terminal field, transport the output along equality of indices. The two
paths through different representatives give the same fibre relation. -/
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

/-! A family of decoded children determines the signature continuation. Both the
decoding roots and the continuation signatures can differ on the two sides. -/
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

/-! Induction over the actual stages treats the higher-level table only as a set
parameter already available in the ambient domain. -/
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
