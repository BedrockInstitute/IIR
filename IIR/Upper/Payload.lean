module

public import IIR.Upper.Outputs

@[expose] public section

set_option autoImplicit false

/-! Identify the payload relation exactly as a dependent sum for each valid field. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : A → Relation A}

variable {o h l : A}

open Realize

def Paired (m : Machine A) (R : Relation A) (B : A → Relation A) : Relation A :=
  fun x y => ∃ f g v w, x = m.pair f v ∧ y = m.pair g w ∧ R f g ∧ B f v w

def Rest (m : Machine A) (T : Predicate A) (p : Key A) (z b : A)
    (F : A → A) (x : A) : Relation A :=
  fun v w => ∃ s, m.ap b (F x) = some s ∧ Pay m T p s z v w

def Layout (m : Machine A) (T : Predicate A) (p : Key A) :=
  ∀ s z x y, Pay m T p s z x y ↔ PayStep m T p s z x y

namespace Layout
variable (l₀ : Layout m T p)
include l₀

theorem stop (i o z : A) :
    Pay m T p (stopAt m i o) z = fun x y => Q m T p.index i z ∧ Last m p x y := by
  funext x y
  apply propext
  rw [l₀]
  simp [PayStep,Field,stopAt,argAt,recAt,markEq,pairEq]

theorem argument (h : Has m T a) (b z : A) :
    Pay m T p (argAt m a b) z = Paired m (Q m T a) (Rest m T p z b id) := by
  funext x y
  apply propext
  rw [l₀]
  simp [PayStep,Field,stopAt,argAt,recAt,markEq,pairEq,and_assoc,h,Paired,Rest]

theorem recursion (h : Has m T a) (j b z : A) :
    Pay m T p (recAt m a j b) z =
      Paired m (Many m T (Node m T p) a j) (Rest m T p z b (V m p.root)) := by
  funext x y
  apply propext
  rw [l₀]
  simp [PayStep,Field,stopAt,argAt,recAt,markEq,pairEq,and_assoc,h,Paired,Rest]

end Layout
end Table

end IIR

/-! With the first component fixed, related inputs give the same relation for the
second component. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o h l : A}

open Realize

theorem Paired.per {B : A → Relation A} (r : Per R)
    (k : ∀ x y, R x y → Per (B x) ∧ B x = B y) : Per (Paired m R B) where
  rev := by
    rintro _ _ ⟨x,y,v,w,rfl,rfl,h,g⟩
    obtain ⟨a,e⟩ := k x y h
    exact ⟨_,_,_,_,rfl,rfl,r.rev h,e ▸ a.rev g⟩
  comp := by
    rintro _ _ _ ⟨x,y,v,w,rfl,rfl,h,g⟩ ⟨y',z,w',u,k',rfl,q,i⟩
    obtain ⟨rfl,rfl⟩ := m.pair_inj k'
    obtain ⟨a,e⟩ := k x y h
    exact ⟨_,_,_,_,rfl,rfl,r.comp h q,a.comp g (e.symm ▸ i)⟩

theorem Last.per (m : Machine A) (p : Key A) : Per (Last m p) where
  rev := by
    rintro _ _ (⟨q,e⟩|⟨q,e⟩)
    · exact .inl ⟨q,e.symm⟩
    exact .inr ⟨q,e.symm⟩
  comp := by
    rintro _ _ _ (⟨q,e⟩|⟨q,e⟩) (⟨l,h⟩|⟨l,h⟩)
    · exact .inl ⟨q,e.1,h.2⟩
    · exact (m.nonzero _ (l.symm.trans q)).elim
    · exact (m.nonzero _ (q.symm.trans l)).elim
    exact .inr ⟨q,e.1,h.2⟩

theorem Authorized.many (ctx : Authorized m T c p) (cl : Full m T p)
    (pa : Per (Q m T a)) (t : Pairs m T c a j k) : Per (Many m T (Node m T p) a j) := by
  have same := (Pairs.per ctx.based pa).left t
  constructor
  · intro f g h x y r
    obtain ⟨u,v,e,l,w⟩ := same _ _ r
    obtain ⟨v',b,j,d,i,g,z⟩ := h _ _ (pa.rev r)
    obtain rfl := Option.some.inj (l.symm.trans b)
    have k := ctx.based.2.1.2.rev w
    rw [← ctx.index] at k
    exact ⟨u,e,d,j,g,i,cl.move k ((cl.per _).rev z)⟩
  intro f g f' h l x y r
  obtain ⟨u,e,j,d,i,g,z⟩ := h _ _ (pa.left r)
  obtain ⟨v,b,d',o,g',k',z'⟩ := l _ _ r
  obtain rfl := Option.some.inj (e.symm.trans b)
  obtain rfl := Option.some.inj (g.symm.trans g')
  exact ⟨_,e,j,o,i,k',(cl.per _).comp z z'⟩

end Table

end IIR

/-! Induct upwards on reversal, composition and change of index for payloads together. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o h l : A}

open Realize

variable {B : Relation A}

def Agrees (m : Machine A) (T : Predicate A) (p : Key A) (s : A) :=
  (∀ z x y, Pay m T p s z x y → Pay m T p s z y x) ∧
  (∀ z x y t, Pay m T p s z x y → Pay m T p s z y t → Pay m T p s z x t) ∧
  (∀ z i x y, Q m T p.index z i → Pay m T p s z x y → Pay m T p s i x y)

def Coherent (m : Machine A) (T : Predicate A) (c : Params A) (p : Key A) : Relation A :=
  fun s t => Sig m T c s t ∧ Agrees m T p s

theorem Agrees.per (h : Agrees m T p s) (z : A) : Per (Pay m T p s z) :=
  ⟨h.1 z _ _,h.2.1 z _ _ _⟩

theorem agrees (h : ∀ z, Per (Pay m T p s z))
    (k : ∀ z i x y, Q m T p.index z i → Pay m T p s z x y → Pay m T p s i x y) :
    Agrees m T p s :=
  ⟨fun z _ _ => (h z).rev,fun z _ _ _ => (h z).comp,k⟩

def SamePay (m : Machine A) (T : Predicate A) (c : Params A) (p : Key A) :=
  ∀ s t, Sig m T c s t → ∀ z, Pay m T p s z = Pay m T p t z

theorem pairedPayload {F : A → A} (ctx : Authorized m T c p)
    (eq : SamePay m T c p)
    (law : ∀ z, Pay m T p s z = Paired m R (Rest m T p z b F))
    (pe : Per R) (pr : Per B) (vf : ∀ x y, R x y → B (F x) (F y))
    (calls : Calls m B (Coherent m T c p) b d) : Agrees m T p s := by
  apply agrees
  · intro z
    rw [law]
    apply Paired.per pe
    intro x y t
    have u := vf x y t
    obtain ⟨l,r,k,q,v,w⟩ := calls _ _ u
    obtain ⟨l',r',k',q',v',_⟩ := calls _ _ (pr.right u)
    obtain rfl := Option.some.inj (q.symm.trans q')
    have same := eq _ _ (ctx.signatures.comp v (ctx.signatures.rev v')) z
    have left : Rest m T p z b F x = Pay m T p l z := by
      funext g h
      simp [Rest,k]
    have right : Rest m T p z b F y = Pay m T p l' z := by
      funext g h
      simp [Rest,k']
    rw [left,right]
    exact ⟨w.per z,same⟩
  intro z i x y t g
  rw [law] at g ⊢
  obtain ⟨u,v,w,o,rfl,rfl,h,r,a,k⟩ := g
  obtain ⟨l,_,a',_,_,ad⟩ := calls _ _ (vf _ _ h)
  obtain rfl := Option.some.inj (a.symm.trans a')
  exact ⟨_,_,_,_,rfl,rfl,h,_,a,ad.2.2 _ _ _ _ t k⟩
end Table

end IIR

/-! The relation laws for dependent sums cover both ordinary and recursive fields. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o h l : A}

open Realize

variable {B : Relation A}

theorem Authorized.coherent (ctx : Authorized m T c p)
    (h : Layout m T p) (cl : Full m T p) (d : Covers m T p (decoding m T c p))
    (eq : SamePay m T c p) (a : Roll m T c (Coherent m T c p) s t) :
    Agrees m T p s := by
  rcases a with ⟨i,u,_,_,rfl,_⟩|⟨a,b,a',b',rfl,_,e,l⟩|⟨a,j,b,a',k,b',rfl,_,e,o,l⟩
  · apply agrees
    · intro z
      rw [h.stop]
      exact ⟨fun q => ⟨q.1,(Last.per m p).rev q.2⟩,
        fun q r => ⟨q.1,(Last.per m p).comp q.2 r.2⟩⟩
    intro z v x y k g
    rw [h.stop,ctx.index] at g ⊢
    exact ⟨ctx.based.2.1.2.comp g.1 (ctx.position k),g.2⟩
  · have r := ctx.argSort e
    exact pairedPayload ctx eq (h.argument (ctx.based.1.2 _ _ e).1 b)
      r r (fun _ _ => id) l
  have y := (ctx.based.1.2 _ _ e).1
  exact pairedPayload ctx eq (h.recursion y j b)
    (ctx.many cl (ctx.argSort e) o) (ctx.values e o)
    (fun _ _ g => ctx.children d (.same ..) y g ctx.root ctx.root) l

def closeRoot (m : Machine A) (T : Predicate A) (p : Key A) : Motive A :=
  ⟨fun _ => True,fun _ _ _ _ => True,Pay m T p p.root⟩

theorem Agrees.node (h : Agrees m T p p.root) (d : Covers m S p (closeRoot m T p))
    (g : Extends m S T) : Needed m S p (closeRoot m T p) := by
  refine ⟨fun _ _ => True.intro,fun _ _ _ _ _ => True.intro,?_⟩
  intro z x y k
  rcases k with t|t|⟨i,r,l⟩|⟨i,r,l⟩
  · exact g.grows t
  · exact (h.per z).rev (d.2.2 _ _ _ t)
  · exact (h.per z).comp (d.2.2 _ _ _ r) (d.2.2 _ _ _ l)
  exact h.2.2 _ _ _ _ (g.grows r) (d.2.2 _ _ _ l)

end Table

end IIR

/-! The relation laws for payloads at signatures and inversion at nodes give bounded
induction motives. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

theorem Basic.coherent {T : Predicate A} (q : Basic v T) (p : Key A) (c : Params A) :
    Basic v (Table.Coherent m T c p) := by
  apply seen2
  intro X s a b h k
  have u := q.any s
  unfold Table.Coherent Table.Agrees
  repeat' read_fact

theorem Basic.closeRoot {T : Predicate A} (q : Basic v T) (p : Key A) :
    MotiveOK v (Table.closeRoot m T p) := by
  unfold MotiveOK Table.closeRoot
  refine ⟨?_,?_,?_⟩
  · apply seen1
    intro X s x h
    check_arithmetic
  · apply seen4
    intro X s x y z w h i j k
    check_arithmetic
  apply seen3
  intro X s x y z h i j
  exact (q.any _).pay (.address ..) (.fixed ..) h i j
end
end Arithmetic

end IIR

/-! The node relation at a valid root is exactly one unfolding of the payload
relation. Symmetry, composition and change of index add no elements. -/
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
theorem arrangement (p : Key (Digits M w)) : Layout (machine f) T p :=
  fun _ _ _ _ => payIff s _ _

include ctx
theorem samePay : SamePay (machine f) T c p :=
  fun _ _ h => payEq s (.here ctx) h

theorem agreesPay {u v : Digits M w} (k : Sig (machine f) T c u v) :
    Agrees (machine f) T p u := by
  have g := supports (machine f) (payloads (machine f))
  refine (deriveSig s g (s.basic.coherent p c) ?_ k).2
  intro a b t r
  exact ⟨(completeSig s g t).2 a b (r.map fun _ _ => And.left),
    ctx.coherent (arrangement s p) (closedCarrier s p) (reads s ctx) (samePay s ctx) r⟩

theorem unpack (z : Digits M w) :
    Node (machine f) T p z = Pay (machine f) T p p.root z := by
  have h := jointly s (s.basic.closeRoot p) (p := p)
    (fun _ g d => (agreesPay s ctx ctx.root).node d g)
  funext x y
  exact propext ⟨h.2.2 _ _ _,fun e => (closedCarrier s p).2.2 _ _ _ (.inl e)⟩

end
end Table

end IIR

/-! Higher-level signature equality yields lower-level carrier equality without moving
decoded values into the smaller level. -/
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

include s al
theorem formCarrier {i : Nat} (small : c.small = tower (machine f) i)
    (b : i ≤ j) (g : j < n)
    (v : Q (machine f) T (tower (machine f) j) p.index q.index)
    (h : Q (machine f) T c.index z k) :
    Q (machine f) T (tower (machine f) j)
      (p.type (machine f) z) (q.type (machine f) k) := by
  obtain ⟨S,t,e,eq⟩ := s.lower _ g
  have u := (s.checks.sound ((s.usable _ g).1)).rev v
  have a := inUniverse s al.first small b g v z
  have d := inUniverse s al.reverse.first small b g u k
  rw [eq] at a d ⊢
  refine ⟨a.1,d.1,?_⟩
  rw [(e.stable a.1).2,(e.stable d.1).2]
  exact (carrierEq s al h (e.grows a.1) (e.grows d.1)).2.2

end
end Table

end IIR
