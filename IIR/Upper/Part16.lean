import IIR.Upper.Part15

set_option autoImplicit false

section
/-! 对任意合格字段精确地读出载荷的依赖和。 -/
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

end

section
/-! 固定前一分量后，后件随相关的输入保持同一关系。 -/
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

end

section
/-! 载荷的反向、合成和指标换位一起向上归纳。 -/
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

end

section
/-! 依赖和的关系律覆盖普通字段和递归字段。 -/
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

end

section
/-! 签名上的载荷关系律和节点上的反演都是有界的归纳动机。 -/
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

end

section
/-! 合法根的节点关系恰是一次载荷。对称、合成与指标换位不会产生额外元素。 -/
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

end

section
/-! 低层载体等式从高层签名等式取得，无需把解码值送进小层。 -/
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

end

section
/-! 数字载体的联合归纳动机。只允许三个真实签名位置，
对已登记的每个位置分别陈述其载荷关系。 -/
namespace IIR.Counting
open Table
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {A : Type} {m : Machine A} {T S : Predicate A} {d : Nat} {e : A}
  {N : Relation A} {x y z u v t : A}

def numeralKey (m : Machine A) (d : Nat) (e : A) : Key A :=
  ⟨m.zero,pt m,signatureCode m d e⟩

def growth (m : Machine A) (d : Nat) (e : A) :=
  nextCode m (d+1) (m.pair e (m.succ m.zero))

def via (m : Machine A) (r b t : A) := t = r ∨ t = b ∨ t = seed m

def Same (N : Relation A) : Relation A := fun x y => ∃ i, N i x ∧ N i y
def OpenStep (m : Machine A) (N : Relation A) (x y : A) :=
  ∃ g h, x = m.pair g m.zero ∧ y = m.pair h m.zero ∧
    LiftRel (Same N) (m.ap g m.zero) (m.ap h m.zero)

def readDigits (m : Machine A) (N : Relation A) (r b : A) : Table.Motive A where
  visit := via m r b
  payload t _ x y :=
    (t = seed m → Apart m.zero x y) ∧ (t = b → OpenStep m N x y) ∧ (t = r → Same N x y)
  atNode _ := Same N

theorem visible_same {D X : Type} {M : Model D} {w : D}
    {v : View m M w} {s : Scope D X} {x y : X → A}
    (b : Basic v N) (h : Seen v s x) (k : Seen v s y) :
    Seen v s (fun j => Same N (x j) (y j)) := by
  unfold Same
  apply Seen.ex
  have g := (b.any _).use (Seen.new s v)
  exact (g.use h.down).and (g.use k.down)

theorem visible_open {D X : Type} {M : Model D} {w : D}
    {v : View m M w} {s : Scope D X} {x y : X → A}
    (b : Basic v N) (h : Seen v s x) (k : Seen v s y) :
    Seen v s (fun j => OpenStep m N (x j) (y j)) := by
  unfold OpenStep LiftRel
  repeat' first | apply visible_same b | arithmetic_fact

theorem visible_digits {D : Type} {M : Model D} {w : D}
    {v : View m M w} (n : Basic v N) (r b : A) :
    MotiveOK v (readDigits m N r b) := by
  constructor
  · apply seen1
    intro X s a h
    simp only [readDigits,via]
    check_arithmetic
  constructor
  · apply seen4
    intro X s a y c d t _ g k
    simp only [readDigits,Apart]
    repeat' first | apply visible_open n | apply visible_same n | arithmetic_fact
  apply seen3
  intro X s a y c _ h k
  exact visible_same n h k

end
end IIR.Counting

end

section
/-! 单步拆开数字的三个实际签名地址，区分普通字段和递归字段。
传入的是早表，可以尚未对任一载体封闭。 -/
namespace IIR.Counting
open Table
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {A : Type} {m : Machine A} {T S : Predicate A} {d : Nat} {e : A}
  {N : Relation A} {x y z u v t : A}

variable {p : Key A}

theorem key_eq (m : Machine A) (d : Nat) (e : A) :
    numberCode m d e = (numeralKey m d e).type m m.zero := rfl

theorem field_seed : ¬ Field m S p (seed m) x y t := by
  simp [Field,seed,stopAt,argAt,recAt,markEq]

theorem field_root :
    Field m S p (signatureCode m d e) x y t ↔
      Has m S (Table.two m) ∧ Q m S (Table.two m) x y ∧ m.ap (bundle m d e either) x = some t := by
  simp [Field,signatureCode,argAt,recAt,markEq,pairEq,and_assoc]

theorem field_growth :
    Field m S p (growth m d e) x y t ↔
      Has m S (pt m) ∧ Many m S (Node m S p) (pt m) (m.k₁ m.zero) x y ∧
      m.ap (tailCode m (d+1) (m.pair e (m.succ m.zero))) (Realize.V m p.root x) = some t := by
  simp [Field,growth,nextCode,argAt,recAt,markEq,pairEq,and_assoc]

theorem pay_seed (a : PayStep m S (numeralKey m d e) (seed m) z x y) :
    Apart m.zero x y := by
  rcases a with ⟨_,_,_,_,⟨_,k⟩|⟨q,_⟩⟩|⟨_,_,_,_,_,_,_,k,_⟩
  · exact k
  · exact False.elim (m.nonzero _ q.symm)
  exact False.elim (field_seed k)

def PairStep (m : Machine A) (S : Predicate A) (p : Key A) (s z x y : A) :=
  ∃ f g v w t, x = m.pair f v ∧ y = m.pair g w ∧
    Field m S p s f g t ∧ Pay m S p t z v w

theorem pay_root (a : PayStep m S p (signatureCode m d e) z x y) :
    PairStep m S p (signatureCode m d e) z x y := by
  rcases a with ⟨i,o,j,_⟩|k
  · simp [signatureCode,stopAt,argAt,markEq] at j
  exact k

theorem pay_growth (a : PayStep m S p (growth m d e) z x y) :
    PairStep m S p (growth m d e) z x y := by
  rcases a with ⟨i,o,j,_⟩|k
  · simp [growth,nextCode,stopAt,recAt,markEq] at j
  exact k

theorem asks (c : via m (signatureCode m d e) (growth m d e) t) (h : Request m t x) :
    x = Table.two m ∨ x = pt m := by
  rcases c with rfl|rfl|rfl <;>
    simp [Request,signatureCode,growth,nextCode,seed,stopAt,argAt,recAt,markEq,pairEq] at h <;>
    simp [h]

end
end IIR.Counting

end

section
/-! 已到的位置和有答的字段。普通分枝读取布尔码，
后继分枝在原表中要求单位码已经登记，由保持律退回单位实参。 -/
namespace IIR.Counting
open Table
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {A : Type} {m : Machine A} {T S : Predicate A} {d : Nat} {e : A}
  {N : Relation A} {x y z u v t : A}
variable {r : Rules A} {n : Nat} (h : m.Exact) (k : Checks m r n T)
  (a : Extends m S T) {p : Key A}
include h k a

theorem root_value (b : Field m S p (signatureCode m d e) x y t) :
    (x = m.zero ∧ y = m.zero ∧ t = seed m) ∨
    (x = m.succ m.zero ∧ y = m.succ m.zero ∧ t = growth m d e) := by
  obtain ⟨_,q,v⟩ := field_root.mp b
  have u : Q m T (Table.two m) x y := a.grows q
  rw [k.origin.correct.bit k.closed.bit] at u
  rcases u with ⟨rfl,rfl|rfl⟩
  · exact .inl ⟨rfl,rfl,Option.some.inj (v.symm.trans (eval_either_zero h d e))⟩
  exact .inr ⟨rfl,rfl,Option.some.inj (v.symm.trans (eval_either_next h d e))⟩

theorem growth_value (b : Field m S p (growth m d e) x y t) :
    t = seed m ∧ LiftRel (Node m S p m.zero) (m.ap x m.zero) (m.ap y m.zero) := by
  obtain ⟨i,q,v⟩ := field_growth.mp b
  refine ⟨Option.some.inj (v.symm.trans (tail_run h ..)),?_⟩
  have z : Q m S (pt m) m.zero m.zero := by
    rw [(a.stable i).2,k.origin.correct.unit k.closed.unit]
    exact ⟨rfl,rfl⟩
  obtain ⟨j,l,g⟩ := q _ _ z
  obtain rfl := Option.some.inj (l.symm.trans (m.kxy ..))
  exact g

theorem via_step
    (w : Covers m S (numeralKey m d e) (readDigits m N (signatureCode m d e) (growth m d e)))
    (j : ReachStep m S (numeralKey m d e) t) :
    via m (signatureCode m d e) (growth m d e) t := by
  rcases j with rfl | ⟨s,x,y,l,b⟩
  · exact .inl rfl
  have g : via m (signatureCode m d e) (growth m d e) s := w.1 _ l
  rcases g with rfl|rfl|rfl
  · rcases root_value h k a b with ⟨_,_,r⟩|⟨_,_,r⟩
    · exact .inr (.inr r)
    exact .inr (.inl r)
  · exact .inr (.inr (growth_value h k a b).1)
  exact (field_seed b).elim

theorem open_step
    (w : Covers m S (numeralKey m d e) (readDigits m N (signatureCode m d e) (growth m d e)))
    (j : PayStep m S (numeralKey m d e) (growth m d e) z x y) :
    OpenStep m N x y := by
  obtain ⟨f,g,u,v,t,rfl,rfl,b,q⟩ := pay_growth j
  obtain ⟨r,α,β,s,l,i⟩ := growth_value h k a b
  obtain ⟨rfl,rfl⟩ := (w.2.1 t z u v q).1 r
  exact ⟨f,g,rfl,rfl,α,β,s,l,w.2.2 _ _ _ i⟩

end
end IIR.Counting

end

section
/-! 在同一个内数上解释两个载荷，由数字唯一性处理节点关系的合成。
发码只用低层的单位和布尔，不要求表中已经有高层签名码。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)
open Table
variable {f} {T S : Predicate (Digits M w)} {n d : Nat}
    {e x y z : Digits M w} (s : Series (machine f) (rules (machine f)) n T)

def countMotive (f : Frame M w) (d : Nat) (e : Digits M w) :=
  readDigits (machine f) (Num f) (signatureCode (machine f) d e) (growth (machine f) d e)

include s in
theorem root_step (a : Extends (machine f) S T)
    (w : Covers (machine f) S (numeralKey (machine f) d e) (countMotive f d e))
    (j : PayStep (machine f) S (numeralKey (machine f) d e) (signatureCode (machine f) d e) z x y) :
    Same (Num f) x y := by
  obtain ⟨u,v,b,c,t,rfl,rfl,h,q⟩ := pay_root j
  rcases root_value (exactMachine f) s.checks a h with ⟨rfl,rfl,r⟩|⟨rfl,rfl,r⟩
  · obtain ⟨rfl,rfl⟩ := (w.2.1 _ _ _ _ q).1 r
    exact ⟨(machine f).zero,(num_zero f).mpr rfl,(num_zero f).mpr rfl⟩
  obtain ⟨g,g',rfl,rfl,x,y,k,l,i,o,u⟩ := (w.2.1 _ _ _ _ q).2.1 r
  exact ⟨(machine f).succ i,(num_next f).mpr ⟨_,_,rfl,k,o⟩,(num_next f).mpr ⟨_,_,rfl,l,u⟩⟩

theorem node_step (w : Covers (machine f) S (numeralKey (machine f) d e) (countMotive f d e))
    (j : NodeStep (machine f) S (numeralKey (machine f) d e) z x y) :
    Same (Num f) x y := by
  rcases j with q|q|⟨u,b,c⟩|⟨i,_,q⟩
  · exact (w.2.1 _ _ _ _ q).2.2 rfl
  · obtain ⟨i,h,g⟩ := w.2.2 _ _ _ q
    exact ⟨i,g,h⟩
  · obtain ⟨i,h,g⟩ := w.2.2 _ _ _ b
    obtain ⟨k,l,t⟩ := w.2.2 _ _ _ c
    obtain rfl := num_unique f g l
    exact ⟨i,h,t⟩
  exact w.2.2 _ _ _ q

include s

theorem full_recognition (d : Nat) (e : Digits M w) :
    Covers (machine f) T (numeralKey (machine f) d e) (countMotive f d e) := by
  apply Table.jointly s (visible_digits (num_basic f) _ _)
  intro S a w
  refine ⟨fun _ j => via_step (exactMachine f) s.checks a w j,?_,fun _ _ _ j => node_step w j⟩
  intro t z x y k
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact pay_seed k
  · rintro rfl
    exact open_step (exactMachine f) s.checks a w k
  rintro rfl
  exact root_step s a w k

theorem has_number (d : Nat) (e : Digits M w) :
    Has (machine f) T (numberCode (machine f) d e) := by
  rw [key_eq]
  apply issueCarrier s
  refine ⟨s.checks.closed.unit,?_⟩
  intro t a h k
  rcases asks ((full_recognition s d e).1 _ h) k with rfl|rfl
  · exact s.checks.closed.bit
  exact s.checks.closed.unit

theorem read_number {d : Nat} {e : Digits M w} (h : Q (machine f) T (numberCode (machine f) d e) x y) :
    Same (Num f) x y := by
  have u := has_number s d e
  rw [key_eq] at u h
  rw [readCarrier s u] at h
  exact (full_recognition s d e).2.2 _ _ _ h

end
end IIR.Counting

end

section
/-! 反向逐行给实际载荷。后继只要求两个实码在单位点的读数，
不要求程序相同，不要求在单位型外得到任何值。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)
open Table
variable {f} {T S : Predicate (Digits M w)} {n d : Nat}
    {e x y z : Digits M w} (s : Series (machine f) (rules (machine f)) n T)

include s

theorem pay_done (d : Nat) (e : Digits M w) :
    Pay (machine f) T (numeralKey (machine f) d e) (seed (machine f)) (machine f).zero (machine f).zero (machine f).zero := by
  apply (closedCarrier s _).2.1
  refine .inl ⟨(machine f).zero,(machine f).zero,rfl,?_,.inl ⟨rfl,rfl,rfl⟩⟩
  change Q (machine f) T (pt (machine f)) _ _
  rw [s.checks.origin.correct.unit s.checks.closed.unit]
  exact ⟨rfl,rfl⟩

theorem node_zero (d : Nat) (e : Digits M w) :
    Node (machine f) T (numeralKey (machine f) d e) (machine f).zero (startPayload (machine f)) (startPayload (machine f)) := by
  apply (closedCarrier s _).2.2
  apply Or.inl
  apply (closedCarrier s _).2.1
  refine .inr ⟨(machine f).zero,(machine f).zero,(machine f).zero,(machine f).zero,seed (machine f),rfl,rfl,?_,pay_done s d e⟩
  apply field_root.mpr
  refine ⟨s.checks.closed.bit,?_,eval_either_zero (exactMachine f) d e⟩
  rw [s.checks.origin.correct.bit s.checks.closed.bit]
  exact ⟨rfl,.inl rfl⟩

theorem node_next {g h : Digits M w}
    (u : (machine f).ap g (machine f).zero = some x) (v : (machine f).ap h (machine f).zero = some y)
    (p : Node (machine f) T (numeralKey (machine f) d e) (machine f).zero x y) :
    Node (machine f) T (numeralKey (machine f) d e) (machine f).zero (morePayload (machine f) g) (morePayload (machine f) h) := by
  apply (closedCarrier s _).2.2
  apply Or.inl
  apply (closedCarrier s _).2.1
  refine .inr ⟨(machine f).succ (machine f).zero,(machine f).succ (machine f).zero,_,_,growth (machine f) d e,rfl,rfl,?_,?_⟩
  · apply field_root.mpr
    refine ⟨s.checks.closed.bit,?_,eval_either_next (exactMachine f) d e⟩
    rw [s.checks.origin.correct.bit s.checks.closed.bit]
    exact ⟨rfl,.inr rfl⟩
  apply (closedCarrier s _).2.1
  refine .inr ⟨g,h,_,_,seed (machine f),rfl,rfl,?_,pay_done s d e⟩
  apply field_growth.mpr
  refine ⟨s.checks.closed.unit,?_,tail_run (exactMachine f) ..⟩
  intro i j a
  rw [s.checks.origin.correct.unit s.checks.closed.unit] at a
  obtain ⟨rfl,rfl⟩ := a
  exact ⟨(machine f).zero,(machine f).kxy ..,x,y,u,v,p⟩

end
end IIR.Counting

end
