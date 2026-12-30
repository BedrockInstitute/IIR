import IIR.Forcing.Part02

set_option autoImplicit false

section
/-! 每个有界式在保留小覆盖的换层中都双向传送。
    等价读作旧断言的回拉再取新 J，不能跳过这层 J。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

variable {R₁ : Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

def image (e : Obj X) (ρ : Fin k → Obj X) : Fin k → Obj X := fun a => act e (ρ a)
theorem imageChange (e : Obj X) (ρ : Fin k → Obj X) (m : Y → X) :
    change (image e ρ) m = image (e ∘ m) (change ρ m) := rfl
theorem imageCons (e x : Obj X) (ρ : Fin k → Obj X) :
    image e (SetLogic.cons x ρ) = SetLogic.cons (act e x) (image e ρ) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem Env.imageAt (h : Env E i F ρ) (q : Shift E i l j F O M N D₀ D₁ π φ e) :
    Env E (i+1) O (image e ρ) := fun a => q.map (h a)

def Portable (i l j : Nat) (A : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {F O : Obj X} {M N : Room X} {D₀ D₁ : Grid X}
    {π : Row X} {φ e : Obj X} {ρ : Fin k → Obj X},
    Shift E i l j F O M N D₀ D₁ π φ e → Reserved E l j M N π → Env E i F ρ →
    Kept E M N π l j (val i l F M D₀ A ρ) (val (i+1) j O N D₁ A (image e ρ))

theorem Portable.witness {A : Code (k+1)} (h : Portable i l j A) (y : Fin k) :
    Portable i l j (.seek y A) := by
  intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
  let v := (semantics q.target A).scope (ρ₀.imageAt q)
  refine q.existsKept (G:=openAt i l F M D₀ A ρ)
    (H:=openAt (i+1) j O N D₁ A (image e ρ)) v ?_ r (ρ₀ y)
  intro Y L m a u a₀
  rw [shiftOpen,shiftOpen,entry,entry,imageChange,← imageCons]
  exact h (q.pull u) (r.pull u) ((ρ₀.pull u).more a₀)

theorem portable (i l j : Nat) (A : Code k) : Portable i l j A := by
  induction A with
  | mem x y =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact q.membership r (ρ₀ x) (ρ₀ y)
  | deny _ h =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact r.negate (h q r ρ₀)
  | meet _ _ h g =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact r.combine (h q r ρ₀) (g q r ρ₀)
  | seek y _ h => exact h.witness y

end Bounded
end VTree

end IIR.Mahlo

end

section
/-! SetLogic.collect 的变元 0 是答复，1 是输入，其余按原顺序取旧域参数。
    量词体在每一对实际名字上的值就是代入这两个名字后的判断。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

variable {R₁ : Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

def binary (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (A : Code (k+2)) (ρ : Fin k → Obj X) : Matrix X :=
  fun r x y => val i j F M D A (SetLogic.cons (hold y) (SetLogic.cons (hold x) ρ)) r

theorem binaryAt (A : Code (k+2)) (ρ : Fin k → Obj X) (x y : Obj X) :
    holds (binary i j F M D₀ A ρ) x y = val i j F M D₀ A (SetLogic.cons y (SetLogic.cons x ρ)) := by
  funext r
  refine agrees A (SetLogic.cons (hold (y r)) (SetLogic.cons (hold (x r)) ρ)) _ r ?_
  intro z
  cases z using Fin.cases with
  | zero => rfl
  | succ t => cases t using Fin.cases <;> rfl

theorem binaryChange (A : Code (k+2)) (ρ : Fin k → Obj X) (m : Y → X) :
    binary i j F M D₀ A ρ ∘ m =
      binary i j (F ∘ m) (M.to m) (D₀ ∘ m) A (change ρ m) := by
  funext r x y
  have h := shiftVal (i:=i) (j:=j) (F:=F) (M:=M) (D₀:=D₀)
    A (SetLogic.cons (hold y) (SetLogic.cons (hold x) ρ)) m
  rw [consChange,consChange] at h
  exact congrFun h r

theorem regular (s : Sense E i j F M D₀) (A : Code (k+2)) (p : Env E i F ρ) :
    Regular E i j F M D₀ (binary i j F M D₀ A ρ) := by
  let v := semantics s A
  refine ⟨s,?_,?_⟩
  · intro Y L m x y r x₀ y₀
    rw [binaryChange,binaryAt]
    exact v.valid r (((p.pull r).more x₀).more y₀)
  · intro Y L m x y u z w r x₀ y₀ u₀ z₀ w₀ h d
    rw [binaryChange,binaryAt,binaryAt]
    let q := p.pull r
    exact v.cohere r ((q.more x₀).more y₀) ((q.more u₀).more z₀) w₀
      (((q.align (s.pull r) w₀).more h).more d)

theorem reflects (q : Shift E i l j F O M N D₀ D₁ π φ e)
    (g : Reserved E l j M N π) (A : Code (k+2)) (p : Env E i F ρ) :
    Reflects E i l j F O M N D₀ D₁ π φ e
      (binary i l F M D₀ A ρ) (binary (i+1) j O N D₁ A (image e ρ)) := by
  refine ⟨q,regular q.target A (p.imageAt q),?_⟩
  intro Y L m x y r x₀ y₀
  rw [binaryChange,binaryChange,binaryAt,binaryAt,imageChange,← imageCons,← imageCons]
  exact portable i l j A (q.pull r) (g.pull r) (((p.pull r).more x₀).more y₀)
end Bounded
end VTree

end IIR.Mahlo

end

section
/-! 把可继续扩张的语境和变动的名字域作为外部语义。停止断言可以是具体可及性在对象语法内的推导。 -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

structure Frame where
  World : Type 1
  D : World → Type
  Map : World → World → Type 1
  stay : ∀ {w}, Map w w
  comp : ∀ {w v u}, Map w v → Map v u → Map w u
  send : ∀ {w v}, Map w v → D w → D v
  here : ∀ {w} (x : D w), send stay x = x
  path : ∀ {w v u} (a : Map w v) (b : Map v u) (x : D w),
    send (comp a b) x = send b (send a x)
  stop : World → Prop
  keep : ∀ {w v}, Map w v → stop w → stop v
  seed : ∀ w, D w

namespace Frame
variable {M : Frame} {w v u : M.World}
abbrev Env (M : Frame) (n : Nat) (w : M.World) := Fin n → M.D w
def move (M : Frame) {w v} (a : M.Map w v) (ρ : M.Env n w) : M.Env n v :=
  fun i => M.send a (ρ i)

theorem still (ρ : M.Env n w) : M.move M.stay ρ = ρ := funext fun i => M.here (ρ i)
theorem past (a : M.Map w v) (b : M.Map v u) (ρ : M.Env n w) :
    M.move (M.comp a b) ρ = M.move b (M.move a ρ) :=
  funext fun i => M.path a b (ρ i)
theorem insert (a : M.Map w v) (ρ : M.Env n w) (x : M.D w) :
    M.move a (cons x ρ) = cons (M.send a x) (M.move a ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

abbrev Pred (M : Frame) (n : Nat) := {w : M.World} → M.Env n w → Prop
def Not (M : Frame) (P : M.Pred n) : M.Pred n :=
  fun {w} ρ => ∀ {v} (a : M.Map w v), P (M.move a ρ) → M.stop v

structure Truth (M : Frame) (n : Nat) where
  atW : M.Pred n
  push : ∀ {w v} (a : M.Map w v) {ρ : M.Env n w}, atW ρ → atW (M.move a ρ)
  stable : ∀ {w} {ρ : M.Env n w}, M.Not (M.Not atW) ρ → atW ρ

namespace Truth
variable {P Q : M.Truth n} {ρ : M.Env n w}

theorem clash (p : M.Not P.atW ρ) (t : P.atW ρ) : M.stop w :=
  p M.stay (by rw [still]; exact t)

theorem notMove (P : M.Pred n) (a : M.Map w v) (p : M.Not P ρ) :
    M.Not P (M.move a ρ) := by
  intro u b h
  exact p (M.comp a b) (by rw [past]; exact h)

def deny (P : M.Truth n) : M.Truth n where
  atW := M.Not P.atW
  push := by intro w v a ρ h; exact notMove P.atW a h
  stable := by
    intro w ρ h v a r
    exact h a (fun b k => clash (P := P) k (P.push b r))

theorem denyDeny (P : M.Truth n) (ρ : M.Env n w) :
    P.deny.deny.atW ρ ↔ P.atW ρ :=
  ⟨P.stable,fun t {_} a k => clash (P := P) k (P.push a t)⟩

end Truth
end Frame

end Beth

end IIR

end

section
/-! 相对停止断言的稳定真值。换世界时允许新增名字，故全称在每个后继位置取遍其名字域。 -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

namespace Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

def meet (P Q : M.Truth n) : M.Truth n where
  atW ρ := P.atW ρ ∧ Q.atW ρ
  push := by
    intro w v a ρ h
    exact ⟨P.push a h.1,Q.push a h.2⟩
  stable := by
    intro w ρ h
    constructor
    · exact P.stable fun a r => h a fun b t => r b t.1
    · exact Q.stable fun a r => h a fun b t => r b t.2

def join (P Q : M.Truth n) : M.Truth n := (P.deny.meet Q.deny).deny

def each (P : M.Truth (n+1)) : M.Truth n where
  atW := fun {w} ρ => ∀ {v} (a : M.Map w v) (x : M.D v), P.atW (cons x (M.move a ρ))
  push := by
    intro w v a ρ h u b x
    rw [← past]
    exact h (M.comp a b) x
  stable := by
    intro w ρ h v a x
    apply P.stable
    intro u b r
    refine h (M.comp a b) ?_
    intro y c e
    have t := e M.stay (M.send c (M.send b x))
    rw [still, past] at t
    apply r c
    rw [insert, insert]
    exact t

def someAt (P : M.Truth (n+1)) : M.Truth n := P.deny.each.deny

theorem every (P : M.Truth (n+1)) (e : P.each.atW ρ) (x : M.D w) :
    P.atW (cons x ρ) := by
  have t := e M.stay x
  rw [still] at t
  exact t

theorem pack (P : M.Truth (n+1)) (x : M.D w) (e : P.atW (cons x ρ)) :
    P.someAt.atW ρ := by
  intro v a h
  have t := P.push a e
  rw [insert] at t
  exact clash (P := P) (every _ h (M.send a x)) t

theorem equal {P Q : M.Truth n}
    (h : ∀ {w : M.World} (ρ : M.Env n w), P.atW ρ ↔ Q.atW ρ) : P = Q := by
  cases P
  cases Q
  congr 1
  funext w ρ
  exact propext (h ρ)

theorem involution (P : M.Truth n) : P.deny.deny = P := equal (denyDeny P)
theorem negAnd (P Q : M.Truth n) : P.deny.join Q.deny = (P.meet Q).deny := by
  unfold join
  rw [involution,involution]
theorem negOr (P Q : M.Truth n) : P.deny.meet Q.deny = (P.join Q).deny :=
  (involution _).symm
theorem negAll (P : M.Truth (n+1)) : P.deny.someAt = P.each.deny := by
  unfold someAt
  rw [involution]
theorem negEx (P : M.Truth (n+1)) : P.deny.each = P.someAt.deny :=
  (involution _).symm

end Frame.Truth
end Beth

end IIR

end

section
/-! 稳定谓词沿有限变量重命名。换基时实际搬动每个旧名字，新绑定量仍在新域取值。 -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

namespace Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

def subst (P : M.Truth m) (f : Ren m n) : M.Truth n where
  atW ρ := P.atW (ρ ∘ f)
  push := by
    intro w v a ρ h
    exact P.push (ρ := ρ ∘ f) a h
  stable := by
    intro w ρ h
    apply P.stable
    intro v a k
    exact h a k

theorem substSubst (P : M.Truth k) (g : Ren k m) (f : Ren m n) :
    (P.subst g).subst f = P.subst (f ∘ g) := rfl
theorem substDeny (P : M.Truth m) (f : Ren m n) :
    P.deny.subst f = (P.subst f).deny := rfl
theorem substMeet (P Q : M.Truth m) (f : Ren m n) :
    (P.meet Q).subst f = (P.subst f).meet (Q.subst f) := rfl
theorem substJoin (P Q : M.Truth m) (f : Ren m n) :
    (P.join Q).subst f = (P.subst f).join (Q.subst f) := rfl
theorem shift (x : M.D v) (a : M.Map w v) (f : Ren m n) :
    cons x (M.move a ρ) ∘ up f = cons x (M.move a (ρ ∘ f)) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem substEach (P : M.Truth (m+1)) (f : Ren m n) :
    P.each.subst f = (P.subst (up f)).each := by
  apply equal
  intro w ρ
  constructor
  · intro h v a x
    change P.atW (cons x (M.move a ρ) ∘ up f)
    rw [shift]
    exact h a x
  · intro h v a x
    change P.atW (cons x (M.move a (ρ ∘ f)))
    rw [← shift]
    exact h a x

theorem substSome (P : M.Truth (m+1)) (f : Ren m n) :
    P.someAt.subst f = (P.subst (up f)).someAt := by
  unfold someAt
  rw [substDeny,substEach,substDeny]

end Frame.Truth
end Beth

end IIR

end

section
/-! 解释 SetLogic 的原语法，包括极性、ad 及变元代换。ad 的具体内容留给各自的参照模型。 -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

structure Diagram (M : Frame) where
  mem : M.Truth 2
  ad : M.Truth 1

def two (x y : Fin n) : Ren 2 n := cons x (fun _ => y)
theorem pairSub (f : Ren m n) (x y : Fin m) : f ∘ two x y = two (f x) (f y) := by
  funext i
  cases i using Fin.cases <;> rfl

namespace Diagram
variable (d : Diagram M)

def val : {n : Nat} → F n → M.Truth n
  | _, .mem x y => d.mem.subst (two x y)
  | _, .nmem x y => (d.mem.subst (two x y)).deny
  | _, .ad x => d.ad.subst (fun _ => x)
  | _, .nad x => (d.ad.subst (fun _ => x)).deny
  | _, .and A B => (val A).meet (val B)
  | _, .or A B => (val A).join (val B)
  | _, .all A => (val A).each
  | _, .ex A => (val A).someAt

theorem opposite (A : F n) : d.val (neg A) = (d.val A).deny := by
  induction A with
  | mem | ad => rfl
  | nmem | nad => exact (involution _).symm
  | and _ _ h k => simp only [neg,val,h,k,negAnd]
  | or _ _ h k => simp only [neg,val,h,k,negOr]
  | all _ h => simp only [neg,val,h,negAll]
  | ex _ h => simp only [neg,val,h,negEx]

theorem renamed (f : Ren m n) (A : F m) : d.val (ren f A) = (d.val A).subst f := by
  induction A generalizing n with
  | mem | nmem => simp only [ren,val,substDeny,substSubst,pairSub]
  | ad | nad => rfl
  | and _ _ h k => simp only [ren,val,substMeet,h,k]
  | or _ _ h k => simp only [ren,val,substJoin,h,k]
  | all _ h => simp only [ren,val,substEach,h]
  | ex _ h => simp only [ren,val,substSome,h]

abbrev Holds (ρ : M.Env n w) (A : F n) := (d.val A).atW ρ

theorem replace (A : F (n+1)) (x : Fin n) :
    d.Holds ρ (inst A x) ↔ d.Holds (cons (ρ x) ρ) A := by
  have e : ρ ∘ cons x id = cons (ρ x) ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold Holds inst
  rw [renamed]
  exact iff_of_eq (congrArg (fun t => (d.val A).atW t) e)

end Diagram

end Beth

end IIR

end

section
/-! 一条相继式的反驳在任意后继仍成立。单结论反驳消去后，从双否定读出原稳定真值。 -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

namespace Diagram
variable {Γ Δ : Seq n} {A B : F n} {T : AxSet} {d : Diagram M}

def Refute (d : Diagram M) (ρ : M.Env n w) (Γ : Seq n) :=
  ∀ ⦃A : F n⦄, A ∈ Γ → (d.val A).deny.atW ρ

def Sound (d : Diagram M) (Γ : Seq n) :=
  ∀ {w} (ρ : M.Env n w), d.Refute ρ Γ → M.stop w

def Honors (d : Diagram M) (T : AxSet) :=
  ∀ ⦃A : F 0⦄, T A → ∀ ⦃w : M.World⦄ (ρ : M.Env 0 w), d.Holds ρ A

theorem Refute.head (e : d.Refute ρ (A :: Γ)) : (d.val A).deny.atW ρ :=
  e List.mem_cons_self
theorem Refute.tail (e : d.Refute ρ (A :: Γ)) : d.Refute ρ Γ :=
  fun _ h => e (List.mem_cons_of_mem _ h)
theorem Refute.more (e : d.Refute ρ Γ) (h : (d.val A).deny.atW ρ) :
    d.Refute ρ (A :: Γ) := by
  intro C c
  cases List.mem_cons.mp c with
  | inl p => exact p.symm ▸ h
  | inr p => exact e p

theorem Refute.push (e : d.Refute ρ Γ) (a : M.Map w v) : d.Refute (M.move a ρ) Γ :=
  fun C p => (d.val C).deny.push a (e p)

theorem Refute.weaken (e : d.Refute ρ Γ) (x : M.D w) :
    d.Refute (cons x ρ) (SetLogic.lift Γ) := by
  intro B h
  obtain ⟨C,p,rfl⟩ := List.mem_map.mp h
  unfold wk
  rw [renamed]
  exact e p

theorem Refute.select (e : d.Refute ρ Δ) (s : Γ ⊆ Δ) : d.Refute ρ Γ :=
  fun _ p => e (s p)

theorem Sound.take (h : d.Sound (A :: Γ)) (e : d.Refute ρ Γ) : d.Holds ρ A :=
  (d.val A).stable fun a p => h _ ((e.push a).more p)

theorem evacuate (d : Diagram M) (ρ : M.Env n w) : d.Refute ρ [] := by
  intro A a
  cases a

theorem Sound.one (h : d.Sound [A]) (ρ : M.Env n w) : d.Holds ρ A :=
  h.take (evacuate d ρ)

end Diagram
end Beth

end IIR

end

section
/-! 对原 SetLogic.Deriv 的所有推导规则归纳。切式无需有界，量词可在新位置接纳新名字。 -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

namespace Diagram
variable {Γ Δ : Seq n} {A B : F n} {T : AxSet} {d : Diagram M}

theorem sound (a : d.Honors T) (p : SetLogic.Deriv T Γ) : d.Sound Γ := by
  induction p with
  | init A =>
    intro w ρ h
    have u : (d.val (neg A)).deny.atW ρ := h.tail.head
    rw [opposite,involution] at u
    exact clash (P := d.val A) h.head u
  | @ax _ C c =>
    intro w ρ h
    refine clash (P := d.val (embed C)) h.head ?_
    unfold embed
    rw [renamed]
    exact a c (ρ ∘ Fin.elim0)
  | sub s _ h =>
    intro w ρ e
    exact h ρ (e.select s)
  | cut A _ _ h g =>
    intro w ρ e
    have t : d.Holds ρ (neg A) := Sound.take g e
    unfold Holds at t
    rw [opposite] at t
    exact h ρ (e.more t)
  | @and _ A B _ _ _ h g =>
    intro w ρ e
    exact clash (P := (d.val A).meet (d.val B)) e.head ⟨h.take e.tail,g.take e.tail⟩
  | @or _ A B _ _ h =>
    intro w ρ e
    have k : ((d.val A).deny.meet (d.val B).deny).atW ρ :=
      (denyDeny _ ρ).mp e.head
    exact h ρ ((e.tail.more k.2).more k.1)
  | @all _ A _ _ h =>
    intro w ρ e
    refine clash (P := (d.val A).each) e.head ?_
    intro v b x
    exact h.take ((e.tail.push b).weaken x)
  | ex A x _ h =>
    intro w ρ e
    have r := (d.replace A x).mp (h.take e.tail)
    exact clash (P := (d.val A).someAt) e.head (pack _ (ρ x) r)
  | fresh _ h =>
    intro w ρ e
    exact h _ (e.weaken (M.seed w))

theorem transfer (h : d.Honors T) {C : F 0} (p : Provable T C) (e : M.Env 0 w) :
    d.Holds e C :=
  Sound.one (sound h p) e

end Diagram
end Beth

end IIR

end

section
/-! 直接展开原否定、蕴涵、受限全称和全称闭包。蕴涵必须在每个可达位置保留。 -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

namespace Diagram
variable {Γ Δ : Seq n} {A B : F n} {T : AxSet} {d : Diagram M}

theorem applyAt (e : d.Holds ρ (imp A B)) (t : d.Holds ρ A) : d.Holds ρ B := by
  unfold Holds imp at e
  rw [val, opposite] at e
  apply (d.val B).stable
  intro v a r
  exact e a ⟨(denyDeny _ _).mpr ((d.val A).push a t),r⟩

theorem imply (f : ∀ {v} (a : M.Map w v), d.Holds (M.move a ρ) A → d.Holds (M.move a ρ) B) :
    d.Holds ρ (imp A B) := by
  unfold Holds imp
  rw [val,opposite]
  intro v a p
  exact clash (P := d.val B) p.2 (f a ((denyDeny _ _).mp p.1))

theorem stronger (a : M.Map w v) (p : d.Holds ρ A) : d.Holds (M.move a ρ) A :=
  (d.val A).push a p

theorem allAt {B : F (n+1)} (e : d.Holds ρ (.all B)) (x : M.D w) :
    d.Holds (cons x ρ) B := every (d.val B) e x

def Pair (x y : M.D w) : M.Env 2 w := cons x (fun _ => y)
def Has (d : Diagram M) (x y : M.D w) := d.mem.atW (Pair x y)

theorem lookup (ρ : M.Env n w) (x y : Fin n) :
    d.Holds ρ (.mem x y) ↔ d.Has (ρ x) (ρ y) := by
  have e : ρ ∘ two x y = Pair (ρ x) (ρ y) := by
    funext i
    cases i using Fin.cases <;> rfl
  change d.mem.atW (ρ ∘ two x y) ↔ _
  rw [e]
  rfl

theorem ship (a : M.Map w v) {x y : M.D w} (h : d.Has x y) :
    d.Has (M.send a x) (M.send a y) := by
  have e := d.mem.push a h
  rw [Pair, insert] at e
  exact e

theorem read {B : F (n+1)} {x : Fin n} (e : d.Holds ρ (ball x B)) (u : M.D w)
    (p : d.Has u (ρ x)) : d.Holds (cons u ρ) B := by
  have k : d.Holds ρ (.all (imp (.mem 0 x.succ) B)) := e
  refine applyAt (A := .mem 0 x.succ) ?_ ((lookup (cons u ρ) 0 x.succ).mpr p)
  exact allAt (d := d) (B := imp (.mem 0 x.succ) B) (ρ := ρ) k u

theorem bounded {B : F (n+1)} {x : Fin n}
    (f : ∀ {v} (a : M.Map w v) (u : M.D v), d.Has u (M.send a (ρ x)) →
      d.Holds (cons u (M.move a ρ)) B) : d.Holds ρ (ball x B) := by
  change d.Holds ρ (.all (imp (.mem 0 x.succ) B))
  intro v a u
  apply imply
  intro z b h
  rw [insert, ← past]
  have p := (lookup _ _ _).mp h
  change d.Has (M.send b u) (M.send b (M.send a (ρ x))) at p
  exact f (M.comp a b) _ (by rw [M.path]; exact p)

theorem openAll (e : d.Holds (w := w) Fin.elim0 (close A)) (σ : M.Env n w) :
    d.Holds σ A := by
  induction n with
  | zero =>
    have : σ = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [this]
    exact e
  | succ n ih =>
    let r := fun i : Fin n => σ i.succ
    have k : d.Holds (cons (σ 0) r) A := allAt (d := d) (B := A) (ρ := r) (ih (A := .all A) e r) (σ 0)
    have p : cons (σ 0) r = σ := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [p] at k
    exact k

end Diagram
end Beth

end IIR

end

section
/-! 逐坐标等价保持全部公式。量词步只要求实际延伸位置能给新名字一个自反证明。 -/
namespace IIR

namespace Beth
open SetLogic
variable {m n k : Nat}

open Frame Frame.Truth
variable {M : Frame} {w v : M.World} {ρ : M.Env n w}

structure EqualityLaw (d : Diagram M) where
  rel : ∀ {w}, M.D w → M.D w → Prop
  self : ∀ {w} (x : M.D w), rel x x
  push : ∀ {w v} (a : M.Map w v) {x y}, rel x y → rel (M.send a x) (M.send a y)
  mem : ∀ {w} {x y x' y' : M.D w}, rel x x' → rel y y' → (d.Has x y ↔ d.Has x' y')
  ad : ∀ {w} {x y : M.D w}, rel x y →
    (d.ad.atW (fun _ => x) ↔ d.ad.atW (fun _ => y))

namespace EqualityLaw

variable {d : Diagram M} (e : EqualityLaw d) {P Q : M.Truth n}

def Respects (P : M.Truth n) : Prop :=
  ∀ ⦃w : M.World⦄ {ρ σ : M.Env n w}, (∀ i, e.rel (ρ i) (σ i)) → (P.atW ρ ↔ P.atW σ)

theorem deny (p : e.Respects P) : e.Respects P.deny := by
  intro w ρ σ h
  exact ⟨fun k _ a t => k a ((p (fun i => e.push a (h i))).mpr t),
         fun k _ a t => k a ((p (fun i => e.push a (h i))).mp t)⟩

theorem meet (p : e.Respects P) (q : e.Respects Q) : e.Respects (P.meet Q) :=
  fun {_ _ _} h => and_congr (p h) (q h)

theorem each {P : M.Truth (n+1)} (p : e.Respects P) : e.Respects P.each := by
  intro w ρ σ h
  have sub : ∀ {v} (a : M.Map w v) (x : M.D v),
      P.atW (cons x (M.move a ρ)) ↔ P.atW (cons x (M.move a σ)) := by
    intro v a x
    apply p
    intro i
    cases i using Fin.cases
    · exact e.self x
    · exact e.push a (h _)
  exact ⟨fun k _ a x => (sub a x).mp (k a x),fun k _ a x => (sub a x).mpr (k a x)⟩

theorem atomic (i j : Fin n) : e.Respects ((d.mem).subst (two i j)) := by
  intro w ρ σ h
  exact (Diagram.lookup ρ i j).trans
    ((e.mem (h i) (h j)).trans (Diagram.lookup σ i j).symm)

theorem formula (A : F n) : e.Respects (d.val A) := by
  induction A with
  | mem x y => exact e.atomic x y
  | nmem x y => exact e.deny (e.atomic x y)
  | ad x => exact fun {_ _ _} h => e.ad (h x)
  | nad x => exact e.deny (P := d.ad.subst (fun _ => x)) (fun {_ _ _} h => e.ad (h x))
  | and _ _ p q => exact e.meet p q
  | or _ _ p q => exact e.deny (e.meet (e.deny p) (e.deny q))
  | all _ p => exact e.each p
  | ex _ p => exact e.deny (e.each (e.deny p))

end EqualityLaw
end Beth

end IIR

end
