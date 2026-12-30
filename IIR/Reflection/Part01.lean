import IIR.Forcing.Part07

set_option autoImplicit false

section
/-! 在对象层把自然数的输入分别化为布尔分枝、单位和一个带单位尾的递归字段。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

theorem shape (s : Sig E S) : Form E (Payload S) 0 :=
  (decoding E).payload s (sole E 0)

theorem shapeCong (s : Sig E S) (h : Sig E H) (w : EqAt E S H (K plain.sig)) :
    Same E (Payload S) (Payload H) 0 :=
  sameFill (basic E).sig (shape (basic E).sig.var) s h w

theorem input (b₀ : Bit E b) : Form E (Input b) 0 := shape (decision b₀)

theorem inputFamily (E : Base X) : TermAt E (K (lam entry)) (K (bool ⟶ U 0)) :=
  chooseType (bit E) (input (bit E).var)

theorem chooseShape (E : Base X) : Same E (Payload (K signature)) (K choices.ty) 0 := by
  let h := bit E
  let k := h.var
  let s := use (bit _) (basic _).sig (decideSig _) k
  let d := decision k
  let b := beta (bit _) (basic _).sig (decision (bit _).var) k
  let f := shapeCong s d b
  exact ((decoding E).argEq h (decideSig E) (sole E 0)).thenEq
    (sumRight h (chooseType h (shape s)) (lamEq h (univ _ 0) f))

theorem doneEq (E : Base X) : Same E (Payload (K done)) (K (unit 0)) 0 :=
  (decoding E).endEq (sole E 0) (sole E 0) (sole E 0)

theorem atZero (E : Base X) : Same E (K (entry yes)) (K (unit 0)) 0 :=
  (shapeCong (decision (trueBit E)) (terminal E) (yesSig E)).thenEq (doneEq E)

theorem functions (E : Base X) : Form E (K (unit 0 ⟶ ℕᵢ)) 0 := funSpace (one E 0) (nat E)

theorem branchTail (t : TermAt E f (K (unit 0 ⟶ ℕᵢ))) :
    Sig E (fun x => lam (fun _ => done) ⬝ plain.values Counting.v (lam fun _ => star 0) (f x)) ∧
    EqAt E (fun x => lam (fun _ => done) ⬝ plain.values Counting.v (lam fun _ => star 0) (f x))
      (K done) (K plain.sig) := by
  let u := (decoding E).values (one E 0) (pointMap E) t
  exact ⟨use (unitArrow E) (basic E).sig (keep (unitArrow E) (basic E).sig (terminal E)) u,
    unchanged (unitArrow E) (basic E).sig (terminal E) u⟩

theorem atBranch (E : Base X) : Same E (Payload (K branch)) (K Counting.step.ty) 0 := by
  let a := functions E
  let s := branchTail a.var
  let b := (shapeCong s.1 (terminal _) s.2).thenEq (doneEq _)
  let d := keep (unitArrow E) (basic E).sig (terminal E)
  exact ((decoding E).recEq (one E 0) (pointMap E) d (sole E 0)).thenEq
    (sumRight a (chooseType a (shape s.1)) (lamEq a (univ _ 0) b))

theorem atNext (E : Base X) : Same E (K (entry no)) (K Counting.step.ty) 0 :=
  (shapeCong (decision (falseBit E)) (branchSig E) (noSig E)).thenEq (atBranch E)

end Arithmetic

end Script

end IIR

end

section
/-! 联合替换两个依赖参数。先把末项抽象成 Π，再在原判断中使用应用同余。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

abbrev Row (X : Type) := Family (X × Term)
def useAt (H : Row X) (s t : Obj X) : Obj X := fun x => H ((x,s x),t x)

variable {D : Family X} {R L : Row X} {s t₀ p q : Obj X}
variable (h : Form E a i) (d : Form h.bind D j)
    (m : TermAt E s a) (n : TermAt E t₀ a) (e : EqAt E s t₀ a)
    (u₀ : TermAt E p (fill D s)) (v₀ : TermAt E q (fill D t₀))
    (k₀ : EqAt E p q (fill D s))

include h d m n e u₀ v₀ k₀

theorem together (r : Form d.bind R k) : Same E (useAt R s p) (useAt R t₀ q) k := by
  let b := sameBody h (funSpace d (univ _ k)) (chooseType d r) m n e
  let i₀ := m.insert h
  let i₁ := n.insert h
  let w := applyEq (d.wk i₀) (univ _ k) b u₀ k₀
  exact (letType (d.wk i₀) (r.wk (i₀.pair d)) u₀).rev.thenEq
    (w.thenEq (letType (d.wk i₁) (r.wk (i₁.pair d)) v₀))

theorem togetherBody (r : Form d.bind R k) (c : TermAt d.bind L R) :
    EqAt E (useAt L s p) (useAt L t₀ q) (useAt R s p) := by
  let b := sameBody h (makePi d r) (lambda d r c) m n e
  let i₀ := m.insert h
  let i₁ := n.insert h
  let a₀ := i₀.pair d
  let a₁ := i₁.pair d
  let w := applyEq (d.wk i₀) (r.wk a₀) b u₀ k₀
  let t := together h d m n e u₀ v₀ k₀ r
  exact (beta (d.wk i₀) (r.wk a₀) (c.pull a₀) u₀).rev.thenEq
    (w.thenEq ((beta (d.wk i₁) (r.wk a₁) (c.pull a₁) v₀).conv t.rev))

end Script

end IIR

end

section
/-! 依赖和按判断相等的族改写。两次投影沿原判断对应，第二次保留原来的依赖类型。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

variable {c : Obj X}

structure Recast (E : Base X) (a b c : Obj X) (i j : Nat) : Prop where
  base : Form E a i
  left : TermAt E b (fun x => a x ⟶ U j)
  right : TermAt E c (fun x => a x ⟶ U j)
  equiv : EqAt E b c (fun x => a x ⟶ U j)

namespace Recast
variable (h : Recast E a b c i j)
include h

theorem pairEq : Same E (fun x => (sum i j a b x).ty) (fun x => (sum i j a c x).ty)
    (max i j) := sumRight h.base h.left h.equiv

theorem fstEq (t : TermAt E f (fun x => (sum i j a c x).ty)) :
    EqAt E (fun x => (sum i j a b x).fst (f x)) (fun x => (sum i j a c x).fst (f x)) a := by
  let s := funSpace h.base (univ E j)
  let w := h.base.wk s.drop
  let r := sumForm w s.var
  let q := s.drop.comp r.drop
  exact togetherBody s r h.left h.right h.equiv (t.conv h.pairEq.rev) t
    (t.conv h.pairEq.rev).same (h.base.wk q)
    (proj₁ (h.base.wk q) (s.var.pull r.drop) r.var)

theorem sndEq (t : TermAt E f (fun x => (sum i j a c x).ty)) :
    EqAt E (fun x => (sum i j a b x).snd (f x)) (fun x => (sum i j a c x).snd (f x))
      (fun x => b x ⬝ (sum i j a b x).fst (f x)) := by
  let s := funSpace h.base (univ E j)
  let w := h.base.wk s.drop
  let r := sumForm w s.var
  let q := s.drop.comp r.drop
  let k := h.base.wk q
  let v := s.var.pull r.drop
  exact togetherBody s r h.left h.right h.equiv (t.conv h.pairEq.rev) t
    (t.conv h.pairEq.rev).same (mapType k v (proj₁ k v r.var)) (proj₂ k v r.var)
end Recast

end Script

end IIR

end

section
/-! 自然数的实际构造子、任意载荷的规范投影，以及布尔标签与后继支的判断同余。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def outer : SumTy := plain.normalPair ℕᵢ Counting.v bool (lam either) (star 0)
def inner : SumTy := plain.recPair ℕᵢ Counting.v (unit 0) (lam fun _ => star 0)
  (lam fun _ => done) (star 0)

theorem outerCast (E : Base X) : Recast E (K bool) (K outer.B) (K choices.B) 0 0 := by
  let s := bit E
  let g := use (bit _) (basic _).sig (decideSig _) s.var
  let d := decision s.var
  let b := beta (bit _) (basic _).sig (decision (bit _).var) s.var
  exact ⟨s,chooseType s (shape g),inputFamily E,
    lamEq s (univ _ 0) (shapeCong g d b)⟩

theorem innerCast (E : Base X) :
    Recast E (K (unit 0 ⟶ ℕᵢ)) (K inner.B) (K Counting.step.B) 0 0 := by
  let a := functions E
  let s := branchTail a.var
  let b := (shapeCong s.1 (terminal _) s.2).thenEq (doneEq _)
  exact ⟨a,chooseType a (shape s.1),constant a (one E 0),lamEq a (univ _ 0) b⟩

def tag (b f : Obj X) : Obj X := fun x => choices.pair (b x) (f x)
def marked (a : Obj X) : Obj X := fun x => choices.fst (a x)
def payloadOf (a : Obj X) : Obj X := fun x => choices.snd (a x)
def root (a : Obj X) : Obj X := fun x => plain.intro signature (star 0) (a x)
def recordStep (n : Obj X) : Obj X := fun x =>
  Counting.step.pair (lam fun _ => n x) (star 0)
def lookup (a : Obj X) : Obj X := fun x => Counting.step.fst (a x) ⬝ star 0
def succ (m : Obj X) : Obj X := fun x => Counting.next (m x)

abbrev Tagged (E : Base X) (a : Obj X) := TermAt E a (K choices.ty)
abbrev Record (E : Base X) (a : Obj X) := TermAt E a (K Counting.step.ty)

theorem toTag (s : Bit E b) (t : TermAt E f (Input b)) : Tagged E (tag b f) :=
  pack (bit E) (inputFamily E) s
    (t.conv (letType (bit E) (input (bit E).var) s).rev)

theorem markedBit (s : Tagged E a) : Bit E (marked a) :=
  proj₁ (bit E) (inputFamily E) s

theorem contents (s : Tagged E a) : TermAt E (payloadOf a) (Input (marked a)) :=
  (proj₂ (bit E) (inputFamily E) s).conv
    (letType (bit E) (input (bit E).var) (markedBit s))

theorem restore (s : Tagged E a) :
    EqAt E (tag (marked a) (payloadOf a)) a (K choices.ty) :=
  ((((etaLaw E 0 0).arg (bit E)).arg (inputFamily E)).arg s).eq

theorem roll (s : Tagged E a) : Num E (root a) :=
  (basic E).intro (sig E) (sole _ 0) (s.conv (chooseShape E).rev)

theorem startTag (E : Base X) : TermAt E (K (star 0)) (K (entry yes)) :=
  (sole E 0).conv (atZero E).rev

theorem start (E : Base X) : Num E (K Counting.zero) :=
  roll (toTag (trueBit E) (startTag E))

theorem record (s : Num E n) : Record E (recordStep n) :=
  pairOf (functions E) (one E 0) (keep (one E 0) (nat E) s) (sole _ 0)

theorem nextTag (s : Num E n) : TermAt E (recordStep n) (K (entry no)) :=
  (record s).conv (atNext E).rev

theorem increment (s : Num E n) : Num E (succ n) :=
  roll (toTag (falseBit E) (nextTag s))

theorem getChild (s : Record E a) : Num E (lookup a) :=
  use (one E 0) (nat E) (project (functions E) (one E 0) s) (sole _ 0)

end Arithmetic

end Script

end IIR

end

section
/-! 用原 Π 的 η 和单位唯一性重建后继的函数参数。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

theorem arrowEta (h : Form E a i) (w : Form E b j)
    (s : TermAt E f (fun x => a x ⟶ b x)) :
    EqAt E (fun x => lam fun y => f x ⬝ y) f (fun x => a x ⟶ b x) := by
  intro Γ x p
  let z := h.wk h.drop
  let t := w.wk h.drop
  have m := h.fresh p
  have e := (s.sub (E.proj p (h.has p))).sym
  have q := h.var.has m
  have v := (Deriv.app e q).conv ((t.wk z.drop).sub (z.visit m h.var))
  have u := Deriv.lam (h.has p) (t.has m) v
  change Deriv (.tm Γ _ (.lam (.app (atΓ Γ f x).wk
    (bound Γ.length (atΓ Γ a x :: Γ).length))) _) at u
  rw [newest] at u
  exact u.trans (s.has p).eta

theorem singletonEta (w : Form E a i) (s : TermAt E f (fun x => unit 0 ⟶ a x)) :
    EqAt E (fun x => lam fun _ => f x ⬝ star 0) f (fun x => unit 0 ⟶ a x) := by
  let h := one E 0
  let c := w.wk h.drop
  let u := arrowEq (one _ 0) c (s.pull h.drop).same (sole _ 0) (((unique _ 0).arg h.var).eq.rev)
  exact (lamEq h c u).thenEq (arrowEta h w s)

theorem pairChange {p p' q q' : Obj X} (h : Form E a i) (d : Form E b j)
    (s : TermAt E p a) (u : TermAt E q b) (e : EqAt E p p' a) (f : EqAt E q q' b) :
    EqAt E (fun x => (times i j (a x) (b x)).pair (p x) (q x))
      (fun x => (times i j (a x) (b x)).pair (p' x) (q' x))
      (fun x => (times i j (a x) (b x)).ty) := by
  let m := d.wk h.drop
  let t := h.drop.comp m.drop
  exact togetherBody h m s (EqAt.right h s e) e u (EqAt.right d u f) f
    ((timesForm h d).wk t)
    (pairOf (h.wk t) (d.wk t) (h.var.pull m.drop) m.var)

end Script

end IIR

end

section
/-! 消去由调用者选择同一整族码的前提。开放变量位置的解码见证经 λ 和 Π 的 η 给出判断相等的整族。 -/
namespace IIR

namespace Hull
open Write Script
open Mahlo (level hold line answers trivialMap flag flagType key keyType along only)

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

theorem Active.rewrite (c : Active E i O W D S) (s : Sig E i O S) (r : Sig E i O R)
    (e : EqAt E S R (sig i O)) : Active E i O W D R :=
  ⟨c.carrier,fun h q => c.deliver h
    (recast (c.carrier.pull h) (s.pull h) (r.pull h) (e.pull h) q)⟩

theorem replaceAt (c : Active E i O W D (fill Q u)) (h : Form E A j)
    (s : Sig h.bind i (O ∘ Prod.fst) Q) (a₀ : TermAt E u A) (b₀ : TermAt E v A)
    (e : EqAt E u v A) : Active E i O W D (fill Q v) :=
  c.rewrite (s.pull (a₀.insert h)) (s.pull (b₀.insert h))
    (sameBody h ((typed c.result).wk h.drop) s a₀ b₀ e)

theorem named (c : Active E i O W D (askOne i O Q))
    (s : Sig c.result.bind i (O ∘ Prod.fst) Q) (v : Has E O W D u) :
    Active E i O W D (fill Q u) := by
  obtain ⟨_,t₀,e⟩ := v
  let a₀ := point c.carrier t₀
  exact replaceAt (single c s t₀) c.result s a₀ (e.right c.result a₀) e

def Each (h : Form E A i) (O W D f : Obj X) : Prop :=
  Has h.bind (O ∘ Prod.fst) (W ∘ Prod.fst) (D ∘ Prod.fst) (act (f ∘ Prod.fst) Prod.snd)

theorem gather (p : Marked E i O W D) (h : Form E A i)
    (v : TermAt E f (line A O)) (k : Each h O W D f) :
    ∃ t, TermAt E t (line A W) ∧ EqAt E (answers D t) f (line A O) := by
  obtain ⟨g,l,e⟩ := k
  have o : Form E O (i+1) := p.outputs
  have w : Form E W i := p.carrier
  have b : TermAt E D (line W O) := p.readout
  let a := funLam h w l
  let t := use (h.wk h.drop) (w.wk h.drop) (a.pull h.drop) h.var
  let q := beta (X := X × Term) (v := fun z => g (z.1.1,z.2)) (h.wk h.drop) ((w.wk h.drop).wk (h.wk h.drop).drop)
    (l.pull (h.drop.pair h)) h.var
  let j := (arrowEq (w.wk h.drop) (o.wk h.drop) (b.pull h.drop).same t q).thenEq e
  exact ⟨_,a,(lamEq h (o.wk h.drop) j).thenEq (arrowEta h o v)⟩

theorem together (c : Active E i O W D (ask i O A (abs Q))) (h : Form E A i)
    (s : Sig (famTy c.result h).bind i (O ∘ Prod.fst) Q)
    (v : TermAt E f (line A O)) (k : Each h O W D f) :
    Active E i O W D (fill Q f) := by
  obtain ⟨_,a,e⟩ := gather c.carrier h v k
  exact replaceAt (batch c h s a) (famTy c.result h) s (readAll c.carrier h a) v e

end Hull

end IIR

end

section
/-! 有限规则表由外层递归展开成标准签名。递归参数的后缀只看大输出，允许从中取出下一批的小定义域。 -/
namespace IIR

namespace Hull
open Write Script
open Mahlo (level hold line answers trivialMap flag flagType key keyType along only)

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

inductive Rule : Type → Type 1 where
  | done {X : Type} (u : Obj X) : Rule X
  | both {X : Type} (r s : Rule X) : Rule X
  | take {X : Type} (A : Obj X) (r : Rule (X × Term)) : Rule X
  | prev {X : Type} (r : Rule (X × Term)) : Rule X
  | many {X : Type} (A : Obj X) (r : Rule (X × Term)) : Rule X

def Rule.compile (i : Nat) {X : Type} (O : Obj X) : Rule X → Obj X
  | .done u => endSig i O u
  | .both r s => join i O (r.compile i O) (s.compile i O)
  | .take A r => add i O A (abs (r.compile i (O ∘ Prod.fst)))
  | .prev r => askOne i O (r.compile i (O ∘ Prod.fst))
  | .many A r => ask i O A (abs (r.compile i (O ∘ Prod.fst)))

inductive Legal (i : Nat) : {X : Type} → Base X → Obj X → Rule X → Prop where
  | done {X : Type} {E : Base X} {O u : Obj X} (v : TermAt E u O) : Legal i E O (.done u)
  | both {X : Type} {E : Base X} {O : Obj X} {r s : Rule X} (a : Legal i E O r) (b : Legal i E O s) :
      Legal i E O (.both r s)
  | take {X : Type} {E : Base X} {O A : Obj X} {r : Rule (X × Term)}
      (h : Form E A i) (a : Legal i h.bind (O ∘ Prod.fst) r) : Legal i E O (.take A r)
  | prev {X : Type} {E : Base X} {O : Obj X} {r : Rule (X × Term)}
      (o : Form E O (i+1)) (a : Legal i o.bind (O ∘ Prod.fst) r) : Legal i E O (.prev r)
  | many {X : Type} {E : Base X} {O A : Obj X} {r : Rule (X × Term)}
      (o : Form E O (i+1)) (h : Form E A i)
      (a : Legal i (famTy o h).bind (O ∘ Prod.fst) r) : Legal i E O (.many A r)

theorem Legal.compile {r : Rule X} (a : Legal i E O r) (o : Form E O (i+1)) :
    Sig E i O (r.compile i O) := by
  induction a with
  | done v => exact stop o v
  | both _ _ c d => exact combine o (c o) (d o)
  | take h _ c => exact addLam o h (c (o.wk h.drop))
  | prev _ _ c => exact request o (c (o.wk o.drop))
  | many _ h _ c => exact askLam o h (c (o.wk (famTy o h).drop))

/-- 给定投影 m，逐行检查实参在目标上下文 L 的类型。子调用给出 W 中的项，传下去的是它的解码。
    另可按指定的大输出调用，给出单个码或一个可换基的开放推导即可，不要求预交一族码。 -/
inductive Call (i : Nat) (L : Base Y) (O W D : Obj Y) : {X : Type} → (Y → X) → Rule X → Obj Y → Prop where
  | done {X : Type} {m : Y → X} {u : Obj X} : Call i L O W D m (.done u) (u ∘ m)
  | left {X : Type} {m : Y → X} {r s : Rule X} {v : Obj Y}
      (a : Call i L O W D m r v) : Call i L O W D m (.both r s) v
  | right {X : Type} {m : Y → X} {r s : Rule X} {v : Obj Y}
      (a : Call i L O W D m s v) : Call i L O W D m (.both r s) v
  | take {X : Type} {m : Y → X} {A : Obj X} {r : Rule (X × Term)} {v t : Obj Y}
      (k : TermAt L t (A ∘ m)) (a : Call i L O W D (fun z => (m z,t z)) r v) :
      Call i L O W D m (.take A r) v
  | prev {X : Type} {m : Y → X} {r : Rule (X × Term)} {v t : Obj Y}
      (k : TermAt L t W) (a : Call i L O W D (fun z => (m z,act D t z)) r v) :
      Call i L O W D m (.prev r) v
  | many {X : Type} {m : Y → X} {A : Obj X} {r : Rule (X × Term)} {v t : Obj Y}
      (k : TermAt L t (line (A ∘ m) W)) (a : Call i L O W D (fun z => (m z,answers D t z)) r v) :
      Call i L O W D m (.many A r) v

  | named {X : Type} {m : Y → X} {r : Rule (X × Term)} {v t : Obj Y}
      (k : Has L O W D t) (a : Call i L O W D (fun z => (m z,t z)) r v) :
      Call i L O W D m (.prev r) v
  | together {X : Type} {m : Y → X} {A : Obj X} {r : Rule (X × Term)} {v t : Obj Y}
      (h : Form L (A ∘ m) i) (b : TermAt L t (line (A ∘ m) O)) (k : Each h O W D t)
      (a : Call i L O W D (fun z => (m z,t z)) r v) :
      Call i L O W D m (.many A r) v

end Hull

end IIR

end

section
/-! 任意良型的外部有限规则表同时有小闭包。大输出可同时看作名字、世界、公式与类型；没有要求它们各自为小。 -/
namespace IIR

namespace Hull
open Write Script
open Mahlo (level hold line answers trivialMap flag flagType key keyType along only)

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

variable {r : Rule X} {m : Y → X} {w d y : Obj Y}

theorem execute (a : Legal i E O r) (o : Form E O (i+1)) (h : Arrow L E m)
    (c : Active L i (O ∘ m) w d (r.compile i O ∘ m)) (q : Call i L (O ∘ m) w d m r y) :
    Has L (O ∘ m) w d y := by
  induction a generalizing y with
  | done v =>
    cases q
    exact finish c (v.pull h)
  | both u v s t =>
    let k := split c ((u.compile o).pull h) ((v.compile o).pull h)
    cases q with
    | left p => exact s o h k.1 p
    | right p => exact t o h k.2 p
  | @take X E O A r k b f =>
    cases q with
    | take v p =>
      let z := o.wk k.drop
      let l := input (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2)) c (k.wk h) ((b.compile z).pull (h.pair k)) v
      exact f z (along h k v) l p
  | @prev X E O r _ b f =>
    cases q with
    | prev v p =>
      let z := o.wk o.drop
      let l := single (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2)) c ((b.compile z).pull (h.pair o)) v
      exact f z (along h o (point c.carrier v)) l p
    | named v p =>
      let z := o.wk o.drop
      let l := named (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2)) c
        ((b.compile z).pull (h.pair o)) v
      obtain ⟨_,t₀,e⟩ := v
      exact f z (along h o (e.right c.result (point c.carrier t₀))) l p
  | @many X E O A r _ k b f =>
    cases q with
    | many v p =>
      let t := famTy o k
      let z := o.wk t.drop
      let l := batch (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2)) c (k.wk h) ((b.compile z).pull (h.pair t)) v
      exact f z (along h t (readAll c.carrier (k.wk h) v)) l p
    | together _ v d₀ p =>
      let t := famTy o k
      let z := o.wk t.drop
      let l := together (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2))
        c (k.wk h) ((b.compile z).pull (h.pair t)) v d₀
      exact f z (along h t v) l p

structure Closed (E : Base X) (i : Nat) (O W D : Obj X) (r : Rule X) : Prop where
  small : Form E W i
  display : TermAt E D (line W O)
  closed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Call i L (O ∘ m) (W ∘ m) (D ∘ m) m r u → Has L (O ∘ m) (W ∘ m) (D ∘ m) u

theorem generate (o : Form E O (i+1)) (a : Legal i E O r) :
    Closed E i O (box i O (r.compile i O)) (output i O (r.compile i O)) r := by
  let b := root o (a.compile o)
  exact ⟨b.small,b.decode,fun h => execute a o h (b.pull h)⟩

theorem simultaneous (o : Form E O (i+1)) (a : Legal i E O r) :
    ∃ W D, Closed E i O W D r :=
  ⟨_,_,generate o a⟩

end Hull

end IIR

end

section
/-! 依 LayerTheory 的原式。核对有限环境、参数方向和有界性。
    第一次反射的子域来自真实的原小闭包，母域仍是旧名域。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

namespace Ledger

def localAsk (L : SetLogic.Fragment) (B : F (k+2)) : F (k+1) :=
  .and (SetLogic.inside 0 L) (SetLogic.parameters (n := k) Fin.succ 0 (limit (ask B)))

def body (L : SetLogic.Fragment) (B : F (k+2)) : F k :=
  imp (ask B) (.ex (localAsk L B))
def principle (L : SetLogic.Fragment) (B : F (k+2)) := SetLogic.close (body L B)

end Ledger
end VTree.Tower

end IIR.Mahlo

end

section
/-! 一个原对象类型如何表示可随任意实际换基再使用的问题。
    全称允许先扩大语境再取实参，存在读回的是当前语境里的实际项。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

abbrev Question (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Prop

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}

namespace Question
def yes (A : Obj X) : Question X := fun L m => Able L (A ∘ m)
def alongMap (P : Question X) (m : Y → X) : Question Y := fun K n => P K (m ∘ n)
def join (P Q : Question X) : Question X := fun L m => P L m ∧ Q L m
def send (P Q : Question X) : Question X := fun L m =>
  ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n → P K (m ∘ n) → Q K (m ∘ n)
def each (A : Obj X) (T : Question (X × Term)) : Question X := fun L m =>
  ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃z : Obj Z⦄, Arrow K L n →
    TermAt K z (A ∘ m ∘ n) → T K (fun y => (m (n y),z y))
def one (A : Obj X) (T : Question (X × Term)) : Question X := fun L m =>
  ∃ z, TermAt L z (A ∘ m) ∧ T L (fun y => (m y,z y))
end Question

structure States (E : Base X) (i : Nat) (A : Obj X) (P : Question X) : Prop where
  form : Form E A i
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
    (Able L (A ∘ m) ↔ P L m)

def Say (E : Base X) (i : Nat) (P : Question X) := ∃ A, States E i A P

namespace States
variable {d : Family X} {V : Question (X × Term)}

theorem pull (a : States E i A P) (r : Arrow L E m) :
    States L i (A ∘ m) (P.alongMap m) :=
  ⟨a.form.wk r,fun s => a.read (r.comp s)⟩

theorem now (a : States E i A P) : Able E A ↔ P E id := a.read (.refl _)

theorem yes (h : Form E A i) : States E i A (Question.yes A) := ⟨h,fun _ => .rfl⟩

theorem join (a : States E i A P) (b : States E i B Q) :
    States E i (meet i A B) (P.join Q) := by
  refine ⟨(timesForm a.form b.form).level (Nat.max_self _),?_⟩
  intro Y L m r
  have p := a.form.wk r
  have q := b.form.wk r
  exact (Iff.intro (Able.split p q) (fun x => Able.paired p q x.1 x.2)).trans
    (and_congr (a.read r) (b.read r))

theorem send (a : States E i A P) (b : States E j B Q) :
    States E (max i j) (line A B) (P.send Q) := by
  refine ⟨funSpace a.form b.form,?_⟩
  intro Y L m r
  constructor
  · intro g Z K n s x
    let e := r.comp s
    exact (b.read e).mp ((g.pull s).arg (a.form.wk e) (b.form.wk e) ((a.read e).mpr x))
  · intro g
    let t := a.form.wk r
    let e := r.comp t.drop
    exact Able.abstract t (b.form.wk r)
      ((b.read e).mpr (g t.drop ((a.read e).mp ⟨_,t.var⟩)))

theorem each (h : Form E A i) (v : States h.bind j d V) :
    States E (max i j) (prod A d) (Question.each A V) := by
  refine ⟨makePi h v.form,?_⟩
  intro Y L m r
  constructor
  · intro g Z K n z s t
    let e := r.comp s
    let k := h.wk e
    exact (v.read (along e h t)).mp
      (Able.atPoint k (v.form.wk (along (e.comp k.drop) h k.var)) (g.pull s) t)
  · intro g
    let t := h.wk r
    have e := along (r.comp t.drop) h t.var
    exact Able.all t (v.form.wk e) ((v.read e).mpr (g t.drop t.var))

def pair (i j : Nat) (A : Obj X) (d : Family X) : Obj X :=
  fun x => (sum i j A (abs d) x).ty

theorem one (h : Form E A i) (v : States h.bind j d V) :
    States E (max i j) (pair i j A d) (Question.one A V) := by
  refine ⟨sumForm h (chooseType h v.form),?_⟩
  intro Y L m r
  have t := h.wk r
  have e := along (r.comp t.drop) h t.var
  have t₁ := v.form.wk e
  have t₂ := chooseType t t₁
  constructor
  · rintro ⟨_,g⟩
    have b := proj₁ t t₂ g
    exact ⟨_,b,(v.read (along r h b)).mp ⟨_,(proj₂ t t₂ g).conv (letType t t₁ b)⟩⟩
  · rintro ⟨_,b,f⟩
    obtain ⟨_,g⟩ := (v.read (along r h b)).mpr f
    exact ⟨_,pack t t₂ b (g.conv (letType t t₁ b).rev)⟩
end States

namespace Say
variable {V : Question (X × Term)}

theorem embody (h : Form E A i) : Say E i (Question.yes A) := ⟨_,.yes h⟩

theorem congr (h : Say E i P)
    (g : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → (P L m ↔ Q L m)) :
    Say E i Q := by
  obtain ⟨x,k⟩ := h
  exact ⟨x,k.form,fun r => (k.read r).trans (g r)⟩

theorem pair (p : Say E i P) (q : Say E i Q) : Say E i (P.join Q) := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact ⟨_,.join a b⟩

theorem send (p : Say E i P) (q : Say E j Q) : Say E (max i j) (P.send Q) := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact ⟨_,.send a b⟩

theorem all (h : Form E A i) (v : Say h.bind j V) : Say E (max i j) (Question.each A V) :=
  v.elim fun _ p => ⟨_,.each h p⟩

theorem existsAt (h : Form E A i) (v : Say h.bind j V) : Say E (max i j) (Question.one A V) :=
  v.elim fun _ p => ⟨_,.one h p⟩

theorem transport (a : Say E i P) (h : i = j) : Say E j P := h ▸ a

theorem each (h : Form E A i) (v : Say h.bind j V) (g : i ≤ j) :
    Say E j (Question.each A V) := (all h v).transport (Nat.max_eq_right g)

theorem reply (h : Form E A i) (v : Say h.bind j V) (g : i ≤ j) :
    Say E j (Question.one A V) := (existsAt h v).transport (Nat.max_eq_right g)

theorem arrow (a : Say E i P) (b : Say E i Q) :
    Say E i (P.send Q) := (a.send b).transport (Nat.max_self _)

end Say
end Place

end IIR.Mahlo

end
