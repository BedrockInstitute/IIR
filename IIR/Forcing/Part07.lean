import IIR.Forcing.Part06

set_option autoImplicit false

section
/-! 从后缀的原始推导得到任意单码、整族与输入前缀。前缀对大输出可有依赖。 -/
namespace IIR

namespace Hull
open Write Script
open Mahlo (level hold line answers trivialMap flag flagType key keyType along only)

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

theorem famTy (o : Form E O (i+1)) (h : Form E A i) : Form E (line A O) (i+1) :=
  (funSpace h o).level (Nat.max_eq_right (Nat.le_succ _))

theorem addLam (o : Form E O (i+1)) (h : Form E A i)
    (s : Sig h.bind i (O ∘ Prod.fst) Q) : Sig E i O (add i O A (abs Q)) :=
  argument o h (funLam h (typed o) s)
theorem askLam (o : Form E O (i+1)) (h : Form E A i)
    (s : Sig (famTy o h).bind i (O ∘ Prod.fst) Q) : Sig E i O (ask i O A (abs Q)) :=
  recursive o h (funLam (famTy o h) (typed o) s)

section
variable (p : Marked E i O W D)
include p

theorem sendLam (h : Form E A i) (s : Sig h.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t A)
    (q : Yields E i O W D (fill Q t) u) : Yields E i O W D (add i O A (abs Q)) u := by
  have o : Form E O (i+1) := p.outputs
  let v := typed o
  let k := funLam h v s
  exact sendAt p h k t₀ (recast p (use h v k t₀) (s.pull (t₀.insert h))
    (beta h (v.wk h.drop) s t₀) q)

theorem readAll (h : Form E A i) (t₀ : TermAt E t (line A W)) :
    TermAt E (answers D t) (line A O) :=
  p.values h (trivialMap h) t₀

theorem postLam (o : Form E O (i+1)) (h : Form E A i)
    (s : Sig (famTy o h).bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t (line A W))
    (q : Yields E i O W D (fill Q (answers D t)) u) :
    Yields E i O W D (ask i O A (abs Q)) u := by
  let h₀ := famTy o h
  let v := typed o
  let k := funLam h₀ v s
  let z := readAll p h t₀
  exact postAt p h k t₀ (recast p (use h₀ v k z) (s.pull (z.insert h₀))
    (beta h₀ (v.wk h₀.drop) s z) q)

end

def askOne (i : Nat) (O : Obj X) (Q : Family X) : Obj X :=
  ask i O (hold (unit i)) (abs (only i Q))

theorem atOne (o : Form E O (i+1)) (q : Sig o.bind i (O ∘ Prod.fst) Q) :
    Sig (famTy o (one E i)).bind i (O ∘ Prod.fst) (only i Q) := by
  let z := famTy o (one E i)
  let y := use (one z.bind i) (o.wk z.drop) z.var (Script.sole _ i)
  exact q.pull (along z.drop o y)

theorem request (o : Form E O (i+1)) (q : Sig o.bind i (O ∘ Prod.fst) Q) :
    Sig E i O (askOne i O Q) :=
  askLam o (one E i) (atOne o q)

theorem respond (p : Marked E i O W D) (o : Form E O (i+1))
    (s : Sig o.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t W)
    (q : Yields E i O W D (fill Q (act D t)) u) :
    Yields E i O W D (askOne i O Q) u := by
  let h := one E i
  let m := p.fiber (Script.sole E 0)
  let n := p.inspect (Script.sole E 0)
  let l : TermAt E (simple t) (line (hold (unit i)) W) := funLam h m (t₀.pull h.drop)
  let v := Script.sole E i
  let w := readAll p h l
  let z := use h o w v
  let e₁ := beta h (m.wk h.drop) (t₀.pull h.drop) v
  let e₂ := arrowEq m o n.same (use h m l v) e₁
  let d := use (m.wk h.drop) (o.wk h.drop) (n.pull h.drop)
    (use (h.wk h.drop) (m.wk h.drop) (l.pull h.drop) h.var)
  let e₃ := (beta h (o.wk h.drop) d v).thenEq e₂
  let b := point p t₀
  let e := sameBody o ((typed o).wk o.drop) s z b e₃
  let f := recast p (s.pull (z.insert o)) (s.pull (b.insert o)) e q
  exact postLam (Q := only i Q) p o h (atOne o s) l f

end Hull

end IIR

end

section
/-! 一份大输出类型之上的二选一签名，可嵌套有限次；两边共享递归载体与解码。 -/
namespace IIR

namespace Hull
open Write Script
open Mahlo (level hold line answers trivialMap flag flagType key keyType along only)

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

def select (i : Nat) (O S R : Obj X) : Obj X := fun q => lam fun k =>
  choose (i+1) (lam fun _ => (wire i (O q)).sig) (S q) (R q) ((Write.lift 0 i Write.bool).fst k)
def join (i : Nat) (O S R : Obj X) : Obj X := add i O (flag i) (select i O S R)
section
variable (o : Form E O (i+1)) (s : Sig E i O S) (r : Sig E i O R)
include o s r

def choice (i : Nat) (O S R k : Obj X) : Obj X :=
  fun q => choose (i+1) (lam fun _ => (wire i (O q)).sig) (S q) (R q)
    ((Write.lift 0 i Write.bool).fst (k q))

theorem pick (t : TermAt E k (flag i)) : Sig E i O (choice i O S R k) := by
  let h := typed o
  let o := project (bit E) (one E i) t
  exact (byBit (constant (bit E) h) (s.conv (constBeta (bit E) (trueBit E) h).rev)
    (r.conv (constBeta (bit E) (falseBit E) h).rev) o).conv (constBeta (bit E) o h)

theorem selectType : TermAt E (select i O S R) (line (flag i) (sig i O)) := by
  let h := flagType E i
  exact funLam h (typed o) (pick (o.wk h.drop) (s.pull h.drop) (r.pull h.drop) h.var)

theorem combine : Sig E i O (join i O S R) :=
  argument o (flagType E i) (selectType o s r)

theorem chosen (b₀ : Bool) :
    EqAt E (act (select i O S R) (key i b₀)) (if b₀ then S else R) (sig i O) := by
  let h := flagType E i
  let p := bit E
  let d := typed o
  let l := beta h (d.wk h.drop) (pick (o.wk h.drop) (s.pull h.drop) (r.pull h.drop) h.var) (keyType E i b₀)
  apply l.thenEq
  have e : TermAt E (hold (if b₀ then yes else no)) (hold Write.bool) := by
    cases b₀
    · exact falseBit E
    · exact trueBit E
  let split := constant p d
  let y₁ := s.conv (constBeta p (trueBit E) d).rev
  let y₂ := r.conv (constBeta p (falseBit E) d).rev
  let y := (((bitHead E (i+1)).app split).app y₁).app y₂
  let proj := firstBeta p (constant p (one E i)) e
    ((Script.sole E i).conv (constBeta p e (one E i)).rev)
  let v := (applyEq p (mapType (bit _) (split.pull p.drop) p.var) y.typing.same e proj.rev).rev
  let w := v.conv (constBeta p e d)
  apply w.thenEq
  cases b₀
  · exact ((((bitLaw E (i+1) false).arg split).arg y₁).arg y₂).eq.conv
      (constBeta p e d)
  · exact ((((bitLaw E (i+1) true).arg split).arg y₁).arg y₂).eq.conv
      (constBeta p e d)

theorem inject (p : Marked E i O W D) (b₀ : Bool)
    (q : Yields E i O W D (if b₀ then S else R) u) :
    Yields E i O W D (join i O S R) u := by
  let k := keyType E i b₀
  let v := selectType o s r
  have y : Sig E i O (if b₀ then S else R) := by cases b₀ <;> assumption
  exact sendAt p (flagType E i) v k (recast p (use (flagType E i) (typed o) v k) y
    (chosen o s r b₀) q)
end

end Hull

end IIR

end

section
/-! 把原语法的 IIR 引入和解码计算传给任一已匹配的构造分支。所有分支在同一对 W,D 中可反复使用。 -/
namespace IIR

namespace Hull
open Write Script
open Mahlo (level hold line answers trivialMap flag flagType key keyType along only)

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

/-- 每个量词只描述原推导的重排。任取新的对象语法上下文，原有分支仍向同一解码交付。 -/
structure Active (E : Base X) (i : Nat) (O W D S : Obj X) : Prop where
  carrier : Marked E i O W D
  deliver : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
    Yields L i (O ∘ m) (W ∘ m) (D ∘ m) (S ∘ m) y → Has L (O ∘ m) (W ∘ m) (D ∘ m) y

theorem root (o : Form E O (i+1)) (s : Sig E i O S) :
    Active E i O (box i O S) (output i O S) S :=
  ⟨marked o s,fun m q => grant (o.wk m) (s.pull m) q⟩

theorem Active.pull {m : Y → X} (c : Active E i O W D S) (a : Arrow L E m) :
    Active L i (O ∘ m) (W ∘ m) (D ∘ m) (S ∘ m) :=
  ⟨c.carrier.pull a,fun d => c.deliver (a.comp d)⟩

theorem Active.result (c : Active E i O W D S) : Form E O (i+1) := c.carrier.outputs
theorem Active.small (c : Active E i O W D S) : Form E W i := c.carrier.carrier
theorem Active.decode (c : Active E i O W D S) : TermAt E D (line W O) := c.carrier.readout

theorem split (c : Active E i O W D (join i O S R)) (s : Sig E i O S) (r : Sig E i O R) :
    Active E i O W D S ∧ Active E i O W D R := by
  constructor
  · exact ⟨c.carrier,fun m q => c.deliver m (inject (c.result.wk m) (s.pull m) (r.pull m)
      (c.carrier.pull m) true q)⟩
  · exact ⟨c.carrier,fun m q => c.deliver m (inject (c.result.wk m) (s.pull m) (r.pull m)
      (c.carrier.pull m) false q)⟩

theorem input (c : Active E i O W D (add i O A (abs Q))) (h : Form E A i)
    (s : Sig h.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t A) :
    Active E i O W D (fill Q t) := by
  refine ⟨c.carrier,?_⟩
  intro Y L m y a q
  exact c.deliver a (sendLam (c.carrier.pull a) (h.wk a)
    (s.pull (a.pair h)) (t₀.pull a) q)

theorem batch (c : Active E i O W D (ask i O A (abs Q))) (h : Form E A i)
    (s : Sig (famTy c.result h).bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t (line A W)) :
    Active E i O W D (fill Q (answers D t)) := by
  refine ⟨c.carrier,?_⟩
  intro Y L m y a q
  exact c.deliver a (postLam (c.carrier.pull a) (c.result.wk a) (h.wk a)
    (s.pull (a.pair (famTy c.result h))) (t₀.pull a) q)

theorem single (c : Active E i O W D (askOne i O Q))
    (s : Sig c.result.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t W) :
    Active E i O W D (fill Q (act D t)) := by
  refine ⟨c.carrier,?_⟩
  intro Y L m y a q
  exact c.deliver a (respond (c.carrier.pull a) (c.result.wk a)
    (s.pull (a.pair c.result)) (t₀.pull a) q)

theorem finish (c : Active E i O W D (endSig i O u)) (v : TermAt E u O) :
    Has E O W D u :=
  c.deliver (Arrow.refl E) (leaf c.carrier v)

end Hull

end IIR

end

section
/-! 原始递归入口使用的自然数签名、零支与递归支及其布尔判断。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

abbrev K (t : Term) : Obj X := fun _ => t
abbrev Num (E : Base X) (a : Obj X) := TermAt E a (K ℕᵢ)
abbrev Bit (E : Base X) (a : Obj X) := TermAt E a (K bool)
abbrev Sig (E : Base X) (a : Obj X) := TermAt E a (K plain.sig)
abbrev Payload (S : Obj X) := fun x => plain.shapeType ℕᵢ Counting.v (S x) (star 0)
abbrev Input (a : Obj X) : Obj X := fun x => entry (a x)

theorem basic (E : Base X) : Scheme E plain.r (K plain.I) (K plain.O) :=
  ⟨⟨one E 0,fun _ => rfl⟩,one E 0⟩

theorem terminal (E : Base X) : Sig E (K done) :=
  (basic E).stop (sole E 0) (sole E 0)

theorem keep (s : Form E a i) (w : Form E b j) (u : TermAt E f b) :
    TermAt E (simple f) (fun x => a x ⟶ b x) :=
  lambda s (w.wk s.drop) (u.pull s.drop)

theorem unchanged (s : Form E a i) (w : Form E b j) (u : TermAt E f b)
    (t : TermAt E g a) : EqAt E (act (simple f) g) f b :=
  beta s (w.wk s.drop) (u.pull s.drop) t

theorem pointMap (E : Base X) : TermAt E (K (lam fun _ => star 0)) (K (unit 0 ⟶ unit 0)) :=
  keep (one E 0) (one E 0) (sole E 0)

theorem unitArrow (E : Base X) : Form E (K (unit 0 ⟶ unit 0)) 0 :=
  funSpace (one E 0) (one E 0)

theorem branchSig (E : Base X) : Sig E (K branch) :=
  (basic E).recField (one E 0) (pointMap E) (keep (unitArrow E) (basic E).sig (terminal E))

theorem bitContinuation (E : Base X) :
    TermAt E (K (lam fun _ => plain.sig)) (K (bool ⟶ U 1)) :=
  constant (bit E) (basic E).sig

theorem applyChoice (s : Bit E a) : Same E (fun x => lam (fun _ => plain.sig) ⬝ a x)
    (K plain.sig) 1 :=
  constBeta (bit E) s (basic E).sig

theorem decision (t : Bit E a) : Sig E (fun x => either (a x)) :=
  (byBit (bitContinuation E)
    ((terminal E).conv (applyChoice (trueBit E)).rev)
    ((branchSig E).conv (applyChoice (falseBit E)).rev) t).conv (applyChoice t)

theorem yesSig (E : Base X) : EqAt E (K (either yes)) (K done) (K plain.sig) :=
  (((((bitLaw E 1 true).arg (bitContinuation E)).arg
    ((terminal E).conv (applyChoice (trueBit E)).rev)).arg
    ((branchSig E).conv (applyChoice (falseBit E)).rev)).eq).conv (applyChoice (trueBit E))

theorem noSig (E : Base X) : EqAt E (K (either no)) (K branch) (K plain.sig) :=
  (((((bitLaw E 1 false).arg (bitContinuation E)).arg
    ((terminal E).conv (applyChoice (trueBit E)).rev)).arg
    ((branchSig E).conv (applyChoice (falseBit E)).rev)).eq).conv (applyChoice (falseBit E))

theorem decideSig (E : Base X) :
    TermAt E (K (lam either)) (K (bool ⟶ plain.sig)) :=
  lambda (bit E) (basic _).sig (decision (bit E).var)

theorem sig (E : Base X) : Sig E (K signature) :=
  (basic E).arg (bit E) (decideSig E)

theorem decoding (E : Base X) :
    Decoder E plain.r (K plain.I) (K plain.O) (K ℕᵢ) (K Counting.v) :=
  (basic E).decoder (sig E)

theorem nat (E : Base X) : Form E (K ℕᵢ) 0 :=
  (decoding E).fiber (sole E 0)

end Arithmetic

end Script

end IIR

end
