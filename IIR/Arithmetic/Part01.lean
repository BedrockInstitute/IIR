import IIR.Tower.Part03

set_option autoImplicit false

section
/-! 自然数消去需要的归纳假设，在签名及其载荷同时按判断等式替换时保持。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def Reason (l : Nat) (D : Family X) (S f : Obj X) : Obj X :=
  fun x => plain.hypotheses l ℕᵢ Counting.v (S x) (abs D x) (star 0) (f x)

def Demand (l : Nat) (D : Family X) (b f : Obj X) :=
  Reason l D (fun x => either (b x)) f

abbrev Over (E : Base X) (D : Family X) (l : Nat) := Form (nat E).bind D l
def rebase (D : Family X) (m : Y → X) : Family Y := fun p => D (m p.1,p.2)

variable {D : Family X}
theorem reindex {m : Y → X} (p : Over E D l) (s : Arrow F E m) :
    Over F (rebase D m) l := p.wk (s.pair (nat E))

theorem induction (p : Over E D l) :
    Induction E plain.r (K plain.I) (K plain.O) (K signature) (abs D) l :=
  (basic E).byMotive (sig E) (chooseType (nat E) p)

theorem reason (p : Over E D l) (s : Sig E S) (m : TermAt E f (Payload S)) :
    Form E (Reason l D S f) l := (induction p).ihForm s (sole E 0) m

theorem sameReason (p : Over E D l) (s : Sig E S) (t : Sig E H)
    (e : EqAt E S H (K plain.sig)) (m : TermAt E f (Payload S)) (n : TermAt E g (Payload H))
    (w : EqAt E f g (Payload S)) :
    Same E (Reason l D S f) (Reason l D H g) l := by
  let h := (basic E).sig
  let r := shape h.var
  let u := h.drop.comp r.drop
  exact together h r s t e m n w (reason (reindex p u) (h.var.pull r.drop) r.var)

theorem demand (p : Over E D l) (s : Bit E b) (t : TermAt E f (Input b)) :
    Form E (Demand l D b f) l :=
  reason p (decision s) t

theorem stopReason (p : Over E D l) (s : Sig E S) (e : EqAt E S (K done) (K plain.sig))
    (t : TermAt E f (Payload S)) :
    Same E (Reason l D S f) (K (unit l)) l := by
  let k := t.conv (shapeCong s (terminal E) e)
  exact (sameReason p s (terminal E) e t k t.same).thenEq
    ((induction p).ihEnd (sole E 0) (sole E 0) (sole E 0) k)

end Arithmetic

end Script

end IIR

end

section
/-! 普通字段展开后，先把签名与余载荷同时换到布尔分支，避免假定投影名义相同。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

structure Change (E : Base X) (S f H g : Obj X) : Prop where
  left : Sig E S
  right : Sig E H
  same : EqAt E S H (K plain.sig)
  first : TermAt E f (Payload S)
  last : TermAt E g (Payload H)
  argument : EqAt E f g (Payload S)

variable {D : Family X}
theorem Change.types (w : Change E S f H g) (p : Over E D l) :
    Same E (Reason l D S f) (Reason l D H g) l :=
  sameReason p w.left w.right w.same w.first w.last w.argument

def continuation (a : Obj X) : Obj X := fun x => lam either ⬝ outer.fst (a x)
def remaining (a : Obj X) : Obj X := fun x => outer.snd (a x)
def selection (a : Obj X) : Obj X := fun x => either (marked a x)

theorem toBit (s : Tagged E f) : Change E (continuation f) (remaining f)
    (selection f) (payloadOf f) := by
  let h := bit E
  let k := (basic E).sig
  let v := outerCast E
  let a := s.conv v.pairEq.rev
  let b₀ := proj₁ h v.left a
  let m := markedBit s
  let y := use h k (decideSig E) b₀
  let z := arrowEq h k (decideSig E).same b₀ (v.fstEq s)
  let w := z.thenEq (beta h (k.wk h.drop) (decision h.var) m)
  let e := use (bit _) (basic _).sig (decideSig _) h.var
  let l₀ := letType h (shape e) b₀
  exact ⟨y,decision m,w,(proj₂ h v.left a).conv l₀,contents s,(v.sndEq s).conv l₀⟩

theorem atRoot (p : Over E D l) (s : Tagged E f) :
    Same E (Reason l D (K signature) f) (Demand l D (marked f) (payloadOf f)) l :=
  ((induction p).ihArg (sole E 0) (bit E) (decideSig E)
    (s.conv (chooseShape E).rev)).thenEq ((toBit s).types p)

def toUnit (a : Obj X) : Obj X := fun x =>
  lam (fun _ => done) ⬝
    plain.values Counting.v (lam fun _ => star 0) (inner.fst (a x))
def unitRest (a : Obj X) : Obj X := fun x => inner.snd (a x)
def positions (a : Obj X) : Obj X := fun x => inner.fst (a x)

theorem toEnd (s : Record E a) :
    TermAt E (unitRest a) (Payload (toUnit a)) := by
  let v := innerCast E
  let h := functions E
  let t := s.conv v.pairEq.rev
  let k := proj₁ h v.left t
  exact (proj₂ h v.left t).conv (letType h (shape (branchTail h.var).1) k)

theorem poses (s : Record E a) : TermAt E (positions a) (K (unit 0 ⟶ ℕᵢ)) :=
  proj₁ (functions E) (innerCast E).left (s.conv (innerCast E).pairEq.rev)

theorem tailReason (p : Over E D l) (s : Record E a) :
    Same E (Reason l D (toUnit a) (unitRest a)) (K (unit l)) l :=
  stopReason p (branchTail (poses s)).1 (branchTail (poses s)).2 (toEnd s)

end Arithmetic

end Script

end IIR

end

section
/-! 把后继的归纳假设化为单位域上的依赖函数与单位。使用前者在唯一分枝上的值。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def gain (D : Family X) (a : Obj X) : Obj X :=
  fun x => pi (unit 0) fun y => D (x,Counting.step.fst (a x) ⬝ y)
def paid (l : Nat) (D : Family X) (a : Obj X) : Obj X :=
  fun x => (times l l (gain D a x) (unit l)).ty
def raw (D : Family X) (a : Obj X) : Obj X :=
  fun x => pi (unit 0) fun y => abs D x ⬝ (positions a x ⬝ y)

variable {D : Family X}

theorem rawType (p : Over E D l) (s : Record E a) : Form E (raw D a) l :=
  (induction p).eachBranch (one E 0) (pointMap E) (poses s)

theorem gainType (p : Over E D l) (s : Record E a) : Form E (gain D a) l := by
  let h := one E 0
  let k := project (functions E) h s
  let m := use (one _ 0) (nat _) (k.pull h.drop) h.var
  exact (makePi h (specialize (nat _) (reindex p h.drop) m)).level (Nat.zero_max _)

theorem gainEq (p : Over E D l) (s : Record E a) : Same E (raw D a) (gain D a) l := by
  let h := one E 0
  let k := project (functions E) h s
  let m := use (one _ 0) (nat _) ((poses s).pull h.drop) h.var
  let n := use (one _ 0) (nat _) (k.pull h.drop) h.var
  let e := arrowEq (one _ 0) (nat _) (((innerCast E).fstEq s).pull h.drop) h.var h.var.same
  let w := reindex p h.drop
  let c := (letType (nat _) w m).thenEq (sameFill (nat _) w m n e)
  exact Same.level (piEq h h.same c) (Nat.zero_max _)

theorem attachUnit (p : Form E a l) (q : Form E b l) (e : Same E a b l) :
    Same E (fun x => (times l l (a x) (unit l)).ty)
      (fun x => (times l l (b x) (unit l)).ty) l := by
  let h := univ E l
  let f : Form h.bind Prod.snd l := h.var
  let w := (timesForm f (one _ l)).level (Nat.max_self _)
  exact sameFill h w p q e

theorem branchReason (p : Over E D l) (s : Record E a) :
    Same E (Reason l D (K branch) a) (paid l D a) l := by
  let q := s.conv (atBranch E).rev
  let c := keep (unitArrow E) (basic E).sig (terminal E)
  let u := (induction p).ihRec (sole E 0) (one E 0) (pointMap E) c q
  let t := reason p (branchTail (poses s)).1 (toEnd s)
  let b := Same.level (timesEq (rawType p s) t (tailReason p s)) (Nat.max_self _)
  exact u.thenEq (b.thenEq (attachUnit (rawType p s) (gainType p s) (gainEq p s)))

theorem noReason (p : Over E D l) (t : TermAt E a (K (entry no))) :
    Same E (Demand l D (K no) a) (paid l D a) l := by
  let e := noSig E
  let c := t.conv (shapeCong (decision (falseBit E)) (branchSig E) e)
  exact (sameReason p (decision (falseBit E)) (branchSig E) e t c t.same).thenEq
    (branchReason p (toRecord t))

def earned (l : Nat) (D : Family X) (a f : Obj X) : Obj X :=
  fun x => (times l l (gain D a x) (unit l)).fst (f x) ⬝ star 0

theorem getIH (p : Over E D l) (t : TermAt E a (K (entry no)))
    (r : TermAt E f (Demand l D (K no) a)) :
    TermAt E (earned l D a f) (fill D (lookup a)) := by
  let s := toRecord t
  let h := one E 0
  let k := project (functions E) h s
  let m := use (one _ 0) (nat _) (k.pull h.drop) h.var
  let i₀ := project (gainType p s) (one _ l) (r.conv (noReason p t))
  exact applyTerm h (specialize (nat _) (reindex p h.drop) m) i₀ (sole _ 0)

end Arithmetic

end Script

end IIR

end

section
/-! 按原对象表达式组织自然数归纳。固定动机为自然数时逐字给出同码转移使用的原始递归。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

abbrev Success (X : Type) := X → Term → Term → Term
def target (l : Nat) (D : Family X) (b f : Obj X) : Obj X :=
  fun x => Demand l D b f x ⟶ fill D (reconstruct b f) x

def resultAt (l : Nat) (D : Family X) (b : Obj X) : Obj X :=
  prod (Input b) (target l (rebase D Prod.fst) (b ∘ Prod.fst) Prod.snd)
def both (l : Nat) (D : Family X) : Obj X :=
  abs (resultAt l (rebase D Prod.fst) Prod.snd)
def origin (z : Obj X) : Obj X := fun x => Counting.first (z x)
def advance (l : Nat) (D : Family X) (s : Success X) : Obj X :=
  fun x => lam fun t => lam fun w =>
    let p := Counting.step.fst t
    let e := times l l (pi (unit 0) fun b => D (x,p ⬝ b)) (unit l)
    s x (p ⬝ star 0) (e.fst w ⬝ star 0)

def side (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (b : Obj X) : Obj X :=
  fun x => choose l (both l D x) (origin z x) (advance l D s x) (b x)
def worker (l : Nat) (D : Family X) (z : Obj X) (s : Success X) : Obj X :=
  fun x => lam fun t => choose l (both l D x) (origin z x) (advance l D s x)
    (choices.fst t) ⬝ choices.snd t
def runNat (l : Nat) (D : Family X) (z : Obj X) (s : Success X) : Obj X :=
  fun x => plain.elim l signature (abs D x) (worker l D z s x)

structure Course (E : Base X) (l : Nat) (D : Family X) (z : Obj X) (s : Success X) : Prop where
  motive : Over E D l
  begin : TermAt E z (fill D (K Counting.zero))
  forward : ∀ {Y : Type} {F : Base Y} {m : Y → X} {n h}, Arrow F E m →
    Num F n → TermAt F h (fill (rebase D m) n) →
    TermAt F (fun y => s (m y) (n y) (h y)) (fill (rebase D m) (succ n))

variable {D : Family X} {z : Obj X} {s : Success X}

theorem Course.pull {m : Y → X} (c : Course E l D z s) (u : Arrow F E m) :
    Course F l (rebase D m) (z ∘ m) (s ∘ m) :=
  ⟨reindex c.motive u,c.begin.pull u,fun r => c.forward (u.comp r)⟩

theorem targetForm (p : Over E D l) (t : Bit E b) (u : TermAt E f (Input b)) :
    Form E (target l D b f) l :=
  (funSpace (demand p t u) (specialize (nat E) p (assemble t u))).level (Nat.max_self _)

theorem response (p : Over E D l) (t : Bit E b) : Form E (resultAt l D b) l := by
  let h := input t
  let k := targetForm (reindex p h.drop) (t.pull h.drop) h.var
  exact (makePi h k).level (Nat.zero_max _)

theorem responds (p : Over E D l) : TermAt E (both l D) (K (bool ⟶ U l)) :=
  chooseType (bit E) (response (reindex p (bit E).drop) (bit E).var)

theorem getResponse (p : Over E D l) (t : Bit E b) :
    Same E (act (both l D) b) (resultAt l D b) l :=
  letType (bit E) (response (reindex p (bit E).drop) (bit E).var) t

end Arithmetic

end Script

end IIR

end

section
/-! 在任意动机下按布尔标签分派，后继的分枝只使用算出的递归结果。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

variable {D : Family X} {z : Obj X} {s : Success X}
namespace Course
variable (c : Course E l D z s)
include c

theorem initialAt (t : TermAt E a (K (entry yes))) :
    TermAt E (simple z) (target l D (K yes) a) := by
  let w := assemble (trueBit E) t
  let k := sameFill (nat E) c.motive w (start E) (readZero t)
  exact keep (demand c.motive (trueBit E) t)
    (specialize (nat E) c.motive w) (c.begin.conv k.rev)

theorem initial : TermAt E (origin z) (resultAt l D (K yes)) := by
  let h := input (trueBit E)
  let q := c.pull h.drop
  exact lambda h (targetForm q.motive (trueBit _) h.var) (q.initialAt h.var)

theorem advanceAt (t : TermAt E a (K (entry no)))
    (r : TermAt E f (Demand l D (K no) a)) :
    TermAt E (fun x => s x (lookup a x) (earned l D a f x))
      (fill D (reconstruct (K no) a)) := by
  let u := getChild (toRecord t)
  let e := sameFill (nat E) c.motive (assemble (falseBit E) t) (increment u) (readNext t)
  exact (c.forward (Arrow.refl E) u (getIH c.motive t r)).conv e.rev

def continuing (l : Nat) (D : Family X) (s : Success X) (a : Obj X) : Obj X :=
  fun x => lam fun h => s x (lookup a x) (earned l D a (fun _ => h) x)

theorem laterAt (t : TermAt E a (K (entry no))) :
    TermAt E (continuing l D s a) (target l D (K no) a) := by
  let h := demand c.motive (falseBit E) t
  let w := specialize (nat E) c.motive (assemble (falseBit E) t)
  exact funLam h w ((c.pull h.drop).advanceAt (t.pull h.drop) h.var)

theorem later : TermAt E (advance l D s) (resultAt l D (K no)) := by
  let h := input (falseBit E)
  let q := c.pull h.drop
  exact lambda h (targetForm q.motive (falseBit _) h.var) (q.laterAt h.var)

theorem split (t : Bit E b) : TermAt E (side l D z s b) (resultAt l D b) :=
  (byBit (responds c.motive)
    (c.initial.conv (getResponse c.motive (trueBit E)).rev)
    (c.later.conv (getResponse c.motive (falseBit E)).rev) t).conv (getResponse c.motive t)

theorem applySplit (t : Bit E b) (u : TermAt E f (Input b)) :
    TermAt E (act (side l D z s b) f) (target l D b f) := by
  let h := input t
  let q := c.pull h.drop
  exact applyTerm h (targetForm q.motive (t.pull h.drop) h.var) (c.split t) u

end Course

end Arithmetic

end Script

end IIR

end

section
/-! 从原 IR 的依赖消去推出自然数依赖归纳及构造子上的第一步判断计算。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

variable {D : Family X} {z : Obj X} {s : Success X}
namespace Course
variable (c : Course E l D z s)
include c

def fiber (l : Nat) (D : Family X) (f : Obj X) : Obj X :=
  fun x => Reason l D (K signature) f x ⟶ act (abs D) (root f) x

def detail (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (f : Obj X) : Obj X :=
  act (side l D z s (marked f)) (payloadOf f)

theorem methodEq (t : Tagged E f) :
    Same E (fiber l D f) (target l D (marked f) (payloadOf f)) l := by
  let a := reason c.motive (sig E) (t.conv (chooseShape E).rev)
  let e := atRoot c.motive t
  let b := assemble (markedBit t) (contents t)
  let u := sameFill (nat E) c.motive b (roll t) (readBack t)
  let v := letType (nat E) c.motive (roll t)
  exact Same.level (funEq a e (v.thenEq u.rev)) (Nat.max_self _)

theorem fullAt (t : Tagged E f) :
    TermAt E (detail l D z s f) (fiber l D f) :=
  (c.applySplit (markedBit t) (contents t)).conv (c.methodEq t).rev

theorem workerType :
    TermAt E (worker l D z s)
      (provesStep plain.r l (K plain.I) (K plain.O) (K signature) (abs D)) := by
  let a := shape (sig E)
  let q := c.pull a.drop
  let p := induction q.motive
  exact lambda a (p.methodType (sole _ 0) a.var)
    (q.fullAt (a.var.conv (chooseShape _)))

theorem full :
    TermAt E (runNat l D z s) (sectionFn (K ℕᵢ) (abs D)) :=
  (induction c.motive).eliminate c.workerType

theorem apply (t : Num E n) :
    TermAt E (act (runNat l D z s) n) (fill D n) :=
  (atSection (nat E) (chooseType (nat E) c.motive) c.full t).conv (letType (nat E) c.motive t)

def history (l : Nat) (D : Family X) (g S f : Obj X) : Obj X :=
  fun x => plain.mapIH l ℕᵢ Counting.v (S x) (abs D x) (g x) ⬝ f x

theorem past (t : Sig E S) (h : TermAt E f (Payload S)) :
    TermAt E (history l D (runNat l D z s) S f) (Reason l D S f) :=
  (induction c.motive).map c.full t (sole E 0) h

theorem firstStep (t : Tagged E f) :
    EqAt E (act (runNat l D z s) (root f))
      (act (detail l D z s f) (history l D (runNat l D z s) (K signature) f))
      (fill D (root f)) := by
  let a := shape (sig E)
  let q := c.pull a.drop
  let p := induction q.motive
  let u := t.conv (chooseShape E).rev
  let e := (induction c.motive).compute c.workerType (sole E 0) u
  let r := beta a (p.methodType (sole _ 0) a.var) (q.fullAt (a.var.conv (chooseShape _))) u
  let j := c.past (sig E) u
  let d := reason c.motive (sig E) u
  let v := mapType (nat E) (chooseType (nat E) c.motive) (roll t)
  exact (e.thenEq (arrowEq d v r j j.same)).conv (letType (nat E) c.motive (roll t))

end Course

end Arithmetic

end Script

end IIR

end

section
/-! 原码解释在任意有型参数下都是原演算中的自然数。递归步使用前数、旧值和尾参。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

abbrev Vector (X : Type) (n : Nat) := X → Fin n → Term
abbrev Defined (E : Base X) (ρ : Vector X k) := ∀ i, Num E (fun x => ρ x i)
def programAt (q : SetLogic.PR k) (ρ : Vector X k) : Obj X := fun x => interpret q (ρ x)

def number (X : Type) : Family X := K ℕᵢ
theorem recursion {z : Obj X} {s : Success X} (b : Num E z)
    (step : ∀ {Y : Type} {F : Base Y} {m : Y → X} {n h}, Arrow F E m →
      Num F n → Num F h → Num F (fun y => s (m y) (n y) (h y))) :
    Course E 0 (number X) z s :=
  ⟨nat _,b,step⟩

theorem prepend {ρ : Vector X k} (p : Num E n) (h : Defined E ρ) :
    Defined E (fun x => SetLogic.cons (n x) (ρ x)) := by
  intro i
  induction i using Fin.cases with
  | zero => exact p
  | succ i => exact h i

def compute (k : Nat) (s : SetLogic.PR (k+2)) (ρ : Vector X k) : Success X :=
  fun x n h => interpret s (SetLogic.cons n (SetLogic.cons h (ρ x)))

theorem program (q : SetLogic.PR k) (ρ : Vector X k) (inputs : Defined E ρ) :
    Num E (programAt q ρ) := by
  induction q generalizing X with
  | null => exact start E
  | next => exact increment (inputs 0)
  | var i => exact inputs i
  | comp f g ih jh =>
    exact ih (fun x i => interpret (g i) (ρ x)) (fun i => jh i ρ inputs)
  | @prec k z s ih jh =>
    let tail : Vector X k := fun x i => ρ x i.succ
    have v : Defined E tail := fun i => inputs i.succ
    have a : Course E 0 (number X) (programAt z tail) (compute k s tail) := by
      apply recursion (ih tail v)
      intro Y F m n h e i j
      let b : Defined F (tail ∘ m) := fun i => (v i).pull e
      exact jh _ (prepend i (prepend j b))
    exact a.apply (inputs 0)

def holds (q : SetLogic.PR 2) (y x : Obj X) : Obj X := fun r => edge q (y r) (x r)
theorem relates (q : SetLogic.PR 2) (p : Num E m) (r : Num E n) :
    Form E (holds q m n) 0 := by
  have k : Defined E (fun _ => (Fin.elim0 : Fin 0 → Term)) := fun i => Fin.elim0 i
  exact idForm (nat E) (program q _ (prepend p (prepend r k))) (start E)

end Arithmetic

end Script

end IIR

end

section
/-! 二元码 q 对应的原可及性类型可在空语境形成。前驱与当前参数的顺序保持不动。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

abbrev Below (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => (earlier q (n x)).ty
abbrev Reached (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => atPoint q (n x)
abbrev Link (q : SetLogic.PR 2) (n : Obj X) : Obj X :=
  fun x => lam fun y => edge q y (n x)
abbrev predIndex (q : SetLogic.PR 2) (n : Obj X) : Obj X :=
  fun x => lam (earlier q (n x)).fst
abbrev Signature (E : Base X) (s : Obj X) := TermAt E s (K acc.sig)

variable (q : SetLogic.PR 2)

theorem access (E : Base X) : Scheme E acc.r (K acc.I) (K acc.O) :=
  ⟨⟨nat E,fun h => by cases h⟩,constant (nat E) (one E 0)⟩

theorem link (t : Num E n) : TermAt E (Link q n) (K (ℕᵢ ⟶ U 0)) :=
  chooseType (nat E) (relates q (nat E).var (t.pull (nat E).drop))

theorem below (t : Num E n) : Form E (Below q n) 0 := sumForm (nat E) (link q t)

theorem index (t : Num E n) : TermAt E (predIndex q n) (fun x => Below q n x ⟶ ℕᵢ) := by
  let b := below q t
  exact funLam b (nat E) (proj₁ (nat _) ((link q t).pull b.drop) b.var)

theorem closing (t : Num E n) : Signature E (fun x => acc.stop (n x) (star 0)) :=
  (access E).stop t ((sole E 0).conv (constBeta (nat E) t (one _ 0)).rev)

theorem argsType (t : Num E n) :
    Form E (fun x => acc.results (Below q n x) (predIndex q n x)) 0 :=
  (access E).results (below q t) (index q t)

theorem endBranch (t : Num E n) :
    TermAt E (fun x => lam fun _ => acc.stop (n x) (star 0))
      (fun x => acc.results (Below q n x) (predIndex q n x) ⟶ acc.sig) :=
  keep (argsType q t) (access E).sig (closing t)

theorem segment (t : Num E n) : Signature E (fun x => Counting.node q (n x)) :=
  (access E).recField (below q t) (index q t) (endBranch q t)

theorem nodes (E : Base X) :
    TermAt E (K (lam (Counting.node q))) (K (ℕᵢ ⟶ acc.sig)) :=
  funLam (nat E) (access E).sig (segment q (nat E).var)

theorem accessible (E : Base X) : Signature E (K (tree q)) :=
  (access E).arg (nat E) (nodes q E)

theorem member (t : Num E n) : Form E (Reached q n) 0 :=
  (access E).famAt (accessible q E) t

end Arithmetic

end Script

end IIR

end

section
/-! 在显式配对上化简布尔分派及其依赖参数，全程保留原 Judgment 的等式。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

variable {D : Family X} {z : Obj X} {s : Success X}

theorem getTag (r : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (marked (tag b f)) b (K bool) :=
  firstBeta (bit E) (inputFamily E) r
    (t.conv (letType (bit E) (input (bit E).var) r).rev)

theorem getContent (r : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (payloadOf (tag b f)) f (Input (marked (tag b f))) := by
  let h := bit E
  let u := input h.var
  let k := letType h u r
  let a := markedBit (toTag r t)
  let e := sameFill h u a r (getTag r t)
  exact (secondBeta h (inputFamily E) r (t.conv k.rev)).conv (k.thenEq e.rev)

theorem explicitDemand (p : Over E D l) (r : Bit E b) (t : TermAt E f (Input b)) :
    Same E (Reason l D (K signature) (tag b f)) (Demand l D b f) l := by
  let h := bit E
  let u := input h.var
  let x := toTag r t
  let w := reindex p (h.drop.comp u.drop)
  let v := together h u (markedBit x) r (getTag r t) (contents x) t (getContent r t)
    (demand w (h.var.pull u.drop) u.var)
  exact (atRoot p x).thenEq v

namespace Course
variable (c : Course E l D z s)
include c

theorem explicitCase (r : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (detail l D z s (tag b f)) (act (side l D z s b) f) (target l D b f) := by
  let h := bit E
  let u := input h.var
  let x := toTag r t
  let w := c.pull (h.drop.comp u.drop)
  let j := h.var.pull u.drop
  let v := targetForm w.motive j u.var
  let a := together h u (markedBit x) r (getTag r t) (contents x) t (getContent r t) v
  exact (togetherBody h u (markedBit x) r (getTag r t) (contents x) t (getContent r t)
    v (w.applySplit j u.var)).conv a

theorem chooseYes : EqAt E (side l D z s (K yes)) (origin z) (resultAt l D (K yes)) :=
  (((((bitLaw E l true).arg (responds c.motive)).arg
    (c.initial.conv (getResponse c.motive (trueBit E)).rev)).arg
    (c.later.conv (getResponse c.motive (falseBit E)).rev)).eq).conv
    (getResponse c.motive (trueBit E))

theorem chooseNo : EqAt E (side l D z s (K no)) (advance l D s) (resultAt l D (K no)) :=
  (((((bitLaw E l false).arg (responds c.motive)).arg
    (c.initial.conv (getResponse c.motive (trueBit E)).rev)).arg
    (c.later.conv (getResponse c.motive (falseBit E)).rev)).eq).conv
    (getResponse c.motive (falseBit E))

theorem detailYes (t : TermAt E f (K (entry yes))) :
    EqAt E (detail l D z s (tag (K yes) f)) (simple z) (target l D (K yes) f) := by
  let h := input (trueBit E)
  let q := c.pull h.drop
  let u := targetForm q.motive (trueBit _) h.var
  exact (c.explicitCase (trueBit E) t).thenEq
    ((applyEq h u c.chooseYes t t.same).thenEq (beta h u (q.initialAt h.var) t))

theorem detailNo (t : TermAt E f (K (entry no))) :
    EqAt E (detail l D z s (tag (K no) f)) (continuing l D s f) (target l D (K no) f) := by
  let h := input (falseBit E)
  let q := c.pull h.drop
  let u := targetForm q.motive (falseBit _) h.var
  exact (c.explicitCase (falseBit E) t).thenEq
    ((applyEq h u c.chooseNo t t.same).thenEq (beta h u (q.laterAt h.var) t))

end Course

end Arithmetic

end Script

end IIR

end
