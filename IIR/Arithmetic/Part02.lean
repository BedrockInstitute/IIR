import IIR.Arithmetic.Part01

set_option autoImplicit false

section
/-! 归纳的零等式及后继等式中最后一个待求投影。 -/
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

def before (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (b f : Obj X) :=
  history l D (runNat l D z s) (K signature) (tag b f)

theorem available (u : Bit E b) (t : TermAt E f (Input b)) :
    TermAt E (before l D z s b f) (Demand l D b f) :=
  (c.past (sig E) ((toTag u t).conv (chooseShape E).rev)).conv (explicitDemand c.motive u t)

theorem beginEq : EqAt E (act (runNat l D z s) (K Counting.zero)) z
    (fill D (K Counting.zero)) := by
  let a := trueBit E
  let b := startTag E
  let u := demand c.motive a b
  let t := specialize (nat E) c.motive (start E)
  let v := c.available a b
  let e := arrowEq u t (c.detailYes b) v v.same
  exact (c.firstStep (toTag a b)).thenEq (e.thenEq (unchanged u t c.begin v))

theorem stepEq (t : TermAt E f (K (entry no))) :
    EqAt E (act (runNat l D z s) (reconstruct (K no) f))
      (fun x => s x (lookup f x) (earned l D f (before l D z s (K no) f) x))
      (fill D (reconstruct (K no) f)) := by
  let a := falseBit E
  let u := demand c.motive a t
  let w := specialize (nat E) c.motive (assemble a t)
  let v := c.available a t
  let e := arrowEq u w (c.detailNo t) v v.same
  let k := (c.pull u.drop).advanceAt (t.pull u.drop) u.var
  exact (c.firstStep (toTag a t)).thenEq (e.thenEq (beta u (w.pull u.drop) k v))

end Course

end Arithmetic

end Script

end IIR

end

section
/-! 递归结果沿普通参数分配，标签的投影及其依赖余项一同改写。 -/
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

theorem historyEq (w : Change E S f H g) :
    EqAt E (history l D (runNat l D z s) S f)
      (history l D (runNat l D z s) H g) (Reason l D S f) := by
  let h := (basic E).sig
  let r := shape h.var
  let u := c.pull (h.drop.comp r.drop)
  let t := h.var.pull r.drop
  exact togetherBody h r w.left w.right w.same w.first w.last w.argument
    (reason u.motive t r.var) (u.past t r.var)

theorem distribute (t : Tagged E f) :
    EqAt E (history l D (runNat l D z s) (K signature) f)
      (history l D (runNat l D z s) (selection f) (payloadOf f))
      (Reason l D (K signature) f) := by
  let q := induction c.motive
  let p := q.mapping c.full
  let d := q.toDecoder
  let b := bit E
  let a := t.conv (chooseShape E).rev
  let u := p.atArg d (sole _ 0) b (decideSig E) a
  let k := d.argParts b (sole _ 0) (decideSig E) a
  let w := p.after d (sole _ 0) b (decideSig E) k.1 k.2
  let e := q.ihArg (sole _ 0) b (decideSig E) a
  exact u.thenEq ((w.thenEq (c.historyEq (toBit t))).conv e.rev)

theorem decompose (r : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (before l D z s b f)
      (history l D (runNat l D z s) (fun x => either (b x)) f)
      (Demand l D b f) := by
  let h := bit E
  let u := input h.var
  let x := toTag r t
  let w := c.pull (h.drop.comp u.drop)
  let j := h.var.pull u.drop
  let v := demand w.motive j u.var
  let m := w.past (decision j) u.var
  let a := togetherBody h u (markedBit x) r (getTag r t) (contents x) t (getContent r t) v m
  let e := (c.distribute x).thenEq (a.conv (atRoot c.motive x).rev)
  exact e.conv (explicitDemand c.motive r t)

theorem obtainBranch (t : TermAt E f (K (entry no))) :
    EqAt E (before l D z s (K no) f)
      (history l D (runNat l D z s) (K branch) f)
      (Reason l D (K branch) f) := by
  let b := decision (falseBit E)
  let w := noSig E
  let k : Change E (K (either no)) f (K branch) f :=
    ⟨b,branchSig E,w,t,t.conv (shapeCong b (branchSig E) w),t.same⟩
  exact ((c.decompose (falseBit E) t).thenEq (c.historyEq k)).conv (k.types c.motive)

end Course

end Arithmetic

end Script

end IIR

end

section
/-! 积的左右因子均判断相等时，第一投影沿积的改写相等。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

variable {p q u₀ v₀ : Obj X}

def productType (i j : Nat) (a b : Obj X) : Obj X :=
  fun x => (times i j (a x) (b x)).ty
def projectFirst (i j : Nat) (a b : Obj X) : Obj X :=
  fun x => lam (times i j (a x) (b x)).fst

theorem factor (s : Form E a i) (t : Form E b j) :
    TermAt E (projectFirst i j a b) (fun x => productType i j a b x ⟶ a x) := by
  let h := timesForm s t
  exact funLam h s (project (s.wk h.drop) (t.wk h.drop) h.var)

theorem factorBeta (s : Form E a i) (t : Form E b j) (m : TermAt E f (productType i j a b)) :
    EqAt E (act (projectFirst i j a b) f)
      (fun x => (times i j (a x) (b x)).fst (f x)) a := by
  let h := timesForm s t
  exact beta h (s.wk h.drop) (project (s.wk h.drop) (t.wk h.drop) h.var) m

theorem changeFactor (s : Form E a i) (t : Form E b j) (s' : Form E p i) (t' : Form E q j)
    (e : Same E a p i) (d : Same E b q j)
    (m : TermAt E f (productType i j a b)) (n : TermAt E g (productType i j p q))
    (v : EqAt E f g (productType i j a b)) :
    EqAt E (fun x => (times i j (a x) (b x)).fst (f x))
      (fun x => (times i j (p x) (q x)).fst (g x)) a := by
  let h := univ E i
  let w := univ h.bind j
  let x₀ : Form w.bind (Prod.snd ∘ Prod.fst) i := h.var.pull w.drop
  let y₀ : Form w.bind Prod.snd j := w.var
  let z := togetherBody h w s s' e t t' d (funSpace (timesForm x₀ y₀) x₀) (factor x₀ y₀)
  exact (factorBeta s t m).rev.thenEq ((arrowEq (timesForm s t) s z m v).thenEq
    ((factorBeta s' t' n).conv e.rev))

end Script

end IIR

end

section
/-! 在后继的递归支取出整族递归结果。其第二分量保持原来的续签名要求。 -/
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

def delivered (g f : Obj X) : Obj X := fun x => lam fun y => g x ⬝ (positions f x ⬝ y)
def fieldResult (l : Nat) (D : Family X) (f : Obj X) :=
  Reason l D (toUnit f) (unitRest f)
def recursivePair (l : Nat) (D : Family X) (f : Obj X) :=
  productType l l (raw D f) (fieldResult l D f)

theorem rawEq (p : Over E D l) (r : Record E f) :
    Same E (Reason l D (K branch) f) (recursivePair l D f) l := by
  let k := keep (unitArrow E) (basic E).sig (terminal E)
  exact (induction p).ihRec (sole E 0) (one E 0) (pointMap E) k (r.conv (atBranch E).rev)

theorem fieldForm (p : Over E D l) (r : Record E f) : Form E (fieldResult l D f) l :=
  reason p (branchTail (poses r)).1 (toEnd r)

namespace Course
variable (c : Course E l D z s)
include c

theorem receive (r : Record E f) :
    TermAt E (delivered (runNat l D z s) f) (raw D f) :=
  (induction c.motive).applyBranches c.full (one _ 0) (pointMap E) (poses r)

theorem inRaw (t : TermAt E f (K (entry no))) :
    TermAt E (before l D z s (K no) f) (recursivePair l D f) := by
  let d := (decision (falseBit E))
  let e := noSig E
  let a := t.conv (shapeCong d (branchSig E) e)
  let w := sameReason c.motive d (branchSig E) e t a t.same
  exact (c.available (falseBit E) t).conv (w.thenEq (rawEq c.motive (toRecord t)))

theorem returnedRaw (t : TermAt E f (K (entry no))) :
    EqAt E (fun x => (times l l (raw D f x) (fieldResult l D f x)).fst
      (before l D z s (K no) f x)) (delivered (runNat l D z s) f) (raw D f) := by
  let r := toRecord t
  let a := one E 0
  let u := pointMap E
  let m := induction c.motive
  let d := m.toDecoder
  let p := m.mapping c.full
  let k := keep (unitArrow E) (basic E).sig (terminal E)
  let q := r.conv (atBranch E).rev
  let e := p.atRec d (sole E 0) a u k q
  let v := ((c.obtainBranch t).thenEq e).conv (rawEq c.motive r)
  let y := mapped d.toScheme ((p.action d).algebra d.toScheme) (d.results a u) k
  let j := m.goals.recurse d a (sole E 0) u k y q
  let A := rawType c.motive r
  let B := fieldForm c.motive r
  let w := c.receive r
  let l₀ := changeFactor A B A B A.same B.same (c.inRaw t) (pairOf A B w j) v
  exact l₀.thenEq (firstBeta A (constant A B) w (j.conv (constBeta A w B).rev))

end Course

end Arithmetic

end Script

end IIR

end

section
/-! 在唯一分枝求值，得到原递归程序在实际前驱上的应用。 -/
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

def childAt (f : Obj X) : Obj X := act (positions f) (K (star 0))

theorem actualChild (r : Record E f) : Num E (childAt f) :=
  use (one _ 0) (nat E) (poses r) (sole E 0)

theorem childChange (r : Record E f) : EqAt E (childAt f) (lookup f) (K ℕᵢ) :=
  arrowEq (one _ 0) (nat E) ((innerCast E).fstEq r) (sole _ 0) (sole _ 0).same

namespace Course
variable (c : Course E l D z s)
include c

def incomingAt (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (f : Obj X) : Obj X :=
  fun x => (times l l (gain D f x) (unit l)).fst (before l D z s (K no) f x)

theorem retrieved (t : TermAt E f (K (entry no))) :
    EqAt E (incomingAt l D z s f) (delivered (runNat l D z s) f) (raw D f) := by
  let r := toRecord t
  let p := c.motive
  let v := (c.available (falseBit E) t).conv (noReason p t)
  let u := c.inRaw t
  let w := changeFactor (rawType p r) (fieldForm p r) (gainType p r) (one E l)
    (gainEq p r) (tailReason p r) u v u.same
  exact w.rev.thenEq (c.returnedRaw t)

theorem viaChild (t : TermAt E f (K (entry no))) :
    EqAt E (earned l D f (before l D z s (K no) f))
      (act (runNat l D z s) (childAt f)) (act (abs D) (childAt f)) := by
  let h := one E 0
  let a := toRecord t
  let b := use (one _ 0) (nat _) ((poses a).pull h.drop) h.var
  let k := chooseType (nat E) c.motive
  let m := mapType (nat h.bind) (k.pull h.drop) b
  let w := atSection (nat h.bind) (k.pull h.drop) (c.full.pull h.drop) b
  let e := applyEq h m (c.retrieved t) (sole _ 0) (sole _ 0).same
  exact e.thenEq (beta h m w (sole _ 0))

theorem previous (t : TermAt E f (K (entry no))) :
    EqAt E (earned l D f (before l D z s (K no) f))
      (act (runNat l D z s) (lookup f)) (fill D (lookup f)) := by
  let k := chooseType (nat E) c.motive
  let w := mapType (nat (nat E).bind) (k.pull (nat E).drop) (nat E).var
  let r := toRecord t
  let e := applyEq (nat E) w c.full.same (actualChild r) (childChange r)
  let u := imageSame (nat E) k (actualChild r) (childChange r)
  exact ((c.viaChild t).thenEq e).conv (u.thenEq (letType (nat E) c.motive (getChild r)))

end Course

end Arithmetic

end Script

end IIR

end

section
/-! 由原演算的判断同余得到开放参数上的自然数后继计算式。 -/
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

theorem congruent (q : Num E m) (_t : Num E n) (e : EqAt E m n (K ℕᵢ)) :
    EqAt E (act (runNat l D z s) m) (act (runNat l D z s) n) (fill D m) := by
  let k := chooseType (nat E) c.motive
  let w := mapType (nat (nat E).bind) (k.pull (nat E).drop) (nat E).var
  exact (applyEq (nat E) w c.full.same q e).conv (letType (nat E) c.motive q)

theorem endEq (p : Num E n) : EqAt E (act (runNat l D z s) (succ n))
    (fun x => s x (n x) (act (runNat l D z s) n x)) (fill D (succ n)) := by
  let t := nextTag p
  let v := getChild (toRecord t)
  let e := readSucc p
  let b := getIH c.motive t (c.available (falseBit E) t)
  let a := (c.previous t).thenEq (c.congruent v p e)
  let h := nat E
  let d := c.motive
  let up := h.drop.comp d.drop
  let x₀ := h.var.pull d.drop
  let w := specialize (nat d.bind) (reindex d up) (increment x₀)
  let y := c.forward up x₀ d.var
  let k := togetherBody h d v p e b (c.apply p) a w y
  let r := together h d v p e b (c.apply p) a w
  exact (c.stepEq t).thenEq (k.conv r)

end Course

end Arithmetic

end Script

end IIR

end

section
/-! 每个原始递归码在数码上的判断值与同码求值一致，允许输入先按对象判断等式化为数码。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

theorem courseOf (z : SetLogic.PR k) (s : SetLogic.PR (k+2)) {ρ : Vector X k} (v : Defined E ρ) :
    Course E 0 (number X) (programAt z ρ) (compute k s ρ) := by
  apply recursion (program z ρ v)
  intro Y F m n h e i j
  let b : Defined F (ρ ∘ m) := fun i => (v i).pull e
  exact program s _ (prepend i (prepend j b))

end Arithmetic

end Script

end IIR

end

section
/-! 把数码上的原始递归表示和开参数的递归方程直接写成原推导。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

theorem zeroEquation (z : SetLogic.PR k) (s : SetLogic.PR (k+2)) (ρ : Vector X k) (h : Defined E ρ) :
    EqAt E (programAt (.prec z s) (fun x => SetLogic.cons Counting.zero (ρ x)))
      (programAt z ρ) (K ℕᵢ) :=
  (courseOf z s h).beginEq

theorem nextEquation (z : SetLogic.PR k) (s : SetLogic.PR (k+2)) (ρ : Vector X k)
    (h : Defined E ρ) (t : Num E n) :
    let m := programAt (.prec z s) (fun x => SetLogic.cons (n x) (ρ x))
    EqAt E (programAt (.prec z s) (fun x => SetLogic.cons (Counting.next (n x)) (ρ x)))
      (programAt s (fun x => SetLogic.cons (n x) (SetLogic.cons (m x) (ρ x)))) (K ℕᵢ) :=
  (courseOf z s h).endEq t

end Arithmetic

end Script

end IIR

end

section
/-! 可及树只请求原码的真实前驱。把逐个前驱的证据送入递归分枝所在的原指标。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def belowAt (q : SetLogic.PR 2) (n f : Obj X) : Obj X := fun x => (earlier q (n x)).fst (f x)
def proofAt (q : SetLogic.PR 2) (n f : Obj X) : Obj X := fun x => (earlier q (n x)).snd (f x)
def allEarlier (q : SetLogic.PR 2) (n : Term) :=
  pi ℕᵢ fun y => edge q y n ⟶ atPoint q y
def Prior (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => allEarlier q (n x)
def address (q : SetLogic.PR 2) (n : Obj X) : Obj X :=
  fun x => acc.field (acc.family (tree q)) (Below q n x) (predIndex q n x)

def familyOf (q : SetLogic.PR 2) (n h : Term) : Term :=
  let b := earlier q n
  lam fun v => h ⬝ b.fst v ⬝ b.snd v

variable (q : SetLogic.PR 2)

theorem lower (t : Num E n) (p : TermAt E f (Below q n)) :
    Num E (belowAt q n f) := proj₁ (nat E) (link q t) p

theorem condition (t : Num E n) (p : TermAt E f (Below q n)) :
    TermAt E (proofAt q n f) (holds q (belowAt q n f) n) := by
  let b := relates q (nat E).var (t.pull (nat E).drop)
  exact (proj₂ (nat E) (link q t) p).conv (letType (nat E) b (lower q t p))

theorem priorValue (t : Num E n) (s : TermAt E h (Prior q n)) (u : Num E m) :
    TermAt E (act h m) (fun x => holds q m n x ⟶ Reached q m x) := by
  let b := nat E
  exact applyTerm b (funSpace (relates q b.var (t.pull b.drop)) (member q b.var)) s u

theorem subpoint (t : Num E n) (s : TermAt E h (Prior q n)) (u : Num E m)
    (e : TermAt E f (holds q m n)) :
    TermAt E (act (act h m) f) (Reached q m) :=
  use (relates q u t) (member q u) (priorValue q t s u) e

theorem fieldFormFor (t : Num E n) : Form E (address q n) 0 :=
  ((access E).decoder (accessible q E)).fields (below q t) (index q t)

theorem branchesAt (t : Num E n) (s : TermAt E h (Prior q n)) :
    TermAt E (fun x => familyOf q (n x) (h x)) (address q n) := by
  let b := below q t
  let t' := t.pull b.drop
  let s' := s.pull b.drop
  let k := lower q t' b.var
  let w := subpoint q t' s' k (condition q t' b.var)
  let v := use (below q t') (nat _) (index q t') b.var
  let d := below q t'
  let e := beta d (nat _) (lower q (t'.pull d.drop) d.var) b.var
  let c := sameFill (nat _) (member q (nat b.bind).var) v k e
  exact lambda b (member q v) (w.conv c.rev)

end Arithmetic

end Script

end IIR

end

section
/-! 保留末端指标相等证，对同一码构造一层可及节点。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def Cargo (q : SetLogic.PR 2) (n S : Obj X) : Obj X := fun x =>
  acc.shapeType (acc.family (tree q)) (acc.out (tree q)) (S x) (n x)

def equalityTag (x : Term) :=
  (Write.lift 0 0 (ident 0 ℕᵢ x x)).pair (Write.refl 0 ℕᵢ x) (star 0)

def request (q : SetLogic.PR 2) (x : Term) :=
  acc.recPair (acc.family (tree q)) (acc.out (tree q)) (earlier q x).ty (lam (earlier q x).fst)
    (lam fun _ => acc.stop x (star 0)) x

def supply (q : SetLogic.PR 2) (x k : Term) :=
  (request q x).pair (familyOf q x k) (equalityTag x)

variable (q : SetLogic.PR 2)

theorem reader (E : Base X) :
    Decoder E acc.r (K acc.I) (K acc.O) (K (acc.family (tree q))) (K (acc.out (tree q))) :=
  (access E).decoder (accessible q E)

theorem inside (t : Num E n) (s : Signature E S) : Form E (Cargo q n S) 0 :=
  (reader q E).payload s t

theorem switch (t : Num E n) (s : Signature E S) (r : Signature E R)
    (e : EqAt E S R (K acc.sig)) : Same E (Cargo q n S) (Cargo q n R) 0 := by
  let k := (access E).sig
  exact sameFill k (inside q (t.pull k.drop) k.var) s r e

theorem rightIndex (t : Num E n) :
    TermAt E (fun x => equalityTag (n x)) (Cargo q n (fun x => acc.stop (n x) (star 0))) := by
  let k := (sole E 0).conv (constBeta (nat E) t (one _ 0)).rev
  let proof := pairOf (idForm (nat E) t t) (one E 0) (reflexive (nat E) t) (sole E 0)
  exact proof.conv ((reader q E).endEq t k t).rev

def followAt (q : SetLogic.PR 2) (n f : Obj X) : Obj X :=
  fun x => lam (fun _ => acc.stop (n x) (star 0)) ⬝
    acc.values (acc.out (tree q)) (predIndex q n x) (f x)

theorem inputFor (t : Num E n) (u : TermAt E f (address q n)) :
    Signature E (followAt q n f) :=
  use (argsType q t) (access E).sig (endBranch q t)
    ((reader q E).values (below q t) (index q t) u)

theorem assembleParts (t : Num E n) (u : TermAt E f (address q n)) :
    TermAt E (fun x => (request q (n x)).pair (f x) (equalityTag (n x)))
      (Cargo q n (fun x => Counting.node q (n x))) := by
  let w := reader q E
  let v := w.values (below q t) (index q t) u
  let b := unchanged (argsType q t) (access E).sig (closing t) v
  let c := switch q t (inputFor q t u) (closing t) b
  let a := fieldFormFor q t
  let j := t.pull a.drop
  let d := inside q j (inputFor q j a.var)
  let e := letType a d u
  let r := (rightIndex q t).conv (e.thenEq c).rev
  exact (pack a (chooseType a d) u r).conv
    (w.recEq (below q t) (index q t) (endBranch q t) t).rev

end Arithmetic

end Script

end IIR

end

section
/-! 任意二元码下，从每一前驱的可及证构造该点的可及证。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def extendAt (q : SetLogic.PR 2) (x t : Term) :=
  let f := acc.family (tree q)
  let v := acc.out (tree q)
  let b := acc.normalPair f v ℕᵢ (lam (Counting.node q)) x
  acc.intro (tree q) x (b.pair x (supply q x t))

def attach (q : SetLogic.PR 2) (n t : Obj X) : Obj X := fun x => extendAt q (n x) (t x)

variable (q : SetLogic.PR 2)

theorem attachTerm (r : Num E n) (k : TermAt E h (Prior q n)) :
    TermAt E (attach q n h) (Reached q n) := by
  let a := nat E
  let p := access E
  let w := segment q r
  let u := use a p.sig (nodes q E) r
  let e := beta a (p.sig.wk a.drop) (segment q a.var) r
  let c := switch q r u w e
  let d := use (nat _) (access _).sig (nodes q _) a.var
  let b := inside q (r.pull a.drop) d
  let t := assembleParts q r (branchesAt q r k)
  let j := t.conv ((letType a b r).thenEq c).rev
  let y := pack a (chooseType a b) r j
  let f := (reader q E).argEq a (nodes q E) r
  exact p.intro (accessible q E) r (y.conv f.rev)

end Arithmetic

end Script

end IIR

end
