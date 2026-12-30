import IIR.Arithmetic.Part02

set_option autoImplicit false

section
/-! 所有存在量词都要求一份原对象项及其语法推导。在扩展语境内取一次见证即可构造依赖函数。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def Have (E : Base X) (A : Obj X) := ∃ t, TermAt E t A

theorem given (h : TermAt E a b) : Have E b := ⟨a,h⟩
theorem Have.pull {m : Y → X} (w : Have E a) (e : Arrow F E m) : Have F (a ∘ m) := by
  obtain ⟨_,t⟩ := w
  exact given (t.pull e)

theorem Have.convert (t : Have E a) (e : Same E a b i) : Have E b := by
  obtain ⟨_,h⟩ := t
  exact given (h.conv e)

theorem Have.use (s : Have E (fun x => a x ⟶ b x))
    (h : Form E a i) (k : Form E b j) (w : Have E a) : Have E b := by
  obtain ⟨_,u⟩ := s
  obtain ⟨_,v⟩ := w
  exact given (Script.use h k u v)

theorem Have.atArg {D : Family X} (s : Have E (prod a D))
    (h : Form E a i) (d : Form h.bind D j) (t : TermAt E f a) :
    Have E (fill D f) := by
  obtain ⟨_,u⟩ := s
  exact given (applyTerm h d u t)

theorem abstractArg {D : Family X} (h : Form E a i) (d : Form h.bind D j) (s : Have h.bind D) :
    Have E (prod a D) := by
  obtain ⟨_,u⟩ := s
  exact given (lambda h d u)

theorem imply (h : Form E a i) (k : Form E b j) (s : Have h.bind (b ∘ Prod.fst)) :
    Have E (fun x => a x ⟶ b x) := abstractArg h (k.wk h.drop) s

theorem entered {m : Y → X} (s : Arrow F E m) (h : Form E a i)
    {t : Obj Y} (k : TermAt F t (a ∘ m)) :
    Arrow F h.bind (fun x => (m x,t x)) :=
  (s.pair h).comp (k.insert (h.wk s))

def above (D : Family X) : Row X :=
  fun y => D (y.1.1,Counting.next y.1.2)

theorem realizedCourse {D : Family X} {z : Obj X} {B : Row X}
    (d : Over E D l) (start : TermAt E z (fill D (K Counting.zero)))
    (w : TermAt d.bind B (above D)) :
    Course E l D z (fun x n h => B ((x,n),h)) := by
  refine ⟨d,start,?_⟩
  intro Y F m y k r n t
  exact w.pull (entered (entered r (nat E) n) d t)

theorem induct {D : Family X} (d : Over E D l) (base : Have E (fill D (K Counting.zero)))
    (step : Have d.bind (above D)) (t : Num E n) : Have E (fill D n) := by
  obtain ⟨_,p⟩ := base
  obtain ⟨_,q⟩ := step
  exact given ((realizedCourse d p q).apply t)

theorem splitNumber {D : Family X} (d : Over E D l) (base : Have E (fill D (K Counting.zero)))
    (step : Have (nat E).bind (fun x => D (x.1,Counting.next x.2)))
    (t : Num E n) : Have E (fill D n) :=
  induct d base (step.pull d.drop) t

end Arithmetic

end Script

end IIR

end

section
/-! 可及性构造使用的两个局部操作。零无前驱，后继间的边可去掉两端的后继。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

variable {q : SetLogic.PR 2} {D : Family X}
structure Shrinks (q : SetLogic.PR 2) : Prop where
  bottom : ∀ {X : Type} {E : Base X} {a y}, Num E y → Form E a 0 →
    Have E (holds q y (K Counting.zero)) → Have E a
  contract : ∀ {X : Type} {E : Base X} {y x}, Num E y → Num E x →
    Have E (holds q (succ y) (succ x)) → Have E (holds q y x)

def premise (q : SetLogic.PR 2) (n : Obj X) (D : Family X) : Family X :=
  fun a => edge q a.2 (n a.1) ⟶ D a

def initial (q : SetLogic.PR 2) (n : Obj X) (D : Family X) :=
  prod (K ℕᵢ) (premise q n D)

def offset (D : Family X) : Family X := fun y => D (y.1,Counting.next y.2)

theorem atNumber (p : Over E D l) (i : Num E n) : Form E (fill D n) l :=
  specialize (nat E) p i

theorem premiseType (q : SetLogic.PR 2) (p : Over E D 0) (i : Num E n) :
    Over E (premise q n D) 0 :=
  funSpace (relates q (nat E).var (i.pull (nat E).drop)) p

theorem initialType (q : SetLogic.PR 2) (p : Over E D 0) (i : Num E n) :
    Form E (initial q n D) 0 := makePi (nat E) (premiseType q p i)

theorem examine (p : Over E D 0) (i : Num E n) (r : Have E (initial q n D))
    (y : Num E m) (e : Have E (holds q m n)) : Have E (fill D m) :=
  (Have.atArg r (nat E) (premiseType q p i) y).use (relates q y i) (atNumber p y) e

end Arithmetic

end Script

end IIR

end

section
/-! 若性质对全部原码前驱封闭，其沿后继的逆像也对前驱封闭。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def conditionAt (q : SetLogic.PR 2) (D : Family X) : Family X :=
  fun a => initial q Prod.snd (rebase D Prod.fst) a ⟶ D a
def progressive (q : SetLogic.PR 2) (D : Family X) := prod (K ℕᵢ) (conditionAt q D)

variable {q : SetLogic.PR 2} {D L : Family X}

theorem condType (q : SetLogic.PR 2) (p : Over E D 0) : Over E (conditionAt q D) 0 := by
  let a := nat E
  exact funSpace (initialType q (reindex p a.drop) a.var) p

theorem byStep (q : SetLogic.PR 2) (p : Over E D 0)
    (g : ∀ {Y : Type} {F : Base Y} {m : Y → X} {n}, Arrow F E m →
      Num F n → Have F (initial q n (rebase D m)) → Have F (fill (rebase D m) n)) :
    Have E (progressive q D) := by
  let a := nat E
  let b := initialType q (reindex p a.drop) a.var
  exact abstractArg a (condType q p) (imply b p
    (g (a.drop.comp b.drop) (a.var.pull b.drop) (given b.var)))

end Arithmetic

end Script

end IIR

end

section
/-! 把通用前驱归纳用于原 IIR 可及性族。假设只涉及零与同时取前驱。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def predicateAt (q : SetLogic.PR 2) : Family X := Reached q Prod.snd

theorem familyOfProofs (E : Base X) (q : SetLogic.PR 2) :
    Over E (predicateAt q) 0 := member q (nat E).var

end Arithmetic

end Script

end IIR

end

section
/-! 通过对象 J 在自然数上的小族中沿路径运输。用第一级的自然数归纳分开零与后继。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def equalN (n m : Obj X) : Obj X := fun x => ident 0 ℕᵢ (n x) (m x)
abbrev IsEqual (E : Base X) (n m : Obj X) := Have E (equalN n m)

variable {D F₀ : Family X}
theorem reflAt (t : Num E n) : IsEqual E n n :=
  given (reflexive (nat E) t)

theorem pathTypeEq (t : Num E n) (t' : Num E x₀) (u : Num E m) (u' : Num E y₀)
    (w : EqAt E n x₀ (K ℕᵢ)) (v : EqAt E m y₀ (K ℕᵢ)) :
    Same E (equalN n m) (equalN x₀ y₀) 0 := by
  let k := nat E
  let h := nat k.bind
  exact together k h t t' w u u' v (idForm (nat _) (k.var.pull h.drop) h.var)

theorem fromJudgment (t : Num E n) (u : Num E m) (w : EqAt E n m (K ℕᵢ)) :
    IsEqual E n m :=
  (reflAt t).convert (pathTypeEq t t t u t.same w)

theorem along (p : Over E D l) (t : Num E n) (u : Num E m)
    (e : IsEqual E n m) (v : Have E (fill D n)) : Have E (fill D m) := by
  obtain ⟨_,h⟩ := e
  obtain ⟨_,q⟩ := v
  let r := nat E
  let b := q.conv (letType r p t).rev
  exact given ((move r (chooseType r p) t u h b).conv (letType r p u))

theorem congruence (d : Num (nat E).bind F₀) (t : Num E n) (u : Num E m)
    (e : IsEqual E n m) : IsEqual E (fill F₀ n) (fill F₀ m) := by
  let b := nat E
  let a := specialize b d t
  let p := idForm (nat _) (a.pull b.drop) d
  exact along p t u e (reflAt a)

def selectSort (A : Obj X) : Obj X :=
  runNat 1 (K (U 0)) A (fun _ _ _ => unit 0)

theorem distinguish (t : Form E a 0) (i : Num E n)
    (v : IsEqual E (succ n) (K Counting.zero)) : Have E a := by
  let c : Course E 1 (K (U 0)) a (fun _ _ _ => unit 0) := ⟨univ _ 0,t,fun _ _ _ => one _ 0⟩
  let b := nat E
  let p : Over E (fun x => selectSort a x.1 ⬝ x.2) 0 := (c.pull b.drop).apply b.var
  let u := given ((sole E 0).conv (c.endEq i).rev)
  exact (along p (increment i) (start E) v u).convert c.beginEq

end Arithmetic

end Script

end IIR

end

section
/-! 用独审的同一原始递归表达式比较。第二数反复取前驱，次数等于第一数，检查结果非零。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

open SetLogic (PR)
def predecessorCode : PR 1 := .prec .null (.var 0)
def minusCode : PR 2 := .prec (.var 0) (.comp predecessorCode (fun _ => .var 1))
def testCode : PR 1 := .prec (.comp .next fun _ => .null) .null
def lessCode : PR 2 := .comp testCode (fun _ => minusCode)

def predecessor (n : Obj X) : Obj X := fun x => interpret predecessorCode (fun _ => n x)
def minus (m n : Obj X) : Obj X := fun x => interpret minusCode (SetLogic.PR.args (m x) (n x))
def check (n : Obj X) : Obj X := fun x => interpret testCode (fun _ => n x)
def positive (n : Obj X) : Obj X := equalN (check n) (K Counting.zero)

theorem void (E : Base X) : Defined E (fun _ => (Fin.elim0 : Fin 0 → Term)) :=
  fun i => Fin.elim0 i

theorem pred (t : Num E n) : Num E (predecessor n) :=
  program predecessorCode (fun x _ => n x) (fun _ => t)

theorem diff (s : Num E m) (t : Num E n) : Num E (minus m n) :=
  program minusCode _ (prepend s (prepend t (void E)))

theorem test (t : Num E n) : Num E (check n) :=
  program testCode (fun x _ => n x) (fun _ => t)

theorem positiveAt (t : Num E n) : Form E (positive n) 0 :=
  idForm (nat E) (test t) (start E)

theorem basePred (E : Base X) :
    EqAt E (predecessor (K Counting.zero)) (K Counting.zero) (K ℕᵢ) :=
  zeroEquation .null (.var 0) _ (void E)

theorem nextPred (t : Num E n) : EqAt E (predecessor (succ n)) n (K ℕᵢ) :=
  nextEquation .null (.var 0) _ (void E) t

theorem baseDiff (t : Num E n) : EqAt E (minus (K Counting.zero) n) n (K ℕᵢ) :=
  zeroEquation (.var 0) (.comp predecessorCode (fun _ => .var 1)) _ (prepend t (void E))

theorem nextDiff (s : Num E m) (t : Num E n) :
    EqAt E (minus (succ m) n) (predecessor (minus m n)) (K ℕᵢ) :=
  nextEquation (.var 0) (.comp predecessorCode (fun _ => .var 1)) _ (prepend t (void E)) s

theorem baseCheck (E : Base X) :
    EqAt E (check (K Counting.zero)) (succ (K Counting.zero)) (K ℕᵢ) :=
  zeroEquation (.comp .next fun _ => .null) .null _ (void E)

theorem nextCheck (t : Num E n) : EqAt E (check (succ n)) (K Counting.zero) (K ℕᵢ) :=
  nextEquation (.comp .next fun _ => .null) .null _ (void E) t

end Arithmetic

end Script

end IIR

end

section
/-! 在对象同一类型中归纳两个同步取前驱的迭代，得到截断减法的零律和位移律。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

theorem predCong (t : Num E n) (u : Num E m) (e : EqAt E n m (K ℕᵢ)) :
    EqAt E (predecessor n) (predecessor m) (K ℕᵢ) :=
  sameBody (nat E) (nat _) (pred (nat E).var) t u e

theorem march {A₀ B₀ : Family X} (p : Num (nat E).bind A₀) (r : Num (nat E).bind B₀)
    (b : EqAt E (fill A₀ (K Counting.zero)) (fill B₀ (K Counting.zero)) (K ℕᵢ))
    (e : EqAt (nat E).bind (offset A₀) (predecessor A₀) (K ℕᵢ))
    (d : EqAt (nat E).bind (offset B₀) (predecessor B₀) (K ℕᵢ))
    (t : Num E n) : IsEqual E (fill A₀ n) (fill B₀ n) := by
  let h := nat E
  let a := idForm (nat h.bind) p r
  let z := start E
  let w := fromJudgment (specialize h p z) (specialize h r z) b
  let s := increment h.var
  let f := specialize (nat h.bind) (p.pull (h.drop.pair h)) s
  let g := specialize (nat h.bind) (r.pull (h.drop.pair h)) s
  let j := pathTypeEq f (pred p) g (pred r) e d
  let u := congruence (pred (nat a.bind).var) (p.pull a.drop) (r.pull a.drop) (given a.var)
  exact induct (D := equalN A₀ B₀) a w (u.convert (j.pull a.drop).rev) t

theorem annihilate (t : Num E n) :
    IsEqual E (minus n (K Counting.zero)) (K Counting.zero) := by
  let a := nat E
  let z := start a.bind
  exact march (diff a.var z) z (baseDiff (start E)) (nextDiff a.var z) (basePred _).rev t

theorem shift (s : Num E m) (t : Num E n) :
    IsEqual E (minus (succ m) (succ n)) (minus m n) := by
  let a := nat E
  let y := a.var
  let x := t.pull a.drop
  let z := start E
  let f := increment t
  let r := predCong (diff z f) f (baseDiff f)
  let e := (nextDiff z f).thenEq (r.thenEq ((nextPred t).thenEq (baseDiff t).rev))
  exact march (diff (increment y) (increment x)) (diff y x)
    e (nextDiff (increment y) (increment x)) (nextDiff y x) s

end Arithmetic

end Script

end IIR

end

section
/-! 对象内部证明非平凡的原始递归线序全域可及，并在外部核对关系恰为自然数严格小于。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

theorem smaller : Shrinks lessCode := by
  constructor
  · intro X E A y t k v
    let z := start E
    let w := along (positiveAt (nat E).var) (diff t z) z (annihilate t) v
    let e := pathTypeEq (test z) (increment z) z z (baseCheck E) z.same
    exact distinguish k z (w.convert e)
  · intro X E y x s t v
    exact along (positiveAt (nat E).var) (diff (increment s) (increment t)) (diff s t)
      (shift s t) v

end Arithmetic

end Script

end IIR

end

section
/-! 沿可及树消去，动机只读取根处数码，忽略可及性证本身。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def motive (D : Family X) : Obj X := fun x => lam fun n => lam fun _ => D (x,n)

def premiseAt (q : SetLogic.PR 2) (l : Nat) (D : Family X) (S n f : Obj X) :=
  IHAt acc.r l (K acc.I) (K acc.O) (K (acc.family (tree q))) (K (acc.out (tree q)))
    (motive D) S n f

abbrev partialMotive (q : SetLogic.PR 2) (l : Nat) : Family X :=
  fun x => Reached q Prod.snd x ⟶ U l

theorem propertyType (q : SetLogic.PR 2) (E : Base X) (l : Nat) :
    Form (nat E).bind (partialMotive q l) (l+1) := by
  exact (funSpace (familyOfProofs E q) (univ _ l)).level (Nat.zero_max _)

theorem motivation (q : SetLogic.PR 2) (p : Over E D l) :
    Induction E acc.r (K acc.I) (K acc.O) (K (tree q)) (motive D) l :=
  (access E).byMotive (accessible q E)
    (lambda (nat E) (propertyType q E l) (constant (familyOfProofs E q) p))

theorem betaAt (p : Over E D l) (t : Num E n) (u : TermAt E a (Reached q n)) :
    Same E (serve acc.r (motive D) n a) (fill D n) l := by
  let j := beta (nat E) (propertyType q E l) (constant (familyOfProofs E q) p) t
  let h := member q t
  exact (arrowEq h (univ E l) j u u.same).thenEq (constBeta h u (atNumber p t))

theorem premisesType (p : Over E D l) (t : Num E n) (s : Signature E S)
    (u : TermAt E f (Cargo q n S)) :
    Form E (premiseAt q l D S n f) l :=
  (motivation q p).ihForm s t u

theorem replaceNode (p : Over E D l) (t : Num E n) (s : Signature E S)
    (s' : Signature E R) (e : EqAt E S R (K acc.sig)) (u : TermAt E f (Cargo q n S)) :
    Same E (premiseAt q l D S n f) (premiseAt q l D R n f) l := by
  let a := (access E).sig
  let r := inside q (t.pull a.drop) a.var
  let w := a.drop.comp r.drop
  let d := premisesType (reindex p w) (t.pull w) (a.var.pull r.drop) r.var
  exact together a r s s' e u (u.conv (switch q t s s' e)) u.same d

end Transfinite

end Arithmetic

end Script

end IIR

end

section
/-! 在任意目标层上写出沿给定原始递归码的进步性和归纳结论。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

theorem indexType (q : SetLogic.PR 2) (p : Over E D l) (t : Num E n) :
    Over E (premise q n D) l :=
  (funSpace (relates q (nat E).var (t.pull (nat E).drop)) p).level (Nat.zero_max _)

theorem priorType (q : SetLogic.PR 2) (p : Over E D l) (t : Num E n) :
    Form E (initial q n D) l :=
  (makePi (nat E) (indexType q p t)).level (Nat.zero_max _)

theorem clause (q : SetLogic.PR 2) (p : Over E D l) : Over E (conditionAt q D) l :=
  (funSpace (priorType q (reindex p (nat E).drop) (nat E).var) p).level (Nat.max_self _)

theorem pay (p : Over E D l) (w : Have E (progressive q D))
    (t : Num E n) (g : Have E (initial q n D)) : Have E (fill D n) :=
  (Have.atArg w (nat E) (clause q p) t).use (priorType q p t) (atNumber p t) g

theorem enough (p : Over E D l) (q : SetLogic.PR 2) (t : Num E n)
    (w : ∀ {Y : Type} {F : Base Y} {m : Y → X} {y e}, Arrow F E m →
      Num F y → TermAt F e (holds q y (n ∘ m)) → Have F (fill (rebase D m) y)) :
    Have E (initial q n D) := by
  let h := nat E
  let a := relates q h.var (t.pull h.drop)
  let r := h.drop.comp a.drop
  exact abstractArg h (indexType q p t)
    (imply a p (w r (h.var.pull a.drop) a.var))

def position (q : SetLogic.PR 2) (n m e : Obj X) : Obj X :=
  fun x => (earlier q (n x)).pair (m x) (e x)

theorem entry (t : Num E n) (u : Num E m) (e : TermAt E a (holds q m n)) :
    TermAt E (position q n m a) (Below q n) :=
  pack (nat E) (link q t) u
    (e.conv (letType (nat E) (relates q (nat E).var (t.pull (nat E).drop)) u).rev)

theorem identify (t : Num E n) (u : Num E m) (e : TermAt E a (holds q m n)) :
    EqAt E (act (predIndex q n) (position q n m a)) m (K ℕᵢ) := by
  let b := below q t
  let k := beta b (nat _) (lower q (t.pull b.drop) b.var) (entry t u e)
  let v := letType (nat E) (relates q (nat E).var (t.pull (nat E).drop)) u
  exact k.thenEq (firstBeta (nat E) (link q t) u (e.conv v.rev))

end Transfinite

end Arithmetic

end Script

end IIR

end

section
/-! 每个真实前驱可作为 IIR 的递归位置，读出对应数码上的假设。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def requirements (q : SetLogic.PR 2) (D : Family X) (n f : Obj X) : Obj X :=
  premises acc.r (K acc.I) (K acc.O) (motive D) (Below q n) (predIndex q n) f

theorem atIndex (t : Num E n) (i : TermAt E a (Below q n)) :
    Num E (act (predIndex q n) a) :=
  use (below q t) (nat E) (index q t) i

theorem atPosition (t : Num E n) (u : TermAt E f (address q n))
    (i : TermAt E a (Below q n)) :
    TermAt E (act f a) (Reached q (act (predIndex q n) a)) :=
  (reader q E).child (below q t) (index q t) u i

theorem previous (p : Over E D l) (t : Num E n) (u : TermAt E f (address q n))
    (g : TermAt E h (requirements q D n f)) (y : Num E m) (r : TermAt E a (holds q m n)) :
    Have E (fill D m) := by
  let b := below q t
  let m₀ := motivation q p
  let k := m₀.pull b.drop
  let w := atIndex (t.pull b.drop) b.var
  let z := atPosition (t.pull b.drop) (u.pull b.drop) b.var
  let h₀ := k.test w z
  let e := entry t y r
  let input := applyTerm b h₀ g e
  let x := atIndex t e
  let c := betaAt p x (atPosition t u e)
  let d := sameFill (nat E) p x y (identify t y r)
  exact given (input.conv (c.thenEq d))

theorem previousAll (p : Over E D l) (t : Num E n) (u : TermAt E f (address q n))
    (g : TermAt E h (requirements q D n f)) : Have E (initial q n D) := by
  apply enough p q t
  intro Y F m y e r i z
  exact previous (reindex p r) (t.pull r) (u.pull r) (g.pull r) i z

end Transfinite

end Arithmetic

end Script

end IIR

end
