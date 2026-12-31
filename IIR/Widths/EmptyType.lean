module

public import IIR.Widths.Sums

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {F : Base Y}
  {i j l : Nat} {A B C P x y z e v u t a b s f g : Obj X}

section
/-! From the false Boolean identity, produce an element of an arbitrary
small type. Elimination at a higher level is handled separately. -/
def falsehood : Term := ident 0 bool yes no
def fork (A c : Term) := choose 1 (fn bool (U 1) fun _ => U 0) (unit 0) A c
def code (A : Term) := fn bool (U 0) (fork A)
def small (A e : Term) := transport 0 0 bool (code A) yes no e (star 0)

theorem absurdForm (E : Base X) : Form E (K falsehood) 0 :=
  idForm (bit E) (trueBit E) (falseBit E)

theorem readFork (p : Form E A 0) (q : Bit E x) :
    Form E (fun t => fork (A t) (x t)) 0 :=
  branchAt (univ E 0) (one E 0) p q

theorem smallAt (p : Form E A 0) (q : TermAt E e (K falsehood)) :
    TermAt E (fun x => small (A x) (e x)) A := by
  let d := bit E
  let k := readFork (p.wk d.drop) d.var
  let b := chooseType d k
  let l₀ := (letType d k (trueBit E)).thenEq (branchLeft (univ E 0) (one E 0) p)
  let l₁ := (letType d k (falseBit E)).thenEq (branchRight (univ E 0) (one E 0) p)
  exact (move d b (trueBit E) (falseBit E) q ((sole E 0).conv l₀.rev)).conv l₁

end

section
/-! A family in level zero with a decoder into the given type.
The output is read only from a purported inhabitant of falsehood. -/
def args (j : Nat) (A : Term) : Params := ⟨⟨.plain,0,j⟩,unit 0,A⟩
def unitMap := fn (unit 0) (unit 0) fun _ => star 0
def node (j : Nat) (A : Term) :=
  let p := args j A
  p.recField (unit 0) unitMap (fn (unit 0 ⟶ A) p.sig fun h =>
    p.stop (star 0) (val (unit 0) A h (star 0)))

def blast (j : Nat) (A e : Term) :=
  let p := args j A
  let k := node j A
  let S := p.family k
  val S A (p.out k) (small S e)

variable [Fits j]

theorem nodeAt (p : Form E A j) :
    TermAt E (fun x => node j (A x)) (sigTy ⟨.plain,0,j⟩ (K (unit 0)) A) := by
  let d := Scheme.basic 0 p
  let h := one E 0
  let u := funSpace h p
  let w := use (one u.bind 0) (p.wk u.drop) u.var (sole u.bind 0)
  let s := (d.pull u.drop).stop (sole u.bind 0) w
  exact d.recField h (pointMap E) (funLam u d.sig s)

theorem blastAt [Charged 0] (p : Form E A j) (q : TermAt E e (K falsehood)) :
    TermAt E (fun x => blast j (A x) (e x)) A := by
  let d := Scheme.basic 0 p
  let h := nodeAt p
  let u := sole E 0
  exact (d.decoder h).serve u (smallAt (d.famAt h u) q)

end

section
variable [Fits i] [Fits j] {D : Family X}

theorem reflexiveMove (h : Form E a i) (k : TermAt E t a)
    (q : TermAt E f (fun x => a x ⟶ U j))
    (u₀ : TermAt E u (call a (K (U j)) f t)) :
    EqAt E (fun x => transport i j (a x) (f x) (t x) (t x)
      (refl i (a x) (t x)) (u x)) u (call a (K (U j)) f t) := by
  let r := moveMotive h k q
  let t := moveBeta h k q k (reflexive h k)
  exact (Fixed.same ((Script.marked h k).beta (fun p => (Fixed.ordinary p).toPathRules) j
    (Fixed.tm (pathMotive h k j) r) (Fixed.tm (pathBase h k r) (u₀.conv t.rev)))).conv t

def pathAt (i : Nat) (A x y : Obj X) : Obj X := fun s => ident i (A s) (x s) (y s)
def confirm (i : Nat) (A x : Obj X) : Obj X := fun s => refl i (A s) (x s)

def carry (i j : Nat) (A : Obj X) (D : Family X) (x y e t : Obj X) : Obj X :=
  fun s => transport i j (A s) (abs A (K (U j)) D s) (x s) (y s) (e s) (t s)

variable (h : Form E A i) (p : Form h.bind D j)
include h p

theorem carryAt (r : TermAt E x A) (s : TermAt E y A)
    (w : TermAt E e (pathAt i A x y)) (k : TermAt E t (fill D x)) :
    TermAt E (carry i j A D x y e t) (fill D y) :=
  (move h (chooseType h p) r s w (k.conv (letType h p r).rev)).conv (letType h p s)

theorem carryRefl (r : TermAt E x A) (k : TermAt E t (fill D x)) :
    EqAt E (carry i j A D x x (confirm i A x) t) t (fill D x) :=
  (reflexiveMove h r (chooseType h p) (k.conv (letType h p r).rev)).conv (letType h p r)

theorem carryLeft (r : EqAt E x y A)
    (w : EqAt E e (confirm i A y) (pathAt i A x y)) (k : TermAt E t (fill D x)) :
    EqAt E (carry i j A D x y e t) t (fill D y) := by
  let b := idForm (h.wk h.drop) h.var (r.second.pull h.drop)
  let f := p.wk b.drop
  let q := (Link.unit (GeneralIIR.Tight.Section.Arrow.refl E)).extend h r.first r.second r
  let m := q.extend b w.first (reflexive h r.second) w
  let t' := k.conv (sameFill h p r.first r.second r)
  let z := m.extend f k t' k.same
  let u := b.drop.comp f.drop
  let v := h.drop.comp u
  let a := carryAt (h.wk v) (p.wk (v.pair h)) (h.var.pull u) (r.second.pull v)
    (b.var.pull f.drop) f.var
  let d : Form E (fill D y) j := specialize h p r.second
  exact (z.terms (d.wk v) a).thenEq (carryRefl h p r.second t')

end

end Annotated.Layered.Tall

namespace Annotated.Layered.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

section
/-! Calculation of all finite values from the open recursion equations. -/
theorem courseOf (z : SetLogic.PR k) (s : SetLogic.PR (k+2)) {ρ : Vector X k} (v : Defined E ρ) :
    Course E 0 (number X) (programAt z ρ) (compute k s ρ) := by
  apply recursion (program z ρ v)
  intro Y F m n h e i j
  let b : Defined F (ρ ∘ m) := fun i => (v i).pull e
  exact program s _ (prepend i (prepend j b))

theorem calculate (q : SetLogic.PR k) (ρ : Vector X k) (a : Fin k → Nat)
    (h : Defined E ρ) (d : Matches E ρ a) :
    EqAt E (programAt q ρ) (K (numeral (SetLogic.PR.eval q a))) (K ℕᵢ) := by
  induction q with
  | null => exact (start E).same
  | next => exact sameNext (h 0) (typed E (a 0)) (d 0)
  | var i => exact d i
  | comp f g ih jh =>
    exact ih (fun x i => interpret (g i) (ρ x)) (fun i => SetLogic.PR.eval (g i) a)
      (fun i => program (g i) ρ h) (fun i => jh i ρ a h d)
  | @prec k z s ih jh =>
    let xs : Vector X k := fun x i => ρ x i.succ
    let ys := fun i : Fin k => a i.succ
    let v : Defined E xs := fun i => h i.succ
    let w : Matches E xs ys := fun i => d i.succ
    let c := courseOf z s v
    let F := fun i => SetLogic.PR.eval (.prec z s) (SetLogic.cons i ys)
    have r (i : Nat) : EqAt E (applied 0 (number X) (runNat 0 (number X) (programAt z xs) (compute k s xs))
        (K (numeral i))) (K (numeral (F i))) (K ℕᵢ) := by
      induction i with
      | zero => exact c.beginEq.thenEq (ih xs ys v w)
      | succ i g =>
        let m := typed E i
        let n := c.apply m
        let input := prepend m (prepend n v)
        let u := extend m.same (extend g w)
        exact (c.endEq m).thenEq (jh _ _ input u)
    exact (c.congruent (h 0) (typed E (a 0)) (d 0)).thenEq (r (a 0))

end

section
/-! Every original PR output has a proof in the labelled calculus. -/
abbrev single := GeneralIIR.Tight.Section.point table

theorem represented (q : SetLogic.PR k) (a : Fin k → Nat) :
    GeneralIIR.Tight.Section.Check table (.term [] (run (interpret q (numeral ∘ a))) (run (numeral (SetLogic.PR.eval q a)))
      (run ℕᵢ)) := by
  let u : Vector Unit k := fun _ => numeral ∘ a
  have h : Defined single u := fun i => typed single (a i)
  have e : Matches single u a := fun i => (h i).same
  exact (calculate q u a h e).path (x := ()) ⟨.empty⟩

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

end

section
/-! Computing the original subtraction and zero-test programs. -/
open SetLogic (PR)

def predecessorCode : PR 1 := .prec .null (.var 0)
def minusCode : PR 2 := .prec (.var 0) (.comp predecessorCode (fun _ => .var 1))
def testCode : PR 1 := .prec (.comp .next fun _ => .null) .null
def lessCode : PR 2 := .comp testCode (fun _ => minusCode)

def predecessor (n : Obj X) : Obj X := fun x => interpret predecessorCode (fun _ => n x)
def minus (m n : Obj X) : Obj X := fun x => interpret minusCode (SetLogic.PR.args (m x) (n x))
def check (n : Obj X) : Obj X := fun x => interpret testCode (fun _ => n x)
def positive (n : Obj X) : Obj X := equalN (check n) (K Counting.zero)

omit [WithComputation] in
theorem void (E : Base X) : Defined E (fun _ => (Fin.elim0 : Fin 0 → Term)) :=
  fun i => Fin.elim0 i

theorem predAt (t : Num E n) : Num E (predecessor n) :=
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

end

end Annotated.Layered.Script.Arithmetic

namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {F : Base Y}
  {i j l : Nat} {A B C P x y z e v u t a b s f g : Obj X}

section
open Annotated.Counting
variable {n c : Obj X}

def pick (n c : Obj X) := toggle 0 (K ℕᵢ) (K Counting.zero) (succ (predecessor n)) c
def restored (n : Obj X) := pick n (checkZero n)

theorem pickAt (t : Num E n) (w : Bit E c) : Num E (pick n c) :=
  branchAt (nat E) (start E) (increment (predAt t)) w

theorem recoverLeft (t : Num E n) :
    EqAt E (pick n (K yes)) (K Counting.zero) (K ℕᵢ) :=
  branchLeft (nat E) (start E) (increment (predAt t))

theorem recoverRight (t : Num E n) :
    EqAt E (pick n (K no)) (succ (predecessor n)) (K ℕᵢ) :=
  branchRight (nat E) (start E) (increment (predAt t))

theorem restoreZero (E : Base X) :
    EqAt E (restored (K Counting.zero)) (K Counting.zero) (K ℕᵢ) :=
  (branchSame (nat E) (start E) (increment (predAt (start E))) (testZero E)).thenEq
    (recoverLeft (start E))

theorem restoreNext (t : Num E n) :
    EqAt E (restored (succ n)) (succ n) (K ℕᵢ) := by
  let h := nat E
  let x := (branchSame h (start E) (increment (predAt (increment t))) (testNext t)).thenEq
    (recoverRight (increment t))
  exact x.thenEq (sameBody h (nat h.bind) (increment h.var)
    (predAt (increment t)) t (nextPred t))

def regain : Family X := equalN (restored Prod.snd) Prod.snd
def initial : Obj X := K (refl 0 ℕᵢ Counting.zero)
def nextPath : Success X := fun _ n _ => refl 0 ℕᵢ (Counting.next n)
def reply (n : Obj X) := applied 0 regain (runNat 0 regain initial nextPath) n

theorem returnPath (E : Base X) : Course E 0 regain initial nextPath := by
  let d := nat E
  refine ⟨idForm (nat _) (pickAt d.var (testAt d.var)) d.var,?_,?_⟩
  · let t := start E
    let p := restoreZero E
    exact (reflexive d t).conv (pathTypeEq p.first t t t p t.same).rev
  · intro Y F m n v _ t _
    let u := increment t
    let p := restoreNext t
    exact (reflexive (nat F) u).conv (pathTypeEq p.first u u u p u.same).rev

theorem replyAt (t : Num E n) : TermAt E (reply n) (equalN (restored n) n) :=
  (returnPath E).apply t
theorem replyZero (E : Base X) :
    EqAt E (reply (K Counting.zero)) initial (fill regain (K Counting.zero)) :=
  (returnPath E).beginEq
theorem replyNext (t : Num E n) :
    EqAt E (reply (succ n)) (confirm 0 (K ℕᵢ) (succ n)) (fill regain (succ n)) :=
  (returnPath E).endEq t

end

section
variable [Fits j] {D : Family X} {a' b' : Obj X}

def pigeon (j : Nat) (D : Family X) (a b x : Obj X) : Obj X :=
  fun y => choose j (abs (K bool) (K (U j)) D y) (a y) (b y) (x y)

variable (p : Form (bit E).bind D j) (z₀ : TermAt E a (fill D (K yes)))
  (z₁ : TermAt E b (fill D (K no)))
include p z₀ z₁

theorem pigeonAt (v : Bit E x) :
    TermAt E (pigeon j D a b x) (fill D x) := by
  let r := bit E
  exact (byBit (chooseType r p) (z₀.conv (letType r p (trueBit E)).rev)
    (z₁.conv (letType r p (falseBit E)).rev) v).conv (letType r p v)

theorem pigeonLeft : EqAt E (pigeon j D a b (K yes)) a (fill D (K yes)) := by
  let r := bit E
  exact (bitBeta (chooseType r p) (z₀.conv (letType r p (trueBit E)).rev)
    (z₁.conv (letType r p (falseBit E)).rev) true).conv (letType r p (trueBit E))

theorem pigeonRight : EqAt E (pigeon j D a b (K no)) b (fill D (K no)) := by
  let r := bit E
  exact (bitBeta (chooseType r p) (z₀.conv (letType r p (trueBit E)).rev)
    (z₁.conv (letType r p (falseBit E)).rev) false).conv (letType r p (falseBit E))

theorem pigeonEq (v : EqAt E x y (K bool)) :
    EqAt E (pigeon j D a b x) (pigeon j D a b y) (fill D x) := by
  let r := bit E
  let w := pigeonAt (p.wk (r.drop.pair r)) (z₀.pull r.drop) (z₁.pull r.drop) r.var
  exact sameBody r p w v.first v.second v

theorem pickLeft (v : EqAt E x (K yes) (K bool)) :
    EqAt E (pigeon j D a b x) a (fill D x) :=
  (pigeonEq p z₀ z₁ v).thenEq ((pigeonLeft p z₀ z₁).conv (sameFill (bit E) p v.first v.second v).rev)

theorem pickRight (v : EqAt E x (K no) (K bool)) :
    EqAt E (pigeon j D a b x) b (fill D x) :=
  (pigeonEq p z₀ z₁ v).thenEq ((pigeonRight p z₀ z₁).conv (sameFill (bit E) p v.first v.second v).rev)

end

end Annotated.Layered.Tall

/-! Induction on a shrinking relation is expressed inside the labelled calculus. -/
namespace Annotated.Layered.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}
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

theorem offsetType (p : Over E D l) : Over E (offset D) l :=
  atNumber (reindex p (nat E).drop) (increment (nat E).var)

theorem premiseType (q : SetLogic.PR 2) (p : Over E D 0) (i : Num E n) :
    Over E (premise q n D) 0 :=
  funSpace (relates q (nat E).var (i.pull (nat E).drop)) p

theorem initialType (q : SetLogic.PR 2) (p : Over E D 0) (i : Num E n) :
    Form E (initial q n D) 0 := makePi (nat E) (premiseType q p i)

theorem examine (p : Over E D 0) (i : Num E n) (r : Have E (initial q n D))
    (y : Num E m) (e : Have E (holds q m n)) : Have E (fill D m) :=
  (Have.atArg r (nat E) (premiseType q p i) y).use (relates q y i) (atNumber p y) e

theorem nothing (h : Shrinks q) (p : Over E D 0) :
    Have E (initial q (K Counting.zero) D) := by
  let a := nat E
  let b := relates q a.var (start _)
  exact abstractArg a (premiseType q p (start _))
    (imply b p (h.bottom (a.var.pull b.drop) (p.wk b.drop) (given b.var)))

theorem raise (h : Shrinks q) (p : Over E D 0) (i : Num E n)
    (z : Have E (fill D (K Counting.zero))) (v : Have E (initial q n (offset D))) :
    Have E (initial q (succ n) D) := by
  let a := nat E
  let u := premiseType q p (increment i)
  apply abstractArg a u
  let A := a.bind
  let e := a.drop
  let w := reindex u e
  apply splitNumber w _ _ a.var
  · let k := relates q (start A) ((increment i).pull e)
    exact imply k ((atNumber p (start E)).wk e) (z.pull (e.comp k.drop))
  · let y := (nat A).var
    let j := e.comp (nat A).drop
    let x := i.pull j
    let k := relates q (increment y) (increment x)
    let r := j.comp k.drop
    let c := h.contract (y.pull k.drop) (i.pull r) (given k.var)
    exact imply k (atNumber (reindex p j) (increment y))
      (examine (reindex (offsetType p) r) (i.pull r) (v.pull r) (y.pull k.drop) c)

end Annotated.Layered.Script.Arithmetic
