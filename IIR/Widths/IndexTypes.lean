module

public import IIR.Widths.EmptyType

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {F : Base Y}
  {i j l : Nat} {A B C P x y z e v u t a b s f g : Obj X}
open Annotated.Counting

section
variable {D S : Family X} {n : Obj X}

def fibreAt (D : Family X) (n : Obj X) : Family X :=
  fun p => D (p.1,pick (n ∘ Prod.fst) Prod.snd p)

def chooseAt (j : Nat) (D : Family X) (a : Obj X) (S : Family X) (n : Obj X) :=
  pigeon j (fibreAt D n) a (fill S (predecessor n)) (checkZero n)

def split (j : Nat) (D : Family X) (a : Obj X) (S : Family X) (n : Obj X) :=
  carry 0 j (K ℕᵢ) D (restored n) n (reply n) (chooseAt j D a S n)

theorem optionAt (p : Over E D j) (t : Num E n) :
    Form (bit E).bind (fibreAt D n) j :=
  atNumber (reindex p (bit E).drop) (pickAt (t.pull (bit E).drop) (bit E).var)

variable (p : Over E D j) (z₀ : TermAt E a (fill D (K Counting.zero)))
  (z₁ : TermAt (nat E).bind S (offset D))

include p z₀ in
theorem isFirst (t : Num E n) : TermAt E a (fill (fibreAt D n) (K yes)) :=
  z₀.conv (sameFill (nat E) p (recoverLeft t).first (start E) (recoverLeft t)).rev

include p z₁ in
theorem isSecond (t : Num E n) : TermAt E (fill S (predecessor n)) (fill (fibreAt D n) (K no)) :=
  (specialize (nat E) z₁ (predAt t)).conv
    (sameFill (nat E) p (recoverRight t).first (increment (predAt t)) (recoverRight t)).rev

variable [Fits j]
include p z₀ z₁

theorem chosen (t : Num E n) :
    TermAt E (chooseAt j D a S n) (fill D (restored n)) :=
  pigeonAt (optionAt p t) (isFirst p z₀ t) (isSecond p z₁ t) (testAt t)

theorem splitAt (t : Num E n) : TermAt E (split j D a S n) (fill D n) :=
  carryAt (nat E) p (pickAt t (testAt t)) t (replyAt t) (chosen p z₀ z₁ t)

theorem splitZero :
    EqAt E (split j D a S (K Counting.zero)) a (fill D (K Counting.zero)) := by
  let t := start E
  let k := carryLeft (nat E) p (restoreZero E) (replyZero E) (chosen p z₀ z₁ t)
  let e := pickLeft (optionAt p t) (isFirst p z₀ t) (isSecond p z₁ t) (testZero E)
  exact k.thenEq (e.conv (sameFill (nat E) p (restoreZero E).first t (restoreZero E)))

theorem splitNext (t : Num E n) :
    EqAt E (split j D a S (succ n)) (fill S n) (fill D (succ n)) := by
  let u := increment t
  let k := carryLeft (nat E) p (restoreNext t) (replyNext t) (chosen p z₀ z₁ u)
  let e := pickRight (optionAt p u) (isFirst p z₀ u) (isSecond p z₁ u) (testNext t)
  let w := sameFill (nat E) p (restoreNext t).first u (restoreNext t)
  let c := e.conv w
  let f := sameBody (nat E) (offsetType p) z₁ (predAt u) t (nextPred t)
  let b := sameFill (nat E) (offsetType p) (predAt u) t (nextPred t)
  exact (k.thenEq c).thenEq (f.conv b)

end

section
variable {n m : Obj X}

-- Distinguish the three cases k < 0, 0 < n+1, k+1 < n+1 by raw computation.
def smallerFn (r : Term) :=
  fn ℕᵢ bool fun k => choose 0 (fn bool (U 0) fun _ => bool) yes
    (val ℕᵢ bool r (predecessor (K k) ())) (checkZero (K k) ())

def smallBase : Obj X := K (fn ℕᵢ bool fun _ => no)
def smallStep : Success X := fun _ _ r => smallerFn r
def tests (n : Obj X) : Obj X :=
  applied 0 (K (ℕᵢ ⟶ bool)) (runNat 0 (K (ℕᵢ ⟶ bool)) smallBase smallStep) n
def testBefore (m n : Obj X) := call (K ℕᵢ) (K bool) (tests n) m
def takeTest (r m : Obj X) :=
  toggle 0 (K bool) (K yes) (call (K ℕᵢ) (K bool) r (predecessor m)) (checkZero m)
def Earlier (m n : Obj X) := pathAt 0 (K bool) (K yes) (testBefore m n)

theorem chooseSmall (k : TermAt E t (K (ℕᵢ ⟶ bool))) (r : Num E m) : Bit E (takeTest t m) :=
  branchAt (bit E) (trueBit E) (use (nat E) (bit E) k (predAt r)) (testAt r)

theorem computeSmall (E : Base X) : Course E 0 (K (ℕᵢ ⟶ bool)) smallBase smallStep := by
  refine ⟨funSpace (nat _) (bit _),keep (nat E) (bit E) (falseBit E),?_⟩
  intro Y F m t f _ _ k
  let a := nat F
  exact funLam a (bit F) (chooseSmall (k.pull a.drop) a.var)

theorem readTests (r : Num E n) : TermAt E (tests n) (K (ℕᵢ ⟶ bool)) :=
  (computeSmall E).apply r

theorem orderAt (h : Num E m) (r : Num E n) : Bit E (testBefore m n) :=
  use (nat E) (bit E) (readTests r) h

theorem bottomEq (h : Num E m) :
    EqAt E (testBefore m (K Counting.zero)) (K no) (K bool) :=
  (arrowEq (nat E) (bit E) (computeSmall E).beginEq h h.same).thenEq
    (unchanged (nat E) (bit E) (falseBit E) h)

theorem nextEq (h : Num E m) (r : Num E n) :
    EqAt E (testBefore m (succ n)) (takeTest (tests n) m) (K bool) := by
  let a := nat E
  let f := chooseSmall ((readTests r).pull a.drop) a.var
  exact (arrowEq a (bit E) ((computeSmall E).endEq r) h h.same).thenEq
    (beta a (bit a.bind) f h)

theorem firstEq (r : Num E n) :
    EqAt E (testBefore (K Counting.zero) (succ n)) (K yes) (K bool) := by
  let b := bit E
  let f := use (nat E) b (readTests r) (predAt (start E))
  exact ((nextEq (start E) r).thenEq (branchSame b (trueBit E) f (testZero E))).thenEq
    (branchLeft b (trueBit E) f)

theorem bothEq (h : Num E m) (r : Num E n) :
    EqAt E (testBefore (succ m) (succ n)) (testBefore m n) (K bool) := by
  let b := bit E
  let f := use (nat E) b (readTests r) (predAt (increment h))
  let k := (nextEq (increment h) r).thenEq (branchSame b (trueBit E) f (testNext h))
  exact (k.thenEq (branchRight b (trueBit E) f)).thenEq
    (arrowEq (nat E) b (readTests r).same (predAt (increment h)) (nextPred h))

end

section
variable {m n : Obj X}

theorem pathLast [Fits i] (p : Form E A i) (z : TermAt E x A) (d : EqAt E y v A) :
    Same E (pathAt i A x y) (pathAt i A x v) i :=
  sameFill p (idForm (p.wk p.drop) (z.pull p.drop) p.var) d.first d.second d

theorem earlier (s : Num E m) (r : Num E n) : Form E (Earlier m n) 0 :=
  idForm (bit E) (trueBit E) (orderAt s r)

theorem noneAt (s : Num E m) : Same E (Earlier m (K Counting.zero)) (K falsehood) 0 :=
  pathLast (bit E) (trueBit E) (bottomEq s)

theorem firstAt (r : Num E n) :
    TermAt E (K (refl 0 bool yes)) (Earlier (K Counting.zero) (succ n)) :=
  (reflexive (bit E) (trueBit E)).conv (pathLast (bit E) (trueBit E) (firstEq r)).rev

theorem belowAt (s : Num E m) (r : Num E n) :
    Same E (Earlier (succ m) (succ n)) (Earlier m n) 0 :=
  pathLast (bit E) (trueBit E) (bothEq s r)

end

end Annotated.Layered.Tall

namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

section
/-! A dependent operation on families. -/
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}
variable [Layered.Fits i]

abbrev hold (t : Term) : Obj X := fun _ => t
abbrev line (a b : Obj X) : Obj X := fun z => a z ⟶ b z
def family (i : Nat) (A : Obj X) := line A (hold (U i))

theorem famTy (h : Form E A i) : Form E (family i A) (i+1) :=
  (funSpace h (univ E i)).level (Nat.max_eq_right (Nat.le_succ _))

def opDomain (i : Nat) (f A B : Term) :=
  fibre (A ⟶ U i) i (app (U i) (fun T => (T ⟶ U i) ⟶ U i) f A) B

def firstType (i : Nat) : Obj X :=
  hold (pi (U i) fun A => (A ⟶ U i) ⟶ U i)
def secondType (i : Nat) (f : Obj X) : Obj X :=
  fun q => pi (U i) fun A => pi (A ⟶ U i) fun B => opDomain i (f q) A B ⟶ U i

structure Operator (E : Base X) (i : Nat) (f g : Obj X) : Prop where
  dom : TermAt E f (firstType i)
  fibers : TermAt E g (secondType i f)

abbrev app₂ (i : Nat) (f A B : Obj X) : Obj X := fun q => opDomain i (f q) (A q) (B q)

def opPart (i : Nat) (f A : Term) :=
  pi (A ⟶ U i) fun B => opDomain i f A B ⟶ U i

abbrev appFamily (i : Nat) (f g A B : Obj X) : Obj X := fun q =>
  app (A q ⟶ U i) (fun H => opDomain i (f q) (A q) H ⟶ U i)
    (app (U i) (opPart i (f q)) (g q) (A q)) (B q)

abbrev app₃ (i : Nat) (f g A B c : Obj X) :=
  call (app₂ i f A B) (hold (U i)) (appFamily i f g A B) c

theorem firstWell (E : Base X) (i : Nat) [Layered.Fits i] : Form E (firstType i) (i+1) := by
  let d := univ E i
  let w := famTy (show Form d.bind Prod.snd i from d.var)
  exact (makePi d (funSpace w (univ _ i))).level (by simp)

theorem domType (p : TermAt E f (firstType i)) (h : Form E A i)
    (w : TermAt E B (family i A)) : Form E (app₂ i f A B) i := by
  let d := univ E i
  let r := famTy (show Form d.bind Prod.snd i from d.var)
  exact mapType (famTy h) (applyTerm d (funSpace r (univ _ i)) p h) w

theorem partType (p : TermAt E f (firstType i)) (h : Form E A i) :
    Form E (fun q => pi (A q ⟶ U i) fun B => opDomain i (f q) (A q) B ⟶ U i) (i+1) := by
  let w := famTy h
  let k := famTy (domType (p.pull w.drop) (h.wk w.drop) w.var)
  exact (makePi w k).level (by simp)

theorem secondWell (p : TermAt E f (firstType i)) :
    Form E (secondType i f) (i+1) := by
  let d := univ E i
  exact (makePi d (partType (p.pull d.drop) d.var)).level (by simp)

omit [Layered.Fits i] in
theorem Operator.pull {m : Y → X} (p : Operator E i f g) (e : Arrow L E m) :
    Operator L i (f ∘ m) (g ∘ m) :=
  ⟨p.dom.pull e,p.fibers.pull e⟩

theorem Operator.applyFamily (p : Operator E i f g) (h : Form E A i)
    (w : TermAt E B (family i A)) :
    TermAt E (appFamily i f g A B) (family i (app₂ i f A B)) := by
  let d := univ E i
  let e := famTy h
  let r := applyTerm d (partType (p.dom.pull d.drop) d.var) p.fibers h
  exact applyTerm e (famTy (domType (p.dom.pull e.drop) (h.wk e.drop) e.var)) r w

end

section
variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

section
open IIR (Levels)

abbrev level (i : Nat) : Levels := ⟨.plain,i,i+1⟩
abbrev wire (i : Nat) : Params := ⟨level i,unit 0,U i⟩
def sig (i : Nat) : Obj X := hold (wire i).sig
def box (i : Nat) (S : Obj X) : Obj X := fun z => (wire i).family (S z)
def output (i : Nat) (S : Obj X) : Obj X := fun z => (wire i).out (S z)
def endSig (i : Nat) (s : Obj X) : Obj X :=
  fun z => (wire i).stop (star 0) (s z)

abbrev Sig (E : Base X) (i : Nat) (S : Obj X) := TermAt E S (sig i)
abbrev Marked (E : Base X) (i : Nat) (W D : Obj X) :=
  Decoder E (level i) (hold (unit 0)) (hold (U i)) W D

omit [WithData] in
theorem core (E : Base X) (i : Nat) [Layered.Fits i] :
    Scheme E (level i) (hold (unit 0)) (hold (U i)) :=
  Scheme.basic i (univ E i)

variable [Deep i]
theorem typed (E : Base X) (i : Nat) [Deep i] : Form E (sig i) (i+1) :=
  (core E i).sig.level (Nat.max_self _)

theorem small [Charged i] (s : Sig E i S) : Form E (box i S) i :=
  (core E i).carrier s
theorem marked [Charged i] (s : Sig E i S) : Marked E i (box i S) (output i S) :=
  (core E i).decoder s

theorem stop (h : Form E u i) : Sig E i (endSig i u) :=
  (core E i).stop (Script.sole E 0) h

def add (i : Nat) (A S : Obj X) : Obj X :=
  fun q => (wire i).arg (A q) (S q)
def ask (i : Nat) (A S : Obj X) : Obj X :=
  fun q => (wire i).recField (A q) (fn (A q) (unit 0) fun _ => star 0) (S q)

def answers (i : Nat) (W D A x : Obj X) : Obj X :=
  fun q => fn (A q) (U i) (fun v => val (W q) (U i) (D q) (val (A q) (W q) (x q) v))

omit [WithData] [Deep i] in
theorem trivialMap (h : Form E A i) : TermAt E (fun q => fn (A q) (unit 0) fun _ => star 0)
    (line A (hold (unit 0))) :=
  funLam h (one E 0) (Script.sole _ 0)

theorem argument (h : Form E A i) (s : TermAt E S (line A (sig i))) :
    Sig E i (add i A S) :=
  (core E i).arg h s

theorem recursive (h : Form E A i) (s : TermAt E S (line (family i A) (sig i))) :
    Sig E i (ask i A S) :=
  (core E i).recField h (trivialMap h) s

variable {Q : Family X}

theorem addLam (h : Form E A i) (q : Sig h.bind i Q) :
    Sig E i (add i A (funOf A (sig i) Q)) :=
  argument h (funLam h (typed E i) q)

theorem askLam (h : Form E A i) (q : Sig (famTy h).bind i Q) :
    Sig E i (ask i A (funOf (family i A) (sig i) Q)) :=
  recursive h (funLam (famTy h) (typed E i) q)

variable (p : Marked E i W D)
include p

omit [WithData] in
theorem readAll (h : Form E A i) (t₀ : TermAt E t (line A W)) :
    TermAt E (answers i W D A t) (family i A) :=
  p.values h (trivialMap h) t₀

omit [WithData] in
theorem pointOf (t₀ : TermAt E t W) : Form E (call W (hold (U i)) D t) i :=
  mapType (p.fiber (Script.sole E 0)) (p.inspect (Script.sole E 0)) t₀

end

section
def productOf (i : Nat) (A B : Obj X) : Obj X := fun q => pi (A q) fun v => fibre (A q) i (B q) v
def sumOf (i : Nat) (A B : Obj X) : Obj X := fun q => (sum i i A B q).ty
abbrev stub (i : Nat) : Params := ⟨⟨.plain,i,0⟩,unit 0,unit 0⟩
instance plainData (i : Nat) : Allowed (stub i).r := by
  constructor
  simp [Stratification.FiniteBounds.active,IIR.Levels.data]

def tips (i : Nat) : Term := (stub i).stop (star 0) (star 0)
def fork (i : Nat) (A : Term) : Term :=
  (stub i).recField A (fn A (unit 0) fun _ => star 0)
    (fn (A ⟶ unit 0) (stub i).sig fun _ => tips i)
def roots (i : Nat) (A B : Obj X) : Obj X :=
  fun q => (stub i).arg (A q) (fn (A q) (stub i).sig fun x => fork i (fibre (A q) i (B q) x))
def treeOf (i : Nat) (A B : Obj X) : Obj X := fun q => (stub i).family (roots i A B q)
abbrev PlainSig (E : Base X) (i : Nat) (S : Obj X) := TermAt E S (hold (stub i).sig)

omit [WithData] in
theorem plain (E : Base X) (i : Nat) :
    Scheme E (stub i).r (hold (unit 0)) (hold (unit 0)) :=
  Scheme.basic i (one E 0)
theorem tipType (E : Base X) (i : Nat) [Deep i] : PlainSig E i (hold (tips i)) :=
  (plain E i).stop (Script.sole E 0) (Script.sole E 0)
theorem forkType [Deep i] (h : Form E A i) : PlainSig E i (fun q => fork i (A q)) := by
  let v := plain E i
  let m := trivialMap h
  exact v.recField h m (funLam (v.results h m) v.sig (tipType _ i))

section
variable (h : Form E A i) (b₀ : TermAt E B (family i A))
include h b₀

omit [WithData] in
theorem productWell [Layered.Fits i] : Form E (productOf i A B) i :=
  (makePi h (mapType (h.wk h.drop) (b₀.pull h.drop) h.var)).level (Nat.max_self _)
omit [WithData] in
theorem sumWell [Layered.Fits i] : Form E (sumOf i A B) i :=
  (sumForm h b₀).level (Nat.max_self _)
theorem rootType [Deep i] : PlainSig E i (roots i A B) := by
  let d := mapType (h.wk h.drop) (b₀.pull h.drop) h.var
  exact (plain E i).arg h (funLam h (plain E i).sig (forkType d))
theorem treeWell [Deep i] : Form E (treeOf i A B) i :=
  (plain E i).carrier (rootType h b₀)
end

end

section
theorem actualNumber (E : Base X) : Form E (hold Counting.ℕᵢ) 0 := by
  let p := plain E 0
  let b := bit E
  let h := p.sig
  let d := tipType E 0
  let c := forkType (one E 0)
  let d' := d.conv (constBeta b (trueBit E) h).rev
  let c' := c.conv (constBeta b (falseBit E) h).rev
  let t := byBit (constant (bit b.bind) (h.wk b.drop)) (d'.pull b.drop) (c'.pull b.drop) b.var
  let s := t.conv (constBeta (bit _) b.var (h.wk b.drop))
  exact p.carrier (p.arg b (funLam b h s))

def raiseTerm (i : Nat) (A : Term) : Term :=
  match i with
  | 0 => A
  | j+1 => (Write.lift 0 (j+1) A).ty
def raise (i : Nat) (A : Obj X) : Obj X :=
  fun q => raiseTerm i (A q)

omit [WithData] in
theorem rise (i : Nat) [Layered.Fits i] (h : Form E A 0) : Form E (raise i A) i := by
  cases i with
  | zero => exact h
  | succ j => exact (timesForm h (one E (j+1))).level (Nat.zero_max _)

def numeral (i : Nat) : Obj X := raise i (hold Counting.ℕᵢ)
def void (i : Nat) : Obj X := raise i (hold (ident 0 Write.bool yes no))
def bits (i : Nat) : Obj X := raise i (hold Write.bool)

theorem numeralType (E : Base X) (i : Nat) [Layered.Fits i] : Form E (numeral i) i := rise i (actualNumber E)

end

end

section
variable [Book] {X Y : Type} {E : Base X} {F : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

inductive Body : Type → Type 1 where
  | ret {X : Type} (T t : Obj X) : Body X
  | param {X : Type} (a : Obj X) (c : Body (X × Term)) : Body X

namespace Body

def type : {X : Type} → Body X → Obj X
  | _, .ret T _ => T
  | _, .param a b => prod a b.type

def term : {X : Type} → Body X → Obj X
  | _, .ret _ t => t
  | _, .param a b => abs a b.type b.term

def Ready : {X : Type} → Body X → Base X → Prop
  | _, .ret T t, E => ∃ i, Form E T i ∧ TermAt E t T
  | _, .param a b, E => ∃ i, ∃ h : Form E a i, b.Ready h.bind

theorem give (h : Form E a i) (t : TermAt E f a) : (ret a f).Ready E := ⟨_,h,t⟩
theorem atParam {b : Body (X × Term)} (h : Form E a i) (t : b.Ready h.bind) :
    (param a b).Ready E := ⟨_,h,t⟩
theorem Ready.out {p : Body X} (s : p.Ready E) :
    ∃ i, Form E p.type i ∧ TermAt E p.term p.type := by
  induction p with
  | ret => exact s
  | param a p ih =>
    obtain ⟨_,h,b⟩ := s
    obtain ⟨_,d,w⟩ := ih b
    exact ⟨_,makePi h d,lambda h d w⟩

theorem Ready.has {p : Body X} (s : p.Ready E) : TermAt E p.term p.type := by
  obtain ⟨_,_,q⟩ := s.out
  exact q
end Body

namespace Body

def reindex : {X Y : Type} → Body Y → (X → Y) → Body X
  | _,_, .ret T t, m => .ret (T ∘ m) (t ∘ m)
  | _,_, .param a b, m => .param (a ∘ m) (b.reindex fun p => (m p.1,p.2))

omit [Book] in
theorem type_reindex (p : Body Y) (m : X → Y) : (p.reindex m).type = p.type ∘ m := by
  induction p generalizing X with
  | ret => rfl
  | param a b ih => rw [reindex,type,ih]; rfl

omit [Book] in
theorem term_reindex (p : Body Y) (m : X → Y) : (p.reindex m).term = p.term ∘ m := by
  induction p generalizing X with
  | ret => rfl
  | param a b ih => rw [reindex,term,ih,type_reindex]; rfl

theorem Ready.pull {s : X → Y} {p : Body Y} (h : p.Ready F) (a : Arrow E F s) :
    (p.reindex s).Ready E := by
  induction p generalizing X with
  | ret =>
    obtain ⟨i,q,b⟩ := h
    exact give (q.wk a) (b.pull a)
  | param b c ih =>
    obtain ⟨i,q,b⟩ := h
    exact atParam (q.wk a) (ih b (a.pair q))

def place (b : Body (X × Term)) (t : Obj X) := b.reindex fun x => (x,t x)
end Body

structure Reduces (E : Base X) (f : Obj X) (b : Body X) : Prop where
  ready : b.Ready E
  equal : EqAt E f b.term b.type

theorem Body.Ready.identity {q : Body X} (h : q.Ready E) :
    Reduces E q.term q := ⟨h,h.has.same⟩

variable {B : Body (X × Term)}
theorem Reduces.arg (h : Reduces E f (.param a B)) (t : TermAt E v a) :
    Reduces E (act a B.type f v) (B.place v) := by
  obtain ⟨_,u,d⟩ := h.ready
  obtain ⟨_,w,s⟩ := d.out
  refine ⟨d.pull (t.insert u),?_⟩
  rw [Body.place,Body.term_reindex,Body.type_reindex]
  exact (applyEq u w h.equal t t.same).thenEq (beta u w s t)

end

section
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

theorem along {m : Y → X} {w : Obj Y} (r : Arrow L E m)
    (h : Form E A i) (t₀ : TermAt L w (A ∘ m)) :
    Arrow L h.bind (fun y => (m y,w y)) := insertOver r h t₀

namespace ObjectTrees

variable {m n : Y → X} {p q : Obj Y}

structure Change (L : Base Y) (E : Base X) (m n : Y → X) : Prop where
  fst : Arrow L E m
  snd : Arrow L E n
  same : ∀ ⦃Γ r⦄, L.pt Γ r → E.link Γ (m r) Γ (n r) .id

theorem reflChange (r : Arrow L E m) : Change L E m m :=
  ⟨r,r,Link.unit r⟩

namespace Change
variable (h : Change L E m n)
include h

theorem atType (v₀ : Form E A i) :
    Same L (A ∘ m) (A ∘ n) i := by
  exact Link.types (r := h.fst) (k := h.snd) h.same v₀

theorem onValue (a₀ : Form E A i) (v₀ : TermAt E t A) :
    EqAt L (t ∘ m) (t ∘ n) (A ∘ m) := by
  exact Link.terms (r := h.fst) (k := h.snd) h.same a₀ v₀

theorem more (a₀ : Form E A i) (v₀ : TermAt L p (A ∘ m))
    (v₁ : TermAt L q (A ∘ n)) (z₀ : EqAt L p q (A ∘ m)) :
    Change L a₀.bind (fun y => (m y,p y)) (fun y => (n y,q y)) :=
  ⟨along h.fst a₀ v₀,along h.snd a₀ v₁,
   Link.extend (r := h.fst) (k := h.snd) h.same a₀ v₀ v₁ z₀⟩

end Change
end ObjectTrees

end

end Annotated.Layered.Mahlo
