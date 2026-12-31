module

public import IIR.ReflectionTruth.Preservation

@[expose] public section

set_option autoImplicit false

/-! Each coordinate projection has a judgemental computation proof. Open arguments
need not first reduce to numerals. -/
namespace Annotated.Layered.NamesModel
open Write _root_.Annotated.Layered.Script
open _root_.Annotated.Layered.Script.Arithmetic hiding K
variable [Book] [WithData] {X : Type} {E : Base X} {j l : Nat} {x : Obj X}
open Counting (ℕᵢ)
variable {xs : Arithmetic.Vector X j}

theorem rowBeta (s : Defined E xs) (i : Fin j) :
    EqAt E (fun u => row j (packet xs) u i) (fun u => xs u i) (K ℕᵢ) := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    let n := nat E
    let d := domainAt E j
    let ys : Arithmetic.Vector X j := fun u i => xs u i.succ
    have b : Defined E ys := fun i => s i.succ
    cases i using Fin.cases with
    | zero =>
      let p := s 0
      exact Script.firstBeta n (constant n d) p ((packetAt b).conv (constBeta n p d).rev)
    | succ i =>
      let e := Script.secondBeta n (constant n d) (s 0)
        ((packetAt b).conv (constBeta n (s 0) d).rev)
      have c : EqAt E (tail j (packet xs)) (packet ys) (K (domain j)) :=
        e.conv (constBeta n (s 0) d)
      let f := rowAt (j := j) d.var i
      exact (under d n f (uncons (packetAt s)) (packetAt b) c).thenEq (ih b i)

end Annotated.Layered.NamesModel

namespace Annotated.Layered.Script.Arithmetic
open Write Counting

section
/-! Induction under predecessor and the shift of truncated difference. -/
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

theorem predCong (t : Num E n) (u : Num E m) (e : EqAt E n m (K ℕᵢ)) :
    EqAt E (predecessor n) (predecessor m) (K ℕᵢ) :=
  sameBody (nat E) (nat _) (predAt (nat E).var) t u e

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
  let j := pathTypeEq f (predAt p) g (predAt r) e d
  let u := congruence (predAt (nat a.bind).var) (p.pull a.drop) (r.pull a.drop) (given a.var)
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

end

section
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

section
/-! Order-theoretic progress under the shift on the actual numerals. -/
def conditionAt (q : SetLogic.PR 2) (D : Family X) : Family X :=
  fun a => initial q Prod.snd (rebase D Prod.fst) a ⟶ D a
def progressive (q : SetLogic.PR 2) (D : Family X) := prod (K ℕᵢ) (conditionAt q D)

variable {q : SetLogic.PR 2} {D L : Family X}

theorem condType (q : SetLogic.PR 2) (p : Over E D 0) : Over E (conditionAt q D) 0 := by
  let a := nat E
  exact funSpace (initialType q (reindex p a.drop) a.var) p

theorem progType (q : SetLogic.PR 2) (p : Over E D 0) : Form E (progressive q D) 0 :=
  makePi (nat E) (condType q p)

theorem closeAt (p : Over E D 0) (v : Have E (progressive q D))
    (t : Num E n) (r : Have E (initial q n D)) : Have E (fill D n) :=
  (Have.atArg v (nat E) (condType q p) t).use (initialType q p t) (atNumber p t) r

theorem byStep (q : SetLogic.PR 2) (p : Over E D 0)
    (g : ∀ {Y : Type} {F : Base Y} {m : Y → X} {n}, Arrow F E m →
      Num F n → Have F (initial q n (rebase D m)) → Have F (fill (rebase D m) n)) :
    Have E (progressive q D) := by
  let a := nat E
  let b := initialType q (reindex p a.drop) a.var
  exact abstractArg a (condType q p) (imply b p
    (g (a.drop.comp b.drop) (a.var.pull b.drop) (given b.var)))

theorem offsetStep (h : Shrinks q) (p : Over E D 0) (v : Have E (progressive q D)) :
    Have E (progressive q (offset D)) := by
  let z := closeAt p v (start E) (nothing h p)
  apply byStep q (offsetType p)
  intro Y F m n e i r
  let w := reindex p e
  exact closeAt (D := rebase D m) (n := succ n) w (v.pull e) (increment i) (raise h w i (z.pull e) r)

theorem initialEq (q : SetLogic.PR 2) (t : Num E n) (w : Same (nat E).bind D L 0) :
    Same E (initial q n D) (initial q n L) 0 := by
  let a := nat E
  let r := relates q a.var (t.pull a.drop)
  exact piEq a a.same (funEq r r.same w)

theorem progEq (q : SetLogic.PR 2) (p : Over E D 0) (w : Same (nat E).bind D L 0) :
    Same E (progressive q D) (progressive q L) 0 := by
  let a := nat E
  let r := initialType q (reindex p a.drop) a.var
  let f := initialEq q a.var (w.pull (a.drop.pair a))
  exact piEq a a.same (funEq r f w)

end

/-! Instantiating a progressive family at the actual predecessors of each node. -/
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

theorem stepType (q : SetLogic.PR 2) (p : Over E D l) : Form E (progressive q D) l :=
  (makePi (nat E) (clause q p)).level (Nat.zero_max _)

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
    EqAt E (call (Below q n) (K ℕᵢ) (predIndex q n) (position q n m a)) m (K ℕᵢ) := by
  let b := below q t
  let k := beta b (nat _) (lower q (t.pull b.drop) b.var) (entry t u e)
  let v := letType (nat E) (relates q (nat E).var (t.pull (nat E).drop)) u
  exact k.thenEq (firstBeta (nat E) (link q t) u (e.conv v.rev))

end Transfinite

section
/-! The motive for accessibility only reads the index. Its label also mentions the proof type. -/
theorem familyOfProofs (E : Base X) (q : SetLogic.PR 2) :
    Form (nat E).bind (Reached q Prod.snd) 0 := member q (nat E).var

namespace Transfinite
variable [Deep l]
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def motive (q : SetLogic.PR 2) (l : Nat) (D : Family X) : Obj X :=
  fun x => lam ℕᵢ (fun n => atPoint q n ⟶ U l) fun n =>
    fn (atPoint q n) (U l) fun _ => D (x,n)
def statement (q : SetLogic.PR 2) (D : Family X) (n : Obj X) : Obj X :=
  fun x => Reached q n x ⟶ fill D n x

def premiseAt (q : SetLogic.PR 2) (l : Nat) (D : Family X) (S n f : Obj X) :=
  IHAt acc.r l (K acc.I) (K acc.O) (K (acc.family (tree q))) (K (acc.out (tree q)))
    (motive q l D) S n f

abbrev partialMotive (q : SetLogic.PR 2) (l : Nat) : Family X :=
  fun x => Reached q Prod.snd x ⟶ U l

theorem propertyType (q : SetLogic.PR 2) (E : Base X) (l : Nat) [Fits l] :
    Form (nat E).bind (partialMotive q l) (l+1) := by
  exact (funSpace (familyOfProofs E q) (univ _ l)).level (Nat.zero_max _)

theorem motivation (q : SetLogic.PR 2) (p : Over E D l) :
    Induction E acc.r (K acc.I) (K acc.O) (K (tree q)) (motive q l D) l :=
  (access E).byMotive (accessible q E)
    (lambda (nat E) (propertyType q E l) (constant (familyOfProofs E q) p))

theorem betaAt (p : Over E D l) (t : Num E n) (u : TermAt E a (Reached q n)) :
    Same E (claim acc.r l (K acc.I) (K acc.O) (K (acc.family (tree q))) (motive q l D) n a) (fill D n) l := by
  let j := beta (nat E) (propertyType q E l) (constant (familyOfProofs E q) p) t
  let h := member q t
  exact (arrowEq h (univ E l) j u u.same).thenEq (constBeta h u (atNumber p t))

theorem premisesType (p : Over E D l) (t : Num E n) (s : Signature E S)
    (u : TermAt E f (Cargo q n S)) :
    Form E (premiseAt q l D S n f) l :=
  ((motivation q p).ihForm s t u).level (Nat.zero_max _)

theorem replaceNode (p : Over E D l) (t : Num E n) (s : Signature E S)
    (s' : Signature E R) (e : EqAt E S R (K acc.sig)) (u : TermAt E f (Cargo q n S)) :
    Same E (premiseAt q l D S n f) (premiseAt q l D R n f) l := by
  let a := (access E).sig
  let r := inside q (t.pull a.drop) a.var
  let w := a.drop.comp r.drop
  let d := premisesType (reindex p w) (t.pull w) (a.var.pull r.drop) r.var
  exact together a r s s' e u (u.conv (switch q t s s' e)) u.same d

end Transfinite

end

namespace Transfinite
variable [Deep l]
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

section
/-! Reading a hypothesis at any supplied predecessor and its proof of the edge. -/
def requirements (q : SetLogic.PR 2) (l : Nat) (D : Family X) (n f : Obj X) : Obj X :=
  premises acc.r l (K acc.I) (K acc.O) (K (acc.family (tree q))) (motive q l D) (Below q n) (predIndex q n) f

theorem atIndex (t : Num E n) (i : TermAt E a (Below q n)) :
    Num E (call (Below q n) (K ℕᵢ) (predIndex q n) a) :=
  use (below q t) (nat E) (index q t) i

theorem atPosition (t : Num E n) (u : TermAt E f (address q n))
    (i : TermAt E a (Below q n)) :
    TermAt E (fun x => acc.child (acc.family (tree q)) (Below q n x) (predIndex q n x) (f x) (a x)) (Reached q (call (Below q n) (K ℕᵢ) (predIndex q n) a)) :=
  (reader q E).child (below q t) (index q t) u i

theorem previous (p : Over E D l) (t : Num E n) (u : TermAt E f (address q n))
    (g : TermAt E h (requirements q l D n f)) (y : Num E m) (r : TermAt E a (holds q m n)) :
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
    (g : TermAt E h (requirements q l D n f)) : Have E (initial q n D) := by
  apply enough p q t
  intro Y F m y e r i z
  exact previous (reindex p r) (t.pull r) (u.pull r) (g.pull r) i z

end

section
/-! Use the index equality in the payload to transport the predecessor conclusion. -/
def segmentAt (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => Counting.node q (n x)

theorem restoreIndex (t : Num E n) (y : Num E m) (u : TermAt E f (address q m))
    (s : TermAt E b (Cargo q n (followAt q m f))) : IsEqual E m n := by
  let v := (reader q E).values (below q y) (index q y) u
  let e := unchanged (argsType q y) (access E).sig (closing y) v
  let a := switch q t (inputFor q y u) (closing y) e
  let k := (sole E 0).conv (constBeta (nat E) y (one _ 0)).rev
  let h := s.conv (a.thenEq ((reader q E).endEq y k t))
  exact given (project (idForm (nat E) y t) (one E 0) h)

theorem fromSegment (p : Over E D l) (r : Have E (progressive q D)) (t : Num E n)
    (y : Num E m) (s : TermAt E b (Cargo q n (segmentAt q m)))
    (a : Have E (premiseAt q l D (segmentAt q m) n b)) : Have E (fill D n) := by
  let k := motivation q p
  let z := below q y
  let i := index q y
  let g := endBranch q y
  let c := k.recParts z t i g s
  let h := k.eachBranch z i c.1
  let os := k.values z i c.1
  let w := use (argsType q y) (access E).sig g os
  let v := k.ihForm w t c.2
  obtain ⟨_,b₀⟩ := a
  let u := b₀.conv (k.ihRec t z i g s)
  let b₁ := project h v u
  let a₁ := previousAll p y c.1 b₁
  exact along p y t (restoreIndex t y c.1 c.2) (pay p r y a₁)

theorem fromEntry (p : Over E D l) (r : Have E (progressive q D)) (t : Num E n)
    (s : TermAt E b (Cargo q n (K (tree q))))
    (a : Have E (premiseAt q l D (K (tree q)) n b)) : Have E (fill D n) := by
  let k := motivation q p
  let f := nodes q E
  let c := k.argParts (nat E) t f s
  let e := k.ihArg t (nat E) f s
  let y := c.1
  let v := use (nat E) (access E).sig f y
  let w := segment q y
  let u := beta (nat E) ((access E).sig.wk (nat E).drop) (segment q (nat E).var) y
  let z := replaceNode p t v w u c.2
  let b₀ := c.2.conv (switch q t v w u)
  exact fromSegment p r t y b₀ (a.convert (e.thenEq z))

end

section
/-! An open indexed elimination method obtained from the progressive family itself. -/
def basis (q : SetLogic.PR 2) (l : Nat) (D : Family X) :=
  provesStep acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive q l D)
def givenNode (q : SetLogic.PR 2) (l : Nat) (D : Family X) (n f : Obj X) :=
  support acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive q l D) n f
def localCase (q : SetLogic.PR 2) (l : Nat) (D : Family X) (n : Obj X) :=
  inductiveCase acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive q l D) n

variable (p : Over E D l) (r : Have E (progressive q D))
include p r

theorem oneNode (t : Num E n) (s : TermAt E b (Cargo q n (K (tree q)))) :
    Have E (givenNode q l D n b) := by
  let a := premisesType p t (accessible q E) s
  let k := motivation q p
  let h := k.intro k.signature t s
  let u := fromEntry (reindex p a.drop) (r.pull a.drop) (t.pull a.drop)
    (s.pull a.drop) (given a.var)
  exact imply a (k.test t h) (u.convert ((betaAt p t h).pull a.drop).rev)

theorem underIndex (t : Num E n) : Have E (localCase q l D n) := by
  let k := motivation q p
  let a := k.input k.signature t
  let i := t.pull a.drop
  let e := oneNode (q := q) (reindex p a.drop) (r.pull a.drop) i a.var
  let u := abstractArg a ((k.pull a.drop).methodType i a.var) e
  exact u

theorem method : Have E (basis q l D) := by
  let a := nat E
  let k := motivation q p
  let e := underIndex (q := q) (reindex p a.drop) (r.pull a.drop) a.var
  let u := abstractArg a ((k.pull a.drop).caseType a.var) e
  exact u

theorem onProof (t : Num E n) (w : Have E (Reached q n)) : Have E (fill D n) := by
  obtain ⟨_,h⟩ := method p r
  obtain ⟨_,a⟩ := w
  let k := motivation q p
  exact given ((k.get (k.eliminate h) t a).conv (betaAt p t a))

end

end Transfinite

end

end Annotated.Layered.Script.Arithmetic
