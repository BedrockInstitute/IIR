module

public import IIR.Induction.Equations

@[expose] public section

set_option autoImplicit false

/-! A successor cannot represent zero internally. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def selectSort (A : Obj X) : Obj X :=
  runNat 1 (K (U 0)) A (fun _ _ _ => unit 0)

theorem distinguish (t : Form E a 0) (i : Num E n)
    (v : IsEqual E (succ n) (K Counting.zero)) : Have E a := by
  let c : Course E 1 (K (U 0)) a (fun _ _ _ => unit 0) := ⟨univ _ 0,t,fun _ _ _ => one _ 0⟩
  let b := nat E
  let p : Over E (fun x => applied 1 (K (U 0)) (selectSort a ∘ Prod.fst) Prod.snd x) 0 := (c.pull b.drop).apply b.var
  let u := given ((sole E 0).conv (c.endEq i).rev)
  exact (along p (increment i) (start E) v u).convert c.beginEq

end Annotated.Script.Arithmetic

/-! Calculation of all finite values from the open recursion equations. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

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

end Annotated.Script.Arithmetic

/-! Every original PR output has a proof in the labelled calculus. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

theorem represented (q : SetLogic.PR k) (a : Fin k → Nat) :
    GeneralIIR.Section.Check table (.term [] (run (interpret q (numeral ∘ a))) (run (numeral (SetLogic.PR.eval q a)))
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

end Annotated.Script.Arithmetic

/-! Computing the original subtraction and zero-test programs. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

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

end Annotated.Script.Arithmetic

/-! Induction under predecessor and the shift of truncated difference. -/
namespace Annotated.Script.Arithmetic
open Write Counting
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

end Annotated.Script.Arithmetic

/-! Quantification over level-zero predicates and induction on their strict initial segments. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

abbrev predicate := ℕᵢ ⟶ U 0
def decodedProp (P : Obj X) : Family X := fun y => val ℕᵢ (U 0) (P y.1) y.2
def contest (q : SetLogic.PR 2) (n : Obj X) : Family X := fun y =>
  progressive q (decodedProp Prod.snd) y ⟶
    initial q (n ∘ Prod.fst) (decodedProp Prod.snd) y
def general (q : SetLogic.PR 2) (n : Obj X) : Obj X := prod (K predicate) (contest q n)
def conjecture (q : SetLogic.PR 2) : Family X := general q Prod.snd

variable {q : SetLogic.PR 2} {D : Family X}

theorem predicateForm (E : Base X) : Form E (K predicate) 1 :=
  funSpace (nat E) (univ E 0)

theorem asProperty (w : TermAt E P (K predicate)) : Over E (decodedProp P) 0 :=
  mapType (nat (nat E).bind) (w.pull (nat E).drop) (nat E).var

theorem contestType (q : SetLogic.PR 2) (t : Num E n) :
    Form (predicateForm E).bind (contest q n) 0 := by
  let b := predicateForm E
  let d := asProperty b.var
  exact funSpace (progType q d) (initialType q d (t.pull b.drop))

theorem generalType (q : SetLogic.PR 2) (t : Num E n) :
    Form E (general q n) 1 :=
  makePi (predicateForm E) (contestType q t)

theorem quantify (q : SetLogic.PR 2) (t : Num E n)
    (g : ∀ {Y : Type} {F : Base Y} {m : Y → X} {D : Family Y}, Arrow F E m →
      Over F D 0 → Have F (progressive q D) → Have F (initial q (n ∘ m) D)) :
    Have E (general q n) := by
  let b := predicateForm E
  let d := asProperty b.var
  let h := progType q d
  exact abstractArg b (contestType q t) (imply h (initialType q d (t.pull b.drop))
    (g (b.drop.comp h.drop) (reindex d h.drop) (given h.var)))

theorem instantiate (v : Have E (general q n)) (t : Num E n)
    (p : Over E D 0) (w : Have E (progressive q D)) :
    Have E (initial q n D) := by
  let a := nat E
  let f := chooseType a p
  let b := asProperty f
  let u := Have.atArg v (predicateForm E) (contestType q t) f
  let e : Same a.bind (decodedProp (pred 0 D)) D 0 :=
    letType (nat a.bind) (reindex p a.drop) a.var
  let s := w.convert (progEq q b e).rev
  let r := Have.use u (progType q b) (initialType q b t) s
  exact r.convert (initialEq q t e)

theorem extendInduction (h : Shrinks q) (i : Num E n) (r : Have E (general q n)) :
    Have E (general q (succ n)) := by
  apply quantify q (increment i)
  intro Y F m D u p w
  let t := i.pull u
  let z := closeAt p w (start F) (nothing h p)
  let e : Have F (general q (n ∘ m)) := r.pull u
  let y := offsetStep (D := D) (E := F) h p w
  let v := instantiate (D := offset D) e t (offsetType p) y
  exact raise h p t z v

theorem shorter (h : Shrinks q) (i : Num E n) : Have E (general q n) := by
  let d : Over E (conjecture q) 1 := generalType q (nat E).var
  have b : Have E (general q (K Counting.zero)) := by
    apply quantify q (start E)
    intro Y F m D e p w
    exact nothing h p
  let t := (nat E).var.pull d.drop
  let v : Have d.bind (general q (Prod.snd ∘ Prod.fst)) := given d.var
  let g := extendInduction h t v
  exact induct (D := conjecture q) d b g i

end Annotated.Script.Arithmetic

/-! The actual accessibility rule for every shrinking program. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def predicateAt (q : SetLogic.PR 2) : Family X := Reached q Prod.snd

theorem accessibleProgress (E : Base X) (q : SetLogic.PR 2) :
    Have E (progressive q (predicateAt q)) := by
  apply byStep q (familyOfProofs E q)
  intro Y F m n e t v
  obtain ⟨x,p⟩ := v
  exact given (attachTerm q t p)

theorem Shrinks.proves {q : SetLogic.PR 2} (h : Shrinks q) : Instantiated (allPoints q) := by
  let a := nat single
  let u := shorter h a.var
  let w := instantiate u a.var (familyOfProofs a.bind q) (accessibleProgress a.bind q)
  obtain ⟨f,t⟩ := w
  exact proveAtAll q t

end Annotated.Script.Arithmetic

/-! A closed derivation of object accessibility for the actual strict order on naturals. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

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

theorem naturalOrder : Instantiated (allPoints lessCode) := smaller.proves

omit [Book] [WithComputation] in
theorem predMeaning (x : Nat) : SetLogic.PR.eval predecessorCode (fun _ => x) = x.pred := by
  cases x <;> rfl

omit [Book] [WithComputation] in
theorem minusMeaning (y x : Nat) : SetLogic.PR.eval minusCode (SetLogic.PR.args y x) = x - y := by
  induction y with
  | zero => rfl
  | succ y h =>
    change SetLogic.PR.eval predecessorCode (fun _ => SetLogic.PR.eval minusCode (SetLogic.PR.args y x)) = _
    rw [predMeaning,h,Nat.pred_eq_sub_one,Nat.sub_sub]

omit [Book] [WithComputation] in
theorem meansLess (y x : Nat) : SetLogic.PR.holds lessCode y x ↔ y < x := by
  change SetLogic.PR.eval testCode (fun _ => SetLogic.PR.eval minusCode (SetLogic.PR.args y x)) = 0 ↔ _
  simp only [minusMeaning]
  generalize h : x - y = d
  cases d with
  | zero =>
    change 1 = 0 ↔ _
    exact ⟨fun e => (Nat.succ_ne_zero 0 e).elim,fun p => (Nat.not_le_of_lt p (Nat.sub_eq_zero_iff_le.mp h)).elim⟩
  | succ n =>
    change 0 = 0 ↔ _
    exact ⟨fun _ => Nat.lt_of_not_le fun t => by
      have v := Nat.sub_eq_zero_iff_le.mpr t
      exact Nat.succ_ne_zero n (h.symm.trans v),fun _ => rfl⟩

end Annotated.Script.Arithmetic

/-! Symmetry of equality on object numerals. -/
namespace Annotated.Script.Arithmetic.Multiple
open Write Counting
open SetLogic (PR)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m : Obj X} {D : Family X} {p q r : PR 2}

theorem reversePath (i : Num E x) (j : Num E y) (e : IsEqual E x y) :
    IsEqual E y x :=
  along (idForm (nat _) (nat E).var (i.pull (nat E).drop)) i j e (reflAt i)

end Annotated.Script.Arithmetic.Multiple
