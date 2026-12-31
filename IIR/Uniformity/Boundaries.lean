module

public import IIR.Bounds.Height

@[expose] public section

set_option autoImplicit false

/-! Explicit labels for the sum of predecessor witnesses and pair of proofs. -/
namespace Annotated.Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

def someIndex (D : Family X) : Obj X :=
  fun x => (sum 0 0 (K ℕᵢ) (pred 0 D) x).ty

theorem someType (p : Over E D 0) : Form E (someIndex D) 0 :=
  sumForm (nat E) (chooseType (nat E) p)

theorem giveSome (p : Over E D 0) (i : Num E n) (v : Have E (fill D n)) :
    Have E (someIndex D) := by
  obtain ⟨_,h⟩ := v
  exact given (pack (nat E) (chooseType (nat E) p) i (h.conv (letType (nat E) p i).rev))

theorem getSome (p : Over E D 0) (v : Have E (someIndex D)) :
    ∃ n, Num E n ∧ Have E (fill D n) := by
  obtain ⟨_,h⟩ := v
  let j := chooseType (nat E) p
  let t := proj₁ (nat E) j h
  exact ⟨_,t,given ((proj₂ (nat E) j h).conv (letType (nat E) p t))⟩
theorem splitAt (d : Over E D 0) (base : Have E (fill D (K Counting.zero)))
    (step : ∀ {Y : Type} {F : Base Y} {m : Y → X} {v : Obj Y}, Arrow F E m → Num F v →
       Have F (fill (rebase D m) v) → Have F (fill (rebase D m) (succ v)))
    (t : Num E n) : Have E (fill D n) :=
  induct d base (step ((nat E).drop.comp d.drop) ((nat E).var.pull d.drop) (given d.var)) t

end Annotated.Script.Arithmetic.Path

/-! The height of a displayed derivation is entirely controlled
by its universe rules, constants, equations and their premises.
In particular growing contexts and explicit substitutions do not
require a larger height budget. -/
namespace Stratification.FiniteBounds
open GeneralIIR IIR
variable {d : Display} {g : Cell}

def basis (h : Nat) {g : Cell} (p : Tree d g) : Prop := match p with
  | .empty => True
  | .extend p q => basis h p ∧ basis h q
  | .contextSymm p => basis h p
  | .contextTrans p q => basis h p ∧ basis h q
  | .arrowSymm p => basis h p
  | .arrowTrans p q => basis h p ∧ basis h q
  | .symm p => basis h p
  | .trans p q => basis h p ∧ basis h q
  | .changeEnds p q t => basis h p ∧ basis h q ∧ basis h t
  | .changeBase p q => basis h p ∧ basis h q
  | .convert p q => basis h p ∧ basis h q
  | .terminal p => basis h p
  | .unique p => basis h p
  | .identity p => basis h p
  | .comp p q t => basis h p ∧ basis h q ∧ basis h t
  | .leftId p => basis h p
  | .rightId p => basis h p
  | .assoc p q t => basis h p ∧ basis h q ∧ basis h t
  | .weaken p => basis h p
  | .last p => basis h p
  | .snoc p q t => basis h p ∧ basis h q ∧ basis h t
  | .first p q t => basis h p ∧ basis h q ∧ basis h t
  | .second p q t => basis h p ∧ basis h q ∧ basis h t
  | .snocComp p q t u => basis h p ∧ basis h q ∧ basis h t ∧ basis h u
  | .snocId p => basis h p
  | .subst p q t u => basis h p ∧ basis h q ∧ basis h t ∧ basis h u
  | .substId p => basis h p
  | .substComp p q t u => basis h p ∧ basis h q ∧ basis h t ∧ basis h u
  | .univ a p => basis h p ∧ a+1 ≤ h
  | .univSub a p => basis h p ∧ a+1 ≤ h
  | .pi p q => basis h p ∧ basis h q
  | .piSub p q t => basis h p ∧ basis h q ∧ basis h t
  | .lam p q t => basis h p ∧ basis h q ∧ basis h t
  | .app p q t u => basis h p ∧ basis h q ∧ basis h t ∧ basis h u
  | .beta p q t u => basis h p ∧ basis h q ∧ basis h t ∧ basis h u
  | .eta p q t => basis h p ∧ basis h q ∧ basis h t
  | .lamSub p q t u => basis h p ∧ basis h q ∧ basis h t ∧ basis h u
  | .constant a p q => basis h p ∧ basis h q ∧ sizeOfHead (.inl a) ≤ h
  | .constSub a p q t => basis h p ∧ basis h q ∧ basis h t ∧ sizeOfHead (.inl a) ≤ h
  | .compute a p q t => basis h p ∧ basis h q ∧ basis h t ∧ sizeOfHead (.inr a) ≤ h

theorem topAppend (l k : List Head) : top (l ++ k) = max (top l) (top k) := by
  induction l with
  | nil => exact (Nat.zero_max _).symm
  | cons i l ih => simp only [List.cons_append,top,ih,Nat.max_assoc]

def bounded (h : Nat) (p : Tree d g) := height p ≤ h ∧ endLevels g ≤ h

set_option maxHeartbeats 800000 in
theorem boundBasis (h : Nat) (p : Tree d g) : basis h p → bounded h p := by
  induction p <;>
    simp_all only [bounded,height,basis,annotation,heads,topAppend,top,endLevels,
      Cell.ok,Cell.map,Cell.has,Cell.ty,Display.localType,applyLast,pull,inst,
      Arr.lift,Arr.atArg,term,arrow,context,sizeOfHead,Nat.max_le, Nat.zero_le,
      and_true,true_and] <;>
    grind only

end Stratification.FiniteBounds

/-! A syntactic height bound is equivalent to a bound on the
primitive invocations in the complete formation and object trees. -/
namespace Stratification.FiniteBounds
open GeneralIIR IIR
variable {d : Display} {g : Cell} {n : Nat}

set_option maxHeartbeats 800000 in
theorem basisOfBound (h : Nat) (p : Tree d g) : height p ≤ h → basis h p := by
  induction p <;>
    simp_all only [height,basis,annotation,heads,topAppend,top,endLevels,
      Cell.ok,Cell.map,Cell.has,Cell.ty,term,arrow,context,
      Nat.max_le,Nat.zero_le,and_true,true_and] <;>
    grind only

theorem boundedIff (h : Nat) (p : Tree d g) : height p ≤ h ↔ basis h p :=
  ⟨basisOfBound h p,fun v => (boundBasis h p v).1⟩

theorem sameHeight (n : Nat) (q : SetLogic.PR 2) :
    limited n q ↔ ∃ A : Ty (Con.nil Builder.finished.display) 0, A.code = Annotated.AccAll q ∧
      ∃ t : Tm A, basis n A.formed ∧ basis n t.formed := by
  simp only [limited,boundedIff]

end Stratification.FiniteBounds

/-! Object predicates for the input vector and a successful execution.
All numbers are open labelled terms. No meta-level evaluation of a
variable argument occurs in a formula. -/
namespace Stratification.FiniteBounds.Arithmetic
open Annotated Annotated.Write Annotated.Counting Annotated.Script Annotated.Script.Arithmetic
open SetLogic (PR)
open SetLogic.Test (usual)
open SetLogic.Action (basic tag compile)
variable [Book] [WithComputation] {X Y : Type} {E : Base X} {F : Base Y}
variable {x y z i a b c d : Obj X} {k l n : Nat} {r q : PR 2}

def pair (x y : Obj X) : Obj X :=
  programAt PR.Algebra.join (fun p => PR.args (x p) (y p))

theorem pairTyped (a : Num E x) (b : Num E y) : Num E (pair x y) :=
  program _ _ (prepend a (prepend b (fun i => Fin.elim0 i)))

def packInput : {n : Nat} → (Fin n → Write.Term) → Write.Term
  | 0, _ => Counting.zero
  | _+1, u => interpret PR.Algebra.join (PR.args (u 0) (packInput fun i => u i.succ))

def vector (u : Arithmetic.Vector X n) : Obj X := fun p => packInput (u p)

theorem vectorTyped {u : Arithmetic.Vector X n} (a : Defined E u) :
    Num E (vector u) := by
  induction n with
  | zero => exact start E
  | succ n h => exact pairTyped (a 0) (h (u := fun p j => u p j.succ) fun i => a i.succ)

def row (k : Nat) (x y : Obj X) := pair (Arithmetic.K (numeral k)) (pair x y)

theorem rowTyped (k : Nat) (a : Num E x) (b : Num E y) :
    Num E (row k x y) := pairTyped (typed _ k) (pairTyped a b)

@[irreducible] def trace := PR.Algebra.compile (SetLogic.Test.hit SetLogic.Action.action)
def marked (k : Nat) (x y : Obj X) : Family X :=
  holds trace Prod.snd (row k x y ∘ Prod.fst)
def executed (k : Nat) (x y : Obj X) : Obj X :=
  Path.someIndex (marked k x y)
def Run (E : Base X) (k : Nat) (x y : Obj X) : Prop := Have E (executed k x y)

theorem executeTyped (k : Nat) (a : Num E x) (b : Num E y) :
    Form E (executed k x y) 0 :=
  Path.someType (D := marked k x y)
    (relates trace (nat E).var ((rowTyped k a b).pull (nat E).drop))

set_option maxHeartbeats 500000 in
theorem change (a : Num E x) (b : Num E y) (c : Num E z)
    (eq : IsEqual E y z) (p : Run E k x y) : Run E k x z :=
  along (D := executed k (x ∘ Prod.fst) Prod.snd)
    (executeTyped k (a.pull (nat E).drop) (nat E).var) b c eq p

end Stratification.FiniteBounds.Arithmetic

/-! The eight arithmetic rule schemes needed by the original PR compiler.
The identity opcode is not used in its output. Every premise and
conclusion is inhabitance of a labelled execution test. -/
namespace Stratification.FiniteBounds.Arithmetic
open Annotated Annotated.Write Annotated.Counting Annotated.Script Annotated.Script.Arithmetic
open SetLogic (PR)
open SetLogic.Test (usual)
open SetLogic.Action (basic tag compile)
variable [Book] [WithComputation] {X Y : Type} {E : Base X} {F : Base Y}
variable {x y z i a b c d : Obj X} {k l n : Nat} {r q : PR 2}

abbrev baseOp (j : Nat) := basic usual j
abbrev mixOp (j k l : Nat) := tag usual j k l
structure Executions [Book] : Prop where
  nil : ∀ {X : Type} {E : Base X} {x}, Num E x →
    Run E (baseOp 0) x (Arithmetic.K Counting.zero)
  next : ∀ {X : Type} {E : Base X} {x}, Num E x → Run E (baseOp 2) x (succ x)
  left : ∀ {X : Type} {E : Base X} {x y}, Num E x → Num E y → Run E (baseOp 3) (pair x y) x
  right : ∀ {X : Type} {E : Base X} {x y}, Num E x → Num E y → Run E (baseOp 4) (pair x y) y
  pair : ∀ {X : Type} {E : Base X} {k l x y z}, Num E x → Num E y → Num E z →
    Run E k x y → Run E l x z → Run E (mixOp 5 k l) x (Arithmetic.pair y z)
  app : ∀ {X : Type} {E : Base X} {k l x y z}, Num E x → Num E y → Num E z →
    Run E l x y → Run E k y z → Run E (mixOp 6 k l) x z
  base : ∀ {X : Type} {E : Base X} {k} (l : Nat) {x y}, Num E x → Num E y →
    Run E k x y → Run E (mixOp 7 k l) (Arithmetic.pair (Arithmetic.K Counting.zero) x) y
  step : ∀ {X : Type} {E : Base X} {k l i x y z}, Num E i → Num E x → Num E y → Num E z →
    Run E (mixOp 7 k l) (Arithmetic.pair i x) y →
    Run E l (Arithmetic.pair i (Arithmetic.pair y x)) z →
    Run E (mixOp 7 k l) (Arithmetic.pair (succ i) x) z

variable (c₀ : Executions)
include c₀
theorem select {u : Arithmetic.Vector X n} (h : Defined E u) (i : Fin n) :
    Run E (SetLogic.Action.position usual i) (vector u) (fun p => u p i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let tail : Arithmetic.Vector X n := fun p j => u p j.succ
    have b : Defined E tail := fun i => h i.succ
    induction i using Fin.cases with
    | zero => exact c₀.left (h 0) (vectorTyped b)
    | succ i =>
      exact c₀.app (vectorTyped h) (vectorTyped b) (h i.succ)
        (c₀.right (h 0) (vectorTyped b)) (ih b i)

theorem combine {u : Arithmetic.Vector X n} (a : Num E x) (h : Defined E u)
    (v : Fin n → Nat) (b : ∀ i, Run E (v i) x (fun p => u p i)) :
    Run E (SetLogic.Action.vectorOp usual v) x (vector u) := by
  induction n with
  | zero => exact c₀.nil a
  | succ n ih =>
    let tail : Arithmetic.Vector X n := fun p j => u p j.succ
    have t : Defined E tail := fun i => h i.succ
    exact c₀.pair a (h 0) (vectorTyped t) (b 0)
      (ih t (fun i => v i.succ) (fun i => b i.succ))

end Stratification.FiniteBounds.Arithmetic
