module

public import IIR.SetTheory.CountableModels

@[expose] public section

set_option autoImplicit false

/-! Use the arithmetization of the KPi reduction. The input vector is a function on
Fin, with the output placed at the last coordinate. -/
namespace SetLogic.PR.Arith
variable {k m n : Nat}

abbrev Args (k n : Nat) := Fin k → Fin n
abbrev up₂ (i : Fin n) : Fin (n+2) := i.succ.succ
abbrev up₃ (i : Fin n) : Fin (n+3) := i.succ.succ.succ
abbrev up₄ (i : Fin n) : Fin (n+4) := i.succ.succ.succ.succ
abbrev v₁ : Fin (n+2) := Fin.succ 0
abbrev v₂ : Fin (n+3) := up₂ 0
abbrev v₃ : Fin (n+4) := up₃ 0

def Empty (x : Fin n) := ball x (.nmem 0 x.succ)

def Next (x y : Fin n) : F n :=
  .and (.mem x y) (.and (subeq x y) (ball y (.or (.mem 0 x.succ) (eqv 0 x.succ))))

def Ordinal (w : Fin n) : F n :=
  .and (tran w) (.and (ball w (tran 0))
    (ball w (ball w.succ (.or (.mem v₁ 0) (.or (eqv v₁ 0) (.mem 0 v₁))))))

def NatSet (w : Fin n) : F n :=
  .and (Ordinal w) (.and (bex w (Empty 0))
    (.and (ball w (bex w.succ (Next v₁ 0))) (ball w (.or (Empty 0) (bex 0 (Next 0 v₁))))))

def Unordered (a b p : Fin n) : F n :=
  .and (.mem a p) (.and (.mem b p) (ball p (.or (eqv 0 a.succ) (eqv 0 b.succ))))

def PairOf (a b p : Fin n) : F n :=
  bex p (.and (Unordered a.succ a.succ 0) (bex p.succ
    (.and (Unordered (up₂ a) (up₂ b) 0) (Unordered v₁ 0 (up₂ p)))))

def Tuple : {k n : Nat} → Args k n → Fin n → Fin n → F n
  | 0, _, _, y, t => eqv t y
  | _+1, _, xs, y, t => bex t (bex 0
      (.and (PairOf (up₂ (xs 0)) 0 (up₂ t))
        (Tuple (fun i => up₂ (xs i.succ)) (up₂ y) 0)))

def At (g : Fin n) (xs : Args k n) (y : Fin n) : F n :=
  bex g (Tuple (fun i => (xs i).succ) y.succ 0)

def Holds (w g x y : Fin n) : F n :=
  bex w (.and (Empty 0) (At g.succ (args x.succ y.succ) 0))

end SetLogic.PR.Arith

/-! The blocks and graph equations use n+k for a source context written k+n. The first
k coordinates still belong to the new binders. -/
namespace SetLogic.PR.Arith
variable {k l m n : Nat}

def skip : (k : Nat) → Ren n (n+k)
  | 0, i => i
  | k+1, i => (skip k i).succ

def front : (k n : Nat) → Args k (n+k)
  | 0, _ => Fin.elim0
  | k+1, n => cons 0 (fun i => (front k n i).succ)

def block : (k : Nat) → Fin n → F (n+k) → F n
  | 0, _, A => A
  | k+1, w, A => block k w (ball (skip k w) A)

def first (k : Nat) {m : Nat} (ρ : Ren (m+k) n) : Ren k n :=
  fun i => ρ (front k m i)

def rest (k : Nat) {m : Nat} (ρ : Ren (m+k) n) : Ren m n :=
  fun i => ρ (skip k i)

def Total (w g : Fin n) (xs : Args k n) : F n :=
  bex w (At g.succ (fun i => (xs i).succ) 0)

def Single (w g : Fin n) (xs : Args k n) : F n :=
  ball w (ball w.succ (imp (At (up₂ g) (fun i => up₂ (xs i)) v₁)
    (imp (At (up₂ g) (fun i => up₂ (xs i)) 0) (eqv v₁ 0))))

def Function (k : Nat) (w g : Fin n) : F n :=
  block k w (.and (Total (skip k w) (skip k g) (front k n))
    (Single (skip k w) (skip k g) (front k n)))

def Together : {l : Nat} → Fin n → Args l n → Args k n → Args l n → F n
  | 0, w, _, _, _ => eqv w w
  | _+1, w, gs, xs, ys =>
    .and (At (gs 0) xs (ys 0)) (Together w (fun i => gs i.succ) xs (fun i => ys i.succ))

def NullLaw (k : Nat) (w g : Fin n) : F n :=
  block k w (ball (skip k w)
    (imp (At (skip k g).succ (fun i => (front k n i).succ) 0) (Empty 0)))

def NextLaw (w g : Fin n) : F n :=
  ball w (ball w.succ (imp (At (up₂ g) (cons v₁ Fin.elim0) 0) (Next v₁ 0)))

def VarLaw (i : Fin k) (w g : Fin n) : F n :=
  block k w (ball (skip k w)
    (imp (At (skip k g).succ (fun j => (front k n j).succ) 0) (eqv 0 (front k n i).succ)))

def CompBody (w g f : Fin n) (hs : Args l n) (xs : Args k n) (ys : Args l n) : F n :=
  imp (Together w hs xs ys) (ball w (imp (At f.succ (fun i => (ys i).succ) 0)
    (At g.succ (fun i => (xs i).succ) 0)))

def CompLaw (k : Nat) (w g f : Fin n) (hs : Args l n) : F n :=
  let j := fun i => skip l (skip k i)
  block k w (block l (skip k w)
    (CompBody (j w) (j g) (j f) (fun i => j (hs i))
      (fun i => skip l (front k n i)) (front l (n+k))))

def Base (w g z : Fin n) (xs : Args k n) : F n :=
  ball w (imp (Empty 0) (ball w.succ
    (imp (At (up₂ z) (fun i => up₂ (xs i)) 0)
      (At (up₂ g) (cons v₁ (fun i => up₂ (xs i))) 0))))

def Step (w g h : Fin n) (xs : Args k n) : F n :=
  ball w (ball w.succ (imp (Next v₁ 0)
    (ball (up₂ w) (imp (At (up₃ g) (cons v₂ (fun i => up₃ (xs i))) 0)
      (ball (up₃ w)
        (imp (At (up₄ h) (cons v₃ (cons v₁ (fun i => up₄ (xs i)))) 0)
          (At (up₄ g) (cons v₂ (fun i => up₄ (xs i))) 0)))))))

def RecLaw (k : Nat) (w g z h : Fin n) : F n :=
  block k w (.and (Base (skip k w) (skip k g) (skip k z) (front k n))
    (Step (skip k w) (skip k g) (skip k h) (front k n)))

end SetLogic.PR.Arith

/-! Each contiguous block contains its root and all descendants. At composition, put
the outer function first and then the inner functions in order. -/
namespace SetLogic.PR
namespace Arith
variable {k l m n : Nat}

def width : {l : Nat} → (Fin l → Nat) → Nat
  | 0, _ => 0
  | _+1, h => width (fun i => h i.succ) + (h 0 + 1)

def count : {k : Nat} → PR k → Nat
  | _, .null => 0
  | _, .next => 0
  | _, .var _ => 0
  | _, .comp f gs => width (fun i => count (gs i)) + (count f + 1)
  | _, .prec z h => (count h + 1) + (count z + 1)

def counts (gs : Fin l → PR k) := width (fun i => count (gs i))

abbrev Table (q : PR k) (n : Nat) := Ren (count q + 1) n

def roots : {l : Nat} → (gs : Fin l → PR k) → Ren (counts gs) n → Args l n
  | 0, _, _ => Fin.elim0
  | _+1, gs, ρ => cons (first (count (gs 0)+1) ρ 0) (roots (fun i => gs i.succ) (rest (count (gs 0)+1) ρ))

def Equation : {k : Nat} → (q : PR k) → Fin n → Table q n → F n
  | k, .null, w, G => NullLaw k w (G 0)
  | _, .next, w, G => NextLaw w (G 0)
  | _, .var i, w, G => VarLaw i w (G 0)
  | k, .comp f gs, w, G => CompLaw k w (G 0) (G v₁)
      (roots gs (rest (count f+1) (fun i => G i.succ)))
  | k+1, .prec z _, w, G => RecLaw k w (G 0) (G v₁)
      (rest (count z+1) (fun i => G i.succ) 0)

def siblings : {l : Nat} → (gs : Fin l → PR k) → ((i : Fin l) → Table (gs i) n → F n) →
    Fin n → Ren (counts gs) n → F n
  | 0, _, _, w, _ => eqv w w
  | _+1, gs, ds, w, ρ =>
    .and (ds 0 (first (count (gs 0)+1) ρ))
      (siblings (fun i => gs i.succ) (fun i => ds i.succ) w (rest (count (gs 0)+1) ρ))

def node (q : PR k) (w : Fin n) (G : Table q n) (kids : F n) : F n :=
  .and (Function k w (G 0)) (.and (Equation q w G) kids)

def Children : {k : Nat} → (q : PR k) → Fin n → Ren (count q) n → F n
  | _, .null, w, _ => eqv w w
  | _, .next, w, _ => eqv w w
  | _, .var _, w, _ => eqv w w
  | _, .comp f gs, w, ρ =>
    .and (let G := first (count f+1) ρ
          node f w G (Children f w (fun i => G i.succ)))
      (siblings gs (fun i G => node (gs i) w G (Children (gs i) w (fun j => G j.succ)))
         w (rest (count f+1) ρ))
  | _, .prec z h, w, ρ =>
    .and (let G := first (count z+1) ρ
          node z w G (Children z w (fun i => G i.succ)))
      (let G := rest (count z+1) ρ
       node h w G (Children h w (fun i => G i.succ)))

def Def (q : PR k) (w : Fin n) (G : Table q n) : F n :=
  node q w G (Children q w (fun i => G i.succ))

def Defs (gs : Fin l → PR k) (w : Fin n) (ρ : Ren (counts gs) n) : F n :=
  siblings gs (fun i => Def (gs i) w) w ρ

end Arith
open Arith
def Good {k : Nat} (q : PR k) : F (count q + 2) := .and (NatSet 0) (Def q 0 Fin.succ)

end SetLogic.PR

/-! Universal closure binds the full list of graphs. The progress formula binds x and
then y, so the innermost index zero represents the first program argument y. -/
namespace SetLogic.PR
namespace Arith
variable {n : Nat}

def Progress (w g X : Fin n) : F n :=
  ball w (imp (ball w.succ
    (imp (Holds (up₂ w) (up₂ g) 0 v₁) (.mem 0 (up₂ X)))) (.mem 0 X.succ))

def TI (w g X : Fin n) : F n :=
  imp (subeq X w) (imp (Progress w g X) (ball w (.mem 0 X.succ)))

def SetTI (w g : Fin n) : F n := .all (TI w.succ g.succ 0)

def Search (w g : Fin n) : F n :=
  ball w (bex w.succ (Holds (up₂ w) (up₂ g) v₁ 0))

end Arith
open Arith

def WF (q : PR 2) : F 0 := close (imp (Good q) (SetTI 0 v₁))
def «Π₂» (q : PR 2) : F 0 := close (imp (Good q) (Search 0 v₁))

end SetLogic.PR

section
/-! The matrices for Good and for induction over all sets are bounded formulas. -/
namespace SetLogic.PR.Arith
variable {k l m n : Nat} {A B : F n}

theorem mImp (a : Matrix A) (b : Matrix B) : Matrix (imp A B) := .either a.dual b
theorem mEq {x y : Fin n} : Matrix (eqv x y) := .both (matrix_subeq _ _) (matrix_subeq _ _)
theorem mEmpty {x : Fin n} : Matrix (Empty x) := .every .negated
theorem mNext {x y : Fin n} : Matrix (Next x y) :=
  .both .pos (.both (matrix_subeq _ _) (.every (.either .pos mEq)))
theorem mNatSet {w : Fin n} : Matrix (NatSet w) :=
  .both (.both (matrix_tran _) (.both (.every (matrix_tran _))
    (.every (.every (.either .pos (.either mEq .pos))))))
    (.both (.some mEmpty)
      (.both (.every (.some mNext)) (.every (.either mEmpty (.some mNext)))))
theorem mUnordered {a b t : Fin n} : Matrix (Unordered a b t) :=
  .both .pos (.both .pos (.every (.either mEq mEq)))
theorem mPairOf {a b t : Fin n} : Matrix (PairOf a b t) :=
  .some (.both mUnordered (.some (.both mUnordered mUnordered)))

theorem mTuple {xs : Args k n} {y t : Fin n} : Matrix (Tuple xs y t) := by
  induction k generalizing n with
  | zero => exact mEq
  | succ k ih => exact .some (.some (.both mPairOf ih))

theorem mAt {xs : Args k n} {g y : Fin n} : Matrix (At g xs y) := .some mTuple
theorem mHolds {w g x y : Fin n} : Matrix (Holds w g x y) := .some (.both mEmpty mAt)

theorem mBlock {w : Fin n} {A : F (n+k)} (a : Matrix A) : Matrix (block k w A) := by
  induction k with
  | zero => exact a
  | succ k ih => exact ih (.every a)

theorem mFunction {w g : Fin n} : Matrix (Function k w g) :=
  mBlock (.both (.some mAt) (.every (.every (mImp mAt (mImp mAt mEq)))))

theorem mTogether {w : Fin n} {hs ys : Args l n} {xs : Args k n} :
    Matrix (Together w hs xs ys) := by
  induction l with
  | zero => exact mEq
  | succ l ih => exact .both mAt ih

theorem mEquation {q : PR k} {w : Fin n} {G : Table q n} : Matrix (Equation q w G) := by
  cases q with
  | null => exact mBlock (.every (mImp mAt mEmpty))
  | next => exact .every (.every (mImp mAt mNext))
  | var i => exact mBlock (.every (mImp mAt mEq))
  | comp f gs => exact mBlock (mBlock (mImp mTogether (.every (mImp mAt mAt))))
  | prec z s =>
    exact mBlock (.both (.every (mImp mEmpty (.every (mImp mAt mAt))))
      (.every (.every (mImp mNext (.every (mImp mAt (.every (mImp mAt mAt))))))))

theorem mDefs {gs : Fin l → PR k} (w : Fin n) (ρ : Ren (counts gs) n)
    (hit : ∀ i G, Matrix (Def (gs i) w G)) : Matrix (Defs gs w ρ) := by
  induction l with
  | zero => exact mEq
  | succ l ih =>
    exact .both (hit 0 _) (ih (gs := fun i => gs i.succ) _ (fun i => hit i.succ))

theorem mDef {q : PR k} (w : Fin n) (G : Table q n) : Matrix (Def q w G) := by
  induction q with
  | null | next | var _ => exact .both mFunction (.both mEquation mEq)
  | comp f gs hf hs =>
    exact .both mFunction (.both mEquation (.both (hf _) (mDefs (gs := gs) w _ hs)))
  | prec z h hz hh =>
    exact .both mFunction (.both mEquation (.both (hz _) (hh _)))

theorem mTI {w g X : Fin n} : Matrix (TI w g X) :=
  mImp (matrix_subeq _ _) (mImp (.every (mImp (.every (mImp mHolds .pos)) .pos)) (.every .pos))

end SetLogic.PR.Arith
namespace SetLogic.PR
open Arith

theorem matrix_good {k : Nat} (q : PR k) : Matrix (Good q) := .both mNatSet (mDef _ _)
theorem pure_wf (q : PR 2) : Pure (WF q) :=
  .closed (.imp (matrix_good q).pure (.each mTI.pure))
theorem pure_search (q : PR 2) : Pure («Π₂» q) :=
  .closed (.imp (matrix_good q).pure (.each (.join .negative (.some (.both .pos mHolds.pure)))))

end SetLogic.PR

end

/-! Assume only extensionality of the model. Its NatSet can contain nonstandard
numbers. -/
namespace SetLogic.PR.Arith
open Seven.Graph
variable {D : Type} {M : Model D} {n : Nat} {w : D}

theorem satSame (ρ : Fin n → D) (x y : Fin n) :
    Sat M ρ (eqv x y) ↔ same M.mem (ρ x) (ρ y) := by
  simp only [eqv, Sat, sat_subeq, same, sub]

theorem satEq (e : Extensional M) (ρ : Fin n → D) (x y : Fin n) :
    Sat M ρ (eqv x y) ↔ ρ x = ρ y := by
  rw [sat_eqv]
  exact ⟨e _ _, fun h z => by rw [h]⟩

theorem satEmpty (ρ : Fin n → D) (x : Fin n) :
    Sat M ρ (Empty x) ↔ empty M.mem (ρ x) := by
  simp [Empty, Sat, empty]

theorem satNext (e : Extensional M) (ρ : Fin n → D) (x y : Fin n) :
    Sat M ρ (Next x y) ↔ Follows M (ρ x) (ρ y) := by
  simp only [Next, Sat, sat_subeq, sat_ball, satEq e, cons_zero, cons_succ, Follows, sub]

theorem satNatSet (e : Extensional M) (ρ : Fin n → D) (i : Fin n) :
    Sat M ρ (NatSet i) ↔ Natural M (ρ i) := by
  simp only [NatSet, Ordinal, Sat, sat_tran, sat_ball, sat_bex, satEq e, satEmpty, satNext e,
    v₁, cons_zero, cons_succ]
  constructor
  · rintro ⟨⟨tr, her, lin⟩, z, c, p⟩
    exact ⟨tr, her, lin, z, c, p⟩
  · intro h
    exact ⟨⟨h.trans, h.hereditary, h.linear⟩, h.first, h.closed, h.cases⟩

theorem satUnordered (ρ : Fin n → D) (a b p : Fin n) :
    Sat M ρ (Unordered a b p) ↔ exactPair M.mem (ρ p) (ρ a) (ρ b) := by
  simp only [Unordered, Sat, sat_ball, satSame, cons_zero, cons_succ, exactPair, allIn]

theorem satPairOf (ρ : Fin n → D) (a b p : Fin n) :
    Sat M ρ (PairOf a b p) ↔ ordered M.mem (ρ p) (ρ a) (ρ b) := by
  simp only [PairOf, Sat, sat_bex, satUnordered, up₂, v₁, cons_zero, cons_succ]
  constructor
  · rintro ⟨s, hs, ⟨ha, _, hx⟩, t, ht, h1, h2⟩
    exact ⟨s, hs, t, ht, ⟨ha, fun z hz => (hx z hz).elim id id⟩, h1, h2⟩
  · rintro ⟨s, hs, t, ht, ⟨ha, hx⟩, h1, h2⟩
    exact ⟨s, hs, ⟨ha, ha, fun z hz => .inl (hx z hz)⟩, t, ht, h1, h2⟩

theorem equalZero (e : Extensional M) {x y : D}
    (a : empty M.mem x) (b : empty M.mem y) : x = y :=
  e _ _ (fun _ => (empty_same a b).right)

theorem equalNext (e : Extensional M) {x y z : D}
    (a : Follows M x y) (b : Follows M x z) : y = z := by
  refine e _ _ (fun r => ⟨fun h => ?_, fun h => ?_⟩)
  · rcases a.2.2 r h with h' | rfl
    · exact b.2.1 _ h'
    · exact b.1
  · rcases b.2.2 r h with h' | rfl
    · exact a.2.1 _ h'
    · exact a.1

end SetLogic.PR.Arith
