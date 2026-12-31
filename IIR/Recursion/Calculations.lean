module

public import IIR.Ordinals.Supremum

@[expose] public section

set_option autoImplicit false

/-! Numerical induction is needed only for comparisons of primitive recursive terms,
logical operations and one bounded search. Verify definability separately on standard
numbers and inside a model. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def single (i : N) := cons i (Fin.elim0 : Fin 0 → N)
def app (a : Algebra N) (p : PR 1) (i : N) := a.run p (single i)
def apply₂ (a : Algebra N) (p : PR 2) (i j : N) := a.run p (args i j)

def unary (q : PR 1) (p : PR n) : PR n := .comp q (single p)
def binary (q : PR 2) (p r : PR n) : PR n := .comp q (args p r)
def inc (p : PR n) := unary .next p
def one : PR n := inc .null

theorem single_eq (x : Fin 1 → N) : x = single (x 0) := by
  funext i
  have : i = 0 := by omega
  subst i
  rfl
theorem args_eq (x : Fin 2 → N) : x = args (x 0) (x 1) := by
  funext i
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> rfl

variable (a) in
theorem run_unary (q : PR 1) (p : PR n) (x : Fin n → N) :
    a.run (unary q p) x = a.app q (a.run p x) := by
  rw [unary, a.comp]
  exact congrArg _ (single_eq _)

variable (a) in
theorem run_binary (q : PR 2) (p r : PR n) (x : Fin n → N) :
    a.run (binary q p r) x = a.apply₂ q (a.run p x) (a.run r x) := by
  rw [binary, a.comp]
  exact congrArg _ (args_eq _)

variable (a) in
theorem run_inc (p : PR n) (x : Fin n → N) :
    a.run (inc p) x = a.succ (a.run p x) := by
  rw [inc, a.run_unary, app, a.next]
  rfl

variable (a) in
theorem run_one (x : Fin n → N) : a.run one x = a.succ a.zero := by
  rw [one, a.run_inc, a.null]

structure Tools {N : Type} (a : Algebra N) (lt : N → N → Prop) where
  term : (N → N) → Prop
  showP : (N → Prop) → Prop
  var : term id
  const : ∀ i, term (fun _ => i)
  unary {p : N → N} : ∀ q, term p → term (fun i => a.app q (p i))
  binary {p r : N → N} : ∀ q, term p → term r → term (fun i => a.apply₂ q (p i) (r i))
  test {n : Nat} (q : PR (n+1)) (v : Fin n → N) : term (fun i => a.run q (cons i v))
  equal {p r : N → N} : term p → term r → showP (fun i => p i = r i)
  lower {p r : N → N} : term p → term r → showP (fun i => lt (p i) (r i))
  both {p r : N → Prop} : showP p → showP r → showP (fun i => p i ∧ r i)
  or {p r : N → Prop} : showP p → showP r → showP (fun i => p i ∨ r i)
  iff {p r : N → Prop} : showP p → showP r → showP (fun i => p i ↔ r i)
  neg {p : N → Prop} : showP p → showP (fun i => ¬p i)
  some {n : Nat} (q : PR (n+1)) (v : Fin n → N) :
    showP (fun i => ∃ j, lt j i ∧ a.run q (cons j v) = a.zero)
  induction {P : N → Prop} : showP P → P a.zero → (∀ i, P i → P (a.succ i)) → ∀ i, P i
  cases : ∀ i, i = a.zero ∨ ∃ j, i = a.succ j
  positive : ∀ i, a.succ i ≠ a.zero
  inj : ∀ {i j}, a.succ i = a.succ j → i = j
  least : ∀ i, ¬lt i a.zero
  irref : ∀ i, ¬lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  linear : ∀ i j, lt i j ∨ i = j ∨ lt j i
  below : ∀ {i j}, lt i (a.succ j) ↔ lt i j ∨ i = j

def actual : Tools standard (· < ·) where
  term _ := True
  showP _ := True
  var := trivial
  const _ := trivial
  unary _ _ := trivial
  binary _ _ _ := trivial
  test _ _ := trivial
  equal _ _ := trivial
  lower _ _ := trivial
  both _ _ := trivial
  or _ _ := trivial
  iff _ _ := trivial
  neg _ := trivial
  some _ _ := trivial
  induction _ b s := Nat.rec b s
  cases i := (Nat.eq_zero_or_eq_succ_pred i).imp_right (fun h => ⟨_,h⟩)
  positive := Nat.succ_ne_zero
  inj := Nat.succ.inj
  least := Nat.not_lt_zero
  irref := Nat.lt_irrefl
  trans := Nat.lt_trans
  linear := Nat.lt_trichotomy
  below := by intro i j; change i < j.succ ↔ _; omega

end Algebra
end SetLogic.PR

section
/-! For two standard inputs the three equations compute the numeral for their pair. -/
namespace SetLogic.Action
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

structure Law {N : Type} (a : Test.Ops N) : Prop where
  positive : ∀ i j, a.join i j ≠ a.zero
  inject : ∀ {i j u v}, a.join i j = a.join u v → i = u ∧ j = v
  start : a.join a.zero a.zero = a.succ a.zero
  left : ∀ i, a.join (a.succ i) a.zero = a.succ (a.join a.zero i)
  right : ∀ i j, a.join i (a.succ j) = a.succ (a.join (a.succ i) j)

theorem familiar : Law Test.usual where
  positive i j := Nat.ne_of_gt (by simp [Test.usual,Test.joinNat])
  inject := Test.join_inj
  start := rfl
  left i := by simp [Test.usual,Test.joinNat,Test.triangle,Nat.add_assoc]
  right i j := by
    change Test.joinNat i (j+1) = (Test.joinNat (i+1) j).succ
    unfold Test.joinNat
    rw [show i+(j+1)=i+1+j by omega]
    omega

end SetLogic.Action
namespace SetLogic.PR
open Action
variable {D : Type} {M : Model D} {w : D}
namespace Frame
noncomputable section
variable (f : Frame M w)

def numeral : Nat → Digits M w
  | 0 => f.zero
  | n+1 => f.succ (numeral n)

theorem join_numeral (a : Test.Ops (Digits M w)) (z : a.zero = f.zero) (s : a.succ = f.succ)
    (h : Law a) (i j : Nat) :
    a.join (f.numeral i) (f.numeral j) = f.numeral (Test.joinNat i j) := by
  match i,j with
  | 0,0 => change a.join f.zero f.zero = f.succ f.zero; rw [← z, ← s, h.start]
  | i+1,0 =>
    have eq : Test.joinNat (i+1) 0 = (Test.joinNat 0 i).succ := familiar.left i
    rw [eq, numeral, numeral, numeral, ← z, ← s, h.left, z]
    exact congrArg _ (join_numeral a z s h 0 i)
  | i,j+1 =>
    have eq : Test.joinNat i (j+1) = (Test.joinNat (i+1) j).succ := familiar.right i j
    rw [eq, numeral, numeral, ← s, h.right, s]
    exact congrArg _ (join_numeral a z s h (i+1) j)
termination_by Test.joinNat i j
decreasing_by
  · change Test.joinNat 0 _ < Test.joinNat _ _
    rw [eq]
    exact Nat.lt_succ_self _
  · change Test.joinNat _ _ < Test.joinNat _ _
    rw [eq]
    exact Nat.lt_succ_self _

end
end Frame
end SetLogic.PR

end

/-! Nine fixed rules for numerical operations. Input vectors associate to the right
and end in zero. For recursion at tag 7 the old first argument comes first, and the
step rule inserts the previous value. -/
namespace SetLogic.Action
open Test
variable {N : Type} {n : Nat}

def cell (a : Ops N) (k x y : N) := a.join k (a.join x y)

def pack (a : Ops N) : {n : Nat} → (Fin n → N) → N
  | 0, _ => a.zero
  | _+1, v => a.join (v 0) (pack a (fun i => v i.succ))

theorem pack_cons (a : Ops N) (x : N) (v : Fin n → N) :
    pack a (cons x v) = a.join x (pack a v) := rfl

def digit (a : Ops N) : Nat → N
  | 0 => a.zero
  | i+1 => a.succ (digit a i)

def tag (a : Ops N) (d : Nat) (p q : N) := cell a (digit a d) p q
def basic (a : Ops N) (d : Nat) := tag a d a.zero a.zero

namespace Rules

def syntaxOps (n : Nat) : Ops (Tm n) :=
  ⟨.zero, .succ, .join, fun _ _ => False, fun _ _ => False⟩

def out (k x y : Tm n) := cell (syntaxOps n) k x y
def name (d : Nat) (x y : Tm n) := tag (syntaxOps n) d x y
def constant (d : Nat) : Tm n := basic (syntaxOps n) d

def nil : Rule := ⟨1, out (constant 0) (.var 0) .zero, []⟩
def ident : Rule := ⟨1, out (constant 1) (.var 0) (.var 0), []⟩
def next : Rule := ⟨1, out (constant 2) (.var 0) (.succ (.var 0)), []⟩
def left : Rule := ⟨2, out (constant 3) (.join (.var 0) (.var 1)) (.var 0), []⟩
def right : Rule := ⟨2, out (constant 4) (.join (.var 0) (.var 1)) (.var 1), []⟩

-- With p, q, x, y and z, read both branch values or pass the first result to the outer
-- program p.
def pair : Rule :=
  ⟨5, out (name 5 (.var 0) (.var 1)) (.var 2) (.join (.var 3) (.var 4)),
    [out (.var 0) (.var 2) (.var 3), out (.var 1) (.var 2) (.var 4)]⟩
def apply : Rule :=
  ⟨5, out (name 6 (.var 0) (.var 1)) (.var 2) (.var 4),
    [out (.var 1) (.var 2) (.var 3), out (.var 0) (.var 3) (.var 4)]⟩

-- Use p for the initial program and q for the step. The initial row uses tail x and
-- output y. The step row uses i, x, the old value y and the new value z.
def base : Rule :=
  ⟨4, out (name 7 (.var 0) (.var 1)) (.join .zero (.var 2)) (.var 3),
    [out (.var 0) (.var 2) (.var 3)]⟩
def step : Rule :=
  ⟨6, out (name 7 (.var 0) (.var 1)) (.join (.succ (.var 2)) (.var 3)) (.var 5),
    [out (name 7 (.var 0) (.var 1)) (.join (.var 2) (.var 3)) (.var 4),
     out (.var 1) (.join (.var 2) (.join (.var 4) (.var 3))) (.var 5)]⟩

end Rules

def action : Test.Program :=
  [Rules.nil, Rules.ident, Rules.next, Rules.left, Rules.right,
   Rules.pair, Rules.apply, Rules.base, Rules.step]

end SetLogic.Action

/-! Compile each standard program. The empty tail of a vector expression uses zero,
and both parts of a pair read the original input. -/
namespace SetLogic.Action
open Test
variable {N : Type} {n : Nat}

def position (a : Ops N) : {n : Nat} → Fin n → N
  | 0, i => Fin.elim0 i
  | _+1, i => Fin.cases (basic a 3) (fun j => tag a 6 (position a j) (basic a 4)) i

def vectorOp (a : Ops N) : {n : Nat} → (Fin n → N) → N
  | 0, _ => basic a 0
  | _+1, g => tag a 5 (g 0) (vectorOp a (fun i => g i.succ))

def emit (a : Ops N) : {n : Nat} → PR n → N
  | _, .null => basic a 0
  | _, .next => tag a 6 (basic a 2) (basic a 3)
  | _, .var i => position a i
  | _, .comp p gs => tag a 6 (emit a p) (vectorOp a (fun i => emit a (gs i)))
  | _, .prec z h => tag a 7 (emit a z) (emit a h)

def compile (q : PR n) : Nat := emit usual q

end SetLogic.Action

/-! Interpret each finite term rule as one step of numerical inference, allowing the
number domain to be nonstandard. -/
namespace SetLogic.Action
open Test
variable {N : Type} {a : Ops N} {P Q : N → Prop} {v : N}

inductive Fire (a : Ops N) (Q : N → Prop) : N → Prop where
  | nil (x) : Fire a Q (cell a (basic a 0) x a.zero)
  | ident (x) : Fire a Q (cell a (basic a 1) x x)
  | next (x) : Fire a Q (cell a (basic a 2) x (a.succ x))
  | left (x y) : Fire a Q (cell a (basic a 3) (a.join x y) x)
  | right (x y) : Fire a Q (cell a (basic a 4) (a.join x y) y)
  | pair {p q x y z} : Q (cell a p x y) → Q (cell a q x z) →
      Fire a Q (cell a (tag a 5 p q) x (a.join y z))
  | apply {p q x y z} : Q (cell a q x y) → Q (cell a p y z) →
      Fire a Q (cell a (tag a 6 p q) x z)
  | base {p q x y} : Q (cell a p x y) →
      Fire a Q (cell a (tag a 7 p q) (a.join a.zero x) y)
  | step {p q i x y z} : Q (cell a (tag a 7 p q) (a.join i x) y) →
      Q (cell a q (a.join i (a.join y x)) z) →
      Fire a Q (cell a (tag a 7 p q) (a.join (a.succ i) x) z)

theorem Fire.weaken (r : Fire a P v) (h : ∀ x, P x → Q x) : Fire a Q v := by
  cases r with
  | nil x => exact .nil x
  | ident x => exact .ident x
  | next x => exact .next x
  | left x y => exact .left x y
  | right x y => exact .right x y
  | pair y z => exact .pair (h _ y) (h _ z)
  | apply y z => exact .apply (h _ y) (h _ z)
  | base y => exact .base (h _ y)
  | step y z => exact .step (h _ y) (h _ z)

theorem discharge (h : Closed a action Q) (r : Fire a Q v) : Q v := by
  cases r with
  | nil x => exact h Rules.nil (by simp [action]) (fun _ => x) (by intro _ e; cases e)
  | ident x => exact h Rules.ident (by simp [action]) (fun _ => x) (by intro _ e; cases e)
  | next x => exact h Rules.next (by simp [action]) (fun _ => x) (by intro _ e; cases e)
  | left x y => exact h Rules.left (by simp [action]) (PR.args x y) (by intro _ e; cases e)
  | right x y => exact h Rules.right (by simp [action]) (PR.args x y) (by intro _ e; cases e)
  | @pair p q x y z u w =>
    apply h Rules.pair (by simp [action]) (cons p (cons q (cons x (PR.args y z))))
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact u
    · rw [List.mem_singleton.mp ht]
      exact w
  | @apply p q x y z u w =>
    apply h Rules.apply (by simp [action]) (cons p (cons q (cons x (PR.args y z))))
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact u
    · rw [List.mem_singleton.mp ht]
      exact w
  | @base p q x y u =>
    apply h Rules.base (by simp [action]) (cons p (cons q (PR.args x y)))
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact u
  | @step p q i x y z u w =>
    apply h Rules.step (by simp [action]) (cons p (cons q (cons i (cons x (PR.args y z)))))
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact u
    · rw [List.mem_singleton.mp ht]
      exact w

theorem shut (h : ∀ {v}, Fire a Q v → Q v) : Closed a action Q := by
  intro c hc r e
  simp only [action, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Fin 1 → N at r
    exact h (.nil (r 0))
  · change Fin 1 → N at r
    exact h (.ident (r 0))
  · change Fin 1 → N at r
    exact h (.next (r 0))
  · change Fin 2 → N at r
    exact h (.left (r 0) (r 1))
  · change Fin 2 → N at r
    exact h (.right (r 0) (r 1))
  · change Fin 5 → N at r
    exact h (.pair (p := r 0) (q := r 1) (x := r 2) (y := r 3) (z := r 4)
      (e _ (.head _)) (e _ (.tail _ (.head _))))
  · change Fin 5 → N at r
    exact h (.apply (p := r 0) (q := r 1) (x := r 2) (y := r 3) (z := r 4)
      (e _ (.head _)) (e _ (.tail _ (.head _))))
  · change Fin 4 → N at r
    exact h (.base (p := r 0) (q := r 1) (x := r 2) (y := r 3) (e _ (.head _)))
  · change Fin 6 → N at r
    exact h (.step (p := r 0) (q := r 1) (i := r 2) (x := r 3) (y := r 4) (z := r 5)
      (e _ (.head _)) (e _ (.tail _ (.head _))))

end SetLogic.Action
