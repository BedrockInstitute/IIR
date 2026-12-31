module

public import IIR.Arithmetization.Numbering

@[expose] public section

set_option autoImplicit false

/-! Primitive recursive programs for unary preorder strings. A string is empty or
J(bit, tail). Print 000 for the empty tree and 100110 followed by the left and right
subtrees for a binary node. Build the stack from the end of the string. -/
namespace SetLogic.Preorder
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D} {m : Nat}

def compute (step : PR 2) : PR 1 := binary step (.var 0) (History.history step)

def earlier (atIndex : PR 2) : PR 2 :=
  binary History.lookup (binary Algebra.join (.var 0) (.var 1)) atIndex

def first (x : PR m) := unary History.left x
def rest (x : PR m) := unary History.right x
def consBit (b : Bool) (x : PR m) := binary Algebra.join (if b then Algebra.one else .null) x

def catStep : PR 2 :=
  let x := first (.var 0)
  let y := rest (.var 0)
  switch x y (binary Algebra.join (first x) (earlier (binary Algebra.join (rest x) y)))

def concat : PR 2 := unary (compute catStep) Algebra.join

def leaf (x : PR m) := consBit false (consBit false (consBit false x))
def fork (x : PR m) :=
  consBit true (consBit false (consBit false (consBit true (consBit true (consBit false x)))))

def printStep : PR 2 :=
  switch (.var 0) (leaf .null)
    (fork (binary concat (earlier (first (.var 0))) (earlier (rest (.var 0)))))

def printTree : PR 1 := compute printStep

def drop3 : PR 1 := rest (rest (rest (.var 0)))

def merge : PR 1 :=
  let s : PR 1 := .var 0
  binary Algebra.join (binary Algebra.join (first s) (first (rest s))) (rest (rest s))

def stackStep : PR 2 :=
  let y := unary drop3 (.var 0)
  switch (.var 0) .null (switch (first (.var 0))
    (binary Algebra.join .null (earlier y))
    (unary merge (earlier (unary drop3 y))))

def stack : PR 1 := compute stackStep
def parseTree : PR 1 := first stack

/-- The parser is total on all inputs. Printing its result again tests whether the
entire input is a valid encoding. -/
def legal : PR 1 := equalTo (unary printTree parseTree) (.var 0)

def bit (a : Algebra N) (b : Bool) := if b then a.succ a.zero else a.zero
def tag0 (a : Algebra N) (r : N) :=
  a.pair a.zero (a.pair a.zero (a.pair a.zero r))
def tag1 (a : Algebra N) (r : N) :=
  let u := a.succ a.zero
  a.pair u (a.pair a.zero (a.pair a.zero (a.pair u (a.pair u (a.pair a.zero r)))))

end SetLogic.Preorder

/-! Concatenation, printing and stack evaluation use the same history construction.
Concatenation recurses on J(source, suffix). Removing the head of the source strictly
decreases this number for every fixed suffix. -/
namespace SetLogic.Preorder
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D} {m : Nat}

def context (a : Algebra N) (step : PR 2) (x : N) :=
  args x (a.app (History.history step) x)

theorem evaluate (step : PR 2) (x : N) :
    a.app (compute step) x = a.run step (context a step x) := by
  unfold compute app
  rw [a.run_binary,a.var]
  rfl

theorem get0 (step : PR 2) (x : N) :
    a.run (.var 0) (context a step x) = x := by rw [a.var]; rfl

theorem join_run (p q : PR m) (e : Fin m → N) :
    a.run (binary Algebra.join p q) e = a.pair (a.run p e) (a.run q e) :=
  a.run_binary _ _ _ _

theorem first_run (p : PR m) (e : Fin m → N) :
    a.run (first p) e = a.app History.left (a.run p e) := a.run_unary _ _ _

theorem rest_run (p : PR m) (e : Fin m → N) :
    a.run (rest p) e = a.app History.right (a.run p e) := a.run_unary _ _ _

theorem cons_run (b : Bool) (p : PR m) (e : Fin m → N) :
    a.run (consBit b p) e = a.pair (bit a b) (a.run p e) := by
  cases b <;> simp only [consBit,bit,join_run, Bool.false_eq_true, ite_false, ite_true,
    a.run_one,a.null]

theorem run_leaf (p : PR m) (e : Fin m → N) :
    a.run (leaf p) e = tag0 a (a.run p e) := by
  simp only [leaf,cons_run]
  rfl

theorem run_fork (p : PR m) (e : Fin m → N) :
    a.run (fork p) e = tag1 a (a.run p e) := by
  simp only [fork,cons_run]
  rfl

theorem cat_run (x y : N) :
    a.apply₂ concat x y = a.run catStep (context a catStep (a.pair x y)) := by
  unfold apply₂ concat
  rw [a.run_unary]
  exact evaluate _ _

variable (t : Tools a lt)
include t

theorem step_at {step : PR 2} {x k : N} (p : PR 2)
    (e : a.run p (context a step x) = k) (d : lt k x) :
    a.run (earlier p) (context a step x) = a.app (compute step) k := by
  rw [earlier,a.run_binary,e,join_run,a.var,a.var,evaluate]
  exact History.value t step x k d

theorem positive (x y : N) : a.pair x y ≠ a.zero :=
  (t.law (fun _ _ => False)).positive x y

theorem first_here {step : PR 2} (x y : N) :
    a.run (first (.var 0)) (context a step (a.pair x y)) = x := by
  rw [first_run,get0,History.left_pair t]

theorem rest_here {step : PR 2} (x y : N) :
    a.run (rest (.var 0)) (context a step (a.pair x y)) = y := by
  rw [rest_run,get0,History.right_pair t]

theorem pair_below {i j : N} (p : lt i j) (z : N) : lt (a.pair i z) (a.pair j z) := by
  apply t.pair_lt
  rw [t.comm i z,t.comm j z]
  exact t.add_lt z p

theorem cat_zero (z : N) : a.apply₂ concat a.zero z = z := by
  rw [cat_run,catStep]
  rw [a.switch_yes (first_here t _ _),rest_here t]

theorem cat_pair (i j z : N) :
    a.apply₂ concat (a.pair i j) z = a.pair i (a.apply₂ concat j z) := by
  rw [cat_run,catStep,t.switch_no,join_run,first_run,first_here t,History.left_pair t]
  have p := pair_below t (t.pair_right i j) z
  rw [step_at t _ _ p]
  · unfold concat apply₂
    rw [a.run_unary]
    rfl
  · rw [join_run,rest_run,first_here t,rest_here t,History.right_pair t]
  · rw [first_here t]; exact positive t i j

end SetLogic.Preorder

/-! The preorder printing equations for empty trees and binary nodes, and the effect
of both tags on string concatenation. -/
namespace SetLogic.Preorder
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D} {m : Nat}

theorem print_zero (a : Algebra N) :
    a.app printTree a.zero = tag0 a a.zero := by
  rw [printTree,evaluate,printStep,a.switch_yes (get0 _ _),run_leaf,a.null]

variable (t : Tools a lt)
include t

theorem print_pair (x y : N) :
    a.app printTree (a.pair x y) =
      tag1 a (a.apply₂ concat (a.app printTree x) (a.app printTree y)) := by
  rw [printTree,evaluate,printStep,t.switch_no,run_fork,a.run_binary,
    step_at t _ (first_here t _ _) (t.pair_left x y),
    step_at t _ (rest_here t _ _) (t.pair_right x y)]
  rw [get0]; exact positive t x y

theorem cat_tag0 (v w : N) :
    a.apply₂ concat (tag0 a v) w = tag0 a (a.apply₂ concat v w) := by
  simp only [tag0,cat_pair t]

theorem cat_tag1 (v w : N) :
    a.apply₂ concat (tag1 a v) w = tag1 a (a.apply₂ concat v w) := by
  simp only [tag1,cat_pair t]

theorem skip₃ (i j k x : N) :
    a.app drop3 (a.pair i (a.pair j (a.pair k x))) = x := by
  unfold app drop3
  rw [rest_run,rest_run,rest_run,a.var]
  change a.app History.right (a.app History.right (a.app History.right
    (a.pair i (a.pair j (a.pair k x))))) = _
  rw [History.right_pair t,History.right_pair t,History.right_pair t]

theorem skip₆ (x : N) :
    a.app drop3 (a.app drop3 (tag1 a x)) = x := by
  simp only [tag1,skip₃ t]

theorem shorten₃ (i j k x : N) : lt x (a.pair i (a.pair j (a.pair k x))) :=
  t.trans (t.pair_right _ _) (t.trans (t.pair_right _ _) (t.pair_right _ _))

theorem shorten₆ (x : N) : lt x (tag1 a x) :=
  t.trans (shorten₃ t _ _ _ _) (shorten₃ t _ _ _ _)

end SetLogic.Preorder

/-! Evaluate the stack from right to left. The prefix 000 pushes the empty tree, and
100110 joins the top two entries in their original order. The equations assume the
specified prefix. Reprinting checks an arbitrary input. -/
namespace SetLogic.Preorder
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D} {m : Nat}

theorem stack_zero (a : Algebra N) :
    a.app stack a.zero = a.zero := by
  rw [stack,evaluate,stackStep,a.switch_yes (get0 _ _),a.null]

variable (t : Tools a lt)
include t

theorem merge_two (i j k : N) :
    a.app merge (a.pair i (a.pair j k)) = a.pair (a.pair i j) k := by
  unfold app merge
  rw [join_run,join_run,first_run,first_run,rest_run,rest_run,rest_run,a.var]
  simp only [single,cons_zero,History.left_pair t,History.right_pair t]

theorem stack_leaf (x : N) :
    a.app stack (tag0 a x) = a.pair a.zero (a.app stack x) := by
  rw [stack,evaluate,stackStep,t.switch_no,a.switch_yes,join_run,a.null]
  · rw [step_at t _ _ (show lt x (tag0 a x) from shorten₃ t _ _ _ _)]
    rw [a.run_unary,get0,tag0,skip₃ t]
  · rw [tag0,first_here t]
  · rw [get0]; exact positive t _ _

theorem stack_fork (x : N) :
    a.app stack (tag1 a x) = a.app merge (a.app stack x) := by
  rw [stack,evaluate,stackStep,t.switch_no,t.switch_no,a.run_unary]
  · rw [step_at t _ _ (shorten₆ t x)]
    rw [a.run_unary,a.run_unary,get0,skip₆ t]
  · rw [tag1,first_here t]; exact t.positive _
  · rw [get0]; exact positive t _ _

def Assoc (a : Algebra N) (x : N) :=
  ∀ u v, a.apply₂ concat (a.apply₂ concat x u) v = a.apply₂ concat x (a.apply₂ concat u v)

def Restores (a : Algebra N) (x : N) :=
  ∀ v, a.app stack (a.apply₂ concat (a.app printTree x) v) = a.pair x (a.app stack v)

theorem assoc_zero : Assoc a a.zero := by
  intro u v
  rw [cat_zero t,cat_zero t]

theorem assoc_pair (i j : N) (ih : Assoc a j) : Assoc a (a.pair i j) := by
  intro u v
  rw [cat_pair t,cat_pair t,cat_pair t,ih]

theorem restores_zero : Restores a a.zero := by
  intro v
  rw [print_zero,cat_tag0 t,cat_zero t,stack_leaf t]

theorem restores_pair (assoc : ∀ x, Assoc a x) (i j : N)
    (u : Restores a i) (v : Restores a j) : Restores a (a.pair i j) := by
  intro y
  rw [print_pair t,cat_tag1 t,assoc _,stack_fork t,u,v,merge_two t]

end SetLogic.Preorder

/-! Derive binary induction for predicates definable by bounded formulas. The suffixes
quantified over in the induction predicate are numbers of the same model. -/
namespace SetLogic.Preorder
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D} {m : Nat}

open Seven.Graph Formula

def MonoidAt (a : Algebra N) (x : N) := Assoc a x ∧ a.apply₂ concat x a.zero = x

theorem unit_start (t : Tools a lt) : MonoidAt a a.zero :=
  ⟨assoc_zero t, cat_zero t _⟩

theorem unit_pair (t : Tools a lt) (i j : N) (ih : MonoidAt a j) :
    MonoidAt a (a.pair i j) :=
  ⟨assoc_pair t i j ih.1, by rw [cat_pair t,ih.2]⟩

section
variable (f : Frame M w)
include f

theorem tree_induction {P : Digits M w → Prop}
    (d : Express M .bounded (Scope.one Subtype.val) P)
    (z : P f.arithmetic.zero)
    (p : ∀ i j, P i → P j → P (f.arithmetic.pair i j)) : ∀ x, P x := by
  apply d.on_digits f.kp
  intro x ih
  rcases f.number_cases x with rfl | ⟨i,j,rfl⟩
  · exact z
  · exact p i j (ih i (f.pair_left_lt _ _)) (ih j (f.pair_right_lt _ _))

theorem unit_def :
    Express M .bounded (Scope.one Subtype.val) (MonoidAt f.arithmetic) := by
  unfold MonoidAt Assoc
  apply Express.and
  · apply Express.ball
    apply Express.ball
    apply Named.equal
    · apply f.name₂ concat
      · apply f.name₂ concat
        · apply Named.of_var f.ext; exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
        · apply Named.of_var f.ext; exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Named.of_var f.ext (Scope.extend_last _ _)
    · apply f.name₂ concat
      · apply Named.of_var f.ext; exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
      · apply f.name₂ concat
        · apply Named.of_var f.ext; exact Scope.extend_prev _ (Scope.extend_last _ _)
        · exact Named.of_var f.ext (Scope.extend_last _ _)
  · apply Named.equal
    · apply f.name₂ concat
      · apply Named.of_var f.ext; exact Scope.only _
      · exact Named.fixed f.ext f.arithmetic.zero
    · exact Named.of_var f.ext (Scope.only _)

theorem restore_def :
    Express M .bounded (Scope.one Subtype.val) (Restores f.arithmetic) := by
  unfold Restores
  apply Express.ball
  apply Named.equal
  · apply f.name₁ stack
    apply f.name₂ concat
    · apply f.name₁ printTree
      exact Named.of_var f.ext (Scope.extend_prev _ (Scope.only _))
    · exact Named.of_var f.ext (Scope.extend_last _ _)
  · apply f.name₂ Algebra.join
    · exact Named.of_var f.ext (Scope.extend_prev _ (Scope.only _))
    · apply f.name₁ stack
      exact Named.of_var f.ext (Scope.extend_last _ _)

theorem frame_cat : ∀ x, MonoidAt f.arithmetic x :=
  tree_induction f (unit_def f) (unit_start f.tools) fun i j _ => unit_pair f.tools i j

theorem frame_stack : ∀ x, Restores f.arithmetic x :=
  tree_induction f (restore_def f) (restores_zero f.tools)
    (restores_pair f.tools fun i => (frame_cat f i).1)

end
end SetLogic.Preorder

/-! An independent check on the external natural numbers. Starting at J(0,0), the
three successor equations for pairing enumerate every positive number. -/
namespace SetLogic.Preorder
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D} {m : Nat}

theorem pair_cases (n : Nat) : n = standard.zero ∨ ∃ i j, standard.pair i j = n := by
  have law := actual.law (fun _ _ => False)
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rcases ih with rfl | ⟨i,j,rfl⟩
    · exact .inr ⟨0,0,law.start⟩
    cases i with
    | zero => exact .inr ⟨j+1,0,law.left j⟩
    | succ i => exact .inr ⟨i,j+1,law.right i j⟩

theorem natural_induction {P : Nat → Prop} (z : P standard.zero)
    (p : ∀ i j, P i → P j → P (standard.pair i j)) (x : Nat) : P x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases pair_cases x with rfl|⟨i,j,rfl⟩
    · exact z
    · exact p i j (ih i (actual.pair_left _ _)) (ih j (actual.pair_right _ _))

theorem external_cat : ∀ x, MonoidAt standard x :=
  natural_induction (unit_start actual) fun i j _ => unit_pair actual i j

theorem external_stack : ∀ x, Restores standard x :=
  natural_induction (restores_zero actual)
    (restores_pair actual fun i => (external_cat i).1)

variable (t : Tools a lt)
include t

theorem restore {x : N} (unit : MonoidAt a (a.app printTree x)) (h : Restores a x) :
    a.app parseTree (a.app printTree x) = x := by
  have k := h a.zero
  rw [unit.2, stack_zero] at k
  change a.run (first stack) (single _) = _
  rw [first_run]
  change a.app History.left (a.app stack (a.app printTree x)) = _
  rw [k,History.left_pair t]

theorem legal_iff (round : ∀ x, a.app parseTree (a.app printTree x) = x) (b : N) :
    a.app legal b = a.zero ↔ ∃ x, a.app printTree x = b := by
  change a.run (equalTo _ _) (single b) = a.zero ↔ _
  rw [t.equal_correct,a.run_unary,a.var]
  change a.app printTree (a.app parseTree b) = b ↔ _
  exact ⟨fun e => ⟨_,e⟩,fun ⟨x,e⟩ => by rw [←e,round]⟩

end SetLogic.Preorder

/-! Interpret standard binary terms of type Word by Test.encode. Printing each
original Wire tag and field count bit by bit lets us compare the result directly with
the same primitive recursive program. -/
namespace SetLogic.Preorder
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D} {m : Nat}

def wire : Horn.Word → Origin.Wire
  | .nil => .node 0 [] []
  | .join i j => .node 1 [] [wire i,wire j]
  | .var k => Fin.elim0 k

def write (a : Algebra N) : List Bool → N
  | [] => a.zero
  | b :: s => a.pair (bit a b) (write a s)

theorem bits_nil : (wire .nil).bits = [false,false,false] := by
  simp [wire, Origin.Wire.bits, Origin.Wire.digits, Origin.Wire.unary]

theorem bits_pair (i j : Horn.Word) :
    (wire (.join i j)).bits =
    true :: false :: false :: true :: true :: false ::
      ((wire i).bits ++ (wire j).bits) := by
  rw [wire]
  simp [Origin.Wire.bits, Origin.Wire.digits, Origin.Wire.unary]

theorem concat_write (t : Tools a lt) (b c : List Bool) :
    a.apply₂ concat (write a b) (write a c) = write a (b ++ c) := by
  induction b with
  | nil => exact cat_zero t _
  | cons x b h => rw [write,cat_pair t,h]; rfl

theorem print_word (u : Horn.Word) :
    standard.app printTree (Test.encode u) = write standard (wire u).bits := by
  induction u with
  | var i => exact Fin.elim0 i
  | nil => rw [bits_nil]; exact print_zero standard
  | join i j hi hj =>
    rw [Test.encode,← pair_nat,print_pair actual,hi,hj,concat_write actual,bits_pair]
    rfl

end SetLogic.Preorder

/-! Use the defining equations at 0 and J to recover every input, both on standard
numbers and in an arbitrary Frame. This allows nonstandard lengths and yields a
primitive recursive test for the entire string. -/
namespace SetLogic.Preorder
open PR PR.Algebra
variable {N D : Type} {a : Algebra N} {lt : N → N → Prop}
    {M : Model D} {w : D} {m : Nat}

theorem frame (f : Frame M w) (x : Digits M w) :
    f.arithmetic.app parseTree (f.arithmetic.app printTree x) = x :=
  restore f.tools (frame_cat f _) (frame_stack f x)

theorem external (x : Nat) :
    standard.app parseTree (standard.app printTree x) = x :=
  restore actual (external_cat _) (external_stack x)

end SetLogic.Preorder
