module

public import IIR.Widths.EmptyType

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000
set_option maxHeartbeats 570000
namespace Annotated.Layered.Nova
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {w : Y → X}
  {i j l k : Nat} {A B C P n m r h ξ η x y z e v u t a b c s f g d o : Obj X}
open Annotated.Layered.Tall (falsehood)

section
class Vacuum where
  empty : Nat → Term → Term → Term

def blast [q : Vacuum] (j : Nat) (A e : Term) := q.empty j A e

class WithVacuum [Book] [Vacuum] : Prop where
  absurd : ∀ {X : Type} {E : Base X} {A e : Obj X} {j : Nat} [Fits j],
    Form E A j → TermAt E e (K falsehood) →
      TermAt E (fun x => blast j (A x) (e x)) A

theorem blastAt [Vacuum] [WithVacuum] [Fits j] (p : Form E A j) (q : TermAt E e (K falsehood)) :
    TermAt E (fun x => blast j (A x) (e x)) A :=
  WithVacuum.absurd p q

namespace Paid
scoped instance syntaxPaid : Vacuum := ⟨Tall.blast⟩
instance rulesPaid [Charged 0] : WithVacuum := ⟨Tall.blastAt⟩
end Paid

end

namespace Free

/-! In a book with room for a second data level, no charged level is
required. Keep the universe of fields strictly below that of the index. -/
def fork (A c : Term) := choose 2 (fn bool (U 2) fun _ => U 1) (unit 1) A c
def code (A : Term) := fn bool (U 1) (fork A)
def small (A e : Term) := transport 0 1 bool (code A) yes no e (star 1)

variable [Deep 1]
theorem readFork (p : Form E A 1) (q : Bit E x) :
    Form E (fun t => fork (A t) (x t)) 1 :=
  branchAt (univ E 1) (one E 1) p q

theorem smallAt (p : Form E A 1) (q : TermAt E e (K falsehood)) :
    TermAt E (fun x => small (A x) (e x)) A := by
  let d := bit E
  let k := readFork (p.wk d.drop) d.var
  let b := chooseType d k
  let l₀ := (letType d k (trueBit E)).thenEq (branchLeft (univ E 1) (one E 1) p)
  let l₁ := (letType d k (falseBit E)).thenEq (branchRight (univ E 1) (one E 1) p)
  exact (move d b (trueBit E) (falseBit E) q ((sole E 1).conv l₀.rev)).conv l₁

def args (j : Nat) (A : Term) : Params :=
  ⟨⟨.indexed 1,0,j⟩,unit 1,fn (unit 1) (U j) fun _ => A⟩
def unitMap := fn (unit 0) (unit 1) fun _ => star 1
def node (j : Nat) (A : Term) :=
  let p := args j A
  p.recField (unit 0) unitMap (fn (p.results (unit 0) unitMap) p.sig fun h =>
    p.stop (star 1) (app (unit 0) (fun y => p.output (val (unit 0) (unit 1) unitMap y)) h (star 0)))

def empty (j : Nat) (A e : Term) :=
  let p := args j A
  let k := node j A
  let S := p.family k
  p.readValue S (p.out k) (star 1) (small (p.item S (star 1)) e)

variable [Fits j]
omit [Deep 1] in
theorem nodeAt (p : Form E A j) :
    TermAt E (fun x => node j (A x))
      (sigTy ⟨.indexed 1,0,j⟩ (K (unit 1)) (simple (K (unit 1)) j A)) := by
  let d := Scheme.full 0 (one E 1) (constant (one E 1) p)
  let h := one E 0
  let m := funLam h (one E 1) (sole h.bind 1)
  let u := d.results h m
  let r := d.pull u.drop
  let y := one u.bind 0
  let idx := use (one y.bind 0) (one y.bind 1) ((m.pull u.drop).pull y.drop) y.var
  let v := applyTerm y ((r.pull y.drop).output idx) u.var (sole u.bind 0)
  let pt := use y (one u.bind 1) (m.pull u.drop) (sole u.bind 0)
  let l₀ := constBeta (one u.bind 1) pt (p.wk u.drop)
  let l₁ := constBeta (one u.bind 1) (sole u.bind 1) (p.wk u.drop)
  let s := r.stop (sole u.bind 1) (v.conv (l₀.thenEq l₁.rev))
  exact d.recField h m (funLam u d.sig s)

theorem emptyAt (p : Form E A j) (q : TermAt E e (K falsehood)) :
    TermAt E (fun x => empty j (A x) (e x)) A := by
  let d := Scheme.full 0 (one E 1) (constant (one E 1) p)
  let h := nodeAt p
  let u := sole E 1
  let t := (d.decoder h).serve u (smallAt (d.famAt h u) q)
  exact t.conv (constBeta (one E 1) u p)

scoped instance syntaxFree : Vacuum := ⟨empty⟩
instance rulesFree : WithVacuum := ⟨emptyAt⟩

end Free

end Annotated.Layered.Nova

end

/-! Ordinary layers have two ways to discharge the initial operations.
The choice of syntax depends only on the height bound. Neither proof of
availability changes the charged positions in the book. -/
namespace Annotated.Layered

class BottomRoom [Book] : Prop where
  available : Charged 0 ∨ Deep 1

namespace BottomRoom
variable [b : Book]

instance paid [c : Charged 0] : BottomRoom := ⟨.inl c⟩
instance spare [d : Deep 1] : BottomRoom := ⟨.inr d⟩

omit b in
theorem ledgerRoom {k n : Nat} (h : 0 < n ∨ 0 < k) :
    @BottomRoom (ledger k n) := by
  letI := ledger k n
  rcases h with u | u
  · exact ⟨.inl ⟨u⟩⟩
  · exact ⟨.inr ⟨show 1 + 2 ≤ k + 2 by omega⟩⟩

variable {α : Type}

/-- Height two uses the charged decoder. At height three and above use
the spare data level, even when a charge is also available. -/
def select (atTwo withSpare : α) : α :=
  if 3 ≤ b.cap then withSpare else atTwo

theorem certify [BottomRoom] (P : α → Prop) {atTwo withSpare : α}
    (small : Charged 0 → P atTwo) (large : Deep 1 → P withSpare) :
    P (select atTwo withSpare) := by
  unfold select
  split
  · exact large ⟨by assumption⟩
  · exact small (available.resolve_right (fun p => by exact ‹¬3 ≤ b.cap› p.height))

open Annotated.Write hiding U
open Annotated.Layered.Script

abbrev vacuum : Nova.Vacuum := select Nova.Paid.syntaxPaid Nova.Free.syntaxFree

theorem valid [BottomRoom] : @Nova.WithVacuum b vacuum :=
  certify (@Nova.WithVacuum b) (@Nova.Paid.rulesPaid b) (@Nova.Free.rulesFree b)

def blast (j : Nat) (A e : Term) := vacuum.empty j A e

theorem blastAt [BottomRoom] {X : Type} {E : Base X} {A e : Obj X}
    {j : Nat} [Fits j] (p : Form E A j) (q : TermAt E e (K Tall.falsehood)) :
    TermAt E (fun x => blast j (A x) (e x)) A :=
  valid.absurd p q

end BottomRoom

end Annotated.Layered
