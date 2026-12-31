module

public import IIR.Height.Corollaries

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
namespace Annotated.Layered.Mahlo.ObjectTrees.Free
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {R : Base Z}
    {m : Y → X} {i j l : Nat} {V W A B a b u v f g t x y z P Q : Obj X} {H : Handler X}

section
/-! Keep the original node payload as a label on a tree of the same level.
No extra data family or additional charge is required. -/
class Positive (i : Nat) : Prop where
  pos : 0 < i

instance (k : Nat) : Positive (k+1) := ⟨Nat.zero_lt_succ k⟩

variable [Recipes] [WithTrees]

theorem onLevel [Deep i] [Positive i] (p : Canopy.FamilyOf E i A B) :
    Canopy.Realization E i A B := by
  cases i with
  | zero => exact (Nat.lt_irrefl _ (Positive.pos (i := 0))).elim
  | succ k =>
    letI : Deep k := ⟨Nat.le_of_succ_le (Deep.height (n := k+1))⟩
    exact WithTrees.realize p

def shape (i : Nat) (A B : Obj X) :=
  funOf (cargo i A B) (hold (U i))
    (see i (next A) (next B) (top i (next A) (next B) Prod.snd))

def spread (i : Nat) (A B : Obj X) := Canopy.treeOf i (cargo i A B) (shape i A B)
def insert (i : Nat) (A B : Obj X) : Handler X :=
  fun q a b t => Canopy.sup i (cargo i A B) (shape i A B) (make i A B (hold a) (hold b)) (hold t) q
def encode (i : Nat) (A B : Obj X) :=
  ObjectTrees.iterate i i A B (spread i A B) (insert i A B)

variable [WithW] [Deep i] (p : FamilyOf E i A B)
include p

omit [Recipes] [WithTrees] in
theorem labels : Canopy.FamilyOf E i (cargo i A B) (shape i A B) := by
  let h := p.incoming
  let l := p.pull h.drop
  exact ⟨h,chooseType h (l.field (l.root h.var))⟩

omit [Recipes] [WithTrees] in
theorem branchAt (r : TermAt E x (cargo i A B)) :
    Same E (see i (cargo i A B) (shape i A B) x) (see i A B (top i A B x)) i := by
  let h := p.incoming
  let l := p.pull h.drop
  exact letType h (l.field (l.root h.var)) r

variable (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
include a₀ b₀

omit [Recipes] [WithTrees] in
theorem atLabel :
    Same E (see i (cargo i A B) (shape i A B) (make i A B a b)) (see i A B a) i :=
  (branchAt p (p.packed a₀ b₀)).thenEq
    (imageSame p.base p.fibers (p.root (p.packed a₀ b₀)) (p.pair.beta₁ a₀ (p.packAt a₀ b₀)))

omit a₀ b₀ in
theorem mirror [Positive i] : Canopy.Realization E i (cargo i A B) (shape i A B) :=
  onLevel (labels p)

end

section
variable {C D F g₀ : Obj X} {k : Nat}

theorem chainAt (a₀ : Form E A i) (b₀ : Form E B j) (c₀ : Form E V l)
    (u₀ : TermAt E u (line B V)) (v₀ : TermAt E v (line A B)) :
    TermAt E (chain A B V u v) (line A V) := by
  let h := a₀.drop
  exact funLam a₀ c₀ (use (b₀.wk h) (c₀.wk h) (u₀.pull h)
    (use (a₀.wk h) (b₀.wk h) (v₀.pull h) a₀.var))

theorem chainBeta (a₀ : Form E A i) (b₀ : Form E B j) (c₀ : Form E V l)
    (u₀ : TermAt E u (line B V)) (v₀ : TermAt E v (line A B)) (x₀ : TermAt E x A) :
    EqAt E (Script.call A V (chain A B V u v) x)
      (Script.call B V u (Script.call A B v x)) V := by
  let h := a₀.drop
  exact Script.beta a₀ (c₀.wk h) (use (b₀.wk h) (c₀.wk h) (u₀.pull h)
    (use (a₀.wk h) (b₀.wk h) (v₀.pull h) a₀.var)) x₀

theorem combine (a₀ : Same E A F i) (b₀ : Form E B j) (c₀ : Form E C k)
    (d₀ : Form E V l) (u₀ : TermAt E u (line C V)) (v₀ : TermAt E v (line B C))
    (g₀ : TermAt E g (line A B)) :
    EqAt E (chain A B V (chain B C V u v) g)
      (Canopy.chain F C V u (chain A B C v g)) (line A V) := by
  let a : Form E A i := a₀.first
  let h := a.drop
  let x₀ := use (a.wk h) (b₀.wk h) (g₀.pull h) a.var
  let z := chainBeta (b₀.wk h) (c₀.wk h) (d₀.wk h) (u₀.pull h) (v₀.pull h) x₀
  let w := chainBeta (a.wk h) (b₀.wk h) (c₀.wk h) (v₀.pull h) (g₀.pull h) a.var
  let j₀ := arrowAlong (a₀.pull h) (c₀.wk h).same
    ((chainAt a b₀ c₀ v₀ g₀).pull h).same a.var.same
  let t := w.rev.thenEq j₀
  let q := arrowEq (c₀.wk h) (d₀.wk h) (u₀.pull h).same t.first t
  exact lambdaAlong a₀ (d₀.wk h).same (z.thenEq q)

end

section
variable [Recipes] [WithTrees] [WithW] [Deep i] [Positive i]
    (p : FamilyOf E i A B)
include p

theorem step : Step E i A B (spread i A B) (insert i A B) := by
  intro Y L m a b t r a₀ b₀ t₀
  let k := p.pull r
  let q := mirror k
  exact q.cons (k.packed a₀ b₀) (t₀.conv (funEq (k.field a₀) (atLabel k a₀ b₀).rev q.tree.same))

theorem encoded : TermAt E (encode i A B) (line (treeOf i A B) (spread i A B)) :=
  p.iterates (mirror p).tree (step p)

def append (i : Nat) (A B a b : Obj X) :=
  chain (see i A B a) (treeOf i A B) (spread i A B) (encode i A B) b

variable (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
include a₀ b₀

theorem encodedBeta :
    EqAt E (Script.call (treeOf i A B) (spread i A B) (encode i A B) (sup i A B a b))
      (Canopy.sup i (cargo i A B) (shape i A B) (make i A B a b) (append i A B a b))
      (spread i A B) :=
  p.iteratesBeta (mirror p).tree (step p) a₀ b₀

theorem atAppend :
    TermAt E (append i A B a b)
      (Canopy.branch i (cargo i A B) (shape i A B) (make i A B a b)) := by
  let h := p.field a₀
  let k := h.drop
  let s := (mirror p).tree
  let x := use (h.wk k) (p.tree.wk k) (b₀.pull k) h.var
  let y := use (p.tree.wk k) (s.wk k) ((encoded p).pull k) x
  exact (funLam h s y).conv (funEq h (atLabel p a₀ b₀).rev s.same)

end

section
def retell (i : Nat) (A B : Obj X) (H : Handler X) : Handler X :=
  fun q r _ t => H q (top i A B (hold r) q) (down i A B (hold r) q) t

variable [WithW] [Deep i] (p : FamilyOf E i A B) (v₀ : Form E V l)
    (c : Step E i A B V H)
include p c v₀

theorem instruction [Recipes] : Canopy.Step E i (cargo i A B) (shape i A B) V (retell i A B H) := by
  intro Y L m a b t r a₀ _ t₀
  let k := p.pull r
  let d := branchAt k a₀
  exact c r (k.root a₀) (k.below a₀) (t₀.conv (funEq d.first d (v₀.wk r).same))

theorem retold {y : Obj X} (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
    (e : EqAt E t y (line (see i A B a) V)) :
    EqAt E (applied H a b t) (applied H (top i A B (make i A B a b))
      (down i A B (make i A B a b)) y) V := by
  let t₀ := p.packed a₀ b₀
  let s := (reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more p.base a₀ (p.root t₀)
    (p.pair.beta₁ a₀ (p.packAt a₀ b₀)).rev
  let u := s.more p.second b₀ (p.below t₀) (p.unpackChild a₀ b₀).rev
  let r := p.base.drop.comp p.second.drop
  let d := funSpace ((p.pull r).field (p.base.var.pull p.second.drop)) (v₀.wk r)
  let v := u.more d e.first (e.second.conv (u.atType d)) e
  let n := r.comp d.drop
  exact v.onValue (v₀.wk n) (c n ((p.base.var.pull p.second.drop).pull d.drop)
    (p.second.var.pull d.drop) d.var)

end

section
/-! At every nonzero data level the ordinary W can iterate into
any allowed result type. The children argument is retained literally. -/
variable [Recipes]

def read (i l : Nat) (A B V : Obj X) (H : Handler X) :=
  Canopy.iterate i l (cargo i A B) (shape i A B) V (retell i A B H)
def iterate (i l : Nat) (A B V : Obj X) (H : Handler X) :=
  chain (treeOf i A B) (spread i A B) V (read i l A B V H) (encode i A B)

variable [WithTrees] [WithW] [Deep i] [Positive i] [Layered.Fits l]
    (p : FamilyOf E i A B) (v₀ : Form E V l) (c : Step E i A B V H)
include p v₀ c

theorem reader :
    TermAt E (read i l A B V H) (line (spread i A B) V) :=
  (mirror p).iterates v₀ (instruction p v₀ c)

theorem iterates :
    TermAt E (iterate i l A B V H) (line (treeOf i A B) V) :=
  chainAt p.tree (mirror p).tree v₀ (reader p v₀ c) (encoded p)

theorem enter (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (Script.call (treeOf i A B) V (iterate i l A B V H) (sup i A B a b))
      (Script.call (spread i A B) V (read i l A B V H)
        (Canopy.sup i (cargo i A B) (shape i A B) (make i A B a b) (append i A B a b))) V := by
  let r := mirror p
  let d := reader p v₀ c
  let u := chainBeta p.tree r.tree v₀ d (encoded p) (p.cons a₀ b₀)
  let q := encodedBeta p a₀ b₀
  exact u.thenEq (arrowEq r.tree v₀ d.same q.first q)

def after (i l : Nat) (A B V : Obj X) (H : Handler X) (a b : Obj X) :=
  Canopy.chain (see i (cargo i A B) (shape i A B) (make i A B a b))
    (spread i A B) V (read i l A B V H) (append i A B a b)

omit [Book] [Recipes] [WithTrees] [WithW] [Deep i] [Positive i] [Layered.Fits l] p v₀ c in
theorem shaped (i : Nat) (A B : Obj X) (H : Handler X) (a b t : Obj X) :
    applied (retell i A B H) a b t =
      applied H (top i A B a) (down i A B a) t := rfl

theorem leave (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (Script.call (spread i A B) V (read i l A B V H)
        (Canopy.sup i (cargo i A B) (shape i A B) (make i A B a b) (append i A B a b)))
      (applied H (top i A B (make i A B a b)) (down i A B (make i A B a b))
        (after i l A B V H a b)) V :=
  changedRight ((mirror p).iteratesBeta v₀ (instruction p v₀ c) (p.packed a₀ b₀) (atAppend p a₀ b₀))
    (shaped i A B H _ _ _)

theorem finish (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (applied H a b (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b))
      (applied H (top i A B (make i A B a b)) (down i A B (make i A B a b))
        (after i l A B V H a b)) V := by
  have u : EqAt E (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b)
      (after i l A B V H a b) (line (see i A B a) V) :=
    combine (atLabel p a₀ b₀).rev p.tree (mirror p).tree v₀ (reader p v₀ c) (encoded p) b₀
  exact retold p v₀ c a₀ b₀ u

theorem iteratesBeta (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (Script.call (treeOf i A B) V (iterate i l A B V H) (sup i A B a b))
      (applied H a b (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b)) V :=
  (enter p v₀ c a₀ b₀).thenEq ((leave p v₀ c a₀ b₀).thenEq (finish p v₀ c a₀ b₀).rev)

end

end Annotated.Layered.Mahlo.ObjectTrees.Free

end

section
set_option maxHeartbeats 520000
set_option maxRecDepth 3200
namespace Annotated.Layered.Mahlo.ObjectTrees.Free.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Tableau
open Canopy (Recipes WithTrees)
open Place (side sideAt chooseSide)
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
    {m : Y → X} {i j l : Nat} {V W L A B a b u v f g t x y z P Q : Obj X}

section
def label (i : Nat) (L : Obj X) := Couple.pairType i 0 L (hold Write.bool)
def named (i : Nat) (L x k : Obj X) := Couple.pair i 0 L (hold Write.bool) x k
def letter (i : Nat) (L a : Obj X) := Couple.left i 0 L (hold Write.bool) a
def flag (i : Nat) (L a : Obj X) := Couple.right i 0 L (hold Write.bool) a
def chooseArity (i : Nat) (A b : Obj X) :=
  see i (hold Write.bool) (either i A (void i)) b
def width (i : Nat) (L A a : Obj X) :=
  chooseArity i (see i L A (letter i L a)) (flag i L a)
def arity (i : Nat) (L A : Obj X) :=
  funOf (label i L) (hold (U i)) (width i (next L) (next A) Prod.snd)
def codes (i : Nat) (L A : Obj X) :=
  treeOf i (label i L) (arity i L A)

variable [Deep i]

theorem arityType (h : Form E A i) (b₀ : TermAt E b (hold Write.bool)) :
    Form E (chooseArity i A b) i :=
  mapType (bit E) (Mahlo.branchType h (voidType E i)) b₀

variable (h : FamilyOf E i L A)
include h

theorem labelAt : Form E (label i L) i :=
  (Couple.form h.base (bit E)).level (Nat.max_zero i)

theorem namedAt (x₀ : TermAt E x L) (b₀ : TermAt E b (hold Write.bool)) :
    TermAt E (named i L x b) (label i L) :=
  Couple.pack h.base (bit E) x₀ b₀

theorem letterAt (a₀ : TermAt E a (label i L)) : TermAt E (letter i L a) L :=
  Couple.inside h.base (bit E) a₀

theorem flagAt (a₀ : TermAt E a (label i L)) : TermAt E (flag i L a) (hold Write.bool) :=
  Couple.outside h.base (bit E) a₀

theorem widthAt (a₀ : TermAt E a (label i L)) : Form E (width i L A a) i :=
  arityType (h.field (letterAt h a₀)) (flagAt h a₀)

theorem plan : FamilyOf E i (label i L) (arity i L A) :=
  let w := labelAt h
  ⟨w,chooseType w (widthAt (h.pull w.drop) w.var)⟩

theorem codesAt [WithW] : Form E (codes i L A) i := (plan h).tree

theorem widthEq (a₀ : TermAt E a (label i L)) :
    Same E (see i (label i L) (arity i L A) a) (width i L A a) i :=
  let w := labelAt h
  letType w (widthAt (h.pull w.drop) w.var) a₀

end

section
def atom (i : Nat) (L A x : Obj X) :=
  sup i (label i L) (arity i L A) (named i L x (side false))
    (VTree.trivialize i i (codes i L A))

def sum (i : Nat) (L A x g : Obj X) :=
  sup i (label i L) (arity i L A) (named i L x (side true)) g

variable [Deep i]

theorem arityAlong (h : Same E A B i) (e : EqAt E a b (hold Write.bool)) :
    Same E (chooseArity i A a) (chooseArity i B b) i := by
  let k := univ E i
  have q : Form k.bind Prod.snd i := k.var
  exact (imageSame (bit E) (Mahlo.branchType h.first (voidType E i)) e.first e).thenEq
    (sameBody k ((univ E i).wk k.drop)
      (arityType q (e.second.pull k.drop)) h.first h.second h)

variable (h : FamilyOf E i L A)
include h

theorem diff (x₀ : TermAt E x L) (b₀ : TermAt E b (hold Write.bool)) :
    Same E (see i (label i L) (arity i L A) (named i L x b))
      (chooseArity i (see i L A x) b) i :=
  (widthEq h (namedAt h x₀ b₀)).thenEq
    (arityAlong
      (imageSame h.base h.fibers (letterAt h (namedAt h x₀ b₀)) (Couple.first h.base (bit E) x₀ b₀))
      (Couple.last h.base (bit E) x₀ b₀))

theorem atomArity (x₀ : TermAt E x L) :
    Same E (see i (label i L) (arity i L A) (named i L x (side false))) (void i) i :=
  (diff h x₀ (falseBit E)).thenEq (chooseSide (h.field x₀) (voidType E i) false)

theorem sumArity (x₀ : TermAt E x L) :
    Same E (see i (label i L) (arity i L A) (named i L x (side true))) (see i L A x) i :=
  (diff h x₀ (trueBit E)).thenEq (chooseSide (h.field x₀) (voidType E i) true)

variable [WithW]
theorem barren (x₀ : TermAt E x L) :
    TermAt E (VTree.trivialize i i (codes i L A))
      (branch i (label i L) (arity i L A) (named i L x (side false))) :=
  (VTree.trivializeAt i (codesAt h)).conv
    (funEq (voidType E i) (atomArity h x₀).rev (codesAt h).same)

theorem filled (x₀ : TermAt E x L) (g₀ : TermAt E g (line (see i L A x) (codes i L A))) :
    TermAt E g (branch i (label i L) (arity i L A) (named i L x (side true))) :=
  g₀.conv (funEq (h.field x₀) (sumArity h x₀).rev (codesAt h).same)

theorem atomAt (x₀ : TermAt E x L) : TermAt E (atom i L A x) (codes i L A) :=
  (plan h).cons (namedAt h x₀ (falseBit E)) (barren h x₀)

theorem sumAt (x₀ : TermAt E x L) (g₀ : TermAt E g (line (see i L A x) (codes i L A))) :
    TermAt E (sum i L A x g) (codes i L A) :=
  (plan h).cons (namedAt h x₀ (trueBit E)) (filled h x₀ g₀)

end

section
/-! The arity flag chooses the type of the recursive results.
Labels of both arrows are part of the syntax. -/
def operation (i : Nat) (A b : Obj X) :=
  line (family i (chooseArity i A b)) (hold (U i))

def firstCase (i : Nat) (A : Obj X) :=
  funOf (family i (void i)) (hold (U i)) (next A)

def secondCase (i : Nat) (A : Obj X) :=
  funOf (family i A) (hold (U i)) (sumOf i (next A) Prod.snd)

abbrev roof (i : Nat) := max (max i (i+1)) (i+1)
def choose (i : Nat) (A b : Obj X) : Obj X := fun x =>
  Script.choose (roof i)
    (funOf (hold Write.bool) (hold (U (roof i))) (operation i (next A) Prod.snd) x)
    (secondCase i A x) (firstCase i A x) (b x)

def invoke (i : Nat) (A b t : Obj X) :=
  Script.call (family i (chooseArity i A b)) (hold (U i)) (choose i A b) t

def step (i : Nat) (L A : Obj X) : Handler X := fun q a _ t =>
  invoke i (see i L A (letter i L (hold a))) (flag i L (hold a)) (hold t) q

variable [Deep i] (h : Form E A i)
include h

theorem opAt (b₀ : TermAt E b (hold Write.bool)) :
    Form E (operation i A b) (roof i) :=
  funSpace (funSpace (arityType h b₀) (univ E i)) (univ E i)

theorem firstAt :
    TermAt E (firstCase i A) (line (family i (void i)) (hold (U i))) :=
  let t := funSpace (voidType E i) (univ E i)
  funLam t (univ E i) (h.wk t.drop)

theorem secondAt :
    TermAt E (secondCase i A) (line (family i A) (hold (U i))) :=
  let t := funSpace h (univ E i)
  funLam t (univ E i) (sumWell (h.wk t.drop) t.var)

theorem firstOp : TermAt E (firstCase i A) (operation i A (side false)) :=
  let u := univ E i
  let v := voidType E i
  (firstAt h).conv (funEq (funSpace v u)
    (funEq v (chooseSide h v false).rev u.same) u.same)

theorem secondOp : TermAt E (secondCase i A) (operation i A (side true)) :=
  let u := univ E i
  (secondAt h).conv (funEq (funSpace h u)
    (funEq h (chooseSide h (voidType E i) true).rev u.same) u.same)

theorem chooseAt (b₀ : TermAt E b (hold Write.bool)) :
    TermAt E (choose i A b) (operation i A b) := by
  let B := bit E
  let d := opAt (h.wk B.drop) B.var
  exact (byBit (chooseType B d) ((secondOp h).conv (letType B d (trueBit E)).rev)
    ((firstOp h).conv (letType B d (falseBit E)).rev) b₀).conv (letType B d b₀)

theorem chooseEq (r : Bool) :
    EqAt E (choose i A (side r)) (if r then secondCase i A else firstCase i A)
      (operation i A (side r)) := by
  let B := bit E
  let d := opAt (h.wk B.drop) B.var
  exact (bitBeta (chooseType B d) ((secondOp h).conv (letType B d (trueBit E)).rev)
    ((firstOp h).conv (letType B d (falseBit E)).rev) r).conv (letType B d (sideAt E r))

theorem invokeAt (b₀ : TermAt E b (hold Write.bool))
    (t₀ : TermAt E t (family i (chooseArity i A b))) : Form E (invoke i A b t) i :=
  use (funSpace (arityType h b₀) (univ E i)) (univ E i) (chooseAt h b₀) t₀

end

section
variable [Deep i]

theorem opEq (h : Same E A B i) (e : EqAt E a b (hold Write.bool)) :
    Same E (operation i A a) (operation i B b) (roof i) :=
  let k := univ E i
  funEq (funSpace (arityType h.first e.first) k) (funEq (arityType h.first e.first)
    (arityAlong h e) k.same) k.same

theorem chooseAlong (h : Same E A B i) (e : EqAt E a b (hold Write.bool)) :
    EqAt E (choose i A a) (choose i B b) (operation i A a) := by
  let k := bit E
  let p := univ E i
  have q : Form p.bind Prod.snd i := p.var
  let s := sameBody k (opAt (h.first.pull k.drop) k.var)
    (chooseAt (h.first.pull k.drop) k.var) e.first e.second e
  let t := sameBody p (opAt q (e.second.pull p.drop)) (chooseAt q (e.second.pull p.drop))
    h.first h.second h
  exact s.thenEq (t.conv (opEq h.first.same e).rev)

theorem invokeAlong (h : Same E A B i) (e : EqAt E a b (hold Write.bool))
    (t₀ : TermAt E t (family i (chooseArity i A a))) :
    Same E (invoke i A a t) (invoke i B b t) i :=
  let k := univ E i
  arrowAlong (funEq (arityType h.first e.first) (arityAlong h e) k.same)
    k.same (chooseAlong h e) t₀.same

theorem unTag (h : Form E A i) (r : Bool) (t₀ : TermAt E t (family i (chooseArity i A (side r)))) :
    Same E (invoke i A (side r) t)
      (Script.call (family i (if r then A else void i)) (hold (U i))
        (if r then secondCase i A else firstCase i A) t) i :=
  let k := univ E i
  let a := arityType h (sideAt E r)
  arrowAlong (funEq a (chooseSide h (voidType E i) r) k.same) k.same (chooseEq h r) t₀.same

theorem atFirst (h : Form E A i) (t₀ : TermAt E t (family i (chooseArity i A (side false)))) :
    Same E (invoke i A (side false) t) A i := by
  let k := univ E i
  let v := voidType E i
  let u := funSpace v k
  let q := t₀.conv (funEq (arityType h (falseBit E)) (chooseSide h v false) k.same)
  exact (unTag h false t₀).thenEq (beta u (k.wk u.drop) (h.wk u.drop) q)

theorem atSecond (h : Form E A i) (t₀ : TermAt E t (family i (chooseArity i A (side true)))) :
    Same E (invoke i A (side true) t) (sumOf i A t) i := by
  let k := univ E i
  let u := funSpace h k
  let q := t₀.conv (funEq (arityType h (trueBit E)) (chooseSide h (voidType E i) true) k.same)
  exact (unTag h true t₀).thenEq (beta u (k.wk u.drop) (sumWell (h.wk u.drop) u.var) q)

end

end Annotated.Layered.Mahlo.ObjectTrees.Free.Width

end

section
/-! The extra room at the bottom is a single explicit height inequality.
At a positive data level the codomain may use the terminal universe. -/
set_option maxRecDepth 3000
namespace Annotated.Layered.Zero
open Annotated.Layered.Mahlo Annotated.Layered.Mahlo.ObjectTrees
open Annotated.Write hiding U
open Annotated.Layered.Script

class Slot [Book] (i j : Nat) : Prop where
  zero : i = 0 → Deep j
abbrev Up [Book] (i : Nat) := Slot i (i+1)

variable [k : Book] {X : Type} {E : Base X}
theorem room [d : Deep 1] (i : Nat) : Up i :=
  ⟨fun h => by subst i; exact d⟩

/-- At a positive level the alternative iterator admits every result
level that fits in the book. At zero, a genuine spare level is required. -/
instance positive {i l : Nat} [p : ObjectTrees.Free.Positive i] : Slot i l :=
  ⟨fun h => (Nat.ne_of_gt p.pos h).elim⟩

variable {i l : Nat} {V A B a b : Obj X} {H : Handler X} [Canopy.Recipes]
def iterate (i l : Nat) (A B V : Obj X) (H : Handler X) : Obj X :=
  fun x => if i = 0 then ObjectTrees.iterate i l A B V H x else Free.iterate i l A B V H x

variable [Canopy.WithTrees] [WithW] [Deep i] [Slot i l] [Fits l]
    (p : FamilyOf E i A B) (v₀ : Form E V l) (c : Step E i A B V H)
include p v₀ c

theorem iterates :
    TermAt E (iterate i l A B V H) (line (treeOf i A B) V) := by
  cases i with
  | zero =>
    letI : Deep l := Slot.zero (i:=0) rfl
    exact p.iterates v₀ c
  | succ i => exact Free.iterates p v₀ c

theorem iteratesBeta (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (Script.call (treeOf i A B) V (iterate i l A B V H) (sup i A B a b))
      (applied H a b (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b)) V := by
  cases i with
  | zero =>
    letI : Deep l := Slot.zero (i:=0) rfl
    exact p.iteratesBeta v₀ c a₀ b₀
  | succ i => exact Free.iteratesBeta p v₀ c a₀ b₀

end Annotated.Layered.Zero

end

set_option maxHeartbeats 520000
set_option maxRecDepth 3200
namespace Annotated.Layered.Mahlo.ObjectTrees.Free.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Tableau
open Canopy (Recipes WithTrees)
open Place (side sideAt chooseSide)
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
    {m : Y → X} {i j l : Nat} {V W L A B a b u v f g t x y z P Q : Obj X}
variable [Recipes]

def decodes (i : Nat) (L A : Obj X) :=
  Annotated.Layered.Zero.iterate i (i+1) (label i L) (arity i L A) (hold (U i)) (step i L A)
def value (i : Nat) (L A u : Obj X) :=
  see i (codes i L A) (decodes i L A) u
def familyAt (i : Nat) (L A D f : Obj X) :=
  ObjectTrees.chain D (codes i L A) (hold (U i)) (decodes i L A) f
def total (i : Nat) (L A D f : Obj X) :=
  sumOf i D (familyAt i L A D f)

variable [Deep i] (h : FamilyOf E i L A)
include h

omit [Recipes] in
theorem stepAt : Step E i (label i L) (arity i L A) (hold (U i)) (step i L A) := by
  intro Y F m a b t r k _ q
  let p := h.pull r
  let e := widthEq p k
  exact invokeAt (p.field (letterAt p k)) (flagAt p k)
    (q.conv (funEq e.first e (univ F i).same))

variable [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]

theorem decodesAt : TermAt E (decodes i L A) (family i (codes i L A)) :=
  Annotated.Layered.Zero.iterates (plan h) (univ E i) (stepAt h)

theorem values : FamilyOf E i (codes i L A) (decodes i L A) := ⟨codesAt h,decodesAt h⟩

theorem getAt (u₀ : TermAt E u (codes i L A)) : Form E (value i L A u) i :=
  (values h).field u₀

variable {D : Obj X}

theorem over (d₀ : Form E D i) (f₀ : TermAt E f (line D (codes i L A))) :
    TermAt E (familyAt i L A D f) (family i D) :=
  chainAt d₀ (codesAt h) (univ E i) (decodesAt h) f₀

theorem overEq (d₀ : Form E D i) (f₀ : TermAt E f (line D (codes i L A)))
    (x₀ : TermAt E x D) :
    Same E (see i D (familyAt i L A D f) x) (value i L A (Script.call D (codes i L A) f x)) i :=
  chainBeta d₀ (codesAt h) (univ E i) (decodesAt h) f₀ x₀

theorem totalAt (d₀ : Form E D i) (f₀ : TermAt E f (line D (codes i L A))) :
    Form E (total i L A D f) i :=
  sumWell d₀ (over h d₀ f₀)

theorem switchAt (c : Same E D V i) (f₀ : TermAt E f (line D (codes i L A))) :
    EqAt E (familyAt i L A D f) (familyAt i L A V f) (family i D) := by
  have d₀ : Form E D i := c.first
  let r := d₀.drop
  let s := arrowAlong (c.pull r) ((codesAt h).wk r).same (f₀.pull r).same d₀.var.same
  let t := arrowEq ((codesAt h).wk r) (univ _ i) ((decodesAt h).pull r).same s.first s
  exact lambdaAlong c (univ _ i).same t

end Annotated.Layered.Mahlo.ObjectTrees.Free.Width
