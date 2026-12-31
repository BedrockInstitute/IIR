module

public import IIR.Induction.ClosedQueries
public import IIR.Trees.Elimination

@[expose] public section

set_option autoImplicit false

/-! A beta step of the method initially has the labels of the signature
fold. Move both labels to those of the decoded tag. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X : Type} {E : Base X}
  {b a f g n m h : Obj X} {l : Nat} {D : Family X} {z : Obj X} {s : Success X}

def actOn (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (f h : Obj X) :=
  call (Reason l D (K signature) f) (value l D (root f)) (detail l D z s f) h

namespace Course
variable (c : Course E l D z s)
include c

theorem useWorker (t : Tagged E f) (j : TermAt E h (Reason l D (K signature) f)) :
    EqAt E (call (Reason l D (K signature) f) (value l D (root f))
      (serves plain.r l (K plain.I) (K plain.O) (K signature) (pred l D)
        (worker l D z s) (K (star 0)) f) h)
      (actOn l D z s f h) (fill D (root f)) := by
  let u := t.conv (chooseShape E).rev
  let a := shape (sig E)
  let q := c.pull a.drop
  let r := beta a (q.methodType a.var) (q.fullAt (a.var.conv (chooseShape _))) u
  let d := reason c.motive (sig E) u
  let v := mapType (nat E) (chooseType (nat E) c.motive) (roll t)
  exact (arrowEq d v r j j.same).conv (letType (nat E) c.motive (roll t))

theorem atTag (p : Bit E b) (t : TermAt E f (Input b))
    (j : TermAt E h (Reason l D (K signature) (tag b f))) :
    EqAt E (actOn l D z s (tag b f) h)
      (call (Demand l D b f) (fill D (reconstruct b f)) (detail l D z s (tag b f)) h)
      (fill D (reconstruct b f)) := by
  let u := explicitDemand c.motive p t
  let v := letType (nat E) c.motive (assemble p t)
  exact (arrowAlong u v (c.fullAt (toTag p t)).same j.same).conv v

end Course

end Annotated.Script.Arithmetic

/-! The child abscissa and the recursive output have two different
projection labels. Each relabelling uses its own judgmental equation. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X : Type} {E : Base X}
  {b a f g n m h : Obj X} {l : Nat} {D : Family X} {z : Obj X} {s : Success X}

def delivered (l : Nat) (D : Family X) (g f : Obj X) : Obj X :=
  fun x => lam (unit 0) (fun y => value l D (fun _ => val (unit 0) ℕᵢ (positions f x) y) x)
    fun y => applied l D g (fun _ => val (unit 0) ℕᵢ (positions f x) y) x

def childAt (f : Obj X) : Obj X := call (K (unit 0)) (K ℕᵢ) (positions f) (K (star 0))

theorem actualChild (r : Record E f) : Num E (childAt f) :=
  use (one _ 0) (nat E) (poses r) (sole E 0)

theorem childChange (r : Record E f) : EqAt E (childAt f) (lookup f) (K ℕᵢ) :=
  arrowEq (one _ 0) (nat E) ((innerCast E).fstEq r) (sole _ 0) (sole _ 0).same

def firstAnswer (l : Nat) (D : Family X) (f g : Obj X) : Obj X :=
  fun x => (times l l (gain D f x) (unit l)).fst (g x)

namespace Course
variable (c : Course E l D z s)
include c

theorem receive (r : Record E f) :
    TermAt E (delivered l D (runNat l D z s) f) (raw l D f) := by
  let h := one E 0
  let b := use (one _ 0) (nat _) ((poses r).pull h.drop) h.var
  let k := chooseType (nat E) c.motive
  let m := mapType (nat h.bind) (k.pull h.drop) b
  exact lambda h m ((problem (reindex c.motive h.drop)).get (c.full.pull h.drop) (sole _ 0) b)

theorem applyAnswer (r : Record E f)
    (e : EqAt E (firstAnswer l D f g) (delivered l D (runNat l D z s) f) (raw l D f)) :
    EqAt E (earned l D f g)
      (applied l D (runNat l D z s) (childAt f)) (value l D (childAt f)) := by
  let h := one E 0
  let k := project (functions E) h r
  let b := use (one _ 0) (nat _) ((poses r).pull h.drop) h.var
  let j := use (one _ 0) (nat _) (k.pull h.drop) h.var
  let w := reindex c.motive h.drop
  let v := arrowEq (one _ 0) (nat _) (((innerCast E).fstEq r).pull h.drop) h.var h.var.same
  let d := (letType (nat _) w b).thenEq (sameFill (nat _) w b j v)
  let y := applyAlong h.same d e.rev (sole E 0).same
  let q := (problem w).get (c.full.pull h.drop) (sole _ 0) b
  exact y.rev.thenEq (beta h d.first q (sole _ 0))

theorem reachChild (r : Record E f)
    (e : EqAt E (firstAnswer l D f g) (delivered l D (runNat l D z s) f) (raw l D f)) :
    EqAt E (earned l D f g)
      (applied l D (runNat l D z s) (lookup f)) (fill D (lookup f)) := by
  let k := chooseType (nat E) c.motive
  let w := mapType (nat (nat E).bind) (k.pull (nat E).drop) (nat E).var
  let a := applyEq (nat E) w c.full.same (actualChild r) (childChange r)
  let u := imageSame (nat E) k (actualChild r) (childChange r)
  exact ((c.applyAnswer r e).thenEq a).conv (u.thenEq (letType (nat E) c.motive (getChild r)))

theorem congruent (q : Num E m) (_t : Num E n) (e : EqAt E m n (K ℕᵢ)) :
    EqAt E (applied l D (runNat l D z s) m)
      (applied l D (runNat l D z s) n) (fill D m) := by
  let k := chooseType (nat E) c.motive
  let w := mapType (nat (nat E).bind) (k.pull (nat E).drop) (nat E).var
  exact (applyEq (nat E) w c.full.same q e).conv (letType (nat E) c.motive q)

end Course

end Annotated.Script.Arithmetic

/-! A recursive map returns a pair whose first answer is the recursive
value itself. The second component retains the terminal action. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X : Type} {E : Base X}
  {b a f g n m h : Obj X} {l : Nat} {D : Family X} {z : Obj X} {s : Success X}

def sent (i l : Nat) (D : Family X) (g f h : Obj X) : Obj X :=
  fun x => (times i i (raw l D f x) (fieldResult l D f x)).pair
    (delivered l D g f x) (h x)

namespace Course
variable (c : Course E l D z s)
include c

theorem takeFirst (t : TermAt E f (K (entry no)))
    (k : TermAt E a (Demand l D (K no) f))
    (j : TermAt E h (fieldResult l D f))
    (e : EqAt E a (sent (max 0 l) l D (runNat l D z s) f h)
      (Reason l D (K branch) f)) :
    EqAt E (firstAnswer l D f a) (delivered l D (runNat l D z s) f) (raw l D f) := by
  let r := toRecord t
  let d := decision (falseBit E)
  let u := t.conv (shapeCong d (branchSig E) (noSig E))
  let w := sameReason c.motive d (branchSig E) (noSig E) t u t.same
  let p := rawEq c.motive r
  let m := k.conv (w.thenEq p)
  let n := k.conv (noReason c.motive t)
  let A := rawType c.motive r
  let B := fieldForm c.motive r
  let v := c.receive r
  let a₀ := changeFactor A B (gainType c.motive r) (one E l)
    (gainEq c.motive r) (tailReason c.motive r) m n m.same
  rw [Nat.zero_max] at e
  let a₁ := changeFactor A B A B A.same B.same m (pairOf A B v j) (e.conv p)
  exact a₀.rev.thenEq (a₁.thenEq (firstBeta A (constant A B) v (j.conv (constBeta A v B).rev)))

end Course

end Annotated.Script.Arithmetic

/-! The actual argument of the method is produced by mapping the
eliminated section down the displayed recursive signature. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X : Type} {E : Base X}
  {b a f g n m h : Obj X} {l : Nat} {D : Family X} {z : Obj X} {s : Success X}

variable {S H : Obj X}
namespace Course
variable (c : Course E l D z s)
include c

def history (l : Nat) (D : Family X) (g S f : Obj X) : Obj X :=
  Annotated.Script.history plain.r l (K plain.I) (K plain.O) (K ℕᵢ) (K Counting.v)
    (pred l D) g S (K (star 0)) f

def before (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (b f : Obj X) :=
  history l D (runNat l D z s) (K signature) (tag b f)

theorem past (t : Sig E S) (u : TermAt E f (Payload S)) :
    TermAt E (history l D (runNat l D z s) S f) (Reason l D S f) :=
  (problem c.motive).map c.full t (sole E 0) u

theorem historyEq (w : Change E S f H g) :
    EqAt E (history l D (runNat l D z s) S f)
      (history l D (runNat l D z s) H g) (Reason l D S f) := by
  let h := (basic E).sig
  let r := shape h.var
  let u := c.pull (h.drop.comp r.drop)
  let t := h.var.pull r.drop
  exact togetherBody h r w.left w.right w.same w.first w.last w.argument
    (reason u.motive t r.var) (u.past t r.var)

theorem available (u : Bit E b) (t : TermAt E f (Input b)) :
    TermAt E (before l D z s b f) (Demand l D b f) :=
  (c.past (sig E) ((toTag u t).conv (chooseShape E).rev)).conv (explicitDemand c.motive u t)

end Course

end Annotated.Script.Arithmetic

/-! Specialize the actual judgemental eliminator rule to the natural
number signature and retain the displayed method application. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X : Type} {E : Base X}
  {b a f g n m h : Obj X} {l : Nat} {D : Family X} {z : Obj X} {s : Success X}

theorem reduceRoot (c : Course E l D z s) (t : Tagged E f) :
    EqAt E (applied l D (runNat l D z s) (root f))
      (call (Reason l D (K signature) f) (value l D (root f))
        (serves plain.r l (K plain.I) (K plain.O) (K signature) (pred l D)
          (worker l D z s) (K (star 0)) f)
        (Course.history l D (runNat l D z s) (K signature) f))
      (value l D (root f)) :=
  (induction c.motive).compute c.workerType (sole E 0) (t.conv (chooseShape E).rev)

end Annotated.Script.Arithmetic

/-! The head reduction and both labelled Boolean branches. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X : Type} {E : Base X}
  {b a f g n m h : Obj X} {l : Nat} {D : Family X} {z : Obj X} {s : Success X}

namespace Course
variable (c : Course E l D z s)
include c

theorem firstStep (t : Tagged E f) :
    EqAt E (applied l D (runNat l D z s) (root f))
      (actOn l D z s f (history l D (runNat l D z s) (K signature) f))
      (fill D (root f)) := by
  let e := reduceRoot c t
  let j := c.past (sig E) (t.conv (chooseShape E).rev)
  exact (e.conv (letType (nat E) c.motive (roll t))).thenEq (c.useWorker t j)

theorem atBranch (a : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (applied l D (runNat l D z s) (reconstruct b f))
      (call (Demand l D b f) (fill D (reconstruct b f)) (detail l D z s (tag b f))
        (before l D z s b f)) (fill D (reconstruct b f)) := by
  let p := toTag a t
  let j := c.past (sig E) (p.conv (chooseShape E).rev)
  exact (c.firstStep p).thenEq (c.atTag a t j)

theorem beginEq : EqAt E (applied l D (runNat l D z s) (K Counting.zero)) z
    (fill D (K Counting.zero)) := by
  let a := trueBit E
  let b := startTag E
  let u := demand c.motive a b
  let t := specialize (nat E) c.motive (start E)
  let v := c.available a b
  let e := arrowEq u t (c.detailYes b) v v.same
  exact (c.atBranch a b).thenEq (e.thenEq (beta u (t.pull u.drop) (c.begin.pull u.drop) v))

theorem stepEq (t : TermAt E f (K (entry no))) :
    EqAt E (applied l D (runNat l D z s) (reconstruct (K no) f))
      (fun x => s x (lookup f x) (earned l D f (before l D z s (K no) f) x))
      (fill D (reconstruct (K no) f)) := by
  let a := falseBit E
  let u := demand c.motive a t
  let w := specialize (nat E) c.motive (assemble a t)
  let v := c.available a t
  let e := arrowEq u w (c.detailNo t) v v.same
  let k := (c.pull u.drop).advanceAt (t.pull u.drop) u.var
  exact (c.atBranch a t).thenEq (e.thenEq (beta u (w.pull u.drop) k v))

end Course

end Annotated.Script.Arithmetic

/-! The two history computations at the actual input tag and recursive branch. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X : Type} {E : Base X}
  {f : Obj X} {l : Nat} {D : Family X} {z : Obj X} {s : Success X}

theorem tagHistory (c : Course E l D z s) (t : Tagged E f) :
    EqAt E (Course.history l D (runNat l D z s) (K signature) f)
      (Course.history l D (runNat l D z s) (continuation f) (remaining f))
      (Reason l D (K signature) f) :=
  (problem c.motive).mapArg c.full (sole E 0) (bit E) (decideSig E)
    (t.conv (chooseShape E).rev)

theorem atRecursive (c : Course E l D z s) (t : Record E f) :
    EqAt E (Course.history l D (runNat l D z s) (K branch) f)
      (sent (max 0 l) l D (runNat l D z s) f
        (Course.history l D (runNat l D z s) (toUnit f) (unitRest f)))
      (Reason l D (K branch) f) := by
  let k := keep (unitArrow E) (basic E).sig (terminal E)
  exact (problem c.motive).mapRec c.full (sole E 0) (one E 0) (pointMap E) k
    (t.conv (atBranch E).rev)

end Annotated.Script.Arithmetic

/-! The actual mapped recursive field, under the argument picked by the
input tag. The proof retains the type of the remaining data. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X : Type} {E : Base X}
  {b a f g n m h : Obj X} {l : Nat} {D : Family X} {z : Obj X} {s : Success X}

namespace Course
variable (c : Course E l D z s)
include c

theorem distribute (t : Tagged E f) :
    EqAt E (history l D (runNat l D z s) (K signature) f)
      (history l D (runNat l D z s) (selection f) (payloadOf f))
      (Reason l D (K signature) f) := by
  let u := tagHistory c t
  exact u.thenEq ((c.historyEq (toBit t)).conv (reasonArg c.motive t).rev)

theorem decompose (r : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (before l D z s b f)
      (history l D (runNat l D z s) (fun x => either (b x)) f)
      (Demand l D b f) := by
  let h := bit E
  let u := input h.var
  let x := toTag r t
  let w := c.pull (h.drop.comp u.drop)
  let j := h.var.pull u.drop
  let v := demand w.motive j u.var
  let m := w.past (decision j) u.var
  let a := togetherBody h u (markedBit x) r (getTag r t) (contents x) t (getContent r t) v m
  let e := (c.distribute x).thenEq (a.conv (atRoot c.motive x).rev)
  exact e.conv (explicitDemand c.motive r t)

theorem obtainBranch (t : TermAt E f (K (entry no))) :
    EqAt E (before l D z s (K no) f)
      (history l D (runNat l D z s) (K branch) f)
      (Reason l D (K branch) f) := by
  let b := decision (falseBit E)
  let w := noSig E
  let k : Change E (K (either no)) f (K branch) f :=
    ⟨b,branchSig E,w,t,t.conv (shapeCong b (branchSig E) w),t.same⟩
  exact ((c.decompose (falseBit E) t).thenEq (c.historyEq k)).conv (k.types c.motive)

theorem previous (t : TermAt E f (K (entry no))) :
    EqAt E (earned l D f (before l D z s (K no) f))
      (applied l D (runNat l D z s) (lookup f)) (fill D (lookup f)) := by
  let r := toRecord t
  let e := atRecursive c r
  let j := c.past (branchTail (poses r)).1 (toEnd r)
  let v := c.takeFirst t (c.available (falseBit E) t) j ((c.obtainBranch t).thenEq e)
  exact c.reachChild r v

end Course

end Annotated.Script.Arithmetic

/-! The open successor equation with both actual child labels. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable {D : Family X} {z : Obj X} {s : Success X}
namespace Course
variable (c : Course E l D z s)
include c

theorem endEq (p : Num E n) : EqAt E (applied l D (runNat l D z s) (succ n))
    (fun x => s x (n x) (applied l D (runNat l D z s) n x)) (fill D (succ n)) := by
  let t := nextTag p
  let v := getChild (toRecord t)
  let e := readSucc p
  let b := getIH c.motive t (c.available (falseBit E) t)
  let a := (c.previous t).thenEq (c.congruent v p e)
  let h := nat E
  let d := c.motive
  let up := h.drop.comp d.drop
  let x₀ := h.var.pull d.drop
  let w := specialize (nat d.bind) (reindex d up) (increment x₀)
  let y := c.forward up x₀ d.var
  let k := togetherBody h d v p e b (c.apply p) a w y
  let r := together h d v p e b (c.apply p) a w
  exact (c.stepEq t).thenEq (k.conv r)

end Course

end Annotated.Script.Arithmetic
