module

public import IIR.Induction.Recursion

@[expose] public section

set_option autoImplicit false

/-! Labelled indexed accessibility, the domain of a node's recursive
children, and the judgmental premise for filling such a node. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable {X : Type}

def holds (q : SetLogic.PR 2) (y x : Obj X) : Obj X := fun r => edge q (y r) (x r)
abbrev Below (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => (earlier q (n x)).ty
abbrev Reached (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => atPoint q (n x)
abbrev Link (q : SetLogic.PR 2) (n : Obj X) : Obj X :=
  fun x => fn ℕᵢ (U 0) fun y => edge q y (n x)
abbrev predIndex (q : SetLogic.PR 2) (n : Obj X) : Obj X :=
  fun x => fn (earlier q (n x)).ty ℕᵢ (earlier q (n x)).fst
abbrev Signature [Book] (E : Base X) (s : Obj X) := TermAt E s (K acc.sig)

def belowAt (q : SetLogic.PR 2) (n f : Obj X) : Obj X := fun x => (earlier q (n x)).fst (f x)
def proofAt (q : SetLogic.PR 2) (n f : Obj X) : Obj X := fun x => (earlier q (n x)).snd (f x)
def allEarlier (q : SetLogic.PR 2) (n : Term) :=
  pi ℕᵢ fun y => edge q y n ⟶ atPoint q y
def Prior (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => allEarlier q (n x)
def address (q : SetLogic.PR 2) (n : Obj X) : Obj X :=
  fun x => acc.field (acc.family (tree q)) (Below q n x) (predIndex q n x)

def priorApp (q : SetLogic.PR 2) (n h y : Term) :=
  app ℕᵢ (fun m => edge q m n ⟶ atPoint q m) h y

def familyOf (q : SetLogic.PR 2) (n h : Term) : Term :=
  let b := earlier q n
  let i := fn b.ty ℕᵢ b.fst
  lam b.ty (fun v => atPoint q (val b.ty ℕᵢ i v)) fun v =>
    let y := b.fst v
    val (edge q y n) (atPoint q y) (priorApp q n h y) (b.snd v)

def Cargo (q : SetLogic.PR 2) (n S : Obj X) : Obj X := fun x =>
  acc.shapeType (acc.family (tree q)) (acc.out (tree q)) (S x) (n x)

def equalityTag (x : Term) :=
  (Write.lift 0 0 (ident 0 ℕᵢ x x)).pair (Write.refl 0 ℕᵢ x) (star 0)

def request (q : SetLogic.PR 2) (x : Term) :=
  let A := (earlier q x).ty
  let i := fn A ℕᵢ (earlier q x).fst
  acc.recPair (acc.family (tree q)) (acc.out (tree q)) A i
    (fn (acc.results A i) acc.sig fun _ => acc.stop x (star 0)) x

def supply (q : SetLogic.PR 2) (x k : Term) :=
  (request q x).pair (familyOf q x k) (equalityTag x)

abbrev pieces (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => (request q (n x)).B

def followAt (q : SetLogic.PR 2) (n f : Obj X) : Obj X :=
  fun x => let A := Below q n x
           let i := predIndex q n x
           let B := acc.results A i
           val B acc.sig (fn B acc.sig fun _ => acc.stop (n x) (star 0))
             (acc.values (acc.family (tree q)) (acc.out (tree q)) A i (f x))

def extendAt (q : SetLogic.PR 2) (x t : Term) :=
  let f := acc.family (tree q)
  let v := acc.out (tree q)
  let b := acc.normalPair f v ℕᵢ (fn ℕᵢ acc.sig (Counting.node q)) x
  acc.intro (tree q) x (b.pair x (supply q x t))

def attach (q : SetLogic.PR 2) (n t : Obj X) : Obj X := fun x => extendAt q (n x) (t x)

end Annotated.Script.Arithmetic

/-! Formation of the folded family at each actual signature and label. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithData] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable {D : Family X}

theorem problem (p : Over E D l) :
    Motive E plain.r (K plain.I) (K plain.O) (K ℕᵢ) (K Counting.v) (pred l D) l :=
  ⟨decoding E,chooseType (nat E) p⟩

theorem reason (p : Over E D l) (s : Sig E S) (m : TermAt E f (Payload S)) :
    Form E (Reason l D S f) l :=
  ((problem p).ihForm s (sole E 0) m).level (Nat.zero_max _)

theorem sameReason (p : Over E D l) (s : Sig E S) (t : Sig E H)
    (e : EqAt E S H (K plain.sig)) (m : TermAt E f (Payload S)) (n : TermAt E g (Payload H))
    (w : EqAt E f g (Payload S)) :
    Same E (Reason l D S f) (Reason l D H g) l := by
  let h := (basic E).sig
  let r := shape h.var
  let u := h.drop.comp r.drop
  exact together h r s t e m n w (reason (reindex p u) (h.var.pull r.drop) r.var)

theorem demand (p : Over E D l) (s : Bit E b) (t : TermAt E f (Input b)) :
    Form E (Demand l D b f) l :=
  reason p (decision s) t

theorem Change.types (w : Change E S f H g) (p : Over E D l) :
    Same E (Reason l D S f) (Reason l D H g) l :=
  sameReason p w.left w.right w.same w.first w.last w.argument

end Annotated.Script.Arithmetic

section
/-! Read the terminal, argument and recursive clauses of the actual IH
fold at an arbitrary motive, including the universe maximum of its pair. -/
set_option maxHeartbeats 1000000
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithData] {X : Type} {E : Base X}
  {D : Family X} {S a f : Obj X} {l : Nat}

theorem reasonEnd (p : Over E D l) (t : TermAt E f (Payload (K done))) :
    Same E (Reason l D (K done) f) (K (unit l)) l := by
  have e : Same E (Reason l D (K done) f) (K (unit (max 0 l))) (max 0 l) :=
    (problem p).ihEnd (sole E 0) (sole E 0) (sole E 0) t
  simpa only [Nat.zero_max] using e

theorem reasonArg (p : Over E D l) (s : Tagged E f) :
    Same E (Reason l D (K signature) f) (Reason l D (continuation f) (remaining f)) l :=
  relevel ((problem p).ihArg (sole E 0) (bit E) (decideSig E)
    (s.conv (chooseShape E).rev)) (Nat.zero_max _)

def fieldResult (l : Nat) (D : Family X) (f : Obj X) :=
  Reason l D (toUnit f) (unitRest f)
def recursivePair (l : Nat) (D : Family X) (f : Obj X) :=
  productType l l (raw l D f) (fieldResult l D f)

theorem rawEq (p : Over E D l) (s : Record E f) :
    Same E (Reason l D (K branch) f) (recursivePair l D f) l := by
  let k := keep (unitArrow E) (basic E).sig (terminal E)
  have e : Same E (Reason l D (K branch) f)
      (productType (max 0 l) (max 0 l) (raw l D f) (fieldResult l D f)) (max 0 l) :=
    (problem p).ihRec (sole E 0) (one E 0) (pointMap E) k (s.conv (atBranch E).rev)
  simpa only [Nat.zero_max,recursivePair] using e

end Annotated.Script.Arithmetic

end

/-! Use only actual recursive answers, changing both component labels explicitly. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithData] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable {D : Family X}
theorem stopReason (p : Over E D l) (s : Sig E S) (e : EqAt E S (K done) (K plain.sig))
    (t : TermAt E f (Payload S)) :
    Same E (Reason l D S f) (K (unit l)) l := by
  let k := t.conv (shapeCong s (terminal E) e)
  exact (sameReason p s (terminal E) e t k t.same).thenEq
    (reasonEnd p k)

theorem yesReason (p : Over E D l) (t : TermAt E f (K (entry yes))) :
    Same E (Demand l D (K yes) f) (K (unit l)) l :=
  stopReason p (decision (trueBit E)) (yesSig E) t

theorem atRoot (p : Over E D l) (s : Tagged E f) :
    Same E (Reason l D (K signature) f) (Demand l D (marked f) (payloadOf f)) l :=
  (reasonArg p s).thenEq ((toBit s).types p)

theorem tailReason (p : Over E D l) (s : Record E a) :
    Same E (Reason l D (toUnit a) (unitRest a)) (K (unit l)) l :=
  stopReason p (branchTail (poses s)).1 (branchTail (poses s)).2 (toEnd s)

theorem fieldForm (p : Over E D l) (r : Record E f) : Form E (fieldResult l D f) l :=
  reason p (branchTail (poses r)).1 (toEnd r)

theorem branchReason (p : Over E D l) (s : Record E a) :
    Same E (Reason l D (K branch) a) (paid l D a) l := by
  let u := rawEq p s
  let t := reason p (branchTail (poses s)).1 (toEnd s)
  let b := relevel (timesEq (rawType p s) t (tailReason p s)) (Nat.max_self _)
  exact u.thenEq (b.thenEq (attachUnit (rawType p s) (gainType p s) (gainEq p s)))

theorem noReason (p : Over E D l) (t : TermAt E a (K (entry no))) :
    Same E (Demand l D (K no) a) (paid l D a) l := by
  let e := noSig E
  let c := t.conv (shapeCong (decision (falseBit E)) (branchSig E) e)
  exact (sameReason p (decision (falseBit E)) (branchSig E) e t c t.same).thenEq
    (branchReason p (toRecord t))

theorem getIH (p : Over E D l) (t : TermAt E a (K (entry no)))
    (r : TermAt E f (Demand l D (K no) a)) :
    TermAt E (earned l D a f) (fill D (lookup a)) := by
  let s := toRecord t
  let h := one E 0
  let k := project (functions E) h s
  let m := use (one _ 0) (nat _) (k.pull h.drop) h.var
  let i₀ := project (gainType p s) (one _ l) (r.conv (noReason p t))
  exact applyTerm h (specialize (nat _) (reindex p h.drop) m) i₀ (sole _ 0)

end Annotated.Script.Arithmetic

/-! Typing the two branches of the labelled induction worker. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithConstructors] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable {D : Family X} {z : Obj X} {s : Success X}
theorem targetForm (p : Over E D l) (t : Bit E b) (u : TermAt E f (Input b)) :
    Form E (target l D b f) l :=
  (funSpace (demand p t u) (specialize (nat E) p (assemble t u))).level (Nat.max_self _)

theorem response (p : Over E D l) (t : Bit E b) : Form E (resultAt l D b) l := by
  let h := input t
  let k := targetForm (reindex p h.drop) (t.pull h.drop) h.var
  exact (makePi h k).level (Nat.zero_max _)

theorem responds (p : Over E D l) : TermAt E (both l D) (K (bool ⟶ U l)) :=
  chooseType (bit E) (response (reindex p (bit E).drop) (bit E).var)

theorem getResponse (p : Over E D l) (t : Bit E b) :
    Same E (call (K bool) (K (U l)) (both l D) b) (resultAt l D b) l :=
  letType (bit E) (response (reindex p (bit E).drop) (bit E).var) t

namespace Course
variable (c : Course E l D z s)
include c

theorem initialAt (t : TermAt E a (K (entry yes))) :
    TermAt E (baseCase l D z a) (target l D (K yes) a) := by
  let w := assemble (trueBit E) t
  let k := sameFill (nat E) c.motive w (start E) (readZero t)
  exact keep (demand c.motive (trueBit E) t)
    (specialize (nat E) c.motive w) (c.begin.conv k.rev)

theorem initial : TermAt E (origin l D z) (resultAt l D (K yes)) := by
  let h := input (trueBit E)
  let q := c.pull h.drop
  exact lambda h (targetForm q.motive (trueBit _) h.var) (q.initialAt h.var)

theorem advanceAt (t : TermAt E a (K (entry no)))
    (r : TermAt E f (Demand l D (K no) a)) :
    TermAt E (fun x => s x (lookup a x) (earned l D a f x))
      (fill D (reconstruct (K no) a)) := by
  let u := getChild (toRecord t)
  let e := sameFill (nat E) c.motive (assemble (falseBit E) t) (increment u) (readNext t)
  exact (c.forward (GeneralIIR.Section.Arrow.refl E) u (getIH c.motive t r)).conv e.rev

theorem laterAt (t : TermAt E a (K (entry no))) :
    TermAt E (continuing l D s a) (target l D (K no) a) := by
  let h := demand c.motive (falseBit E) t
  let w := specialize (nat E) c.motive (assemble (falseBit E) t)
  exact funLam h w ((c.pull h.drop).advanceAt (t.pull h.drop) h.var)

theorem later : TermAt E (advance l D s) (resultAt l D (K no)) := by
  let h := input (falseBit E)
  let q := c.pull h.drop
  exact lambda h (targetForm q.motive (falseBit _) h.var) (q.laterAt h.var)

theorem split (t : Bit E b) : TermAt E (side l D z s b) (resultAt l D b) :=
  (byBit (responds c.motive)
    (c.initial.conv (getResponse c.motive (trueBit E)).rev)
    (c.later.conv (getResponse c.motive (falseBit E)).rev) t).conv (getResponse c.motive t)

theorem applySplit (t : Bit E b) (u : TermAt E f (Input b)) :
    TermAt E (solve l D z s b f) (target l D b f) := by
  let h := input t
  let q := c.pull h.drop
  exact applyTerm h (targetForm q.motive (t.pull h.drop) h.var) (c.split t) u

end Course

end Annotated.Script.Arithmetic

/-! The open algebra is a typed natural-number induction method. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithConstructors] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable {D : Family X} {z : Obj X} {s : Success X}
namespace Course
variable (c : Course E l D z s)
include c

theorem methodType (t : TermAt E f (Payload (K signature))) :
    Form E (fiber l D f) l :=
  (funSpace (reason c.motive (sig E) t)
    (mapType (nat E) (chooseType (nat E) c.motive) (roll (t.conv (chooseShape E))))).level
      (Nat.max_self _)

theorem methodEq (t : Tagged E f) :
    Same E (fiber l D f) (target l D (marked f) (payloadOf f)) l := by
  let a := reason c.motive (sig E) (t.conv (chooseShape E).rev)
  let e := atRoot c.motive t
  let b := assemble (markedBit t) (contents t)
  let u := sameFill (nat E) c.motive b (roll t) (readBack t)
  let v := letType (nat E) c.motive (roll t)
  exact relevel (funEq a e (v.thenEq u.rev)) (Nat.max_self _)

theorem fullAt (t : Tagged E f) :
    TermAt E (detail l D z s f) (fiber l D f) :=
  (c.applySplit (markedBit t) (contents t)).conv (c.methodEq t).rev

theorem workerType :
    TermAt E (worker l D z s)
      (provesStep plain.r l (K plain.I) (K plain.O) (K signature) (pred l D)) := by
  let a := shape (sig E)
  let q := c.pull a.drop
  exact lambda a (q.methodType a.var)
    (q.fullAt (a.var.conv (chooseShape _)))

end Course

end Annotated.Script.Arithmetic

/-! The explicit Boolean cases and the corresponding equations in the displayed fibers. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithConstructors] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable {D : Family X} {z : Obj X} {s : Success X}

theorem getTag (r : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (marked (tag b f)) b (K bool) :=
  firstBeta (bit E) (inputFamily E) r
    (t.conv (letType (bit E) (input (bit E).var) r).rev)

theorem getContent (r : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (payloadOf (tag b f)) f (Input (marked (tag b f))) := by
  let h := bit E
  let u := input h.var
  let k := letType h u r
  let a := markedBit (toTag r t)
  let e := sameFill h u a r (getTag r t)
  exact (secondBeta h (inputFamily E) r (t.conv k.rev)).conv (k.thenEq e.rev)

theorem explicitDemand (p : Over E D l) (r : Bit E b) (t : TermAt E f (Input b)) :
    Same E (Reason l D (K signature) (tag b f)) (Demand l D b f) l := by
  let h := bit E
  let u := input h.var
  let x := toTag r t
  let w := reindex p (h.drop.comp u.drop)
  let v := together h u (markedBit x) r (getTag r t) (contents x) t (getContent r t)
    (demand w (h.var.pull u.drop) u.var)
  exact (atRoot p x).thenEq v

namespace Course
variable (c : Course E l D z s)
include c

theorem explicitCase (r : Bit E b) (t : TermAt E f (Input b)) :
    EqAt E (detail l D z s (tag b f)) (solve l D z s b f) (target l D b f) := by
  let h := bit E
  let u := input h.var
  let x := toTag r t
  let w := c.pull (h.drop.comp u.drop)
  let j := h.var.pull u.drop
  let v := targetForm w.motive j u.var
  let a := together h u (markedBit x) r (getTag r t) (contents x) t (getContent r t) v
  exact (togetherBody h u (markedBit x) r (getTag r t) (contents x) t (getContent r t)
    v (w.applySplit j u.var)).conv a

theorem chooseYes : EqAt E (side l D z s (K yes)) (origin l D z) (resultAt l D (K yes)) :=
  (bitBeta (responds c.motive)
    (c.initial.conv (getResponse c.motive (trueBit E)).rev)
    (c.later.conv (getResponse c.motive (falseBit E)).rev) true).conv
    (getResponse c.motive (trueBit E))

theorem chooseNo : EqAt E (side l D z s (K no)) (advance l D s) (resultAt l D (K no)) :=
  (bitBeta (responds c.motive)
    (c.initial.conv (getResponse c.motive (trueBit E)).rev)
    (c.later.conv (getResponse c.motive (falseBit E)).rev) false).conv
    (getResponse c.motive (falseBit E))

theorem detailYes (t : TermAt E f (K (entry yes))) :
    EqAt E (detail l D z s (tag (K yes) f)) (baseCase l D z f) (target l D (K yes) f) := by
  let h := input (trueBit E)
  let q := c.pull h.drop
  let u := targetForm q.motive (trueBit _) h.var
  exact (c.explicitCase (trueBit E) t).thenEq
    ((applyEq h u c.chooseYes t t.same).thenEq (beta h u (q.initialAt h.var) t))

theorem detailNo (t : TermAt E f (K (entry no))) :
    EqAt E (detail l D z s (tag (K no) f)) (continuing l D s f) (target l D (K no) f) := by
  let h := input (falseBit E)
  let q := c.pull h.drop
  let u := targetForm q.motive (falseBit _) h.var
  exact (c.explicitCase (falseBit E) t).thenEq
    ((applyEq h u c.chooseNo t t.same).thenEq (beta h u (q.laterAt h.var) t))

end Course

end Annotated.Script.Arithmetic

/-! Inhabitance still records an actual word. Recover an open course from its abstract step. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book]  {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def Have (E : Base X) (A : Obj X) := ∃ t, TermAt E t A

theorem given (h : TermAt E a b) : Have E b := ⟨a,h⟩
theorem Have.pull {m : Y → X} (w : Have E a) (e : Arrow F E m) : Have F (a ∘ m) := by
  obtain ⟨_,t⟩ := w
  exact given (t.pull e)

theorem Have.convert (t : Have E a) (e : Same E a b i) : Have E b := by
  obtain ⟨_,h⟩ := t
  exact given (h.conv e)

theorem Have.use (s : Have E (fun x => a x ⟶ b x))
    (h : Form E a i) (k : Form E b j) (w : Have E a) : Have E b := by
  obtain ⟨_,u⟩ := s
  obtain ⟨_,v⟩ := w
  exact given (Script.use h k u v)

theorem Have.atArg {D : Family X} (s : Have E (prod a D))
    (h : Form E a i) (d : Form h.bind D j) (t : TermAt E f a) :
    Have E (fill D f) := by
  obtain ⟨_,u⟩ := s
  exact given (applyTerm h d u t)

theorem abstractArg {D : Family X} (h : Form E a i) (d : Form h.bind D j) (s : Have h.bind D) :
    Have E (prod a D) := by
  obtain ⟨_,u⟩ := s
  exact given (lambda h d u)

theorem imply (h : Form E a i) (k : Form E b j) (s : Have h.bind (b ∘ Prod.fst)) :
    Have E (fun x => a x ⟶ b x) := abstractArg h (k.wk h.drop) s

theorem entered {m : Y → X} (s : Arrow F E m) (h : Form E a i)
    {t : Obj Y} (k : TermAt F t (a ∘ m)) :
    Arrow F h.bind (fun x => (m x,t x)) :=
  (s.pair h).comp (k.insert (h.wk s))

def above (D : Family X) : Row X :=
  fun y => D (y.1.1,Counting.next y.1.2)

variable [WithData]
theorem realizedCourse {D : Family X} {z : Obj X} {B : Row X}
    (d : Over E D l) (start : TermAt E z (fill D (K Counting.zero)))
    (w : TermAt d.bind B (above D)) :
    Course E l D z (fun x n h => B ((x,n),h)) := by
  refine ⟨d,start,?_⟩
  intro Y F m y k r n t
  exact w.pull (entered (entered r (nat E) n) d t)

end Annotated.Script.Arithmetic

/-! Natural number induction and application at each point, with the
labelled section of the displayed eliminator. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X : Type} {E : Base X}
  {l : Nat} {n : Obj X} {D : Family X} {z : Obj X} {s : Success X}

theorem induction (p : Over E D l) :
    Induction E plain.r (K plain.I) (K plain.O) (K signature) (pred l D) l :=
  (basic E).byMotive (sig E) (chooseType (nat E) p)

namespace Course
variable (c : Course E l D z s)
include c

theorem full :
    TermAt E (runNat l D z s)
      (sections plain.r l (K plain.I) (K plain.O) (K ℕᵢ) (pred l D)) :=
  (induction c.motive).eliminate c.workerType

theorem apply (t : Num E n) :
    TermAt E (applied l D (runNat l D z s) n) (fill D n) :=
  ((problem c.motive).get c.full (sole E 0) t).conv (letType (nat E) c.motive t)

end Course

theorem induct {D : Family X} (d : Over E D l) (base : Have E (fill D (K Counting.zero)))
    (step : Have d.bind (above D)) (t : Num E n) : Have E (fill D n) := by
  obtain ⟨_,p⟩ := base
  obtain ⟨_,q⟩ := step
  exact given ((realizedCourse d p q).apply t)

theorem splitNumber {D : Family X} (d : Over E D l) (base : Have E (fill D (K Counting.zero)))
    (step : Have (nat E).bind (fun x => D (x.1,Counting.next x.2)))
    (t : Num E n) : Have E (fill D n) :=
  induct d base (step.pull d.drop) t

end Annotated.Script.Arithmetic

/-! Uniform formation for every primitive recursive program. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

theorem program (q : SetLogic.PR k) (ρ : Vector X k) (inputs : Defined E ρ) :
    Num E (programAt q ρ) := by
  induction q generalizing X with
  | null => exact start E
  | next => exact increment (inputs 0)
  | var i => exact inputs i
  | comp f g ih jh =>
    exact ih (fun x i => interpret (g i) (ρ x)) (fun i => jh i ρ inputs)
  | @prec k z s ih jh =>
    let tail : Vector X k := fun x i => ρ x i.succ
    have v : Defined E tail := fun i => inputs i.succ
    have a : Course E 0 (number X) (programAt z tail) (compute k s tail) := by
      apply recursion (ih tail v)
      intro Y F m n h e i j
      let b : Defined F (tail ∘ m) := fun i => (v i).pull e
      exact jh _ (prepend i (prepend j b))
    exact a.apply (inputs 0)

end Annotated.Script.Arithmetic
