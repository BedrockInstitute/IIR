module

public import IIR.Graded.DefiningEquations

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Script.Arithmetic

section
/-! Computing the input type under all three signature reductions. -/
open Write Counting
variable [Book] [WithData] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def tail (f : Term) := val (unit 0 ⟶ unit 0) Counting.plain.sig
  (fn (unit 0 ⟶ unit 0) Counting.plain.sig fun _ => done)
  (Counting.plain.values ℕᵢ Counting.v (unit 0) (fn (unit 0) (unit 0) fun _ => star 0) f)

theorem shape (s : Sig E S) : Form E (Payload S) 0 :=
  (decoding E).payload s (sole E 0)

theorem shapeCong (s : Sig E S) (h : Sig E H) (w : EqAt E S H (K Counting.plain.sig)) :
    Same E (Payload S) (Payload H) 0 :=
  sameFill (basic E).sig (shape (basic E).sig.var) s h w

theorem input (b₀ : Bit E b) : Form E (Input b) 0 := shape (decision b₀)

theorem inputFamily (E : Base X) : TermAt E (K (fn bool (U 0) entry)) (K (bool ⟶ U 0)) :=
  chooseType (bit E) (input (bit E).var)

theorem chooseShape (E : Base X) : Same E (Payload (K signature)) (K choices.ty) 0 := by
  let h := bit E
  let k := h.var
  let s := use (bit _) (basic _).sig (decideSig _) k
  let d := decision k
  let b := beta (bit _) (basic _).sig (decision (bit _).var) k
  let f := shapeCong s d b
  exact ((decoding E).argEq h (decideSig E) (sole E 0)).thenEq
    (sumRight h (chooseType h (shape s)) (lamEq h (univ _ 0) f))

theorem doneEq (E : Base X) : Same E (Payload (K done)) (K (unit 0)) 0 :=
  (decoding E).endEq (sole E 0) (sole E 0) (sole E 0)

theorem atZero (E : Base X) : Same E (K (entry yes)) (K (unit 0)) 0 :=
  (shapeCong (decision (trueBit E)) (terminal E) (yesSig E)).thenEq (doneEq E)

theorem functions (E : Base X) : Form E (K (unit 0 ⟶ ℕᵢ)) 0 := funSpace (one E 0) (nat E)

theorem branchTail (t : TermAt E f (K (unit 0 ⟶ ℕᵢ))) :
    Sig E (fun x => tail (f x)) ∧
    EqAt E (fun x => tail (f x))
      (K done) (K Counting.plain.sig) := by
  let u := (decoding E).values (one E 0) (pointMap E) t
  exact ⟨use (unitArrow E) (basic E).sig (keep (unitArrow E) (basic E).sig (terminal E)) u,
    unchanged (unitArrow E) (basic E).sig (terminal E) u⟩

theorem atBranch (E : Base X) : Same E (Payload (K branch)) (K Counting.step.ty) 0 := by
  let a := functions E
  let s := branchTail a.var
  let b := (shapeCong s.1 (terminal _) s.2).thenEq (doneEq _)
  let d := keep (unitArrow E) (basic E).sig (terminal E)
  exact ((decoding E).recEq (one E 0) (pointMap E) d (sole E 0)).thenEq
    (sumRight a (chooseType a (shape s.1)) (lamEq a (univ _ 0) b))

theorem atNext (E : Base X) : Same E (K (entry no)) (K Counting.step.ty) 0 :=
  (shapeCong (decision (falseBit E)) (branchSig E) (noSig E)).thenEq (atBranch E)

end

section
/-! Constructors and projections for the labelled natural numbers. -/
open Write Counting
variable [Book]  {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

section
variable [WithData]

def outer : SumTy := Counting.plain.normalPair ℕᵢ Counting.v bool (fn bool Counting.plain.sig either) (star 0)
def inner : SumTy := Counting.plain.recPair ℕᵢ Counting.v (unit 0) (fn (unit 0) (unit 0) fun _ => star 0)
  (fn (unit 0 ⟶ unit 0) Counting.plain.sig fun _ => done) (star 0)

theorem outerCast (E : Base X) : Recast E (K bool) (K outer.B) (K choices.B) 0 0 := by
  let s := bit E
  let g := use (bit _) (basic _).sig (decideSig _) s.var
  let d := decision s.var
  let b := beta (bit _) (basic _).sig (decision (bit _).var) s.var
  exact ⟨s,chooseType s (shape g),inputFamily E,
    lamEq s (univ _ 0) (shapeCong g d b)⟩

theorem innerCast (E : Base X) :
    Recast E (K (unit 0 ⟶ ℕᵢ)) (K inner.B) (K Counting.step.B) 0 0 := by
  let a := functions E
  let s := branchTail a.var
  let b := (shapeCong s.1 (terminal _) s.2).thenEq (doneEq _)
  exact ⟨a,chooseType a (shape s.1),constant a (one E 0),lamEq a (univ _ 0) b⟩

def tag (b f : Obj X) : Obj X := fun x => choices.pair (b x) (f x)
def marked (a : Obj X) : Obj X := fun x => choices.fst (a x)
def payloadOf (a : Obj X) : Obj X := fun x => choices.snd (a x)
def root (a : Obj X) : Obj X := fun x => Counting.plain.intro signature (star 0) (a x)
def recordStep (n : Obj X) : Obj X := fun x =>
  Counting.step.pair (fn (unit 0) ℕᵢ fun _ => n x) (star 0)
def lookup (a : Obj X) : Obj X := fun x => val (unit 0) ℕᵢ (Counting.step.fst (a x)) (star 0)
def succ (m : Obj X) : Obj X := fun x => Counting.next (m x)

abbrev Tagged (E : Base X) (a : Obj X) := TermAt E a (K choices.ty)
abbrev Record (E : Base X) (a : Obj X) := TermAt E a (K Counting.step.ty)

theorem toTag (s : Bit E b) (t : TermAt E f (Input b)) : Tagged E (tag b f) :=
  pack (bit E) (inputFamily E) s
    (t.conv (letType (bit E) (input (bit E).var) s).rev)

theorem markedBit (s : Tagged E a) : Bit E (marked a) :=
  proj₁ (bit E) (inputFamily E) s

theorem contents (s : Tagged E a) : TermAt E (payloadOf a) (Input (marked a)) :=
  (proj₂ (bit E) (inputFamily E) s).conv
    (letType (bit E) (input (bit E).var) (markedBit s))

theorem restore (s : Tagged E a) :
    EqAt E (tag (marked a) (payloadOf a)) a (K choices.ty) :=
  etaPair (bit E) (inputFamily E) s

end

section
variable [WithConstructors]

theorem roll (s : Tagged E a) : Num E (root a) :=
  (basic E).intro (sig E) (sole _ 0) (s.conv (chooseShape E).rev)

theorem startTag (E : Base X) : TermAt E (K (star 0)) (K (entry yes)) :=
  (sole E 0).conv (atZero E).rev

theorem start (E : Base X) : Num E (K Counting.zero) :=
  roll (toTag (trueBit E) (startTag E))

theorem record (s : Num E n) : Record E (recordStep n) :=
  pairOf (functions E) (one E 0) (keep (one E 0) (nat E) s) (sole _ 0)

theorem nextTag (s : Num E n) : TermAt E (recordStep n) (K (entry no)) :=
  (record s).conv (atNext E).rev

theorem increment (s : Num E n) : Num E (succ n) :=
  roll (toTag (falseBit E) (nextTag s))

theorem getChild (s : Record E a) : Num E (lookup a) :=
  use (one E 0) (nat E) (project (functions E) (one E 0) s) (sole _ 0)

end

end

section
/-! Rebuild every constructor input and prove both round trips. -/
open Write Counting
variable [Book]  {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

theorem pairChange [Fits i] [Fits j] {p p' q q' : Obj X} (h : Form E a i) (d : Form E b j)
    (s : TermAt E p a) (u : TermAt E q b) (e : EqAt E p p' a) (f : EqAt E q q' b) :
    EqAt E (fun x => (times i j (a x) (b x)).pair (p x) (q x))
      (fun x => (times i j (a x) (b x)).pair (p' x) (q' x))
      (fun x => (times i j (a x) (b x)).ty) := by
  let m := d.wk h.drop
  let t := h.drop.comp m.drop
  exact togetherBody h m s (EqAt.right h s e) e u (EqAt.right d u f) f
    ((timesForm h d).wk t)
    (pairOf (h.wk t) (d.wk t) (h.var.pull m.drop) m.var)

section
variable [WithData]
def reconstruct (b f : Obj X) : Obj X := root (tag b f)

theorem itemForm (E : Base X) : Form E (K choices.ty) 0 := sumForm (bit E) (inputFamily E)

theorem recordForm (E : Base X) : Form E (K Counting.step.ty) 0 :=
  timesForm (functions E) (one E 0)

theorem toRecord (s : TermAt E f (K (entry no))) : Record E f := s.conv (atNext E)

theorem expandRecord (s : Record E f) :
    EqAt E (recordStep (lookup f)) f (K Counting.step.ty) := by
  let h := functions E
  let k := constant h (one _ 0)
  let p := proj₁ h k s
  let q := (proj₂ h k s).conv (constBeta h p (one _ 0))
  let v := singletonEta (nat E) p
  let u := unitPath q
  exact (pairChange h (one E 0) p q v.rev u).rev.thenEq
    (etaPair h k s)

end

section
variable [WithConstructors]
theorem assemble (s : Bit E b) (t : TermAt E f (Input b)) : Num E (reconstruct b f) :=
  roll (toTag s t)

theorem atInput (w : Bit E b) (s : TermAt E f (Input b)) (t : TermAt E g (Input b))
    (e : EqAt E f g (Input b)) : EqAt E (reconstruct b f) (reconstruct b g) (K ℕᵢ) := by
  let u := input w
  exact sameBody u (nat _) (assemble (w.pull u.drop) u.var) s t e

theorem readZero (s : TermAt E f (K (entry yes))) :
    EqAt E (reconstruct (K yes) f) (K Counting.zero) (K ℕᵢ) :=
  atInput (trueBit E) s (startTag E)
    ((unitPath (s.conv (atZero E))).conv (atZero E).rev)

theorem readNext (s : TermAt E f (K (entry no))) :
    EqAt E (reconstruct (K no) f) (succ (lookup f)) (K ℕᵢ) :=
  atInput (falseBit E) s (nextTag (getChild (toRecord s)))
    ((expandRecord (toRecord s)).rev.conv (atNext E).rev)

theorem readBack (s : Tagged E f) :
    EqAt E (reconstruct (marked f) (payloadOf f)) (root f) (K ℕᵢ) := by
  let u := itemForm E
  exact sameBody u (nat _) (roll u.var) (toTag (markedBit s) (contents s)) s (restore s)

theorem readSucc (s : Num E n) : EqAt E (lookup (recordStep n)) n (K ℕᵢ) := by
  let u := one E 0
  let h := functions E
  let k := constant h u
  let w := keep u (nat E) s
  let t := (sole E 0).conv (constBeta h w u).rev
  exact (arrowEq u (nat E) (firstBeta h k w t) (sole E 0) (sole E 0).same).thenEq
    (unchanged u (nat E) s (sole E 0))

end

end

section
/-! Compatibility of the actual Boolean and recursive projections. -/
open Write Counting
variable [Book] [WithData] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def Reason (l : Nat) (D : Family X) (S f : Obj X) : Obj X :=
  fun x => Counting.plain.hypotheses l ℕᵢ Counting.v (S x) (abs (K ℕᵢ) (K (U l)) D x) (star 0) (f x)

def Demand (l : Nat) (D : Family X) (b f : Obj X) :=
  Reason l D (fun x => either (b x)) f

abbrev Over (E : Base X) (D : Family X) (l : Nat) := Form (nat E).bind D l
def rebase (D : Family X) (m : Y → X) : Family Y := fun p => D (m p.1,p.2)

theorem reindex {D : Family X} {m : Y → X} (p : Over E D l) (s : Arrow F E m) :
    Over F (rebase D m) l := p.wk (s.pair (nat E))

structure Change (E : Base X) (S f H g : Obj X) : Prop where
  left : Sig E S
  right : Sig E H
  same : EqAt E S H (K Counting.plain.sig)
  first : TermAt E f (Payload S)
  last : TermAt E g (Payload H)
  argument : EqAt E f g (Payload S)

variable {D : Family X}
def continuation (a : Obj X) : Obj X := fun x => val bool Counting.plain.sig (fn bool Counting.plain.sig either) (outer.fst (a x))
def remaining (a : Obj X) : Obj X := fun x => outer.snd (a x)
def selection (a : Obj X) : Obj X := fun x => either (marked a x)

theorem toBit (s : Tagged E f) : Change E (continuation f) (remaining f)
    (selection f) (payloadOf f) := by
  let h := bit E
  let k := (basic E).sig
  let v := outerCast E
  let a := s.conv v.pairEq.rev
  let b₀ := proj₁ h v.left a
  let m := markedBit s
  let y := use h k (decideSig E) b₀
  let z := arrowEq h k (decideSig E).same b₀ (v.fstEq s)
  let w := z.thenEq (beta h (k.wk h.drop) (decision h.var) m)
  let e := use (bit _) (basic _).sig (decideSig _) h.var
  let l₀ := letType h (shape e) b₀
  exact ⟨y,decision m,w,(proj₂ h v.left a).conv l₀,contents s,(v.sndEq s).conv l₀⟩

def toUnit (a : Obj X) : Obj X := fun x =>
  tail (inner.fst (a x))
def unitRest (a : Obj X) : Obj X := fun x => inner.snd (a x)
def positions (a : Obj X) : Obj X := fun x => inner.fst (a x)

theorem toEnd (s : Record E a) :
    TermAt E (unitRest a) (Payload (toUnit a)) := by
  let v := innerCast E
  let h := functions E
  let t := s.conv v.pairEq.rev
  let k := proj₁ h v.left t
  exact (proj₂ h v.left t).conv (letType h (shape (branchTail h.var).1) k)

theorem poses (s : Record E a) : TermAt E (positions a) (K (unit 0 ⟶ ℕᵢ)) :=
  proj₁ (functions E) (innerCast E).left (s.conv (innerCast E).pairEq.rev)

end

section
/-! Simultaneous substitution of both labels and the argument in the
first projection. The dependent labels are part of the judgment. -/
open Write
variable [Book] {X : Type} {E : Base X} {a b c p q f g : Obj X} {i j : Nat}

def productType (i j : Nat) (a b : Obj X) : Obj X :=
  fun x => (times i j (a x) (b x)).ty

theorem relevel (e : Same E a b i) (z : i = j) : Same E a b j := z ▸ e

variable [Fits i] [Fits j]
theorem timesEq (s : Form E a i) (t : Form E b j) (d : Same E b c j) :
    Same E (productType i j a b) (productType i j a c) (max i j) :=
  sumRight s (constant s t) (lamEq s (univ _ j) (d.pull s.drop))

theorem changeFactor (s : Form E a i) (t : Form E b j) (s' : Form E p i) (t' : Form E q j)
    (e : Same E a p i) (d : Same E b q j)
    (m : TermAt E f (productType i j a b)) (n : TermAt E g (productType i j p q))
    (v : EqAt E f g (productType i j a b)) :
    EqAt E (fun x => (times i j (a x) (b x)).fst (f x))
      (fun x => (times i j (p x) (q x)).fst (g x)) a := by
  let h := univ E i
  let w := univ h.bind j
  let x₀ : Form w.bind (Prod.snd ∘ Prod.fst) i := h.var.pull w.drop
  let y₀ : Form w.bind Prod.snd j := w.var
  let b₀ := timesForm x₀ y₀
  let z := Link.unit (GeneralIIR.Tight.Section.Arrow.refl E)
  let z' := (z.extend h s s' e).extend w t t' d
  let x₁ := x₀.wk b₀.drop
  exact (z'.extend b₀ m n v).terms x₁ (project x₁ (y₀.wk b₀.drop) b₀.var)

end

section
/-! The recursive field with the original projection labels and the labels used by the user motive. -/
open Write Counting
variable [Book] [WithData] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def gain (D : Family X) (a : Obj X) : Obj X :=
  fun x => pi (unit 0) fun y => D (x,val (unit 0) ℕᵢ (Counting.step.fst (a x)) y)
def paid (l : Nat) (D : Family X) (a : Obj X) : Obj X :=
  fun x => (times l l (gain D a x) (unit l)).ty
def raw (l : Nat) (D : Family X) (a : Obj X) : Obj X :=
  fun x => pi (unit 0) fun y => fibre ℕᵢ l (abs (K ℕᵢ) (K (U l)) D x) (val (unit 0) ℕᵢ (positions a x) y)

variable {D : Family X} [Fits l]

theorem rawType (p : Over E D l) (s : Record E a) : Form E (raw l D a) l :=
  let h := one E 0
  let k := use (one _ 0) (nat _) ((poses s).pull h.drop) h.var
  (makePi h (mapType (nat _) ((chooseType (nat E) p).pull h.drop) k)).level (Nat.zero_max _)

omit [Fits l] in
theorem gainType (p : Over E D l) (s : Record E a) : Form E (gain D a) l := by
  let h := one E 0
  let k := project (functions E) h s
  let m := use (one _ 0) (nat _) (k.pull h.drop) h.var
  exact (makePi h (specialize (nat _) (reindex p h.drop) m)).level (Nat.zero_max _)

theorem gainEq (p : Over E D l) (s : Record E a) : Same E (raw l D a) (gain D a) l := by
  let h := one E 0
  let k := project (functions E) h s
  let m := use (one _ 0) (nat _) ((poses s).pull h.drop) h.var
  let n := use (one _ 0) (nat _) (k.pull h.drop) h.var
  let e := arrowEq (one _ 0) (nat _) (((innerCast E).fstEq s).pull h.drop) h.var h.var.same
  let w := reindex p h.drop
  let c := (letType (nat _) w m).thenEq (sameFill (nat _) w m n e)
  exact relevel (piEq h h.same c) (Nat.zero_max _)

omit [WithData] in
theorem attachUnit (p : Form E a l) (q : Form E b l) (e : Same E a b l) :
    Same E (fun x => (times l l (a x) (unit l)).ty)
      (fun x => (times l l (b x) (unit l)).ty) l := by
  let h := univ E l
  let f : Form h.bind Prod.snd l := h.var
  let w := (timesForm f (one _ l)).level (Nat.max_self _)
  exact sameFill h w p q e

def earned (l : Nat) (D : Family X) (a f : Obj X) : Obj X :=
  fun x => app (unit 0) (fun y => D (x,val (unit 0) ℕᵢ (Counting.step.fst (a x)) y))
    ((times l l (gain D a x) (unit l)).fst (f x)) (star 0)

end

section
/-! Open induction with a level-indexed motive. The specialization to
the constant motive computes to the previously fixed PR recursor. -/
open Write Counting
variable [Book] [WithData] {X Y : Type} {E : Base X} {F : Base Y}
  {l : Nat} {b f : Obj X}

abbrev Success (X : Type) := X → Term → Term → Term
def target (l : Nat) (D : Family X) (b f : Obj X) : Obj X :=
  fun x => Demand l D b f x ⟶ fill D (reconstruct b f) x

def resultAt (l : Nat) (D : Family X) (b : Obj X) : Obj X :=
  prod (Input b) (target l (rebase D Prod.fst) (b ∘ Prod.fst) Prod.snd)
def both (l : Nat) (D : Family X) : Obj X :=
  abs (K bool) (K (U l)) (resultAt l (rebase D Prod.fst) Prod.snd)

def baseCase (l : Nat) (D : Family X) (z f : Obj X) : Obj X :=
  fixed (Demand l D (K yes) f) (fill D (reconstruct (K yes) f)) z

def origin (l : Nat) (D : Family X) (z : Obj X) : Obj X :=
  abs (Input (K yes)) (target l (rebase D Prod.fst) (K yes) Prod.snd)
    (baseCase l (rebase D Prod.fst) (z ∘ Prod.fst) Prod.snd)

def continuing (l : Nat) (D : Family X) (s : Success X) (a : Obj X) : Obj X :=
  fun x => fn (Demand l D (K no) a x) (fill D (reconstruct (K no) a) x) fun h =>
    s x (lookup a x) (earned l D a (fun _ => h) x)

def advance (l : Nat) (D : Family X) (s : Success X) : Obj X :=
  abs (Input (K no)) (target l (rebase D Prod.fst) (K no) Prod.snd)
    (continuing l (rebase D Prod.fst) (s ∘ Prod.fst) Prod.snd)

def side (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (b : Obj X) : Obj X :=
  fun x => choose l (both l D x) (origin l D z x) (advance l D s x) (b x)

def solve (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (b f : Obj X) : Obj X :=
  act (Input b) (target l (rebase D Prod.fst) (b ∘ Prod.fst) Prod.snd)
    (side l D z s b) f

def pred (l : Nat) (D : Family X) := abs (K ℕᵢ) (K (U l)) D
def value (l : Nat) (D : Family X) (n : Obj X) :=
  call (K ℕᵢ) (K (U l)) (pred l D) n

def fiber (l : Nat) (D : Family X) (f : Obj X) : Obj X :=
  fun x => Reason l D (K signature) f x ⟶ value l D (root f) x

def detail (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (f : Obj X) : Obj X :=
  solve l D z s (marked f) (payloadOf f)

def worker (l : Nat) (D : Family X) (z : Obj X) (s : Success X) : Obj X :=
  abs (Payload (K signature)) (fiber l (rebase D Prod.fst) Prod.snd)
    (detail l (rebase D Prod.fst) (z ∘ Prod.fst) (s ∘ Prod.fst) Prod.snd)

def runNat (l : Nat) (D : Family X) (z : Obj X) (s : Success X) : Obj X :=
  fun x => Counting.plain.elim l signature (pred l D x) (worker l D z s x)

def applied (l : Nat) (D : Family X) (g n : Obj X) : Obj X :=
  act (K ℕᵢ) (value l (rebase D Prod.fst) Prod.snd) g n

def number (X : Type) : Family X := K ℕᵢ

omit [Book] [WithData] in
theorem actualRecursor (z n : Obj X) (s : Success X) :
    applied 0 (number X) (runNat 0 (number X) z s) n =
      fun x => recurse (z x) (s x) (n x) := rfl

structure Course (E : Base X) (l : Nat) (D : Family X) (z : Obj X) (s : Success X) : Prop where
  motive : Over E D l
  begin : TermAt E z (fill D (K Counting.zero))
  forward : ∀ {Y : Type} {F : Base Y} {m : Y → X} {n h}, Arrow F E m →
    Num F n → TermAt F h (fill (rebase D m) n) →
    TermAt F (fun y => s (m y) (n y) (h y)) (fill (rebase D m) (succ n))

variable {D : Family X} {z : Obj X} {s : Success X}

theorem Course.pull {m : Y → X} (c : Course E l D z s) (u : Arrow F E m) :
    Course F l (rebase D m) (z ∘ m) (s ∘ m) :=
  ⟨reindex c.motive u,c.begin.pull u,fun r => c.forward (u.comp r)⟩

end

section
/-! Arguments, environment extensions and numerals in the typed arithmetic script. -/
open Write Counting
variable [Book] [WithConstructors]  {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

abbrev K (t : Term) : Obj X := fun _ => t

abbrev Vector (X : Type) (n : Nat) := X → Fin n → Term
abbrev Defined (E : Base X) (ρ : Vector X k) := ∀ i, Num E (fun x => ρ x i)
def programAt (q : SetLogic.PR k) (ρ : Vector X k) : Obj X := fun x => interpret q (ρ x)

theorem recursion {z : Obj X} {s : Success X} (b : Num E z)
    (step : ∀ {Y : Type} {F : Base Y} {m : Y → X} {n h}, Arrow F E m →
      Num F n → Num F h → Num F (fun y => s (m y) (n y) (h y))) :
    Course E 0 (number X) z s :=
  ⟨nat _,b,step⟩

omit [WithConstructors] in
theorem prepend {ρ : Vector X k} (p : Num E n) (h : Defined E ρ) :
    Defined E (fun x => SetLogic.cons (n x) (ρ x)) := by
  intro i
  induction i using Fin.cases with
  | zero => exact p
  | succ i => exact h i

def compute (k : Nat) (s : SetLogic.PR (k+2)) (ρ : Vector X k) : Success X :=
  fun x n h => interpret s (SetLogic.cons n (SetLogic.cons h (ρ x)))

def numeral : Nat → Term
  | 0 => Counting.zero
  | n+1 => Counting.next (numeral n)

theorem typed (E : Base X) (n : Nat) : Num E (K (numeral n)) := by
  induction n with
  | zero => exact start E
  | succ n ih => exact increment ih

theorem sameNext (u : Num E m) (v : Num E n) (e : EqAt E m n (K ℕᵢ)) :
    EqAt E (succ m) (succ n) (K ℕᵢ) :=
  sameBody (nat E) (nat _) (increment (nat E).var) u v e

def Matches (E : Base X) (ρ : Vector X k) (a : Fin k → Nat) :=
  ∀ i, EqAt E (fun x => ρ x i) (K (numeral (a i))) (K ℕᵢ)

omit [WithConstructors] in
theorem extend {ρ : Vector X k} {a : Fin k → Nat} {j : Nat}
    (t : EqAt E m (K (numeral j)) (K ℕᵢ)) (s : Matches E ρ a) :
    Matches E (fun x => SetLogic.cons (m x) (ρ x)) (SetLogic.cons j a) := by
  intro i
  induction i using Fin.cases with
  | zero => exact t
  | succ i => exact s i

end

end Annotated.Layered.Script.Arithmetic
