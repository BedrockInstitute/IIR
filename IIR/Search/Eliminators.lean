module

public import IIR.Search.Expansion

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

section
open Annotated.Layered.Mahlo.Canopy hiding Valid
open Annotated.Layered.StableTest.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}
namespace Model
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable (h : Model E i C T s H D)
  (c : Form E C (i+1)) (d : Form E T (i+1))
include h c d

theorem eliminate [BottomRoom] (p : Positive E (i+1) T s)
    (g : Test.Real E (i+1) T P₀)
    (step : ProgressiveFor E T s (proved i C T H D) P₀)
    (t₀ : TermAt E t T) (a : (proved i C T H D).here E t) : P₀.here E t := by
  obtain ⟨x,x₀,z,v⟩ := a
  let b := payload c d x₀
  let u := Test.Real.display (h.representedMotive c d g) (trees c d)
  refine g.transport d b t₀ v (Plant.induction c d u x₀ ?_ (.refl E) z)
  intro Y L m y r y₀ below Z K n e f
  let q := r.comp e
  refine (h.pull q).reduce (c.wk q) (d.wk q) (p.pull q) (g.pull q)
    (fun k => step (q.comp k)) (y₀.pull e) ?_ f
  intro W J w a v a₀
  exact below (e.comp v) a₀

end Model
end Growth

end

section
open Annotated.Layered.StableTest.Width
variable {C T I J R f g h u v r w q : Obj X} {p₀ q₀ : Family X}
namespace Pool

section
def sel (i : Nat) (C I J b : Obj X) := constCase (i+1) (Marks i C) I J b
def slice (i : Nat) (C I J b : Obj X) := Slots i C (sel i C I J b)
def draws (i : Nat) (C I J T : Obj X) :=
  line (slice i (C ∘ Prod.fst) (I ∘ Prod.fst) (J ∘ Prod.fst) Prod.snd) (T ∘ Prod.fst)
def choose (i : Nat) (C I J T f g b : Obj X) := Tall.pigeon (i+1) (draws i C I J T) f g b
def take (i : Nat) (C I J T f g b x : Obj X) :=
  call (slice i C I J b) T (choose i C I J T f g b) x
variable [WithComputation] [Deep i]
  (c : Form E C (i+1)) (a₀ : TermAt E I (Marks i C)) (b₀ : TermAt E J (Marks i C))
include c a₀ b₀

theorem selects (p : Bit E b) : TermAt E (sel i C I J b) (Marks i C) :=
  constCaseAt (marksAt c) a₀ b₀ p

theorem size (p : Bit E b) : Form E (slice i C I J b) (i+1) :=
  slotsAt c (selects c a₀ b₀ p)

theorem sizeEq (k : Bool) (p : EqAt E b (yesNo k) (K Write.bool)) :
    Same E (slice i C I J b) (Slots i C (if k then I else J)) (i+1) :=
  SameLevel.slotEq c (constCaseEq (marksAt c) a₀ b₀ k p)

variable (d : Form E T (i+1))
include d

theorem drawsAt : Form (bit E).bind (draws i C I J T) (i+1) :=
  let e := bit E
  let h := size (c.wk e.drop) (a₀.pull e.drop) (b₀.pull e.drop) e.var
  (funSpace h (d.wk e.drop)).level (Nat.max_self _)

theorem castAt (k : Bool) (r : TermAt E h (line (Slots i C (if k then I else J)) T)) :
    TermAt E h (fill (draws i C I J T) (yesNo k)) :=
  let e := sizeEq c a₀ b₀ k (bitYN E k).same
  r.conv (funEq e.first e d.same).rev

variable (f₀ : TermAt E f (line (Slots i C I) T)) (g₀ : TermAt E g (line (Slots i C J) T))
include f₀ g₀

theorem chooseAt (p : Bit E b) : TermAt E (choose i C I J T f g b) (line (slice i C I J b) T) :=
  Tall.pigeonAt (drawsAt c a₀ b₀ d) (castAt c a₀ b₀ d true f₀)
    (castAt c a₀ b₀ d false g₀) p

theorem applyAt (p : Bit E b) (l : TermAt E x (slice i C I J b)) :
    TermAt E (take i C I J T f g b x) T :=
  use (size c a₀ b₀ p) d (chooseAt c a₀ b₀ d f₀ g₀ p) l

theorem readEq (k : Bool) (p : EqAt E b (yesNo k) (K Write.bool)) :
    EqAt E (choose i C I J T f g b) (if k then f else g) (line (slice i C I J b) T) := by
  let e := drawsAt c a₀ b₀ d
  let y := castAt c a₀ b₀ d true f₀
  let n := castAt c a₀ b₀ d false g₀
  cases k
  · exact Tall.pickRight e y n p
  · exact Tall.pickLeft e y n p

theorem takeEq (k : Bool) (p : EqAt E b (yesNo k) (K Write.bool))
    (l : TermAt E x (Slots i C (if k then I else J))) :
    EqAt E (take i C I J T f g b x)
      (call (Slots i C (if k then I else J)) T (if k then f else g) x) T :=
  let v := sizeEq c a₀ b₀ k p
  arrowAlong v d.same (readEq c a₀ b₀ d f₀ g₀ k p) (l.conv v.rev).same

end

section
variable [WithComputation] [Deep i]
  (c : Form E C (i+1)) (a₀ : TermAt E I (Marks i C)) (b₀ : TermAt E J (Marks i C))
include c a₀ b₀
variable (d : Form E T (i+1))
  (f₀ : TermAt E f (line (Slots i C I) T)) (g₀ : TermAt E g (line (Slots i C J) T))
include d f₀ g₀
variable {F : Test X}

def Filled (E : Base X) (i : Nat) (C I T f : Obj X) (F : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (Slots i (C ∘ m) (I ∘ m)) →
    F.run L m (call (Slots i (C ∘ m) (I ∘ m)) (T ∘ m) (f ∘ m) x)

variable (s : Test.Real E (i+1) T F)
  (leftFilled : Filled E i C I T f F) (rightFilled : Filled E i C J T g F)
include s leftFilled rightFilled

theorem atSide (k : Bool) {x : Obj Y} (z : Arrow L E m)
    (u : TermAt L x (slice i (C ∘ m) (I ∘ m) (J ∘ m) (yesNo k))) :
    F.run L m (take i (C ∘ m) (I ∘ m) (J ∘ m) (T ∘ m) (f ∘ m) (g ∘ m) (yesNo k) x) := by
  let c₁ := c.wk z
  let h := a₀.pull z
  let h' := b₀.pull z
  let w := (bitYN L k).same
  let v := u.conv (sizeEq c₁ h h' k w)
  let e := takeEq c₁ h h' (d.wk z) (f₀.pull z) (g₀.pull z) k w v
  refine Test.Real.transport (s.pull z) (d.wk z) e.second e.first
    (Coin.ofEq (d.wk z) e.second e.rev) ?_
  cases k
  · exact rightFilled z v
  · exact leftFilled z v

theorem takeWith (t₀ : Bit E t) (u : TermAt E x (slice i C I J t)) :
    F.here E (take i C I J T f g t x) := by
  let e := bit E
  let v := size (c.wk e.drop) (a₀.pull e.drop) (b₀.pull e.drop) e.var
  let j₀ := e.drop.comp v.drop
  let z := applyAt (c.wk j₀) (a₀.pull j₀) (b₀.pull j₀) (d.wk j₀)
    (f₀.pull j₀) (g₀.pull j₀) (e.var.pull v.drop) v.var
  obtain ⟨M,p⟩ := Say.each v (s j₀ z) (Nat.le_refl _)
  have onBit (k : Bool) : Able E (fill M (yesNo k)) := by
    apply (p.read (insertOver (.refl E) e (bitYN E k))).mpr
    intro Y L m q z q₀
    exact atSide c a₀ b₀ d f₀ g₀ s leftFilled rightFilled k z q₀
  obtain ⟨_,y₀⟩ := onBit true
  obtain ⟨_,n₀⟩ := onBit false
  exact (p.read (insertOver (.refl E) e t₀)).mp ⟨_,Tall.pigeonAt p.form y₀ n₀ t₀⟩ (.refl E) u

end

section
def marks (i : Nat) (C I J : Obj X) (p : Family X) : Family X :=
  sel i (C ∘ Prod.fst) (I ∘ Prod.fst) (J ∘ Prod.fst) p

def union (i : Nat) (C I J R : Obj X) (p : Family X) :=
  batch i C R (marks i C I J p)

def reads (i : Nat) (C I J T f g : Obj X) (p : Family X) : Script.Row X :=
  take i (C ∘ Prod.fst ∘ Prod.fst) (I ∘ Prod.fst ∘ Prod.fst) (J ∘ Prod.fst ∘ Prod.fst)
    (T ∘ Prod.fst ∘ Prod.fst) (f ∘ Prod.fst ∘ Prod.fst) (g ∘ Prod.fst ∘ Prod.fst)
    (p ∘ Prod.fst) Prod.snd

def merge (i : Nat) (C I J R T f g : Obj X) (p : Family X) :=
  heap i C R (marks i C I J p) T (reads i C I J T f g p)

def emit (i : Nat) (C I J R : Obj X) (p q : Family X) (k : Bool) (x : Obj X) :=
  StableTest.Width.index i C R (marks i C I J p) (fill q (yesNo k)) x
variable [WithComputation] [Deep i]
  (c : Form E C (i+1)) (a₀ : TermAt E I (Marks i C)) (b₀ : TermAt E J (Marks i C))
include c a₀ b₀
variable (r₀ : TermAt E R (Marks i C)) (sp : Split (slotsAt c r₀) (bit E) p₀ q₀)
include r₀ sp

theorem atMarks : TermAt (slotsAt c r₀).bind (marks i C I J p₀) (Marks i (C ∘ Prod.fst)) :=
  let a := slotsAt c r₀
  selects (c.wk a.drop) (a₀.pull a.drop) (b₀.pull a.drop) sp.value

theorem unionAt : TermAt E (union i C I J R p₀) (Marks i C) :=
  batchAt c r₀ (atMarks c a₀ b₀ r₀ sp)

theorem overSide (k : Bool) (t₀ : TermAt E x (Slots i C (if k then I else J))) :
    TermAt E x (fill (sizes i C (marks i C I J p₀)) (fill q₀ (yesNo k))) :=
  t₀.conv (sizeEq c a₀ b₀ k (sp.recover (.refl E) (bitYN E k))).rev

theorem emitAt (k : Bool) (t₀ : TermAt E x (Slots i C (if k then I else J))) :
    TermAt E (emit i C I J R p₀ q₀ k x) (Slots i C (union i C I J R p₀)) :=
  indexAt c r₀ (atMarks c a₀ b₀ r₀ sp) (sp.give (.refl E) (bitYN E k))
    (overSide c a₀ b₀ r₀ sp k t₀)
variable (d : Form E T (i+1))
  (f₀ : TermAt E f (line (Slots i C I) T)) (g₀ : TermAt E g (line (Slots i C J) T))
include d f₀ g₀

theorem readsAt :
    TermAt (sizesAt c r₀ (atMarks c a₀ b₀ r₀ sp)).bind (reads i C I J T f g p₀) (valueType T) :=
  let v := sizesAt c r₀ (atMarks c a₀ b₀ r₀ sp)
  let z := (slotsAt c r₀).drop.comp v.drop
  applyAt (c.wk z) (a₀.pull z) (b₀.pull z) (d.wk z) (f₀.pull z) (g₀.pull z)
    (sp.value.pull v.drop) v.var

theorem mergeAt : TermAt E (merge i C I J R T f g p₀) (line (Slots i C (union i C I J R p₀)) T) :=
  heapAt c r₀ (atMarks c a₀ b₀ r₀ sp) d (readsAt c a₀ b₀ r₀ sp d f₀ g₀)

theorem emitEq (k : Bool) (t₀ : TermAt E x (Slots i C (if k then I else J))) :
    EqAt E (call (Slots i C (union i C I J R p₀)) T (merge i C I J R T f g p₀)
      (emit i C I J R p₀ q₀ k x)) (call (Slots i C (if k then I else J)) T (if k then f else g) x) T :=
  (heapEq c r₀ (atMarks c a₀ b₀ r₀ sp) d (readsAt c a₀ b₀ r₀ sp d f₀ g₀)
    (sp.give (.refl E) (bitYN E k)) (overSide c a₀ b₀ r₀ sp k t₀)).thenEq
    (takeEq c a₀ b₀ d f₀ g₀ k (sp.recover (.refl E) (bitYN E k)) t₀)

end

section
variable [WithComputation] [Deep i]
  (c : Form E C (i+1)) (a₀ : TermAt E I (Marks i C)) (b₀ : TermAt E J (Marks i C))
include c a₀ b₀
variable (r₀ : TermAt E R (Marks i C)) (sp : Split (slotsAt c r₀) (bit E) p₀ q₀)
include r₀ sp
variable (d : Form E T (i+1))
  (f₀ : TermAt E f (line (Slots i C I) T)) (g₀ : TermAt E g (line (Slots i C J) T))
include d f₀ g₀

theorem combined {F : Test X} (s : Test.Real E (i+1) T F)
    (left₀ : Filled E i C I T f F) (right₀ : Filled E i C J T g F)
    (x₀ : TermAt E x (Slots i C (union i C I J R p₀))) :
    F.here E (call (Slots i C (union i C I J R p₀)) T (merge i C I J R T f g p₀) x) := by
  let z := atMarks c a₀ b₀ r₀ sp
  let w := slotsAt c (unionAt c a₀ b₀ r₀ sp)
  let e := id1At c r₀ z x₀
  let t := id2At c r₀ z x₀
  let b := sp.take (.refl E) e
  let h₀ := takeAt c r₀ z (readsAt c a₀ b₀ r₀ sp d f₀ g₀) w.drop w.var
  let k := beta w (d.wk w.drop) h₀ x₀
  exact s.transport d k.second k.first (Coin.ofEq d k.second k.rev)
    (takeWith c a₀ b₀ d f₀ g₀ s left₀ right₀ b t)

theorem mergeFilled {F : Test X} (s : Test.Real E (i+1) T F)
    (left₀ : Filled E i C I T f F) (right₀ : Filled E i C J T g F) :
    Filled E i C (union i C I J R p₀) T (merge i C I J R T f g p₀) F := by
  intro Y L m x r x₀
  exact combined (c.wk r) (a₀.pull r) (b₀.pull r) (r₀.pull r) (sp.pull r)
    (d.wk r) (f₀.pull r) (g₀.pull r) (s.pull r) (fun e => left₀ (r.comp e))
    (fun e => right₀ (r.comp e)) x₀

end

end Pool

end

/-! Ordinary pairs at two displayed levels. -/
namespace Couple
def pairType (i j : Nat) (A B : Obj X) := Tall.carrier i j A (B ∘ Prod.fst)
def left (i j : Nat) (A B t : Obj X) := Tall.fst i j A (B ∘ Prod.fst) t
def right (i j : Nat) (A B t : Obj X) := Tall.snd i j A (B ∘ Prod.fst) t
def pair (i j : Nat) (A B x y : Obj X) := Tall.pair i j A (B ∘ Prod.fst) x y

variable (h : Form E A i) (k : Form E B j)
include h k

theorem format : Tall.Cell E i j A (B ∘ Prod.fst) := ⟨h,k.wk h.drop⟩

variable [Fits i] [Fits j]
theorem form : Form E (pairType i j A B) (max i j) := (format h k).form

theorem inside (p : TermAt E t (pairType i j A B)) : TermAt E (left i j A B t) A :=
  (format h k).before p
theorem outside (p : TermAt E t (pairType i j A B)) : TermAt E (right i j A B t) B :=
  (format h k).after p
theorem pack (p : TermAt E x A) (q : TermAt E y B) : TermAt E (pair i j A B x y) (pairType i j A B) :=
  (format h k).packAt p q

theorem first (p : TermAt E x A) (q : TermAt E y B) :
    EqAt E (left i j A B (pair i j A B x y)) x A :=
  (format h k).beforeEq p q (pack h k p q).same
theorem last (p : TermAt E x A) (q : TermAt E y B) :
    EqAt E (right i j A B (pair i j A B x y)) y B :=
  (format h k).afterEq p q (pack h k p q).same

theorem leftEq (e : EqAt E x y (pairType i j A B)) :
    EqAt E (left i j A B x) (left i j A B y) A :=
  let d := form h k
  sameBody d (h.wk d.drop) (inside (h.wk d.drop) (k.wk d.drop) d.var) e.first e.second e

theorem rightEq (e : EqAt E x y (pairType i j A B)) :
    EqAt E (right i j A B x) (right i j A B y) B :=
  let d := form h k
  sameBody d (k.wk d.drop) (outside (h.wk d.drop) (k.wk d.drop) d.var) e.first e.second e
end Couple

section
open Annotated.Layered.StableTest.Width (Marks Slots marksAt slotsAt Split)
variable {C T I J R f g u v w q : Obj X} {p₀ q₀ : Family X}
variable {F G : Test X} {s : Rule X}

section
structure BaseWidth (E : Base X) (i : Nat) (C : Obj X) [WithComputation] [Deep i] : Prop where
  carrier : Form E C (i+1)
  signals : ∃ (R : Obj X) (p q : Family X) (r₀ : TermAt E R (Marks i C)),
    Split (slotsAt carrier r₀) (bit E) p q

variable [WithComputation] [Deep i]

theorem BaseWidth.pull (h : BaseWidth E i C) (r : Arrow L E m) : BaseWidth L i (C ∘ m) := by
  obtain ⟨R,p,q,k,t⟩ := h.signals
  exact ⟨h.carrier.wk r,_,_,_,k.pull r,t.pull r⟩

/-- Every represented family of premises has an introduction rule.
The induction rule is strong, recording both proof and hypothesis. -/
def imageOf (i : Nat) (C I T f : Obj X) :=
  Range (i+1) T (Slots i C I) (call (Slots i C I ∘ Prod.fst) (T ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd)

structure Hull (E : Base X) (i : Nat) (C T : Obj X) (s : Rule X) (F : Test X) : Prop where
  real : Test.Real E (i+1) T F
  supply : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f x : Obj Y}, Arrow L E m →
    TermAt L I (Marks i (C ∘ m)) → TermAt L f (line (Slots i (C ∘ m) I) (T ∘ m)) →
    TermAt L x (T ∘ m) → Pool.Filled L i (C ∘ m) I (T ∘ m) f (F.to m) →
    (s.act m (imageOf i (C ∘ m) I (T ∘ m) f)).here L x → F.run L m x
  reduce : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → F.run L m x → (s.act m (F.to m)).here L x
  induction : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y} {G : Test Y}, Arrow L E m →
    Test.Real L (i+1) (T ∘ m) G →
    Growth.ProgressiveFor L (T ∘ m) (s.to m) (F.to m) G → TermAt L x (T ∘ m) →
    F.run L m x → G.here L x

omit [WithComputation] [Deep i] in
theorem Hull.pull (h : Hull E i C T s F) (r : Arrow L E m) :
    Hull L i (C ∘ m) (T ∘ m) (s.to m) (F.to m) :=
  ⟨Test.Real.pull h.real r,fun e => h.supply (r.comp e),fun e => h.reduce (r.comp e),
    fun e => h.induction (r.comp e)⟩

theorem saturate [Recipes] [WithTrees] [BottomRoom] (c : Form E C (i+1)) (d : Form E T (i+1))
    (p : Positive E (i+1) T s) : ∃ F, Hull E i C T s F := by
  obtain ⟨H,D,h⟩ := Growth.display c d p
  refine ⟨_,h.real c d,?_,?_,?_⟩
  · intro Y L m I f x r v k t₀ b z
    let c₁ := c.wk r
    let d₁ := d.wk r
    let a := slotsAt c₁ v
    exact (h.pull r).assemble c₁ d₁ (p.pull r) v t₀
      (use (a.wk a.drop) (d₁.wk a.drop) (k.pull a.drop) a.var) (b a.drop a.var) z
  · intro Y L m x r v a
    exact (h.pull r).unroll (c.wk r) (d.wk r) (p.pull r) v a
  · intro Y L m x G r u z v a
    exact (h.pull r).eliminate (c.wk r) (d.wk r) (p.pull r) u z v a

end

section
open Annotated.Layered.StableTest.Width (Bin fieldAt keyAt rootAt allAt bin)

def emptyTag (i : Nat) (C : Obj X) :=
  StableTest.Width.all i C (line (K (unit i)) (K Tall.falsehood))

variable [WithComputation] [Deep i]
theorem emptyTagAt (c : Form E C (i+1)) :
    TermAt E (emptyTag i C) (Marks i C) :=
  allAt c ((funSpace (one E i) (Tall.absurdForm E)).level (Nat.max_zero i))

theorem noPosition (c : Form E C (i+1)) (x₀ : TermAt E x (Slots i C (emptyTag i C))) :
    Coin E 0 (K Write.bool) (K yes) (K no) :=
  let e := emptyTagAt c
  let d := (funSpace (one E i) (Tall.absurdForm E)).level (Nat.max_zero i)
  let v := (keyAt c e x₀).conv (constBeta (bin c) (rootAt c e x₀) d)
  Able.arg ⟨_,v⟩ (one E i) (Tall.absurdForm E) ⟨_,sole E i⟩

def repeatOn (A T t : Obj X) := funOf A T (t ∘ Prod.fst)

omit [WithComputation] [Deep i] in
theorem repeatAt (h : Form E A j) (d : Form E T l) (t₀ : TermAt E t T) :
    TermAt E (repeatOn A T t) (line A T) :=
  funLam h d (t₀.pull h.drop)
omit [WithComputation] [Deep i] in
theorem repeatEq (h : Form E A j) (d : Form E T l) (t₀ : TermAt E t T) (a₀ : TermAt E a A) :
    EqAt E (call A T (repeatOn A T t) a) t T :=
  beta h (d.wk h.drop) (t₀.pull h.drop) a₀

theorem repeats (c : Form E C (i+1)) (v : TermAt E I (Marks i C))
    (d : Form E T (i+1)) (t₀ : TermAt E t T) (s₀ : Test.Real E (i+1) T F)
    (w : F.here E t) :
    Pool.Filled E i C I T (repeatOn (Slots i C I) T t) F := by
  intro Y L m x r x₀
  let d₁ := d.wk r
  let k := repeatEq ((slotsAt c v).wk r) d₁ (t₀.pull r) x₀
  exact Test.Real.transport (s₀.pull r) d₁ k.second k.first (Coin.ofEq d₁ k.second k.rev)
    (s₀.further t₀ w r)

end

section
variable [WithComputation] [Deep i] (c : Form E C (i+1)) (d : Form E T (i+1))
include c d

theorem realImage (v : TermAt E I (Marks i C)) (r : TermAt E f (line (Slots i C I) T)) :
    Test.Real E (i+1) T (imageOf i C I T f) :=
  let b := slotsAt c v
  covered d b (use (b.wk b.drop) (d.wk b.drop) (r.pull b.drop) b.var)

theorem fillAt (v : TermAt E I (Marks i C)) {k : Family X} (r : TermAt (slotsAt c v).bind k (T ∘ Prod.fst))
    (e : Test.Real E (i+1) T F) (w : F.run (slotsAt c v).bind Prod.fst k) :
    Pool.Filled E i C I T (funOf (Slots i C I) T k) F := by
  intro Y L m x f x₀
  let b := slotsAt c v
  let u := (slotsAt c v).wk f
  let a := beta u ((d.wk f).wk u.drop) (r.pull (f.pair b)) x₀
  let z := insertOver f b x₀
  exact Test.Real.transport (e.pull f) (d.wk f) a.second a.first (Coin.ofEq (d.wk f) a.second a.rev)
    (Test.Real.further (e.pull b.drop) r w z)

theorem imageAt {k : Family X} (v : TermAt E I (Marks i C))
    (r : TermAt (slotsAt c v).bind k (T ∘ Prod.fst)) :
    (imageOf i C I T (funOf (Slots i C I) T k)).run (slotsAt c v).bind Prod.fst k :=
  let b := slotsAt c v
  let h := b.wk b.drop
  let q := TermAt.pull (w := fun z : (X × Word) × Word => (z.1.1,z.2)) r (b.drop.pair b)
  let e := beta h ((d.wk b.drop).wk h.drop) q b.var
  ⟨_,b.var,Coin.ofEq (d.wk b.drop) e.first e⟩

namespace Hull
variable (p : Hull E i C T s F) (t₀ : TermAt E t T)
include p t₀
theorem vacuous [BottomRoom]
    (z : ∀ {G : Test X}, Test.Real E (i+1) T G → (s.act id G).here E t) :
    F.here E t := by
  let e := emptyTagAt c
  let r := repeatAt (slotsAt c e) d t₀
  refine p.supply (.refl E) e r t₀ ?_ (z (realImage c d e r))
  intro Y L m x f x₀
  have k := use ((slotsAt c e).wk f) (d.wk f) (r.pull f) x₀
  exact impossible (noPosition (c.wk f) x₀) (p.real f k)

theorem single (b : BaseWidth E i C) (x₀ : TermAt E x T) (h : F.here E x)
    (z : ∀ {G : Test X}, Test.Real E (i+1) T G → G.here E x → (s.act id G).here E t) :
    F.here E t := by
  obtain ⟨R,_,_,v,sp⟩ := b.signals
  let k := slotsAt c v
  let r := repeatAt k d x₀
  let y₀ := sp.give (.refl E) (trueBit E)
  let e := repeatEq k d x₀ y₀
  exact p.supply (.refl E) v r t₀ (repeats c v d x₀ p.real h)
    (z (realImage c d v r) ⟨_,y₀,Coin.ofEq d e.first e⟩)

theorem family {k : Family X} (v : TermAt E I (Marks i C))
    (r : TermAt (slotsAt c v).bind k (T ∘ Prod.fst))
    (w : F.run (slotsAt c v).bind Prod.fst k)
    (z : ∀ {G : Test X}, Test.Real E (i+1) T G → G.run (slotsAt c v).bind Prod.fst k →
      (s.act id G).here E t) : F.here E t :=
  let u := funLam (slotsAt c v) d r
  p.supply (.refl E) v u t₀ (fillAt c d v r p.real w)
    (z (realImage c d v u) (imageAt c d v r))

end Hull

end

namespace Hull
open Pool
variable [WithComputation] [Deep i]

theorem together (p : Hull E i C T s F) (b : BaseWidth E i C)
    (d : Form E T (i+1)) (t₀ : TermAt E t T)
    (x₀ : TermAt E x T) (h : F.here E x)
    {k : Family X} (v : TermAt E I (Marks i C))
    (r : TermAt (slotsAt b.carrier v).bind k (T ∘ Prod.fst))
    (w : F.run (slotsAt b.carrier v).bind Prod.fst k)
    (z : ∀ {G : Test X}, Test.Real E (i+1) T G → G.here E x →
      G.run (slotsAt b.carrier v).bind Prod.fst k → (s.act id G).here E t) : F.here E t := by
  let c := b.carrier
  obtain ⟨R,_,_,a₀,sp⟩ := b.signals
  let j₀ := slotsAt c a₀
  let e := slotsAt c v
  let u₀ := unionAt c a₀ v a₀ sp
  let f₀ := repeatAt j₀ d x₀
  let g₀ := funLam e d r
  let q := mergeAt c a₀ v a₀ sp d f₀ g₀
  refine p.supply (.refl E) u₀ q t₀
    (mergeFilled c a₀ v a₀ sp d f₀ g₀ p.real (repeats c a₀ d x₀ p.real h)
      (fillAt c d v r p.real w)) (z (realImage c d u₀ q) ?_ ?_)
  · let p₁ := sp.give (.refl E) (trueBit E)
    let l₁ := emitAt c a₀ v a₀ sp true p₁
    let q₁ := (emitEq c a₀ v a₀ sp d f₀ g₀ true p₁).thenEq (repeatEq j₀ d x₀ p₁)
    exact ⟨_,l₁,Coin.ofEq d q₁.first q₁⟩
  · let l₁ := e.drop
    let u := c.wk l₁
    let a₁ := a₀.pull l₁
    let b₁ := v.pull l₁
    let r₁ := sp.pull l₁
    let p₁ := emitAt u a₁ b₁ a₁ r₁ false e.var
    let q₁ := emitEq u a₁ b₁ a₁ r₁ (d.wk l₁) (f₀.pull l₁) (g₀.pull l₁) false e.var
    let t₁ := TermAt.pull (w := fun z : (X × Word) × Word => (z.1.1,z.2)) r (l₁.pair e)
    let h₁ := e.wk l₁
    let h₂ := q₁.thenEq (beta h₁ ((d.wk l₁).wk h₁.drop) t₁ e.var)
    exact ⟨_,p₁,Coin.ofEq (d.wk l₁) h₂.first h₂⟩

end Hull

end

end Annotated.Layered.Tableau
