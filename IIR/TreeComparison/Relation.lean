module

public import IIR.TreeComparison.Labels

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! Pointwise syntax for the exact width. Entries are typed after arbitrary
base change so that both nested binders can be instantiated. -/
namespace Annotated.Layered.Unified.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C : Widths X} {T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

section
abbrev Strip (X : Type) := X → Term → Term
abbrev Pairing (X : Type) := X → Term → Term → Term
def get (U : Strip X) (a : Obj X) : Obj X := fun q => U q (a q)
def atLeft (R : Pairing X) (a : Obj X) : Strip X := fun q => R q (a q)
def flipPair (R : Pairing X) : Pairing X := fun q a b => R q b a
def samples (I T f : Obj X) : Strip X := fun q a => val (I q) (T q) (f q) a
def pack (I T : Obj X) (U : Strip X) : Obj X := funOf I T (Function.uncurry U)
def universal (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (I : Obj X) (U : Strip X) :=
  s.each I (pack (Slots i C I) T U)
def forbid (s : Ops X) (U : Strip X) : Strip X := fun q a => s.opposite q (U q a)
def meeting (s : Ops X) (U V : Strip X) : Strip X := fun q a => s.joint q (U q a) (V q a)
def selected (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (I : Obj X) (U V : Strip X) :=
  s.deny (universal i C T s I (forbid s (meeting s U V)))
def entails (s : Ops X) (x y : Obj X) := s.deny (s.meet x (s.deny y))

def Typed (E : Base X) (A T : Obj X) (U : Strip X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → TermAt L (get (U ∘ m) a) (T ∘ m)
def BiTyped (E : Base X) (A B T : Obj X) (R : Pairing X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → TermAt L b (B ∘ m) →
    TermAt L (get (atLeft (R ∘ m) a) b) (T ∘ m)

variable {U V : Strip X} {R : Pairing X}

variable {A B : Obj X}

theorem Typed.pull (p : Typed E A T U) (e : Arrow L E m) :
    Typed L (A ∘ m) (T ∘ m) (U ∘ m) := fun l => p (e.comp l)
theorem BiTyped.turn (p : BiTyped E A B T R) : BiTyped E B A T (flipPair R) :=
  fun r b₀ a₀ => p r a₀ b₀
theorem BiTyped.after (p : BiTyped E A B T R) (e : Arrow L E m)
    {c : Obj Y} (c₀ : TermAt L c (A ∘ m)) : Typed L (B ∘ m) (T ∘ m) (atLeft (R ∘ m) c) :=
  fun l => p (e.comp l) (c₀.pull l)
theorem samplesAt (k : Form E A i) (u : Form E T j)
    (p : TermAt E f (line A T)) : Typed E A T (samples A T f) :=
  fun r a₀ => use (k.wk r) (u.wk r) (p.pull r) a₀
theorem Typed.packAt (p : Typed E A T U) (k : Form E A i) (u : Form E T j) :
    TermAt E (pack A T U) (line A T) :=
  funLam k u (p k.drop k.var)

theorem Typed.computes (p : Typed E A T U) (k : Form E A i) (u : Form E T j)
    (a₀ : TermAt E a A) : EqAt E (call A T (pack A T U) a) (get U a) T :=
  beta k (u.wk k.drop) (p k.drop k.var) a₀

variable (h : Syntax E i C T s)
include h

theorem deniedAt (p : Typed E A T U) : Typed E A T (forbid s U) :=
  fun r a₀ => h.deny r (p r a₀)
theorem jointAt (p : Typed E A T U) (q : Typed E A T V) : Typed E A T (meeting s U V) :=
  fun r a₀ => h.meet r (p r a₀) (q r a₀)
theorem entailsAt (p : TermAt E x T) (q : TermAt E y T) : TermAt E (entails s x y) T :=
  h.deny (.refl _) (h.meet (.refl _) p (h.deny (.refl _) q))

variable (k : TermAt E I (Marks i C))
include k

theorem universalAt (p : Typed E (Slots i C I) T U) :
    TermAt E (universal i C T s I U) T :=
  h.each (.refl _) k (p.packAt (slotsAt h.content k) h.syntaxTy)
theorem selectedAt (p : Typed E (Slots i C I) T U) (q : Typed E (Slots i C I) T V) :
    TermAt E (selected i C T s I U V) T :=
  h.deny (.refl _) (universalAt h k (deniedAt h (jointAt h p q)))

end

/-! Both comparisons recurse on the first tree. The reverse implication
transposes the matrix of already computed entries, never the recursion. -/
section
variable {U V : Strip X} {R : Pairing X}

def needs (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (J : Obj X)
    (U V : Strip X) (R : Pairing X) : Strip X := fun q a =>
  entails s (get U (K a)) (selected i C T s J V (atLeft R (K a))) q
def matching (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (I J : Obj X)
    (U V : Strip X) (R : Pairing X) :=
  universal i C T s I (needs i C T s J U V R)
def agreeing (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (I J : Obj X)
    (U V : Strip X) (R : Pairing X) :=
  s.meet (matching i C T s I J U V R) (matching i C T s J I V U (flipPair R))

variable [Kit]
def answer (i : Nat) (C : Widths X) (T : Obj X) := line (Tree i C T) T
def cross (i : Nat) (C : Widths X) (T I g y : Obj X) : Pairing X := fun q a b =>
  val (Tree i C T q) (T q) (val (Slots i C I q) (answer i C T q) (g q) a)
    (child i C T y (K b) q)
def signs (i : Nat) (C : Widths X) (T y : Obj X) :=
  samples (items i C T y) T (sign i C T y)
def compareBody (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (I f g y : Obj X) :=
  agreeing i C T s I (dom i C T y) (samples (Slots i C I) T f)
    (signs i C T y) (cross i C T I g y)
def compareStep (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (I f g : Obj X) :=
  funOf (Tree i C T) T (compareBody i (C ∘ Prod.fst) (T ∘ Prod.fst) (s.to Prod.fst)
    (I ∘ Prod.fst) (f ∘ Prod.fst) (g ∘ Prod.fst) Prod.snd)
def compareAction (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (z g : Obj X) :=
  compareStep i C T s (mark i C T z) (rule i C T z) g
def compareHandler (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) : Handler X :=
  fun q z _ g => compareAction i C T s (K z) (K g) q
def compareAll (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) :=
  iterate i i (Label i C T) (arity i C T) (answer i C T)
    (compareHandler i C T s)
def compareOne (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (x : Obj X) :=
  call (Tree i C T) (answer i C T) (compareAll i C T s) x
def equal (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (x y : Obj X) :=
  call (Tree i C T) T (compareOne i C T s x) y
def related (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (x y : Obj X) : Strip X :=
  fun q a => equal i C T s x (child i C T y (K a)) q
def member (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (x y : Obj X) :=
  selected i C T s (dom i C T y) (signs i C T y) (related i C T s x y)

def similar (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :=
  Mahlo.Place.right D (equal i C T s x y)
def belongs (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :=
  Mahlo.Place.right D (member i C T s x y)
def lights (i : Nat) (C : Widths X) (T : Obj X) (D : Grid X) (x : Obj X) :=
  hi D (items i C T x) T (sign i C T x)
def pairs (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :
    Mahlo.Place.Matrix X := fun q a b =>
  similar i C T s D (child i C T x (K a)) (child i C T y (K b)) q
def neighbors (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) (x y : Obj X) :
    Grid X := fun q b => similar i C T s D x (child i C T y (K b)) q

end

/-! The iteration has constant target Tree → T at level i. -/
section
variable {U V : Strip X} {R : Pairing X}

variable (h : Syntax E i C T s)
include h

theorem matchingAt (k : TermAt E I (Marks i C)) (l : TermAt E J (Marks i C))
    (p : Typed E (Slots i C I) T U) (q : Typed E (Slots i C J) T V)
    (r : BiTyped E (Slots i C I) (Slots i C J) T R) :
    TermAt E (matching i C T s I J U V R) T := by
  apply universalAt h k
  intro Y L m a u a₀
  exact entailsAt (h.pull u) (p u a₀)
    (selectedAt (h.pull u) (l.pull u) (q.pull u) (r.after u a₀))

theorem agreeingAt (k : TermAt E I (Marks i C)) (l : TermAt E J (Marks i C))
    (p : Typed E (Slots i C I) T U) (q : Typed E (Slots i C J) T V)
    (r : BiTyped E (Slots i C I) (Slots i C J) T R) :
    TermAt E (agreeing i C T s I J U V R) T :=
  h.meet (.refl _) (matchingAt h k l p q r) (matchingAt h l k q p r.turn)

variable [Kit] [Supported i] [Fits i]

theorem answerAt : Form E (answer i C T) i :=
  (funSpace (treeAt h.content h.syntaxTy) h.syntaxTy).level (Nat.max_self _)

theorem signsAt (p : TermAt E x (Tree i C T)) :
    Typed E (items i C T x) T (signs i C T x) :=
  samplesAt (itemsAt h.content h.syntaxTy p) h.syntaxTy (signAt h.content h.syntaxTy p)

theorem crossAt (k : TermAt E I (Marks i C))
    (g₀ : TermAt E g (line (Slots i C I) (answer i C T))) (p : TermAt E y (Tree i C T)) :
    BiTyped E (Slots i C I) (items i C T y) T (cross i C T I g y) := by
  intro Y L m a b r a₀ b₀
  let c := h.content.wk r
  let t := h.syntaxTy.wk r
  exact use (treeAt c t) t
    (use (slotsAt c (k.pull r)) (answerAt (h.pull r)) (g₀.pull r) a₀)
    (childAt c t (p.pull r) b₀)

theorem compareBodyAt (k : TermAt E I (Marks i C))
    (f₀ : TermAt E f (line (Slots i C I) T))
    (g₀ : TermAt E g (line (Slots i C I) (answer i C T))) (p : TermAt E y (Tree i C T)) :
    TermAt E (compareBody i C T s I f g y) T :=
  agreeingAt h k (domAt h.content h.syntaxTy p)
    (samplesAt (slotsAt h.content k) h.syntaxTy f₀) (signsAt h p) (crossAt h k g₀ p)

theorem compareStepAt (k : TermAt E I (Marks i C))
    (f₀ : TermAt E f (line (Slots i C I) T))
    (g₀ : TermAt E g (line (Slots i C I) (answer i C T))) :
    TermAt E (compareStep i C T s I f g) (answer i C T) := by
  let l := treeAt h.content h.syntaxTy
  exact funLam l h.syntaxTy (compareBodyAt (h.pull l.drop) (k.pull l.drop)
    (f₀.pull l.drop) (g₀.pull l.drop) l.var)

theorem restrictAnswers (k : TermAt E z (Label i C T))
    (g₀ : TermAt E g (line (width i C T z) (answer i C T))) :
    TermAt E g (line (Slots i C (mark i C T z)) (answer i C T)) :=
  let e := widthEq h.content h.syntaxTy k
  g₀.conv (funEq e.first e (answerAt h).same)

theorem compareValid :
    Step E i (Label i C T) (arity i C T) (answer i C T) (compareHandler i C T s) := by
  intro Y L m a b g r a₀ _ g₀
  let c := h.content.wk r
  let t := h.syntaxTy.wk r
  exact compareStepAt (h.pull r) (markAt c t a₀)
    (ruleAt c t a₀) (restrictAnswers (h.pull r) a₀ g₀)

theorem compareAllAt :
    TermAt E (compareAll i C T s) (line (Tree i C T) (answer i C T)) :=
  (Supported.realize (system h.content h.syntaxTy)).iterates (answerAt h) (compareValid h)

theorem compareOneAt (p : TermAt E x (Tree i C T)) :
    TermAt E (compareOne i C T s x) (answer i C T) :=
  use (treeAt h.content h.syntaxTy) (answerAt h) (compareAllAt h) p

theorem equalAt (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) :
    TermAt E (equal i C T s x y) T :=
  use (treeAt h.content h.syntaxTy) h.syntaxTy (compareOneAt h p) q

theorem relatedAt (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) :
    Typed E (items i C T y) T (related i C T s x y) :=
  fun r a₀ => equalAt (h.pull r) (p.pull r)
    (childAt (h.content.wk r) (h.syntaxTy.wk r) (q.pull r) a₀)

theorem memberAt (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) :
    TermAt E (member i C T s x y) T :=
  selectedAt h (domAt h.content h.syntaxTy q) (signsAt h q) (relatedAt h p q)

end

/-! Reading at an arbitrary open tree. The fold path, not equality with
the reconstructed tree, suffices. Each child keeps its explicit arity. -/
set_option Elab.async false
section
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Kit] [Supported i]

def childAnswers (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (x : Obj X) :=
  chain (width i C T (top i C T x)) (Tree i C T) (answer i C T)
    (compareAll i C T s) (down i C T x)
def equation (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (x y : Obj X) :=
  compareBody i C T s (dom i C T x) (sign i C T x) (childAnswers i C T s x) y

variable [Fits i] (h : Syntax E i C T s)
include h

theorem childAnswersAt (p : TermAt E x (Tree i C T)) :
    TermAt E (childAnswers i C T s x) (line (width i C T (top i C T x)) (answer i C T)) :=
  let u := Supported.realize (system h.content h.syntaxTy)
  compose ((system h.content h.syntaxTy).field (u.heading p)) u.tree (answerAt h) (compareAllAt h) (u.familyBelow p)

theorem childAnswersFor (p : TermAt E x (Tree i C T)) :
    TermAt E (childAnswers i C T s x) (line (items i C T x) (answer i C T)) :=
  restrictAnswers h (topAt h.content h.syntaxTy p) (childAnswersAt h p)

theorem childAnswersEq (p : TermAt E x (Tree i C T)) (a₀ : TermAt E a (items i C T x)) :
    EqAt E (call (items i C T x) (answer i C T) (childAnswers i C T s x) a)
      (compareOne i C T s (child i C T x a)) (answer i C T) := by
  let u := Supported.realize (system h.content h.syntaxTy)
  let e := widthEq h.content h.syntaxTy (u.heading p)
  let k := a₀.conv e.rev
  let v := answerAt h
  let g := compareAllAt h
  let d := u.familyBelow p
  let b := composeBeta e.first u.tree v g d k
  let m := arrowAlong e u.tree.same d.same k.same
  exact ((arrowAlong e v.same (childAnswersAt h p).same k.same).rev.thenEq b).thenEq
    (arrowEq u.tree v g.same m.first m)

theorem crossEq (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T))
    (a₀ : TermAt E a (items i C T x)) (b₀ : TermAt E b (items i C T y)) :
    EqAt E (get (atLeft (cross i C T (dom i C T x) (childAnswers i C T s x) y) a) b)
      (equal i C T s (child i C T x a) (child i C T y b)) T :=
  let z := childAt h.content h.syntaxTy q b₀
  arrowEq (treeAt h.content h.syntaxTy) h.syntaxTy (childAnswersEq h p a₀) z z.same

end

/-! Record reindexing before specializing the recursive handler. -/
section
variable [Kit]
omit [Book] in
theorem compareBodyMove (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (I f g y : Obj X)
    (m : Y → X) :
    compareBody i C T s I f g y ∘ m =
      compareBody i (C ∘ m) (T ∘ m) (s.to m) (I ∘ m) (f ∘ m) (g ∘ m) (y ∘ m) := rfl

omit [Book] in
theorem compareStepMove (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (I f g : Obj X)
    (m : Y → X) :
    compareStep i C T s I f g ∘ m =
      compareStep i (C ∘ m) (T ∘ m) (s.to m) (I ∘ m) (f ∘ m) (g ∘ m) :=
  congrArg (funOf (Tree i C T ∘ m) (T ∘ m)) (compareBodyMove i (C ∘ Prod.fst)
    (T ∘ Prod.fst) (s.to Prod.fst) (I ∘ Prod.fst) (f ∘ Prod.fst) (g ∘ Prod.fst)
    Prod.snd (fun p : Y × Term => (m p.1,p.2)))

omit [Book] in
theorem compareActionMove (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (z g : Obj X)
    (m : Y → X) :
    compareAction i C T s z g ∘ m =
      compareAction i (C ∘ m) (T ∘ m) (s.to m) (z ∘ m) (g ∘ m) :=
  compareStepMove i C T s (mark i C T z) (rule i C T z) g m

omit [Book] in
theorem compareApplied (C : Widths X) (T : Obj X) (s : Ops X) (i : Nat) (z b g : Obj X) :
    applied (compareHandler i C T s) z b g = compareAction i C T s z g := by
  funext q
  let e := fun _ : Unit => q
  let p := compareActionMove i C T s (K (z q)) (K (g q)) e
  let l := compareActionMove i C T s z g e
  exact (congrFun p ()).trans (congrFun l ()).symm

end

section
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Kit] [Supported i]

variable [Fits i] (h : Syntax E i C T s)
include h
theorem compareBeta (k : TermAt E I (Marks i C))
    (f₀ : TermAt E f (line (Slots i C I) T))
    (g₀ : TermAt E g (line (Slots i C I) (answer i C T))) (q : TermAt E y (Tree i C T)) :
    EqAt E (call (Tree i C T) T (compareStep i C T s I f g) y)
      (compareBody i C T s I f g y) T := by
  let l := treeAt h.content h.syntaxTy
  let r := l.drop
  exact beta l (h.syntaxTy.wk r)
    (compareBodyAt (h.pull r) (k.pull r) (f₀.pull r) (g₀.pull r) l.var) q

theorem byReconstruction (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) :
    EqAt E (equal i C T s (rebuilt i (Label i C T) (arity i C T) x) y)
      (equation i C T s x y) T := by
  let u := Supported.realize (system h.content h.syntaxTy)
  let e := u.iteratesBeta (answerAt h) (compareValid h) (u.heading p) (u.familyBelow p)
  have a := e
  rw [compareApplied] at a
  exact (arrowEq u.tree h.syntaxTy a q q.same).thenEq
    (compareBeta h (domAt h.content h.syntaxTy p) (signAt h.content h.syntaxTy p)
      (childAnswersFor h p) q)

end

/-! Paths and judgmental equality both transport a guard at a fixed world. -/
section
variable [Fits i] (h : Logic E i C T s M D)
include h

theorem guardPath (x₀ : TermAt E x T) (y₀ : TermAt E y T) (w₀ : Here E M w)
    (p : Able E (equate i T x y)) :
    Has E (Mahlo.Place.right D x) w ↔ Has E (Mahlo.Place.right D y) w := by
  let u := h.syntaxAt.syntaxTy
  exact bothPaths u ((h.fixed u.drop u.var).typed.use (w₀.pull u.drop)) x₀ y₀ p

omit [Fits i] in
theorem guardEq (e : EqAt E x y T) (w₀ : Here E M w) :
    Has E (Mahlo.Place.right D x) w ↔ Has E (Mahlo.Place.right D y) w := by
  let u := h.syntaxAt.syntaxTy
  let q := sameFill u ((h.fixed u.drop u.var).typed.use (w₀.pull u.drop)) e.first e.second e
  exact ⟨fun p => p.byEq q,fun p => p.byEq q.rev⟩

end

section
variable [Kit] [Supported i]
variable [Fits i]
theorem readOpen (u : Logic E i C T s M D)
    (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) (w₀ : Here E M w) :
    Has E (similar i C T s D x y) w ↔
    Has E (Mahlo.Place.right D (equation i C T s x y)) w := by
  let a := u.syntaxAt
  let v := Supported.realize (system a.content a.syntaxTy)
  let z := v.cons (v.heading p) (v.familyBelow p)
  let h₀ := answerAt a
  let r := h₀.drop
  let b := use (v.tree.wk r) (a.syntaxTy.wk r) h₀.var (q.pull r)
  let l := (u.fixed r b).typed.use (w₀.pull r)
  exact (bothPaths h₀ l (compareOneAt a z) (compareOneAt a p)
    (v.foldPath h₀ (compareValid a) p)).symm.trans
    (guardEq u (byReconstruction a p q) w₀)

end

end Annotated.Layered.Unified.Width.SameLevel
