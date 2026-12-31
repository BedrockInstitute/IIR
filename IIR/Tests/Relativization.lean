module

public import IIR.Tests.Comparison

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Recompute the comparison guard after each substitution. Use judgemental
computation only at constructors. -/
omit [Book] [WithTrees] in
theorem stepMove (i : Nat) (F t : Obj X) (m : Y → X) :
    compareStep i F t ∘ m = compareStep i (F ∘ m) (t ∘ m) := by
  funext q a b g
  let k := fun p : (Y × Word) × Word => ((m p.1.1,p.1.2),p.2)
  exact congrFun (actionMove i (next (next F)) (next (next t))
    (next Prod.snd) Prod.snd k) ((q,a),g)

omit [Book] [WithTrees] in
theorem compilerMove (i : Nat) (F t : Obj X) (m : Y → X) :
    compareNames i F t ∘ m = compareNames i (F ∘ m) (t ∘ m) := by
  unfold compareNames
  rw [moveFold,stepMove]
  rfl

omit [Book] [WithTrees] in
theorem equalMove (i : Nat) (F t x y : Obj X) (m : Y → X) :
    equalNames i F t x y ∘ m =
      equalNames i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := by
  unfold equalNames
  rw [actMove,actMove,compilerMove]
  rfl

variable (s : Sense E i i F M D) (h : Lit E F M D t)
include s h
theorem compareBeta [Deep i] (a₀ : TermAt E a (label i (Name i F)))
    (b₀ : TermAt E b (Canopy.branch (i+1) (label i (Name i F)) (span i (Name i F)) a)) :
    EqAt E (call (Name i (Name i F)) (answerType i F) (compareNames i F t) (raw i (Name i F) a b))
      (compareAction i F t a (Canopy.chain (see (i+1) (label i (Name i F)) (span i (Name i F)) a) (Name i (Name i F)) (answerType i F) (compareNames i F t) b)) (answerType i F) := by
  have e := (spine s.namesTy).iteratesBeta (answerTypeAt s) (stepTyped s h) a₀ b₀
  rw [← show ObjectTrees.applied (compareStep i F t) a b (Canopy.chain (see (i+1) (label i (Name i F)) (span i (Name i F)) a) (Name i (Name i F)) (answerType i F) (compareNames i F t) b) =
      compareAction i F t a (Canopy.chain (see (i+1) (label i (Name i F)) (span i (Name i F)) a) (Name i (Name i F)) (answerType i F) (compareNames i F t) b) from
        acting i F t id a b (Canopy.chain (see (i+1) (label i (Name i F)) (span i (Name i F)) a) (Name i (Name i F)) (answerType i F) (compareNames i F t) b)]
  exact e

end

section
/-! Unfold once at an arbitrary open left name, retaining the recursive call on each
of its children. -/
def childFunctions (i : Nat) (F t x : Obj X) :=
  restrict i (i+1) (Ix i (Name i F) x) (answerType i F)
    (Canopy.chain (see (i+1) (label i (Name i F)) (span i (Name i F)) (root i (Name i F) x)) (Name i (Name i F)) (answerType i F) (compareNames i F t) (tail i (Name i F) x))
def equation (i : Nat) (F t x y : Obj X) :=
  compareBody i F t (Ix i (Name i F) x) (gate i (Name i F) x) (childFunctions i F t x) y

theorem matchFunctionBeta [Deep i] (s : Sense E i i F M D) (h : Lit E F M D t)
    (k : Form E I i) (f₀ : TermAt E f (line I (Name i F)))
    (g₀ : TermAt E g (line I (answerType i F))) (y₀ : TermAt E y (Name i (Name i F))) :
    EqAt E (call (Name i (Name i F)) (Name i F) (matchFunction i F t I f g) y) (compareBody i F t I f g y) (Name i F) := by
  let A := (decode s).namesTy
  let r := A.drop
  have e : fill (compareBody i (next F) (next t) (next I) (next f) (next g) Prod.snd) y =
      compareBody i F t I f g y :=
    compareBodyMove i (next F) (next t) (next I) (next f) (next g) Prod.snd (fun q => (q,y q))
  rw [← e]
  exact Script.beta A (s.namesTy.wk r)
    (compareBodyAt (s.pull r) (k.wk r) (g₀.pull r) (h.pull r) (f₀.pull r) A.var) y₀

omit [Recipes] [WithTrees] in
theorem childApplied [Deep i] {J A V : Obj X}
    (k : Form E I i) (h : Form E J (i+1)) (t₀ : Form E V (i+1))
    (d : TermAt E f (line J V))
    (e : Same E A (Registry.pad i (i+1) I) (i+1))
    (g : TermAt E b (line A J)) (a₀ : TermAt E a I) :
    EqAt E (call I V (restrict i (i+1) I V (Canopy.chain A J V f b)) a)
      (call J V f (call I J (restrict i (i+1) I J b) a)) V := by
  let c := e.first
  let p := compose c h t₀ d g
  let y := Registry.plus (j := i+1) k a₀
  let g' := g.conv (funEq c e h.same)
  let p' := p.conv (funEq c e t₀.same)
  let u₀ := y.conv e.rev
  let a₁ := use k h (restrictAt k h g') a₀
  let eq := (restrictBeta k h g' a₀).thenEq (arrowAlong e.rev h.same g'.same y.same)
  exact (((restrictBeta k t₀ p' a₀).thenEq
    (arrowAlong e.rev t₀.same p'.same y.same)).thenEq (composeBeta c h t₀ d g u₀)).thenEq
    (arrowEq h t₀ d.same a₁ eq).rev

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F)))
include s h x₀
theorem childFunctionsAt [Deep i] :
    TermAt E (childFunctions i F t x) (line (Ix i (Name i F) x) (answerType i F)) := by
  let p := spine s.namesTy
  let a₀ := p.heading x₀
  exact restrictAnswers s a₀ (compose (p.field a₀) (decode s).namesTy
    (answerTypeAt s) (compareNamesAt s h) (p.familyBelow x₀))

theorem childBeta [Deep i] (a₀ : TermAt E a (Ix i (Name i F) x)) :
    EqAt E (call (Ix i (Name i F) x) (answerType i F) (childFunctions i F t x) a)
      (call (Name i (Name i F)) (answerType i F) (compareNames i F t) (below i (Name i F) x a)) (answerType i F) := by
  let p := spine s.namesTy
  exact childApplied (size s.namesTy x₀) (decode s).namesTy (answerTypeAt s) (compareNamesAt s h)
    (spanBeta s.namesTy (p.heading x₀)) (p.familyBelow x₀) a₀

variable (y₀ : TermAt E y (Name i (Name i F)))
include y₀

theorem equationAt [Deep i] : TermAt E (equation i F t x y) (Name i F) :=
  compareBodyAt s (size s.namesTy x₀) (childFunctionsAt s h x₀) h (gates s.namesTy x₀) y₀

theorem byConstructor [Deep i] :
    EqAt E (equalNames i F t
      (raw i (Name i F) (root i (Name i F) x) (tail i (Name i F) x)) y)
      (equation i F t x y) (Name i F) := by
  let p := spine s.namesTy
  let b := compareBeta s h (p.heading x₀) (p.familyBelow x₀)
  let A := (decode s).namesTy
  exact (arrowEq A s.namesTy b y₀ y₀.same).thenEq
    (matchFunctionBeta s h (size s.namesTy x₀) (gates s.namesTy x₀)
      (childFunctionsAt s h x₀) y₀)

end

section
/-! Return from the reconstructed constructor to the arbitrary open left name by
transport along object-level identity alone. -/
variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s h x₀ y₀

theorem followPath [Deep i] (z₀ : TermAt E z (Name i (Name i F))) (w₀ : Here E M w)
    (e : Able E (ObjectTrees.equate (i+1) (Name i (Name i F)) x z)) :
    Has E (formula i F M D (equalNames i F t x y)) w ↔
    Has E (formula i F M D (equalNames i F t z y)) w := by
  let u := decode s
  let A := u.namesTy
  let r := A.drop
  let k := use (A.wk r) (answerTypeAt s |>.wk r) ((compareNamesAt s h).pull r) A.var
  let f := use (A.wk r) (s.namesTy.wk r) k (y₀.pull r)
  exact ObjectTrees.bothPaths A ((u.light r f).typed.use (w₀.pull r)) x₀ z₀ e

theorem readEquation [Deep i] (w₀ : Here E M w) :
    Has E (formula i F M D (equalNames i F t x y)) w ↔
    Has E (formula i F M D (equation i F t x y)) w := by
  let p := spine s.namesTy
  let v := p.reconstruction x₀
  let e := (decode s).guardEq (equalNamesAt s h v y₀) (equationAt s h x₀ y₀)
    (byConstructor s h x₀ y₀) w₀
  let u := decode s
  let A := answerTypeAt s
  let r := A.drop
  let q := use (u.namesTy.wk r) (s.namesTy.wk r) A.var (y₀.pull r)
  let d := (u.light r q).typed.use (w₀.pull r)
  exact (ObjectTrees.bothPaths A d (use u.namesTy A (compareNamesAt s h) v)
    (use u.namesTy A (compareNamesAt s h) x₀)
    (p.foldPath A (stepTyped s h) x₀)).symm.trans
    ⟨fun a => a.byEq e,fun a => a.byEq e.rev⟩

end

section
/-! Each locally well-founded formula admits a small table preserving its
interpretation. -/
omit [Recipes] [Book] [WithTrees] in
theorem familyAt (i : Nat) (M : Room X) (m : Y → X) :
    family i M.pt ∘ m = family i (M.to m).pt := rfl

theorem inferName [Deep i] {T : Property X} {l : Nat} [Layered.Fits l] (h : Form E (family i M.pt) (i+1))
    (test : Say (names h).bind l (asks T)) (x₀ : TermAt E x (localNames i M))
    (stepAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (localNames i (M.to m)) →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {a : Obj Z}, Arrow K L n →
        TermAt K a (Ix i (family i (M.to m).pt) y ∘ n) →
        T K (m ∘ n) (below i (family i ((M.to m).to n).pt) (y ∘ n) a)) → T L m y) :
    T E id x := by
  refine infer (T := T) h test x₀ ?_
  intro Y L m y r y₀ ih
  rw [familyAt] at y₀
  refine stepAt r y₀ ?_
  intro Z K n a t b
  rw [←familyAt] at b
  have q := ih t b
  rw [familyAt] at q
  exact q

theorem completeTable [Deep i] (u : View E i i M N π) (x₀ : TermAt E x (localNames i M))
    (q : Small E i N (requests i M N π x)) : Small E i N (track i M N π x) := by
  obtain ⟨_,h,e⟩ := q
  refine ⟨_,h,?_⟩
  intro Y L m d f t g v
  exact finishAt u x₀ t v.obeys.view (e t g v)

theorem surveyName [Deep i] (u : View E i i M N π) :
    Say (names (famTy u.source.points)).bind (i+1) (asks (supported i M N π)) := by
  let k := names (famTy u.source.points)
  let h := k.var
  change TermAt k.bind Prod.snd (localNames i M ∘ Prod.fst) at h
  rw [reName] at h
  have z := giveTable (u.pull k.drop) h
  refine z.congr ?_
  intro Y L m r
  exact Iff.rfl

theorem supportStep [Deep i] (u : View E i i M N π)
    (r : Arrow L E m) {y : Obj Y} (y₀ : TermAt L y (localNames i (M.to m)))
    (b : ∀ {Z : Type} {K : Base Z} {n : Z → Y} {a : Obj Z}, Arrow K L n →
        TermAt K a (Ix i (family i (M.to m).pt) y ∘ n) →
        supported i M N π K (m ∘ n) (below i (family i ((M.to m).to n).pt) (y ∘ n) a)) :
    supported i M N π L m y := by
  refine completeTable (u.pull r) y₀ (compileAll (u.pull r) y₀ ?_)
  intro Z K n a t z
  exact b t z

theorem support [Deep i] (u : View E i i M N π) (x₀ : TermAt E x (localNames i M)) :
    Small E i N (track i M N π x) := by
  let l := famTy u.source.points
  refine inferName (T := supported i M N π) l (surveyName u) x₀ ?_
  intro Y L m y r y₀ b
  exact supportStep u r y₀ b

end

end

section
/-! When two projections yield mutually reachable old positions, the two
interpretations of an atom agree. -/
variable [Book] [Recipes] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
variable {σ : Place.Row X} {R : Room X}

omit [Recipes] in
theorem parallelRow (u : View E i i M N π) (v : View E i i M N σ)
    (p : AddressClosure.Parallel E M N π σ) (h : Fixed E M i P) :
    Equivalent E N (reading N π P) (reading N σ P) := by
  intro Y L m w r w₀
  refine (u.target.pull r).exchangeBoth ((u.form h.typed).pull r)
    ((v.form h.typed).pull r) w₀ ?_
  intro Z K n a s a₀
  let b := r.comp s
  let a₁ := u.maps b a₀
  let a₂ := v.maps b a₀
  exact ⟨h.move b a₁ a₂ (p.forward b a₀),h.move b a₂ a₁ (p.backward b a₀)⟩

omit [Recipes] in
theorem directKept (s : Site E i M) (l : Fixed E M i P) (r : Fixed E M i Q)
    (h : Equivalent E M P Q) : Kept E M M (Place.direct X) i i P Q :=
  ⟨l,r,fun u a₀ => ((l.pull u).reflectAt (s.pull u) a₀).trans (h u a₀)⟩

omit [Recipes] in
theorem directEq (s : Site E i M) (t : Kept E M M (Place.direct X) i i P Q) :
    Equivalent E M P Q :=
  fun ⦃_ _ _ _⦄ u a₀ => ((t.before.pull u).reflectAt (s.pull u) a₀).symm.trans (t.agrees u a₀)

omit [Recipes] in
theorem parallelLight (u : View E i i M N π) (v : View E i i M N σ)
    (p : AddressClosure.Parallel E M N π σ) (h : Fixed E M i P) :
    Kept E N N (Place.direct X) i i (reading N π P) (reading N σ P) :=
  directKept u.target ((u.result h.typed).levelAt (Nat.max_self _))
    ((v.result h.typed).levelAt (Nat.max_self _)) (parallelRow u v p h)

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Express correctness of the comparison of two given names as a question in the
object calculus. -/
def logicalEq (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  similar i i (Name i F) M (values i F M D) x y

omit [Book] [WithTrees] in
theorem nameMove (i : Nat) (F : Obj X) (m : Y → X) :
    Name i F ∘ m = Name i (F ∘ m) := rfl

omit [Book] [WithTrees] in
theorem logicalMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    logicalEq i F M D x y ∘ m =
    logicalEq i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := by
  unfold logicalEq similar
  rw [← valueMove, ← nameMove]
  rfl

structure Accurate (E : Base X) (i : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x y : Obj X) : Prop where
  accepts : Represents E i F M D (equalNames i F t x y) (logicalEq i F M D x y)

def comparisonAt (i : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x y : Obj X) : Question X :=
  fun L m => Accurate L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) (y ∘ m)

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s h x₀ y₀

theorem sayAccuracy [Deep i] : Say E (i+1) (comparisonAt i F M D t x y) := by
  let k := equalNamesAt s h x₀ y₀
  let p := fixed s k
  let q := (decode s).similarAt x₀ y₀
  refine (sayKept (View.idAt s.site) p q).congr ?_
  intro Y L m r
  unfold remains
  change Kept L (M.to m) (M.to m) (Place.direct Y) i i
    (formula i F M D (equalNames i F t x y) ∘ m) (logicalEq i F M D x y ∘ m) ↔ _
  rw [move,equalMove,logicalMove]
  let a := s.pull r
  let b := equalNamesAt a (h.pull r) (x₀.pull r) (y₀.pull r)
  let c := (decode a).similarAt (x₀.pull r) (y₀.pull r)
  exact ⟨fun e => ⟨⟨b,c,directEq a.site e⟩⟩,
    fun e => directKept a.site (fixed a b) c e.accepts.reads⟩

end

section
/-! Induct simultaneously over all later substitutions and right names, avoiding any
external decision of name equality. -/
structure Total (E : Base X) (i : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x : Obj X) : Prop where
  test : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
    Arrow L E m → TermAt L y (Name i (Name i (F ∘ m))) →
    Accurate L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) y

def allRights (i : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t : Obj X) : Property X :=
  fun L m x => Total L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) x

omit [WithTrees] in
theorem eachTest (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (t x : Obj X)
    (L : Base Y) (m : Y → X) :
    Question.each (Name i (Name i F))
      (comparisonAt i (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next t) (next x) Prod.snd) L m ↔
        allRights i F M D t L m (x ∘ m) := by
  constructor
  · intro a
    refine ⟨?_⟩
    intro Z K n y u y₀
    have h : TermAt K y (Name i (Name i F) ∘ m ∘ n) := by
      rw [nameMove,nameMove]
      exact y₀
    exact a u h
  · intro a Z K n y u y₀
    rw [nameMove,nameMove] at y₀
    exact a.test u y₀

omit [WithTrees] in
theorem givenSecond (j : Form E (Name i (Name i F)) (i+1))
    (a : Say j.bind (i+1)
      (comparisonAt i (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next t) (next x) Prod.snd)) :
    Say E (i+1) (fun L m => allRights i F M D t L m (x ∘ m)) := by
  refine (Say.each j a (Nat.le_refl _)).congr ?_
  intro Y L m e
  exact eachTest i F M D t x L m

theorem sayAllRights [Deep i] (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) :
    Say E (i+1) (fun L m => allRights i F M D t L m (x ∘ m)) := by
  let A := (decode s).namesTy
  let r := A.drop
  exact givenSecond A (sayAccuracy (s.pull r) (h.pull r) (x₀.pull r) A.var)

theorem sayInduction [Deep i] (s : Sense E i i F M D) (h : Lit E F M D t) :
    Say (names s.namesTy).bind (i+1) (asks (allRights i F M D t)) := by
  let A := names s.namesTy
  refine (sayAllRights (s.pull A.drop) (h.pull A.drop) A.var).congr ?_
  intro Y L m r
  exact Iff.rfl

end

section
/-! Verify judgemental computation at an open branch and recover the semantic
comparison row by row. -/
def entries (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  VTree.cells i i (Name i F) M (values i F M D) x y

def entry (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y a b : Obj X) :=
  Place.right (slice (entries i F M D x y) a) b

omit [Book] [WithTrees] in
theorem entriesMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    entries i F M D x y ∘ m =
      entries i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := by
  unfold entries VTree.cells recursive
  rw [← valueMove,← nameMove]
  rfl

omit [Book] [WithTrees] in
theorem entryMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y a b : Obj X)
    (m : Y → X) :
    entry i F M D x y a b ∘ m =
      entry i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) (a ∘ m) (b ∘ m) := by
  unfold entry
  rw [← entriesMove]
  rfl

omit [Book] [WithTrees] in
theorem childFunctionsMove (i : Nat) (F t x : Obj X) (m : Y → X) :
    childFunctions i F t x ∘ m = childFunctions i (F ∘ m) (t ∘ m) (x ∘ m) := by
  unfold childFunctions
  rw [← compilerMove]
  rfl

variable (s : Sense E i i F M D) (x₀ : TermAt E x (Name i (Name i F)))
    (y₀ : TermAt E y (Name i (Name i F))) (a₀ : TermAt E a (Ix i (Name i F) x))
    (b₀ : TermAt E b (Ix i (Name i F) y))
include s x₀ y₀ a₀ b₀
theorem sameEntry [Deep i] :
    Equivalent E M (entry i F M D x y a b)
      (logicalEq i F M D (below i (Name i F) x a) (below i (Name i F) y b)) := by
  intro Y L m v r v₀
  rw [entryMove,logicalMove]
  exact (decode (s.pull r)).matchChildren (x₀.pull r) (y₀.pull r) (a₀.pull r) (b₀.pull r) v₀

theorem composed [Deep i] (h : Lit E F M D t)
    (z : Accurate E i F M D t (below i (Name i F) x a) (below i (Name i F) y b)) :
    Represents E i F M D (call (Name i (Name i F)) (Name i F) (call (Ix i (Name i F) x) (answerType i F) (childFunctions i F t x) a)
      (below i (Name i F) y b)) (entry i F M D x y a b) := by
  let d := decode s
  let u := d.sub y₀ b₀
  let k := use (size s.namesTy x₀) (answerTypeAt s) (childFunctionsAt s h x₀) a₀
  let e := arrowEq d.namesTy s.namesTy (childBeta s h x₀ a₀) u u.same
  let q := z.accepts.recode s (use d.namesTy s.namesTy k u) e
  refine ⟨q.code,(d.table x₀ y₀).entry (GeneralIIR.Tight.Section.Arrow.refl E) a₀ b₀,?_⟩
  intro Y L m v r v₀
  exact (q.reads r v₀).trans (sameEntry s x₀ y₀ a₀ b₀ r v₀).symm

end

section
/-! Induction on the left name supplies every pairwise child comparison for arbitrary
right names. -/
structure BelowTotal (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (t x : Obj X) : Prop where
  belowAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y},
    Arrow L E m → TermAt L a (Ix i (Name i F) x ∘ m) →
    Total L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (below i (Name i (F ∘ m)) (x ∘ m) a)

omit [Book] [WithTrees] in
theorem ixPull (i : Nat) (F x : Obj X) (m : Y → X) :
    Ix i (Name i F) x ∘ m = Ix i (Name i (F ∘ m)) (x ∘ m) := rfl

omit [WithTrees] in
theorem BelowTotal.pull (p : BelowTotal E i F M D t x) (r : Arrow L E m) :
    BelowTotal L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) :=
  by
    refine ⟨?_⟩
    intro Z K n a u a₀
    rw [← ixPull] at a₀
    exact p.belowAt (r.comp u) a₀

omit [Book] [WithTrees] in
theorem crossMove (i : Nat) (F I g y : Obj X) (m : Y → X) :
    cross i F I g y ∘ m = cross i (F ∘ m) (I ∘ m) (g ∘ m) (y ∘ m) := rfl

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
    (d : BelowTotal E i F M D t x)
include s h x₀ y₀ d

theorem trueEntries [Deep i] :
    Entries E i F M D (Ix i (Name i F) x) (Ix i (Name i F) y)
      (cross i F (Ix i (Name i F) x) (childFunctions i F t x) y) (entries i F M D x y) := by
  refine ⟨?_⟩
  intro Y L m a b r a₀ b₀
  rw [crossMove,childFunctionsMove,entriesMove]
  let u := s.pull r
  let z := (d.belowAt r a₀).test (GeneralIIR.Tight.Section.Arrow.refl _) ((decode u).sub (y₀.pull r) b₀)
  exact composed u (x₀.pull r) (y₀.pull r) a₀ b₀ (h.pull r) z

theorem equationReads [Deep i] :
    Represents E i F M D (equation i F t x y)
      (window i i (Name i F) M (values i F M D) x y) :=
  (trueEntries s h x₀ y₀ d).compared s h
    (gatesRead s (size s.namesTy x₀) (gates s.namesTy x₀))
    (gatesRead s (size s.namesTy y₀) (gates s.namesTy y₀))

theorem trueAtPoint [Deep i] (w₀ : Here E M w) :
    Has E (formula i F M D (equalNames i F t x y)) w ↔
    Has E (logicalEq i F M D x y) w :=
  (readEquation s h x₀ y₀ w₀).trans (((equationReads s h x₀ y₀ d).atPoint w₀).trans
    ((decode s).unfoldPair x₀ y₀ w₀).symm)

end

section
/-! A local guard codes the equality assertion for any two names, including in open
contexts. -/
variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F)))
include s h x₀

theorem accurateAt [Deep i] (d : BelowTotal E i F M D t x) (y₀ : TermAt E y (Name i (Name i F))) :
    Accurate E i F M D t x y := by
  refine ⟨⟨equalNamesAt s h x₀ y₀,(decode s).similarAt x₀ y₀,?_⟩⟩
  intro Y L m w r w₀
  rw [move,equalMove,logicalMove]
  exact trueAtPoint (s.pull r) (h.pull r) (x₀.pull r) (y₀.pull r) (d.pull r) w₀

theorem stepAll [Deep i] (d : BelowTotal E i F M D t x) : Total E i F M D t x := by
  refine ⟨?_⟩
  intro Y L m y r y₀
  exact accurateAt (s.pull r) (h.pull r) (x₀.pull r) (d.pull r) y₀

theorem allEqual [Deep i] : Total E i F M D t x := by
  refine infer (T := allRights i F M D t) s.namesTy (sayInduction s h) x₀ ?_
  intro Y L m y r y₀ ih
  refine stepAll (s.pull r) (h.pull r) y₀ ⟨?_⟩
  intro Z K n a u a₀
  exact ih u a₀

theorem equality [Deep i] (y₀ : TermAt E y (Name i (Name i F))) :
    Represents E i F M D (equalNames i F t x y) (logicalEq i F M D x y) :=
  ((allEqual s h x₀).test (GeneralIIR.Tight.Section.Arrow.refl _) y₀).accepts

end

end

end Mahlo.VTree.Guard
end Annotated.Layered
