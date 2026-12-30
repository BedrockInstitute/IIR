import IIR.Closure.Part05

set_option autoImplicit false

section
/-! 比较两个名字，按左名递归。递归值为从右名到局部公式的函数。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def answerType (i : Nat) (F : Obj X) := line (Name i (Name i F)) (Name i F)
def cross (i : Nat) (F g y : Obj X) : Array₂ X :=
  fun q a b => (g q ⬝ a) ⬝ (child i (Name i F) y q ⬝ b)
def compareBody (i : Nat) (F t I f g y : Obj X) :=
  agreeing i F t I (Ix i (Name i F) y) (applied f)
    (applied (gate i (Name i F) y)) (cross i F g y)
def matchFunction (i : Nat) (F t I f g : Obj X) :=
  abs (compareBody i (next F) (next t) (next I) (next f) (next g) Prod.snd)

def readArray (V : Grid X) (R : Array₂ X) : Place.Matrix X :=
  fun q a b => V q (R q a b)
variable (s : Sense E i i F M D)
include s
theorem answerTypeAt : Form E (answerType i F) (i+1) :=
  (funSpace (decode s).namesTy s.namesTy).level (Nat.max_self _)

variable (k : Form E I i) (g₀ : TermAt E g (line I (answerType i F)))
include k g₀
theorem crossAt (y₀ : TermAt E y (Name i (Name i F))) :
    Entries E i F M D I (Ix i (Name i F) y) (cross i F g y)
      (readArray (values i F M D) (cross i F g y)) := by
  refine ⟨?_⟩
  intro Y L m a b r a₀ b₀
  let u := s.pull r
  let t := use (k.wk r) (answerTypeAt u) (g₀.pull r) a₀
  let z := (decode u).sub (y₀.pull r) b₀
  have e := identity u (use (decode u).namesTy u.namesTy t z)
  change Represents L i (F ∘ m) (M.to m) (D ∘ m) _
    (Place.right (values i F M D ∘ m) (act (act (g ∘ m) a)
      (below i (Name i (F ∘ m)) (y ∘ m) b)))
  rw [valueMove]
  exact e

variable (h : Lit E F M D t) (f₀ : TermAt E f (line I (Name i F)))
include h f₀
theorem compareBodyAt (y₀ : TermAt E y (Name i (Name i F))) :
    TermAt E (compareBody i F t I f g y) (Name i F) :=
  ((crossAt s k g₀ y₀).compared s h (gatesRead s k f₀)
    (gatesRead s (size s.namesTy y₀) (gates s.namesTy y₀))).code

theorem matchFunctionAt : TermAt E (matchFunction i F t I f g) (answerType i F) := by
  let A := (decode s).namesTy
  let r := A.drop
  exact funLam A s.namesTy
    (compareBodyAt (s.pull r) (k.wk r) (g₀.pull r) (h.pull r) (f₀.pull r) A.var)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 两名比较的守卫函数由 W 的消去形成，给出开项的判断计算。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def compareAction (i : Nat) (F t a g : Obj X) :=
  matchFunction i F t (classOf i (Name i F) a) (guardAt i (Name i F) a)
    (restrict i (i+1) (classOf i (Name i F) a) g)

def compareStep (i : Nat) (F t : Obj X) : Grove.Handler X :=
  fun q a _ g => compareAction i (next (next F)) (next (next t))
    (next Prod.snd) Prod.snd ((q,a),g)

def compareNames (i : Nat) (F t : Obj X) :=
  Grove.iterate (i+1) (i+1) (label i (Name i F)) (span i (Name i F))
    (answerType i F) (compareStep i F t)

def equalNames (i : Nat) (F t x y : Obj X) :=
  act (act (compareNames i F t) x) y

theorem agreeingMove (i : Nat) (F t I J : Obj X) (A B : Panel X) (R : Array₂ X)
    (m : Y → X) :
    agreeing i F t I J A B R ∘ m =
      agreeing i (F ∘ m) (t ∘ m) (I ∘ m) (J ∘ m) (A ∘ m) (B ∘ m) (R ∘ m) :=
  conjoinMove i F t (matching i F t I J A B R) (matching i F t J I B A (reverse R)) m

theorem compareBodyMove (i : Nat) (F t I f g y : Obj X) (m : Y → X) :
    compareBody i F t I f g y ∘ m =
      compareBody i (F ∘ m) (t ∘ m) (I ∘ m) (f ∘ m) (g ∘ m) (y ∘ m) :=
  agreeingMove i F t I (Ix i (Name i F) y) (applied f)
    (applied (gate i (Name i F) y)) (cross i F g y) m

theorem matchFunctionMove (i : Nat) (F t I f g : Obj X) (m : Y → X) :
    matchFunction i F t I f g ∘ m =
      matchFunction i (F ∘ m) (t ∘ m) (I ∘ m) (f ∘ m) (g ∘ m) :=
  congrArg abs (compareBodyMove i (next F) (next t) (next I) (next f) (next g) Prod.snd
    (fun q : Y × Term => (m q.1,q.2)))

theorem actionMove (i : Nat) (F t a g : Obj X) (m : Y → X) :
    compareAction i F t a g ∘ m =
    compareAction i (F ∘ m) (t ∘ m) (a ∘ m) (g ∘ m) :=
  matchFunctionMove i F t (classOf i (Name i F) a) (guardAt i (Name i F) a)
    (restrict i (i+1) (classOf i (Name i F) a) g) m

theorem acting (i : Nat) (F t : Obj X) (m : Y → X) (a b g : Obj Y) :
    Grove.applied (compareStep i F t ∘ m) a b g = compareAction i (F ∘ m) (t ∘ m) a g :=
  actionMove i (next (next F)) (next (next t)) (next Prod.snd) Prod.snd
    (fun q => ((m q,a q),g q))

variable (s : Sense E i i F M D) (h : Lit E F M D t)
include s

theorem restrictAnswers (a₀ : TermAt E a (label i (Name i F)))
    (g₀ : TermAt E g (line (act (span i (Name i F)) a) (answerType i F))) :
    TermAt E (restrict i (i+1) (classOf i (Name i F) a) g)
      (line (classOf i (Name i F) a) (answerType i F)) :=
  restrictAt (arity s.namesTy a₀) (answerTypeAt s) (g₀.conv
    (funEq ((spine s.namesTy).field a₀) (spanBeta s.namesTy a₀) (answerTypeAt s).same))

include h
theorem stepTyped :
    Grove.Step E (i+1) (label i (Name i F)) (span i (Name i F))
      (answerType i F) (compareStep i F t) := by
  intro Y L m a b g r a₀ _ g₀
  rw [acting]
  let v := s.pull r
  exact matchFunctionAt v (arity v.namesTy a₀) (restrictAnswers v a₀ g₀)
    (h.pull r) (gateAt v.namesTy a₀)

theorem compareNamesAt :
    TermAt E (compareNames i F t) (line (Name i (Name i F)) (answerType i F)) :=
  (spine s.namesTy).iterates (answerTypeAt s) (stepTyped s h)

theorem equalNamesAt (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F))) :
    TermAt E (equalNames i F t x y) (Name i F) :=
  use (decode s).namesTy s.namesTy
    (use (decode s).namesTy (answerTypeAt s) (compareNamesAt s h) x₀) y₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 比较守卫逐代入重算。判断计算只在构造子处使用。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

theorem stepMove (i : Nat) (F t : Obj X) (m : Y → X) :
    compareStep i F t ∘ m = compareStep i (F ∘ m) (t ∘ m) := by
  funext q a b g
  let k := fun p : (Y × Term) × Term => ((m p.1.1,p.1.2),p.2)
  exact congrFun (actionMove i (next (next F)) (next (next t))
    (next Prod.snd) Prod.snd k) ((q,a),g)

theorem compilerMove (i : Nat) (F t : Obj X) (m : Y → X) :
    compareNames i F t ∘ m = compareNames i (F ∘ m) (t ∘ m) := by
  unfold compareNames
  rw [moveFold,stepMove]
  rfl

theorem equalMove (i : Nat) (F t x y : Obj X) (m : Y → X) :
    equalNames i F t x y ∘ m =
      equalNames i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := by
  unfold equalNames
  rw [actMove,actMove,compilerMove]

variable (s : Sense E i i F M D) (h : Lit E F M D t)
include s h
theorem compareBeta (a₀ : TermAt E a (label i (Name i F)))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i (Name i F)) (span i (Name i F)) a)) :
    EqAt E (act (compareNames i F t) (raw i (Name i F) a b))
      (compareAction i F t a (Grove.moves (compareNames i F t) b)) (answerType i F) := by
  have e := (spine s.namesTy).iteratesBeta (answerTypeAt s) (stepTyped s h) a₀ b₀
  rw [← show Grove.applied (compareStep i F t) a b (Grove.moves (compareNames i F t) b) =
      compareAction i F t a (Grove.moves (compareNames i F t) b) from
        acting i F t id a b (Grove.moves (compareNames i F t) b)]
  exact e

end Mahlo.VTree.Guard

end IIR

end

section
/-! 在任意开左名处展开一次，保留每个实际子名上的递归调用。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def childFunctions (i : Nat) (F t x : Obj X) :=
  restrict i (i+1) (Ix i (Name i F) x)
    (Grove.moves (compareNames i F t) (tail i (Name i F) x))
def equation (i : Nat) (F t x y : Obj X) :=
  compareBody i F t (Ix i (Name i F) x) (gate i (Name i F) x) (childFunctions i F t x) y

theorem matchFunctionBeta (s : Sense E i i F M D) (h : Lit E F M D t)
    (k : Form E I i) (f₀ : TermAt E f (line I (Name i F)))
    (g₀ : TermAt E g (line I (answerType i F))) (y₀ : TermAt E y (Name i (Name i F))) :
    EqAt E (act (matchFunction i F t I f g) y) (compareBody i F t I f g y) (Name i F) := by
  let A := (decode s).namesTy
  let r := A.drop
  have e : fill (compareBody i (next F) (next t) (next I) (next f) (next g) Prod.snd) y =
      compareBody i F t I f g y :=
    compareBodyMove i (next F) (next t) (next I) (next f) (next g) Prod.snd (fun q => (q,y q))
  rw [← e]
  exact Script.beta A (s.namesTy.wk r)
    (compareBodyAt (s.pull r) (k.wk r) (g₀.pull r) (h.pull r) (f₀.pull r) A.var) y₀

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F)))
include s h x₀
theorem childFunctionsAt :
    TermAt E (childFunctions i F t x) (line (Ix i (Name i F) x) (answerType i F)) := by
  let p := spine s.namesTy
  let a₀ := p.heading x₀
  exact restrictAnswers s a₀ (compose (p.field a₀) (decode s).namesTy
    (answerTypeAt s) (compareNamesAt s h) (p.familyBelow x₀))

theorem childBeta (a₀ : TermAt E a (Ix i (Name i F) x)) :
    EqAt E (act (childFunctions i F t x) a)
      (act (compareNames i F t) (below i (Name i F) x a)) (answerType i F) := by
  let v := decode s
  let k := size s.namesTy x₀
  let c := timesForm k (one E (i+1))
  let r := tailAt s.namesTy x₀
  let g₀ := compareNamesAt s h
  let t₀ := answerTypeAt s
  let d := compose c v.namesTy t₀ g₀ r
  let u := Registry.plus (j := i+1) k a₀
  let e := arrowEq v.namesTy t₀ g₀.same (v.sub x₀ a₀) (restrictBeta k v.namesTy r a₀)
  exact ((restrictBeta k t₀ d a₀).thenEq (composeBeta c v.namesTy t₀ g₀ r u)).thenEq e.rev

variable (y₀ : TermAt E y (Name i (Name i F)))
include y₀

theorem equationAt : TermAt E (equation i F t x y) (Name i F) :=
  compareBodyAt s (size s.namesTy x₀) (childFunctionsAt s h x₀) h (gates s.namesTy x₀) y₀

theorem byConstructor :
    EqAt E (equalNames i F t
      (raw i (Name i F) (root i (Name i F) x) (tail i (Name i F) x)) y)
      (equation i F t x y) (Name i F) := by
  let p := spine s.namesTy
  let b := compareBeta s h (p.heading x₀) (p.familyBelow x₀)
  let A := (decode s).namesTy
  exact (arrowEq A s.namesTy b y₀ y₀.same).thenEq
    (matchFunctionBeta s h (size s.namesTy x₀) (gates s.namesTy x₀)
      (childFunctionsAt s h x₀) y₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 从重建的构造子回到任意开左名。仅沿对象层恒等式搬运。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s h x₀ y₀

theorem followPath (z₀ : TermAt E z (Name i (Name i F))) (w₀ : Here E M w)
    (e : Able E (Grove.equate (i+1) (Name i (Name i F)) x z)) :
    Has E (formula i F M D (equalNames i F t x y)) w ↔
    Has E (formula i F M D (equalNames i F t z y)) w := by
  let u := decode s
  let A := u.namesTy
  let r := A.drop
  let k := use (A.wk r) (answerTypeAt s |>.wk r) ((compareNamesAt s h).pull r) A.var
  let f := use (A.wk r) (s.namesTy.wk r) k (y₀.pull r)
  exact Grove.bothPaths A ((u.light r f).typed.use (w₀.pull r)) x₀ z₀ e

theorem readEquation (w₀ : Here E M w) :
    Has E (formula i F M D (equalNames i F t x y)) w ↔
    Has E (formula i F M D (equation i F t x y)) w := by
  let p := spine s.namesTy
  let v := p.reconstruction x₀
  let e := (decode s).guardEq (equalNamesAt s h v y₀) (equationAt s h x₀ y₀)
    (byConstructor s h x₀ y₀) w₀
  exact (followPath s h v y₀ x₀ w₀ (p.restore x₀)).symm.trans
    ⟨fun a => a.byEq e,fun a => a.byEq e.rev⟩

end Mahlo.VTree.Guard

end IIR

end

section
/-! 把两个实际名字的比较正确性写成原演算的一个问题。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def logicalEq (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  similar i i (Name i F) M (values i F M D) x y

theorem nameMove (i : Nat) (F : Obj X) (m : Y → X) :
    Name i F ∘ m = Name i (F ∘ m) := rfl

theorem logicalMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    logicalEq i F M D x y ∘ m =
    logicalEq i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := by
  unfold logicalEq similar
  rw [← valueMove, ← nameMove, ← computeAlong i i (Name i F) M (values i F M D) m]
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

theorem sayAccuracy : Say E (i+1) (comparisonAt i F M D t x y) := by
  let k := equalNamesAt s h x₀ y₀
  let p := fixed s k
  let q := (decode s).similarAt x₀ y₀
  refine (sayKept (View.idAt s.site) p q).congr ?_
  intro Y L m r
  unfold remains
  change Kept L (M.to m) (M.to m) (direct Y) i i
    (formula i F M D (equalNames i F t x y) ∘ m) (logicalEq i F M D x y ∘ m) ↔ _
  rw [move,equalMove,logicalMove]
  let a := s.pull r
  let b := equalNamesAt a (h.pull r) (x₀.pull r) (y₀.pull r)
  let c := (decode a).similarAt (x₀.pull r) (y₀.pull r)
  exact ⟨fun e => ⟨⟨b,c,directEq a.site e⟩⟩,
    fun e => directKept a.site (fixed a b) c e.accepts.reads⟩

end Mahlo.VTree.Guard

end IIR

end

section
/-! 对所有后续代入和右名同时作归纳，避免对名字相等作外部判定。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

structure Total (E : Base X) (i : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x : Obj X) : Prop where
  test : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
    Arrow L E m → TermAt L y (Name i (Name i (F ∘ m))) →
    Accurate L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) y

def allRights (i : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t : Obj X) : Property X :=
  fun L m x => Total L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) x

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

theorem givenSecond (j : Form E (Name i (Name i F)) (i+1))
    (a : Say j.bind (i+1)
      (comparisonAt i (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next t) (next x) Prod.snd)) :
    Say E (i+1) (fun L m => allRights i F M D t L m (x ∘ m)) := by
  refine (Say.each j a (Nat.le_refl _)).congr ?_
  intro Y L m e
  exact eachTest i F M D t x L m

theorem sayAllRights (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) :
    Say E (i+1) (fun L m => allRights i F M D t L m (x ∘ m)) := by
  let A := (decode s).namesTy
  let r := A.drop
  exact givenSecond A (sayAccuracy (s.pull r) (h.pull r) (x₀.pull r) A.var)

theorem sayInduction (s : Sense E i i F M D) (h : Lit E F M D t) :
    Say (names s.namesTy).bind (i+1) (asks (allRights i F M D t)) := by
  let A := names s.namesTy
  refine (sayAllRights (s.pull A.drop) (h.pull A.drop) A.var).congr ?_
  intro Y L m r
  exact Iff.rfl

end Mahlo.VTree.Guard

end IIR

end

section
/-! 验证开分枝的判断计算与语义比较的逐行重读。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def entries (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  VTree.cells i i (Name i F) M (values i F M D) x y

def entry (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y a b : Obj X) :=
  Place.right (slice (entries i F M D x y) a) b

theorem entriesMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    entries i F M D x y ∘ m =
      entries i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := by
  unfold entries VTree.cells recursive
  rw [← valueMove,← nameMove,← computeAlong i i (Name i F) M (values i F M D) m]
  rfl

theorem entryMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y a b : Obj X)
    (m : Y → X) :
    entry i F M D x y a b ∘ m =
      entry i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) (a ∘ m) (b ∘ m) := by
  unfold entry
  rw [← entriesMove]
  rfl

theorem childFunctionsMove (i : Nat) (F t x : Obj X) (m : Y → X) :
    childFunctions i F t x ∘ m = childFunctions i (F ∘ m) (t ∘ m) (x ∘ m) := by
  unfold childFunctions
  rw [← compilerMove]
  rfl

variable (s : Sense E i i F M D) (x₀ : TermAt E x (Name i (Name i F)))
    (y₀ : TermAt E y (Name i (Name i F))) (a₀ : TermAt E a (Ix i (Name i F) x))
    (b₀ : TermAt E b (Ix i (Name i F) y))
include s x₀ y₀ a₀ b₀
theorem sameEntry :
    Equivalent E M (entry i F M D x y a b)
      (logicalEq i F M D (below i (Name i F) x a) (below i (Name i F) y b)) := by
  intro Y L m v r v₀
  rw [entryMove,logicalMove]
  exact (decode (s.pull r)).matchChildren (x₀.pull r) (y₀.pull r) (a₀.pull r) (b₀.pull r) v₀

theorem composed (h : Lit E F M D t)
    (z : Accurate E i F M D t (below i (Name i F) x a) (below i (Name i F) y b)) :
    Represents E i F M D (act (act (childFunctions i F t x) a)
      (below i (Name i F) y b)) (entry i F M D x y a b) := by
  let d := decode s
  let u := d.sub y₀ b₀
  let k := use (size s.namesTy x₀) (answerTypeAt s) (childFunctionsAt s h x₀) a₀
  let e := arrowEq d.namesTy s.namesTy (childBeta s h x₀ a₀) u u.same
  let q := z.accepts.recode s (use d.namesTy s.namesTy k u) e
  refine ⟨q.code,(d.table x₀ y₀).entry (Arrow.refl E) a₀ b₀,?_⟩
  intro Y L m v r v₀
  exact (q.reads r v₀).trans (sameEntry s x₀ y₀ a₀ b₀ r v₀).symm

end Mahlo.VTree.Guard

end IIR

end

section
/-! 左名归纳假设同时供应所有右名的全部逐对比较。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

structure BelowTotal (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (t x : Obj X) : Prop where
  belowAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y},
    Arrow L E m → TermAt L a (Ix i (Name i F) x ∘ m) →
    Total L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (below i (Name i (F ∘ m)) (x ∘ m) a)

theorem ixPull (i : Nat) (F x : Obj X) (m : Y → X) :
    Ix i (Name i F) x ∘ m = Ix i (Name i (F ∘ m)) (x ∘ m) := rfl

theorem BelowTotal.pull (p : BelowTotal E i F M D t x) (r : Arrow L E m) :
    BelowTotal L i (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) :=
  by
    refine ⟨?_⟩
    intro Z K n a u a₀
    rw [← ixPull] at a₀
    exact p.belowAt (r.comp u) a₀

theorem crossMove (i : Nat) (F g y : Obj X) (m : Y → X) :
    cross i F g y ∘ m = cross i (F ∘ m) (g ∘ m) (y ∘ m) := rfl

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
    (d : BelowTotal E i F M D t x)
include s h x₀ y₀ d

theorem trueEntries :
    Entries E i F M D (Ix i (Name i F) x) (Ix i (Name i F) y)
      (cross i F (childFunctions i F t x) y) (entries i F M D x y) := by
  refine ⟨?_⟩
  intro Y L m a b r a₀ b₀
  rw [crossMove,childFunctionsMove,entriesMove]
  let u := s.pull r
  let z := (d.belowAt r a₀).test (Arrow.refl _) ((decode u).sub (y₀.pull r) b₀)
  exact composed u (x₀.pull r) (y₀.pull r) a₀ b₀ (h.pull r) z

theorem equationReads :
    Represents E i F M D (equation i F t x y)
      (window i i (Name i F) M (values i F M D) x y) :=
  (trueEntries s h x₀ y₀ d).compared s h
    (gatesRead s (size s.namesTy x₀) (gates s.namesTy x₀))
    (gatesRead s (size s.namesTy y₀) (gates s.namesTy y₀))

theorem trueAtPoint (w₀ : Here E M w) :
    Has E (formula i F M D (equalNames i F t x y)) w ↔
    Has E (logicalEq i F M D x y) w :=
  (readEquation s h x₀ y₀ w₀).trans (((equationReads s h x₀ y₀ d).atPoint w₀).trans
    ((decode s).unfoldPair x₀ y₀ w₀).symm)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 任意两名的实际相等断言均有局部守卫码，开放语境也可用。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F)))
include s h x₀

theorem accurateAt (d : BelowTotal E i F M D t x) (y₀ : TermAt E y (Name i (Name i F))) :
    Accurate E i F M D t x y := by
  refine ⟨⟨equalNamesAt s h x₀ y₀,(decode s).similarAt x₀ y₀,?_⟩⟩
  intro Y L m w r w₀
  rw [move,equalMove,logicalMove]
  exact trueAtPoint (s.pull r) (h.pull r) (x₀.pull r) (y₀.pull r) (d.pull r) w₀

theorem stepAll (d : BelowTotal E i F M D t x) : Total E i F M D t x := by
  refine ⟨?_⟩
  intro Y L m y r y₀
  exact accurateAt (s.pull r) (h.pull r) (x₀.pull r) (d.pull r) y₀

theorem allEqual : Total E i F M D t x := by
  refine infer (T := allRights i F M D t) s.namesTy (sayInduction s h) x₀ ?_
  intro Y L m y r y₀ ih
  refine stepAll (s.pull r) (h.pull r) y₀ ⟨?_⟩
  intro Z K n a u a₀
  exact ih u a₀

theorem equality (y₀ : TermAt E y (Name i (Name i F))) :
    Represents E i F M D (equalNames i F t x y) (logicalEq i F M D x y) :=
  ((allEqual s h x₀).test (Arrow.refl _) y₀).accepts

end Mahlo.VTree.Guard

end IIR

end

section
/-! 将成员原子编成一个局部守卫，量化域严格取原右名的分枝。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def memberTests (i : Nat) (F t x y : Obj X) : Panel X :=
  fun q b => (compareNames i F t q ⬝ x q) ⬝ (child i (Name i F) y q ⬝ b)

def containsName (i : Nat) (F t x y : Obj X) :=
  boundedSome i F t (Ix i (Name i F) y) (applied (gate i (Name i F) y)) (memberTests i F t x y)

theorem memberTestsMove (i : Nat) (F t x y : Obj X) (m : Y → X) (a : Obj Y) :
    atIndex (memberTests i F t x y ∘ m) a = equalNames i (F ∘ m) (t ∘ m) (x ∘ m)
      (below i (Name i (F ∘ m)) (y ∘ m) a) := by
  unfold equalNames
  rw [← compilerMove]
  rfl

theorem checksMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X)
    (m : Y → X) (a : Obj Y) :
    Place.right (checks i i (Name i F) M (values i F M D) false x y ∘ m) a =
      logicalEq i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m)
        (below i (Name i (F ∘ m)) (y ∘ m) a) := by
  unfold logicalEq similar
  rw [← valueMove,← nameMove,← computeAlong i i (Name i F) M (values i F M D) m]
  rfl

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s h x₀ y₀

theorem testEach :
    Indexed E i F M D (Ix i (Name i F) y) (memberTests i F t x y)
      (checks i i (Name i F) M (values i F M D) false x y) := by
  refine ⟨size s.namesTy y₀,?_⟩
  intro Y L m a r a₀
  rw [memberTestsMove,checksMove]
  let u := s.pull r
  exact equality u (h.pull r) (x₀.pull r) ((decode u).sub (y₀.pull r) a₀)

theorem membership :
    Represents E i F M D (containsName i F t x y)
      (member i i (Name i F) M (values i F M D) x y) :=
  (gatesRead s (size s.namesTy y₀) (gates s.namesTy y₀)).some s h (testEach s h x₀ y₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 纯成员有界语法递归编成局部守卫，量词只沿现有分枝展开。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code change)
variable {k : Nat}

def onBranches (i : Nat) (F y : Obj X) (ρ : Fin k → Obj X) : Fin (k+1) → Obj (X × Term) :=
  SetLogic.cons (below i (Name i (next F)) (next y) Prod.snd) (change ρ Prod.fst)

def matrixAt (i : Nat) : {k : Nat} → Code k → {X : Type} → Obj X → Obj X →
    (Fin k → Obj X) → Obj X
  | _, .mem x y, _, F, t, ρ => containsName i F t (ρ x) (ρ y)
  | _, .deny p, _, F, t, ρ => negate i F t (matrixAt i p F t ρ)
  | _, .meet p q, _, F, t, ρ => conjoin i F t (matrixAt i p F t ρ) (matrixAt i q F t ρ)
  | _, .seek y p, _, F, t, ρ =>
    boundedSome i F t (Ix i (Name i F) (ρ y)) (applied (gate i (Name i F) (ρ y)))
      (Function.curry (matrixAt i p (next F) (next t) (onBranches i F (ρ y) ρ)))

theorem containsMove (i : Nat) (F t x y : Obj X) (m : Y → X) :
    containsName i F t x y ∘ m =
    containsName i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := by
  have e : memberTests i F t x y ∘ m =
      memberTests i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := by
    unfold memberTests
    rw [← compilerMove]
    rfl
  unfold containsName
  rw [← e]
  rfl

theorem branchChange (i : Nat) (F y : Obj X) (ρ : Fin k → Obj X) (m : Y → X) (a : Obj Y) :
    change (onBranches i F y ρ) (fun u => (m u,a u)) =
      SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m) := by
  unfold onBranches
  rw [Bounded.consChange]
  rfl

end Mahlo.VTree.Guard

end IIR

end
