module

public import IIR.ReflectionData.Witnesses

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

section
/-! Evaluate a dependent bit branch and transport both application labels along the first projection. -/
def rest (i : Nat) (T b : Obj X) := line (line (see i (hold Write.bool) (width i) b) T) T
def clause (i : Nat) (I T b : Obj X) := line (see i (hold Write.bool) (labels i I) b) (rest i T b)
def policy (i : Nat) (I T : Obj X) := clause i (next I) (next T) Prod.snd
abbrev ceiling (i j : Nat) := max i (max (max i j) j)
def chooseRule (i j : Nat) (I T f g b : Obj X) : Obj X := fun q =>
  Script.choose (ceiling i j) (funOf (hold Write.bool) (hold (U (ceiling i j))) (policy i I T) q) (f q) (g q) (b q)
def visit (i j : Nat) (I T f g x : Obj X) :=
  call (see i (hold Write.bool) (labels i I) (mark i I x)) (rest i T (mark i I x))
    (chooseRule i j I T f g (mark i I x)) (entry i I x)

variable (h : Form E I i) (c : Form E T j)
include c
theorem tailType [Deep i] (p : TermAt E b (hold Write.bool)) :
    Form E (rest i T b) (max (max i j) j) :=
  funSpace (funSpace (mapType (bit E) (widthAt E i) p) c) c

include h
theorem clauseType [Deep i] (p : TermAt E b (hold Write.bool)) :
    Form E (clause i I T b) (ceiling i j) :=
  funSpace (mapType (bit E) (labelsAt h) p) (tailType c p)

theorem policyType [Deep i] : Form (bit E).bind (policy i I T) (ceiling i j) :=
  clauseType (h.wk (bit E).drop) (c.wk (bit E).drop) (bit E).var

variable [Layered.Fits j] (p : TermAt E f (clause i I T (Place.side true)))
  (q : TermAt E g (clause i I T (Place.side false)))
include p q

theorem chooseAt [Deep i] (b₀ : TermAt E b (hold Write.bool)) :
    TermAt E (chooseRule i j I T f g b) (clause i I T b) := by
  let o := bit E
  let d := policyType h c
  exact (byBit (chooseType o d) (p.conv (letType o d (trueBit E)).rev)
    (q.conv (letType o d (falseBit E)).rev) b₀).conv (letType o d b₀)

theorem chooseBeta [Deep i] (r : Bool) :
    EqAt E (chooseRule i j I T f g (Place.side r)) (if r then f else g)
      (clause i I T (Place.side r)) := by
  let o := bit E
  let d := policyType h c
  let v := chooseType o d
  let n := p.conv (letType o d (trueBit E)).rev
  let l := q.conv (letType o d (falseBit E)).rev
  exact (bitBeta v n l r).conv (letType o d (sideAt E r))

theorem visitAt [Deep i] (x₀ : TermAt E x (slot i I)) :
    TermAt E (visit i j I T f g x) (rest i T (mark i I x)) := by
  let b₀ := markAt h x₀
  exact use (mapType (bit E) (labelsAt h) b₀) (tailType c b₀) (chooseAt h c p q b₀) (entryAt h x₀)

theorem visitBeta [Deep i] (r : Bool) (a₀ : TermAt E a (see i (hold Write.bool) (labels i I) (Place.side r))) :
    EqAt E (visit i j I T f g (make i I (Place.side r) a))
      (call (see i (hold Write.bool) (labels i I) (Place.side r)) (rest i T (Place.side r)) (if r then f else g) a)
      (rest i T (Place.side r)) := by
  let o := bit E
  let h₀ := labelsAt h
  let b₀ := sideAt E r
  let x₀ := makeAt h b₀ a₀
  let d₀ := markAt h x₀
  let y₀ := firstBeta o h₀ b₀ a₀
  let e := sameBody o (policyType h c)
    (chooseAt (h.wk o.drop) (c.wk o.drop) (p.pull o.drop) (q.pull o.drop) o.var)
    b₀ d₀ y₀.rev
  let dom := imageSame o h₀ d₀ y₀
  let cod := sameFill o (tailType (i := i) (c.wk o.drop) o.var) d₀ b₀ y₀
  exact (arrowAlong dom.rev cod.rev ((chooseBeta h c p q r).rev.thenEq e)
    (secondBeta o h₀ b₀ a₀).rev).rev

end

section
/-! Initial value and transition map for a labelled finite path. Transport the input labels of both applications explicitly. -/
def initials (i : Nat) (I : Obj X) := see i (hold Write.bool) (labels i I) (Place.side false)
def loops (i : Nat) (T : Obj X) (r : Bool) := line (see i (hold Write.bool) (width i) (Place.side r)) T
def beginWith (i : Nat) (I T z : Obj X) :=
  funOf (initials i I) (rest i T (Place.side false))
    (funOf (loops i (next T) false) (next T) (again z))
def run (I T y t x : Obj X) := call I T (call T (line I T) y t) x
def invoke (i : Nat) (I T y x k : Obj X) :=
  run I T y (call (hold (unit i)) T k (hold (star i))) x
def feed (i : Nat) (I T y x : Obj X) :=
  funOf (line (hold (unit i)) T) T (invoke i (next I) (next T) (next y) (next x) Prod.snd)
def process (i : Nat) (I T y : Obj X) :=
  funOf I (line (line (hold (unit i)) T) T) (feed i (next I) (next T) (next y) Prod.snd)
def stepAt (i : Nat) (I T f x t : Obj X) (r : Bool) :=
  call (loops i T r) T
    (call (see i (hold Write.bool) (labels i I) (Place.side r)) (rest i T (Place.side r)) f x) t

variable (h : Form E I i) (c : Form E T j)
include h c
theorem beginAt [Deep i] (z₀ : TermAt E z T) :
    TermAt E (beginWith i I T z) (clause i I T (Place.side false)) := by
  let a := mapType (bit E) (labelsAt h) (falseBit E)
  let b := funSpace (mapType (bit E) (widthAt E i) (falseBit E)) c
  exact funLam a (funSpace b c) (funLam (b.wk a.drop) (c.wk a.drop)
    (z₀.pull (a.drop.comp (b.wk a.drop).drop)))

theorem beginBeta [Deep i] (z₀ : TermAt E z T) (t₀ : TermAt E t (line (see i (hold Write.bool) (width i) (Place.side false)) T)) :
    EqAt E (stepAt i I T (beginWith i I T z) (hold (star i)) t false) z T := by
  let a := mapType (bit E) (labelsAt h) (falseBit E)
  let b := funSpace (mapType (bit E) (widthAt E i) (falseBit E)) c
  let j₀ := funLam b c (z₀.pull b.drop)
  let u := beta a ((funSpace b c).wk a.drop) (j₀.pull a.drop) (noEntry h)
  exact (arrowEq b c u t₀ t₀.same).thenEq (beta b (c.wk b.drop) (z₀.pull b.drop) t₀)

variable (y₀ : TermAt E y (line T (line I T)))
include y₀
theorem invokeAt [Layered.Fits i] (x₀ : TermAt E x I) (t₀ : TermAt E t (line (hold (unit i)) T)) :
    TermAt E (invoke i I T y x t) T :=
  use h c (use c (funSpace h c) y₀ (use (one E i) c t₀ (Script.sole _ _))) x₀

theorem feedAt [Layered.Fits i] (x₀ : TermAt E x I) :
    TermAt E (feed i I T y x) (line (line (hold (unit i)) T) T) := by
  let a := funSpace (one E i) c
  exact funLam a c (invokeAt (h.wk a.drop) (c.wk a.drop) (y₀.pull a.drop) (x₀.pull a.drop) a.var)

theorem processAt [Deep i] : TermAt E (process i I T y) (clause i I T (Place.side true)) := by
  let a := funSpace (one E i) c
  let h₀ := funLam h (funSpace a c) (feedAt (h.wk h.drop) (c.wk h.drop) (y₀.pull h.drop) h.var)
  let e : Same E (see i (hold Write.bool) (width i) (Place.side true)) (hold (unit i)) i :=
    chooseSide (one E i) (voidType E i) true
  have t : Same E (see i (hold Write.bool) (labels i I) (Place.side true)) I i := chooseSide h (one E i) true
  exact h₀.conv (funEq h t.rev (funEq a (funEq (one E i) e.rev c.same) c.same))

theorem processBeta [Deep i] (x₀ : TermAt E x I) (t₀ : TermAt E t (line (hold (unit i)) T)) :
    EqAt E (stepAt i I T (process i I T y) x t true) (invoke i I T y x t) T := by
  let a := funSpace (one E i) c
  let k := beta h ((funSpace a c).wk h.drop)
    (feedAt (h.wk h.drop) (c.wk h.drop) (y₀.pull h.drop) h.var) x₀
  let u := beta a (c.wk a.drop)
    (invokeAt (h.wk a.drop) (c.wk a.drop) (y₀.pull a.drop) (x₀.pull a.drop) a.var) t₀
  let e := funEq (one E i) (chooseSide (one E i) (voidType E i) true).rev c.same
  let d := funEq a e c.same
  let e₁ := arrowAlong (chooseSide h (one E i) true).rev d
    (funLam h (funSpace a c) (feedAt (h.wk h.drop) (c.wk h.drop) (y₀.pull h.drop) h.var)).same x₀.same
  exact (arrowAlong e c.same (k.rev.thenEq e₁) t₀.same).rev.thenEq u

end

end Trails

end

section
variable [Book] [WithW]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

section
/-! Compute at the two constructors of the labelled W type. -/
def mode (i j : Nat) (I T z y : Obj X) : ObjectTrees.Handler X :=
  fun q a _ t => call (line (see i (hold Write.bool) (width i) (mark i I (hold a))) T) T
    (visit i j I T (process i I T y) (beginWith i I T z) (hold a)) (hold t) q

def route (i j : Nat) (I T z y : Obj X) :=
  ObjectTrees.iterate i j (slot i I) (arity i I) T (mode i j I T z y)

variable (h : Form E I i) (c : Form E T j) (z₀ : TermAt E z T)
  (y₀ : TermAt E y (line T (line I T)))
include h c z₀ y₀
omit [WithW] in
theorem accept [Deep i] [Layered.Fits j] : ObjectTrees.Step E i (slot i I) (arity i I) T (mode i j I T z y) := by
  intro Y L m a b t r k _ l
  let H := h.wk r
  let C := c.wk r
  let v := visitAt H C (processAt H C (y₀.pull r)) (beginAt H C (z₀.pull r)) k
  let u := l.conv (funEq ((plan H).field k) (lower H k) C.same)
  exact use (funSpace (edgeAt H k) C) C v u

theorem routeAt [Deep j] [Deep i] : TermAt E (route i j I T z y) (line (list i I) T) :=
  (plan h).iterates c (accept h c z₀ y₀)

theorem launch [Deep j] [Deep i] : EqAt E (call (list i I) T (route i j I T z y) (nil i I)) z T := by
  let n := blankAt h
  let b := (plan h).field n
  let r := routeAt h c z₀ y₀
  let k := (plan h).iteratesBeta c (accept h c z₀ y₀) n (abortAt h)
  let p := visitBeta h c (processAt h c y₀) (beginAt h c z₀) false (noEntry h)
  let q := (compose b (listAt h) c r (abortAt h)).conv
    (funEq b (release h (falseBit E) (noEntry h)) c.same)
  let d := mapType (bit E) (widthAt E i) (falseBit E)
  let e := imageSame (bit E) (widthAt E i) (markAt h n)
    (firstBeta (bit E) (labelsAt h) (falseBit E) (noEntry h))
  let w := arrowAlong (funEq d e.rev c.same) c.same p.rev q.same
  exact k.thenEq (w.rev.thenEq (beginBeta h c z₀ q))

theorem push [Deep j] [Deep i] (a₀ : TermAt E a (list i I)) (x₀ : TermAt E x I) :
    EqAt E (call (list i I) T (route i j I T z y) (cons i I a x))
      (run I T y (call (list i I) T (route i j I T z y) a) x) T := by
  let n := indexAt h x₀
  let b := (plan h).field n
  let a₁ := priorAt h x₀ a₀
  let r := routeAt h c z₀ y₀
  let k := (plan h).iteratesBeta c (accept h c z₀ y₀) n a₁
  let p := visitBeta h c (processAt h c y₀) (beginAt h c z₀) true (addEntry h x₀)
  let src := compose b (listAt h) c r a₁
  let q := src.conv (funEq b (release h (trueBit E) (addEntry h x₀)) c.same)
  let d := mapType (bit E) (widthAt E i) (trueBit E)
  let e := imageSame (bit E) (widthAt E i) (markAt h n)
    (firstBeta (bit E) (labelsAt h) (trueBit E) (addEntry h x₀))
  let w := arrowAlong (funEq d e.rev c.same) c.same p.rev q.same
  have e₀ : EqAt E (call (list i I) T (route i j I T z y) (cons i I a x))
      (invoke i I T y x (ObjectTrees.chain (see i (slot i I) (arity i I) (index i I x))
        (list i I) T (route i j I T z y)
        (funOf (see i (slot i I) (arity i I) (index i I x)) (list i I) (next a)))) T :=
    k.thenEq (w.rev.thenEq
      (processBeta h c y₀ x₀ (src.conv (funEq b (atWidth h x₀) c.same))))
  let point := (Script.sole E i).conv (atWidth h x₀).rev
  let s := composeBeta b (listAt h) c r a₁ point
  let s₁ := use b (listAt h) a₁ point
  let e₁ := beta b ((listAt h).wk b.drop) (a₀.pull b.drop) point
  let e₂ := s.thenEq (arrowEq (listAt h) c r.same s₁ e₁)
  let e₃ := arrowAlong (atWidth h x₀) c.same src.same point.same
  exact e₀.thenEq (arrowEq h c (arrowEq c (funSpace h c) y₀.same e₃.second
    (e₃.rev.thenEq e₂)) x₀ x₀.same)

end

section
/-! Iteration over trails commutes with weakening to an arbitrary target context. -/
open AddressClosure
variable {s : Twin X}

def path (i j : Nat) (I T z : Obj X) (s : Twin X) :=
  route i j I T z (funOf T (line I T) (funOf (next I) (next T) s))

variable (h : Form E I i) (c : Form E T j)
  (d : TermAt (h.wk c.drop).bind s (again T))
include h c d

omit [WithW] in
theorem binary : TermAt E (funOf T (line I T) (funOf (next I) (next T) s)) (line T (line I T)) :=
  funLam c (funSpace h c) (funLam (h.wk c.drop) (c.wk c.drop) d)

omit [WithW] in
theorem atPair (a₀ : TermAt E a T) (x₀ : TermAt E x I) :
    EqAt E (run I T (funOf T (line I T) (funOf (next I) (next T) s)) a x) (onTwo s id a x) T := by
  let v := funLam (h.wk c.drop) (c.wk c.drop) d
  let e := beta c ((funSpace h c).wk c.drop) v a₀
  let t := d.pull (along (along (GeneralIIR.Tight.Section.Arrow.refl E) c a₀ |>.comp h.drop) (h.wk c.drop) h.var)
  exact (arrowEq h c e x₀ x₀.same).thenEq (beta h (c.wk h.drop) t x₀)

variable (z₀ : TermAt E z T)
include z₀

theorem pathAt [Deep i] [Deep j] : TermAt E (path i j I T z s) (line (list i I) T) :=
  routeAt h c z₀ (binary h c d)

theorem startAt [Deep i] [Deep j] : EqAt E (call (list i I) T (path i j I T z s) (nil i I)) z T :=
  launch h c z₀ (binary h c d)
theorem continueAt [Deep i] [Deep j] (a₀ : TermAt E a (list i I)) (x₀ : TermAt E x I) :
    EqAt E (call (list i I) T (path i j I T z s) (cons i I a x))
      (onTwo s id (call (list i I) T (path i j I T z s) a) x) T :=
  (push h c z₀ (binary h c d) a₀ x₀).thenEq
    (atPair h c d (use (listAt h) c (pathAt h c d z₀) a₀) x₀)

omit [Book] [WithW] h c d z₀ in
theorem recode {s : Twin X} (m : Y → X) :
    path i j I T z s ∘ m = path i j (I ∘ m) (T ∘ m) (z ∘ m)
      (s ∘ fun y => ((m y.1.1,y.1.2),y.2)) := rfl
theorem continueAfter [Deep i] [Deep j] {a x : Obj Y} (r : Arrow L E m)
    (a₀ : TermAt L a (list i (I ∘ m))) (x₀ : TermAt L x (I ∘ m)) :
    EqAt L (call (list i (I ∘ m)) (T ∘ m) (path i j I T z s ∘ m) (cons i (I ∘ m) a x))
      (onTwo s m (call (list i (I ∘ m)) (T ∘ m) (path i j I T z s ∘ m) a) x) (T ∘ m) := by
  let p := c.wk r
  let q := along (r.comp p.drop) c p.var
  let f := (h.wk c.drop).wk q
  let k := along (q.comp f.drop) (h.wk c.drop) f.var
  rw [recode]
  exact continueAt (h.wk r) p (d.pull k) (z₀.pull r) a₀ x₀

end

end Trails

end

section
/-! Use the current address and the newly supplied index to form the next trail. -/
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {R : Rate X} {T : Obj X} {b₀ : Field (X × Term)} {o : Obj (X × Term)}
  {s : Twin X}

def consTrail (i : Nat) (I : Obj X) : Twin X :=
  Trails.cons i (again I) (Prod.snd ∘ Prod.fst) Prod.snd

omit [Recipes] [WithTrees] in
theorem consTrailAt [Deep i] (h : Form E I i) :
    TermAt (h.wk (Trails.listAt h).drop).bind (consTrail i I) (again (Trails.list i I)) := by
  let l := Trails.listAt h
  let j₀ := h.wk l.drop
  exact Trails.consAt (j₀.wk j₀.drop) (l.var.pull j₀.drop) j₀.var

def interpretation (A T f : Obj X) (y : X × Term) : X × Term := (y.1, val (A y.1) (T y.1) (f y.1) y.2)

end AddressClosure
end Place

end

section
/-! Record the width and all entries of a menu and retain them under arbitrary substitutions. -/
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

def Internal (E : Base X) (i : Nat) (W B I : Obj X) : Prop :=
  Hull.Has E (hold (U i)) W B I

structure Recorded (E : Base X) (i : Nat) (W B D A p : Obj X) : Prop where
  typed : Ready E i A p
  width : Internal E i W B (classOf i A p)
  slots : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (classOf i A p ∘ m) →
      Hull.Has L (A ∘ m) (W ∘ m) (D ∘ m) (item i (A ∘ m) (p ∘ m) x)

theorem transfer {s t : Obj X} (h : Hull.Has E A W D s) (e : EqAt E s t A) :
    Hull.Has E A W D t := by
  obtain ⟨u,k,v⟩ := h
  exact ⟨u,k,v.thenEq e⟩

theorem Internal.pull (h : Internal E i W B I) (r : Arrow L E m) :
    Internal L i (W ∘ m) (B ∘ m) (I ∘ m) := by
  obtain ⟨u,k,v⟩ := h
  exact ⟨_,k.pull r,v.pull r⟩
theorem Internal.change (h : Internal E i W B I) (e : Same E I J i) :
    Internal E i W B J := transfer h e

theorem Recorded.pull (h : Recorded E i W B D A p) (r : Arrow L E m) :
    Recorded L i (W ∘ m) (B ∘ m) (D ∘ m) (A ∘ m) (p ∘ m) :=
  ⟨h.typed.pull r,h.width.pull r,fun v => h.slots (r.comp v)⟩

structure Basis (E : Base X) (i : Nat) (W B : Obj X) : Prop where
  small : Form E W i
  read : TermAt E B (family i W)
  series : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J : Obj Y},
    Arrow L E m → Form L J i → Internal L i (W ∘ m) (B ∘ m) J →
      Internal L i (W ∘ m) (B ∘ m) (Trails.list i J)
  sum : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J : Obj Y} {v : Family Y},
    Arrow L E m → (k : Form L J i) → Internal L i (W ∘ m) (B ∘ m) J →
      Form k.bind v i → Internal k.bind i (W ∘ m ∘ Prod.fst) (B ∘ m ∘ Prod.fst) v →
      Internal L i (W ∘ m) (B ∘ m) (sumOf i J (funOf J (hold (U i)) v))

theorem Basis.pull (h : Basis E i W B) (r : Arrow L E m) :
    Basis L i (W ∘ m) (B ∘ m) :=
  ⟨h.small.wk r,h.read.pull r,fun t => h.series (r.comp t),fun t => h.sum (r.comp t)⟩

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo

/-! Add a given finite family of parameters to the old small list. All occurrences are
witnessed by judgemental equalities in the object calculus. -/
namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Word)}
open AddressClosure.LocalFields

def Listed (E : Base X) (i : Nat) (A y x : Obj X) :=
  ∃ v, TermAt E v (classOf i A y) ∧ EqAt E (item i A y v) x A

omit [Recipes] [WithTrees] in
theorem Listed.more (h : Listed E i I y x) (r : Includes E i I y z) :
    Listed E i I z x := by
  obtain ⟨v,v₀,t⟩ := h
  obtain ⟨u,u₀,g⟩ := r (GeneralIIR.Tight.Section.Arrow.refl E) v₀
  exact ⟨u,u₀,g.rev.thenEq t⟩

omit [Recipes] [WithTrees] in
theorem Listed.register {W B A : Obj X} (h : Listed E i I y x)
    (s : Recorded E i W B A I y) : Hull.Has E I W A x := by
  obtain ⟨v,v₀,t⟩ := h
  exact AddressClosure.LocalFields.transfer (s.slots (GeneralIIR.Tight.Section.Arrow.refl E) v₀) t

omit [Recipes] [WithTrees] in
theorem arguments [Deep i] (s : Form E I (i+1)) (u₀ : Ready E i I y)
    (h : ∀ v, TermAt E (ρ v) I) :
    ∃ z, Ready E i I z ∧ Includes E i I y z ∧ ∀ v, Listed E i I z (ρ v) := by
  induction k with
  | zero =>
    exact ⟨y,u₀,Includes.stay s u₀,fun v => Fin.elim0 v⟩
  | succ k step =>
    obtain ⟨z,z₀,g,hz⟩ := step (ρ:=fun v => ρ v.succ) (fun v => h v.succ)
    obtain ⟨l,l₀,p,q⟩ := Menu.together s z₀ (singleAt s (h 0))
    refine ⟨l,l₀,g.chain p,?_⟩
    intro v
    cases v using Fin.cases with
    | zero => exact Listed.more ⟨_,singleHit s (h 0)⟩ q
    | succ v => exact (hz v).more p

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered

/-! Record a real successor and its copy under later substitutions. -/
namespace Annotated.Layered.Mahlo
variable [Book] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {O D W T : Obj X} {l₀ : Family X} {b₀ : Field (X × Term)}

def changed (m : Y → X) : Y × Term → X × Term := fun z => (m z.1,z.2)
omit [WithComputation] in
theorem Display.pull (h : Display E i a T b₀ l₀) (r : Arrow L E m) :
    Display L i (a.to m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ (changed m)) :=
  ⟨h.form.wk r,h.read.pull (r.pair h.form),h.over.pull (r.pair h.form),
    fun s => h.embed (r.comp s)⟩
omit [WithComputation] in
theorem Display.atSite (h : Display E i a T b₀ l₀)
    {x' : Obj Y} (r : Arrow L E m) (x₀ : TermAt L x' (T ∘ m)) :
    Ground L i (component b₀ m x') := h.read.pull (along r h.form x₀)
omit [WithComputation] in
theorem Display.atLink (h : Display E i a T b₀ l₀)
    {x' : Obj Y} (r : Arrow L E m) (x₀ : TermAt L x' (T ∘ m)) :
    Link L i (a.to m) (component b₀ m x') (index l₀ m x') :=
  h.over.pull (along r h.form x₀)

end AddressClosure
end Place
end Annotated.Layered.Mahlo

/-! Store a stage and its projection back in a small state. After replacing the stage
by judgemental equality, using that projection requires no definitional equality of
the two targets in the metatheory. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Word)} {l₀ : Family X}

namespace Copy

omit [Recipes] [WithTrees] in
theorem seq (s : Copy E i a b c f g) (t : Copy E i a c d g w) :
    Copy E i a b d f w :=
  ⟨⟨s.promote.down.compose t.promote.down,t.promote.start.compose s.promote.start,
    s.promote.back⟩,s.points.thenEq t.points,
    fun r x₀ => (s.same r (t.promote.down.view.maps r x₀)).thenEq (t.same r x₀)⟩

omit [Recipes] [WithTrees] in
theorem relink [Layered.Fits i] (t : Enlarges E i b c unitRow unitRow)
    (e : Same E b.room.pt c.room.pt i) (u : Link E i a b f) :
    Link E i a c f := by
  let b := t.down.src.site
  let c := t.down.dst.site
  let h := univ E i
  let v := (ObjectTrees.reflChange (.refl E)).more h b.points c.points e
  refine ⟨u.term.conv (v.atType (funSpace h.var (u.obeys.src.site.points.wk h.drop))),
    (u.obeys.compose t.down).relabel ?_⟩
  intro Y L m y j v
  exact arrowAlong (e.pull j) (u.obeys.src.site.points.wk j).same (u.term.same.pull j)
    (v.conv (e.rev.pull j)).same

end Copy

omit [Recipes] [WithTrees] in
theorem Display.changeAge (h : Display E i a T b₀ l₀)
    {x y : Obj Y} (r : Arrow L E m) (k : TermAt L x (T ∘ m))
    (t : TermAt L y (T ∘ m)) (e : EqAt L x y (T ∘ m)) :
    Enlarges L i (component b₀ m x) (component b₀ m y) unitRow unitRow ∧
    Same L (component b₀ m x).room.pt (component b₀ m y).room.pt i :=
  let u := (ObjectTrees.reflChange r).more h.form k t e
  ⟨replacer h.read.toInOrder u,u.atType h.read.site.points⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! At a successor question, keep the previously registered field and allow any valid
projection back. The field, projection and evidence of validity together form a small
parameter. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Word)} {l₀ : Family X}

namespace LocalFields
open ObjectTrees
variable {h p : Family X}

structure Directory (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b : Field (X × Word)) (W D V : Obj X) (h p : Family X) : Prop where
  form : Form E V i
  dataType : Form E T (i+1)
  current : TermAt form.bind h (next T)
  filed : Hull.Has form.bind (next T) (next W) (next D) h
  link : Link form.bind i (a.to Prod.fst) (b.to fun z => (z.1,h z)) p
  embed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component b m x) f →
    ∃ z, TermAt L z (V ∘ m) ∧
      ∀ {Z : Type} {K : Base Z} {n : Z → Y} {y : Obj Z}, Arrow K L n →
        TermAt K y (V ∘ m ∘ n) → EqAt K (z ∘ n) y (V ∘ m ∘ n) →
        Copy K i (a.to (m ∘ n)) ((component b m x).to n)
          (component b (m ∘ n) (index h (m ∘ n) y)) (f ∘ n) (index p (m ∘ n) y)

structure OpenDesk (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b : Field (X × Word)) (W D : Obj X)
    (L : Base Y) (m : Y → X) (h p : Obj Y) : Prop where
  path : Arrow L E m
  dataType : Form E T (i+1)
  current : TermAt L h (T ∘ m)
  filed : Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) h
  link : Link L i (a.to m) (component b m h) p
  code : Parcel.Code E i L m
  enter : ∀ {Z : Type} {K : Base Z} {n : Z → X} {x f : Obj Z},
    Arrow K E n → TermAt K x (T ∘ n) → Hull.Has K (T ∘ n) (W ∘ n) (D ∘ n) x →
    Link K i (a.to n) (component b n x) f →
    ∃ ξ, Arrow K L ξ ∧ m ∘ ξ = n ∧
      Copy K i (a.to n) (component b n x) (component b (m ∘ ξ) (h ∘ ξ)) f (p ∘ ξ)

omit [Recipes] [WithTrees] in
theorem directoryOf {x y : Obj Y} (t : OpenDesk E i a T b₀ W D L m x y) :
    ∃ V h p, Directory E i a T b₀ W D V h p := by
  obtain ⟨V,z,η,j⟩ := t.code
  have e : m ∘ η = Prod.fst := funext j.tail
  have c : TermAt j.head.bind (x ∘ η) (next T) := by
    have c₀ : TermAt j.head.bind (x ∘ η) (T ∘ (m ∘ η)) := t.current.pull j.inspect
    rw [e] at c₀
    exact c₀
  have u := t.link.pull j.inspect
  have a₀ : (a.to m).to η = a.to Prod.fst := congrArg a.to e
  have b : (component b₀ m x).to η = b₀.to fun w => (w.1,x (η w)) :=
    congrArg b₀.to (congrArg (fun k z => (k z,x (η z))) e)
  rw [a₀,b] at u
  obtain ⟨w,h₀,q⟩ := t.filed
  have r₀ : Hull.Has j.head.bind (T ∘ (m ∘ η)) (W ∘ m ∘ η) (D ∘ m ∘ η) (x ∘ η) :=
    ⟨_,h₀.pull j.inspect,q.pull j.inspect⟩
  rw [e] at r₀
  refine ⟨_,_,_,j.head,t.dataType,c,r₀,u,?_⟩
  intro Z K n y' k r y₀ g l
  obtain ⟨σ,s,rfl,h⟩ := t.enter r y₀ g l
  refine ⟨_,j.join.pull s,?_⟩
  intro Y' L' n' l' p l₀ e₀
  let δ := j.taken (s.comp p) l₀ e₀
  let u₀ := t.link.obeys.dst
  let l := fun v => η (m ((σ ∘ n') v),l' v)
  have f : m ∘ l = m ∘ σ ∘ n' := funext fun z => j.tail _
  have g : (component b₀ m x).to l =
      component b₀ (m ∘ σ ∘ n') (index (x ∘ η) (m ∘ σ ∘ n') l') :=
    congrArg b₀.to (congrArg (fun k z => (k z,x (l z))) f)
  change Copy _ _ _ _ (component b₀ (m ∘ σ ∘ n') (index (x ∘ η) (m ∘ σ ∘ n') l')) _ _
  rw [←g]
  exact (h.pull p).seq
    ⟨replacer u₀ δ,δ.atType u₀.site.points,located u₀ δ t.link.obeys.src.site t.link.term⟩

end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Use a dependent sum at the original level to add the projection back and evidence
of its validity. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Word)} {l₀ : Family X}

namespace LocalFields
open ObjectTrees
variable {h p : Family X}

open Parcel

omit [Recipes] [WithTrees] in
theorem smallDesk [Layered.Fits i] (h : Display E i d T b₀ l₀) (a₀ : InOrder E i a)
    (w : Form E W i) (d₀ : TermAt E D (line W T)) :
    ∃ (Y : Type) (L : Base Y) (m : Y → X) (x f : Obj Y),
      OpenDesk E i a T b₀ W D L m x f := by
  let x := use (w.wk w.drop) (h.form.wk w.drop) (d₀.pull w.drop) w.var
  let s := h.atSite w.drop x
  let j := (funSpace s.site.points (a₀.site.points.wk w.drop)).level (Nat.max_self i)
  let r := w.drop.comp j.drop
  let u := s.pull j.drop
  obtain ⟨B,t⟩ := inspectLink (a₀.pull r) ⟨u.name,u.legends⟩ j.var
  have c := (t.read t.form.drop).mp ⟨_,t.form.var⟩
  let e := j.drop.comp t.form.drop
  have q := Parcel.Code.join w (Parcel.Code.join j (sealedAt t.form))
  refine ⟨_,t.form.bind,_,_,_,w.drop.comp e,h.form,x.pull e,
    ⟨_,w.var.pull e,(x.pull e).same⟩,c.2,q,?_⟩
  intro Z K n y f l y₀ k g
  obtain ⟨v,v₀,c₀⟩ := k
  let p := along l w v₀
  let z₀ := x.pull p
  obtain ⟨η,δ⟩ := h.changeAge l y₀ z₀ c₀.rev
  let fg := Copy.relink η δ g
  let j₀ := along p j fg.term
  obtain ⟨_,t₀⟩ := (t.read j₀).mpr ⟨s.pull p,fg⟩
  refine ⟨_,along j₀ t.form t₀,rfl,η,δ,?_⟩
  intro Y L m y l' g'
  exact arrowAlong (δ.pull l') (g.obeys.src.site.points.wk l').same (g.term.same.pull l')
    (g'.conv (δ.rev.pull l')).same

omit [Recipes] [WithTrees] in
theorem directory [Layered.Fits i] (h : Display E i d T b₀ l₀) (a₀ : InOrder E i a)
    (w : Form E W i) (d₀ : TermAt E D (line W T)) :
    ∃ V h p, Directory E i a T b₀ W D V h p := by
  obtain ⟨_,_,_,_,_,z⟩ := smallDesk h a₀ w d₀
  exact directoryOf z

end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo
