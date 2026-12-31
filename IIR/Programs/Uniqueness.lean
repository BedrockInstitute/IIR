module

public import IIR.Programs.Paths

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)

section
/-! Disjoint cones are tested by the original accessibility type at their intersection. -/
variable [Book] [Wide.Syntax] [Wide.Rules] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}
open _root_.Annotated.Layered.Mahlo.Place

def cone (q : PR 2) (x : Obj X) : Mahlo.Place.Row X :=
  fun t y => route q (K (x t)) (K y) ()

def avoid (q : PR 2) (x : Obj X) : Mahlo.Place.Row X :=
  Mahlo.Place.no (room q) (cone q x)

abbrev Away (E : Base X) (q : PR 2) (x w : Obj X) := Has E (avoid q x) w

theorem coneType (q : PR 2) (i : Num E x) : Mahlo.Place.Fits E (room q) 0 (cone q x) :=
  fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ r j => routeType q (i.pull r) j
theorem stable (q : PR 2) (i : Num E x) : Mahlo.Place.Fixed E (room q) 0 (avoid q x) :=
  (site q E).negative (coneType q i) (fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ r j t a w => compose (q := q) (i.pull r) j t w a)

theorem cross (i : Num E x) (j : Num E y) (t : Num E z) (w : Away E q x y)
    (p : Travel E q y z) (r : Travel E q x z) : Have E (Reached q z) :=
  (site q E).refute (coneType q i) j w t p r

theorem pay (i : Num E x) (j : Num E y) (w : Away E q x y)
    (p : Travel E q y x) : Have E (Reached q x) :=
  cross i j i w p (stationary q i)

theorem recover (i : Num E x) (w : Away E q x x) : Have E (Reached q x) :=
  pay i i w (stationary q i)

def asks (E : Base X) (q : PR 2) (x y : Obj X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {z : Obj Y}, Arrow F E m →
    Num F z → Have F (holds q z (x ∘ m)) → Away F q z (y ∘ m)

theorem atRoot (i : Num E x) (j : Num E y) (p : Travel E q y x)
    (h : asks (E := E) q x y) : Have E (Reached q x) := by
  apply assemble i
  apply Transfinite.enough (nodeType q _) q i
  intro Y F m z _ e l d
  let b := j.pull e
  let a := i.pull e
  exact pay (q := q) l b (h e l (given d))
    (compose b a l (p.pull e) (step a l (given d)))

end

section
/-! Analyze the first step at a common successor and discharge the negative test. -/
variable [Book] [Wide.Syntax] [Wide.Rules] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}
open _root_.Annotated.Layered.Mahlo.Place

omit [Wide.Rules] in
theorem carryPath {m : Y → X} (p : Travel E q x y) (r : Arrow F E m) :
    Travel F q (x ∘ m) (y ∘ m) := Have.pull (m := m) (a := route q x y) p r

omit [Wide.Rules] in
theorem asks.pull {m : Y → X} (h : asks E q x y) (r : Arrow F E m) :
    asks F q (x ∘ m) (y ∘ m) :=
  fun s => h (r.comp s)

variable [WithComputation]

theorem atSame (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (e : IsEqual E x z) : Have E (Reached q z) := by
  have a : Over E (route q (y ∘ Prod.fst) Prod.snd) 0 :=
    routeType q (j.pull (nat E).drop) (nat E).var
  let b := along a t i (reverse i t e) p
  exact along (nodeType q E) i t e (atRoot i j b h)

theorem afterEdge (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (s : Num E k) (e : Have E (stepN q x z (succ k))) :
    Have E (Reached q z) := by
  obtain ⟨_,u,r,w⟩ := unlink i t s e
  exact cross (q := q) u j t (h (GeneralIIR.Tight.Section.Arrow.refl E) u r) p
    (giveSome (trailType q u t) s w)

def meeting (q : PR 2) (x z : Obj X) : Family X :=
  fun a => trail q x z a ⟶ atPoint q (z a.1)

theorem meet (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (r : Travel E q x z) : Have E (Reached q z) := by
  obtain ⟨_,s,w⟩ := getSome (trailType q i t) r
  let f := member q t
  have d : Over E (meeting q x z) 0 := funSpace (trailType q i t) (f.wk (nat E).drop)
  apply Have.use (splitNumber d ?_ ?_ s) (leg q i t s) f w
  · let v₀ := leg q i t (start E)
    let e := v₀.drop
    exact imply v₀ f (atSame (q := q) (i.pull e) (j.pull e) (t.pull e) (carryPath p e)
      (h.pull e) ((given v₀.var).convert ((nilEq q i t).pull e)))
  · let a := nat E
    let b := leg q (i.pull a.drop) (t.pull a.drop) (increment a.var)
    let u := a.drop.comp b.drop
    exact imply b (f.wk a.drop) (afterEdge (q := q) (i.pull u) (j.pull u) (t.pull u) (carryPath p u)
      (h.pull u) (a.var.pull b.drop) (given b.var))

theorem advance (i : Num E x) (j : Num E y) (h : asks E q x y) :
    Away E q x y :=
  (site q E).dismiss (coneType q i) j
    (fun e t₀ p => meet (i.pull e) (j.pull e) t₀ p (h.pull e))

end

end Annotated.Layered.Script.Arithmetic.Path

namespace Annotated.Layered.Endpoint
open Write _root_.Annotated.Layered.Script _root_.Annotated.Layered.Script.Arithmetic _root_.Annotated.Layered.Script.Arithmetic.Path IIR.Beth
open SetLogic (PR)
variable [Book] [Wide.Syntax] [Wide.Rules] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

section
/-! Worlds of labelled terms and the Beth frame with stopping by accessibility. -/
structure Place where
  X : Type
  base : Base X
  term : Obj X
  num : Num base term

structure Go (q : PR 2) (w v : Place) : Type 1 where
  subst : v.X → w.X
  weakening : Arrow v.base w.base subst
  along : Travel v.base q (w.term ∘ subst) v.term

variable {w v u : Place}

def Go.wk (q : PR 2) (w : Place) {Y} {L : Base Y} {f : Y → w.X} (r : Arrow L w.base f) :
    Go q w ⟨Y,L,w.term ∘ f,w.num.pull r⟩ :=
  ⟨f,r,stationary q (w.num.pull r)⟩

def here (q : PR 2) (w : Place) : Go q w w :=
  ⟨id,GeneralIIR.Tight.Section.Arrow.refl w.base,stationary q w.num⟩

def link (a : Go q w v) (b : Go q v u) : Go q w u :=
  ⟨a.subst ∘ b.subst,a.weakening.comp b.weakening,
    compose (q := q) (w.num.pull (a.weakening.comp b.weakening))
      (v.num.pull b.weakening) u.num (carryPath a.along b.weakening) b.along⟩

abbrev End (q : PR 2) (w : Place) := Have w.base (Reached q w.term)

theorem later (a : Go q w v) (h : End q w) : End q v :=
  carried (q := q) (w.num.pull a.weakening) v.num a.along (h.pull a.weakening)

def start : Place :=
  let b := nat single
  ⟨Unit × Term,b.bind,Prod.snd,b.var⟩

omit [Wide.Syntax]
  [Wide.Rules] in
theorem read (h : End q start) :
    Have single (Script.K (Counting.allPoints q)) := complete h

structure Names where
  admits : {X : Type} → Base X → Obj X → Prop
  defaultName : ∀ {X : Type} (E : Base X), {x : Obj X // admits E x}
  change : ∀ {X Y : Type} {E : Base X} {L : Base Y} {f : Y → X} {x},
    Arrow L E f → admits E x → admits L (x ∘ f)

abbrev Names.At (N : Names) (w : Place) := {x : Obj w.X // N.admits w.base x}
abbrev frame (q : PR 2) (N : Names) : IIR.Beth.Frame where
  World := Place
  D := N.At
  Map := Go q
  stay := here q _
  comp := link
  send a b := ⟨b.val ∘ a.subst,N.change a.weakening b.property⟩
  here _ := rfl
  path _ _ _ := rfl
  stop := End q
  keep := later
  seed w := N.defaultName w.base

end

section
open IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (cons F)

section
/-! Object numerals as names in the original Beth frame. -/
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

abbrev Index (w : Place) := {x : Obj w.X // Num w.base x}
def shift (a : Go q w v) (x : Index w) : Index v :=
  ⟨x.val ∘ a.subst,x.property.pull a.weakening⟩

def writeAt (a : Go q w v) (x : N.At w) : N.At v := (frame q N).send a x

abbrev Args (N : Names) (n : Nat) (w : Place) := Fin n → N.At w
def moveAt (a : Go q w v) (e : Args N n w) : Args N n v := fun i => writeAt a (e i)

def SameAt (d : Diagram (frame q N)) (x y : N.At w) : Prop :=
  ∀ {k : Nat} (e : Args N k w) (A : F (k+1)), d.Holds (w := w) (cons x e) A →
    d.Holds (w := w) (cons y e) A

structure Numerals (q : PR 2) (N : Names) where
  name : ∀ {w : Place}, Index w → N.At w
  change : ∀ {w v} (a : Go q w v) (x : Index w), writeAt a (name x) = name (shift a x)

structure Natural (d : Diagram (frame q N)) (l : Numerals q N) (o : N.At w) : Prop where
  intro : ∀ {v} (a : Go q w v) (t : Index v),
    d.Has (w := v) (l.name t) (writeAt a o)
  cover : ∀ {v} (a : Go q w v) (x : N.At v), d.Has (w := v) x (writeAt a o) →
    (∀ {u} (b : Go q v u) (t : Index u), SameAt d (l.name t) (writeAt b x) → End q u) →
    End q v

variable {l : Numerals q N} {o : N.At w}

theorem Natural.forward (s : Natural d l o) (a : Go q w v) :
    Natural d l (writeAt a o) :=
  ⟨fun b => s.intro (link a b),fun b => s.cover (link a b)⟩

theorem Natural.enumerate {e : Args N n w} {j : Fin n} {A : F (n+1)}
    (s : Natural d l (e j))
    (h : ∀ {v} (a : Go q w v) (t : Index v), d.Holds (w := v) (cons (l.name t) (moveAt a e)) A) :
    d.Holds (w := w) e (SetLogic.ball j A) := by
  refine bounded (d := d) (w := w) (ρ := e) (B := A) (x := j) ?_
  intro v a x p
  apply (d.val A).stable
  intro z b r
  have t := ship (d := d) (w := v) (v := z) b p
  refine s.cover (link a b) (writeAt b x) t ?_
  intro u c i eq
  have y := h (link (link a b) c) i
  apply r c
  rw [insert,insert]
  exact eq _ A y

end

section
open SetLogic.PR (Good)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

section
/-! Testing the same predecessor argument order in the object model as in SetLogic. -/
abbrev Sat (d : Diagram (frame q N)) (w : Place) (e : Args N n w) (A : F n) :=
  d.Holds (w := w) e A
abbrev Mem (d : Diagram (frame q N)) (w : Place) (x y : N.At w) :=
  d.Has (w := w) x y

def key (i j : Fin n) : F (n+2) :=
  SetLogic.PR.Arith.Holds (up₂ i) (up₂ j) 0 v₁

def prior (i j k : Fin n) : F (n+1) :=
  SetLogic.ball i.succ (SetLogic.imp (key i j) (.mem 0 (up₂ k)))

structure Test (d : Diagram (frame q N)) (l : Numerals q N)
    (e : Args N n w) (i j k : Fin n) : Prop where
  nat : Natural d l (e i)
  subset : ∀ {v} (a : Go q w v) (t : N.At v), Mem d v t (writeAt a (e k)) →
      Mem d v t (writeAt a (e i))
  sign : ∀ {v} (a : Go q w v) (x : Index v),
      Mem d v (l.name x) (writeAt a (e k)) ↔ Away v.base q x.val v.term
  trueEdge : ∀ {v} (a : Go q w v) (x y : Index v),
      Have v.base (holds q y.val x.val) →
      Sat d v (cons (l.name y) (cons (l.name x) (moveAt a e))) (key i j)

variable {e : Args N n w} {l : Numerals q N} {i j k : Fin n}

theorem Test.move (s : Test d l e i j k) (a : Go q w v) : Test d l (moveAt a e) i j k :=
  ⟨s.nat.forward a,fun b => s.subset (link a b),fun b => s.sign (link a b),
     fun b => s.trueEdge (link a b)⟩

theorem Test.part (s : Test d l e i j k) : Sat d w e (SetLogic.subeq k i) := by
  refine bounded (d := d) (w := w) (ρ := e) (x := k) (B := .mem 0 i.succ) ?_
  intro v a x h
  exact (lookup (d := d) (w := v) (cons x (moveAt a e)) 0 i.succ).mpr (s.subset a x h)

theorem Test.before (s : Test d l e i j k) (x y : Index w)
    (a : Sat d w (cons (l.name x) e) (prior i j k))
    (r : Have w.base (holds q y.val x.val)) : Away w.base q y.val w.term := by
  let h := here q w
  apply (s.sign h y).mp
  let t := cons (l.name y) (cons (l.name x) e)
  apply (lookup (d := d) (w := w) t 0 (up₂ k)).mp
  refine applyAt (A := key i j) ?_ (s.trueEdge h x y r)
  exact Diagram.read (d := d) (w := w) (ρ := cons (l.name x) e)
    (B := SetLogic.imp (key i j) (.mem 0 (up₂ k))) (x := i.succ)
    a (l.name y) (s.nat.intro h y)

end

section
/-! Progress in the initial world reads back accessibility in the labelled calculus. -/
variable {e : Args N n w} {l : Numerals q N} {i j k : Fin n}

theorem Test.atNumber (s : Test d l e i j k) (x : Index w)
    (p : Sat d w (cons (l.name x) e) (prior i j k)) :
    Mem d w (l.name x) (e k) := by
  apply (s.sign (here q w) x).mpr
  apply advance x.property w.num
  intro Y F m z r t h
  let v : Place := ⟨Y,F,w.term ∘ m,w.num.pull r⟩
  let a : Go q w v := Go.wk q w r
  let b : Index v := ⟨z,t⟩
  refine (s.move a).before (shift a x) b ?_ h
  rw [← l.change]
  have h₀ : d.Holds (w := v) ((frame q N).move a (cons (l.name x) e)) (prior i j k) :=
    stronger (d := d) (ρ := cons (l.name x) e) (w := w) (v := v) (A := prior i j k) a p
  rw [insert] at h₀
  exact fun {u} => @h₀ u

theorem Test.progress (s : Test d l e i j k) : Sat d w e (Progress i j k) := by
  refine s.nat.enumerate (A := SetLogic.imp (prior i j k) (.mem 0 k.succ)) ?_
  intro v a x
  apply Diagram.imply
  intro u b p
  rw [insert] at p ⊢
  change Sat d u (cons (writeAt b (l.name x)) (moveAt (link a b) e)) (prior i j k) at p
  rw [l.change] at p
  apply (lookup (d := d) (w := u)
    (cons (writeAt b (l.name x)) (moveAt (link a b) e)) 0 k.succ).mpr
  rw [SetLogic.cons_zero,SetLogic.cons_succ,l.change]
  exact (s.move (link a b)).atNumber (shift b x) p

theorem Test.recover (s : Test d l e i j k) (p : Sat d w e (TI i j k)) : End q w := by
  let t : Index w := ⟨w.term,w.num⟩
  have a : Sat d w e (SetLogic.imp (Progress i j k) (SetLogic.ball i (.mem 0 k.succ))) := by
    exact Diagram.applyAt (d := d) (ρ := e) (w := w) (A := SetLogic.subeq k i)
      (B := SetLogic.imp (Progress i j k) (SetLogic.ball i (.mem 0 k.succ))) p s.part
  have h : Sat d w e (SetLogic.ball i (.mem 0 k.succ)) := by
    exact Diagram.applyAt (d := d) (ρ := e) (w := w) (A := Progress i j k)
      (B := SetLogic.ball i (.mem 0 k.succ)) a s.progress
  apply Path.recover (q := q) w.num
  apply (s.sign (here q w) t).mp
  apply (lookup (d := d) (w := w) (cons (l.name t) e) 0 k.succ).mp
  exact Diagram.read (d := d) (w := w) (ρ := e) (B := .mem 0 k.succ) (x := i)
    h (l.name t) (s.nat.intro (here q w) t)

end

end

end

end Annotated.Layered.Endpoint

/-! The unary zero predicate for object comparison. -/
namespace Annotated.Layered.Script.Arithmetic
namespace Addition
open Write Counting
open SetLogic (PR)
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m : Obj X} {D : Family X} {p q r : PR 2}

def vanishes (x : Obj X) := equalN x (K Counting.zero)

omit [WithElim] in
theorem van (i : Num E x) : Form E (vanishes x) 0 := idForm (nat _) i (start E)

end Addition
end Annotated.Layered.Script.Arithmetic

namespace Annotated.Layered.Script.Arithmetic.Multiple
open Write Counting Addition
open SetLogic (PR)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m : Obj X} {D : Family X} {p q r : PR 2}

section
/-! Object comparison recovers equality by truncated subtraction. -/
theorem reversePath (i : Num E x) (j : Num E y) (e : IsEqual E x y) :
    IsEqual E y x :=
  along (idForm (nat _) (nat E).var (i.pull (nat E).drop)) i j e (reflAt i)

theorem continuePath (i : Num E x) (j : Num E y) (k : Num E z)
    (e : IsEqual E x y) (d : IsEqual E y z) : IsEqual E x z :=
  along (idForm (nat _) (i.pull (nat E).drop) (nat E).var) j k d e

def testPair (x y : Obj X) : Obj X :=
  fun t => vanishes (minus x y) t ⟶ (vanishes (minus y x) t ⟶ equalN x y t)

def pointwise (x : Obj X) : Family X := testPair (x ∘ Prod.fst) Prod.snd

def comparison (x : Obj X) := prod (K ℕᵢ) (pointwise x)

theorem matchForm (i : Num E x) (j : Num E y) : Form E (testPair x y) 0 :=
  funSpace (van (diff i j)) (funSpace (van (diff j i)) (idForm (nat E) i j))

theorem comparisonForm (i : Num E x) : Form E (comparison x) 0 :=
  makePi (nat E) (matchForm (i.pull (nat E).drop) (nat E).var)

theorem applyMatch (i : Num E x) (j : Num E y) (r : Have E (comparison x))
    (u : IsEqual E (minus x y) (K Counting.zero))
    (v : IsEqual E (minus y x) (K Counting.zero)) : IsEqual E x y := by
  let a := Have.atArg r (nat E) (matchForm (i.pull (nat E).drop) (nat E).var) j
  let b := Have.use a (van (diff i j)) (funSpace (van (diff j i)) (idForm (nat E) i j)) u
  exact Have.use b (van (diff j i)) (idForm (nat E) i j) v

theorem giveMatch (i : Num E x) (j : Num E y)
    (w : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      IsEqual F (minus (x ∘ f) (y ∘ f)) (K Counting.zero) →
      IsEqual F (minus (y ∘ f) (x ∘ f)) (K Counting.zero) → IsEqual F (x ∘ f) (y ∘ f)) :
    Have E (testPair x y) := by
  let a := van (diff i j)
  let b := van (diff j i)
  let c := idForm (nat E) i j
  let d := b.wk a.drop
  exact imply a (funSpace b c) (imply d (c.wk a.drop)
    (w (a.drop.comp d.drop) (given (a.var.pull d.drop)) (given d.var)))

theorem atZero (i : Num E x) (h : IsEqual E (minus (K Counting.zero) x) (K Counting.zero)) :
    IsEqual E x (K Counting.zero) :=
  h.convert (pathTypeEq (diff (start E) i) i (start E) (start E) (baseDiff i) (start E).same)

end

section
/-! Comparing two unknown numerals under an arbitrary substitution. -/
theorem reduce (i : Num E x) (j : Num E y)
    (w : IsEqual E (minus (succ x) (succ y)) (K Counting.zero)) :
    IsEqual E (minus x y) (K Counting.zero) :=
  continuePath (diff i j) (diff (increment i) (increment j)) (start E)
    (reversePath (diff (increment i) (increment j)) (diff i j) (shift i j)) w

theorem pairAt (i : Num E x) (j : Num E y) (r : Have E (comparison x)) :
    Have E (testPair (succ x) (succ y)) := by
  apply giveMatch (increment i) (increment j)
  intro Y F f e u v
  let a := i.pull e
  let b := j.pull e
  let p := applyMatch a b (r.pull e) (reduce a b u) (reduce b a v)
  exact congruence (increment (nat F).var) a b p

theorem emptyLeft (j : Num E y) : Have E (testPair (K Counting.zero) y) := by
  apply giveMatch (start E) j
  intro Y F f e u _
  exact reversePath (j.pull e) (start F) (atZero (j.pull e) u)

theorem emptyRight (i : Num E x) : Have E (testPair x (K Counting.zero)) := by
  apply giveMatch i (start E)
  exact fun e _ v => atZero (i.pull e) v

theorem advance (i : Num E x) (r : Have E (comparison x)) :
    Have E (comparison (succ x)) := by
  let a := nat E
  let t := i.pull a.drop
  let b := nat a.bind
  let z := matchForm (increment (t.pull b.drop)) b.var
  let w := pairAt (t.pull b.drop) b.var (r.pull (a.drop.comp b.drop))
  exact abstractArg a (matchForm (increment t) a.var)
    (splitNumber z (emptyRight (increment t)) w a.var)

theorem zeroStep (E : Base X) : Have E (comparison (K Counting.zero)) :=
  abstractArg (nat E) (matchForm (start (nat E).bind) (nat E).var) (emptyLeft (nat E).var)

theorem decide (i : Num E x) : Have E (comparison x) := by
  refine Path.splitAt (D := comparison Prod.snd) (comparisonForm (nat E).var) (zeroStep E) ?_ i
  intro Y F f _ y u v
  exact advance u v

theorem agree (i : Num E x) (j : Num E y)
    (u : Have E (vanishes (minus x y))) (v : Have E (vanishes (minus y x))) :
    IsEqual E x y :=
  applyMatch i j (decide i) u v

end

end Annotated.Layered.Script.Arithmetic.Multiple

/-! A trichotomy rule whose branch witnesses can be consumed by an arbitrary object type. -/
namespace Annotated.Layered.Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}
variable {A : Obj X} {l : Nat} [Deep l]

theorem byZero (i : Num E x) (p : Form E A l)
    (z : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      IsEqual F (x ∘ f) (K Counting.zero) → Have F (A ∘ f))
    (s : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      Have F (positive (x ∘ f)) → Have F (A ∘ f)) : Have E A := by
  let a := nat E
  let b := idForm (nat E) i (start E)
  let c := idForm (nat a.bind) (i.pull a.drop) (increment a.var)
  let h := funSpace (idForm (nat a.bind) (i.pull a.drop) a.var) (p.wk a.drop)
  let h₀ := imply b p (z b.drop (given b.var))
  have hp := fromJudgment (test (increment a.var)) (start a.bind) (nextCheck a.var)
  let f := a.drop.comp c.drop
  have hi := i.pull f
  have hj := (increment a.var).pull c.drop
  have hr := Multiple.reversePath hi hj (given c.var)
  let hu := along (positiveAt (nat _).var) hj hi hr (hp.pull c.drop)
  let hs := imply c (p.wk a.drop) (s f hu)
  exact Have.use (splitNumber h h₀ hs i) (idForm a i i) p (reflAt i)

theorem compareOpen (i : Num E x) (j : Num E y) (p : Form E A l)
    (lt : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      Have F (holds lessCode (x ∘ f) (y ∘ f)) → Have F (A ∘ f))
    (eq : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      IsEqual F (x ∘ f) (y ∘ f) → Have F (A ∘ f))
    (gt : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      Have F (holds lessCode (y ∘ f) (x ∘ f)) → Have F (A ∘ f)) : Have E A := by
  refine byZero (diff i j) p ?_ (fun e h => lt e h)
  intro Y F f e u
  refine byZero (diff (j.pull e) (i.pull e)) (p.wk e) ?_ (fun t h => gt (e.comp t) h)
  intro Z G g t v
  exact eq (e.comp t) (Multiple.agree (i.pull (e.comp t)) (j.pull (e.comp t)) (u.pull t) v)

end Annotated.Layered.Script.Arithmetic.Path
