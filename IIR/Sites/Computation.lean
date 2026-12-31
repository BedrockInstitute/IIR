module

public import IIR.Sites.Substitution

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000
set_option maxHeartbeats 570000
namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {w : Y → X}
  {i j l k : Nat} {A B C P n m r h ξ η x y z e v u t a b c s f g d o : Obj X}
open Annotated.Counting

section
structure Insert (E : Base X) (S : X → Spec j) (s r n e u c : Obj X) : Prop where
  slab : TypedFamily E S
  top : TermAt E s (tree S)
  route : TermAt E r (track S)
  len : Num E n
  index : TermAt E e (arms S s)
  init : TermAt E u (origin S (nextAt S s e) r)
  tail : TermAt E c (chain S r n)

namespace Insert
variable {S : X → Spec j} (p : Insert E S s r n e u c)
include p

theorem pull (a₀ : Arrow F E w) :
    Insert F (S ∘ w) (s ∘ w) (r ∘ w) (n ∘ w) (e ∘ w) (u ∘ w) (c ∘ w) :=
  ⟨p.slab.pull a₀,p.top.pull a₀,p.route.pull a₀,p.len.pull a₀,p.index.pull a₀,
    p.init.pull a₀,p.tail.pull a₀⟩

variable [Raised j] [Fits j] [Charged 0]

theorem headEquality :
    Same E (arc S (shift S s r) (K Counting.zero)) (edge S s (get S r (K Counting.zero))) j :=
  p.slab.edgeAlong (p.slab.shiftFirst p.top p.route) (p.slab.shiftRest p.top p.route (start E))

omit [Charged 0] in
theorem pushed : TermAt E (shift S s r) (track S) :=
  p.slab.shiftAt p.top p.route

theorem piece :
    TermAt E (segment S s (get S r (K Counting.zero)) e u)
      (edge S s (get S r (K Counting.zero))) :=
  (p.slab.join p.top (p.slab.getAt p.route (start E))).packAt p.index p.init

theorem enter :
    TermAt E (stub S s r n e u) (atLink S (shift S s r) (succ n) (K Counting.zero)) :=
  let b := earlier (start E) (increment p.len)
  (funLam b p.headEquality.second (p.piece.pull b.drop)).conv
    (funEq b b.same p.headEquality.rev)

theorem endRel (t : Num E m) :
    Same E (atLink S (shift S s r) (succ n) (succ m)) (atLink S r n m) j := by
  have g := funEq (earlier (increment t) (increment p.len)) (belowAt t p.len)
    (p.slab.edgeAlong (p.slab.shiftRest p.top p.route t)
      (p.slab.shiftRest p.top p.route (increment t)))
  rw [Nat.zero_max] at g
  exact g

theorem leave (t : Num E m) :
    TermAt E (take S r n c m) (atLink S (shift S s r) (succ n) (succ m)) :=
  (p.slab.takeAt p.route p.len p.tail t).conv (p.endRel t).rev

def pieceAt (S : X → Spec j) (s r n e u c m : Obj X) :=
  fun x => chooseNat j ((S x).link (shift S s r x) (succ n x)) (stub S s r n e u x)
    ((S x).take (r x) (n x) (c x)) (m x)

theorem merge (t : Num E m) :
    TermAt E (pieceAt S s r n e u c m) (atLink S (shift S s r) (succ n) m) :=
  let d := nat E
  splitAt (p.slab.steps p.pushed (increment p.len)) p.enter ((p.pull d.drop).leave d.var) t

theorem give :
    TermAt E (insertEdge S s r n e u c) (chain S (shift S s r) (succ n)) :=
  let d := nat E
  lambda d (p.slab.steps p.pushed (increment p.len)) ((p.pull d.drop).merge d.var)

theorem firstPart :
    EqAt E (take S (shift S s r) (succ n) (insertEdge S s r n e u c) (K Counting.zero))
      (stub S s r n e u) (atLink S (shift S s r) (succ n) (K Counting.zero)) :=
  let d := nat E
  let k := p.slab.steps p.pushed (increment p.len)
  (beta d k ((p.pull d.drop).merge d.var) (start E)).thenEq
    (splitZero k p.enter ((p.pull d.drop).leave d.var))

theorem remainder (t : Num E m) :
    EqAt E (take S (shift S s r) (succ n) (insertEdge S s r n e u c) (succ m))
      (take S r n c m) (atLink S r n m) :=
  let d := nat E
  let k := p.slab.steps p.pushed (increment p.len)
  ((beta d k ((p.pull d.drop).merge d.var) (increment t)).thenEq
    (splitNext k p.enter ((p.pull d.drop).leave d.var) t)).conv (p.endRel t)
end Insert

end

namespace Insert
variable {S : X → Spec j} (p : Insert E S s r n e u c)
include p
variable [Raised j] [Fits j] [Charged 0]

theorem readFirst :
    EqAt E (firstStep S (shift S s r) n (insertEdge S s r n e u c))
      (segment S s (get S r (K Counting.zero)) e u)
      (edge S s (get S r (K Counting.zero))) := by
  let a := earlier (start E) (increment p.len)
  let b := p.headEquality.second
  let q := firstAt p.len
  have e := p.firstPart.rev.conv (funEq a a.same p.headEquality)
  have w := arrowAlong a.same p.headEquality.rev e q.same
  exact w.rev.thenEq (beta a (b.pull a.drop) (p.piece.pull a.drop) q)

theorem readTail :
    EqAt E (trim S (shift S s r) n (insertEdge S s r n e u c))
      c (chain S r n) := by
  let d := nat E
  let w := p.slab.steps p.route p.len
  let q := (p.slab.identity p.top p.route).rev
  let k := d.var
  let m := p.slab.pull d.drop
  let z := p.slab.trackAt.wk d.drop
  let t := (m.pull z.drop).linkAt z.var ((p.len.pull d.drop).pull z.drop) (k.pull z.drop)
  let eq := q.pull d.drop
  have same := sameFill z t eq.first eq.second eq
  let b := (p.pull d.drop).remainder k
  exact ((eta d w p.tail).rev.thenEq (lambdaAlong d.same same b.rev)).rev

omit [Charged 0] in
theorem back :
    EqAt E (skip S (shift S s r)) r (track S) :=
  p.slab.identity p.top p.route

end Insert

section
variable [Fits i]

theorem carryRight [Fits j] {D : Family X} (g : Form E A i) (p : Form g.bind D j)
    (r : EqAt E y x A) (z : EqAt E e (confirm i A x) (pathAt i A x y))
    (k : TermAt E t (fill D x)) :
    EqAt E (carry i j A D x y e t) t (fill D x) := by
  let b := idForm (g.wk g.drop) (r.second.pull g.drop) g.var
  let q := (Link.unit (idle E)).extend g r.first r.second r
  let m := q.extend b z.first (reflexive g r.second) z
  let v := g.drop.comp b.drop
  let w := carryAt (g.wk v) (p.wk (v.pair g)) (r.second.pull v) (g.var.pull b.drop)
    b.var (k.pull v)
  let t' := p.wk b.drop
  exact ((m.terms t' w).conv (m.types t')).thenEq (carryRefl g p r.second k)

def invert (i : Nat) (A x y z : Obj X) :=
  carry i i A (fun w => ident i (A w.1) w.2 (x w.1)) x y z (confirm i A x)

theorem invertAt (g : Form E A i) (a₀ : TermAt E x A) (a₁ : TermAt E y A)
    (q : TermAt E z (pathAt i A x y)) : TermAt E (invert i A x y z) (pathAt i A y x) :=
  carryAt g (idForm (g.wk g.drop) g.var (a₀.pull g.drop)) a₀ a₁ q (reflexive g a₀)

theorem invertEq (g : Form E A i) (a₀ : TermAt E x A) (q : EqAt E y x A) :
    EqAt E (invert i A x y (confirm i A x)) (confirm i A x) (pathAt i A y x) :=
  let p := idForm (g.wk g.drop) g.var (a₀.pull g.drop)
  let u := (reflexive g a₀).conv (pathLast g a₀ q).rev
  (carryRight g p q u.same (reflexive g a₀)).conv (sameFill g p a₀ q.first q.rev)

end

end Annotated.Layered.Tall

end

set_option maxHeartbeats 1100000
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j l : Nat} [Deep i] [Deep l]
variable {W D S R A B P x y u v a b f g z t k : Obj X}
namespace ObjectTrees

section
/-! The fold of an ordinary inductive family computes W hypotheses.
Both argument changes use joint dependent substitution. -/
abbrev Principal (E : Base X) (i l : Nat) (W D P : Obj X) :=
  Motive E (stub i).r (hold (unit 0)) (hold (unit 0)) W D P l

def gatherIH (i l : Nat) (W D P g S x : Obj X) :=
  history (stub i).r l (hold (unit 0)) (hold (unit 0)) W D P g S (hold (star 0)) x

variable [WithConstructors]

theorem needed (p : Principal E i l W D P) (s : Shape E i S)
    (n : TermAt E x (payload i W D S)) :
    Form E (requirement i l W D P S x) (max i l) :=
  p.ihForm s (Script.sole _ _) n

theorem used (p : Principal E i l W D P)
    (v₀ : TermAt E g (sectionOf l W P)) (s : Shape E i S)
    (n : TermAt E x (payload i W D S)) :
    TermAt E (gatherIH i l W D P g S x) (requirement i l W D P S x) :=
  p.map v₀ s (Script.sole _ _) n

section
variable (p : Principal E i l W D P) (h : Shape E i S) (k₀ : Shape E i R)
    (n : TermAt E x (payload i W D S)) (m : TermAt E y (payload i W D R))
    (z₀ : EqAt E S R (Signs i)) (t₀ : EqAt E x y (payload i W D S))
include p h k₀ n m z₀ t₀

theorem changeRequirement : Same E (requirement i l W D P S x)
    (requirement i l W D P R y) (max i l) := by
  let a₀ := signs E i
  let c := unpack (p.toDecoder.pull a₀.drop) a₀.var
  let r := a₀.drop.comp c.drop
  let b₀ := needed (p.pull r) (a₀.var.pull c.drop) c.var
  exact together a₀ c h k₀ z₀ n m t₀ b₀

theorem changeCall (w : TermAt E g (sectionOf l W P)) :
    EqAt E (gatherIH i l W D P g S x) (gatherIH i l W D P g R y)
      (requirement i l W D P S x) := by
  let a₀ := signs E i
  let c := unpack (p.toDecoder.pull a₀.drop) a₀.var
  let r := a₀.drop.comp c.drop
  let b₀ := needed (p.pull r) (a₀.var.pull c.drop) c.var
  let v₀ := used (p.pull r) (w.pull r) (a₀.var.pull c.drop) c.var
  exact togetherBody a₀ c h k₀ z₀ n m t₀ b₀ v₀

end

end

section
/-! Through the leading ordinary field, keeping all type annotations. -/
variable [WithConstructors]
variable (p : Principal E i l W D P) (h : Form E A i)
include p h

def out (i : Nat) (W D A B a b : Obj X) :=
  link i A (stage i W D A B) a (strip i W D (see i A B a) b)

section
variable (m : TermAt E B (family i A)) (n : TermAt E a A)
    (v₀ : TermAt E b (line (see i A B a) W))
include m n v₀
local notation "Band" => band i (see i A B a)
local notation "Record" => out i W D A B a b
local notation "Strip" => strip i W D (see i A B a) b
local notation "Req" => requirement i l W D P
local notation "Code" => roots i A B

omit [Deep l] in
theorem secondAt :
    TermAt E Strip (fill (stage i W D A B) a) :=
  (stripType p.toDecoder (mapType h m n) v₀).conv (slotEq p.toDecoder h m n).rev

theorem firstTrace : Same E (Req Code Record) (Req Band Strip) (max i l) := by
  let j₀ := Script.sole E 0
  let q := p.toDecoder
  let c := argPair q h m
  let x₀ := secondAt p h m n v₀
  let k := c.join n x₀
  let h₀ := bodyType h m
  let l₀ := use h (signs E i) h₀ n
  let r₀ := use h (signs E i) h₀ (c.left k)
  let z₀ := arrowEq h (signs E i) h₀.same n (c.beta₁ n x₀).rev
  let f₀ := changeRequirement p l₀ r₀ x₀ (c.right k) z₀ (c.beta₂ n x₀).rev
  let w₀ := stripType q (mapType h m n) v₀
  let s₀ := changeRequirement p l₀ (forkType (mapType h m n)) x₀ w₀ (openBody h m n) x₀.same
  exact ((p.ihArg j₀ h h₀ k).thenEq f₀.rev).thenEq s₀

theorem moveFirst (w : TermAt E g (sectionOf l W P)) :
    EqAt E (gatherIH i l W D P g Code Record) (gatherIH i l W D P g Band Strip) (Req Band Strip) := by
  let j₀ := Script.sole E 0
  let q := p.toDecoder
  let c := argPair q h m
  let x₀ := secondAt p h m n v₀
  let k := c.join n x₀
  let h₀ := bodyType h m
  let l₀ := use h (signs E i) h₀ n
  let r₀ := use h (signs E i) h₀ (c.left k)
  let z₀ := arrowEq h (signs E i) h₀.same n (c.beta₁ n x₀).rev
  let f₀ := changeCall p l₀ r₀ x₀ (c.right k) z₀ (c.beta₂ n x₀).rev w
  let w₀ := stripType q (mapType h m n) v₀
  let s₀ := changeCall p l₀ (forkType (mapType h m n)) x₀ w₀ (openBody h m n) x₀.same w
  let f₁ := changeRequirement p l₀ r₀ x₀ (c.right k) z₀ (c.beta₂ n x₀).rev
  let t₂ := (p.mapArg w j₀ h h₀ k).conv (p.ihArg j₀ h h₀ k)
  exact (((t₂.conv f₁.rev).thenEq f₀.rev).thenEq s₀).conv (changeRequirement p l₀
    (forkType (mapType h m n)) x₀ w₀ (openBody h m n) x₀.same)

end

end

section
/-! At the recursive field the hypothesis is a dependent pair. The
first projection of the mapped pair is definitionally the child map. -/
def splitMeet (i : Nat) (A B : Obj X) := fun q => (times i i (A q) (B q)).ty
theorem firstOfPair (h : Form E A i) (v₀ : Form E B i) (n : TermAt E a A)
    (t₀ : TermAt E b B) (m : TermAt E x (splitMeet i A B))
    (e₀ : EqAt E x (fun q => (times i i (A q) (B q)).pair (a q) (b q)) (splitMeet i A B)) :
    EqAt E (fun q => (times i i (A q) (B q)).fst (x q)) a A := by
  let z₀ := timesForm h v₀
  let w := project (h.wk z₀.drop) (v₀.wk z₀.drop) z₀.var
  let q := sameBody z₀ (h.wk z₀.drop) w m (pairOf h v₀ n t₀) e₀
  exact q.thenEq (firstBeta h (constant h v₀) n (t₀.conv (constBeta h n v₀).rev))

variable [WithConstructors]
section
variable (p : Principal E i l W D P) (h : Form E A i) (m : TermAt E x (payload i W D (band i A)))
include p h m
local notation "Kids" => kids i W D A x
local notation "Rest" => extras i l W D P A x
local notation "Want" => expected l W A P Kids

theorem extrasType : Form E Rest (max i l) := by
  let q := p.toDecoder
  let k := q.recParts h (Script.sole _ _) (trivialMap h) (finish q h) m
  exact p.ihForm (following q h k.1) (Script.sole _ _) k.2

theorem childClaims : Form E Want (max i l) :=
  p.eachBranch h (trivialMap h) ((fieldPair p.toDecoder h).left m)

theorem facts : Same E (requirement i l W D P (band i A) x)
    (splitMeet (max i l) Want Rest) (max i l) :=
  p.ihRec (Script.sole E 0) h (trivialMap h) (finish p.toDecoder h) m

theorem fetch (n : TermAt E t (requirement i l W D P (band i A) x)) :
    TermAt E (projectAtField i l W D P A x t) Want :=
  project (childClaims p h m) (extrasType p h m) (n.conv (facts p h m))

theorem fetchBeta (w : TermAt E g (sectionOf l W P)) :
    EqAt E (projectAtField i l W D P A x (gatherIH i l W D P g (band i A) x))
      (moves l W A P g Kids) Want := by
  let q := p.toDecoder
  let r := trivialMap h
  let v₀ := finish q h
  let j₀ := Script.sole E 0
  let y₀ := q.recParts h j₀ r v₀ m
  let z₀ := used p w (following q h y₀.1) y₀.2
  let e₀ := (p.mapRec w j₀ h r v₀ m).conv (facts p h m)
  let n := p.applyBranches w h r ((fieldPair q h).left m)
  let c := (used p w (forkType h) m).conv (facts p h m)
  exact firstOfPair (childClaims p h m) (extrasType p h m) n z₀ c e₀
end

end

section
/-! Reindex through the constructor's recursive argument. -/
variable (p : Principal E i l W D P) (h : Form E A i)
include p h

theorem expectedType (m : TermAt E b (line A W)) :
    Form E (expected l W A P b) (max i l) :=
  p.eachBranch h (trivialMap h) m
theorem readMoves (m : TermAt E b (line A W)) (w : TermAt E g (sectionOf l W P)) :
    TermAt E (moves l W A P g b) (expected l W A P b) :=
  p.applyBranches w h (trivialMap h) m

section
variable [WithConstructors]
variable (m : TermAt E b (line A W))
include m
local notation "Stripe" => strip i W D A b
local notation "Kids" => kids i W D A (strip i W D A b)
local notation "Want" => expected l W A P b
local notation "Field" => projectAtField i l W D P A (strip i W D A b)
local notation "Real" => gatherIH i l W D P g (band i A) (strip i W D A b)

theorem childEq : Same E (expected l W A P Kids) Want (max i l) := by
  let q := p.toDecoder
  let v₀ := fields q h
  let z₀ := fieldPair q h
  let j₀ := z₀.left (stripType q h m)
  let e₀ := z₀.beta₁ m (nilAt q h m)
  let b₀ := expectedType (p.pull v₀.drop) (h.wk v₀.drop) v₀.var
  exact sameFill v₀ b₀ j₀ m e₀

theorem advances (w : TermAt E g (sectionOf l W P)) :
    EqAt E (moves l W A P g Kids) (moves l W A P g b) Want := by
  let q := p.toDecoder
  let v₀ := fields q h
  let z₀ := fieldPair q h
  let j₀ := z₀.left (stripType q h m)
  let e₀ := z₀.beta₁ m (nilAt q h m)
  let b₀ := expectedType (p.pull v₀.drop) (h.wk v₀.drop) v₀.var
  let d₀ := readMoves (p.pull v₀.drop) (h.wk v₀.drop) v₀.var (w.pull v₀.drop)
  exact (sameBody v₀ b₀ d₀ j₀ m e₀).conv (childEq p h m)

theorem prompt (v₀ : TermAt E t (requirement i l W D P (band i A) Stripe)) :
    TermAt E (Field t) Want :=
  (fetch p h (stripType p.toDecoder h m) v₀).conv (childEq p h m)

theorem response (w : TermAt E g (sectionOf l W P))
    (v₀ : TermAt E t (requirement i l W D P (band i A) Stripe))
    (q₀ : EqAt E t Real (requirement i l W D P (band i A) Stripe)) :
    EqAt E (Field t) (moves l W A P g b) Want := by
  let s := stripType p.toDecoder h m
  let z₀ := needed p (forkType h) s
  let d₀ := expectedType p h m
  let r := z₀.drop
  let f₀ := prompt (p.pull r) (h.wk r) (m.pull r) z₀.var
  let c := sameBody z₀ (d₀.wk r) f₀ v₀ (used p w (forkType h) s) q₀
  let e₀ := (fetchBeta p h s w).conv (childEq p h m)
  exact (c.thenEq e₀).thenEq (advances p h m w)
end

end

section
/-! The step method is first written against a packed shape position. -/
variable [WithConstructors]

def evalAt (i l : Nat) (A B P g x : Obj X) :=
  gatherIH i l (treeOf i A B) (decoding i A B) P g (roots i A B) x

namespace Study
variable (c₀ : Study E i l A B P)
include c₀
local notation "Tree" => treeOf i A B
local notation "Aux" => decoding i A B
omit [Deep l] in
theorem fold : Induction E (stub i).r (hold (unit 0)) (hold (unit 0))
    (roots i A B) P l :=
  (plain E i).byMotive c₀.fixed c₀.motive
omit [Deep l] in
theorem panel : Principal E i l Tree Aux P := c₀.fold.toMotive
theorem traceType (s : TermAt E x (cargo i A B)) :
    Form E (trace i l A B P x) (max i l) := needed c₀.panel c₀.fixed s
theorem localProcess (s : TermAt E x (cargo i A B)) :
    Form E (process i l A B P x) (max i l) :=
  c₀.fold.methodType (Script.sole _ _) s

section
variable (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a))
include n v₀
theorem projectTrace (z₀ : TermAt E x (trace i l A B P (make i A B a b))) :
    TermAt E (projected i l A B P a b x) (expect i l A B a b P) :=
  prompt c₀.panel (c₀.field n) v₀ (z₀.conv (firstTrace c₀.panel c₀.base c₀.fibers n v₀))

theorem adaptWell (w : TermAt E f (rule i l A B P)) :
    TermAt E (adapt i l A B P f a b) (process i l A B P (make i A B a b)) := by
  let h := c₀.traceType (c₀.packed n v₀)
  let r := h.drop
  let q := c₀.pull r
  let z₀ := q.projectTrace (n.pull r) (v₀.pull r) h.var
  let y₀ := q.invoke (w.pull r) (n.pull r) (v₀.pull r) z₀
  exact funLam h (mapType c₀.tree c₀.motive (c₀.cons n v₀)) y₀

theorem openStep (w : TermAt E f (rule i l A B P)) (y₀ : TermAt E g (sectionOf l Tree P)) :
    EqAt E (Script.call (trace i l A B P (make i A B a b)) (goal i l A B P a b)
        (adapt i l A B P f a b) (evalAt i l A B P g (make i A B a b)))
      (callNode i l A B P f a b (subtree i l A B P g a b)) (goal i l A B P a b) := by
  let z₀ := c₀.packed n v₀
  let h := c₀.traceType z₀
  let r := h.drop
  let q := c₀.pull r
  let u₀ := q.projectTrace (n.pull r) (v₀.pull r) h.var
  let t₀ := q.invoke (w.pull r) (n.pull r) (v₀.pull r) u₀
  let k₀ := used c₀.panel y₀ c₀.fixed z₀
  let d₀ := mapType c₀.tree c₀.motive (c₀.cons n v₀)
  let c := beta h (d₀.wk r) t₀ k₀
  let f₀ := k₀.conv (firstTrace c₀.panel c₀.base c₀.fibers n v₀)
  let e₀ := response c₀.panel (c₀.field n) v₀ y₀ f₀
    (moveFirst c₀.panel c₀.base c₀.fibers n v₀ y₀)
  let a₀ := expectedType c₀.panel (c₀.field n) v₀
  exact c.thenEq (arrowEq a₀ d₀ (c₀.method w n v₀).same (c₀.projectTrace n v₀ k₀) e₀)
end
end Study

end

section
/-! W elimination and its judgmental computation, with arbitrary
levels for the motive and arbitrary parameters in the ambient context. -/
variable [WithComputation]
namespace Study
variable (c₀ : Study E i l A B P)
include c₀

local notation "Tree" => treeOf i A B

theorem needType : Form c₀.incoming.bind (need i l A B P) (max i l) :=
  (c₀.pull c₀.incoming.drop).localProcess c₀.incoming.var

variable (w : TermAt E f (rule i l A B P))
include w

theorem prepared :
    TermAt c₀.second.bind (adapted i l A B P f)
      (need i l A B P ∘ arranged i A B) := by
  let h := c₀.second.drop
  let r := c₀.base.drop.comp h
  exact (c₀.pull r).adaptWell (c₀.base.var.pull h) c₀.second.var (w.pull r)
theorem workerType :
    TermAt E (worker i l A B P f) (prod (cargo i A B) (need i l A B P)) :=
  lambda c₀.incoming c₀.needType (c₀.extract c₀.needType (c₀.prepared w))
theorem elim : TermAt E (induct i l A B P f) (sectionOf l Tree P) :=
  c₀.fold.eliminate (c₀.workerType w)
theorem compute (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    EqAt E (atTree i l A B P (induct i l A B P f) (sup i A B a b))
      (callNode i l A B P f a b (subtree i l A B P (induct i l A B P f) a b))
      (goal i l A B P a b) := by
  let x₀ := c₀.packed n v₀
  let r := c₀.elim w
  let z₀ := used c₀.panel r c₀.fixed x₀
  let a₀ := c₀.fold.compute (c₀.workerType w) (Script.sole _ _) x₀
  let t₀ := c₀.reducing c₀.needType (c₀.prepared w) n v₀
  let o := mapType c₀.tree c₀.motive (c₀.cons n v₀)
  let h := arrowEq (c₀.traceType x₀) o t₀ z₀ z₀.same
  exact (a₀.thenEq h).thenEq (c₀.openStep n v₀ w r)

end Study

end

end ObjectTrees
end Annotated.Layered.Mahlo
