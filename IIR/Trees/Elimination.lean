module

public import IIR.Trees.Branches
public import IIR.Trees.Reduction

@[expose] public section

set_option autoImplicit false

/-! The eliminator judgment, with all application labels and the
argument to the recursive hypotheses retained. -/
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Builder
variable [WithComputation]
namespace Induction

def task (p : Induction E ⟨.plain,i,j⟩ I O S P l) :
    Plain.Task (Fixed.site E) ⟨i,j⟩ l :=
  ⟨p.construct p.signature,p.toMotive.unmarked.f⟩

def taskAt (p : Induction E ⟨.indexed k,i,j⟩ I O S P l) :
    Indexed.Task (Fixed.site E) ⟨i,j,k⟩ l :=
  ⟨p.constructAt p.signature,p.toMotive.labelled.f⟩

set_option maxHeartbeats 400000 in
theorem compute (p : Induction E r I O S P l)
    (k : TermAt E g (provesStep r l I O S P))
    (t : TermAt E z I) (s : TermAt E f (incoming r I O S z)) :
    EqAt E
      (provide r l I O (atFamily r I O S) P (byInduction r l I O S P g)
        z (familyNode r I O S z f))
      (call (required r l I O S P z f) (conclude r l I O S P z f)
        (serves r l I O S P g z f) (returned r l I O S P g z f))
      (conclude r l I O S P z f) := by
  have a := p.eliminate k
  refine ⟨p.get a t (p.intro p.signature t s),p.step k t s (p.map a p.signature t s),?_⟩
  rcases r with ⟨_|n,i,j⟩
  · have e := p.skip rfl
    subst I
    let m := (Fixed.tm p.algebraType k).retype p.task.algebra
      (fun y => (Alignment.cases p.task y).symm)
    intro Γ y h
    exact Alignment.PlainRule.reduce p.task Fixed.plainElim Fixed.complete m
      (Fixed.tm (p.input p.signature t) s) rfl h
  · let m := (Fixed.tm p.algebraType k).retype p.taskAt.algebra
      (fun y => (Alignment.alg p.taskAt y).symm)
    intro Γ y h
    exact Alignment.IndexedRule.reduce p.taskAt Fixed.indexedElim Fixed.allIndexed m
      (Fixed.tm p.ty t) (Fixed.tm (p.input p.signature t) s) rfl h

end Induction
end Annotated.Script

namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Builder
variable [WithIR]
namespace Motive

theorem simple (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.plain,i,j⟩ l I O T P))
    (R : Value p.unmarked.q.sig) (y₀ : Obj X)
    (t : Value (p.unmarked.q.input R))
    (a : Value (p.unmarked.written R t))
    (h : ((p.basicAction c).get R t).Path a) :
    EqAt E (history ⟨.plain,i,j⟩ l I O T v P g R.code y₀ t.code) a.code
      (IHAt ⟨.plain,i,j⟩ l I O T v P R.code y₀ t.code) := by
  rw [←p.plainGet c R y₀ t,←p.basic R y₀ t]
  exact Fixed.same (Value.Path.cast h (p.unmarked.agree R t))

theorem complex (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.indexed k,i,j⟩ l I O T P))
    (R : Value p.labelled.q.sig) (y₀ : Value p.labelled.q.p.I)
    (t : Value (p.labelled.q.input R y₀))
    (a : Value (p.labelled.written R y₀ t))
    (h : ((p.fullAction c).get R y₀ t).Path a) :
    EqAt E (history ⟨.indexed k,i,j⟩ l I O T v P g R.code y₀.code t.code) a.code
      (IHAt ⟨.indexed k,i,j⟩ l I O T v P R.code y₀.code t.code) := by
  rw [←p.labelGet c R y₀ t,←p.shown R y₀ t]
  exact Fixed.same (Value.Path.cast h (p.labelled.agree R y₀ t))

end Motive
end Annotated.Script

/-! Judgmental equations for sending a section to its hypotheses. -/
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Builder
set_option maxHeartbeats 500000
namespace Motive
variable [WithIR] (p : Motive E r I O T v P l)
    (c : TermAt E g (sections r l I O T P)) (q : TermAt E z I)
include p c q

theorem mapEnd (s : TermAt E y I) (o : TermAt E w (ix r I r.j O y))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (w x)) z)) :
    EqAt E (history r l I O T v P g (fun x => (spec r I O x).stop (y x) (w x)) z f)
      (fun _ => star (r.ih l))
      (IHAt r l I O T v P (fun x => (spec r I O x).stop (y x) (w x)) z f) := by
  let b := p.payload (p.stop s o) q
  let R := Fixed.tm p.sig (p.stop s o)
  rcases r with ⟨_|k,i,j⟩
  · exact p.simple c R z (Fixed.tm b t) _ ((p.basicAction c).mapEnd
      (Fixed.tm (p.output s) o) (Fixed.tm b t))
  · exact p.complex c R (Fixed.tm p.ty q) (Fixed.tm b t) _ ((p.fullAction c).mapEnd
      (Fixed.tm p.ty s) (Fixed.tm (p.output s) o) (Fixed.tm p.ty q) (Fixed.tm b t))

theorem mapArg (h : Form E a r.i) (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    EqAt E (history r l I O T v P g (fun x => (spec r I O x).arg (a x) (S x)) z f)
      (history r l I O T v P g (fun x => val (a x) (sigTy r I O x) (S x)
        (firstOf r I O T v a S z f x)) z (restOf r I O T v a S z f))
      (IHAt r l I O T v P (fun x => (spec r I O x).arg (a x) (S x)) z f) := by
  let b := p.payload (p.arg h s) q
  let R := Fixed.tm p.sig (p.arg h s)
  let L := Fixed.tm (funSpace h p.sig) s
  rcases r with ⟨_|k,i,j⟩
  · refine changedRight (p.simple c R z (Fixed.tm b t) _
      ((p.basicAction c).mapArg (Fixed.ty h) L (Fixed.tm b t))) ?_
    unfold Plain.Action.passArg
    exact p.plainGet c _ z _
  · refine changedRight (p.complex c R (Fixed.tm p.ty q) (Fixed.tm b t) _
      ((p.fullAction c).mapArg (Fixed.ty h) L (Fixed.tm p.ty q) (Fixed.tm b t))) ?_
    unfold Indexed.Action.passArg
    exact p.labelGet c _ _ _

end Motive
end Annotated.Script

namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Builder

def furtherMap (r : IIR.Levels) (l : Nat) (I O T v P g a u S z f : Obj X) : Obj X :=
  let k := children r I O T v a u S z f
  let y := remains r I O T v a u S z f
  history r l I O T v P g (fun x => val (branchOut r I O a u x) (sigTy r I O x) (S x)
    (decoded r I O T v a u k x)) z y

def share (l : Nat) (A B f t : Obj X) : Obj X :=
  fun x => (times l l (A x) (B x)).pair (f x) (t x)

omit [Book] in
theorem pairShare {h : Requirement} {D : Stage h X} (A B : TypeAt D l)
    (u : Includes h Pairs) (x : Value A) (y : Value B) :
    (Indexed.together A B u x y).code = share l A.code B.code x.code y.code :=
  funext fun w => Indexed.pairLabel A B u x y w

omit [Book] in
theorem shareChanged {A B x y C D m n : Obj X}
    (e : A = C) (f : B = D) (t : x = m) (s : y = n) :
    share l A B x y = share l C D m n := by rw [e,f,t,s]

namespace Motive
variable [WithIR]
set_option maxHeartbeats 900000

theorem labelCurrent (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (R : Value p.labelled.q.sig) (y₀ : Value p.labelled.q.p.I)
    (t : Value (p.labelled.q.input R y₀)) :
    (p.labelled.written R y₀ t).code =
      IHAt ⟨.indexed k,i,j⟩ l I O T v P R.code y₀.code t.code := by
  rw [← p.shown R y₀ t]
  exact (funext (p.labelled.hypWords R y₀ t)).symm

theorem plainCurrent (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (R : Value p.unmarked.q.sig) (y₀ : Obj X) (t : Value (p.unmarked.q.input R)) :
    (p.unmarked.written R t).code =
      IHAt ⟨.plain,i,j⟩ l I O T v P R.code y₀ t.code := by
  rw [← p.basic R y₀ t]
  exact (funext (p.unmarked.hypWords R t)).symm

theorem mapRec (p : Motive E r I O T v P l)
    (c : TermAt E g (sections r l I O T P)) (q : TermAt E z I)
    (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    let k := children r I O T v a u S z f
    let B := premises r l I O T P a u k
    let D := furtherIH r l I O T v P a u S z f
    let e := fun x => (spec r I O x).recField (a x) (u x) (S x)
    EqAt E (history r l I O T v P g e z f)
      (share (r.ih l) B D (mapped r l I O T P g a u k)
        (furtherMap r l I O T v P g a u S z f))
      (IHAt r l I O T v P e z f) := by
  let b := p.payload (p.recField h m s) q
  let R := Fixed.tm p.sig (p.recField h m s)
  let L := Fixed.tm (funSpace (p.results h m) p.sig) s
  rcases r with ⟨_|k,i,j⟩
  · refine changedRight (p.simple c R z (Fixed.tm b t) _
      ((p.basicAction c).mapRec (Fixed.ty h) L (Fixed.tm b t))) ?_
    let D := p.unmarked.q
    let A := Fixed.ty h
    let v₀ := Fixed.tm b t
    let k₀ := D.letter A L v₀
    let w₀ := D.rest A L v₀
    let u₀ := (D.p.outputs A).call D.sig L (D.values A k₀)
    let g₀ := (p.basicAction c).get u₀ w₀
    refine (pairShare (p.unmarked.branchIH A k₀) (p.unmarked.written u₀ w₀)
      D.pairing (p.unmarked.mapped (p.basicAction c).g A k₀) g₀).trans ?_
    refine shareChanged ?_ ?_ ?_ ?_
    · exact p.plainBranch A u k₀
    · exact p.plainCurrent u₀ z w₀
    · exact p.plainMapped c A u k₀
    · exact p.plainGet c u₀ z w₀
  · refine changedRight (p.complex c R (Fixed.tm p.ty q) (Fixed.tm b t) _
      ((p.fullAction c).mapRec (Fixed.ty h) (Fixed.tm (funSpace h p.ty) m)
        L (Fixed.tm p.ty q) (Fixed.tm b t))) ?_
    let D := p.labelled.q
    let A := Fixed.ty h
    let v₀ := Fixed.tm b t
    let i₀ := Fixed.tm (funSpace h p.ty) m
    let z₀ := Fixed.tm p.ty q
    let k₀ := D.letter A i₀ L z₀ v₀
    let w₀ := D.rest A i₀ L z₀ v₀
    let u₀ := (D.p.outputs A i₀).call D.sig L (D.values A i₀ k₀)
    let g₀ := (p.fullAction c).get u₀ z₀ w₀
    let r' : IIR.Levels := ⟨.indexed k,i,j⟩
    have sk : k₀.code = children r' I O T v a u S z f := funext (D.inkLetter A i₀ L z₀ v₀)
    have sw : w₀.code = remains r' I O T v a u S z f := funext (D.inkRest A i₀ L z₀ v₀)
    have su : u₀.code = fun x => val (branchOut r' I O a u x) (sigTy r' I O x) (S x)
        (decoded r' I O T v a u (children r' I O T v a u S z f) x) := by
      rw [←sk]
      rfl
    refine (pairShare (p.labelled.branchIH A i₀ k₀) (p.labelled.written u₀ z₀ w₀)
      D.pairing (p.labelled.mapped (p.fullAction c).g A i₀ k₀) g₀).trans ?_
    refine shareChanged ?_ ?_ ?_ ?_
    · refine (p.labelBranch A i₀ k₀).trans ?_
      rw [sk]
      rfl
    · refine (p.labelCurrent u₀ z₀ w₀).trans ?_
      rw [su,sw]
      rfl
    · refine (p.labelMapped c A i₀ k₀).trans ?_
      rw [sk]
      rfl
    · refine (p.labelGet c u₀ z₀ w₀).trans ?_
      rw [su,sw]
      rfl

end Motive
end Annotated.Script

/-! The fold of an ordinary inductive family computes W hypotheses.
Both argument changes use joint dependent substitution. -/
namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j l : Nat}
variable {W D S R A B P x y u v a b f g z t k : Obj X}
namespace ObjectTrees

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
end ObjectTrees
end Annotated.Mahlo

/-! Through the leading ordinary field, keeping all type annotations. -/
namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j l : Nat}
variable {W D S R A B P x y u v a b f g z t k : Obj X}
namespace ObjectTrees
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
end ObjectTrees
end Annotated.Mahlo

/-! At the recursive field the hypothesis is a dependent pair. The
first projection of the mapped pair is definitionally the child map. -/
namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j l : Nat}
variable {W D S R A B P x y u v a b f g z t k : Obj X}
namespace ObjectTrees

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

end ObjectTrees
end Annotated.Mahlo

/-! Reindex through the constructor's recursive argument. -/
namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j l : Nat}
variable {W D S R A B P x y u v a b f g z t k : Obj X}
namespace ObjectTrees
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
end ObjectTrees
end Annotated.Mahlo

/-! The step method is first written against a packed shape position. -/
namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j l : Nat}
variable {W D S R A B P x y u v a b f g z t k : Obj X}
namespace ObjectTrees
variable [WithConstructors]

def evalAt (i l : Nat) (A B P g x : Obj X) :=
  gatherIH i l (treeOf i A B) (decoding i A B) P g (roots i A B) x

namespace Study
variable (c₀ : Study E i l A B P)
include c₀
local notation "Tree" => treeOf i A B
local notation "Aux" => decoding i A B
theorem fold : Induction E (stub i).r (hold (unit 0)) (hold (unit 0))
    (roots i A B) P l :=
  (plain E i).byMotive c₀.fixed c₀.motive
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
end ObjectTrees
end Annotated.Mahlo

/-! W elimination and its judgmental computation, with arbitrary
levels for the motive and arbitrary parameters in the ambient context. -/
namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j l : Nat}
variable {W D S R A B P x y u v a b f g z t k : Obj X}
namespace ObjectTrees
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
end ObjectTrees
end Annotated.Mahlo

/-! W adds no declaration or equation to the displayed table. -/
namespace Annotated

theorem checkedW [Book] [WithComputation] : WithW where
  toWithConstructors := inferInstance
  expand h := h.elim
  redex h := h.compute

namespace Model

/-- Supplied explicitly, to avoid adding a second implicit path to
the declarations used during the independent lower-bound assembly. -/
theorem trees : @WithW book := by
  letI : Book := book
  exact checkedW

end Model
end Annotated
