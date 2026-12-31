module

public import IIR.MahloStep.Successors

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000
set_option maxHeartbeats 570000
namespace Annotated.Layered.Nova
open Annotated.Layered.Tall hiding blast blastAt
variable [Vacuum]
open Annotated.Write hiding U
open Annotated.Layered.Script

section
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {w : Y → X}
  {i j l k : Nat} {A B C n m r h ξ η x y z e v u t a b c s f g d o : Obj X}
open Annotated.Counting

namespace Run
variable {S : X → Spec j} {P : Pointed X} {R : Action X}
variable (p : Run E S l P R)
include p
variable [Raised j] [Fits j] [WithVacuum] [Fits l]

theorem callAt (g : Slice E S d e f) (u₀ : TermAt E b (channel S d e)) :
    EqAt E (applyStrand S l P d e f (calls S l P R d e f) b)
      (value S l P R (walk S d e f b)) (task S P (walk S d e f b)) :=
  (p.algebra.rayRed g.range g.cont u₀).conv (p.aim.disclose (g.visit u₀))

theorem receiveEq (g : Slice E S d e f) (u₀ : TermAt E b (channel S d e))
    (v₀ : TermAt E v (witness S (walk S d e f b))) :
    EqAt E (receive S l P d e f (calls S l P R d e f) b v)
      (execute S l P R (joined S (walk S d e f b) v))
      (expectation P (joined S (walk S d e f b) v)) :=
  let t := g.visit u₀
  (applyEq (p.aim.slab.ready t) (p.aim.scope t) (p.callAt g u₀) v₀ v₀.same).thenEq
    (p.executePack t v₀)

theorem executeAlong (u₀ : EqAt E x y (wide S)) :
    EqAt E (execute S l P R x) (execute S l P R y) (expectation P x) :=
  let q := p.aim.slab.wideAt
  sameBody q (p.aim.form q.drop q.var) ((p.pull q.drop).executeAt q.var)
    u₀.first u₀.second u₀

theorem reactEq (g : Slice E S d e f) (v₀ : TermAt E v (witness S (route S d e f)))
    (b₀ : TermAt E b (field S (heading S (planted S d e f v)))) :
    EqAt E (react S l P d e f (calls S l P R d e f) v b)
      (execute S l P R (child S (heading S (planted S d e f v)) (offspring S (planted S d e f v)) b))
      (expectation P (child S (heading S (planted S d e f v)) (offspring S (planted S d e f v)) b)) := by
  let a := p.issue g
  let q := a.pick v₀ b₀
  let k := q.select.conv g.armsEq
  let z := (a.joinChange q.select q.travelAt).thenEq (a.readPick v₀ b₀).rev
  exact ((p.receiveEq g k (q.travelAt.conv (p.aim.slab.witnessEq (g.nextEq k)))).thenEq
    (p.executeAlong z)).conv (p.aim.varies z)

end Run

section
def BelowActual (E : Base X) (S : X → Spec j) (P : Pointed X) (x : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃w : Y → X⦄ ⦃b : Obj Y⦄, Arrow F E w →
    TermAt F b (field (S ∘ w) (heading S x ∘ w)) →
    Mahlo.Able F (expectation (P ∘ w)
      (child (S ∘ w) (heading S x ∘ w) (offspring S x ∘ w) b))

def Advance (E : Base X) (S : X → Spec j) (P : Pointed X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃w : Y → X⦄ ⦃d e f v : Obj Y⦄,
    Arrow F E w → Slice F (S ∘ w) d e f →
    TermAt F v (witness (S ∘ w) (route (S ∘ w) d e f)) →
    BelowActual F (S ∘ w) (P ∘ w) (planted (S ∘ w) d e f v) →
    Mahlo.Able F (expectation (P ∘ w) (planted (S ∘ w) d e f v))

namespace Aim
variable {S : X → Spec j} {P : Pointed X} {R : Action X}
variable (p : Aim E S l P)
include p

variable [Raised j] [Fits j] [WithVacuum] [Fits l]

theorem requirements (g : Slice E S d e f) : Form E (duties S l P d e f) (max j (max j l)) :=
  let b := g.range
  let k := p.pull b.drop
  makePi b (mapType k.slab.sig k.question ((g.pull b.drop).visit b.var))

theorem runOf (h₀ : Advance E S P) : ∃ R, Run E S l P R := by
  let a := univ E 0
  let b := (p.slab.pull a.drop).maps a.var
  let t := a.drop.comp b.drop
  let c := funSpace ((p.slab.pull t).out (a.var.pull b.drop) b.var)
    (p.slab.sig.wk t)
  let r := t.comp c.drop
  let q := p.pull r
  let g : Slice c.bind (S ∘ _) _ _ _ :=
    ⟨q.slab,a.var.pull (b.drop.comp c.drop),b.var.pull c.drop,c.var⟩
  let m := q.requirements g
  let k := p.pull (r.comp m.drop)
  let z := g.pull m.drop
  let y : Answer m.bind (S ∘ _) l (P ∘ _) _ _ _ _ := ⟨k,z,m.var⟩
  let o := k.slab.ready z.here
  let w := (r.comp m.drop).comp o.drop
  let h := y.pull o.drop
  have step := h₀ w h.slice o.var (by
    intro Y F α u ih v
    exact ⟨_,(h.pull ih).reactAt (o.var.pull ih) v⟩)
  obtain ⟨R,hr⟩ := step
  refine ⟨fun x d e f u v => R (((((x,d),e),f),u),v),p,?_⟩
  intro Y F i d e f h v u j₀ v₀
  let j₁ := insertOver u a j₀.slice.dim
  let j₂ := insertOver j₁ b j₀.slice.tag
  let j₃ := insertOver j₂ c j₀.slice.cont
  let j₄ := insertOver j₃ m j₀.value
  exact hr.pull (insertOver j₄ o v₀)

theorem established (h₀ : Advance E S P) (x₀ : TermAt E x (wide S)) :
    Mahlo.Able E (expectation P x) := by
  obtain ⟨_,q⟩ := p.runOf h₀
  exact ⟨_,q.executeAt x₀⟩
end Aim

end

end

section
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {L : Base Z} {w : Y → X}
  {i j l k : Nat} {A B C n m r h ξ η x y z e v u t a b c s f g d o : Obj X}
open Annotated.Counting
open Annotated.Layered.Mahlo.ObjectTrees (Handler applied)

section
namespace Spec
variable (p : Spec j)
def planted (d e f v : Term) := p.box.pair (p.parent.recField d e f) v
def invoke (l : Nat) (V d e f h v : Term) :=
  fn (p.field (p.heading (p.planted d e f v))) V (p.react l (fun _ => V) d e f h v)

def body (l : Nat) (V : Term) (H : Term → Term → Term → Term) (d e f h v : Term) :=
  let x := p.planted d e f v
  H (p.heading x) (p.offspring x) (p.invoke l V d e f h v)

def cycle (l : Nat) (V : Term) (H : Term → Term → Term → Term) :=
  fn p.box.ty V (p.execute l (fun _ => V) (p.body l V H))
def calculate (l : Nat) (V : Term) (H : Term → Term → Term → Term) (x : Term) :=
  val p.box.ty V (p.cycle l V H) x
def responses (l : Nat) (V : Term) (H : Term → Term → Term → Term) (a f : Term) :=
  fn (p.field a) V fun b => p.calculate l V H (p.call a f b)
end Spec

def constantPred (V : Obj X) : Pointed X := fun x _ => V x
def workOf (S : X → Spec j) (l : Nat) (V : Obj X) (H : Handler X) : Action X :=
  fun x => (S x).body l (V x) (H x)
def invoke (S : X → Spec j) (l : Nat) (V d e f h v : Obj X) :=
  fun x => (S x).invoke l (V x) (d x) (e x) (f x) (h x) (v x)
def cycle (S : X → Spec j) (l : Nat) (V : Obj X) (H : Handler X) :=
  fun x => (S x).cycle l (V x) (H x)
def calculate (S : X → Spec j) (l : Nat) (V : Obj X) (H : Handler X) (a : Obj X) :=
  fun x => (S x).calculate l (V x) (H x) (a x)
def responses (S : X → Spec j) (l : Nat) (V : Obj X) (H : Handler X) (a f : Obj X) :=
  fun x => (S x).responses l (V x) (H x) (a x) (f x)
def rhs (S : X → Spec j) (l : Nat) (V : Obj X) (H : Handler X) (a f : Obj X) :=
  applied H a f (responses S l V H a f)
def invokeType (S : X → Spec j) (V a : Obj X) := fun x => field S a x ⟶ V x

structure Operator (E : Base X) (S : X → Spec j) (l : Nat) (V : Obj X) (H : Handler X) : Prop where
  slab : TypedFamily E S
  cod : Form E V l
  step : ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃w : Y → X⦄ ⦃a f t : Obj Y⦄,
    Arrow F E w → Germ F (S ∘ w) a f → TermAt F t (invokeType (S ∘ w) (V ∘ w) a) →
    TermAt F (applied (H ∘ w) a f t) (V ∘ w)

namespace Operator
variable {S : X → Spec j} {V : Obj X} {H : Mahlo.ObjectTrees.Handler X} (p : Operator E S l V H)
include p

theorem pull (t : Arrow F E w) :
    Operator F (S ∘ w) l (V ∘ w) (H ∘ w) :=
  ⟨p.slab.pull t,p.cod.wk t,fun _ _ _ _ _ _ k => p.step (t.comp k)⟩

theorem aim : Aim E S l (constantPred V) :=
  ⟨p.slab,fun _ _ _ _ w _ => p.cod.wk w⟩

variable [Raised j] [Fits j] [WithVacuum] [Fits l]
omit [Fits l] in
theorem real (x₀ : TermAt E x (wide S)) :
    Germ E S (heading S x) (offspring S x) :=
  ⟨p.slab,p.slab.headingAt x₀,p.slab.offspringAt x₀⟩

theorem invokeAt (h₀ : Answer E S l (constantPred V) d e f h)
    (v₀ : TermAt E v (witness S (route S d e f))) :
    TermAt E (invoke S l V d e f h v) (invokeType S V (heading S (planted S d e f v))) :=
  let a := p.slab.fieldAt (h₀.has v₀)
  funLam a p.cod ((h₀.pull a.drop).reactAt (v₀.pull a.drop) a.var)

theorem run : Run E S l (constantPred V) (workOf S l V H) where
  aim := p.aim
  step := by
    intro Y F w d e f h v m q u
    let r := p.pull m
    exact p.step m (r.real (q.has u)) (r.invokeAt q u)

theorem runAt : TermAt E (cycle S l V H) (fun x => wide S x ⟶ V x) :=
  let a := p.slab.wideAt
  funLam a p.cod ((p.run.pull a.drop).executeAt a.var)
theorem calculated (x₀ : TermAt E x (wide S)) : TermAt E (calculate S l V H x) V :=
  use p.slab.wideAt p.cod p.runAt x₀
theorem unfoldAt (x₀ : TermAt E x (wide S)) :
    EqAt E (calculate S l V H x) (execute S l (constantPred V) (workOf S l V H) x) V :=
  let a := p.slab.wideAt
  beta a (p.cod.wk a.drop) ((p.run.pull a.drop).executeAt a.var) x₀
end Operator

end

namespace Operator
variable {S : X → Spec j} {V : Obj X} {H : Mahlo.ObjectTrees.Handler X} (p : Operator E S l V H)
include p
variable [Raised j] [Fits j] [WithVacuum] [Fits l]

theorem responsesAt (g₀ : Germ E S a f) :
    TermAt E (responses S l V H a f) (invokeType S V a) :=
  let b := g₀.shape
  funLam b p.cod ((p.pull b.drop).calculated ((g₀.pull b.drop).point b.var))

theorem rhsAt (g₀ : Germ E S a f) :
    TermAt E (rhs S l V H a f) V :=
  p.step (idle E) g₀ (p.responsesAt g₀)

theorem rhsEq (g₀ : Germ E S a f) (g₁ : Germ E S b g)
    (a₀ : EqAt E a b (base S)) (f₀ : EqAt E f g (offspringType S a)) :
    EqAt E (rhs S l V H a f) (rhs S l V H b g) V := by
  let d := p.slab.top
  let q := p.pull d.drop
  let c := funSpace (q.slab.send d.var) q.slab.wideAt
  let s := d.drop.comp c.drop
  let k := p.pull s
  let l₀ := (Link.unit (idle E)).extend d g₀.label g₁.label a₀
  let m := l₀.extend c g₀.branches g₁.branches f₀
  exact m.terms k.cod (k.rhsAt ⟨k.slab,d.var.pull c.drop,c.var⟩)

omit [Fits l] [Raised j] [WithVacuum] in
theorem applyValue (g₀ : Germ E S a f) (t₀ : EqAt E t u (invokeType S V a)) :
    EqAt E (applied H a f t) (applied H a f u) V :=
  let d := funSpace g₀.shape p.cod
  sameBody d (p.cod.wk d.drop) (p.step d.drop (g₀.pull d.drop) d.var)
    t₀.first t₀.second t₀

theorem invokeEq (g₀ : Slice E S d e f)
    (v₀ : TermAt E v (witness S (route S d e f))) :
    let y := planted S d e f v
    let q := calls S l (constantPred V) (workOf S l V H) d e f
    EqAt E (invoke S l V d e f q v)
      (responses S l V H (heading S y) (offspring S y))
      (invokeType S V (heading S y)) := by
  let a := p.run.issue g₀
  let b := p.slab.fieldAt (a.has v₀)
  let x := p.pull b.drop
  let h := a.pull b.drop
  let u := v₀.pull b.drop
  let k := (p.run.pull b.drop).reactEq h.slice u b.var
  let m := x.unfoldAt ((x.real (h.has u)).point b.var)
  exact lamEq b (p.cod.wk b.drop) (k.thenEq m.rev)

theorem oneStep (g₀ : Slice E S d e f)
    (v₀ : TermAt E v (witness S (route S d e f))) :
    let x := planted S d e f v
    EqAt E (calculate S l V H x) (rhs S l V H (heading S x) (offspring S x)) V :=
  let a := p.run.issue g₀
  let x := a.has v₀
  let b := (p.unfoldAt x).thenEq (p.run.executePack g₀.here v₀).rev
  (b.thenEq (p.run.dispatch g₀ v₀)).thenEq (p.applyValue (p.real x) (p.invokeEq g₀ v₀))

theorem onFresh (g₀ : Germ E S a f) :
    EqAt E (calculate S l V H (create S a f)) (rhs S l V H a f) V := by
  let q := p.real g₀.createdAt
  let w := p.slab.brief g₀.headBeta
  let h := funEq w.first w p.slab.wideAt.same
  exact (p.oneStep g₀.germ.slice g₀.verified).thenEq
    (p.rhsEq q g₀ g₀.headBeta (g₀.lowerBeta.conv h.rev))

end Operator

section
def compareAt (S : X → Spec j) (l : Nat) (V : Obj X) (H : Handler X) : Pointed X :=
  fun q x =>
    let t := S q
    let y := t.create (t.heading x) (t.offspring x)
    ident l (V q) (t.calculate l (V q) (H q) y) (t.calculate l (V q) (H q) x)

namespace Operator
variable {S : X → Spec j} {V : Obj X} {H : Mahlo.ObjectTrees.Handler X} (p : Operator E S l V H)
include p

variable [Raised j] [Fits j] [WithVacuum] [Fits l]

theorem invariant : Aim E S l (compareAt S l V H) := by
  refine ⟨p.slab,?_⟩
  intro Y F w y r a₀
  let q := p.pull r
  exact idForm q.cod (q.calculated (q.real a₀).createdAt) (q.calculated a₀)

theorem reconstructed (v₀ : TermAt E x (wide S)) :
    Mahlo.Able E (expectation (compareAt S l V H) x) := by
  refine p.invariant.established ?_ v₀
  intro Y F w d e f v r h y _
  let t := p.pull r
  let k := t.slab.joinAt h.here y
  let q := (t.onFresh (t.real k)).thenEq (t.oneStep h y).rev
  exact ⟨_,(reflexive t.cod q.first).conv (pathLast t.cod q.first q)⟩
end Operator

end

namespace Upper
open Annotated.Layered.Mahlo.Canopy

instance topRecipes : Recipes where
  trees := fun j A B => (Spec.box (j := j) ⟨A,B⟩).ty
  build := fun j A B => Spec.create (j := j) ⟨A,B⟩
  read := fun j A B => Spec.heading (j := j) ⟨A,B⟩
  branches := fun j A B => Spec.offspring (j := j) ⟨A,B⟩
  run := fun j l A B => Spec.cycle (j := j) ⟨A,B⟩ l

variable {V : Obj X} {H : Handler X} {P : Pred X}

theorem operate (p : TypedFamily E (FamilyAt j A B)) (q : Form E V l) (h : Step E j A B V H) :
    Operator E (FamilyAt j A B) l V H := by
  refine ⟨p,q,?_⟩
  intro Y F w a f t r g v
  exact h r g.label g.branches v

variable [Raised j] [Fits j] [WithVacuum]
theorem induction [Fits l] (s₀ : TypedFamily E (FamilyAt j A B))
    (h₀ : Valid E j l A B P) (t : TermAt E x (treeOf j A B))
    (step : Progressive E j A B P) : Mahlo.Able E (atTree P x) := by
  let y : Aim E (FamilyAt j A B) l P := ⟨s₀,fun _ _ _ _ r h => h₀ r h⟩
  refine y.established ?_ t
  intro Y F w d e f v r s h u
  exact step r (s.slab.joinAt s.here h) u

theorem realize (hp : FamilyOf E j A B) : Realization E j A B := by
  let t : TypedFamily E (FamilyAt j A B) := ⟨hp.base,hp.fibers⟩
  refine ⟨t.wideAt,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b u w
    exact Germ.createdAt ⟨t,u,w⟩
  · intro x q
    exact t.headingAt q
  · intro x q
    exact t.offspringAt q
  · intro a b u w
    exact Germ.headBeta ⟨t,u,w⟩
  · intro a b u w
    exact Germ.lowerBeta ⟨t,u,w⟩
  · intro l _ V H q h
    exact (operate t q h).runAt
  · intro l _ V H a b q h u w
    exact (operate t q h).onFresh ⟨t,u,w⟩
  · intro l _ V H x q h y
    exact (operate t q h).reconstructed y
  · intro l _ P x h u k
    exact induction t h u k

instance topTrees : WithTrees :=
  ⟨fun p => realize p⟩

end Upper

end

end Annotated.Layered.Nova

end

namespace Annotated.Layered.Nova.Upper

section
open Annotated.Layered.Script

theorem available [Book] [Vacuum] [WithVacuum] : Mahlo.Canopy.WithTrees := inferInstance

theorem atTop [Book] [Vacuum] [WithVacuum] {i : Nat} [Deep i] {X : Type}
    {E : Base X} {A B : Obj X} (p : Mahlo.Canopy.FamilyOf E (i+1) A B) :
    Mahlo.Canopy.Realization E (i+1) A B :=
  available.realize p

end

section
/-! Choose one and the same syntax of trees and derive all laws for it.
  A downstream family of statements may retain these particular rules. -/
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)

theorem install {k b : Nat} {P : ∀ r, @WithTrees (ledger k b) r → Prop}
    (room : 0 < b ∨ 0 < k)
    (p : letI := ledger k b
         ∀ [_s : Vacuum] [_w : WithVacuum], P topRecipes available) :
    ∃ r t, P r t := by
  letI := ledger k b
  rcases room with fee | deep
  · letI : Charged 0 := ⟨fee⟩
    letI := Paid.syntaxPaid
    exact ⟨topRecipes,available,p⟩
  · letI : Deep 1 := ⟨show 1+2 ≤ k+2 by omega⟩
    letI := Free.syntaxFree
    exact ⟨topRecipes,available,p⟩

theorem works {k b : Nat} (room : 0 < b ∨ 0 < k) :
    ∃ r : Recipes, @WithTrees (ledger k b) r := by
  obtain ⟨r,t,_⟩ := install (P := fun _ _ => True) room (fun {_ _} => True.intro)
  exact ⟨r,t⟩

theorem atTwo : ∃ r : Recipes, @WithTrees (ledger 0 1) r :=
  works (Or.inl (Nat.succ_pos 0))

theorem atThree : ∃ r : Recipes, @WithTrees (ledger 1 0) r :=
  works (Or.inr (Nat.succ_pos 0))

end

end Annotated.Layered.Nova.Upper
