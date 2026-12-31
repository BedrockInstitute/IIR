module

public import IIR.LeastHeight.Continuation
public import IIR.LeastHeight.Criterion

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 4400
set_option maxHeartbeats 680000

section
/-! One list of all pairs of successive branch coordinates.
Admission ignores the two guards, as allowed by the original union axiom. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

variable [Recipes] [WithTrees]

def firstChild (i : Nat) (C T x : Obj X) : Family X :=
  child i (C ∘ Prod.fst) (T ∘ Prod.fst) (x ∘ Prod.fst) Prod.snd
def secondMark (i : Nat) (C T x : Obj X) : Family X :=
  dom i (C ∘ Prod.fst) (T ∘ Prod.fst) (firstChild i C T x)
def depth (i : Nat) (C T x : Obj X) : Obj X :=
  batch i C (dom i C T x) (secondMark i C T x)
def grand (i : Nat) (C T x : Obj X) : Script.Row X :=
  firstChild i (C ∘ Prod.fst) (T ∘ Prod.fst) (firstChild i C T x)
def flatMap (i : Nat) (C T x : Obj X) : Obj X :=
  heap i C (dom i C T x) (secondMark i C T x) (Tree i C T) (grand i C T x)
def flatten (i : Nat) (C T x : Obj X) (s : Ops X) : Obj X :=
  allLit i C T s (depth i C T x) (flatMap i C T x)

variable [WithComputation] [Low i] (h : Logic E i C T s M D)
include h

variable (p : TermAt E x (Tree i C T))
include p

theorem firstChildAt : TermAt (itemsAt h.syntaxAt.content h.syntaxAt.syntaxTy p).bind
    (firstChild i C T x) (Tree i C T ∘ Prod.fst) := by
  let q := itemsAt h.syntaxAt.content h.syntaxAt.syntaxTy p
  let b := h.syntaxAt.pull q.drop
  exact childAt b.content b.syntaxTy (p.pull q.drop) q.var

theorem secondMarkAt : TermAt (itemsAt h.syntaxAt.content h.syntaxAt.syntaxTy p).bind
    (secondMark i C T x) (Marks i (C ∘ Prod.fst)) := by
  let q := itemsAt h.syntaxAt.content h.syntaxAt.syntaxTy p
  let b := h.syntaxAt.pull q.drop
  exact domAt b.content b.syntaxTy (firstChildAt h p)

theorem grandAt : TermAt (sizesAt h.syntaxAt.content
    (domAt h.syntaxAt.content h.syntaxAt.syntaxTy p) (secondMarkAt h p)).bind
    (grand i C T x) (valueType (Tree i C T)) :=
  firstChildAt (h.pull (itemsAt h.syntaxAt.content h.syntaxAt.syntaxTy p).drop) (firstChildAt h p)

theorem depthAt : TermAt E (depth i C T x) (Marks i C) :=
  let u := h.syntaxAt
  batchAt u.content (domAt u.content u.syntaxTy p) (secondMarkAt h p)

theorem flatMapAt : TermAt E (flatMap i C T x) (line (Slots i C (depth i C T x)) (Tree i C T)) :=
  let u := h.syntaxAt
  heapAt u.content (domAt u.content u.syntaxTy p) (secondMarkAt h p)
    (treeAt u.content u.syntaxTy) (grandAt h p)

theorem flattenAt : TermAt E (flatten i C T x s) (Tree i C T) :=
  allLitAt h (depthAt h p) (flatMapAt h p)

theorem entry (w₀ : Here E M w)
    (a₀ : TermAt E a (items i C T x)) (b₀ : TermAt E b (items i C T (child i C T x a)))
    (y₀ : TermAt E y (Tree i C T))
    (e : Has E (similar i C T s D y (child i C T (child i C T x a) b)) w) :
    Has E (belongs i C T s D y (flatten i C T x s)) w := by
  let u := h.syntaxAt
  let k := domAt u.content u.syntaxTy p
  let q := secondMarkAt h p
  obtain ⟨z,l,e₁⟩ := indexAt u.content k q a₀ b₀
  let v := treeAt u.content u.syntaxTy
  let d := heapEq u.content k q v (grandAt h p) a₀ b₀ l e₁
  let r := use (slotsAt u.content (depthAt h p)) v (flatMapAt h p) l
  let t := (outputBeta u.content k q v (grandAt h p) a₀ b₀).second
  let b := v.drop
  let j := (similarAt (h.pull b) (y₀.pull b) v.var).typed.use (w₀.pull b)
  exact listed h (depthAt h p) (flatMapAt h p) w₀ y₀ l ((d.rev v r t).lift v t r j e)

end Annotated.Layered.Ground.Width.SameLevel

/-! Normalize the name before invoking later membership tests. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

variable [Recipes]
omit [Book] in
theorem depthPull (i : Nat) (C T x : Obj X) (m : Y → X) :
    depth i C T x ∘ m = depth i (C ∘ m) (T ∘ m) (x ∘ m) := rfl

omit [Book] in
theorem flatPull (i : Nat) (C T x : Obj X) (m : Y → X) :
    flatMap i C T x ∘ m = flatMap i (C ∘ m) (T ∘ m) (x ∘ m) := rfl

omit [Book] in
theorem flattenPull (i : Nat) (C T x : Obj X) (s : Ops X) (m : Y → X) :
    flatten i C T x s ∘ m = flatten i (C ∘ m) (T ∘ m) (x ∘ m) (s.to m) := by
  change allLit i (C ∘ m) (T ∘ m) (s.to m) (depth i C T x ∘ m) (flatMap i C T x ∘ m) = _
  rw [depthPull,flatPull]; rfl

end Annotated.Layered.Ground.Width.SameLevel

/-! Twice open the membership witness, using the actual later positions.
An intermediate representative may differ from the child we obtain. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

variable [Recipes] [WithTrees]

variable [WithComputation] [Low i] (h : Logic E i C T s M D)
include h

theorem taken (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T))
    (w₀ : Here E M w) (a₀ : TermAt E a (items i C T x))
    (b₀ : TermAt E b (items i C T (child i C T x a)))
    (e : Has E (similar i C T s D y (child i C T (child i C T x a) b)) w)
    (eq : z = flatten i C T x s) :
    Has E (belongs i C T s D y z) w := by
  rw [eq]
  exact entry h p w₀ a₀ b₀ q e

theorem binding (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T))
    (u : TermAt E z (Tree i C T)) (w₀ : Here E M w)
    (e : Has E (belongs i C T s D y x) w)
    (g : Has E (belongs i C T s D z y) w)
    {b : Obj X} (eq : b = flatten i C T x s) :
    Has E (belongs i C T s D z b) w := by
  rw [eq]
  let d := belongsAt h u (flattenAt h p)
  refine useAt h q p w₀ d e ?_
  intro Y L m v a r v₀ path a₀ _ link
  let l := h.pull r
  let c := childAt l.syntaxAt.content l.syntaxAt.syntaxTy (p.pull r) a₀
  let k := (belongsAt h u q).move r (w₀.pull r) v₀ path (g.pull r)
  let j := changeSet l (u.pull r) (q.pull r) c v₀ link k
  refine useAt l (u.pull r) c v₀ (d.pull r) j ?_
  intro Z N n t b y t₀ _ b₀ _ step
  let f := r.comp y
  exact taken (h.pull f) (p.pull f) (u.pull f) t₀ (a₀.pull y) b₀ step
    (flattenPull i C T x s (m ∘ n))

end Annotated.Layered.Ground.Width.SameLevel

namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

def collapsed (w : Point) (x : w.D) : w.D := ⟨_,flattenAt w.view x.property⟩

theorem contained (x : w.D) (f : Step w v) (y z : v.D)
    (p : inside v y (send f x)) (q : inside v z y) :
    inside v z (send f (collapsed w x)) := by
  refine single f (fun v f => ∀ y z : v.D, inside v y (f x) → inside v z y →
    inside v z (f (collapsed w x))) ?_ y z p q
  intro Y L m t r u _ y z p q
  exact binding (w.view.pull r) (x.property.pull r) y.property z.property u p q (flattenPull w.i w.C w.T x.val w.s m)

theorem unions (w : Point) : StableTest.Rise.Unions localDiagram w := by
  intro v _ x
  refine ⟨collapsed v x,?_⟩
  intro t g y e u f z p
  exact contained x (.comp g f) (send f y) z (persist f e) p

theorem unionAx (w : Point) : StableTest.Present localDiagram w SetLogic.unionAx :=
  (unions w).fulfills

theorem ext (w : Point) : StableTest.Present localDiagram w SetLogic.ext := (extended w).fulfills

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! Supply all non-collection jobs at once. Infinity is inherited
through Passage.finish from the recorded old domain. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open SetLogic (F)
open StableTest (Sheet Marks)
open StableTest.Rise (Jobs Payments)
variable {L : Sheet SetLogic.KP}

def Bills (w : Point) (L : Sheet SetLogic.KP) :=
  ∀ {n} (A : F (n+2)), SetLogic.Matrix A → StableTest.Marks L (SetLogic.close (SetLogic.collect A)) →
    Payments localDiagram w A

theorem jobs (b : Bits w) (h : Bills w L) : Jobs (scene w) L where
  pair := b.pairs
  union := unions w
  found := fun A _ _ => branches w A
  sub := fun _ p _ => filter w p
  pay := h

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

end

section
/-! Put the answers of a dependent family into one name. The combined
name itself has constant light, so no admissibility need be predicted. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

variable [Recipes] [WithTrees]

open Annotated.Layered.Script.Arithmetic (rebase)
variable {F : Family X} {R : Script.Row X}

def load (i : Nat) (C T I : Obj X) (s : Ops X) (F : Family X) (R : Script.Row X) :=
  allLit i C T s (batch i C I F) (heap i C I F (Tree i C T) R)

def relocate (R : Script.Row X) (m : Y → X) : Script.Row Y :=
  fun r => R ((m r.1.1,r.1.2),r.2)

omit [Book] in
theorem loadShift (i : Nat) (C T I : Obj X) (s : Ops X) (F : Family X) (R : Script.Row X)
    (m : Y → X) :
    load i C T I s F R ∘ m = load i (C ∘ m) (T ∘ m) (I ∘ m) (s.to m)
      (rebase F m) (relocate R m) := rfl

variable [WithComputation] [Low i] (h : Logic E i C T s M D)
include h

variable (j : TermAt E I (Marks i C))
    (p : TermAt (slotsAt h.syntaxAt.content j).bind F (Marks i (C ∘ Prod.fst)))
    (q : TermAt (sizesAt h.syntaxAt.content j p).bind R (valueType (Tree i C T)))
include j p q

theorem loadAt : TermAt E (load i C T I s F R) (Tree i C T) :=
  let c := h.syntaxAt.content
  allLitAt h (batchAt c j p) (heapAt c j p (treeAt c h.syntaxAt.syntaxTy) q)

theorem loadHit (w₀ : Here E M w)
    (a₀ : TermAt E a (Slots i C I)) (b₀ : TermAt E b (fill (sizes i C F) a))
    {y : Obj X} (e : y = load i C T I s F R) :
    Has E (belongs i C T s D (Script.useAt R a b) y) w := by
  rw [e]
  let c := h.syntaxAt.content
  let u := treeAt c h.syntaxAt.syntaxTy
  obtain ⟨z,l,e₁⟩ := indexAt c j p a₀ b₀
  let d := heapEq c j p u q a₀ b₀ l e₁
  let r := use (slotsAt c (batchAt c j p)) u (heapAt c j p u q) l
  let t := (outputBeta c j p u q a₀ b₀).second
  let b := u.drop
  let s := (similarAt (h.pull b) (t.pull b) u.var).typed.use (w₀.pull b)
  exact listed h (batchAt c j p) (heapAt c j p u q) w₀ t l
    ((d.rev u r t).lift u t r s (reflexive h t w₀))

theorem carry (r : Arrow L E m) {a b t : Obj Y} (u : Here L (M.to m) t)
    (a₀ : TermAt L a (Slots i C I ∘ m))
    (b₀ : TermAt L b (fill (sizes i (C ∘ m) (rebase F m)) a)) :
    Has L (belongs i (C ∘ m) (T ∘ m) (s.to m) (D ∘ m)
      (Script.useAt (relocate R m) a b) (load i C T I s F R ∘ m)) t := by
  let c := h.syntaxAt.content
  let w := slotsAt c j
  let l := sizesAt c j p
  exact loadHit (h.pull r) (j.pull r) (takeRow c j p r)
    (q.pull ((r.pair w).pair l)) u a₀ b₀ (loadShift i C T I s F R m)

end Annotated.Layered.Ground.Width.SameLevel

/-! Return to the root before the free branch was appended.
Every actual candidate over that branch lies in this one root name. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

def dispatched (w : Point) (I f : Family w.X) : Script.Row w.X :=
  let A := Slots w.i (w.C ∘ Prod.fst) I
  call (A ∘ Prod.fst) (valueType w.names) (f ∘ Prod.fst) Prod.snd

structure Covers (w : Point) (x : w.D) (I f : Family w.X) (b : w.D) : Prop where
  carries : ∀ {Y : Type} {L : Base Y} {m : Y → (fresh w x).X} {t a : Obj Y}
      (_r : Arrow L (fresh w x).base m)
      (_u : Here L ((fresh w x).room.to m) t),
      TermAt L a (Slots w.i (fresh w x).C I ∘ m) →
      Has L (belongs w.i ((fresh w x).C ∘ m) ((fresh w x).T ∘ m) ((fresh w x).s.to m)
        ((fresh w x).deck ∘ m)
        (call (Slots w.i (fresh w x).C I ∘ m) ((fresh w x).names ∘ m) (f ∘ m) a)
        ((send (line w x) b).val ∘ m)) t

theorem gatherMenu (w : Point) (x : w.D) {I f : Obj (fresh w x).X}
    (p : TermAt (fresh w x).base I (Marks w.i (fresh w x).C))
    (l : TermAt (fresh w x).base f (Rules w.i (fresh w x).C (fresh w x).names I)) :
    ∃ b : w.D, Covers w x I f b := by
  let u := fresh w x
  let c := w.view.syntaxAt.content
  let d := w.view.syntaxAt.syntaxTy
  let j := domAt c d x.property
  let h := slotsAt c j
  let k := sizesAt c j p
  have q : TermAt k.bind (dispatched w I f) (valueType w.names) :=
    use (k.wk k.drop) ((tree u).wk k.drop) (l.pull k.drop) k.var
  refine ⟨⟨_,loadAt w.view j p q⟩,⟨?_⟩⟩
  intro Y L m t a r u₀ a₀
  exact carry w.view j p q (h.drop.comp r) u₀ (h.var.pull r) a₀

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! Covers holds by actual membership. In the test against this name
we use just the coordinates supplied by the returned list. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open SetLogic (F)
open StableTest.Rise (Reply Ask Menu)
variable {A : F (k+2)}

def Closing (u : Point) (A : F (k+2)) (ρ : u.args k) (x b : u.D)
    (v : Point) (h : u.D → v.D) :=
    (∀ ⦃z : Point⦄ (g : Step v z) (y : z.D), inside z y (send g (h b)) →
      Reply (M:=frame) (w:=z) (k:=k) localDiagram A (move g (fun i => h (ρ i)))
        (send g (h x)) y → z.endAt) → v.endAt

abbrev Answer (w : Point) (x : w.D) (R : Family (fresh w x).X) (I f : Obj (fresh w x).X) :=
  let u := fresh w x
  Roster.Wins u.base u.i u.C u.T u.room u.deck u.term (trigger w x) R I f

theorem closeAt (w : Point) (x b : w.D) (ρ : w.args k)
    {R : Family (fresh w x).X} {I f : Obj (fresh w x).X}
    (p : Payload (fresh w x) A (move (line w x) ρ) (item w x) R)
    (d : TermAt (fresh w x).base I (Marks w.i (fresh w x).C))
    (l : TermAt (fresh w x).base f (Rules w.i (fresh w x).C (fresh w x).names I))
    (e : Answer w x R I f) (h : Covers w x I f b)
    {v : Point} (g : Step (fresh w x) v) (r₀ : active w x g) :
    Closing (fresh w x) A (move (line w x) ρ) (item w x) (send (line w x) b) v (send g) := by
  let u := fresh w x
  refine r₀ (Closing u A (move (line w x) ρ) (item w x) (send (line w x) b)) ?_
  intro Y L m t r q path sig bar
  refine e r q path sig ?_
  intro Z N n s a j v₀ step a₀ z
  let k := r.comp j
  let loc := slotsAt u.view.syntaxAt.content d
  let y₀ := use (loc.wk k) ((tree u).wk k) (l.pull k) a₀
  let y : (u.after k v₀).D := ⟨_,y₀⟩
  let b₁ := h.carries k v₀ a₀
  let q₁ := (p.reads k v₀ y).mp z
  exact bar (.along (u.after r q) j v₀ step) y b₁ q₁

def received (w : Point) (x b : w.D) (ρ : w.args k)
    {R : Family (fresh w x).X} {I f : Obj (fresh w x).X}
    (p : Payload (fresh w x) A (move (line w x) ρ) (item w x) R)
    (d : TermAt (fresh w x).base I (Marks w.i (fresh w x).C))
    (l : TermAt (fresh w x).base f (Rules w.i (fresh w x).C (fresh w x).names I))
    (e : Answer w x R I f) (h : Covers w x I f b) : Menu (k:=k) (slot w x) A ρ where
  bound := b
  covers := fun ⦃v⦄ g y => inside v y (send g (send (line w x) b))
  test := fun ⦃_⦄ g r => closeAt w x b ρ p d l e h g r
  contains := fun ⦃_⦄ _ _ t => t

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! One real challenge at an open child suffices. Contests need only
hold at the inputs actually reached after this child is opened. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open SetLogic (F)
open StableTest.Rise (Reply Ask Menu)
variable {A : F (k+2)}
open StableTest.Rise (Payments Jobs)

theorem paidAt (w : Point) (x : w.D) (p : SetLogic.Matrix A) (ρ : w.args k)
    (h : Contests (fresh w x)) :
    ∃ a : Ask (k:=k) (slot w x) A ρ,
      frame.stop a.challenged → Nonempty (Menu (k:=k) (slot w x) A ρ) := by
  obtain ⟨R,l⟩ := payload (fresh w x) p (move (line w x) ρ) (item w x)
  obtain ⟨t,c⟩ := h (triggerAt w x) l.code
  refine ⟨askAt w x ρ l c,?_⟩
  intro st
  obtain ⟨I,f,d,r,u⟩ := c.collect st
  obtain ⟨b,j⟩ := gatherMenu w x d r
  exact ⟨received w x b ρ l d r u j⟩

def StopsHere (w : Point) : Prop :=
  ∀ ⦃v : Point⦄, Step w v → ∀ x : v.D, Contests (fresh v x)

theorem payments (p : SetLogic.Matrix A) (h : StopsHere w) : Payments localDiagram w A := by
  intro v g x ρ
  exact ⟨slot v x,paidAt v x p ρ (h g x)⟩

theorem collect (p : SetLogic.Matrix A) (h : StopsHere w) :
    StableTest.Present localDiagram w (SetLogic.close (SetLogic.collect A)) :=
  StableTest.Rise.collected p (extended w) (payments p h)

theorem assigned (L : StableTest.Sheet SetLogic.KP) (b : Bits w) (h : StopsHere w) :
    Jobs (scene w) L :=
  jobs b (fun _ p _ => payments p h)

theorem upcoming (w : Point)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t → Contests (w.after r u)) :
    StopsHere w := by
  intro v g
  refine single g (fun v _ => ∀ x : v.D, Contests (fresh v x)) ?_
  intro Y L m t r u e x
  let f := (indicesAt (w.after r u) x).drop
  intro a P a₀ p₀
  exact p (r.comp f) (u.pull f) (e.pull f) a₀ p₀

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

end

end

section
set_option maxRecDepth 3800
set_option maxHeartbeats 680000
namespace Annotated.Layered.Ground.Width.SameLevel.Roster
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

section
/-! Apply the bounded collection proof at an actual successor to the world of lists. -/
open NextDomain
variable (h : Logic E i C T s₁ M D)
  (t₀ : Equipped E i C T)
  (x₀ : TermAt E x (Tree i C T))
  (v₀ : TermAt E v (Seat i C T M))
include h t₀ x₀ v₀

def sceneAt : NextDomain.Point where
  X := X
  base := E
  i := i
  bound := inferInstance
  C := C
  T := T
  s := s₁
  room := station i C T M D
  deck := roll i C T M D
  view := logic h t₀
  term := v
  here := v₀
  seed := ⟨x,x₀⟩

theorem bits : Bits (sceneAt h t₀ x₀ v₀) := by
  obtain ⟨I,P,Q,_,_,u,p⟩ := t₀.parts
  exact ⟨I,u,P,Q,p⟩

theorem anticipated : StopsHere (sceneAt h t₀ x₀ v₀) := by
  refine upcoming _ ?_
  intro Y L m t r u l a P a₀ p₀
  let j := h.pull r
  let e := t₀.pull r
  let k := challenge j e a₀ p₀ u
  change ∃ b, Challenge L i (C ∘ m) (T ∘ m) ((station i C T M D).to m)
    (roll i C T M D ∘ m) t a P b
  erw [gridPull,stationPull]
  exact k

end

section
/-! Collection in the original syntax at the same level and the final condition for
recursion along the tail. -/
open NextDomain
variable (h : Logic E i C T s₁ M D)
  (t₀ : Equipped E i C T)
  (x₀ : TermAt E x (Tree i C T))
  (w₀ : Here E M w)
include h t₀ x₀ w₀

def point := sceneAt h t₀ x₀ (startAt h w₀)

theorem ends : (point h t₀ x₀ w₀).endAt ↔ Halt E M w :=
  reflects h t₀ w₀

theorem collects {A : SetLogic.F (k+2)} (p : SetLogic.Matrix A) :
    StableTest.Present NextDomain.localDiagram (point h t₀ x₀ w₀) (SetLogic.close (SetLogic.collect A)) :=
  NextDomain.collect p (anticipated h t₀ x₀ (startAt h w₀))

theorem funded (B : StableTest.Sheet SetLogic.KP) :
    StableTest.Rise.Jobs (scene (point h t₀ x₀ w₀)) B :=
  assigned B (bits h t₀ x₀ (startAt h w₀)) (anticipated h t₀ x₀ (startAt h w₀))

theorem withInfinity (B : StableTest.Sheet SetLogic.KP)
    (u : StableTest.Present NextDomain.localDiagram (point h t₀ x₀ w₀) SetLogic.infAx) :
    StableTest.Rise.Supply (scene (point h t₀ x₀ w₀)) B :=
  (funded h t₀ x₀ w₀ B).make (extended _) u

end

/-! Given any cover of Bool, use the empty list to construct a starting name with no
children. Later rounds retain the earlier names and a point of the base. -/
namespace Equipped
open Width.Rise (core coreAt toBit)

omit [WithTrees] in
theorem ofCore (a₀ : Form E A i) (b₀ : Form E B i) (p : TermAt E x A) (q : TermAt E y B)
    (s₀ : Able E (Tree i (core i A B) T)) :
    Equipped E i (core i A B) T :=
  let c₀ := coreAt a₀ b₀
  ⟨s₀,_,_,_,c₀,bit E,alwaysAt c₀,(extract c₀).chain (toBit a₀ b₀ p q)⟩

theorem empty (c₀ : Form E C i) (t₀ : Form E T i) : Able E (Tree i C T) := by
  let n := neverAt c₀
  let h := slotsAt c₀ n
  let v := refuteAt (c₀.wk h.drop) h.var
  let g := funLam h t₀ (Ground.voidAt (t₀.wk h.drop) v)
  let w := treeAt c₀ t₀
  let r := funLam h w (Ground.voidAt (w.wk h.drop) v)
  exact ⟨_,issueAt c₀ t₀ n g r⟩

theorem first (c₀ : Form E C i) (t₀ : Form E T i) (p : CanPair E i C) :
    Equipped E i C T :=
  ⟨empty c₀ t₀,p⟩

theorem viaCore (a₀ : Form E A i) (b₀ : Form E B i) (t₀ : Form E T i)
    (p : TermAt E x A) (q : TermAt E y B) : Equipped E i (core i A B) T :=
  ofCore a₀ b₀ p q (empty (coreAt a₀ b₀) t₀)

omit [Recipes]
  [WithTrees] in
theorem inhabit (b₁ : Form E B i) (p : CanPair E i B) : Able E (Bin B) := by
  obtain ⟨I,_,_,_,_,i₀,l⟩ := p
  let x₀ := l.give (GeneralIIR.Tight.Section.Arrow.refl _) (trueBit E)
  exact ⟨_,rootAt b₁ i₀ x₀⟩

theorem again (b₁ : Form E B i) (f₁ : Form E F i) (t₁ : Form E T i)
    (x₀ : TermAt E x (Tree i B F)) (p : CanPair E i B) : Equipped E i (Next.carrier i B F) T := by
  obtain ⟨_,q⟩ := inhabit b₁ p
  exact viaCore (treeAt b₁ f₁) (bin b₁) t₁ x₀ q

theorem after (b₁ : Form E B i) (f₁ : Form E F i) (t₁ : Form E T i)
    (_f₀ : TermAt E f (line F T)) (x₀ : TermAt E x (Tree i B F))
    (p : CanPair E i B) (_b₀ : TermAt E b T) : Equipped E i (Next.carrier i B F) T :=
  again b₁ f₁ t₁ x₀ p

end Equipped

end Annotated.Layered.Ground.Width.SameLevel.Roster

end

section
/-! Use the actual syntax of the old domain and a single open name to enter the list
world, retaining the level and every old name. -/
set_option maxRecDepth 2600
set_option maxHeartbeats 560000
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open Annotated.Layered.StableTest (Class Scene)
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}
open StableTest.Rise (Current Jobs Passage Local)
open Annotated.Layered.Mahlo.VTree
open SetLogic (F Pure)
variable {A : F k} {L : List (F 0)} {p : Scene}

abbrev Ready (w : Point) := Roster.Equipped w.base w.i w.C w.T

def online (w : Point) (d : Ready w) : Point :=
  Roster.point w.view d w.seed.property w.here

def Station (i : Nat) : Class := fun p =>
  ∃ w : Point, w.i = i ∧ Ready w ∧ p = scene w

theorem onlineStops (d : Ready w) : (online w d).endAt ↔ w.endAt :=
  Roster.ends w.view d w.seed.property w.here

theorem onlineJobs (d : Ready w) (J : StableTest.Sheet SetLogic.KP) :
    Jobs (scene (online w d)) J :=
  Roster.funded w.view d w.seed.property w.here J

def Moving : Prop :=
  ∀ (w : Point) (d : Ready w) {n : Nat} {B : F n}, Pure B → ∀ (z : w.D) (e : w.args n),
  StableTest.Rise.Local localDiagram (w:=w) z e B → StableTest.Rise.Local localDiagram (w:=online w d) z e B

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

end

namespace Annotated.Layered.Ground.Primer
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (PR cons ren infinite infAx subeq ball bex)
open SetLogic.PR.Arith (NatSet Empty Next)
open StableTest.Rise
variable {M : Frame} {d : Diagram M} {w : M.World} {n : Nat} {ρ : M.Env n w}

/- The counterexample already names a copy of the naturals. Infinity does
   not require an additional name or a second existence argument. -/
theorem infinity {a : Fin n} (h : d.Holds ρ (NatSet a)) : StableTest.Present d w infAx := by
  let σ := cons (ρ a) (Fin.elim0 : Fin 0 → M.D w)
  suffices d.Holds σ (infinite 0) by
    intro v f l
    exact Truth.pack (ρ:=Fin.elim0) (d.val (infinite 0)) (ρ a) this f l
  have e : d.Holds ρ (bex a (Empty 0)) := h.2.1
  have g : d.Holds ρ (ball a (bex a.succ (Next (Fin.succ 0) 0))) := h.2.2.1
  refine And.intro ?_ ?_
  · apply (someIn d σ 0 (subeq 0 0)).mpr
    intro v f j
    refine (someIn d ρ a (Empty 0)).mp e f ?_
    intro u k x l _
    apply j k x l
    apply bounded
    intro z b y m
    exact (lookup _ _ _).mpr m
  · refine bounded (d:=d) (ρ:=σ) (x:=0) (B:=bex (Fin.succ 0) (.mem (Fin.succ 0) 0)) ?_
    intro v f y m
    have t : d.Holds (cons y (M.move f ρ)) (bex a.succ (Next (Fin.succ 0) 0)) :=
      Diagram.read (d:=d) (ρ:=M.move f ρ) (B:=bex a.succ (Next (Fin.succ 0) 0)) (x:=a)
        (stronger (d:=d) (A:=ball a (bex a.succ (Next (Fin.succ 0) 0))) f g) y m
    apply (someIn d (cons y (M.move f σ)) (Fin.succ 0) (.mem (Fin.succ 0) 0)).mpr
    intro u k j
    refine (someIn d (cons y (M.move f ρ)) a.succ (Next (Fin.succ 0) 0)).mp t k ?_
    intro z r l s c
    apply j r l s
    exact (lookup _ _ _).mpr ((lookup (cons l (M.move r (M.move k (cons y (M.move f ρ)))))
        (Fin.succ 0) 0).mp c.1)

theorem presented {q : PR 2} {η : M.Env (SetLogic.PR.Arith.count q + 3) w}
    (h : d.Holds η (StableTest.clash q)) : StableTest.Present d w infAx := by
  have l : d.Holds η (ren Fin.succ (GeneralIIR.Subgraph.Test q)) := h.1
  unfold Diagram.Holds at l
  rw [renamed] at l
  have y : d.Holds (η ∘ Fin.succ) (GeneralIIR.Subgraph.Test q) := l
  intro v f n
  exact infinity (d:=d) (ρ:=η ∘ Fin.succ) (a:=0) y.1 f n

end Annotated.Layered.Ground.Primer
