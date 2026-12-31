module

public import IIR.Successor.Extension

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

section
/-! An arbitrary member is a match for the generic branch at a genuine
extension. The new branch substitution and the actual route commute
on every old name. -/
open StableTest.Rise (Slot Equal)

def Returns (w : Point) (x : w.D) (v : Point) (f : w.D → v.D) : Prop :=
  ∀ z : v.D, inside v z (f x) →
    (∀ ⦃u : Point⦄ (a : Step v u) (b : Step (fresh w x) u),
       (∀ y, send a (f y) = send b (send (line w x) y)) →
       Equal localDiagram (w:=u) (send b (item w x)) (send a z) → active w x b → u.endAt) →
    v.endAt

theorem cover (x : w.D) (f : Step w v) : Returns w x v (send f) := by
  refine single f (Returns w x) ?_
  intro Y L m t r v₀ path z p k
  let u := w.after r v₀
  refine useAt u.view z.property (x.property.pull r) v₀ u.site.stopped p ?_
  intro Z N n o a g o₀ edge a₀ sig link
  let j := r.comp g
  let b := insertOver j (indicesAt w x) a₀
  let l := w.site.chain j (w.here.pull j) (v₀.pull g) o₀ (path.pull g) edge
  let s := Step.along (fresh w x) b o₀ l
  let t' := Step.along u g o₀ edge
  refine k t' s (fun _ => rfl) ?_ (activate b o₀ l sig)
  let y := send t' z
  let d := send s (item w x)
  let q := u.after g o₀
  exact (extent q d y).mp (symmetric q.view y.property d.property o₀ link)

def slot (w : Point) (x : w.D) : Slot localDiagram (w:=w) x where
  fresh := fresh w x
  line := line w x
  item := item w x
  active := fun ⦃_⦄ f => active w x f
  hits := fun {_} f => hits f
  cover := fun {_} f => cover x f

end

section
open SetLogic (F cons)

section
/-! A one-formula-at-a-time interpretation in rows at level i+1.
No truth code for the collection of formulas or all names is postulated. -/
variable {P Q : frame.Truth k}

abbrev Law (k : Nat) := (w : Point) → (Fin k → Obj w.X) → Mahlo.Place.Row w.X

structure Stated (P : frame.Truth k) (R : Law k) : Prop where
  transport : ∀ (w : Point) (σ : Fin k → Obj w.X) {Y : Type} {L : Base Y}
    {m : Y → w.X} {u : Obj Y} (r : Arrow L w.base m) (p : Here L (w.room.to m) u),
    R w σ ∘ m = R (w.after r p) (fun i => σ i ∘ m)
  germ : ∀ (w : Point) (σ τ : Fin k → Obj w.X) (q : w.X),
    (∀ j, σ j q = τ j q) → R w σ q = R w τ q
  typed : ∀ (w : Point) (ρ : w.args k), Fixed w.base w.room (w.i+1) (R w (values w ρ))
  holds : ∀ (w : Point) (ρ : w.args k), P.atW (w:=w) ρ ↔ w.sees (R w (values w ρ))

def Realized (P : frame.Truth k) := ∃ R : Law k, Stated P R

theorem Realized.mem (i j : Fin k) : Realized (localDiagram.val (.mem i j)) := by
  refine ⟨fun w σ => belongs w.i w.C w.T w.s w.deck (σ i) (σ j),?_,?_,?_,?_⟩
  · intros; rfl
  · intro w σ τ q h
    change w.deck q (member w.i w.C w.T w.s (fun _ => σ i q) (fun _ => σ j q) q) = _
    rw [h i,h j]
    rfl
  · exact fun w ρ => belongsAt w.view (ρ i).property (ρ j).property
  · intros; rfl

theorem Realized.ad (i : Fin k) : Realized (localDiagram.val (.ad i)) := by
  refine ⟨fun w _ => no w.room w.room.stop,?_,?_,?_,?_⟩
  · intros; rfl
  · intros; rfl
  · exact fun w _ => w.site.stopped.flip w.site
  · intro w ρ
    exact ⟨fun _ => w.site.dismiss w.site.stops w.here fun _ _ _ h => h, fun _ => trivial⟩

omit [WithTrees] [WithComputation] in
theorem Realized.both (p : Realized P) (q : Realized Q) : Realized (P.meet Q) := by
  obtain ⟨R,g⟩ := p
  obtain ⟨S,h⟩ := q
  refine ⟨fun w σ => Mahlo.Place.both (w.i+1) (R w σ) (S w σ),?_,?_,?_,?_⟩
  · intro w σ Y L m t r u
    change Mahlo.Place.both (w.i+1) (R w σ ∘ m) (S w σ ∘ m) = _
    rw [g.transport w σ r u,h.transport w σ r u]
    rfl
  · intro w σ τ q t
    unfold Mahlo.Place.both
    rw [g.germ w σ τ q t,h.germ w σ τ q t]
  · exact fun w ρ => w.site.meetAt (g.typed w ρ) (h.typed w ρ)
  · intro w ρ
    exact (and_congr (g.holds w ρ) (h.holds w ρ)).trans
      (paired (g.typed w ρ) (h.typed w ρ) w.here).symm

omit [WithTrees] [WithComputation] in
theorem Realized.deny (p : Realized P) : Realized P.deny := by
  obtain ⟨R,h⟩ := p
  refine ⟨fun w σ => no w.room (R w σ),?_,?_,?_,?_⟩
  · intro w σ Y L m t r u
    change no (w.room.to m) (R w σ ∘ m) = _
    rw [h.transport w σ r u]
    rfl
  · intro w σ τ q t
    unfold Mahlo.Place.no
    rw [h.germ w σ τ q t]
  · exact fun w ρ => (h.typed w ρ).flip w.site
  · intro w ρ
    let f := h.typed w ρ
    constructor
    · intro g
      refine w.site.dismiss f.typed w.here ?_
      intro Y L m t r u l b
      change Has L (R w (values w ρ) ∘ m) t at b
      rw [h.transport w _ r u] at b
      exact g (.along w r u l) ((h.holds (w.after r u) (move (.along w r u l) ρ)).mpr b)
    · intro g v a
      refine single a (fun v b => P.atW (w:=v) (fun i => b (ρ i)) → v.endAt) ?_
      intro Y L m t r u e b
      let k := Step.along w r u e
      have q := (h.holds _ (move k ρ)).mp b
      refine (w.site.pull r).refute (f.typed.pull r) (w.here.pull r) (g.pull r) u e ?_
      change Has L (R w (values w ρ) ∘ m) t
      rw [h.transport w _ r u]
      exact q

end

section
variable {P : frame.Truth (k+1)} {R : Law (k+1)}

section
/-! At a later position the quantifier ranges over its own names.
Only the syntactic body travels along the context map. -/
def under (R : Law (k+1)) (w : Point) (σ : Fin k → Obj w.X) : Grid w.X :=
  fun q a => R w (cons (fun _ => a) σ) q

omit [WithTrees] [WithComputation] in
theorem Stated.atBranch (h : Stated P R) (w : Point) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
    (x : (w.after r u).D) :
    Mahlo.Place.right (under R w (values w ρ) ∘ m) x.val =
      R (w.after r u) (values (w.after r u) (cons x fun i => w.past r u (ρ i))) := by
  funext q
  refine (congrFun (h.transport w (cons (fun _ => x.val q) (values w ρ)) r u) q).trans ?_
  apply h.germ
  intro j
  cases j using Fin.cases <;> rfl

theorem Stated.family (h : Stated P R) (w : Point) (ρ : w.args k) :
    Batch w.base w.room (w.i+1) (w.i+1) w.names (under R w (values w ρ)) := by
  refine ⟨treeAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy,?_⟩
  intro Y L m a r t
  rw [h.atBranch w ρ r (w.here.pull r) ⟨a,t⟩]
  exact h.typed (w.after r (w.here.pull r)) (cons ⟨a,t⟩ fun j => w.past r (w.here.pull r) (ρ j))

theorem Realized.each (p : Realized P) : Realized P.each := by
  obtain ⟨R,h⟩ := p
  refine ⟨fun w σ => gather w.names (under R w σ),?_,?_,?_,?_⟩
  · intro w σ Y L m t r u
    have e : under R w σ ∘ m = under R (w.after r u) (fun j => σ j ∘ m) := by
      funext q a
      refine (congrFun (h.transport w (cons (fun _ => a) σ) r u) q).trans ?_
      apply h.germ
      intro j
      cases j using Fin.cases <;> rfl
    change gather (w.names ∘ m) (under R w σ ∘ m) = _
    rw [e]
    rfl
  · intro w σ τ q e
    have d : under R w σ q = under R w τ q := by
      funext a
      apply h.germ
      intro j
      cases j using Fin.cases with
      | zero => rfl
      | succ l => exact e l
    unfold gather
    rw [d]
  · exact fun w ρ => ((h.family w ρ).valid w.site).levelAt (Nat.max_self _)
  · intro w ρ
    let b := h.family w ρ
    constructor
    · intro p
      refine b.bring w.here ?_
      intro Y L m a r a₀
      let u := w.here.pull r
      let z := Step.along w r u (w.site.stay r u)
      let x : (w.after r u).D := ⟨a,a₀⟩
      rw [h.atBranch w ρ r u x]
      exact (h.holds _ _).mp (p z x)
    · intro g v a
      refine single a (fun v f => ∀ x : v.D, P.atW (w:=v) (cons x (fun j => f (ρ j)))) ?_
      intro Y L m t r u e x
      apply (h.holds _ _).mpr
      erw [← h.atBranch w ρ r u x]
      exact (b.pull r).apply u
        ((b.valid w.site).move r (w.here.pull r) u e (g.pull r)) x.property

theorem spell (A : F k) : Realized (localDiagram.val A) := by
  induction A with
  | mem i j => exact Realized.mem i j
  | nmem i j => exact (Realized.mem i j).deny
  | ad i => exact Realized.ad i
  | nad i => exact (Realized.ad i).deny
  | and _ _ p q => exact p.both q
  | or _ _ p q => exact (p.deny.both q.deny).deny
  | all _ p => exact p.each
  | ex _ p => exact p.deny.each.deny

end

section
/-! The membership induction motive quantifies over all worlds but
permits an invocation of the premise only along an actual arrow. -/
open Annotated.Layered.Mahlo (Able)

def targeted (w : Point) (R : Law (k+1)) (ρ : w.args k) : Grid w.X :=
  fun q x z => w.room.rel q (w.term q) z ⟶ under R w (values w ρ) q x z

theorem Stated.fit (h : Stated P R) (w : Point) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {a : Obj Y}
    (r : Arrow L w.base m) (a₀ : TermAt L a (w.names ∘ m)) :
    Mahlo.Place.Fits L (w.room.to m) (w.i+1) (Mahlo.Place.right (targeted w R ρ ∘ m) a) := by
  intro Z N n t b u
  let f := r.comp b
  let p := w.site.passage f (w.here.pull f) u
  let l := ((h.family w ρ).item f (a₀.pull b)).typed.use u
  exact (funSpace p l).level (Nat.max_self _)

theorem Stated.actual (h : Stated P R) (w : Point) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t a : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
    (e : Way L (w.room.to m) (w.term ∘ m) t) (a₀ : TermAt L a (w.names ∘ m))
    (z : Has L (Mahlo.Place.right (targeted w R ρ ∘ m) a) t) :
    P.atW (w:=w.after r u) (cons ⟨a,a₀⟩ fun j => w.past r u (ρ j)) := by
  refine (h.holds (w.after r u) (cons ⟨a,a₀⟩ fun j => w.past r u (ρ j))).mpr ?_
  rw [← h.atBranch w ρ r u ⟨a,a₀⟩]
  exact Able.arg z (w.site.passage r (w.here.pull r) u)
    (((h.family w ρ).item r a₀).typed.use u) e

theorem Stated.earlierRead (h : Stated P R) (w : Point) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t a : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
    (e : Way L (w.room.to m) (w.term ∘ m) t) (a₀ : TermAt L a (w.names ∘ m))
    (ih : Earlier L w.i (w.C ∘ m) (w.T ∘ m) (w.room.to m) a (targeted w R ρ ∘ m))
    {z : Point} (g : Step (fresh (w.after r u) ⟨a,a₀⟩) z) :
    P.atW (w:=z) (cons (send g (item (w.after r u) ⟨a,a₀⟩))
      (move g (move (line (w.after r u) ⟨a,a₀⟩) (move (.along w r u e) ρ)))) := by
  let v := w.after r u
  let y : v.D := ⟨a,a₀⟩
  let j := indicesAt v y
  refine single g (fun z f => P.atW (w:=z) (cons (f (item v y))
    (fun i => f (send (line v y) (w.past r u (ρ i)))))) ?_
  intro Z N n b l z₀ edge
  let s := j.drop.comp l
  let f := r.comp s
  let d := w.site.chain f (w.here.pull f) (u.pull s) z₀ (e.pull s) edge
  exact h.actual w ρ f z₀ d ((item v y).property.pull l) (ih s z₀ (j.var.pull l))

end

section
/-! Full set induction. The premise is used after supplying the
chosen generic child in the extended base. -/
def Advance (P : frame.Truth (k+1)) (w : Point) (ρ : w.args k) : Prop :=
  ∀ {v : Point} (f : Step w v) (x : v.D),
    (∀ ⦃z : Point⦄ (g : Step (fresh v x) z), active v x g →
      P.atW (w:=z) (cons (send g (item v x)) (move g (move (line v x) (move f ρ))))) →
    P.atW (w:=v) (cons x (move f ρ))

theorem Stated.advance (h : Stated P R) (w : Point) (ρ : w.args k)
    (p : Advance P w ρ) (x : w.D) : P.atW (w:=w) (cons x ρ) := by
  refine h.actual w ρ (.refl _) w.here (w.site.stay (.refl _) w.here) x.property ?_
  refine openMotive (H:=targeted w R ρ) (j:=w.i+1) w.view
    (fun r t => h.fit w ρ r t) x.property w.here ?_
  intro Y L m a t r a₀ u ih
  refine assumeAt (w.site.passage r (w.here.pull r) u)
    (((h.family w ρ).item r a₀).typed.use u) ?_
  intro Z N n b e
  let f := r.comp b
  let z := u.pull b
  let step := Step.along w f z e
  let y : (w.after f z).D := ⟨_,a₀.pull b⟩
  have s := p step y (fun ⦃_⦄ g _ => h.earlierRead w ρ f z e (a₀.pull b) (ih.pull b) g)
  have q := (h.holds (w.after f z) (cons y (move step ρ))).mp s
  have v₀ := h.atBranch w ρ f z y
  exact (show Has N (Mahlo.Place.right (under R w (values w ρ) ∘ (m ∘ n)) y.val) (t ∘ n) from
    v₀.symm ▸ q)

theorem branches (w : Point) (A : F (k+1)) : StableTest.Rise.Branches localDiagram w A := by
  obtain ⟨R,h⟩ := spell A
  intro v _f ρ e u g x
  refine h.advance u (move g ρ) ?_ x
  intro z f y t
  exact e (.comp g f) y (slot z y) (fun ⦃_⦄ a b => t a b)

theorem founded (w : Point) (A : F (k+1)) (p : SetLogic.Pure A) :
    StableTest.Present localDiagram w (SetLogic.close (SetLogic.found A)) :=
  StableTest.Rise.founded p (extended w) (branches w A)

end

end

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

set_option maxRecDepth 3300

section
set_option maxHeartbeats 650000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}
variable [Recipes] [WithTrees]

section
/-! The introduction rule for names assembled over a real width.
The guard can be a formula code or the constant light. -/
variable [WithComputation] [Deep i] (h : Logic E i C T s M D)
include h

theorem similarEq (e : EqAt E y z (Tree i C T)) (p : TermAt E x (Tree i C T))
    (w₀ : Here E M w) :
    Has E (similar i C T s D x y) w ↔ Has E (similar i C T s D x z) w := by
  let v := treeAt h.syntaxAt.content h.syntaxAt.syntaxTy
  let l := v.drop
  let r := (similarAt (h.pull l) (p.pull l) v.var).typed.use (w₀.pull l)
  let u := sameFill v r e.first e.second e
  exact ⟨fun q => q.byEq u,fun q => q.byEq u.rev⟩

variable (j₀ : TermAt E I (Marks i C)) (g₀ : TermAt E g (Rules i C T I))
  (f₀ : TermAt E f (line (Slots i C I) (Tree i C T)))
include j₀ f₀

include g₀ in
theorem insertAt (w₀ : Here E M w) (p : TermAt E x (Tree i C T))
    (d : TermAt E a (Slots i C I)) (l : Has E (Mahlo.Place.right D (call (Slots i C I) T g a)) w)
    (e : Has E (similar i C T s D x (call (Slots i C I) (Tree i C T) f a)) w) :
    Has E (belongs i C T s D x (issue i C T I g f)) w := by
  let u := h.syntaxAt
  let c := u.content
  let t := u.syntaxTy
  exact put h p (issueAt c t j₀ g₀ f₀) w₀ (d.conv (itemsEq c t j₀ g₀ f₀).rev)
    ((guardEq h (gateEq c t j₀ g₀ f₀ d) w₀).mpr l)
    ((similarEq h (childEq c t j₀ g₀ f₀ d) p w₀).mpr e)

def allLit (i : Nat) (C T : Obj X) (s : Ops X) (I f : Obj X) :=
  issue i C T I (pack (Slots i C I) T (fun q _ => s.light q)) f

omit j₀ f₀ [Recipes] [WithTrees] [WithComputation] [Deep i] in
theorem shine : Typed E (Slots i C I) T (fun q _ => s.light q) :=
  fun r _ => h.syntaxAt.light.pull r

theorem allLitAt : TermAt E (allLit i C T s I f) (Tree i C T) :=
  let u := h.syntaxAt
  issueAt u.content u.syntaxTy j₀ (Typed.packAt (shine h) (slotsAt u.content j₀) u.syntaxTy) f₀

theorem listed (w₀ : Here E M w) (p : TermAt E x (Tree i C T))
    (d : TermAt E a (Slots i C I))
    (e : Has E (similar i C T s D x (call (Slots i C I) (Tree i C T) f a)) w) :
    Has E (belongs i C T s D x (allLit i C T s I f)) w := by
  let u := h.syntaxAt
  let b := slotsAt u.content j₀
  let g := Typed.packAt (shine h) b u.syntaxTy
  exact insertAt h j₀ g f₀ w₀ p d
    ((guardEq h (Typed.computes (shine h) b u.syntaxTy d) w₀).mpr (h.light (.refl _) w₀)) e

theorem listedEq (w₀ : Here E M w) (d : TermAt E a (Slots i C I))
    (e : EqAt E (call (Slots i C I) (Tree i C T) f a) x (Tree i C T)) :
    Has E (belongs i C T s D x (allLit i C T s I f)) w :=
  listed h j₀ f₀ w₀ e.second d ((similarEq h e e.second w₀).mpr (reflexive h e.second w₀))

end

section
/-! One list of all pairs of successive branch coordinates.
Admission ignores the two guards, as allowed by the original union axiom. -/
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

variable [WithComputation] [Deep i] (h : Logic E i C T s M D)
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
  let l := indexAt u.content k q a₀ b₀
  let d := heapEq u.content k q (treeAt u.content u.syntaxTy) (grandAt h p) a₀ b₀
  exact listed h (depthAt h p) (flatMapAt h p) w₀ y₀ l ((similarEq h d y₀ w₀).mpr e)

end

end Annotated.Layered.StableTest.Width.SameLevel

end

section
/-! Normalize the name before invoking later membership tests. -/
set_option maxHeartbeats 92000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.Canopy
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

end Annotated.Layered.StableTest.Width.SameLevel

end

section
set_option maxHeartbeats 650000

section
/-! Twice open the membership witness, using the actual later positions.
An intermediate representative may differ from the child we obtain. -/
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

variable [Recipes] [WithTrees]

variable [WithComputation] [Deep i] (h : Logic E i C T s M D)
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

end Annotated.Layered.StableTest.Width.SameLevel

namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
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

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

section
/-! A Boolean retract is enough for pairing. The case split has the
fixed target Tree and does not eliminate into the last universe. -/
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

variable [Recipes] [WithTrees]

open Annotated.Layered.Script.Arithmetic hiding K
variable [WithComputation] [Deep i] (h : Logic E i C T s M D)
include h

def bothNames (i : Nat) (C T x y : Obj X) (P : Family X) : Family X :=
  constCase (i+1) (Tree i C T ∘ Prod.fst) (x ∘ Prod.fst) (y ∘ Prod.fst) P

def options (i : Nat) (C T I x y : Obj X) (P : Family X) : Obj X :=
  funOf (Slots i C I) (Tree i C T) (bothNames i C T x y P)

def enclosing (i : Nat) (C T I x y : Obj X) (P : Family X) (s : Ops X) :=
  allLit i C T s I (options i C T I x y P)

variable {P Q : Family X} (j₀ : TermAt E I (Marks i C))
  (sp : Split (slotsAt h.syntaxAt.content j₀) (bit E) P Q)
  (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T))
include j₀ sp p q

theorem bothNamesAt : TermAt (slotsAt h.syntaxAt.content j₀).bind (bothNames i C T x y P)
    (Tree i C T ∘ Prod.fst) :=
  let v := (slotsAt h.syntaxAt.content j₀).drop
  constCaseAt ((treeAt h.syntaxAt.content h.syntaxAt.syntaxTy).wk v) (p.pull v) (q.pull v) sp.value

theorem optionsAt : TermAt E (options i C T I x y P) (line (Slots i C I) (Tree i C T)) :=
  funLam (slotsAt h.syntaxAt.content j₀) (treeAt h.syntaxAt.content h.syntaxAt.syntaxTy)
    (bothNamesAt h j₀ sp p q)

theorem enclosingAt : TermAt E (enclosing i C T I x y P s) (Tree i C T) :=
  allLitAt h j₀ (optionsAt h j₀ sp p q)

theorem side (w₀ : Here E M w) (l : Bool) :
    Has E (belongs i C T s D (if l then x else y) (enclosing i C T I x y P s)) w := by
  let b := bitYN E l
  let a₀ := sp.give (.refl _) b
  let u := slotsAt h.syntaxAt.content j₀
  let v := treeAt h.syntaxAt.content h.syntaxAt.syntaxTy
  let t := beta u (v.wk u.drop) (bothNamesAt h j₀ sp p q) a₀
  exact listedEq h j₀ (optionsAt h j₀ sp p q) w₀ a₀
    (t.thenEq (constCaseEq v p q l (sp.recover (.refl _) b)))

end Annotated.Layered.StableTest.Width.SameLevel

namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open Annotated.Layered.Script.Arithmetic hiding K

def Bits (w : Point) : Prop :=
  ∃ (I : Obj w.X) (a : TermAt w.base I (Marks w.i w.C)) (P Q : Family w.X),
    Split (slotsAt w.view.syntaxAt.content a) (bit w.base) P Q

omit [WithTrees] in
theorem Bits.future (h : Bits w) (f : Step w v) : Bits v := by
  obtain ⟨I,a,P,Q,p⟩ := h
  refine single f (fun v _ => Bits v) ?_
  intro Y L m t r _ _
  exact ⟨I ∘ m,a.pull r,rebase P m,rebase Q m,p.pull r⟩

theorem Bits.pairs (h : Bits w) : StableTest.Rise.Pairs localDiagram w := by
  intro v f x y
  letI : Deep v.i := v.bound
  obtain ⟨I,a,P,Q,p⟩ := h.future f
  exact ⟨⟨_,enclosingAt v.view a p x.property y.property⟩,
    side v.view a p x.property y.property v.here true,
    side v.view a p x.property y.property v.here false⟩

theorem Bits.pair (h : Bits w) : StableTest.Present localDiagram w SetLogic.pair :=
  h.pairs.fulfills

omit [WithTrees] in
theorem bitsOfBin (w : Point) {P Q : Family w.X}
    (h : Split (bin w.view.syntaxAt.content) (bit w.base) P Q) : Bits w :=
  ⟨_,alwaysAt w.view.syntaxAt.content,_,_,(Width.extract w.view.syntaxAt.content).chain h⟩

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

end
