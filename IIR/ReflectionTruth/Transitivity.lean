module

public import IIR.ReflectionTruth.Restriction

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}

section
variable {W D S R A B x y u v a b f g z t : Obj X}
variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)

/-! Same-level guard transport. W labels retain their actual small domain.
The public children are restricted back along the existing padded domain.
Based on Lower.Embedding, with no universe increase at the target. -/
namespace VTree.Retag
variable {I : Obj X}
variable {φ : Obj X}

def updated (i : Nat) (F O φ a : Obj X) :=
  Canopy.chain (classOf i F a) F O φ (guardAt i F a)

def piece (i : Nat) (F O φ a t : Obj X) :=
  node i O (classOf i F a) (updated i F O φ a)
    (restrict i (i+1) (classOf i F a) (Name i O) t)

def action (i : Nat) (F O φ : Obj X) : ObjectTrees.Handler X :=
  fun q a _ t => piece i F O φ (hold a) (hold t) q

def convert (i : Nat) (F O φ : Obj X) :=
  Canopy.iterate (i+1) (i+1) (label i F) (span i F) (Name i O) (action i F O φ)

omit [Book] [WithTrees] in
theorem shape (i : Nat) (F O φ a b t : Obj X) :
    ObjectTrees.applied (action i F O φ) a b t = piece i F O φ a t := rfl

omit [Book] [WithTrees] in
theorem moveAction (i : Nat) (F O φ : Obj X) (m : Y → X) :
    action i F O φ ∘ m = action i (F ∘ m) (O ∘ m) (φ ∘ m) := rfl

omit [Book] [WithTrees] in
theorem convertAlong (i : Nat) (F O φ : Obj X) (m : Y → X) :
    convert i F O φ ∘ m = convert i (F ∘ m) (O ∘ m) (φ ∘ m) := rfl

variable (h : Form E F (i+1)) (o : Form E O (i+1)) (c : TermAt E φ (line F O))
include h o c

omit [Recipes] [WithTrees] in
theorem updatedAt [Deep i] (t₀ : TermAt E a (label i F)) :
    TermAt E (updated i F O φ a) (line (classOf i F a) O) :=
  compose (arity h t₀) h o c (gateAt h t₀)

theorem pieceAt [Deep i] (a₀ : TermAt E a (label i F))
    (t₀ : TermAt E t (line (see (i+1) (label i F) (span i F) a) (Name i O))) :
    TermAt E (piece i F O φ a t) (Name i O) := by
  let e' := funEq ((spine h).field a₀) (spanBeta h a₀) (names o).same
  exact make o (arity h a₀) (updatedAt h o c a₀)
    (restrictAt (arity h a₀) (names o) (t₀.conv e'))

theorem retagStep [Deep i] :
    Canopy.Step E (i+1) (label i F) (span i F) (Name i O) (action i F O φ) := by
  intro Y L m a b t r a₀ _ t₀
  rw [moveAction, shape]
  exact pieceAt (h.wk r) (o.wk r) (c.pull r) a₀ t₀

theorem retagAt [Deep i] :
    TermAt E (convert i F O φ) (line (Name i F) (Name i O)) :=
  (spine h).iterates (names o) (retagStep h o c)

theorem retagBeta [Deep i] (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Canopy.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (call (Name i F) (Name i O) (convert i F O φ) (raw i F a b))
      (piece i F O φ a
        (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F) (Name i O)
          (convert i F O φ) b)) (Name i O) := by
  rw [← shape i F O φ a b (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F)
    (Name i O) (convert i F O φ) b)]
  exact (spine h).iteratesBeta (names o) (retagStep h o c) a₀ b₀

def pieceNode (i : Nat) (F O φ I f t : Obj X) :=
  node i O I (Canopy.chain I F O φ f) (restrict i (i+1) I (Name i O) t)

theorem pieceNodeAt [Deep i] (k : Form E I i) (s : TermAt E f (line I F))
    (t₀ : TermAt E t (line (pad i (i+1) I) (Name i O))) :
    TermAt E (pieceNode i F O φ I f t) (Name i O) :=
  make o k (compose k h o c s) (restrictAt k (names o) t₀)

theorem adjust [Deep i] (k : Form E I i) (s : TermAt E f (line I F))
    (t₀ : TermAt E t (line (pad i (i+1) I) (Name i O))) :
    EqAt E (piece i F O φ (tag i F I f) t) (pieceNode i F O φ I f t) (Name i O) := by
  let u₀ := univ E i
  let a₀ := tagAt h k s
  let z := (ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more u₀ k (arity h a₀) (tagBeta h k s).rev
  let l₀ := funSpace u₀.var (h.wk u₀.drop)
  let z₀ := z.more l₀ s (gateAt h a₀) (tagGuard h k s).rev
  let r := u₀.drop.comp l₀.drop
  let m₀ := funSpace (timesForm (u₀.var.pull l₀.drop) (one _ (i+1))) ((names o).wk r)
  let y₁ := z₀.atType m₀
  let z₁ := z₀.more m₀ t₀ (t₀.conv y₁) t₀.same
  let r₁ := r.comp m₀.drop
  let t' := pieceNodeAt (h.wk r₁) (o.wk r₁) (c.pull r₁)
    (u₀.var.pull (l₀.drop.comp m₀.drop)) (l₀.var.pull m₀.drop) m₀.var
  exact (z₁.onValue ((names o).wk r₁) t').rev

theorem change [Deep i] (a₀ : TermAt E a (label i F))
    (e : EqAt E t v (line (see (i+1) (label i F) (span i F) a) (Name i O))) :
    EqAt E (piece i F O φ a t) (piece i F O φ a v) (Name i O) := by
  let r := funSpace ((spine h).field a₀) (names o)
  let m := pieceAt (h.wk r.drop) (o.wk r.drop) (c.pull r.drop) (a₀.pull r.drop) r.var
  exact sameBody r ((names o).wk r.drop) m e.first e.second e

theorem retagNode [Deep i] (k : Form E I i) (s : TermAt E f (line I F))
    (v₀ : TermAt E g (line I (Name i F))) :
    EqAt E (call (Name i F) (Name i O) (convert i F O φ) (node i F I f g))
      (pieceNode i F O φ I f (row i (Name i F) (Name i O) I (convert i F O φ) g))
      (Name i O) := by
  let a₀ := tagAt h k s
  let b₀ := lifted h k s v₀
  let z := univ E i
  let d := sameFill z ((timesForm z.var (one _ (i+1))).level
    (Nat.max_eq_right (Nat.le_succ _))) (arity h a₀) k (tagBeta h k s)
  let e := composeDomain ((spanBeta h a₀).thenEq d) (names h) (names o)
    (retagAt h o c) b₀
  let g' := change h o c a₀ e
  exact (retagBeta h o c a₀ b₀).thenEq
    (g'.thenEq (adjust h o c k s (compose (timesForm k (one _ (i+1)))
      (names h) (names o) (retagAt h o c) (spreadAt k (names h) v₀))))

omit [Recipes] h o c [WithTrees] in
theorem atRow [Deep i] (h : Form E F (i+1)) (o : Form E O (i+1)) (c : TermAt E φ (line F O))
    (k : Form E I i) (s : TermAt E f (line I F)) :
    TermAt E (restrict i (i+1) I O (row i F O I φ f)) (line I O) :=
  restrictAt k o (compose (timesForm k (one _ (i+1))) h o c (spreadAt k h s))

omit [Recipes] h o c [WithTrees] in
theorem onRow [Deep i] (h : Form E F (i+1)) (o : Form E O (i+1)) (c : TermAt E φ (line F O))
    (k : Form E I i) (s : TermAt E f (line I F)) (u₀ : TermAt E u I) :
    EqAt E (call I O (restrict i (i+1) I O (row i F O I φ f)) u)
      (call F O φ (call I F f u)) O :=
  (restrictBeta k o (compose (timesForm k (one _ (i+1))) h o c (spreadAt k h s)) u₀).thenEq
    (rowUp h o c k s u₀)

end VTree.Retag

namespace VTree.Horizontal
variable {I : Obj X}
open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}
variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

section
/-! Same-level version of the local image comparison in Lower.Shift.
A guarded image has the same public children, with no padding on the
guard side. Both directions quantify over arbitrary future contexts. -/
structure Turn (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (φ e : Obj X) : Prop where
  source : Sense E i l F M D₀
  target : Sense E i j O N D₁
  view : View E l j M N π
  code : TermAt E φ (line F O)
  guard : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
    TermAt L f (F ∘ m) → Kept L (M.to m) (N.to m) (π ∘ m) l j
      (Place.right (D₀ ∘ m) f) (Place.right (D₁ ∘ m) (call (F ∘ m) (O ∘ m) (φ ∘ m) f))
  names : TermAt E e (line (Name i F) (Name i O))
  computed : e = Retag.convert i F O φ
  step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J f g : Obj Y}, Arrow L E m →
    Form L J i → TermAt L f (line J (F ∘ m)) → TermAt L g (line J (Name i (F ∘ m))) →
    EqAt L (call (Name i (F ∘ m)) (Name i (O ∘ m)) (e ∘ m) (node i (F ∘ m) J f g))
      (Retag.pieceNode i (F ∘ m) (O ∘ m) (φ ∘ m) J f
        (row i (Name i (F ∘ m)) (Name i (O ∘ m)) J (e ∘ m) g))
      (Name i (O ∘ m))

omit [WithTrees] in
theorem Turn.pull (q : Turn E i l j F O M N D₀ D₁ π φ e) (r : Arrow L E m) :
    Turn L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m)
      (π ∘ m) (φ ∘ m) (e ∘ m) :=
  ⟨q.source.pull r,q.target.pull r,q.view.pull r,q.code.pull r,
    fun k => q.guard (r.comp k),q.names.pull r,congrArg (fun a => a ∘ m) q.computed,fun k => q.step (r.comp k)⟩

def coloured (i : Nat) (F O φ e x : Obj X) :=
  Retag.pieceNode i F O φ (Ix i F x) (gate i F x)
    (row i (Name i F) (Name i O) (Ix i F x) e (child i F x))

def changed (i : Nat) (F O e x : Obj X) :=
  restrict i (i+1) (Ix i F x) (Name i O)
    (row i (Name i F) (Name i O) (Ix i F x) e (child i F x))

namespace Turn
variable (q : Turn E i l j F O M N D₀ D₁ π φ e)
include q

theorem map [Deep i] (x₀ : TermAt E x (Name i F)) : TermAt E (call (Name i F) (Name i O) e x) (Name i O) :=
  use q.source.namesTy q.target.namesTy q.names x₀

theorem atGuard [Deep i] (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    TermAt E (moved i F O φ x a) O :=
  use q.source.syntaxTy q.target.syntaxTy q.code
    (use (size q.source.syntaxTy x₀) q.source.syntaxTy (gates q.source.syntaxTy x₀) a₀)

theorem visibleMap [Deep i] (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    Kept E M N π l j (visible i F D₀ x a) (Place.right (exposed i F O D₁ φ x) a) :=
  q.guard (GeneralIIR.Tight.Section.Arrow.refl E)
    (use (size q.source.syntaxTy x₀) q.source.syntaxTy (gates q.source.syntaxTy x₀) a₀)

theorem tracks [Deep i] (x₀ : TermAt E x (Name i F)) :
    Moves E M N π i l j (Ix i F x) (lantern i F D₀ x) (exposed i F O D₁ φ x) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ => (q.pull r).visibleMap (x₀.pull r) a₀⟩

theorem panel [Deep i] (x₀ : TermAt E x (Name i F)) :
    Shows E i j O N D₁ (Ix i F x)
      (hi D₁ (Ix i F x) O (Canopy.chain (Ix i F x) F O φ (gate i F x))) (changed i F O e x)
      (coloured i F O φ e x) := by
  let k := size q.source.syntaxTy x₀
  exact q.target.showNode k
    (compose k q.source.syntaxTy q.target.syntaxTy q.code (gates q.source.syntaxTy x₀))
    (Retag.atRow q.source.namesTy q.target.namesTy q.names k (children q.source.syntaxTy x₀))

theorem byRebuild [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i O))
    (w₀ : Here E N w)
    (h : Has E (similar i j O N D₁ (call (Name i F) (Name i O) e (rejoin i F x)) z) w) :
    Has E (similar i j O N D₁ (call (Name i F) (Name i O) e x) z) w := by
  let s := q.source.syntaxTy
  let z := rebuiltAt s x₀
  let t := spine s
  let v := t.reconstruction x₀
  let eq := arrowEq q.source.namesTy q.target.namesTy q.names.same z (unwrapped s x₀)
  let path := ObjectTrees.byRefl q.target.namesTy (q.map z) (q.map v) eq
  have c : Able E (ObjectTrees.equate (i+1) (Name i O)
      (call (Name i F) (Name i O) e (Canopy.rebuilt (i+1) (label i F) (span i F) x))
      (call (Name i F) (Name i O) e x)) := by
    rw [q.computed]
    exact t.foldPath q.target.namesTy (Retag.retagStep s q.target.syntaxTy q.code) x₀
  exact (q.target.linkedVia q.target.computeAt (q.map v) z₀ (q.map x₀) w₀ c).mp
    ((q.target.linkedVia q.target.computeAt (q.map z) z₀ (q.map v) w₀ path).mp h)

theorem colouredEq [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w) :
    Has E (similar i j O N D₁ (call (Name i F) (Name i O) e x) (coloured i F O φ e x)) w := by
  let s := q.source.syntaxTy
  let z := (q.panel x₀).code
  let h := q.step (GeneralIIR.Tight.Section.Arrow.refl E) (size s x₀) (gates s x₀) (children s x₀)
  exact q.byRebuild x₀ z w₀ (q.target.conform (q.map (rebuiltAt s x₀)) z w₀ h)

theorem send [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (a₀ : TermAt E a (Ix i F x)) (h : Has E (Place.right (exposed i F O D₁ φ x) a) w) :
    Has E (member i j O N D₁ (call (Name i F) (Name i O) e (below i F x a)) (call (Name i F) (Name i O) e x)) w := by
  let p := q.panel x₀
  let k := size q.source.syntaxTy x₀
  let u := a₀
  let t' := q.target
  let v₀ := use p.input.size t'.syntaxTy
    (compose k q.source.syntaxTy t'.syntaxTy q.code (gates q.source.syntaxTy x₀)) u
  let h₀ := t'.guardEq v₀ (q.atGuard x₀ a₀)
    (composeBeta k q.source.syntaxTy t'.syntaxTy q.code (gates q.source.syntaxTy x₀) a₀) w₀
  let v₁ := p.put t' w₀ u (h.byEq h₀.rev)
  let d' := q.map (q.source.sub x₀ a₀)
  let r := p.actual t' u
  let h₁ := t'.conform r d' w₀
    (Retag.onRow q.source.namesTy t'.namesTy q.names k (children q.source.syntaxTy x₀) a₀)
  exact t'.changeSet d' p.code (q.map x₀) w₀
    (t'.sym (q.map x₀) p.code w₀ (q.colouredEq x₀ w₀))
    (t'.changeMember r d' p.code w₀ h₁ v₁)

theorem atBranch [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i O))
    (w₀ : Here E N w) (t₀ : TermAt E t (Ix i F x))
    (h : Has E (Place.right (hi D₁ (Ix i F x) O (Canopy.chain (Ix i F x) F O φ (gate i F x))) t) w)
    (p₀ : Has E (similar i j O N D₁ z (call (Ix i F x) (Name i O) (changed i F O e x) t)) w) :
    ∃ a, TermAt E a (Ix i F x) ∧ Has E (Place.right (exposed i F O D₁ φ x) a) w ∧
      Has E (similar i j O N D₁ z (call (Name i F) (Name i O) e (below i F x a))) w := by
  let p := q.panel x₀
  let k := size q.source.syntaxTy x₀
  let a₀ := t₀
  let t' := q.target
  let v₀ := use p.input.size t'.syntaxTy
    (compose k q.source.syntaxTy t'.syntaxTy q.code (gates q.source.syntaxTy x₀)) t₀
  let h₀ := t'.guardEq v₀ (q.atGuard x₀ a₀)
    (composeBeta k q.source.syntaxTy t'.syntaxTy q.code (gates q.source.syntaxTy x₀) t₀) w₀
  let d' := q.map (q.source.sub x₀ a₀)
  let r := p.actual t' t₀
  let h₁ := t'.conform r d' w₀
    (Retag.onRow q.source.namesTy t'.namesTy q.names k (children q.source.syntaxTy x₀) t₀)
  exact ⟨_,a₀,h.byEq h₀,t'.trans z₀ r d' w₀ p₀ h₁⟩

theorem viaOld [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i O))
    (w₀ : Here E N w) (p : Fixed E N d R₀)
    (h : Has E (member i j O N D₁ z (call (Name i F) (Name i O) e x)) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (N.to m) v → Way L (N.to m) (w ∘ m) v → TermAt L a (Ix i F x ∘ m) →
      Has L (Place.right (exposed i F O D₁ φ x ∘ m) a) v →
      Has L (similar i j (O ∘ m) (N.to m) (D₁ ∘ m) (z ∘ m)
        (call (Name i (F ∘ m)) (Name i (O ∘ m)) (e ∘ m) (below i (F ∘ m) (x ∘ m) a))) v →
      Has L (R₀ ∘ m) v) :
    Has E R₀ w := by
  let c := q.panel x₀
  let h' := q.target.changeSet z₀ (q.map x₀) c.code w₀ (q.colouredEq x₀ w₀) h
  refine c.casesAt q.target z₀ w₀ p h' ?_
  intro Y L m v t r v₀ l₀ t₀ h₀ g₀
  obtain ⟨_,a₀,a₁,a₂⟩ := (q.pull r).atBranch (x₀.pull r) (z₀.pull r) v₀ t₀ h₀ g₀
  exact k r v₀ l₀ a₀ a₁ a₂

end Turn

end

section
/-! Same-level comparison of memberships, from Lower.Shift and Lower.Reflection.
No fresh rows are required. The small pledges only range over the original
children of the respective elements. -/
def Synced (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (e x y : Obj X) :=
  Kept E M N π l j (similar i l F M D₀ x y)
    (similar i j O N D₁ (call (Name i F) (Name i O) e x) (call (Name i F) (Name i O) e y))

def ContainsImage (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (e x y : Obj X) :=
  Kept E M N π l j (member i l F M D₀ x y)
    (member i j O N D₁ (call (Name i F) (Name i O) e x) (call (Name i F) (Name i O) e y))

theorem Turn.interchange [Deep i] [Deep j] [Deep l] (q : Turn E i l j F O M N D₀ D₁ π φ e)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : Synced E i l j F O M N D₀ D₁ π e x y) :
    Synced E i l j F O M N D₀ D₁ π e y x :=
  q.view.revise h (q.source.similarAt y₀ x₀) (q.target.similarAt (q.map y₀) (q.map x₀))
    (fun r w₀ => (q.source.pull r).interchange (x₀.pull r) (y₀.pull r) w₀)
    (fun r w₀ => (q.target.pull r).interchange ((q.map x₀).pull r) ((q.map y₀).pull r) w₀)

def sought (i j : Nat) (F O : Obj X) (N : Room X) (D₁ : Grid X)
    (e z x : Obj X) : Grid X :=
  fun q a => similar i j O N D₁ z (call (Name i F) (Name i O) e (below i F x (hold a))) q

def request (i j : Nat) (F O : Obj X) (N : Room X) (D₁ : Grid X)
    (φ e z x : Obj X) :=
  guardPair j (exposed i F O D₁ φ x) (sought i j F O N D₁ e z x)

namespace Turn
variable (q : Turn E i l j F O M N D₀ D₁ π φ e)
include q

theorem seekRows [Deep i] [Deep j] (z₀ : TermAt E z (Name i O)) (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (sought i j F O N D₁ e z x) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ =>
    (q.target.pull r).similarAt (z₀.pull r)
      ((q.pull r).map ((q.source.pull r).sub (x₀.pull r) a₀))⟩

theorem available [Deep j] [Deep i] (z₀ : TermAt E z (Name i O)) (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (request i j F O N D₁ φ e z x) :=
  (q.tracks x₀).second.guarded q.target.site (q.seekRows z₀ x₀)

theorem atImage [Deep i] [Deep j] (z₀ : TermAt E z (Name i O)) (x₀ : TermAt E x (Name i F))
    (w₀ : Here E N w) :
    Has E (someAt N (Ix i F x) (request i j F O N D₁ φ e z x)) w ↔
      Has E (member i j O N D₁ z (call (Name i F) (Name i O) e x)) w := by
  let p := q.available z₀ x₀
  let u := q.target
  constructor
  · intro h
    refine p.obtainSome u.site (u.memberAt z₀ (q.map x₀)) w₀ h ?_
    intro Y L m v a r v₀ _ a₀ h₀
    let k := q.pull r
    let x' := x₀.pull r
    let g₀ := (paired ((q.tracks x₀).second.item r a₀)
      ((q.seekRows z₀ x₀).item r a₀) v₀).mp h₀
    let d' := k.map (k.source.sub x' a₀)
    let z' := z₀.pull r
    exact k.target.changeMember d' z' (k.map x') v₀ (k.target.sym z' d' v₀ g₀.2)
      (k.send x' v₀ a₀ g₀.1)
  · intro h
    refine q.viaOld x₀ z₀ w₀ (p.anyRow u.site) h ?_
    intro Y L m v a r v₀ _ a₀ g₀ h₀
    exact (p.pull r).witness (u.site.pull r) v₀ a₀
      ((paired ((q.tracks x₀).second.item r a₀)
        ((q.seekRows z₀ x₀).item r a₀) v₀).mpr ⟨g₀,h₀⟩)

theorem migrate [Deep j] [Deep l] [Deep i] (b₀ : Reserved E l j M N π) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Obj Y},
      Arrow L E m → TermAt L b (Ix i F y ∘ m) →
      Synced L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m)
        (e ∘ m) (x ∘ m) (below i (F ∘ m) (y ∘ m) b)) :
    ContainsImage E i l j F O M N D₀ D₁ π e x y := by
  have u : Moves E M N π i l j (Ix i F y)
      (guardPair l (lantern i F D₀ y) (checks i l F M D₀ false x y))
      (request i j F O N D₁ φ e (call (Name i F) (Name i O) e x) y) :=
    ⟨size q.source.syntaxTy y₀,fun r t₀ =>
      (q.view.pull r).combine ((q.tracks y₀).link r t₀) (h r t₀)⟩
  exact (b₀.someRow u q.source.width).update (q.target.memberAt (q.map x₀) (q.map y₀))
    fun r w₀ => (q.pull r).atImage ((q.map x₀).pull r) (y₀.pull r) w₀

end Turn

def admittedAbove (i j : Nat) (F O : Obj X) (N : Room X)
    (D : Grid X) (e x y : Obj X) : Grid X :=
  fun q a => member i j O N D (call (Name i F) (Name i O) e (below i F x (hold a))) (call (Name i F) (Name i O) e y) q

def respectsAbove (i j : Nat) (F O : Obj X) (N : Room X) (D : Grid X) (φ e x y : Obj X) :=
  pledge j N (Ix i F x) (exposed i F O D φ x) (admittedAbove i j F O N D e x y)

namespace Turn
variable (q : Turn E i l j F O M N D₀ D₁ π φ e)
include q

theorem liftedRows [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E N i j (Ix i F x) (admittedAbove i j F O N D₁ e x y) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ =>
    (q.target.pull r).memberAt ((q.pull r).map ((q.source.pull r).sub (x₀.pull r) a₀))
      ((q.map y₀).pull r)⟩

theorem liftedAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E N j (respectsAbove i j F O N D₁ φ e x y) :=
  q.target.site.pledges (q.tracks x₀).second (q.liftedRows x₀ y₀)
    q.target.width

theorem carried [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w)
    (h : Has E (similar i j O N D₁ (call (Name i F) (Name i O) e x) (call (Name i F) (Name i O) e y)) w) :
    Has E (respectsAbove i j F O N D₁ φ e x y) w := by
  let t' := q.target
  refine (t'.site.duty (q.tracks x₀).second (q.liftedRows x₀ y₀) w₀).mpr ?_
  intro Y L m v a r v₀ e₀ a₀ h₀
  let k := q.pull r
  let u := k.map (k.source.sub (x₀.pull r) a₀)
  exact ((t'.extension (q.map x₀) (q.map y₀) w₀).mp h r v₀ e₀ u).mp
    (k.send (x₀.pull r) v₀ a₀ h₀)

theorem spreadOne [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i O)) (w₀ : Here E N w)
    (h : Has E (respectsAbove i j F O N D₁ φ e x y) w)
    (k : Has E (member i j O N D₁ z (call (Name i F) (Name i O) e x)) w) :
    Has E (member i j O N D₁ z (call (Name i F) (Name i O) e y)) w := by
  let t' := q.target
  let p : Duties E N (Ix i F x) (exposed i F O D₁ φ x) (admittedAbove i j F O N D₁ e x y) w :=
    (t'.site.duty (q.tracks x₀).second (q.liftedRows x₀ y₀) w₀).mp h
  refine q.viaOld x₀ z₀ w₀ (t'.memberAt z₀ (q.map y₀)) k ?_
  intro Y L m v a r v₀ e₀ a₀ h₀ z'
  let q' := q.pull r
  let c := q'.map (q'.source.sub (x₀.pull r) a₀)
  let u := z₀.pull r
  exact q'.target.changeMember c u ((q.map y₀).pull r) v₀
    (q'.target.sym u c v₀ z') (p r v₀ e₀ a₀ h₀)

theorem full [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E N w) :
    Has E (both j (respectsAbove i j F O N D₁ φ e x y)
      (respectsAbove i j F O N D₁ φ e y x)) w ↔
      Has E (similar i j O N D₁ (call (Name i F) (Name i O) e x) (call (Name i F) (Name i O) e y)) w := by
  let p := q.liftedAt x₀ y₀
  let u := q.liftedAt y₀ x₀
  let s := q.target
  refine (paired p u w₀).trans ⟨?_, fun h =>
    ⟨q.carried x₀ y₀ w₀ h,q.carried y₀ x₀ w₀ (s.sym (q.map x₀) (q.map y₀) w₀ h)⟩⟩
  intro h
  refine (s.extension (q.map x₀) (q.map y₀) w₀).mpr ?_
  intro Y L m v z r v₀ e₀ z₀
  let t' := q.pull r
  let a₀ := x₀.pull r
  let b₀ := y₀.pull r
  exact ⟨t'.spreadOne a₀ b₀ z₀ v₀ (p.move r (w₀.pull r) v₀ e₀ (h.1.pull r)),
    t'.spreadOne b₀ a₀ z₀ v₀ (u.move r (w₀.pull r) v₀ e₀ (h.2.pull r))⟩

end Turn

def AtPairs (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (e x y : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b : Obj Y⦄,
    Arrow L E m → TermAt L a (Ix i F x ∘ m) → TermAt L b (Ix i F y ∘ m) →
    Synced L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m)
      (e ∘ m) (below i (F ∘ m) (x ∘ m) a) (below i (F ∘ m) (y ∘ m) b)

namespace Turn
variable (q : Turn E i l j F O M N D₀ D₁ π φ e)
include q

theorem exchangePairs [Deep l] [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    AtPairs E i l j F O M N D₀ D₁ π e y x := by
  intro Y L m a b r a₀ b₀
  let u := q.source.pull r
  exact (q.pull r).interchange (u.sub (x₀.pull r) b₀) (u.sub (y₀.pull r) a₀) (h r b₀ a₀)

variable (k : Reserved E l j M N π)
include k

theorem absorb [Deep j] [Deep l] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Moves E M N π i l j (Ix i F x) (admitted i l F M D₀ x y) (admittedAbove i j F O N D₁ e x y) := by
  refine ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a r a₀
  let u := q.source.pull r
  exact (q.pull r).migrate (k.pull r) (u.sub (x₀.pull r) a₀) (y₀.pull r)
    fun t' b₀ => h (r.comp t') (a₀.pull t') b₀

theorem oneSide [Deep j] [Deep l] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Kept E M N π l j (respects i l F M D₀ x y) (respectsAbove i j F O N D₁ φ e x y) :=
  k.pledgeAt (q.tracks x₀) (q.absorb k x₀ y₀ h) q.source.width

theorem assemble [Deep i] [Deep j] [Deep l] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Synced E i l j F O M N D₀ D₁ π e x y := by
  let p := q.oneSide k x₀ y₀ h
  let u := q.oneSide k y₀ x₀ (q.exchangePairs x₀ y₀ h)
  exact q.view.revise (q.view.combine p u)
    (q.source.similarAt x₀ y₀) (q.target.similarAt (q.map x₀) (q.map y₀))
    (fun r w₀ => (q.source.pull r).byTerms (x₀.pull r) (y₀.pull r) w₀)
    (fun r w₀ => (q.pull r).full (x₀.pull r) (y₀.pull r) w₀)

end Turn

def mirror (i l j : Nat) (F O : Obj X) (M N : Room X) (D₀ D₁ : Grid X)
    (π : Place.Row X) (e : Obj X) : Grid X :=
  fun q x y => testReading j N π (similar i l F M D₀ (hold x) (hold y))
    (similar i j O N D₁
      (call (Name i F) (Name i O) e (hold x))
      (call (Name i F) (Name i O) e (hold y))) q

omit [Book] [WithTrees] in
theorem pointwise (i l j : Nat) (F O : Obj X) (M N : Room X) (D₀ D₁ : Grid X)
    (π : Place.Row X) (e x y : Obj X) :
    onName (premises (mirror i l j F O M N D₀ D₁ π e) x) y =
      testReading j N π (similar i l F M D₀ x y)
        (similar i j O N D₁ (call (Name i F) (Name i O) e x)
          (call (Name i F) (Name i O) e y)) := by
  funext q
  unfold onName atW premises Place.right mirror
  apply localTest <;> rfl

omit [Book] [WithTrees] in
theorem mirrorAlong (i l j : Nat) (F O : Obj X) (M N : Room X) (D₀ D₁ : Grid X)
    (π : Place.Row X) (e : Obj X) (m : Y → X) :
    mirror i l j F O M N D₀ D₁ π e ∘ m =
      mirror i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m) (e ∘ m) := rfl

namespace Turn
variable (q : Turn E i l j F O M N D₀ D₁ π φ e)
include q

variable (k : Reserved E l j M N π)
include k

theorem reflective [Deep i] [Deep j] [Deep l] : Holds E i j F (mirror i l j F O M N D₀ D₁ π e) := by
  refine ⟨q.source.syntaxTy,?_⟩
  intro Y L m x y r x₀ y₀
  let p := q.pull r
  rw [mirrorAlong]
  rw [pointwise]
  exact (k.pull r).readable (p.source.similarAt x₀ y₀)
    (p.target.similarAt (p.map x₀) (p.map y₀))

theorem statement [Deep i] [Deep j] [Deep l] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Able E (onName (premises (mirror i l j F O M N D₀ D₁ π e) x) y) ↔
      Synced E i l j F O M N D₀ D₁ π e x y :=
  by
    rw [pointwise]
    exact k.translation (q.source.similarAt x₀ y₀) (q.target.similarAt (q.map x₀) (q.map y₀))

theorem equality [Deep l] [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Synced E i l j F O M N D₀ D₁ π e x y := by
  refine (q.statement k x₀ y₀).mp ((q.reflective k).descend x₀ y₀ ?_)
  intro Y L m x y r x₁ y₁ h
  let p := q.pull r
  let c := k.pull r
  rw [mirrorAlong]
  refine (p.statement c x₁ y₁).mpr (p.assemble c x₁ y₁ ?_)
  intro Z K n a b u a₁ b₁
  let d' := p.pull u
  let a' := d'.source.sub (x₁.pull u) a₁
  let b' := d'.source.sub (y₁.pull u) b₁
  apply (d'.statement (c.pull u) a' b').mp
  let r₀ := h u a₁ b₁
  rw [mirrorAlong] at r₀
  exact r₀

theorem membership [Deep j] [Deep l] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    ContainsImage E i l j F O M N D₀ D₁ π e x y := by
  refine q.migrate k x₀ y₀ ?_
  intro Y L m b r b₀
  let c := q.pull r
  exact c.equality (k.pull r) (x₀.pull r) (c.source.sub (y₀.pull r) b₀)

end Turn

end

end VTree.Horizontal

end

section
/-! Same-level bounded transport, adapting Lower.Quantified and Lower.Portable.
The quantifier case asks for the original child after the new member is given. -/
variable {W D S R A B x y u v a b f g t : Obj X}
variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree.Horizontal
variable {I : Obj X}
open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}
variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}
variable {G H : Grid X}

def oldTrial (i j : Nat) (F O : Obj X) (D₁ : Grid X) (φ e x : Obj X) (H : Grid X) :=
  guardPair j (exposed i F O D₁ φ x) (fun r a => H r (val (Name i F r) (Name i O r) (e r) (val (Ix i F x r) (Name i F r) (child i F x r) a)))

namespace Turn
variable (q : Turn E i l j F O M N D₀ D₁ π φ e)
variable (p : Statement E i j O N D₁ H)
include q p

theorem oldFields [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (oldTrial i j F O D₁ φ e x H) := by
  refine (q.tracks x₀).second.guarded q.target.site ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a r a₀
  let z := q.pull r
  exact p.dataAt.item r (z.map (z.source.sub (x₀.pull r) a₀))

theorem byField [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (g : Has E (someAt N (Ix i F x) (oldTrial i j F O D₁ φ e x H)) w) :
    Has E (find i j O N D₁ (call (Name i F) (Name i O) e x) H) w := by
  refine (q.oldFields p x₀).obtainSome q.target.site (p.belowAt (q.map x₀)) w₀ g ?_
  intro Y L m v a r v₀ _ a₀ h
  let z := q.pull r
  let u := p.pull r
  let x' := x₀.pull r
  let y := z.map (z.source.sub x' a₀)
  let c := (paired (z.visibleMap x' a₀).after (u.dataAt.part y) v₀).mp h
  exact u.give (z.map x') v₀ y (z.send x' v₀ a₀ c.1) c.2

theorem toField [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (g : Has E (find i j O N D₁ (call (Name i F) (Name i O) e x) H) w) :
    Has E (someAt N (Ix i F x) (oldTrial i j F O D₁ φ e x H)) w := by
  let r := q.oldFields p x₀
  let t := r.anyRow q.target.site
  refine p.useAt (q.map x₀) w₀ t g ?_
  intro Y L m v y f v₀ _ y₀ d h
  let s := q.pull f
  refine s.viaOld (x₀.pull f) y₀ v₀ (t.pull f) d ?_
  intro Z K n u a k u₀ δ a₀ b z
  let φ := f.comp k
  let p' := p.pull φ
  let s' := q.pull φ
  let y' := s'.map (s'.source.sub (x₀.pull φ) a₀)
  let g' := (p.dataAt.item f y₀).move k (v₀.pull k) u₀ δ (h.pull k)
  let c := p.same φ (y₀.pull k) y' u₀ z g'
  exact (r.pull φ).witness s'.target.site u₀ a₀
    ((paired (s'.visibleMap (x₀.pull φ) a₀).after (p'.dataAt.part y') u₀).mpr ⟨b,c⟩)

end Turn

namespace Turn
variable (q : Turn E i l j F O M N D₀ D₁ π φ e)
variable (p : Statement E i j O N D₁ H)
variable (z : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
  TermAt L y (Name i (F ∘ m)) → Kept L (M.to m) (N.to m) (π ∘ m) l j
    (Place.right (G ∘ m) y) (Place.right (H ∘ m) (call (Name i (F ∘ m)) (Name i (O ∘ m)) (e ∘ m) y)))
include q z

theorem moving [Layered.Fits j] [Deep i] [Layered.Fits l] (r : Reserved E l j M N π) (x₀ : TermAt E x (Name i F)) :
    Moves E M N π i l j (Ix i F x) (screened i l F D₀ x G)
      (oldTrial i j F O D₁ φ e x H) := by
  refine ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a f a₀
  let t := q.pull f
  let y := x₀.pull f
  exact (r.pull f).combine (t.visibleMap y a₀) (z f (t.source.sub y a₀))

include p
theorem existsKept [Deep j] [Deep l] [Deep i] (r : Reserved E l j M N π) (x₀ : TermAt E x (Name i F)) :
    Kept E M N π l j (find i l F M D₀ x G)
      (find i j O N D₁ (call (Name i F) (Name i O) e x) H) := by
  let k := r.someRow (q.moving z r x₀) q.source.width
  refine ⟨k.before,p.belowAt (q.map x₀),?_⟩
  intro Y L m w f w₀
  let t := q.pull f
  let y := x₀.pull f
  let p' := p.pull f
  exact (k.agrees f w₀).trans ⟨t.byField p' y w₀,t.toField p' y w₀⟩

end Turn

open Bounded (Code Env change semantics openAt shiftOpen entry)

variable {k : Nat} {ρ σ : Fin k → Obj X}

def image (i : Nat) (F O e : Obj X) (ρ : Fin k → Obj X) : Fin k → Obj X := fun a => call (Name i F) (Name i O) e (ρ a)
omit [Book] [WithTrees] in
theorem imageChange (i : Nat) (F O e : Obj X) (ρ : Fin k → Obj X) (m : Y → X) :
    change (image i F O e ρ) m = image i (F ∘ m) (O ∘ m) (e ∘ m) (change ρ m) := rfl
omit [Book] [WithTrees] in
theorem imageCons (i : Nat) (F O e x : Obj X) (ρ : Fin k → Obj X) :
    image i F O e (SetLogic.cons x ρ) = SetLogic.cons (call (Name i F) (Name i O) e x) (image i F O e ρ) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem atImageEnv [Deep i] (h : Env E i F ρ) (q : Turn E i l j F O M N D₀ D₁ π φ e) :
    Env E i O (image i F O e ρ) := fun a => q.map (h a)

def Portable (i l j : Nat) (A : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {F O : Obj X} {M N : Room X} {D₀ D₁ : Grid X}
    {π : Place.Row X} {φ e : Obj X} {ρ : Fin k → Obj X},
    Turn E i l j F O M N D₀ D₁ π φ e → Reserved E l j M N π → Env E i F ρ →
    Kept E M N π l j (Bounded.val i l F M D₀ A ρ) (Bounded.val i j O N D₁ A (image i F O e ρ))

theorem Portable.witness [Deep l] [Deep j] [Deep i] {A : Code (k+1)} (h : Portable i l j A) (y : Fin k) :
    Portable i l j (.seek y A) := by
  intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
  let v := (semantics q.target A).scope (atImageEnv ρ₀ q)
  refine q.existsKept (G:=openAt i l F M D₀ A ρ)
    (H:=openAt i j O N D₁ A (image i F O e ρ)) v ?_ r (ρ₀ y)
  intro Y L m a u a₀
  rw [Bounded.shiftOpen,Bounded.shiftOpen,Bounded.entry,Bounded.entry,imageChange,← imageCons]
  exact h (q.pull u) (r.pull u) ((ρ₀.pull u).more a₀)

theorem portable (i l j : Nat) [Deep i] [Deep l] [Deep j] (A : Code k) : Portable i l j A := by
  induction A with
  | mem x y =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact q.membership r (ρ₀ x) (ρ₀ y)
  | deny _ h =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact r.negate (h q r ρ₀)
  | meet _ _ h g =>
    intro X E F O M N D₀ D₁ π φ e ρ q r ρ₀
    exact r.combine (h q r ρ₀) (g q r ρ₀)
  | seek y _ h => exact h.witness y

end VTree.Horizontal

end

end Annotated.Layered.Mahlo

/-! Construct a set name in the outer field. It is transitive and contains the
parameters at every successor. It retains the original registration table, with no
claim here that all reflection axioms hold. -/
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
variable {W V A C : Obj X}

structure TransitiveDomain (E : Base X) (i j : Nat) (F : Obj X) (N : Room X)
    (D : Grid X) (u : Obj X) (ρ : Fin k → Obj X) : Prop where
  typed : TermAt E u (Name i F)
  contains : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (N.to m) v → ∀ n,
      Has L (member i j (F ∘ m) (N.to m) (D ∘ m) (ρ n ∘ m) (u ∘ m)) v
  transitive : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x y : Obj Y},
    Arrow L E m → Here L (N.to m) v → TermAt L x (Name i (F ∘ m)) →
    TermAt L y (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) y (u ∘ m)) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x y) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x (u ∘ m)) v

theorem House.bundle [Deep i] [Deep j] (s : Sense E i j F N D) (on₀ : Lit E F N D z)
    (b₀ : Branches E i W V A C F) (h : Env E i F ρ)
    (a₀ : ∀ v, Hull.Has E (Name i F) W A (ρ v)) :
    TransitiveDomain E i j F N D (plainFamily i F z W A) ρ := by
  refine ⟨(occupants s on₀ b₀).code,?_,?_⟩
  · intro Y L m v r v₀ n
    obtain ⟨x,x₀,e⟩ := a₀ n
    rw [familyAlong]
    exact enter (s.pull r) (on₀.pull r) (b₀.pull r) ((h n).pull r) v₀ ⟨_,x₀.pull r,e.pull r⟩
  · intro Y L m v x y r v₀ x₀ y₀
    rw [familyAlong]
    exact transitive (s.pull r) (on₀.pull r) (b₀.pull r) x₀ y₀ v₀

def domain (i : Nat) (M : Room X) (W A : Obj X) :=
  plainFamily i (localNames i M) (topGate i M) W A

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered
