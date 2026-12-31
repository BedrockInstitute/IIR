module

public import IIR.Sites.Relations

@[expose] public section

set_option autoImplicit false

section
/-! Transport inhabitation along an object equality, without assuming judgemental η
for arbitrary W-types. For judgementally equal open terms, replace the reading inside
double denial at each position reached. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

omit [Recipes] in
theorem Chart.exchange (s : Chart E i R₀) (p : Place.Fits E R₀ j P)
    (q : Place.Fits E R₀ l Q) (w₀ : Here E R₀ w)
    (e₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → (Has L (P ∘ m) v ↔ Has L (Q ∘ m) v)) :
    Has E (no R₀ P) w ↔ Has E (no R₀ Q) w :=
  ⟨fun h => s.dismiss q w₀ fun r v₀ u₀ m₀ =>
      (s.pull r).refute (p.pull r) (w₀.pull r) (h.pull r) v₀ u₀ ((e₀ r v₀).mpr m₀),
    fun h => s.dismiss p w₀ fun r v₀ u₀ m₀ =>
      (s.pull r).refute (q.pull r) (w₀.pull r) (h.pull r) v₀ u₀ ((e₀ r v₀).mp m₀)⟩

omit [Recipes] in
theorem Chart.exchangeBoth (s : Chart E i R₀) (p : Place.Fits E R₀ j P)
    (q : Place.Fits E R₀ l Q) (w₀ : Here E R₀ w)
    (e₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → (Has L (P ∘ m) v ↔ Has L (Q ∘ m) v)) :
    Has E (closedAt R₀ P) w ↔ Has E (closedAt R₀ Q) w :=
  s.exchange (s.fitsNo p) (s.fitsNo q) w₀ fun r v₀ =>
    (s.pull r).exchange (p.pull r) (q.pull r) v₀ fun u₀ => e₀ (r.comp u₀)

omit [Recipes] in
theorem Chart.edit (s : Chart E i R₀) (p : Place.Fits E R₀ j P)
    (q : Place.Fits E R₀ j Q) (w₀ : Here E R₀ w)
    (e₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (R₀.to m) v → Same L (atW (P ∘ m) v) (atW (Q ∘ m) v) j) :
    Has E (closedAt R₀ P) w ↔ Has E (closedAt R₀ Q) w :=
  s.exchangeBoth p q w₀ fun r v₀ =>
    ⟨fun z => z.byEq (e₀ r v₀),fun z => z.byEq (e₀ r v₀).rev⟩

omit [Recipes] in
theorem Fixed.reflectAt (p : Fixed E R₀ j P) (s : Site E i R₀) (w₀ : Here E R₀ w) :
    Has E (closedAt R₀ P) w ↔ Has E P w :=
  ⟨p.extract w₀,s.positive p.typed p.move w₀⟩
end Place

namespace ObjectTrees
variable {J : Family X}

omit [Recipes] in
theorem byPath [Layered.Fits i] [Layered.Fits j] (h : Form E A i) (p : Form h.bind J j)
    (x₀ : TermAt E x A) (y₀ : TermAt E y A) (e₀ : Able E (equate i A x y))
    (a₀ : Able E (fill J x)) : Able E (fill J y) := by
  obtain ⟨_,v₀⟩ := e₀
  obtain ⟨_,t₀⟩ := a₀.byEq (letType h p x₀).rev
  exact ⟨_,(Script.move h (chooseType h p) x₀ y₀ v₀ t₀).conv (letType h p y₀)⟩

omit [Recipes] in
theorem invert [Layered.Fits i] (h : Form E A i) (x₀ : TermAt E x A) (y₀ : TermAt E y A)
    (e₀ : Able E (equate i A x y)) : Able E (equate i A y x) :=
  byPath h (idForm (h.wk h.drop) h.var (x₀.pull h.drop)) x₀ y₀ e₀
    ⟨_,Script.reflexive h x₀⟩

omit [Recipes] in
theorem bothPaths [Layered.Fits j] [Layered.Fits i] (h : Form E A i) (p : Form h.bind J j)
    (x₀ : TermAt E x A) (y₀ : TermAt E y A) (e₀ : Able E (equate i A x y)) :
    Able E (fill J x) ↔ Able E (fill J y) :=
  ⟨byPath h p x₀ y₀ e₀,byPath h p y₀ x₀ (invert h x₀ y₀ e₀)⟩
end ObjectTrees

end Annotated.Layered.Mahlo

/-! Unfold name equality at arbitrary open terms. Obtain the judgemental equation on
the reconstructed W-tree and transport it back along internal identity. At each small
index the recursive term compares the two given children. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

def recursive (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  restrict i (i+1) (Ix i F x) (output i j F M) (Canopy.chain (see (i+1) (label i F) (span i F) (root i F x)) (Name i F) (output i j F M) (compute i j F M D) (tail i F x))
def cells (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  compareTo i j F M (Ix i F x) (recursive i j F M D x) y
def window (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  compareAt j M (Ix i F x) (Ix i F y) (lantern i F D x) (lantern i F D y) (cells i j F M D x y)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

omit [Recipes] s [WithTrees] in
theorem testPaths [Layered.Fits i] [Layered.Fits j] {A u : Obj X} (k : Form E A i)
    (s₀ : Site E j M) (w₀ : Here E M w) (y₀ : TermAt E y A)
    (t₀ : TermAt E u (line A (line A (family j M.pt)))) (x₀ : TermAt E x A) (z₀ : TermAt E z A)
    (e₀ : Able E (ObjectTrees.equate i A x z)) :
    Has E (closedAt M (testAt j M A (call A (line A (family j M.pt)) u x) y)) w ↔
    Has E (closedAt M (testAt j M A (call A (line A (family j M.pt)) u z) y)) w := by
  let r := k.drop
  let m := s₀.pull r
  let a := k.wk r
  let c := famTy m.points
  let g := use a (funSpace a c) (t₀.pull r) k.var
  have p : Place.Fits k.bind (M.to Prod.fst) j
      (testAt j (M.to Prod.fst) (next A)
        (call (next A) (line (next A) (family j (next M.pt))) (next u) Prod.snd) (next y)) := by
    intro Y L n v u₀ v₀
    exact mapType (m.points.wk u₀) ((use a c g (y₀.pull r)).pull u₀) v₀
  let d := ((m.stable p).levelAt (Nat.max_self _)).typed.use (w₀.pull r)
  exact ObjectTrees.bothPaths k d x₀ z₀ e₀

theorem linkedVia [Layered.Fits j] [Deep i] {u : Obj X} (t₀ : TermAt E u (line (Name i F) (output i j F M))) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (e₀ : Able E (ObjectTrees.equate (i+1) (Name i F) x z)) :
    Has E (readPair i j F M (call (Name i F) (output i j F M) u x) y) w ↔ Has E (readPair i j F M (call (Name i F) (output i j F M) u z) y) w := by
  exact testPaths s.namesTy s.site w₀ y₀ t₀ x₀ z₀ e₀

theorem goDown [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) :
    TermAt E (recursive i j F M D₀ x) (line (Ix i F x) (output i j F M)) := by
  let h := s.syntaxTy
  let p := spine h
  let a₀ := p.heading x₀
  exact s.restrictStep a₀ (compose (p.field a₀) s.namesTy s.outTy s.computeAt (p.familyBelow x₀))

theorem table [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Table E M i j (Ix i F x) (Ix i F y) (lantern i F D₀ x) (lantern i F D₀ y)
      (cells i j F M D₀ x y) :=
  s.pairedUp (size s.syntaxTy x₀) (gates s.syntaxTy x₀) (s.goDown x₀) y₀

omit [WithTrees] [Book] s in
theorem similarExpand (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :
    similar i j F M D x y =
    readPair i j F M (call (Name i F) (output i j F M) (compute i j F M D) x) y := rfl

theorem readAcross [Deep i] [Deep j] (h : TermAt E a (output i j F M))
    (k : TermAt E b (output i j F M)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (e : Able E (ObjectTrees.equate (j+1) (output i j F M) a b)) :
    Has E (readPair i j F M a y) w ↔ Has E (readPair i j F M b y) w := by
  let q := s.outTy
  let p := (s.pull q.drop).read q.var (y₀.pull q.drop)
  exact ObjectTrees.bothPaths q (p.typed.use (w₀.pull q.drop)) h k e

theorem unfoldPair [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔ Has E (window i j F M D₀ x y) w := by
  rw [similarExpand]
  let p := spine s.syntaxTy
  let z₀ := p.reconstruction x₀
  let k₀ := (s.table x₀ y₀).valid
  refine (s.readAcross (s.eval z₀) (s.eval x₀) y₀ w₀ (p.foldPath s.outTy s.step x₀)).symm.trans
    (Iff.trans ?_ (k₀.reflectAt s.site w₀))
  refine s.site.edit (s.readTest (s.eval z₀) y₀) k₀.typed w₀ ?_
  intro Y L m v r v₀
  exact (s.pull r).evalBeta ((p.heading x₀).pull r) ((p.familyBelow x₀).pull r)
    (y₀.pull r) v₀

theorem goDownBeta [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    EqAt E (call (Ix i F x) (output i j F M) (recursive i j F M D₀ x) a)
      (call (Name i F) (output i j F M) (compute i j F M D₀) (below i F x a)) (output i j F M) := by
  let h := s.syntaxTy
  let z₀ := size h x₀
  let c := timesForm z₀ (one E (i+1))
  let r := tailAt h x₀
  let n := spine h
  let e := composeDomain (spanBeta h (n.heading x₀)) s.namesTy s.outTy s.computeAt (n.familyBelow x₀)
  let e₀ := e.conv (funEq (n.field (n.heading x₀)) (spanBeta h (n.heading x₀)) s.outTy.same)
  let u₀ := Registry.plus (j := i+1) z₀ a₀
  let p := arrowEq s.namesTy s.outTy s.computeAt.same (s.sub x₀ a₀)
    (restrictBeta z₀ s.namesTy r a₀)
  let g := arrowEq c s.outTy e₀ u₀ u₀.same
  exact ((restrictBeta z₀ s.outTy e₀.first a₀).thenEq g).thenEq
    ((composeBeta c s.namesTy s.outTy s.computeAt r u₀).thenEq p.rev)

theorem matchChildren [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (a₀ : TermAt E a (Ix i F x)) (b₀ : TermAt E b (Ix i F y)) (w₀ : Here E M w) :
    Has E (Place.right (slice (cells i j F M D₀ x y) a) b) w ↔
      Has E (similar i j F M D₀ (below i F x a) (below i F y b)) w := by
  rw [similarExpand]
  let r := use (size s.syntaxTy x₀) s.outTy (s.goDown x₀) a₀
  let t₀ := s.sub y₀ b₀
  let h := arrowEq s.namesTy (famTy s.site.points) (s.goDownBeta x₀ a₀) t₀ t₀.same
  refine s.site.edit (s.readTest r t₀) (s.readTest (s.eval (s.sub x₀ a₀)) t₀) w₀ ?_
  intro Y L m v e v₀
  exact arrowEq (s.site.points.wk e) (univ L j) (h.pull e) v₀ v₀.same

end Sense
end VTree

end Annotated.Layered.Mahlo

/-! Membership uses relative existence. For the reverse comparison keep the same
orientation of the recursive equality for now. On either side the branch index may be
supplied at a later position. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

def visible (i : Nat) (F : Obj X) (D : Grid X) (x a : Obj X) := Place.right (lantern i F D x) a

def oriented (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (rev : Bool) (x y : Obj X) :=
  fun q => if rev then similar i j F M D y x q else similar i j F M D x y q

def checks (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (rev : Bool) (x y : Obj X) :
    Grid X :=
  fun q b => oriented i j F M D rev x (below i F y (hold b)) q

def lookupAt (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (rev : Bool) (x y : Obj X) :=
  someAt M (Ix i F y)
    (guardPair j (lantern i F D y) (checks i j F M D rev x y))

def memberPoint (i j : Nat) (F p : Word) (a : GridAt) (z : Word → Word)
    (D : GridAt) (x y : Word) : Word → Word :=
  lookupAt i j (hold F) (focus p a z) (fun _ => D) false (hold x) (hold y) ()

def member (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  fun q => memberPoint i j (F q) (M.pt q) (M.rel q) (M.stop q) (D q) (x q) (y q)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem visibleAt [Deep i] (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    Fixed E M j (visible i F D₀ x a) :=
  (s.lights x₀).part a₀

theorem orientedAt [Deep i] [Deep j] (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (oriented i j F M D₀ rev x y) := by
  cases rev
  · exact s.similarAt x₀ y₀
  · exact s.similarAt y₀ x₀

theorem testsAt [Deep j] [Deep i] (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E M i j (Ix i F y) (checks i j F M D₀ rev x y) :=
  ⟨size s.syntaxTy y₀,fun r b₀ =>
    (s.pull r).orientedAt rev (x₀.pull r) ((s.pull r).sub (y₀.pull r) b₀)⟩

theorem terms [Deep j] [Deep i] (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E M i j (Ix i F y)
      (guardPair j (lantern i F D₀ y) (checks i j F M D₀ rev x y)) :=
  (s.lights y₀).guarded s.site (s.testsAt rev x₀ y₀)

theorem lookup [Deep j] [Deep i] (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (lookupAt i j F M D₀ rev x y) :=
  ((s.terms rev x₀ y₀).anyRow s.site).levelAt (by have := s.width; omega)

theorem memberAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (member i j F M D₀ x y) := s.lookup false x₀ y₀

theorem offer [Deep j] [Deep i] {rev : Bool} (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (b₀ : TermAt E b (Ix i F y))
    (h : Has E (visible i F D₀ y b) w)
    (h₀ : Has E (oriented i j F M D₀ rev x (below i F y b)) w) :
    Has E (lookupAt i j F M D₀ rev x y) w :=
  (s.terms rev x₀ y₀).witness s.site w₀ b₀
    ((paired (s.visibleAt y₀ b₀) ((s.testsAt rev x₀ y₀).part b₀) w₀).mpr ⟨h,h₀⟩)

theorem seek [Deep j] [Deep i] {R₀ : Place.Row X} {rev : Bool} (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (r₀ : Fixed E M d R₀) (h : Has E (lookupAt i j F M D₀ rev x y) w)
    (u₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      TermAt L b (Ix i (F ∘ m) (y ∘ m)) →
      Has L (visible i (F ∘ m) (D₀ ∘ m) (y ∘ m) b) v →
      Has L (oriented i j (F ∘ m) (M.to m) (D₀ ∘ m) rev (x ∘ m)
        (below i (F ∘ m) (y ∘ m) b)) v → Has L (R₀ ∘ m) v) : Has E R₀ w := by
  refine (s.terms rev x₀ y₀).obtainSome s.site r₀ w₀ h ?_
  intro Y L m v b r v₀ z b₀ h₀
  let u := (paired ((s.lights y₀).item r b₀) ((s.testsAt rev x₀ y₀).item r b₀) v₀).mp h₀
  exact u₀ r v₀ z b₀ u.1 u.2

end Sense
end VTree

end Annotated.Layered.Mahlo

/-! Eliminate equality in either direction to obtain relative membership for each
visible child. Conversely, take witnesses at the given indices, allowing different
future positions on the two sides. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

def Matched (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (rev : Bool) (x y w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L a (Ix i (F ∘ m) (x ∘ m)) →
    Has L (visible i (F ∘ m) (D ∘ m) (x ∘ m) a) v →
    Has L (lookupAt i j (F ∘ m) (M.to m) (D ∘ m) rev
      (below i (F ∘ m) (x ∘ m) a) (y ∘ m)) v

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem forward [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w)
    (a₀ : TermAt E a (Ix i F x)) (r₀ : Has E (visible i F D₀ x a) w) :
    Has E (member i j F M D₀ (below i F x a) y) w := by
  let p := s.table x₀ y₀
  let p₀ := ((p.bothWays w₀).mp ((s.unfoldPair x₀ y₀ w₀).mp h)).1
  refine p.proceed (s.memberAt (s.sub x₀ a₀) y₀) w₀ p₀ a₀ r₀ ?_
  intro Y L m v b r v₀ _ b₀ f₀ t₀
  let u := s.pull r
  let z := u.matchChildren (x₀.pull r) (y₀.pull r) (a₀.pull r) b₀ v₀
  exact u.offer (rev := false) ((s.sub x₀ a₀).pull r) (y₀.pull r) v₀ b₀ f₀ (z.mp t₀)

theorem backward [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w)
    (b₀ : TermAt E b (Ix i F y)) (r₀ : Has E (visible i F D₀ y b) w) :
    Has E (lookupAt i j F M D₀ true (below i F y b) x) w := by
  let p := s.table x₀ y₀
  let p₀ := ((p.bothWays w₀).mp ((s.unfoldPair x₀ y₀ w₀).mp h)).2
  refine p.switch.proceed (s.lookup true (s.sub y₀ b₀) x₀) w₀ p₀ b₀ r₀ ?_
  intro Y L m v a r v₀ _ a₀ f₀ t₀
  let u := s.pull r
  let z := u.matchChildren (x₀.pull r) (y₀.pull r) a₀ (b₀.pull r) v₀
  exact u.offer (rev := true) ((s.sub y₀ b₀).pull r) (x₀.pull r) v₀ a₀ f₀ (z.mp t₀)

end Sense
end VTree
end Annotated.Layered.Mahlo

end

namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}
variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree
variable {I : Obj X}
open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

omit [Recipes] [WithTrees] in
theorem chooseBelow [Layered.Fits j] {I J : Obj X} {G H : Grid X} {C : Matrix X}
    (p : Table E M i j I J G H C) (a₀ : TermAt E a I)
    {d v : Obj Y} (r : Arrow L E m) (v₀ : Here L (M.to m) v) (b₀ : TermAt L d (J ∘ m))
    (gate : Has L (Place.right (H ∘ m) d) v)
    (link : Has L (Place.right (slice (C ∘ m) (a ∘ m)) d) v) :
    Has L (someAt M J (guardPair j H (slice C a)) ∘ m) v :=
  (p.pull r).chooseAt v₀ (a₀.pull r) b₀ gate link

omit [Book] [WithTrees] in
theorem mapBelow (i : Nat) (F x a : Obj X) (m : Y → X) :
    below i F x a ∘ m = below i (F ∘ m) (x ∘ m) (a ∘ m) := rfl

omit [Book] [WithTrees] in
theorem direct (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :
    oriented i j F M D false x y = similar i j F M D x y := rfl
omit [Book] [WithTrees] in
theorem reverseView (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :
    oriented i j F M D true x y = similar i j F M D y x := rfl

omit [Book] [WithTrees] in
theorem mapCells (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    cells i j F M D x y ∘ m =
      cells i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := rfl

omit [Recipes] [Book] [WithTrees] in
theorem mapTurn (C : Matrix X) (m : Y → X) :
    turn C ∘ m = turn (C ∘ m) := rfl

omit [Book] [WithTrees] in
theorem mapLantern (i : Nat) (F : Obj X) (D : Grid X) (x : Obj X) (m : Y → X) :
    lantern i F D x ∘ m = lantern i (F ∘ m) (D ∘ m) (x ∘ m) := rfl

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem leftChoice [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (a₀ : TermAt E a (Ix i F x))
    (h₁ : Has E (lookupAt i j F M D₀ false (below i F x a) y) w) :
    Has E (someAt M (Ix i F y)
      (guardPair j (lantern i F D₀ y) (slice (cells i j F M D₀ x y) a))) w := by
  let p := s.table x₀ y₀
  refine s.seek (rev := false) (s.sub x₀ a₀) y₀ w₀ (p.any a₀) h₁ ?_
  intro Z K n t b e t₀ _ b₀ f₀ e₀
  rw [direct, mapBelow] at e₀
  let g := (s.pull e).matchChildren (x₀.pull e) (y₀.pull e) (a₀.pull e) b₀ t₀
  exact chooseBelow p a₀ e t₀ b₀ f₀ (g.mpr e₀)

theorem rightChoice [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (b₀ : TermAt E b (Ix i F y))
    (h₂ : Has E (lookupAt i j F M D₀ true (below i F y b) x) w) :
    Has E (someAt M (Ix i F x)
      (guardPair j (lantern i F D₀ x) (slice (turn (cells i j F M D₀ x y)) b))) w := by
  let p := (s.table x₀ y₀).switch
  refine s.seek (rev := true) (s.sub y₀ b₀) x₀ w₀ (p.any b₀) h₂ ?_
  intro Z K n t a e t₀ _ a₀ f₀ e₀
  rw [reverseView, mapBelow] at e₀
  let g := (s.pull e).matchChildren (x₀.pull e) (y₀.pull e) a₀ (b₀.pull e) t₀
  exact chooseBelow p b₀ e t₀ a₀ f₀ (g.mpr e₀)

theorem fromChildren [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h₁ : Matched E i j F M D₀ false x y w)
    (h₂ : Matched E i j F M D₀ true y x w) :
    Has E (similar i j F M D₀ x y) w := by
  let p := s.table x₀ y₀
  refine (s.unfoldPair x₀ y₀ w₀).mpr ((p.bothWays w₀).mpr
    ⟨p.write w₀ ?_,p.switch.write w₀ ?_⟩)
  · intro Y L m v a r v₀ z a₀ u₀
    rw [mapCells, mapLantern]
    exact (s.pull r).leftChoice (x₀.pull r) (y₀.pull r) v₀ a₀ (h₁ r v₀ z a₀ u₀)
  · intro Y L m v b r v₀ z b₀ u₀
    rw [mapTurn, mapCells, mapLantern]
    exact (s.pull r).rightChoice (x₀.pull r) (y₀.pull r) v₀ b₀ (h₂ r v₀ z b₀ u₀)

theorem criterion [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔
    Matched E i j F M D₀ false x y w ∧ Matched E i j F M D₀ true y x w := by
  refine ⟨fun q => ⟨?_,?_⟩,fun q => s.fromChildren x₀ y₀ w₀ q.1 q.2⟩
  · intro Y L m v a r v₀ z a₀ u₀
    exact (s.pull r).forward (x₀.pull r) (y₀.pull r) v₀
      ((s.similarAt x₀ y₀).move r (w₀.pull r) v₀ z (q.pull r)) a₀ u₀
  · intro Y L m v b r v₀ z b₀ u₀
    exact (s.pull r).backward (x₀.pull r) (y₀.pull r) v₀
      ((s.similarAt x₀ y₀).move r (w₀.pull r) v₀ z (q.pull r)) b₀ u₀

end Sense

end VTree
end Annotated.Layered.Mahlo

/-! Induct on names using their own children. An object-level Π over positions makes
the induction hypothesis reusable at positions and indices chosen later in new
contexts. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {J : Predicate X} {H : Grid X}

theorem descendants [Layered.Fits l] [Deep i] (h : Form E F (i+1)) (p : Valid E i l F J)
    (x₀ : TermAt E x (Name i F))
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) →
      Hypotheses L i (F ∘ m) (J ∘ m) (Ix i (F ∘ m) y) (child i (F ∘ m) y) →
      Able L (onName (J ∘ m) y)) : Able E (onName J x) :=
  onActual h p x₀ step

def throughout (M : Room X) (H : Grid X) : Predicate X :=
  fun q y => pi (M.pt q) (H q y)

def Earlier (E : Base X) (i : Nat) (F : Obj X) (M : Room X) (x : Obj X)
    (H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄, Arrow L E m →
    Here L (M.to m) w → TermAt L a (Ix i (F ∘ m) (x ∘ m)) →
    Has L (Place.right (H ∘ m) (below i (F ∘ m) (x ∘ m) a)) w

omit [WithTrees] in
theorem Earlier.pull (p : Earlier E i F M x H) (r : Arrow L E m) :
    Earlier L i (F ∘ m) (M.to m) (x ∘ m) (H ∘ m) :=
  fun ⦃_ _ _ _ _⦄ e => p (r.comp e)

omit [WithTrees] in
theorem descendAt (x : Obj X)
    (p : Hypotheses E i F J (Ix i F x) (child i F x))
    {v : Obj Y} (r : Arrow L E m) (v₀ : TermAt L v (Ix i (F ∘ m) (x ∘ m))) :
    Able L (onName (J ∘ m) (below i (F ∘ m) (x ∘ m) v)) := by
  have c : child i F x ∘ m = child i (F ∘ m) (x ∘ m) := rfl
  have e : Ix i F x ∘ m = Ix i (F ∘ m) (x ∘ m) := rfl
  let w := p r v₀
  rw [c,e] at w
  exact w

theorem openMotive [Layered.Fits j] [Layered.Fits l] [Deep i] (h : Form E F (i+1)) (s : Site E j M)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
      TermAt L y (Name i (F ∘ m)) → Place.Fits L (M.to m) l (Place.right (H ∘ m) y)) (x₀ : TermAt E x (Name i F))
    (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
      Earlier L i (F ∘ m) (M.to m) y (H ∘ m) →
      Has L (Place.right (H ∘ m) y) v) :
    Has E (Place.right H x) w := by
  have r₀ : Valid E i (max j l) F (throughout M H) := by
    intro Y L m y r y₀
    let v₀ := s.pull r
    exact makePi v₀.points (inside v₀ (p r y₀))
  refine Able.atPoint s.points (inside s (p (GeneralIIR.Tight.Section.Arrow.refl E) x₀)) (descendants h r₀ x₀ ?_) w₀
  intro Y L m y r y₀ ih
  let q := s.pull r
  let a₀ := q.points
  let e := r.comp a₀.drop
  refine Able.all a₀ (inside q (p r y₀)) (step e (y₀.pull a₀.drop) a₀.var ?_)
  intro Z K n v a b₀ z₀ u₀
  let c := e.comp b₀
  let k := a₀.drop.comp b₀
  let h' := h.wk c
  let x' := y₀.pull k
  let t₀ := use (size h' x') (names h') (children h' x') u₀
  let ih₀ := descendAt y ih k u₀
  exact Able.atPoint (s.points.wk c) (inside (s.pull c) (p c t₀)) ih₀ z₀

theorem everyWorld [Layered.Fits l] [Layered.Fits j] [Deep i] (h : Form E F (i+1)) (s : Site E j M)
    (p : Batch E M (i+1) l (Name i F) H) (x₀ : TermAt E x (Name i F))
    (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
      Earlier L i (F ∘ m) (M.to m) y (H ∘ m) →
      Has L (Place.right (H ∘ m) y) v) :
    Has E (Place.right H x) w :=
  openMotive h s (H := H) (fun r y₀ => (p.item r y₀).typed) x₀ w₀ step

end VTree

end Annotated.Layered.Mahlo

/-! Prove reflexivity of name equality at all positions by induction on the left tree.
Each child is a member of its parent once its guard holds. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

def diagonal (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  fun q x => similar i j F M D (hold x) (hold x) q

theorem diagonalBatch [Deep i] [Deep j] :
    Batch E M (i+1) j (Name i F) (diagonal i j F M D₀) :=
  ⟨s.namesTy,fun r z => (s.pull r).similarAt z z⟩

theorem selfStep [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (diagonal i j F M D₀)) :
    Has E (similar i j F M D₀ x x) w := by
  refine s.fromChildren x₀ x₀ w₀ ?_ ?_
  · intro Y L m v a r v₀ _ a₀ k₀
    let z := x₀.pull r
    let u := s.pull r
    exact u.offer (rev := false) (u.sub z a₀) z v₀ a₀ k₀ (p r v₀ a₀)
  · intro Y L m v a r v₀ _ a₀ k₀
    let z := x₀.pull r
    let u := s.pull r
    exact u.offer (rev := true) (u.sub z a₀) z v₀ a₀ k₀ (p r v₀ a₀)

theorem self [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x x) w :=
  everyWorld s.syntaxTy s.site (H := diagonal i j F M D₀) s.diagonalBatch x₀ w₀
    fun r y₀ v₀ h => (s.pull r).selfStep y₀ v₀ h

theorem given [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a (Ix i F x)) (r₀ : Has E (visible i F D₀ x a) w) :
    Has E (member i j F M D₀ (below i F x a) x) w :=
  s.offer (rev := false) (s.sub x₀ a₀) x₀ w₀ a₀ r₀ (s.self (s.sub x₀ a₀) w₀)

theorem byMember [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (r₀ : Fixed E M l R₀)
    (h : Has E (member i j F M D₀ x y) w)
    (u₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      TermAt L b (Ix i (F ∘ m) (y ∘ m)) →
      Has L (visible i (F ∘ m) (D₀ ∘ m) (y ∘ m) b) v →
      Has L (similar i j (F ∘ m) (M.to m) (D₀ ∘ m) (x ∘ m)
        (below i (F ∘ m) (y ∘ m) b)) v → Has L (R₀ ∘ m) v) : Has E R₀ w :=
  s.seek (rev := false) x₀ y₀ w₀ r₀ h u₀

end Sense
end VTree

end Annotated.Layered.Mahlo

/-! Prove symmetry of name equality in the recursive direction of the original matrix.
Apply the induction hypothesis only upon reaching the corresponding left and right
children. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

def exchangeRow (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) : Grid X :=
  fun q y => arrowTo j M (similar i j F M D x (hold y))
      (similar i j F M D (hold y) x) q

def invertRows (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  fun q x => gather (Name i F) (exchangeRow i j F M D (hold x)) q

theorem exchangeAt [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) :
    Batch E M (i+1) j (Name i F) (exchangeRow i j F M D₀ x) :=
  ⟨s.namesTy,fun r y₀ =>
    let u := s.pull r
    let z := x₀.pull r
    u.site.arrow (u.similarAt z y₀) (u.similarAt y₀ z)⟩

theorem invertAt [Deep j] [Deep i] :
    Batch E M (i+1) (max (i+1) j) (Name i F) (invertRows i j F M D₀) :=
  ⟨s.namesTy,fun r y₀ => ((s.pull r).exchangeAt y₀).valid (s.site.pull r)⟩

theorem useSwap [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (u₀ : Has E (Place.right (invertRows i j F M D₀) x) w)
    (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w :=
  s.site.arrive (s.similarAt x₀ y₀) (s.similarAt y₀ x₀) w₀
    ((s.exchangeAt x₀).apply w₀ u₀ y₀) h

omit [Book] [WithTrees] s in
theorem lookupPull (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (rev : Bool)
    (x y : Obj X) (m : Y → X) :
    lookupAt i j F M D rev x y ∘ m =
      lookupAt i j (F ∘ m) (M.to m) (D ∘ m) rev (x ∘ m) (y ∘ m) := rfl

omit [Book] [WithTrees] s in
theorem invertPull (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    invertRows i j F M D ∘ m = invertRows i j (F ∘ m) (M.to m) (D ∘ m) := rfl

theorem swapAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Earlier E i F M x (invertRows i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w := by
  let k := (s.criterion x₀ y₀ w₀).mp h
  refine s.fromChildren y₀ x₀ w₀ ?_ ?_
  · intro Y L m v b r v₀ z b₀ g₀
    let u := s.pull r
    let c := u.sub (y₀.pull r) b₀
    refine u.seek (rev := true) c (x₀.pull r) v₀ (u.lookup false c (x₀.pull r))
      (k.2 r v₀ z b₀ g₀) ?_
    intro Z K n t a e t₀ _ a₀ f₀ h₀
    let r' := r.comp e
    let d' := s.pull r'
    let b' := c.pull e
    let x' := x₀.pull r'
    let g := p r' t₀ a₀
    rw [invertPull] at g
    rw [lookupPull]
    rw [reverseView] at h₀
    let j' := d'.useSwap (d'.sub x' a₀) b' t₀ g h₀
    exact d'.offer (rev := false) b' x' t₀ a₀ f₀ j'
  · intro Y L m v a r v₀ z a₀ g₀
    let u := s.pull r
    let c := u.sub (x₀.pull r) a₀
    refine u.seek (rev := false) c (y₀.pull r) v₀ (u.lookup true c (y₀.pull r))
      (k.1 r v₀ z a₀ g₀) ?_
    intro Z K n t b e t₀ _ b₀ f₀ h₀
    let r' := r.comp e
    let d' := s.pull r'
    let a' := c.pull e
    let y' := y₀.pull r'
    let g := p r' t₀ (a₀.pull e)
    rw [invertPull] at g
    have eq : below i (F ∘ m) (x ∘ m) a ∘ n =
        below i (F ∘ (m ∘ n)) (x ∘ (m ∘ n)) (a ∘ n) := mapBelow i (F ∘ m) (x ∘ m) a n
    rw [← eq] at g
    rw [lookupPull]
    rw [direct] at h₀
    let j' := d'.useSwap a' (d'.sub y' b₀) t₀ g h₀
    exact d'.offer (rev := true) a' y' t₀ b₀ f₀ j'

theorem exchangeStep [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (invertRows i j F M D₀)) :
    Has E (Place.right (invertRows i j F M D₀) x) w := by
  refine (s.exchangeAt x₀).bring w₀ ?_
  intro Y L m y r y₀
  let c := s.pull r
  let t₀ := x₀.pull r
  refine c.site.produce (c.similarAt t₀ y₀) (c.similarAt y₀ t₀) (w₀.pull r) ?_
  intro Z K n v e v₀ _ h
  let r' := r.comp e
  exact (s.pull r').swapAt (x₀.pull r') (y₀.pull e) v₀ (p.pull r') h

theorem sym [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w := by
  refine s.useSwap x₀ y₀ w₀ (everyWorld s.syntaxTy s.site s.invertAt x₀ w₀ ?_) h
  intro Y L m v w r v₀ c₀ e₀
  exact (s.pull r).exchangeStep v₀ c₀ e₀

end Sense
end VTree

end Annotated.Layered.Mahlo
