module

public import IIR.Search.Admissibility

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}
open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.StableTest.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Deep i]
variable [Recipes] [WithTrees]

section
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
variable [BottomRoom]

section
omit [BottomRoom] [WithTrees] in
theorem fits (t₀ : U₀.active i E t) :
    Mahlo.Place.Fits E (R.place i U₀) (i+1) (right R.deck t) := by
  intro Y L m v f v₀
  exact (s.reads f (t₀.pull f) v₀).form

theorem atTable (t₀ : U₀.active i E t) (p₀ : U₀.live i E p) :
    Has E (right R.deck t) (U₀.pack i p) ↔ U₀.forces i E H t p :=
  (s.truth t₀ (s.point p₀)).trans (s.signs p₀ t₀ false)

theorem goes (t₀ : U₀.active i E t) :
    Mahlo.Place.Travels E (R.place i U₀) (right R.deck t) := by
  intro Y L m u v f u₀ v₀ e a
  let d := s.pull f
  let x := t₀.pull f
  have w := (d.truth x u₀).mp a
  exact (d.truth x v₀).mpr
    ((d.proof.grows.increment d.proof.lang false x).step (.refl L) (d.allowed u₀)
      (d.allowed v₀) ((d.links u₀ v₀).mp e) w)

end

section
theorem denial (t₀ : U₀.active i E t) (w₀ : U₀.valid i E w) :
    Has E (Mahlo.Place.no (R.place i U₀) (right R.deck t)) w ↔
    U₀.done i E H (U₀.add i (U₀.table i w) true t) := by
  let b := s.proof.lang.board
  let p₀ := s.allowed w₀
  constructor
  · intro a
    let e := b.extend p₀ true t₀
    let v := s.arrive w₀ e (b.follows p₀ true t₀)
    let q := b.extend e false t₀
    let u := (b.follows e false t₀).left (.refl _) t₀ (b.includes p₀ true t₀)
    let g := s.proof.clash q t₀ u (b.includes e false t₀)
    exact (s.halted e).mp (s.site.refute (s.fits t₀) w₀ a (s.point e) v ((s.atTable t₀ e).mpr g))
  · intro a
    refine s.site.dismiss (s.fits t₀) w₀ ?_
    intro Y L m v f v₀ e z
    let d := s.pull f
    let x := t₀.pull f
    let y := d.allowed v₀
    let k := s.proof.grows.increment s.proof.lang true t₀
    have g := k.step f (p₀.pull f) y ((d.links (w₀.pull f) v₀).mp e)
      (Claim.Real.further k.real p₀ a f)
    exact (d.halts v₀).mpr (d.proof.cut y x g ((d.truth x v₀).mp z))

theorem denialAt (t₀ : U₀.active i E t) (p₀ : U₀.live i E p) :
    Has E (Mahlo.Place.no (R.place i U₀) (right R.deck t)) (U₀.pack i p) ↔
      U₀.done i E H (U₀.add i p true t) :=
  (s.denial t₀ (s.point p₀)).trans (s.signs p₀ t₀ true)

end

section
theorem fixed (t₀ : U₀.active i E t) :
    Fixed E (R.place i U₀) (i+1) (right R.deck t) := by
  refine ⟨s.fits t₀,s.goes t₀,?_⟩
  intro Y L m w f w₀ h
  let d := s.pull f
  let b := d.proof.lang.board
  let p₀ := d.allowed w₀
  let x := t₀.pull f
  let e := b.extend p₀ false x
  let v := d.arrive w₀ e (b.follows p₀ false x)
  have a := (d.denialAt x e).mpr (d.proof.reflexive x (.refl _) p₀)
  exact (d.truth x w₀).mpr ((d.halted e).mp
    (d.site.refute (d.site.fitsNo (d.fits x)) w₀ h (d.point e) v a))

theorem batch : Batch E (R.place i U₀) (i+1) (i+1) (U₀.Formulas i) R.deck :=
  ⟨s.proof.lang.formulas,fun f t₀ => (s.pull f).fixed t₀⟩

end

end Shows

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

theorem projectOne (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (s : U₀.tag i t false E) (v : U₀.done i E H (U₀.add i p true t))
    (x₀ : TermAt E x (U₀.interval i t)) : U₀.forces i E H (U₀.kid i t x) p := by
  let b := h.lang.board
  let z := h.lang.child t₀ x₀
  let y := b.extend p₀ false z
  let a := b.extend y false t₀
  let d := (b.follows y false t₀).right (.refl _) z (b.includes p₀ false z)
  let e := b.extend a true z
  let u := (b.follows a true z).right (.refl _) z d
  refine h.cut y t₀ (h.monotone (b.extend p₀ true t₀) (b.extend y true t₀)
    (b.keep p₀ y (b.follows p₀ false z) true t₀) v) ?_
  exact h.negative a t₀ (b.includes y false t₀) s x₀
    (h.clash e z (b.includes a true z) u)

theorem gatherAll (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (s : (U₀.requireAll i H p).here E t) :
    U₀.done i E H (U₀.add i p true t) :=
  let b := h.lang.board
  let y := b.extend p₀ true t₀
  let v := h.preserved t₀
  h.fromAbove y t₀ (b.includes p₀ true t₀) (v.step (.refl _) p₀ y (b.follows p₀ true t₀) s)

end Certified

section
namespace Alphabet
variable (U₀ : Alphabet X)
def resultOn (i : Nat) (H : Test X) (p : Desk X) : Test X :=
  ⟨fun L m x => (U₀.to m).forces i L (H.to m) x (p.to m)⟩

def followsAll (i : Nat) (E : Base X) (H : Test X) (p : Desk X) (I f : Obj X) :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃x : Obj Y⦄, Arrow L E m →
    TermAt L x (Slots i U₀.C I ∘ m) →
    (U₀.to m).forces i L (H.to m)
      (call (Slots i U₀.C I ∘ m) (U₀.Formulas i ∘ m) (f ∘ m) x) (p.to m)
end Alphabet
namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
omit [BottomRoom] in
theorem resultReal (p₀ : U₀.live i E p) :
    Test.Real E (i+1) (U₀.Formulas i) (U₀.resultOn i H p) :=
  fun g x₀ => h.real g ((h.lang.board.pull g).extend (p₀.pull g) false x₀)

omit [BottomRoom] in
theorem replaceResult (p₀ : U₀.live i E p) (e : EqAt E x y (U₀.Formulas i))
    (z : U₀.forces i E H x p) : U₀.forces i E H y p :=
  let a := h.lang.formulas
  Test.Real.transport (F := U₀.resultOn i H p) (h.resultReal p₀) a e.first e.second (Coin.ofEq a e.first e) z
end Certified

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

theorem nodeLaw (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A)
    (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i))) :
    U₀.done i E H (U₀.add i p true (U₀.composite i a I f)) ↔
    U₀.followsAll i E H p I f := by
  let t₀ := h.lang.comp a₀ v₀ f₀
  let c := h.lang.compFlag a₀ v₀ f₀
  let n := Coin.ofEq (bit E) c.first c
  constructor
  · intro s Y L m x g x₀
    let d := h.pull g
    let u := d.lang.compWidth (a₀.pull g) (v₀.pull g) (f₀.pull g)
    let e := d.lang.compChild (a₀.pull g) (v₀.pull g) (f₀.pull g) x₀
    have z := h.further (h.lang.board.extend p₀ true t₀) s g
    exact d.replaceResult (p₀.pull g) e
      (d.projectOne (p₀.pull g) (t₀.pull g) (Coin.pull n g) z (x₀.conv u.rev))
  · intro s
    refine h.gatherAll p₀ t₀ ⟨n,?_⟩
    intro Y L m x g x₀
    let d := h.pull g
    let u := d.lang.compWidth (a₀.pull g) (v₀.pull g) (f₀.pull g)
    let e := d.lang.compChild (a₀.pull g) (v₀.pull g) (f₀.pull g) (x₀.conv u)
    exact d.replaceResult (p₀.pull g) e.rev (s g (x₀.conv u))

end Certified

section
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
open Annotated.Layered.StableTest.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)

section
/-- A single available width equipped with a split map to the booleans.
    Its distinguished letter is also used as a dummy label on compound nodes. -/
structure Connectives (X : Type) [Book] where
  unit : Obj X
  shape : Obj X
  project : Family X
  select : Family X

namespace Connectives
variable (d : Connectives X)
def to (m : Y → X) : Connectives Y :=
  ⟨d.unit ∘ m,d.shape ∘ m,rebase d.project m,rebase d.select m⟩

def branch (i : Nat) (U₀ : Alphabet X) (x y : Obj X) : Family X :=
  constCase (i+1) (U₀.Formulas i ∘ Prod.fst) (x ∘ Prod.fst) (y ∘ Prod.fst) d.project

def pair (i : Nat) (U₀ : Alphabet X) (x y : Obj X) :=
  funOf (Slots i U₀.C d.shape) (U₀.Formulas i) (d.branch i U₀ x y)

def negative (i : Nat) (U₀ : Alphabet X) (x : Obj X) :=
  U₀.composite i d.unit d.shape (d.pair i U₀ x x)

def allOf (i : Nat) (U₀ : Alphabet X) (I f : Obj X) :=
  d.negative i U₀ (U₀.composite i d.unit I f)

def ops (i : Nat) (U₀ : Alphabet X) : StableTest.Width.Ops X :=
  ⟨U₀.atom i d.unit,fun z x => d.negative i U₀ (K x) z,
    fun z x y => d.allOf i U₀ d.shape (d.pair i U₀ (K x) (K y)) z,
    fun z I f => d.allOf i U₀ (K I) (K f) z⟩
end Connectives
structure Defined (E : Base X) (i : Nat) (U₀ : Alphabet X) (d : Connectives X)
    [WithComputation] [Deep i] : Prop where
  lang : Language E i U₀
  letter : TermAt E d.unit U₀.A
  size : TermAt E d.shape (Marks i U₀.C)
  split : Split (slotsAt lang.content size) (bit E) d.project d.select

end

section
variable {d : Connectives X}
namespace Defined
variable (c : Defined E i U₀ d)
include c

section
omit [WithTrees] [Recipes] in
theorem pull (e : Arrow L E m) : Defined L i (U₀.to m) (d.to m) :=
  ⟨c.lang.pull e,c.letter.pull e,c.size.pull e,c.split.pull e⟩

omit [WithTrees] [Recipes] in
theorem slots : Form E (Slots i U₀.C d.shape) (i+1) := slotsAt c.lang.content c.size

theorem branch (x₀ : U₀.active i E x) (y₀ : U₀.active i E y) :
    TermAt c.slots.bind (d.branch i U₀ x y) (U₀.Formulas i ∘ Prod.fst) :=
  constCaseAt (c.lang.formulas.wk c.slots.drop) (x₀.pull c.slots.drop)
    (y₀.pull c.slots.drop) c.split.value

theorem pair (x₀ : U₀.active i E x) (y₀ : U₀.active i E y) :
    TermAt E (d.pair i U₀ x y) (line (Slots i U₀.C d.shape) (U₀.Formulas i)) :=
  funLam c.slots c.lang.formulas (c.branch x₀ y₀)

theorem negative (x₀ : U₀.active i E x) : U₀.active i E (d.negative i U₀ x) :=
  c.lang.comp c.letter c.size (c.pair x₀ x₀)

theorem allOf (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i))) :
    U₀.active i E (d.allOf i U₀ I f) :=
  c.negative (c.lang.comp c.letter v₀ f₀)

theorem syntaxAt [BottomRoom] : StableTest.Width.Syntax E i U₀.C (U₀.Formulas i) (d.ops i U₀) :=
  ⟨c.lang.content,c.lang.formulas,c.lang.atom c.letter,fun g x₀ => (c.pull g).negative x₀,
    fun g x₀ y₀ => (c.pull g).allOf (c.size.pull g) ((c.pull g).pair x₀ y₀),
    fun g => (c.pull g).allOf⟩

end

section
theorem readPair (x₀ : U₀.active i E x) (y₀ : U₀.active i E y)
    (z₀ : TermAt E z (Slots i U₀.C d.shape)) :
    EqAt E (call (Slots i U₀.C d.shape) (U₀.Formulas i) (d.pair i U₀ x y) z)
      (constCase (i+1) (U₀.Formulas i) x y (plug d.project id z)) (U₀.Formulas i) :=
  beta c.slots (c.lang.formulas.wk c.slots.drop) (c.branch x₀ y₀) z₀

theorem chooseSide (x₀ : U₀.active i E x) (y₀ : U₀.active i E y) (k : Bool) :
    EqAt E (call (Slots i U₀.C d.shape) (U₀.Formulas i) (d.pair i U₀ x y)
      (plug d.select id (yesNo k))) (if k then x else y) (U₀.Formulas i) :=
  (c.readPair x₀ y₀ (c.split.give (.refl _) (bitYN E k))).thenEq
    (constCaseEq c.lang.formulas x₀ y₀ k (c.split.recover (.refl _) (bitYN E k)))

end

end Defined

end

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
open Annotated.Layered.StableTest.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}

omit [BottomRoom] in
theorem bothCases (p₀ : U₀.live i E p) (x₀ : U₀.active i E x) (y₀ : U₀.active i E y)
    (l : U₀.forces i E H x p) (r : U₀.forces i E H y p) (t₀ : Bit E t) :
    U₀.forces i E H (constCase (i+1) (U₀.Formulas i) x y t) p := by
  let q := bit E
  let a := h.lang.formulas
  let z := constCaseAt (a.wk q.drop) (x₀.pull q.drop) (y₀.pull q.drop) q.var
  obtain ⟨M,v⟩ := h.resultReal p₀ q.drop z
  have onBit (k : Bool) : Able E (fill M (yesNo k)) := by
    apply (v.read (insertOver (.refl E) q (bitYN E k))).mpr
    let u := constCaseEq a x₀ y₀ k (bitYN E k).same
    refine h.replaceResult p₀ u.rev ?_
    cases k
    · exact r
    · exact l
  obtain ⟨_,a₀⟩ := onBit true
  obtain ⟨_,b₀⟩ := onBit false
  exact (v.read (insertOver (.refl E) q t₀)).mp ⟨_,Tall.pigeonAt v.form a₀ b₀ t₀⟩

end Certified

end Annotated.Layered.Tableau
