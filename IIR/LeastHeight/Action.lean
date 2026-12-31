module

public import IIR.LeastHeight.Output
public import IIR.LeastHeight.Syntax

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Alphabet
variable (U₀ : Alphabet X)
abbrev live (i : Nat) (E : Base X) (p : Desk X) := Opened E U₀.pt (U₀.Formulas i) p
abbrev active (i : Nat) (E : Base X) (x : Obj X) := TermAt E x (U₀.Formulas i)
abbrev extendsTo (i : Nat) (E : Base X) (p r : Desk X) := Ext E i U₀.pt (U₀.Formulas i) p r
abbrev represent (i : Nat) (E : Base X) (F : Claim X) := Claim.Real E i U₀.pt (U₀.Formulas i) F
abbrev add (i : Nat) (p : Desk X) (k : Bool) (x : Obj X) := p.added i (U₀.Formulas i) k x
abbrev mem (i : Nat) (E : Base X) (p : Desk X) (k : Bool) (x : Obj X) :=
  p.mentions E i (U₀.Formulas i) k x
def closes (i : Nat) (H : Test X) := Claim.unpack i U₀.pt (U₀.Formulas i) H
abbrev done (i : Nat) (E : Base X) (H : Test X) (p : Desk X) :=
  Derives E i U₀.pt (U₀.Formulas i) H p
end Alphabet

structure Certified (E : Base X) (i : Nat) (U₀ : Alphabet X) (H : Test X) [Low i] : Prop where
  lang : Language E i U₀
  core : System E i U₀.C U₀.pt (U₀.Formulas i) (U₀.rules i) H

theorem realize (h : Language E i U₀) : ∃ H, Certified E i U₀ H := by
  obtain ⟨_,q⟩ := complete h.board h.widths h.regular
  exact ⟨_,h,q⟩

namespace Certified
omit [WithTrees]
variable (h : Certified E i U₀ H)
include h

theorem pull (r : Arrow L E m) : Certified L i (U₀.to m) (H.to m) :=
  ⟨h.lang.pull r,h.core.pull r⟩

theorem real : U₀.represent i E (U₀.closes i H) :=
  fun r p => h.core.real r p
theorem atDesk (e : U₀.live i E p) : Say E i ((U₀.closes i H).onDesk p) :=
  h.real (.refl E) e
theorem further (e : U₀.live i E p) (v₀ : U₀.done i E H p) (r : Arrow L E m) :
    (U₀.to m).done i L (H.to m) (p.to m) :=
  h.core.further e v₀ r

theorem inspect (p₀ : U₀.live i E p) (z : U₀.done i E H p) :
    (U₀.action i (U₀.closes i H)).here E p := h.core.reduce p₀ z

theorem induction (g₀ : U₀.represent i E G)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
      (U₀.to m).live i L r → (U₀.to m).done i L (H.to m) r →
      ((U₀.to m).action i (((U₀.closes i H).meet G).to m)).here L r → G.run L m r)
    (p₀ : U₀.live i E p) (v₀ : U₀.done i E H p) : G.here E p :=
  h.core.induction g₀ step p₀ v₀
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
namespace Alphabet
variable (U₀ : Alphabet X)

abbrev tables (i : Nat) := Desk.Space i U₀.pt (U₀.Formulas i)
abbrev table (i : Nat) (w : Obj X) := Desk.read i U₀.pt (U₀.Formulas i) w
abbrev pack (i : Nat) (p : Desk X) := p.code i U₀.pt (U₀.Formulas i)
abbrev valid (i : Nat) (E : Base X) (w : Obj X) := TermAt E w (U₀.tables i)
def project (i : Nat) : Mahlo.Place.Row X := fun q x => (U₀.table i (K x)).pt q
abbrev forces (i : Nat) (E : Base X) (H : Test X) (t : Obj X) (p : Desk X) :=
  U₀.done i E H (U₀.add i p false t)
end Alphabet

structure Evaluation (X : Type) [Book] where
  rel : Grid X
  endAt : Mahlo.Place.Row X
  deck : Grid X

def Evaluation.to (R : Evaluation X) (m : Y → X) : Evaluation Y :=
  ⟨R.rel ∘ m,R.endAt ∘ m,R.deck ∘ m⟩

def Evaluation.place (R : Evaluation X) (i : Nat) (U₀ : Alphabet X) : Room X :=
  ⟨U₀.tables i,R.rel,R.endAt⟩

structure Shows (E : Base X) (i : Nat) (U₀ : Alphabet X) (H : Test X) (R : Evaluation X) [Low i] : Prop where
  proof : Certified E i U₀ H
  progress : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y}, Arrow L E m →
    (U₀.to m).valid i L u → (U₀.to m).valid i L v →
    States L i (cell (R.rel ∘ m) u v) (fun J n =>
      (U₀.to (m ∘ n)).extendsTo i J (((U₀.to m).table i u).to n) (((U₀.to m).table i v).to n))
  closes : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    (U₀.to m).valid i L w →
    States L i (atW (R.endAt ∘ m) w)
      (((U₀.to m).closes i (H.to m)).onDesk ((U₀.to m).table i w))
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t w : Obj Y}, Arrow L E m →
    (U₀.to m).active i L t → (U₀.to m).valid i L w →
    States L i (cell (R.deck ∘ m) t w) (fun J n =>
      (U₀.to (m ∘ n)).forces i J (H.to (m ∘ n)) (t ∘ n) (((U₀.to m).table i w).to n))

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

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
theorem resultReal (p₀ : U₀.live i E p) :
    Test.Real E i (U₀.Formulas i) (U₀.resultOn i H p) :=
  fun g x₀ => h.real g ((h.lang.board.pull g).extend (p₀.pull g) false x₀)

theorem replaceResult (p₀ : U₀.live i E p) (e : EqAt E x y (U₀.Formulas i))
    (z : U₀.forces i E H x p) : U₀.forces i E H y p :=
  let a := h.lang.formulas
  Test.Real.transport (F := U₀.resultOn i H p) (h.resultReal p₀) a e.first e.second (Coin.ofEq a e.first e) z
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)

theorem bothCases (p₀ : U₀.live i E p) (x₀ : U₀.active i E x) (y₀ : U₀.active i E y)
    (l : U₀.forces i E H x p) (r : U₀.forces i E H y p) (t₀ : Bit E t) :
    U₀.forces i E H (constCase i (U₀.Formulas i) x y t) p := by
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

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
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
  constCase i (U₀.Formulas i ∘ Prod.fst) (x ∘ Prod.fst) (y ∘ Prod.fst) d.project

def pair (i : Nat) (U₀ : Alphabet X) (x y : Obj X) :=
  funOf (Slots i U₀.C d.shape) (U₀.Formulas i) (d.branch i U₀ x y)

def negative (i : Nat) (U₀ : Alphabet X) (x : Obj X) :=
  U₀.composite i d.unit d.shape (d.pair i U₀ x x)

def allOf (i : Nat) (U₀ : Alphabet X) (I f : Obj X) :=
  d.negative i U₀ (U₀.composite i d.unit I f)

def ops (i : Nat) (U₀ : Alphabet X) : Ground.Width.Ops X :=
  ⟨U₀.atom i d.unit,fun z x => d.negative i U₀ (K x) z,
    fun z x y => d.allOf i U₀ d.shape (d.pair i U₀ (K x) (K y)) z,
    fun z I f => d.allOf i U₀ (K I) (K f) z⟩
end Connectives
structure Defined (E : Base X) (i : Nat) (U₀ : Alphabet X) (d : Connectives X)
    [WithComputation] [Low i] : Prop where
  lang : Language E i U₀
  letter : TermAt E d.unit U₀.A
  size : TermAt E d.shape (Marks i U₀.C)
  split : Split (slotsAt lang.content size) (bit E) d.project d.select

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}
namespace Defined
variable (c : Defined E i U₀ d)
include c
omit [WithTrees] [Recipes] in
theorem pull (e : Arrow L E m) : Defined L i (U₀.to m) (d.to m) :=
  ⟨c.lang.pull e,c.letter.pull e,c.size.pull e,c.split.pull e⟩

omit [WithTrees] [Recipes] in
theorem slots : Form E (Slots i U₀.C d.shape) i := slotsAt c.lang.content c.size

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

theorem syntaxAt : Ground.Width.Syntax E i U₀.C (U₀.Formulas i) (d.ops i U₀) :=
  ⟨c.lang.content,c.lang.formulas,c.lang.atom c.letter,fun g x₀ => (c.pull g).negative x₀,
    fun g x₀ y₀ => (c.pull g).allOf (c.size.pull g) ((c.pull g).pair x₀ y₀),
    fun g => (c.pull g).allOf⟩
end Defined

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}
namespace Defined
variable (c : Defined E i U₀ d)
include c
theorem readPair (x₀ : U₀.active i E x) (y₀ : U₀.active i E y)
    (z₀ : TermAt E z (Slots i U₀.C d.shape)) :
    EqAt E (call (Slots i U₀.C d.shape) (U₀.Formulas i) (d.pair i U₀ x y) z)
      (constCase i (U₀.Formulas i) x y (plug d.project id z)) (U₀.Formulas i) :=
  beta c.slots (c.lang.formulas.wk c.slots.drop) (c.branch x₀ y₀) z₀

theorem chooseSide (x₀ : U₀.active i E x) (y₀ : U₀.active i E y) (k : Bool) :
    EqAt E (call (Slots i U₀.C d.shape) (U₀.Formulas i) (d.pair i U₀ x y)
      (plug d.select id (yesNo k))) (if k then x else y) (U₀.Formulas i) :=
  (c.readPair x₀ y₀ (c.split.give (.refl _) (bitYN E k))).thenEq
    (constCaseEq c.lang.formulas x₀ y₀ k (c.split.recover (.refl _) (bitYN E k)))
end Defined

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}
theorem paired (c : Defined E i U₀ d) (p₀ : U₀.live i E p)
    (x₀ : U₀.active i E x) (y₀ : U₀.active i E y) :
    U₀.followsAll i E H p d.shape (d.pair i U₀ x y) ↔
      U₀.forces i E H x p ∧ U₀.forces i E H y p := by
  constructor
  · intro a
    exact ⟨h.replaceResult p₀ (c.chooseSide x₀ y₀ true)
        (a (.refl _) (c.split.give (.refl _) (trueBit E))),
      h.replaceResult p₀ (c.chooseSide x₀ y₀ false)
        (a (.refl _) (c.split.give (.refl _) (falseBit E)))⟩
  · intro v Y L m z f z₀
    let g := h.pull f
    let k := c.pull f
    let b := h.lang.board
    let a := h.further (b.extend p₀ false x₀) v.1 f
    let e := h.further (b.extend p₀ false y₀) v.2 f
    let u := k.readPair (x₀.pull f) (y₀.pull f) z₀
    exact g.replaceResult (p₀.pull f) u.rev (g.bothCases (p₀.pull f) (x₀.pull f)
      (y₀.pull f) a e (k.split.take (.refl _) z₀))
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

namespace Alphabet
variable (U₀ : Alphabet X)

def jointAt (i : Nat) (H : Test X) (t : Obj X) (k : Bool) (F : Claim X) (p : Desk X) : Claim X :=
  ⟨fun L m r => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n →
    (U₀.to (m ∘ n)).extendsTo i K (p.to (m ∘ n))
      ((U₀.to (m ∘ n)).add i (r.to n) k (t ∘ m ∘ n)) ∧ F.run K (m ∘ n) (r.to n) →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) (r.to n)⟩

def aim (i : Nat) (H : Test X) (t : Obj X) (k : Bool) (F : Claim X) : Claim X :=
  ⟨fun L m p => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃r : Desk Z⦄, Arrow K L n →
    (U₀.to (m ∘ n)).live i K r →
    (U₀.to (m ∘ n)).extendsTo i K (p.to n) ((U₀.to (m ∘ n)).add i r k (t ∘ m ∘ n)) →
    F.run K (m ∘ n) r → (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) r⟩

end Alphabet

structure Persistent (E : Base X) (i : Nat) (U₀ : Alphabet X) (F : Claim X) : Prop where
  real : U₀.represent i E F
  step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {p r : Desk Y}, Arrow L E m →
    (U₀.to m).live i L p → (U₀.to m).live i L r → (U₀.to m).extendsTo i L p r →
    F.run L m p → F.run L m r

omit [WithTrees] [WithComputation] [Low i] in
theorem Persistent.pull (s : Persistent E i U₀ F) (a : Arrow L E m) :
    Persistent L i (U₀.to m) (F.to m) :=
  ⟨Claim.Real.pull s.real a,fun d => s.step (a.comp d)⟩
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem aiming (g : U₀.represent i E F) (t₀ : U₀.active i E t) (k : Bool) :
    U₀.represent i E (U₀.aim i H t k F) := by
  intro Y L m p f p₀
  let a := h.pull f
  let b := a.lang.board
  have g₀ : (U₀.to m).represent i L
      ((U₀.to m).jointAt i (H.to m) (t ∘ m) k (F.to m) p) := by
    intro Z K n r e r₀
    let c := b.pull e
    let q := c.passage (p₀.pull e) (c.extend r₀ k (t₀.pull (f.comp e)))
    cases k <;> exact (q.pair (g (f.comp e) r₀)).arrow (a.real e r₀)
  refine (total b g₀).congr ?_
  intro Z J n e
  constructor
  · intro v W K o q u q₀ y w
    exact v u q₀ (.refl _) ⟨y,w⟩
  · intro v W K o q u q₀ T I z l y
    exact v (u.comp l) (q₀.pull l) y.1 y.2
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

namespace Alphabet
variable (U₀ : Alphabet X)
def requireAll (i : Nat) (H : Test X) (r : Desk X) : Test X :=
  ⟨fun L m t => (U₀.to m).tag i t false L ∧
    ∀ ⦃Z : Type⦄ ⦃J : Base Z⦄ ⦃n : Z → _⦄ ⦃x : Obj Z⦄, Arrow J L n →
      TermAt J x ((U₀.to m).interval i t ∘ n) →
      (U₀.to (m ∘ n)).done i J (H.to (m ∘ n))
        ((U₀.to (m ∘ n)).add i (r.to (m ∘ n)) false ((U₀.to (m ∘ n)).kid i (t ∘ n) x))⟩
def offerAt (i : Nat) (H : Test X) (r : Desk X) : Test X :=
  ⟨fun L m t => (U₀.to m).tag i t false L ∧
    ∃ x, TermAt L x ((U₀.to m).interval i t) ∧
      (U₀.to m).done i L (H.to m)
        ((U₀.to m).add i (r.to m) true ((U₀.to m).kid i t x))⟩
end Alphabet
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem requireAll (r₀ : U₀.live i E r) :
    Test.Real E i (U₀.Formulas i) (U₀.requireAll i H r) := by
  intro Y L m t f t₀
  let a := h.lang.pull f
  let w := a.interval t₀
  let d := f.comp w.drop
  let b := h.lang.pull d
  let z := b.child (t₀.pull w.drop) w.var
  let u := h.real d (b.board.extend (r₀.pull d) false z)
  exact (a.tag t₀ false).pair (Say.each w u (Nat.le_refl _))

theorem offerAt (r₀ : U₀.live i E r) :
    Test.Real E i (U₀.Formulas i) (U₀.offerAt i H r) := by
  intro Y L m t f t₀
  let a := h.lang.pull f
  let w := a.interval t₀
  let d := f.comp w.drop
  let b := h.lang.pull d
  let z := b.child (t₀.pull w.drop) w.var
  let u := h.real d (b.board.extend (r₀.pull d) true z)
  exact (a.tag t₀ false).pair (Say.reply w u (Nat.le_refl _))
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

namespace Alphabet
variable (U₀ : Alphabet X)

/-- Admissibility is uniform in substitutions and in the common context. -/
def cut (i : Nat) (H : Test X) : Test X :=
  ⟨fun L m t => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃r : Desk Z⦄, Arrow K L n →
    (U₀.to (m ∘ n)).live i K r →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) ((U₀.to (m ∘ n)).add i r true (t ∘ n)) →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) ((U₀.to (m ∘ n)).add i r false (t ∘ n)) →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) r⟩

def combine (i : Nat) (H : Test X) (t : Obj X) : Claim X :=
  ⟨fun L m p => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n))
      ((U₀.to (m ∘ n)).add i (p.to n) true (t ∘ m ∘ n)) ∧
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n))
      ((U₀.to (m ∘ n)).add i (p.to n) false (t ∘ m ∘ n)) →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) (p.to n)⟩
end Alphabet
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem cutReal : Test.Real E i (U₀.Formulas i) (U₀.cut i H) := by
  intro Y L m t f t₀
  let a := h.pull f
  let b := a.lang.board
  have g₀ : (U₀.to m).represent i L ((U₀.to m).combine i (H.to m) t) := by
    intro Z K n r e r₀
    let c := b.pull e
    let q := a.real e (c.extend r₀ true (t₀.pull e))
    let s := a.real e (c.extend r₀ false (t₀.pull e))
    exact (q.pair s).arrow (a.real e r₀)
  refine (total b g₀).congr ?_
  intro Z K n e
  constructor
  · intro v W J o p d p₀ y z
    exact v d p₀ (.refl _) ⟨y,z⟩
  · intro v W J o p d p₀ R A l c z
    exact v (d.comp c) (p₀.pull c) z.1 z.2
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
variable (p₀ : U₀.live i E p)
include p₀

theorem leaf (t : (U₀.terminal i).here E p) : U₀.done i E H p := by
  refine h.core.noPremise p₀ ?_
  intro G d
  let a := h.lang
  exact Claim.left (Claim.Real.either a.terminal (a.up d))
    (Claim.Real.either (a.down d) (a.cover d)) p₀ (Claim.left a.terminal (a.up d) p₀ t)

theorem positive (t₀ : U₀.active i E t) (u₀ : U₀.mem i E p true t) (e : U₀.tag i t false E)
    (z : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (U₀.interval i t ∘ m) →
      (U₀.to m).done i L (H.to m) ((U₀.to m).add i (p.to m) false ((U₀.to m).kid i (t ∘ m) x))) :
    U₀.done i E H p := by
  let a := h.lang
  let v := a.index t₀
  let k := a.interval t₀
  let y := a.pull k.drop
  let b := y.child (t₀.pull k.drop) k.var
  let w := y.board.extend (p₀.pull k.drop) false b
  refine h.core.eachPremise p₀ v w (z k.drop k.var) ?_
  intro G d l
  refine Claim.left (Claim.Real.either a.terminal (a.up d))
    (Claim.Real.either (a.down d) (a.cover d)) p₀
    (Claim.right a.terminal (a.up d) p₀ ⟨_,t₀,u₀,e,?_⟩)
  intro Y L m x r x₀
  exact Claim.Real.further (Claim.Real.pull d k.drop) w l (insertOver r k x₀)

theorem negative (t₀ : U₀.active i E t) (u₀ : U₀.mem i E p false t) (e : U₀.tag i t false E)
    (x₀ : TermAt E x (U₀.interval i t))
    (z : U₀.done i E H (U₀.add i p true (U₀.kid i t x))) :
    U₀.done i E H p := by
  let a := h.lang
  refine h.core.onePremise p₀ (a.board.extend p₀ true (a.child t₀ x₀)) z ?_
  intro G d l
  exact Claim.right (Claim.Real.either a.terminal (a.up d))
    (Claim.Real.either (a.down d) (a.cover d)) p₀
    (Claim.left (a.down d) (a.cover d) p₀ ⟨_,t₀,u₀,e,_,x₀,l⟩)
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Alphabet
variable (U₀ : Alphabet X)

def forward (i : Nat) (p : Desk X) (H : Test X) : Claim X :=
  ⟨fun L m r => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n →
    (U₀.to (m ∘ n)).extendsTo i K (p.to (m ∘ n)) (r.to n) →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) (r.to n)⟩

def weakening (i : Nat) (H : Test X) : Claim X :=
  ⟨fun L m p => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃r : Desk Z⦄, Arrow K L n →
    (U₀.to (m ∘ n)).live i K r → (U₀.to (m ∘ n)).extendsTo i K (p.to n) r →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) r⟩
end Alphabet
namespace Certified
variable (h : Certified E i U₀ H)
include h

theorem weakenAt :
    U₀.represent i E (U₀.weakening i H) := by
  intro Y L m p f p₀
  let a := h.pull f
  let b := a.lang.board
  have g₀ : (U₀.to m).represent i L ((U₀.to m).forward i p (H.to m)) := by
    intro Z K n r e r₀
    exact ((b.pull e).passage (p₀.pull e) r₀).arrow (a.real e r₀)
  refine (total b g₀).congr ?_
  intro Z J n e
  constructor
  · intro v W K o q u q₀ y
    exact v u q₀ (.refl _) y
  · intro v W K o q u q₀ T I z l y
    exact v (u.comp l) (q₀.pull l) y

theorem lead (e : (U₀.terminal i).here E p) (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (v : U₀.extendsTo i E p r) : U₀.done i E H r := by
  refine h.leaf r₀ ?_
  intro Y J m w s w₀ d b
  let j₀ := h.lang.site.chain s (p₀.base.pull s) (r₀.base.pull s) w₀ (v.point.pull s) d
  exact e s w₀ j₀ (Language.weakenPair (U₀ := U₀.to m) (v.pull s) b)
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem archived (p₀ : U₀.live i E p)
    (a₀ : TermAt E a U₀.A) (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) U₀.A)) (e : U₀.entail E i p.pt a I f)
    (t : U₀.done i E H (U₀.add i p true (U₀.atom i a)))
    (z : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (Slots i U₀.C I ∘ m) →
      (U₀.to m).done i L (H.to m) ((U₀.to m).add i (p.to m) false ((U₀.to m).atom i
        ((U₀.to m).name i (I ∘ m) (f ∘ m) x)))) :
    U₀.done i E H p := by
  let o := h.lang
  let b := o.board
  let k := slotsAt o.content v₀
  let y := o.pull k.drop
  let u := y.cite (v₀.pull k.drop) (f₀.pull k.drop) k.var
  let w := y.board.extend (p₀.pull k.drop) false (y.atom u)
  refine h.core.plusPremise p₀ (b.extend p₀ true (o.atom a₀)) t v₀ w (z k.drop k.var) ?_
  intro G d l l'
  refine Claim.right (Claim.Real.either o.terminal (o.up d))
    (Claim.Real.either (o.down d) (o.cover d)) p₀
    (Claim.right (o.down d) (o.cover d) p₀ ⟨_,a₀,_,v₀,_,f₀,e,l,?_⟩)
  intro Y L m x r x₀
  exact Claim.Real.further (Claim.Real.pull d k.drop) w l' (insertOver r k x₀)

end Certified

end Annotated.Layered.Ground.Tableau
