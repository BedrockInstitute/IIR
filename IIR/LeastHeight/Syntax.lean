module

public import IIR.LeastHeight.Formulae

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
/-! An alphabet with stable readings at the old site. -/
structure Alphabet (X : Type) where
  C : Obj X
  A : Obj X
  pt : Room X
  obs : Grid X

namespace Alphabet
variable (U₀ : Alphabet X)
def to (m : Y → X) : Alphabet Y := ⟨U₀.C ∘ m,U₀.A ∘ m,U₀.pt.to m,U₀.obs ∘ m⟩
def payload (i : Nat) := Couple.pairType i 0 U₀.A (K Write.bool)
def stamp (i : Nat) (u v : Obj X) := Couple.pair i 0 U₀.A (K Write.bool) u v
variable [Recipes]
def Formulas (i : Nat) := Plant.Tree i U₀.C (U₀.payload i)
def brand (i : Nat) (x : Obj X) := Plant.dataAt i U₀.C (U₀.payload i) x
def letter (i : Nat) (x : Obj X) := Couple.left i 0 U₀.A (K Write.bool) (U₀.brand i x)
def flag (i : Nat) (x : Obj X) := Couple.right i 0 U₀.A (K Write.bool) (U₀.brand i x)
def index (i : Nat) (x : Obj X) := Plant.tag i U₀.C (U₀.payload i) x
def interval (i : Nat) (x : Obj X) := Plant.pos i U₀.C (U₀.payload i) x
def kid (i : Nat) (x a : Obj X) := Plant.sub i U₀.C (U₀.payload i) x a

def blank (i : Nat) := funOf (Slots i U₀.C (emptyTag i U₀.C)) (U₀.Formulas i)
  (fun y => Tall.small (U₀.Formulas i y.1)
    (Width.refute i (U₀.C ∘ Prod.fst) Prod.snd y))

def atom (i : Nat) (x : Obj X) :=
  Plant.node i U₀.C (U₀.payload i) (emptyTag i U₀.C) (U₀.stamp i x (K yes)) (U₀.blank i)
def composite (i : Nat) (x I f : Obj X) :=
  Plant.node i U₀.C (U₀.payload i) I (U₀.stamp i x (K no)) f
end Alphabet

structure Language (E : Base X) (i : Nat) (U₀ : Alphabet X)
    [WithComputation] [Low i] : Prop where
  widths : BaseWidth E i U₀.C
  site : Site E i U₀.pt
  atoms : Batch E U₀.pt i i U₀.A U₀.obs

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
namespace Language
variable (h : Language E i U₀)
include h
theorem pull (e : Arrow L E m) : Language L i (U₀.to m) :=
  ⟨h.widths.pull e,h.site.pull e,h.atoms.pull e⟩

theorem content : Form E U₀.C i := h.widths.carrier
theorem payload : Form E (U₀.payload i) i :=
  (Couple.form h.atoms.size (bit E)).level (Nat.max_zero _)
theorem stamp (a₀ : TermAt E x U₀.A) (t₀ : Bit E t) :
    TermAt E (U₀.stamp i x t) (U₀.payload i) :=
  Couple.pack h.atoms.size (bit E) a₀ t₀

variable [Recipes] [WithTrees]
theorem formulas : Form E (U₀.Formulas i) i := Plant.trees h.content h.payload
theorem board : Board E i U₀.pt (U₀.Formulas i) := ⟨h.site,h.formulas⟩
theorem label (x₀ : TermAt E x (U₀.Formulas i)) :
    TermAt E (U₀.brand i x) (U₀.payload i) :=
  Plant.payload h.content h.payload x₀
theorem flag (x₀ : TermAt E x (U₀.Formulas i)) : Bit E (U₀.flag i x) :=
  Couple.outside h.atoms.size (bit E) (h.label x₀)
theorem letter (x₀ : TermAt E x (U₀.Formulas i)) :
    TermAt E (U₀.letter i x) U₀.A :=
  Couple.inside h.atoms.size (bit E) (h.label x₀)

theorem index (x₀ : TermAt E x (U₀.Formulas i)) :
    TermAt E (U₀.index i x) (Marks i U₀.C) := Plant.tagAt h.content h.payload x₀
theorem interval (x₀ : TermAt E x (U₀.Formulas i)) :
    Form E (U₀.interval i x) i := slotsAt h.content (h.index x₀)
theorem child (x₀ : TermAt E x (U₀.Formulas i)) (a₀ : TermAt E a (U₀.interval i x)) :
    TermAt E (U₀.kid i x a) (U₀.Formulas i) :=
  Plant.child h.content h.payload x₀ a₀
end Language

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
namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
open Annotated.Layered.Ground.Width (keyAt bin rootAt)
theorem blank : TermAt E (U₀.blank i)
    (line (Slots i U₀.C (emptyTag i U₀.C)) (U₀.Formulas i)) := by
  let d := h.content
  let k := slotsAt d (emptyTagAt d)
  let q := d.wk k.drop
  let w := Width.refuteAt q k.var
  exact funLam k h.formulas (Ground.voidAt (h.formulas.wk k.drop) w)

variable (t₀ : TermAt E t U₀.A)
include t₀
theorem atom : TermAt E (U₀.atom i t) (U₀.Formulas i) :=
  Plant.formNode h.content h.payload (emptyTagAt h.content) (h.stamp t₀ (trueBit E)) h.blank

theorem atomEq :
    EqAt E (U₀.brand i (U₀.atom i t)) (U₀.stamp i t (K yes)) (U₀.payload i) :=
  Plant.dataEq h.content h.payload (emptyTagAt h.content) (h.stamp t₀ (trueBit E)) h.blank

theorem atomFlag : EqAt E (U₀.flag i (U₀.atom i t)) (K yes) (K Write.bool) :=
  (Couple.rightEq h.atoms.size (bit E) (h.atomEq t₀)).thenEq
    (Couple.last h.atoms.size (bit E) t₀ (trueBit E))

theorem atomLetter : EqAt E (U₀.letter i (U₀.atom i t)) t U₀.A :=
  (Couple.leftEq h.atoms.size (bit E) (h.atomEq t₀)).thenEq
    (Couple.first h.atoms.size (bit E) t₀ (trueBit E))
end Language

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
namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
variable (t₀ : TermAt E t U₀.A) (v₀ : TermAt E I (Marks i U₀.C))
  (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i)))
include t₀ v₀ f₀

theorem comp : TermAt E (U₀.composite i t I f) (U₀.Formulas i) :=
  Plant.formNode h.content h.payload v₀ (h.stamp t₀ (falseBit E)) f₀

theorem compFlag : EqAt E (U₀.flag i (U₀.composite i t I f)) (K no) (K Write.bool) :=
  let e := Plant.dataEq h.content h.payload v₀ (h.stamp t₀ (falseBit E)) f₀
  (Couple.rightEq h.atoms.size (bit E) e).thenEq
    (Couple.last h.atoms.size (bit E) t₀ (falseBit E))

theorem compWidth :
    Same E (U₀.interval i (U₀.composite i t I f)) (Slots i U₀.C I) i :=
  Plant.posEq h.content h.payload v₀ (h.stamp t₀ (falseBit E)) f₀

theorem compChild (a₀ : TermAt E a (Slots i U₀.C I)) :
    EqAt E (U₀.kid i (U₀.composite i t I f) a)
      (call (Slots i U₀.C I) (U₀.Formulas i) f a) (U₀.Formulas i) :=
  Plant.subEq h.content h.payload v₀ (h.stamp t₀ (falseBit E)) f₀ a₀
end Language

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
namespace Alphabet
variable (U₀ : Alphabet X)
def signed (k : Bool) (a : Obj X) : Mahlo.Place.Row X :=
  fun x => if k then U₀.obs x (a x) else Mahlo.Place.no U₀.pt (Mahlo.Place.right U₀.obs a) x

variable [Recipes]
def tag (i : Nat) (x : Obj X) (k : Bool) (E : Base X) :=
  Coin E 0 (K Write.bool) (U₀.flag i x) (Ground.Width.yesNo k)

def part (i : Nat) (k : Bool) (w : Obj X) : Test X :=
  ⟨fun L m x => Has L ((U₀.to m).signed k ((U₀.to m).letter i x)) (w ∘ m)⟩

def require (i : Nat) (k : Bool) (r w : Obj X) : Question X :=
  fun L m => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃x : Obj Z⦄, Arrow K L n →
    TermAt K x (U₀.Formulas i ∘ m ∘ n) →
    Occurs K i (U₀.Formulas i ∘ m ∘ n) (r ∘ m ∘ n) x →
    (U₀.to (m ∘ n)).tag i x true K → (U₀.part i k w).run K (m ∘ n) x

def readPair (i : Nat) (p : Desk X) (w : Obj X) : Question X :=
  Question.join (U₀.require i true p.pos w) (U₀.require i false p.neg w)

def terminal (i : Nat) : Claim X :=
  ⟨fun L m p => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃v : Obj Z⦄, Arrow K L n →
    Here K (U₀.pt.to (m ∘ n)) v → Way K (U₀.pt.to (m ∘ n)) (p.pt ∘ n) v →
    ((U₀.to (m ∘ n)).readPair i (p.to n) v) K id → Halt K (U₀.pt.to (m ∘ n)) v⟩
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
omit [Recipes] [WithTrees] in
theorem signed (k : Bool) (a₀ : TermAt E a U₀.A) :
    Fixed E U₀.pt i (U₀.signed k a) := by
  let w := h.atoms.part a₀
  cases k
  · have y := h.site.negative w.typed w.move
    rw [Nat.max_self] at y
    exact y
  · exact w

theorem tag (x₀ : TermAt E x (U₀.Formulas i)) (k : Bool) :
    Say E i (fun L m => (U₀.to m).tag i (x ∘ m) k L) :=
  liftTo (sayCoin (bit E) (h.flag x₀) (Ground.Width.bitYN E k)) (Nat.zero_le _)

theorem part (k : Bool) (w₀ : Here E U₀.pt w) :
    Test.Real E i (U₀.Formulas i) (U₀.part i k w) := by
  intro Y L m t f t₀
  let d := h.pull f
  exact Say.embody ((d.signed k (d.letter t₀)).typed.use (w₀.pull f))

theorem tagTest (k : Bool) :
    Test.Real E i (U₀.Formulas i)
      ⟨fun L m x => (U₀.to m).tag i x k L⟩ :=
  fun r x => (h.pull r).tag x k

theorem require (k : Bool) (r₀ : TermAt E q (Seq (U₀.Formulas i)))
    (w₀ : Here E U₀.pt w) : Say E i (U₀.require i k q w) := by
  let d := h.formulas
  let e := realListed d r₀ d.drop d.var
  let z := (h.pull d.drop).tag d.var true
  let v := h.part k w₀ d.drop d.var
  refine (Say.each d (e.arrow (z.arrow v)) (Nat.le_refl _)).congr ?_
  intro Y L m f
  constructor
  · intro b Z J n x g x₀ w y
    exact b g x₀ (.refl J) w (.refl J) y
  · intro b Z J n x g x₀ R U l u k₀ W I o a b₀
    exact b ((g.comp u).comp a) (x₀.pull (u.comp a)) (Occurs.pull k₀ a) b₀
end Language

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
namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
theorem pair (p₀ : Opened E U₀.pt (U₀.Formulas i) p) (w₀ : Here E U₀.pt w) :
    Say E i (U₀.readPair i p w) :=
  (h.require true p₀.yes w₀).pair (h.require false p₀.no w₀)

theorem terminal : Claim.Real E i U₀.pt (U₀.Formulas i) (U₀.terminal i) := by
  intro Y L m p f p₀
  let d := h.pull f
  let z := d.site.points
  let v := Say.embody (d.site.passage z.drop (p₀.base.pull z.drop) z.var)
  let e := (d.pull z.drop).pair (p₀.pull z.drop) z.var
  let q := Say.embody (d.site.bottom z.drop z.var)
  refine (Say.each z (v.arrow (e.arrow q)) (Nat.le_refl _)).congr ?_
  intro Z K n r
  constructor
  · intro b W J o w t w₀ v y
    exact b t w₀ (.refl J) v (.refl J) y
  · intro b W J o w t w₀ X' J' u g x R N l a w₁
    exact b ((t.comp g).comp a) (w₀.pull (g.comp a)) (Able.pull x a) w₁

omit h [WithTrees] [WithComputation] [Low i] in
theorem weakenPair (r₀ : Ext E i U₀.pt (U₀.Formulas i) p r)
    (a₀ : U₀.readPair i r w E id) : U₀.readPair i p w E id := by
  exact ⟨fun _ _ _ _ f x₀ p₁ => a₀.1 f x₀ (r₀.left f x₀ p₁),
    fun _ _ _ _ f x₀ p₁ => a₀.2 f x₀ (r₀.right f x₀ p₁)⟩

theorem forwardPair (w₀ : Here E U₀.pt w) (v₀ : Here E U₀.pt v)
    (e : Way E U₀.pt w v) (a₀ : U₀.readPair i p w E id) :
    U₀.readPair i p v E id := by
  constructor
  · intro Y L m x f t₀ a k
    let d := h.pull f
    exact (d.signed true (d.letter t₀)).move (.refl L) (w₀.pull f) (v₀.pull f) (e.pull f)
      (a₀.1 f t₀ a k)
  · intro Y L m x f t₀ a k
    let d := h.pull f
    exact (d.signed false (d.letter t₀)).move (.refl L) (w₀.pull f) (v₀.pull f) (e.pull f)
      (a₀.2 f t₀ a k)
end Language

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
namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
theorem more (k : Bool) (s : TermAt E q (Seq (U₀.Formulas i))) (w₀ : Here E U₀.pt w)
    (t₀ : TermAt E t (U₀.Formulas i)) (a₀ : U₀.require i k q w E id)
    (read : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      (U₀.to m).tag i (t ∘ m) true L → (U₀.part i k w).run L m (t ∘ m)) :
    U₀.require i k (push i (U₀.Formulas i) t q) w E id := by
  intro Y L m x f x₀ a v
  let d := h.pull f
  refine Occurs.split d.formulas (s.pull f) (t₀.pull f) x₀ a (h.part k w₀ f x₀) ?_ ?_
  · intro Z J n g p
    let e := f.comp g
    let d₁ := h.pull e
    let t₁ := t₀.pull e
    let x₁ := x₀.pull g
    have b := Test.Real.transport (d₁.tagTest true) d₁.formulas x₁ t₁
      (p.rev d₁.formulas t₁ x₁) (Coin.pull v g)
    exact Test.Real.transport (d₁.part k (w₀.pull e)) d₁.formulas t₁ x₁ p (read e b)
  · intro Z J n g p
    exact a₀ (f.comp g) (x₀.pull g) p (Coin.pull v g)

theorem addTruth (p₀ : Opened E U₀.pt (U₀.Formulas i) p) (w₀ : Here E U₀.pt w)
    (t₀ : TermAt E t (U₀.Formulas i)) (k : Bool) (a₀ : U₀.readPair i p w E id)
    (q₀ : (U₀.part i k w).here E t) :
    U₀.readPair i (p.added i (U₀.Formulas i) k t) w E id := by
  cases k
  · exact ⟨a₀.1,h.more false p₀.no w₀ t₀ a₀.2 (fun e _ => Able.pull q₀ e)⟩
  · exact ⟨h.more true p₀.yes w₀ t₀ a₀.1 (fun e _ => Able.pull q₀ e),a₀.2⟩

theorem addComposite (p₀ : Opened E U₀.pt (U₀.Formulas i) p)
    (w₀ : Here E U₀.pt w) (t₀ : TermAt E t (U₀.Formulas i)) (k : Bool)
    (a₀ : U₀.readPair i p w E id) (e : U₀.tag i t false E) :
    U₀.readPair i (p.added i (U₀.Formulas i) k t) w E id := by
  have l : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      (U₀.to m).tag i (t ∘ m) true L → (U₀.part i k w).run L m (t ∘ m) := by
    intro Y L m f b
    let r := (h.flag t₀).pull f
    let p := (Coin.rev b (bit L) r (trueBit L)).trans (Coin.pull e f)
      (bit L) (trueBit L) r (falseBit L)
    exact impossible p (h.part k w₀ f (t₀.pull f))
  cases k
  · exact ⟨a₀.1,h.more false p₀.no w₀ t₀ a₀.2 l⟩
  · exact ⟨h.more true p₀.yes w₀ t₀ a₀.1 l,a₀.2⟩
end Language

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

/-- Supply all negative instances of a formula used positively. -/
def up (i : Nat) (F : Claim X) : Claim X :=
  ⟨fun L m p => ∃ t, TermAt L t (U₀.Formulas i ∘ m) ∧
    Occurs L i (U₀.Formulas i ∘ m) p.pos t ∧ (U₀.to m).tag i t false L ∧
    ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃a : Obj Z⦄, Arrow K L n →
      TermAt K a ((U₀.to m).interval i t ∘ n) →
      F.run K (m ∘ n) ((p.to n).added i (U₀.Formulas i ∘ m ∘ n) false
        ((U₀.to (m ∘ n)).kid i (t ∘ n) a))⟩

/-- A negative principal formula has a specified positive instance. -/
def down (i : Nat) (F : Claim X) : Claim X :=
  ⟨fun L m p => ∃ t, TermAt L t (U₀.Formulas i ∘ m) ∧
    Occurs L i (U₀.Formulas i ∘ m) p.neg t ∧ (U₀.to m).tag i t false L ∧
    ∃ a, TermAt L a ((U₀.to m).interval i t) ∧
      F.run L m (p.added i (U₀.Formulas i ∘ m) true ((U₀.to m).kid i t a))⟩
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
variable (v₀ : Claim.Real E i U₀.pt (U₀.Formulas i) F)
include v₀

theorem up : Claim.Real E i U₀.pt (U₀.Formulas i) (U₀.up i F) := by
  intro Y L m p f p₀
  let a := h.pull f
  let d := a.formulas
  let b := a.pull d.drop
  let w := b.interval d.var
  let e := d.drop.comp w.drop
  let b₁ := a.pull e
  let z := b₁.child (d.var.pull w.drop) w.var
  let u := v₀ (f.comp e) (b₁.board.extend (p₀.pull e) false z)
  let v := (b.tag d.var false).pair (Say.each w u (Nat.le_refl _))
  exact Say.reply d ((realListed d p₀.yes d.drop d.var).pair v) (Nat.le_refl _)
theorem down : Claim.Real E i U₀.pt (U₀.Formulas i) (U₀.down i F) := by
  intro Y L m p f p₀
  let a := h.pull f
  let d := a.formulas
  let b := a.pull d.drop
  let w := b.interval d.var
  let e := d.drop.comp w.drop
  let b₁ := a.pull e
  let z := b₁.child (d.var.pull w.drop) w.var
  let u := v₀ (f.comp e) (b₁.board.extend (p₀.pull e) true z)
  let v := (b.tag d.var false).pair (Say.reply w u (Nat.le_refl _))
  exact Say.reply d ((realListed d p₀.no d.drop d.var).pair v) (Nat.le_refl _)
end Language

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

def name (i : Nat) (I f x : Obj X) := call (Slots i U₀.C I) U₀.A f x

def demand (i : Nat) (I f w : Obj X) : Question X :=
  fun L m => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃a : Obj Z⦄, Arrow K L n →
    TermAt K a (Slots i U₀.C I ∘ m ∘ n) →
    Has K (Mahlo.Place.right (U₀.obs ∘ m ∘ n)
      ((U₀.to (m ∘ n)).name i (I ∘ m ∘ n) (f ∘ m ∘ n) a)) (w ∘ m ∘ n)

def entail (E : Base X) (i : Nat) (u a I f : Obj X) :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v : Obj Y⦄, Arrow L E m →
    Here L (U₀.pt.to m) v → Way L (U₀.pt.to m) (u ∘ m) v →
    (U₀.to m).demand i (I ∘ m) (f ∘ m) v L id → Has L (Mahlo.Place.right (U₀.obs ∘ m) (a ∘ m)) v

def cover (i : Nat) (F : Claim X) : Claim X :=
  ⟨fun L m p => ∃ a, TermAt L a (U₀.A ∘ m) ∧ ∃ I, TermAt L I (Marks i (U₀.C ∘ m)) ∧
    ∃ f, TermAt L f (line (Slots i (U₀.C ∘ m) I) (U₀.A ∘ m)) ∧
    (U₀.to m).entail L i p.pt a I f ∧
    F.run L m (p.added i (U₀.Formulas i ∘ m) true ((U₀.to m).atom i a)) ∧
    ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃x : Obj Z⦄, Arrow K L n →
      TermAt K x (Slots i (U₀.C ∘ m) I ∘ n) →
      F.run K (m ∘ n) ((p.to n).added i (U₀.Formulas i ∘ m ∘ n) false
        ((U₀.to (m ∘ n)).atom i ((U₀.to (m ∘ n)).name i (I ∘ n) (f ∘ n) x)))⟩
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
omit [Recipes] [WithTrees] in
theorem script (v₀ : TermAt E I (Marks i U₀.C)) :
    Form E (line (Slots i U₀.C I) U₀.A) i :=
  (funSpace (slotsAt h.content v₀) h.atoms.size).level (Nat.max_self _)

variable (v₀ : TermAt E I (Marks i U₀.C)) (f₀ : TermAt E f (line (Slots i U₀.C I) U₀.A))
include v₀ f₀
omit [Recipes] [WithTrees] in
theorem cite (x₀ : TermAt E x (Slots i U₀.C I)) :
    TermAt E (U₀.name i I f x) U₀.A := use (slotsAt h.content v₀) h.atoms.size f₀ x₀

omit [Recipes] [WithTrees] in
theorem demand (w₀ : Here E U₀.pt w) : Say E i (U₀.demand i I f w) :=
  let a := slotsAt h.content v₀
  let k := (h.pull a.drop).cite (v₀.pull a.drop) (f₀.pull a.drop) a.var
  Say.each a (Say.embody ((h.atoms.item a.drop k).typed.use (w₀.pull a.drop))) (Nat.le_refl _)

omit [Recipes] [WithTrees] in
theorem entail (u₀ : Here E U₀.pt u) (a₀ : TermAt E a U₀.A) :
    Say E i (fun L m => (U₀.to m).entail L i (u ∘ m) (a ∘ m) (I ∘ m) (f ∘ m)) := by
  let d := h.site.points
  let e := Say.embody (h.site.passage d.drop (u₀.pull d.drop) d.var)
  let v := (h.pull d.drop).demand (v₀.pull d.drop) (f₀.pull d.drop) d.var
  let z := Say.embody ((h.atoms.item d.drop (a₀.pull d.drop)).typed.use d.var)
  refine (Say.each d (e.arrow (v.arrow z)) (Nat.le_refl _)).congr ?_
  intro Y L m r
  constructor
  · intro b Z K n x s x₀ t w
    exact b s x₀ (.refl K) t (.refl K) w
  · intro b Z K n x s x₀ L' J l g t R N o w y
    exact b ((s.comp g).comp w) (x₀.pull (g.comp w)) (Able.pull t w) y
end Language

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
namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
theorem cover (r₀ : Claim.Real E i U₀.pt (U₀.Formulas i) F) :
    Claim.Real E i U₀.pt (U₀.Formulas i) (U₀.cover i F) := by
  intro Y L m p q₁ p₀
  let h₁ := h.pull q₁
  let a := h₁.atoms.size
  let b := marksAt (h₁.content.wk a.drop)
  let c := (h₁.pull (a.drop.comp b.drop)).script b.var
  let y := (a.drop.comp b.drop).comp c.drop
  let e := h₁.pull y
  let x := a.var.pull (b.drop.comp c.drop)
  let k := b.var.pull c.drop
  let l := slotsAt e.content k
  let z := e.entail k c.var (p₀.base.pull y) x
  let d := r₀ (q₁.comp y) (e.board.extend (p₀.pull y) true (e.atom x))
  let e₁ := e.pull l.drop
  let u := e₁.cite (k.pull l.drop) (c.var.pull l.drop) l.var
  let v := r₀ ((q₁.comp y).comp l.drop)
    (e₁.board.extend (p₀.pull (y.comp l.drop)) false (e₁.atom u))
  exact Say.reply a (Say.reply b (Say.reply c
    (z.pair (d.pair (Say.each l v (Nat.le_refl _)))) (Nat.le_refl _)) (Nat.le_refl _))
    (Nat.le_refl _)

omit [Recipes] [WithTrees] in
theorem earlier (q₀ : Here E U₀.pt q) (w₀ : Here E U₀.pt w) (e : Way E U₀.pt q w)
    (z : U₀.entail E i q a I f) : U₀.entail E i w a I f := by
  intro Y L m v r v₀ y u
  exact z r v₀ (h.site.chain r (q₀.pull r) (w₀.pull r) v₀ (e.pull r) y) u
end Language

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
variable {F G : Claim X}
namespace Claim
variable {R S : Claim X}
def either (F G : Claim X) : Claim X :=
  ⟨fun L m p => alternatives ((F.to m).onDesk p) ((G.to m).onDesk p) L id⟩

variable [Low j] (h : Real E j M T F) (g₀ : Real E j M T G)
include h g₀
theorem Real.either : Real E j M T (F.either G) := by
  intro Y L m p r p₀
  exact options (h r p₀) (g₀ r p₀)

theorem left (e : Opened E M T p) (b : F.here E p) : (F.either G).here E p :=
  onLeft (h.atDesk e) (g₀.atDesk e) b
theorem right (e : Opened E M T p) (b : G.here E p) : (F.either G).here E p :=
  onRight (h.atDesk e) (g₀.atDesk e) b

omit h g₀ in
theorem casesOf (v : (F.either G).here E p) (t : Say E j P)
    (l₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      F.run L m (p.to m) → P L m)
    (r₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      G.run L m (p.to m) → P L m) : P E id :=
  byCases (P := F.onDesk p) (Q := G.onDesk p) v t l₀ r₀

theorem mapCases (a : Below E M T R F) (b : Below E M T S G) :
    Below E M T (R.either S) (F.either G) := by
  intro Y L m p e p₀ y
  refine casesOf (F := R.to m) (G := S.to m) (p := p) y (Real.either h g₀ e p₀) ?_ ?_
  · intro Z K n u w
    let f := e.comp u
    exact left (h.pull f) (g₀.pull f) (p₀.pull u) (a f (p₀.pull u) w)
  · intro Z K n u w
    let f := e.comp u
    exact right (h.pull f) (g₀.pull f) (p₀.pull u) (b f (p₀.pull u) w)
end Claim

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
/-- Four alternatives. A cover only queries old atoms and positive
premises. There is no cut or weakening in this rule. -/
def action (i : Nat) (F : Claim X) :=
  ((U₀.terminal i).either (U₀.up i F)).either ((U₀.down i F).either (U₀.cover i F))
def rules (i : Nat) : Inference X where
  act m F := (U₀.to m).action i F
  natural _ _ _ := rfl
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
variable (e : Claim.Below E U₀.pt (U₀.Formulas i) F G)
include e

theorem upMono : Claim.Below E U₀.pt (U₀.Formulas i) (U₀.up i F) (U₀.up i G) := by
  intro Y L m p r p₀ z
  obtain ⟨t,t₀,u,b,v⟩ := z
  refine ⟨t,t₀,u,b,?_⟩
  intro Z K n x s x₀
  let d := h.pull (r.comp s)
  exact e (r.comp s) (d.board.extend (p₀.pull s) false (d.child (t₀.pull s) x₀)) (v s x₀)

theorem downMono : Claim.Below E U₀.pt (U₀.Formulas i) (U₀.down i F) (U₀.down i G) := by
  intro Y L m p r p₀ z
  obtain ⟨t,t₀,u,b,a,a₀,v⟩ := z
  let d := h.pull r
  exact ⟨t,t₀,u,b,a,a₀,e r (d.board.extend p₀ true (d.child t₀ a₀)) v⟩

theorem coverMono :
    Claim.Below E U₀.pt (U₀.Formulas i) (U₀.cover i F) (U₀.cover i G) := by
  intro Y L m p r p₀ z
  obtain ⟨a,a₀,I,k,f,y,h₀,u,v⟩ := z
  let d := h.pull r
  refine ⟨a,a₀,I,k,f,y,h₀,e r (d.board.extend p₀ true (d.atom a₀)) u,?_⟩
  intro Z K n x s x₀
  let t := d.pull s
  let c := t.cite (k.pull s) (y.pull s) x₀
  exact e (r.comp s) (t.board.extend (p₀.pull s) false (t.atom c)) (v s x₀)

omit e in
theorem regular :
    Inference.Regular E i U₀.pt (U₀.Formulas i) (U₀.rules i) := by
  constructor
  · intro Y L m F r p Z K n p₁ g₁ t₁
    let d := h.pull r
    exact Claim.Real.either (Claim.Real.either d.terminal (d.up p))
      (Claim.Real.either (d.down p) (d.cover p)) g₁ t₁
  · intro Y L m F G r a b v Z K n p₁ g₁ t₁ w₁
    let d := h.pull r
    exact Claim.mapCases (Claim.Real.either d.terminal (d.up b))
      (Claim.Real.either (d.down b) (d.cover b))
      (Claim.mapCases d.terminal (d.up b) (fun _ _ x => x) (d.upMono v))
      (Claim.mapCases (d.down b) (d.cover b) (d.downMono v) (d.coverMono v)) g₁ t₁ w₁

end Language

end Annotated.Layered.Ground.Tableau
