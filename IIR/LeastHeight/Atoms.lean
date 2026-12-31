module

public import IIR.LeastHeight.Evaluation
public import IIR.LeastHeight.Quotation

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
def clean (i : Nat) (s : Obj X) : Question X :=
  fun L m => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃x : Obj Z⦄, Arrow K L n →
    TermAt K x (U₀.Formulas i ∘ m ∘ n) →
    Occurs K i (U₀.Formulas i ∘ m ∘ n) (s ∘ m ∘ n) x →
    (U₀.to (m ∘ n)).tag i x true K

def atomic (i : Nat) (p : Desk X) : Question X :=
  Question.join (U₀.clean i p.pos) (U₀.clean i p.neg)

def recover (i : Nat) : Claim X :=
  ⟨fun L m p => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n →
    (U₀.to m).atomic i p K n → ((U₀.to (m ∘ n)).terminal i).here K (p.to n)⟩
end Alphabet

namespace Language
variable (h : Language E i U₀)
include h
theorem pureSide (v : TermAt E w (Seq (U₀.Formulas i))) :
    Say E i (U₀.clean i w) := by
  let d := h.formulas
  let a := realListed d v d.drop d.var
  let z := (h.pull d.drop).tag d.var true
  refine (Say.each d (a.arrow z) (Nat.le_refl _)).congr ?_
  intro Y L m r
  constructor
  · intro b Z K n x e x₀ y
    exact b e x₀ (.refl K) y
  · intro b Z K n x e x₀ W J o k y
    exact b (e.comp k) (x₀.pull k) y

theorem atomic (p₀ : U₀.live i E p) : Say E i (U₀.atomic i p) :=
  (h.pureSide p₀.yes).pair (h.pureSide p₀.no)
theorem restore : U₀.represent i E (U₀.recover i) := by
  intro Y L m p r p₀
  exact ((h.pull r).atomic p₀).arrow (h.terminal r p₀)

theorem pureMore (r₀ : TermAt E q (Seq (U₀.Formulas i))) (t₀ : U₀.active i E t)
    (b : U₀.clean i q E id) (s : U₀.tag i t true E) :
    U₀.clean i (push i (U₀.Formulas i) t q) E id := by
  intro Y L m x f x₀ z
  let d := h.pull f
  refine Occurs.split d.formulas (r₀.pull f) (t₀.pull f) x₀ z (d.tag x₀ true) ?_ ?_
  · intro Z K n g e
    let j := d.pull g
    exact Test.Real.transport (j.tagTest true) j.formulas (t₀.pull (f.comp g)) (x₀.pull g)
      e (Coin.pull s (f.comp g))
  · intro Z K n g e
    exact b (f.comp g) (x₀.pull g) e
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
theorem stampTrue (a₀ : TermAt E a U₀.A) : U₀.tag i (U₀.atom i a) true E :=
  Coin.ofEq (bit E) (h.flag (h.atom a₀)) (h.atomFlag a₀)

theorem sayLetter (k : Bool) (x₀ : TermAt E x U₀.A) (w₀ : Here E U₀.pt w) :
    ((U₀.part i k w).here E (U₀.atom i x) ↔ Has E (U₀.signed k x) w) := by
  let d := h.atoms.size
  let e := h.atomLetter x₀
  let t := ((h.pull d.drop).signed k d.var).typed.use (w₀.pull d.drop)
  let a := sameFill d t e.first e.second e
  exact ⟨fun k => Able.byEq k a,fun k => Able.byEq k a.rev⟩

theorem atomMore (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A)
    (u : U₀.atomic i p E id) (k : Bool) :
    U₀.atomic i (U₀.add i p k (U₀.atom i a)) E id := by
  cases k
  · exact ⟨u.1,h.pureMore p₀.no (h.atom a₀) u.2 (h.stampTrue a₀)⟩
  · exact ⟨h.pureMore p₀.yes (h.atom a₀) u.1 (h.stampTrue a₀),u.2⟩

theorem hit (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A) (w₀ : Here E U₀.pt w)
    (k : Bool) (u : U₀.readPair i p w E id) (t : Has E (U₀.signed k a) w) :
    U₀.readPair i (U₀.add i p k (U₀.atom i a)) w E id :=
  h.addTruth p₀ w₀ (h.atom a₀) k u ((h.sayLetter k a₀ w₀).mpr t)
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

open Annotated.Layered.Mahlo.Place (right)
theorem fromPair (h : Language E i U₀) (w₀ : Here E U₀.pt w)
    (u : U₀.readPair i p w E id) (a₀ : TermAt E a U₀.A) (k : Bool)
    (l : U₀.mem i E p k (U₀.atom i a)) : Has E (U₀.signed k a) w := by
  refine (h.sayLetter k a₀ w₀).mp ?_
  let t := h.atom a₀
  let e := h.stampTrue a₀
  cases k
  · exact u.2 (.refl _) t l e
  · exact u.1 (.refl _) t l e
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem fromOld (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A)
    (v : Has E (right U₀.obs a) p.pt) : U₀.forces i E H (U₀.atom i a) p := by
  let b := h.lang.board
  let t := h.lang.atom a₀
  let k := h.lang.atoms.part a₀
  refine h.leaf (b.extend p₀ false t) ?_
  intro Y L m w f w₀ y u
  let z := Occurs.pull (b.includes p₀ false t) f
  let g := h.lang.pull f
  let q := fromPair g w₀ u (a₀.pull f) false z
  exact g.site.against (k.typed.pull f) w₀ q
    (k.move f (p₀.base.pull f) w₀ y (Able.pull v f))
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

open Annotated.Layered.Mahlo.Place (right)
variable {k k₁ k₂ : Bool} {b c : Obj X}
namespace Alphabet
variable (U₀ : Alphabet X)
abbrev put (i : Nat) (p : Desk X) (k : Bool) (a : Obj X) :=
  U₀.add i p k (U₀.atom i a)

abbrev assumes (i : Nat) (E : Base X) (H : Test X) (p : Desk X) (k : Bool) (a : Obj X) :=
  U₀.done i E H (U₀.put i p (!k) a)
end Alphabet
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem heading (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A) (k : Bool) :
    U₀.live i E (U₀.put i p k a) :=
  h.lang.board.extend p₀ k (h.lang.atom a₀)

theorem headRead (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A) (k : Bool)
    {w : Obj Y} (f : Arrow L E m) (w₀ : Here L (U₀.pt.to m) w)
    (u : (U₀.to m).readPair i ((U₀.put i p k a).to m) w L id) :
    (U₀.to m).readPair i (p.to m) w L id ∧ Has L ((U₀.to m).signed k (a ∘ m)) w := by
  let g := h.lang.pull f
  let y := g.atom (a₀.pull f)
  let r := p₀.pull f
  have e := g.board.follows r k y
  have z := g.board.includes r k y
  cases k <;> exact ⟨Language.weakenPair (U₀ := U₀.to m) e u,
    fromPair g w₀ u (a₀.pull f) _ z⟩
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
open Annotated.Layered.Mahlo.VTree (hi)
namespace Alphabet
variable (U₀ : Alphabet X)
def spelling (i : Nat) :=
  funOf U₀.A (U₀.Formulas i) ((U₀.to Prod.fst).atom i Prod.snd)
def inscription (i : Nat) (a : Obj X) :=
  call U₀.A (U₀.Formulas i) (U₀.spelling i) a
def archive (i : Nat) (D : Grid X) := hi D U₀.A (U₀.Formulas i) (U₀.spelling i)
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
theorem spelling : TermAt E (U₀.spelling i) (line U₀.A (U₀.Formulas i)) :=
  funLam h.atoms.size h.formulas ((h.pull h.atoms.size.drop).atom h.atoms.size.var)
theorem inscription (a₀ : TermAt E a U₀.A) :
    EqAt E (U₀.inscription i a) (U₀.atom i a) (U₀.Formulas i) :=
  beta h.atoms.size (h.formulas.wk h.atoms.size.drop)
    ((h.pull h.atoms.size.drop).atom h.atoms.size.var) a₀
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
namespace Certified
variable (h : Certified E i U₀ H)
include h
open Annotated.Layered.Mahlo.Place (right)
variable {k k₁ k₂ : Bool} {b c : Obj X}
theorem discharge (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A)
    (u : U₀.assumes i E H p k a) (v : U₀.done i E H (U₀.put i p k a)) :
    U₀.done i E H p := by
  cases k
  · exact h.cut p₀ (h.lang.atom a₀) u v
  · exact h.cut p₀ (h.lang.atom a₀) v u

theorem after (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A)
    (u : U₀.assumes i E H p k a) (b₀ : TermAt E b U₀.A) (j : Bool) :
    U₀.assumes i E H (U₀.put i p j b) k a :=
  (h.grows.increment h.lang (!k) (h.lang.atom a₀)).step (.refl _) p₀ (h.heading p₀ b₀ j)
    (h.lang.board.follows p₀ j (h.lang.atom b₀)) u

omit [WithTrees] in
theorem opposite {w : Obj X} (w₀ : Here E U₀.pt w) (a₀ : TermAt E a U₀.A) (k : Bool)
    (u : Has E (U₀.signed k a) w) (b : Has E (U₀.signed (!k) a) w) :
    Halt E U₀.pt w := by
  let v := (h.lang.atoms.part a₀).typed
  cases k
  · exact h.lang.site.against v w₀ u b
  · exact h.lang.site.against v w₀ b u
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
open Annotated.Layered.Mahlo.Place (right)
variable {k k₁ k₂ : Bool} {b c : Obj X}
theorem inferTwo (p₀ : U₀.live i E p)
    (a₀ : TermAt E a U₀.A) (k : Bool) (b₀ : TermAt E b U₀.A) (k₁ : Bool)
    (c₀ : TermAt E c U₀.A) (k₂ : Bool)
    (old : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
      Arrow L E m → Here L (U₀.pt.to m) w →
      Has L ((U₀.to m).signed k (a ∘ m)) w → Has L ((U₀.to m).signed k₁ (b ∘ m)) w →
      Has L ((U₀.to m).signed k₂ (c ∘ m)) w)
    (v : U₀.assumes i E H p k a) (u : U₀.assumes i E H p k₁ b) :
    U₀.assumes i E H p k₂ c := by
  let z := h.heading p₀ c₀ (!k₂)
  let y := h.heading z a₀ k
  let x := h.heading y b₀ k₁
  refine h.discharge z a₀ (h.after p₀ a₀ v c₀ (!k₂))
    (h.discharge y b₀ (h.after z b₀ (h.after p₀ b₀ u c₀ (!k₂)) a₀ k) (h.leaf x ?_))
  intro Y L m w f w₀ _ q
  obtain ⟨q',s⟩ := h.headRead y b₀ k₁ f w₀ q
  obtain ⟨q'',t⟩ := h.headRead z a₀ k f w₀ q'
  let r := (h.headRead p₀ c₀ (!k₂) f w₀ q'').2
  exact (h.pull f).opposite w₀ (c₀.pull f) k₂ (old f w₀ t s) r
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
open Annotated.Layered.Mahlo.Place (right)
variable {k k₁ k₂ : Bool} {b c : Obj X}
theorem inferOne (p₀ : U₀.live i E p)
    (a₀ : TermAt E a U₀.A) (k : Bool) (b₀ : TermAt E b U₀.A) (k₁ : Bool)
    (old : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
      Arrow L E m → Here L (U₀.pt.to m) w →
      Has L ((U₀.to m).signed k (a ∘ m)) w → Has L ((U₀.to m).signed k₁ (b ∘ m)) w)
    (v : U₀.assumes i E H p k a) :
    U₀.assumes i E H p k₁ b :=
  h.inferTwo p₀ a₀ k a₀ k b₀ k₁ (fun g u s _ => old g u s) v v

theorem inferMany (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A)
    (v₀ : TermAt E I (Marks i U₀.C)) (f₀ : TermAt E f (line (Slots i U₀.C I) U₀.A))
    (old : U₀.entail E i p.pt a I f)
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
      Arrow L E m → TermAt L x (Slots i U₀.C I ∘ m) →
      (U₀.to m).assumes i L (H.to m) (p.to m) true
        ((U₀.to m).name i (I ∘ m) (f ∘ m) x)) :
    U₀.assumes i E H p true a := by
  refine h.archived (h.heading p₀ a₀ false) a₀ v₀ f₀ old
    (h.reflexive (h.lang.atom a₀) (.refl E) p₀) ?_
  intro Y L m x g x₀
  let k := h.pull g
  let y := k.lang.cite (v₀.pull g) (f₀.pull g) x₀
  exact k.after (p₀.pull g) y (k := true) (u g x₀) (a₀.pull g) false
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
open Annotated.Layered.Mahlo.Place (right)
variable {k k₁ k₂ : Bool} {b c : Obj X}
theorem changeSign (p₀ : U₀.live i E p) (e : EqAt E x y (U₀.Formulas i)) (k : Bool)
    (u : U₀.done i E H (U₀.add i p k x)) : U₀.done i E H (U₀.add i p k y) := by
  let a := h.lang.formulas
  let G : Test X :=
    ⟨fun L m t => (U₀.to m).done i L (H.to m) ((U₀.to m).add i (p.to m) k t)⟩
  have g : Test.Real E i (U₀.Formulas i) G := by
    intro Y L m t f t₀
    have v := h.real f ((h.lang.board.pull f).extend (p₀.pull f) k t₀)
    cases k <;> exact v
  exact Test.Real.transport (F := G) g a e.first e.second (Coin.ofEq a e.first e) u

theorem sameSign (p₀ : U₀.live i E p) (e : EqAt E x y (U₀.Formulas i)) (k : Bool) :
    U₀.done i E H (U₀.add i p k x) ↔ U₀.done i E H (U₀.add i p k y) :=
  ⟨h.changeSign p₀ e k,h.changeSign p₀ e.rev k⟩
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
namespace Shows
variable (s : Shows E i U₀ H R)
include s
theorem quoted (a₀ : TermAt E a U₀.A) (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w ↔
      U₀.assumes i E H (U₀.table i w) true a :=
  let e := s.proof.lang.inscription a₀
  (s.truth e.first w₀).trans (s.proof.sameSign (s.allowed w₀) e false)

theorem denied (a₀ : TermAt E a U₀.A) (w₀ : U₀.valid i E w) :
    Has E (Mahlo.Place.no (R.place i U₀) (right (U₀.archive i R.deck) a)) w ↔
      U₀.assumes i E H (U₀.table i w) false a :=
  let e := s.proof.lang.inscription a₀
  (s.denial e.first w₀).trans (s.proof.sameSign (s.allowed w₀) e true)

theorem library : Batch E (R.place i U₀) i i U₀.A (U₀.archive i R.deck) :=
  alongFamily s.batch s.proof.lang.atoms.size s.proof.lang.spelling
end Shows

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
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
open Annotated.Layered.Ground.Width.SameLevel (Spans)
open Annotated.Layered.Ground.Width.SameLevel.Citation (Coincide Everywhere Atom)
open Annotated.Layered.Mahlo.Place (both paired)
variable {b c : Obj X}
theorem entire (a₀ : TermAt E a U₀.A) (J₀ : TermAt E J (Marks i U₀.C))
    (g₀ : TermAt E g (line (Slots i U₀.C J) U₀.A))
    (v : Coincide E U₀.pt (right U₀.obs a)
      (gather (Slots i U₀.C J) (hi U₀.obs (Slots i U₀.C J) U₀.A g))) (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w ↔
      Has E (gather (Slots i U₀.C J)
        (hi (U₀.archive i R.deck) (Slots i U₀.C J) U₀.A g)) w := by
  let h := s.proof
  let k := slotsAt h.lang.content J₀
  let p := alongFamily h.lang.atoms k g₀
  let q := alongFamily s.library k g₀
  constructor
  · intro u
    refine q.bring w₀ ?_
    intro Y L m x f x₀
    let d := s.pull f
    let z := w₀.pull f
    let e := d.proof.lang.cite (J₀.pull f) (g₀.pull f) x₀
    apply (d.quoted e z).mpr
    refine d.proof.inferOne (d.allowed z) (a₀.pull f) true e true ?_
      ((d.quoted (a₀.pull f) z).mp (Able.pull u f))
    intro Z K n t l t₀ y
    let r := f.comp l
    exact (p.pull r).apply t₀ ((v r t₀).mp y) (x₀.pull l)
  · intro u
    refine (s.quoted a₀ w₀).mpr (h.inferMany (s.allowed w₀) a₀ J₀ g₀ ?_ ?_)
    · intro Y L m t f t₀ _ d
      exact (v f t₀).mpr ((p.pull f).bring t₀ (fun e l => d e l))
    · intro Y L m x f x₀
      let d := s.pull f
      let e := d.proof.lang.cite (J₀.pull f) (g₀.pull f) x₀
      exact (d.quoted e (w₀.pull f)).mp ((q.pull f).apply (w₀.pull f) (Able.pull u f) x₀)
end Shows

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
theorem readCover (p₀ : U₀.live i E p) (b : U₀.atomic i p E id)
    (z : (U₀.cover i (F.meet (U₀.recover i))).here E p) :
    (U₀.terminal i).here E p := by
  obtain ⟨a,a₀,I,k,f,f₀,e,h₀,v₀⟩ := z
  intro Y L m w r w₀ y u
  let v := h.pull r
  have u₀ := h.atomMore p₀ a₀ b true
  let q := h₀.2 (.refl E) u₀
  refine q r w₀ y (v.hit (p₀.pull r) (a₀.pull r) w₀ true u (e r w₀ y ?_))
  intro Z J n x s x₀
  let g := r.comp s
  let d := h.pull g
  let z₀ := d.cite (k.pull g) (f₀.pull g) x₀
  let c := p₀.pull g
  let a₁ := d.atoms.part z₀
  let y₁ := w₀.pull s
  have u₁ := persist (v.pair (p₀.pull r) w₀) s u
  have b₁ := persist (h.atomic p₀) g b
  let q₁ := (v₀ g x₀).2 (.refl J) (d.atomMore c z₀ b₁ false)
  refine a₁.extract y₁ (d.site.dismiss (d.site.fitsNo a₁.typed) y₁ ?_)
  intro W K l t j₁ t₀ u₂ z₁
  let d₁ := d.pull j₁
  have u₃ := persist (d.pair c y₁) j₁ u₁
  have u₄ := d₁.forwardPair (p := p.to (m ∘ n ∘ l)) (y₁.pull j₁) t₀ u₂ u₃
  have y₃ := d.site.chain j₁ (c.base.pull j₁) (y₁.pull j₁) t₀ ((y.pull s).pull j₁) u₂
  exact q₁ j₁ t₀ y₃ (d₁.hit (c.pull j₁) (z₀.pull j₁) t₀ false u₄ z₁)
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
omit h [WithTrees] [WithComputation] [Low i] in
theorem mismatch [Low j] (w₀ : Bit E (U₀.flag i t))
    (y : U₀.tag i t true E) (z : U₀.tag i t false E)
    (v₀ : Say E j P) : P E id :=
  impossible ((Coin.rev y (bit E) w₀ (trueBit E)).trans z
    (bit E) (trueBit E) w₀ (falseBit E)) v₀

theorem readStep (p₀ : U₀.live i E p) (b : U₀.atomic i p E id)
    (z : (U₀.action i (F.meet (U₀.recover i))).here E p) :
    (U₀.terminal i).here E p := by
  refine parts z (h.terminal (.refl E) p₀) ?_ ?_ ?_ ?_
  · exact fun _ y => y
  · intro Y L m f e
    obtain ⟨t,t₀,u,v,_⟩ := e
    exact mismatch ((h.pull f).flag t₀) (b.1 f t₀ u) v (h.terminal f (p₀.pull f))
  · intro Y L m f e
    obtain ⟨t,t₀,u,v,_⟩ := e
    exact mismatch ((h.pull f).flag t₀) (b.2 f t₀ u) v (h.terminal f (p₀.pull f))
  · intro Y L m f e
    exact (h.pull f).readCover (F := F.to m) (p₀.pull f) (persist (P := U₀.atomic i p) (m := m) (h.atomic p₀) f b) e
end Language
namespace Certified
variable [Recipes] [WithTrees] (h : Certified E i U₀ H)
include h
theorem readback (p₀ : U₀.live i E p) (b : U₀.atomic i p E id)
    (v₀ : U₀.done i E H p) : (U₀.terminal i).here E p := by
  refine h.induction h.lang.restore ?_ p₀ v₀ (.refl E) b
  intro Y L m r f r₀ _ z Z K n g e
  let a := h.pull f
  have w := Claim.Real.further (a.actReal (Claim.Real.meet a.real a.lang.restore)) r₀ z g
  exact (a.lang.pull g).readStep (F := (U₀.closes i H).to (m ∘ n)) (r₀.pull g) e w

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
namespace Alphabet
variable (U₀ : Alphabet X)
def initial (i : Nat) (w a b : Obj X) : Desk X :=
  ⟨w,startWith (U₀.Formulas i) (U₀.atom i a),startWith (U₀.Formulas i) (U₀.atom i b)⟩
end Alphabet

omit [WithTrees] [Recipes] [WithComputation] in
theorem fromConstant [Fits j] (d : Form E A j) (t₀ : TermAt E t A) (x₀ : TermAt E x A)
    (v : Occurs E j A (startWith A t) x) : Coin E j A t x := by
  obtain ⟨n,n₀,y⟩ := v
  let q := constantEq d t₀ n₀
  exact Coin.trans (Coin.ofEq d t₀ q.rev) y d t₀ q.first x₀
namespace Language
variable (h : Language E i U₀)
include h

theorem cleanStart (a₀ : TermAt E a U₀.A) :
    U₀.clean i (startWith (U₀.Formulas i) (U₀.atom i a)) E id := by
  intro Y L m x f x₀ v
  let d := h.pull f
  let t := d.atom (a₀.pull f)
  exact Test.Real.transport (d.tagTest true) d.formulas t x₀
    (fromConstant d.formulas t x₀ v) (d.stampTrue (a₀.pull f))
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

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Language
variable (h : Language E i U₀)
include h

theorem readStart (a₀ : TermAt E a U₀.A) (w₀ : Here E U₀.pt w) (k : Bool)
    (u : Has E (U₀.signed k a) w) :
    U₀.require i k (startWith (U₀.Formulas i) (U₀.atom i a)) w E id := by
  intro Y L m x f x₀ v _
  let d := h.pull f
  let t := d.atom (a₀.pull f)
  exact Test.Real.transport (d.part k (w₀.pull f)) d.formulas t x₀
    (fromConstant d.formulas t x₀ v) ((d.sayLetter k (a₀.pull f) (w₀.pull f)).mpr
      (Able.pull u f))

theorem startAt {b : Obj X} (w₀ : Here E U₀.pt w) (a₀ : TermAt E a U₀.A)
    (b₀ : TermAt E b U₀.A) : U₀.live i E (U₀.initial i w a b) :=
  ⟨w₀,constant h.formulas (h.atom a₀),constant h.formulas (h.atom b₀)⟩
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

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
open Annotated.Layered.Ground.Width.SameLevel (Spans)
open Annotated.Layered.Ground.Width.SameLevel.Citation (Coincide Everywhere Atom)
open Annotated.Layered.Mahlo.Place (both paired)
variable {b c : Obj X}
theorem handoff (a₀ : TermAt E a U₀.A) (b₀ : TermAt E b U₀.A)
    (v : Everywhere E U₀.pt (right U₀.obs a))
    (u : Coincide E U₀.pt (right U₀.obs b) U₀.pt.stop) :
    Ground.Width.SameLevel.Citation.Handoff E U₀.pt (R.place i U₀) U₀.A U₀.obs
      (U₀.archive i R.deck) := by
  constructor
  intro w w₀
  let h := s.proof
  let g := h.lang
  let p₀ := g.startAt w₀ a₀ b₀
  refine ⟨_,s.point p₀,?_,?_⟩
  · intro e
    let z := h.readback p₀ ⟨g.cleanStart a₀,g.cleanStart b₀⟩ ((s.halted p₀).mp e)
    have r : Has E (U₀.signed false b) w := by
      refine g.site.dismiss (g.atoms.part b₀).typed w₀ ?_
      intro Y L m t f t₀ _ k
      exact (u f t₀).mp k
    exact z (.refl E) w₀ (g.site.stay (.refl _) w₀)
      ⟨g.readStart a₀ w₀ true (v (.refl _) w₀),g.readStart b₀ w₀ false r⟩
  · intro x x₀ e
    let y := g.inscription x₀
    exact (s.atTable y.first p₀).mpr
      (h.replaceResult p₀ y.rev (h.fromOld p₀ x₀ e))

end Shows

end Annotated.Layered.Ground.Tableau
