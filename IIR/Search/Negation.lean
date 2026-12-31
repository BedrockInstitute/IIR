module

public import IIR.Search.Valuation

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

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
open Annotated.Layered.StableTest.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}

omit [BottomRoom] in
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

section
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
variable [BottomRoom]
open Annotated.Layered.StableTest.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}
variable (c : Defined E i U₀ d)
include c

section
theorem noNot (x₀ : U₀.active i E x) (w₀ : U₀.valid i E w) :
    Has E (Mahlo.Place.no (R.place i U₀) (right R.deck (d.negative i U₀ x))) w ↔
    Has E (right R.deck x) w := by
  let a := s.allowed w₀
  let k := s.proof
  exact (s.denial (c.negative x₀) w₀).trans ((k.nodeLaw a c.letter c.size (c.pair x₀ x₀)).trans
    ((k.paired c a x₀ x₀).trans (and_self_iff.trans (s.truth x₀ w₀).symm)))

theorem negation (x₀ : U₀.active i E x) (w₀ : U₀.valid i E w) :
    Has E (right R.deck (d.negative i U₀ x)) w ↔
      Has E (Mahlo.Place.no (R.place i U₀) (right R.deck x)) w := by
  let u := s.fits x₀
  let y := c.negative x₀
  constructor
  · intro v
    refine s.site.dismiss u w₀ ?_
    intro Y L m t f t₀ e z
    let g := s.pull f
    exact g.site.against (g.fits (y.pull f)) t₀
      ((g.noNot (c.pull f) (x₀.pull f) t₀).mpr z)
      (s.goes y f (w₀.pull f) t₀ e (Able.pull v f))
  · intro v
    refine (s.fixed y).extract w₀ (s.site.dismiss (s.site.fitsNo (s.fits y)) w₀ ?_)
    intro Y L m t f t₀ e z
    let g := s.pull f
    exact g.site.refute (g.fits (x₀.pull f)) (w₀.pull f) (Able.pull v f) t₀ e
      ((g.noNot (c.pull f) (x₀.pull f) t₀).mp z)

end

section
theorem allRead (w₀ : U₀.valid i E w) (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i))) :
    Has E (right R.deck (d.allOf i U₀ I f)) w ↔
      U₀.followsAll i E H (U₀.table i w) I f :=
  let t₀ := c.lang.comp c.letter v₀ f₀
  (s.negation c t₀ w₀).trans ((s.denial t₀ w₀).trans
    (s.proof.nodeLaw (s.allowed w₀) c.letter v₀ f₀))

theorem readMeet (x₀ : U₀.active i E x) (y₀ : U₀.active i E y) (w₀ : U₀.valid i E w) :
    Has E (right R.deck ((d.ops i U₀).meet x y)) w ↔
      Has E (right R.deck x) w ∧ Has E (right R.deck y) w :=
  (s.allRead c w₀ c.size (c.pair x₀ y₀)).trans ((s.proof.paired c (s.allowed w₀) x₀ y₀).trans
    (and_congr (s.truth x₀ w₀).symm (s.truth y₀ w₀).symm))

omit [WithTrees] [BottomRoom] [WithComputation] [Deep i] [Recipes] c s in
theorem alongFamily {j l : Nat} (v : Batch E M j l T D)
    (I₀ : Form E I i) (f₀ : TermAt E f (line I T)) :
    Batch E M i l I (hi D I T f) :=
  ⟨I₀,fun e x₀ => v.item e (use (I₀.wk e) (v.size.wk e) (f₀.pull e) x₀)⟩

end

section
theorem readAll (w₀ : U₀.valid i E w) (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i))) :
    Has E (right R.deck (d.allOf i U₀ I f)) w ↔
      Has E (gather (Slots i U₀.C I) (hi R.deck (Slots i U₀.C I) (U₀.Formulas i) f)) w := by
  let k := slotsAt c.lang.content v₀
  let z := alongFamily s.batch k f₀
  rw [s.allRead c w₀ v₀ f₀]
  constructor
  · intro v
    refine z.bring w₀ ?_
    intro Y L m x g x₀
    let a := use (k.wk g) (c.lang.formulas.wk g) (f₀.pull g) x₀
    exact ((s.pull g).truth a (w₀.pull g)).mpr (v g x₀)
  · intro v Y L m x g x₀
    let a := use (k.wk g) (c.lang.formulas.wk g) (f₀.pull g) x₀
    exact ((s.pull g).truth a (w₀.pull g)).mp
      ((z.pull g).apply (w₀.pull g) (Able.pull v g) x₀)

end

end Shows

end

section
open Annotated.Layered.Mahlo.Place (right)

theorem fromPair (h : Language E i U₀) [BottomRoom] (w₀ : Here E U₀.pt w)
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
variable [BottomRoom]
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

end

section
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
variable [BottomRoom]
open Annotated.Layered.StableTest.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}

theorem truthAtom (a₀ : TermAt E a U₀.A)
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
      Arrow L E m → Here L (U₀.pt.to m) w → Has L (right (U₀.obs ∘ m) (a ∘ m)) w)
    (w₀ : U₀.valid i E w) : Has E (right R.deck (U₀.atom i a)) w :=
  (s.truth (s.proof.lang.atom a₀) w₀).mpr
    (s.proof.fromOld (s.allowed w₀) a₀ (v (.refl E) (s.allowed w₀).base))

theorem logic (c : Defined E i U₀ d)
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
      Here L (U₀.pt.to m) w → Has L (right (U₀.obs ∘ m) (d.unit ∘ m)) w) :
    StableTest.Width.Logic E i U₀.C (U₀.Formulas i) (d.ops i U₀) (R.place i U₀) R.deck :=
  ⟨c.syntaxAt,s.site,fun g => (s.pull g).fixed,
    fun g w₀ => (s.pull g).truthAtom (c.letter.pull g) (fun f => v (g.comp f)) w₀,
    fun g => (s.pull g).negation (c.pull g),fun g => (s.pull g).readMeet (c.pull g),
    fun g v₀ f₀ w₀ => (s.pull g).readAll (c.pull g) w₀ v₀ f₀⟩

end Shows

end

section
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
variable [BottomRoom]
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

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
open Annotated.Layered.Mahlo.Place (right)
variable {k k₁ k₂ : Bool} {b c : Obj X}

section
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

omit [WithTrees] [BottomRoom] in
theorem opposite {w : Obj X} (w₀ : Here E U₀.pt w) (a₀ : TermAt E a U₀.A) (k : Bool)
    (u : Has E (U₀.signed k a) w) (b : Has E (U₀.signed (!k) a) w) :
    Halt E U₀.pt w := by
  let v := (h.lang.atoms.part a₀).typed
  cases k
  · exact h.lang.site.against v w₀ u b
  · exact h.lang.site.against v w₀ b u

end

section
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

end

section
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

end

end Certified

end Annotated.Layered.Tableau
