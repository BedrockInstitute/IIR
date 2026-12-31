module

public import IIR.Search.Atoms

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

section
variable {k : Bool} (c : Pivot E i U₀ H t k F)
include c

theorem enterAbove (r₀ : U₀.live i E r)
    (s : F.here E r) (x₀ : U₀.active i E x)
    (o : U₀.mem i E (U₀.add i r k t) true x) (v : (U₀.requireAll i H r).here E x) :
    U₀.done i E H r := by
  cases k
  · exact h.fromAbove r₀ x₀ o v
  · refine Occurs.split h.lang.formulas r₀.yes c.active x₀ o (h.atDesk r₀) ?_ ?_
    · intro Y L m f e
      let d := h.pull f
      let b := d.lang.formulas
      have u := Test.Real.further (h.requireAll r₀) x₀ v f
      refine c.above rfl f (r₀.pull f) (Claim.Real.further c.stable.real r₀ s f) ?_
      exact Test.Real.transport (d.requireAll (r₀.pull f)) b (x₀.pull f) (c.active.pull f)
        (Coin.rev e b (c.active.pull f) (x₀.pull f)) u
    · intro Y L m f a
      exact (h.pull f).fromAbove (r₀.pull f) (x₀.pull f) a
        (Test.Real.further (h.requireAll r₀) x₀ v f)

theorem enterBelow (r₀ : U₀.live i E r)
    (s : F.here E r) (x₀ : U₀.active i E x)
    (o : U₀.mem i E (U₀.add i r k t) false x) (v : (U₀.offerAt i H r).here E x) :
    U₀.done i E H r := by
  cases k
  · refine Occurs.split h.lang.formulas r₀.no c.active x₀ o (h.atDesk r₀) ?_ ?_
    · intro Y L m f e
      let d := h.pull f
      let b := d.lang.formulas
      have u := Test.Real.further (h.offerAt r₀) x₀ v f
      refine c.below rfl f (r₀.pull f) (Claim.Real.further c.stable.real r₀ s f) ?_
      exact Test.Real.transport (d.offerAt (r₀.pull f)) b (x₀.pull f) (c.active.pull f)
        (Coin.rev e b (c.active.pull f) (x₀.pull f)) u
    · intro Y L m f a
      exact (h.pull f).fromBelow (r₀.pull f) (x₀.pull f) a
        (Test.Real.further (h.offerAt r₀) x₀ v f)
  · exact h.fromBelow r₀ x₀ o v

end

section
variable {k : Bool}

omit [WithTrees] [BottomRoom] [Deep i] [WithComputation] h in
theorem mapTarget (e : U₀.extendsTo i E p (U₀.add i r k t)) (d : Arrow L E m) :
    (U₀.to m).extendsTo i L (p.to m) ((U₀.to m).add i (r.to m) k (t ∘ m)) := by
  cases k <;> exact e.pull d

omit [WithTrees] [BottomRoom] [Deep i] [WithComputation] h in
theorem targetPoint (e : U₀.extendsTo i E p (U₀.add i r k t)) :
    Way E U₀.pt p.pt r.pt := by
  cases k <;> exact e.point

variable (c : Pivot E i U₀ H t k F)
include c

omit [BottomRoom] in
theorem commute (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (d : Bool) (x₀ : U₀.active i E x)
    (u : (U₀.aim i H t k F).here E (U₀.add i p d x)) :
    U₀.done i E H (U₀.add i r d x) := by
  let b := h.lang.board
  let y := b.extend r₀ d x₀
  exact u (.refl _) y (b.swapLast p₀ r₀ k c.active e d x₀)
    (c.stable.step (.refl _) r₀ y (b.follows r₀ d x₀) s)

end

section
variable {k : Bool} (c : Pivot E i U₀ H t k F)
include c

section
theorem passUp (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (u : (U₀.up i ((U₀.closes i H).meet (U₀.aim i H t k F))).here E p) :
    U₀.done i E H r := by
  obtain ⟨x,x₀,o,a,v⟩ := u
  refine h.enterAbove c r₀ s x₀ (e.left (.refl E) x₀ o) ⟨a,?_⟩
  intro Y L m z f z₀
  let b := h.pull f
  let y := b.lang.child (x₀.pull f) z₀
  exact b.commute (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
    (Claim.Real.further c.stable.real r₀ s f) false y (v f z₀).2

theorem passDown (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (u : (U₀.down i ((U₀.closes i H).meet (U₀.aim i H t k F))).here E p) :
    U₀.done i E H r := by
  obtain ⟨x,x₀,o,a,z,z₀,v⟩ := u
  exact h.enterBelow c r₀ s x₀ (e.right (.refl E) x₀ o)
    ⟨a,_,z₀,h.commute c p₀ r₀ e s true (h.lang.child x₀ z₀) v.2⟩

end

section
theorem passOld (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (u : (U₀.cover i ((U₀.closes i H).meet (U₀.aim i H t k F))).here E p) :
    U₀.done i E H r := by
  obtain ⟨a,a₀,I,v,q,q₀,l,w,z⟩ := u
  let y := h.lang.atom a₀
  refine h.archived r₀ a₀ v q₀ (h.lang.earlier p₀.base r₀.base (targetPoint e) l)
    (h.commute c p₀ r₀ e s true y w.2) ?_
  intro Y L m x f x₀
  let b := h.pull f
  let a₁ := b.lang.atom (b.lang.cite (v.pull f) (q₀.pull f) x₀)
  exact b.commute (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
    (Claim.Real.further c.stable.real r₀ s f) false a₁ (z f x₀).2

theorem traverse (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (u : (U₀.action i ((U₀.closes i H).meet (U₀.aim i H t k F))).here E p) :
    U₀.done i E H r := by
  refine parts u (h.atDesk r₀) ?_ ?_ ?_ ?_
  · intro Y L m f z
    let g := (h.pull f).lang
    exact c.stop f (r₀.pull f) (Claim.Real.further c.stable.real r₀ s f)
      (g.terminalLift z (p₀.pull f) (g.board.extend (r₀.pull f) k (c.active.pull f)) (mapTarget e f))
  · intro Y L m f z
    exact (h.pull f).passUp (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
      (Claim.Real.further c.stable.real r₀ s f) z
  · intro Y L m f z
    exact (h.pull f).passDown (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
      (Claim.Real.further c.stable.real r₀ s f) z
  · intro Y L m f z
    exact (h.pull f).passOld (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
      (Claim.Real.further c.stable.real r₀ s f) z

end

section
theorem settle (r₀ : U₀.live i E r)
    (v : U₀.done i E H (U₀.add i r k t)) (w : F.here E r) : U₀.done i E H r := by
  let q := h.lang.board.extend r₀ k c.active
  have b : U₀.represent i E (U₀.aim i H t k F) := h.aiming c.stable.real c.active k
  refine h.induction b ?_ q v (.refl E) r₀ (h.lang.board.stay q) w
  intro Y L m x f x₀ _ z Z J n y g y₀ e s
  let a := h.pull f
  have u := Claim.Real.further (a.actReal (Claim.Real.meet a.real (Claim.Real.pull b f))) x₀ z g
  exact (a.pull g).traverse (c.pull (f.comp g)) (x₀.pull g) y₀ e s u

end

end

end Certified

section
namespace Alphabet
variable (U₀ : Alphabet X)
def increment (i : Nat) (F : Claim X) (k : Bool) (t : Obj X) : Claim X :=
  ⟨fun L m r => F.run L m ((U₀.to m).add i r k (t ∘ m))⟩
def demandAt (i : Nat) (H : Test X) (t : Obj X) : Claim X :=
  ⟨fun L m r => ((U₀.to m).requireAll i (H.to m) r).here L (t ∘ m)⟩
end Alphabet

theorem Persistent.increment (s : Persistent E i U₀ F) (a : Language E i U₀)
    (k : Bool) (t₀ : U₀.active i E t) : Persistent E i U₀ (U₀.increment i F k t) := by
  constructor
  · intro Y L m x f x₀
    have q := s.real f ((a.pull f).board.extend x₀ k (t₀.pull f))
    cases k <;> exact q
  · intro Y L m p r f p₀ r₀ e v
    let b := (a.pull f).board
    let u := t₀.pull f
    exact s.step f (b.extend p₀ k u) (b.extend r₀ k u) (b.keep p₀ r₀ e k u) v
namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
theorem grows : Persistent E i U₀ (U₀.closes i H) :=
  ⟨h.real,fun f => (h.pull f).monotone⟩
omit [BottomRoom] in
theorem stops : Persistent E i U₀ (U₀.terminal i) :=
  ⟨h.lang.terminal,fun f p₀ r₀ e v => (h.lang.pull f).terminalLift v p₀ r₀ e⟩
end Certified

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

section
theorem preserved (t₀ : U₀.active i E t) : Persistent E i U₀ (U₀.demandAt i H t) := by
  constructor
  · intro Y L m r f r₀
    exact Test.Real.atTerm ((h.pull f).requireAll r₀) (t₀.pull f)
  · intro Y L m p r f p₀ r₀ e v
    refine ⟨v.1,?_⟩
    intro Z K n x g x₀
    let d := f.comp g
    let b := (h.pull d).lang
    let y := b.child (t₀.pull d) x₀
    let a := p₀.pull g
    let c := r₀.pull g
    exact (h.pull d).monotone (b.board.extend a false y) (b.board.extend c false y)
      (b.board.keep a c (e.pull g) false y) (v.2 g x₀)

theorem discard (r₀ : U₀.live i E r) (t₀ : U₀.active i E t) (k : Bool)
    (a : U₀.tag i t false E) (w : (U₀.terminal i).here E (U₀.add i r k t)) :
    U₀.done i E H r := by
  refine h.leaf r₀ ?_
  intro Y L m u f u₀ y e
  have z := (h.lang.pull f).addComposite (r₀.pull f) u₀ (t₀.pull f) k e (Coin.pull a f)
  cases k <;> exact w f u₀ y z

end

section
theorem twoLeaves (r₀ : U₀.live i E r) (t₀ : U₀.active i E t)
    (u : (U₀.terminal i).here E (U₀.add i r true t))
    (v : (U₀.terminal i).here E (U₀.add i r false t)) :
    U₀.done i E H r := by
  refine h.leaf r₀ ?_
  intro Y L m w f w₀ y s
  let a := h.lang.pull f
  let d := a.atoms.part (a.letter (t₀.pull f))
  refine v f w₀ y (a.addTruth (r₀.pull f) w₀ (t₀.pull f) false s (a.site.dismiss d.typed w₀ ?_))
  intro Z K n x g x₀ e b
  let c := f.comp g
  let j := a.pull g
  have q := persist (a.pair (r₀.pull f) w₀) g s
  have z := j.forwardPair (p := r.to (m ∘ n)) (w₀.pull g) x₀ e q
  let l := h.lang.site.chain c (r₀.base.pull c) (w₀.pull g) x₀ (y.pull g) e
  exact u c x₀ l (j.addTruth (r₀.pull c) x₀ (t₀.pull c) true z b)

end

end Certified

section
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
variable [BottomRoom]
omit [BottomRoom] in
theorem cutReal : Test.Real E (i+1) (U₀.Formulas i) (U₀.cut i H) := by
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

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

theorem onLeaf (t₀ : U₀.active i E t) :
    Pivot E i U₀ H t false (U₀.increment i (U₀.terminal i) true t) := by
  refine ⟨t₀,h.stops.increment h.lang true t₀,?_,(by intro e; cases e),?_⟩
  · intro Y L m r f r₀ v u
    exact (h.pull f).twoLeaves r₀ (t₀.pull f) v u
  · intro _ Y L m r f r₀ v u
    exact (h.pull f).discard r₀ (t₀.pull f) true u.1 v

theorem onPrincipal (t₀ : U₀.active i E t)
    (ih : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (U₀.interval i t ∘ m) → (U₀.cut i H).run L m ((U₀.to m).kid i (t ∘ m) x)) :
    Pivot E i U₀ H t false (U₀.demandAt i H t) := by
  refine ⟨t₀,h.preserved t₀,?_,(by intro e; cases e),?_⟩
  · intro Y L m r f r₀ v u
    exact (h.pull f).discard r₀ (t₀.pull f) false v.1 u
  · intro _ Y L m r f r₀ v u
    obtain ⟨_,x,x₀,w⟩ := u
    exact ih f x₀ (.refl L) r₀ w (v.2 (.refl L) x₀)

end Certified

end Annotated.Layered.Tableau
