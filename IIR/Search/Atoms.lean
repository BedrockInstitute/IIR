module

public import IIR.Search.Monotonicity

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

section
variable [Recipes] [WithTrees]

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

theorem actReal (d : U₀.represent i E G) :
    U₀.represent i E (U₀.action i G) :=
  fun f a => h.lang.regular.real (.refl E) d f a

theorem monotone (p₀ : U₀.live i E p) (r₀ : U₀.live i E r) (e : U₀.extendsTo i E p r)
    (t : U₀.done i E H p) : U₀.done i E H r := by
  refine h.induction h.weakenAt ?_ p₀ t (.refl E) r₀ e
  intro Y L m x f x₀ _ z Z K n y g y₀ v
  let a := h.pull f
  have w := Claim.Real.further (a.actReal (Claim.Real.meet a.real a.weakenAt)) x₀ z g
  exact (a.pull g).widen (x₀.pull g) y₀ w v

theorem extra (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (k : Bool) (z : U₀.done i E H p) : U₀.done i E H (U₀.add i p k t) :=
  h.monotone p₀ (h.lang.board.extend p₀ k t₀) (h.lang.board.follows p₀ k t₀) z

end Certified

section
namespace Alphabet
variable (U₀ : Alphabet X)
def clean (i : Nat) (s : Obj X) : Question X :=
  fun L m => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃x : Obj Z⦄, Arrow K L n →
    TermAt K x (U₀.Formulas i ∘ m ∘ n) →
    Occurs K (i+1) (U₀.Formulas i ∘ m ∘ n) (s ∘ m ∘ n) x →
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
    Say E (i+1) (U₀.clean i w) := by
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

theorem atomic (p₀ : U₀.live i E p) : Say E (i+1) (U₀.atomic i p) :=
  (h.pureSide p₀.yes).pair (h.pureSide p₀.no)
theorem restore : U₀.represent i E (U₀.recover i) := by
  intro Y L m p r p₀
  exact ((h.pull r).atomic p₀).arrow (h.terminal r p₀)

theorem pureMore (r₀ : TermAt E q (Seq (U₀.Formulas i))) (t₀ : U₀.active i E t)
    (b : U₀.clean i q E id) (s : U₀.tag i t true E) :
    U₀.clean i (push (i+1) (U₀.Formulas i) t q) E id := by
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

end

end

namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]

section
variable [BottomRoom]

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

end

section
theorem readCover [BottomRoom] (p₀ : U₀.live i E p) (b : U₀.atomic i p E id)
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

end

end Language

section
namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
omit h [WithTrees] [WithComputation] [Deep i] in
theorem mismatch [Fits j] [BottomRoom] (w₀ : Bit E (U₀.flag i t))
    (y : U₀.tag i t true E) (z : U₀.tag i t false E)
    (v₀ : Say E j P) : P E id :=
  impossible ((Coin.rev y (bit E) w₀ (trueBit E)).trans z
    (bit E) (trueBit E) w₀ (falseBit E)) v₀

theorem readStep [BottomRoom] (p₀ : U₀.live i E p) (b : U₀.atomic i p E id)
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
variable [Recipes] [WithTrees] (h : Certified E i U₀ H) [BottomRoom]
include h
theorem readback (p₀ : U₀.live i E p) (b : U₀.atomic i p E id)
    (v₀ : U₀.done i E H p) : (U₀.terminal i).here E p := by
  refine h.induction h.lang.restore ?_ p₀ v₀ (.refl E) b
  intro Y L m r f r₀ _ z Z K n g e
  let a := h.pull f
  have w := Claim.Real.further (a.actReal (Claim.Real.meet a.real a.lang.restore)) r₀ z g
  exact (a.lang.pull g).readStep (F := (U₀.closes i H).to (m ∘ n)) (r₀.pull g) e w

end Certified

end

section
variable [Recipes] [WithTrees]

section
namespace Board
variable [Fits j] (b : Board E j M T)
include b
omit [WithComputation] [Recipes] [WithTrees] in
theorem swapLast (h : Opened E M T p) (z : Opened E M T r)
    (k : Bool) (t₀ : TermAt E t T) (e : Ext E j M T p (r.added j T k t))
    (d : Bool) (x₀ : TermAt E x T) :
    Ext E j M T (p.added j T d x) ((r.added j T d x).added j T k t) := by
  let a := b.extend z d x₀
  let c := b.extend z k t₀
  let g := b.extend a k t₀
  let v := b.keep z a (b.follows z d x₀) k t₀
  refine b.keepInside h g (e.comp v b h c g) d x₀ ?_
  let y := b.follows a k t₀
  have w := b.includes z d x₀
  cases d
  · exact y.right (.refl E) x₀ w
  · exact y.left (.refl E) x₀ w
end Board

namespace Language
variable (h : Language E i U₀)
include h
omit [WithTrees] in
theorem terminalLift (a : (U₀.terminal i).here E p)
    (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (v : U₀.extendsTo i E p r) : (U₀.terminal i).here E r := by
  intro Y J m w s w₀ d b
  let j₀ := h.site.chain s (p₀.base.pull s) (r₀.base.pull s) w₀ (v.point.pull s) d
  exact a s w₀ j₀ (Language.weakenPair (U₀ := U₀.to m) (v.pull s) b)
end Language

end

section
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

omit [WithTrees] [WithComputation] [Deep i] in
theorem Persistent.pull (s : Persistent E i U₀ F) (a : Arrow L E m) :
    Persistent L i (U₀.to m) (F.to m) :=
  ⟨Claim.Real.pull s.real a,fun d => s.step (a.comp d)⟩
namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
omit [BottomRoom] in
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

end

section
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
variable [BottomRoom]
omit [BottomRoom] in
theorem requireAll (r₀ : U₀.live i E r) :
    Test.Real E (i+1) (U₀.Formulas i) (U₀.requireAll i H r) := by
  intro Y L m t f t₀
  let a := h.lang.pull f
  let w := a.interval t₀
  let d := f.comp w.drop
  let b := h.lang.pull d
  let z := b.child (t₀.pull w.drop) w.var
  let u := h.real d (b.board.extend (r₀.pull d) false z)
  exact (a.tag t₀ false).pair (Say.each w u (Nat.le_refl _))

omit [BottomRoom] in
theorem offerAt (r₀ : U₀.live i E r) :
    Test.Real E (i+1) (U₀.Formulas i) (U₀.offerAt i H r) := by
  intro Y L m t f t₀
  let a := h.lang.pull f
  let w := a.interval t₀
  let d := f.comp w.drop
  let b := h.lang.pull d
  let z := b.child (t₀.pull w.drop) w.var
  let u := h.real d (b.board.extend (r₀.pull d) true z)
  exact (a.tag t₀ false).pair (Say.reply w u (Nat.le_refl _))
end Certified

end

section
/-- A cut only has to be settled at leaves and at a principal occurrence.
    The opponent is a predicate on the common, unaugmented context. -/
structure Pivot (E : Base X) (i : Nat) (U₀ : Alphabet X) (H : Test X)
    (t : Obj X) (k : Bool) (F : Claim X) : Prop where
  active : U₀.active i E t
  stable : Persistent E i U₀ F
  stop : ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
    (U₀.to m).live i L r → F.run L m r →
    ((U₀.to m).terminal i).here L ((U₀.to m).add i r k (t ∘ m)) →
    (U₀.to m).done i L (H.to m) r
  above : k = true → ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
    (U₀.to m).live i L r → F.run L m r →
    ((U₀.to m).requireAll i (H.to m) r).here L (t ∘ m) →
    (U₀.to m).done i L (H.to m) r
  below : k = false → ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
    (U₀.to m).live i L r → F.run L m r →
    ((U₀.to m).offerAt i (H.to m) r).here L (t ∘ m) →
    (U₀.to m).done i L (H.to m) r
variable {k : Bool}
omit [WithTrees] [WithComputation] [Deep i] in
theorem Pivot.pull (u : Pivot E i U₀ H t k F) (a : Arrow L E m) :
    Pivot L i (U₀.to m) (H.to m) (t ∘ m) k (F.to m) :=
  ⟨u.active.pull a,u.stable.pull a,fun d => u.stop (a.comp d),
    fun v => fun d => u.above v (a.comp d),fun v => fun d => u.below v (a.comp d)⟩
namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
theorem fromAbove (r₀ : U₀.live i E r) (x₀ : U₀.active i E x)
    (a : U₀.mem i E r true x) (v : (U₀.requireAll i H r).here E x) :
    U₀.done i E H r :=
  h.positive r₀ x₀ a v.1 (fun g z => v.2 g z)
theorem fromBelow (r₀ : U₀.live i E r) (x₀ : U₀.active i E x)
    (a : U₀.mem i E r false x) (v : (U₀.offerAt i H r).here E x) :
    U₀.done i E H r := by
  obtain ⟨e,_,w,z⟩ := v
  exact h.negative r₀ x₀ a e w z
end Certified

end

end

end Annotated.Layered.Tableau
