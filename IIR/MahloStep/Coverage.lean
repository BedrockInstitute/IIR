module

public import IIR.MahloStep.Induction

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {G H : Grid X} {P Q π : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
variable {R : Place.Matrix X}

theorem sameAnswers [Deep i] [Layered.Fits j] (u : Regular E i j F N D R)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E N w) (b : Has E (similar i j F N D x y) w)
    (h : Has E (solves i j F N D R y z) w) :
    Has E (solves i j F N D R x z) w := by
  let d := u.interpret
  apply u.useChoice y₀ z₀ w₀ h (u.answered x₀ z₀)
  intro Y L m v t r v₀ k t₀ e f
  let a₁ := (d.similarAt x₀ y₀).move r (w₀.pull r) v₀ k (b.pull r)
  let d₁ := d.pull r
  exact (u.pull r).place (x₀.pull r) (z₀.pull r) v₀ t₀ e
    (u.respect r (y₀.pull r) t₀ (x₀.pull r) t₀ v₀
      (d₁.sym (x₀.pull r) (y₀.pull r) v₀ a₁) (d₁.self t₀ v₀) f)

theorem fromAddresses [Deep i] [Layered.Fits j] (u : Regular E i j F N D R)
    (v : Shows E i j F N (marks D) W (unrestricted j) A z) (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v' l : Obj Y}, Arrow L E m →
      Here L (N.to m) v' → Way L (N.to m) (w ∘ m) v' → TermAt L l (W ∘ m) →
      Has L (solves i j (F ∘ m) (N.to m) (D ∘ m) (R ∘ m) (call (W ∘ m) (Name i F ∘ m) (A ∘ m) l) (z ∘ m)) v') :
    AllSolved E i j F N D R z z w := by
  intro Y L m v' y r v₀ k y₀ e
  let d := u.interpret
  let v₁ := v.pull r
  refine (d.pull r).casesAt v₁ y₀ v₀ ((u.pull r).answered y₀ v₁.code) e ?_
  intro Z K n u' l g u₀ q l₀ _ b
  let p := r.comp g
  have o := (v.pull p).actual (d.core.pull p) l₀
  exact sameAnswers (u.pull p) (y₀.pull g) o (v.code.pull p) u₀ b
    (h p u₀ (d.core.site.chain p (w₀.pull p) (v₀.pull g) u₀ (k.pull g) q) l₀)

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D G H : Grid X} {P Q π : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
open Guard.Outer
variable {a₀ : Field X} {c : Guard.Outer.Table X} {R : Place.Matrix X}

section
/-! The old site is required only in contexts in which an actual upper
point has already been provided. This avoids an inhabitedness assumption. -/
omit [Recipes] [WithTrees] in
theorem atActual
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (M.to m) v → Fixed L (M.to m) j (P ∘ m)) :
    Fixed E M j P := by
  constructor
  · intro Y L m v r v₀
    exact (h r v₀).typed.use v₀
  · intro Y L m v w r v₀ w₀
    exact (h r v₀).move (.refl _) v₀ w₀
  · intro Y L m v r v₀
    exact (h r v₀).back (.refl _) v₀

variable [WithComputation] [Charged 0] [Charged i] [Deep i]

theorem Interpretation.top (s : Guard.Outer.Interpretation E i M a₀ π c G) :
    Sense E i (i+1) (localNames i M) (c.room i) (localDeck i M G) := by
  refine ⟨s.names,?_,?_⟩
  · intro Y L m x y r x₀ y₀
    apply atActual
    intro Z K n w u w₀
    let t := s.pull (r.comp u)
    exact (outerSense (t.positions.actual w₀).origin.source t).similarAt (x₀.pull u) (y₀.pull u)
  · intro Y L m x y w r x₀ y₀ w₀
    let t := s.pull r
    exact (outerSense (t.positions.actual w₀).origin.source t).unfoldPair x₀ y₀ w₀

end

section
def demand (i : Nat) (M : Room X) (c : Table X) (G : Grid X)
    (B : Code (k+2)) (ρ : Fin k → Obj X) : Place.Row X :=
  gather (candidates i M)
    (solutions (c.room i) (candidates i M) (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ))

variable [WithComputation]

theorem Interpretation.answer [Charged i] [Deep i] [Charged 0] (s : Guard.Outer.Interpretation E i M a₀ π c G) {B : Code (k+1)}
    (h : Env E i (localNames i M) ρ) (f₀ : Answers E i M f B ρ)
    (y₀ : TermAt E y (candidates i M)) (w₀ : Here E (c.room i) w) :
    Force E i M a₀ π (c.entry w) (call (candidates i M) (localNames i M) f y) ↔
      Has E (Bounded.val i (i+1) (localNames i M) (c.room i) (localDeck i M G) B (SetLogic.cons y ρ)) w :=
  (answerForce (s.positions.actual w₀) h f₀ y₀).trans (outerMatrix s B (h.more y₀) w₀)

theorem Interpretation.two [Charged 0] [Charged i] [Deep i] (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (x₀ : TermAt E x (candidates i M)) (y₀ : TermAt E y (candidates i M))
    (w₀ : Here E (c.room i) w) :
    Force E i M a₀ π (c.entry w) (call (candidates i M) (localNames i M) (call (candidates i M) (queries i M) (script i M B ρ) x) y) ↔
      Has E (holds (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ) x y) w := by
  have v := s.positions.actual w₀
  let d := (Guard.read v.view).namesTy
  rw [Bounded.binaryAt]
  exact Interpretation.answer s (h.more x₀) (askTwo v.origin.source B h d d.var x₀) y₀ w₀

theorem Interpretation.questions [Charged 0] [Charged i] [Deep i] (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ) :
    Inquiry E i (i+1) M a₀ π c (candidates i M) (script i M B ρ)
      (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ) := by
  refine ⟨s.names.namesTy,?_⟩
  intro Y L m x r x₀
  refine ⟨⟨s.names.namesTy.wk r,?_⟩,?_⟩
  · intro Z K n y j y₀
    exact (Bounded.regular (Interpretation.top s) B h).fixed (r.comp j) (x₀.pull j) y₀
  · intro Z K n w y j w₀ y₀
    let v := r.comp j
    change Force K i _ _ _ _ (call (candidates i M ∘ (m ∘ n)) (localNames i M ∘ (m ∘ n)) (call (candidates i M ∘ (m ∘ n)) (queries i M ∘ (m ∘ n)) (script i M B ρ ∘ (m ∘ n)) (x ∘ n)) y) ↔
      Has K (holds (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ ∘ (m ∘ n)) (x ∘ n) y) w
    rw [scriptMove,Bounded.binaryChange]
    exact Interpretation.two (s.pull v) B (h.pull v) (x₀.pull j) y₀ w₀

theorem Interpretation.total [Charged 0] [Charged i] [Deep i] (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w) :
    All E i M a₀ π (c.entry w) (candidates i M) (script i M B ρ) ↔
      Has E (demand i M c G B ρ) w :=
  (Interpretation.questions s B h).total s.positions w₀

omit [Book] [WithTrees] [WithComputation] in
theorem demandMove (i : Nat) (M : Room X) (c : Table X) (G : Grid X)
    (B : Code (k+2)) (ρ : Fin k → Obj X) (m : Y → X) :
    demand i M c G B ρ ∘ m =
      demand i (M.to m) (c.to m) (G ∘ m) B (change ρ m) := by
  change gather (candidates i (M.to m)) (solutions ((c.room i).to m) (candidates i (M.to m))
    (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ ∘ m)) = _
  rw [Bounded.binaryChange]
  rfl

end

section
variable [WithComputation]

theorem Interpretation.solved [Charged i] [Charged 0] [Deep i] (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (u : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a₀ π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R)
    (w₀ : Here E (c.room i) w) (x₀ : TermAt E x (candidates i M))
    (t : Force E i M a₀ π (c.entry w) (takeSome i M (call (candidates i M) (queries i M) f x) y)) :
    Has E (solves i (i+1) (localNames i M) (c.room i) (localDeck i M G) R x (domain i M W A)) w := by
  let b := (s.positions.actual w₀).origin.source
  let l := s.lit b
  let k := House.occupants (Interpretation.top s) l u
  let d := use s.names.namesTy (queryType b) h x₀
  refine s.useSome d y₀ w₀ t (p₀.answered x₀ k.code) ?_
  intro Y L m v z r v₀ _ z₀ o g
  let p₁ := p₀.pull r
  apply p₁.place (x₀.pull r) (k.code.pull r) v₀ z₀
  · rw [familyAlong]
    exact House.enter p₁.interpret (l.pull r) (u.pull r) z₀ v₀ o
  · exact ((q₀.replies r (x₀.pull r)).correct (.refl _) v₀ z₀).mp g

theorem Interpretation.closed [Charged i] [Charged 0] [Deep i] (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (u : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a₀ π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R)
    (w₀ : Here E (c.room i) w)
    (t : Force E i M a₀ π (c.entry w) (serves i M W A f y)) :
    AllSolved E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R (domain i M W A) (domain i M W A) w := by
  let d := s.positions.actual w₀
  let l := s.lit d.origin.source
  refine fromAddresses p₀ (House.occupants (Interpretation.top s) l u) w₀ ?_
  intro Y L m v x r v₀ e x₀
  let k := s.pull r
  let g := k.positions.actual v₀
  let b := u.pull r
  obtain ⟨_,a₁⟩ := (k.positions.later (w₀.pull r) v₀).mp e
  have h₁ : Force L i (M.to m) (a₀.to m) (π ∘ m) ((c.to m).entry v)
      (serves i M W A f y ∘ m) :=
    fun j => a₁.force (d.pull r) g (Force.pull t r) j
  rw [servesMove] at h₁
  have z := use b.base.small k.names.namesTy b.names x₀
  rw [domainMove]
  exact Interpretation.solved k b (h.pull r) (y₀.pull r) (q₀.pull r) (p₀.pull r) v₀ z
    (acceptedAtRow g b.base.small b.names (h.pull r) (y₀.typed.pull r) x₀ h₁)

end

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {G H : Grid X} {P₀ Q₀ π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}

namespace LocalTruth
open Place.AddressClosure.LocalFields.LocalTruth (each into)
open DomainTests.Bounded (semantics)
variable {P Q : Code k} {C₀ : Code (k+1)} {d : Fin k} {D₁ : Deck X} {l : Nat}

def Meant (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (P : Code k) (ρ : Fin k → Obj X) (w : Obj X) :=
  Has E (Bounded.val i j F M D P ρ) w

theorem Meant.push [Layered.Fits j] [Deep i] {v : Obj Y} (h : Meant E i j F M D₁ P ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (r : Arrow L E m) (v₀ : Here L (M.to m) v) (z : Way L (M.to m) (w ∘ m) v) :
    Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) P (change ρ m) v := by
  unfold Meant at h
  have t := ((semantics s P).valid (GeneralIIR.Tight.Section.Arrow.refl E) e).move r (w₀.pull r) v₀ z
    (h.pull r)
  change Has L (Bounded.val i j F M D₁ P ρ ∘ m) v at t
  rw [Bounded.shiftVal] at t
  exact t

theorem Meant.item [Layered.Fits j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (p : Has E (DomainTests.member i j F M D₁ x (ρ d)) w)
    (h : Meant E i j F M D₁ C₀ (SetLogic.cons x ρ) w) :
    Meant E i j F M D₁ (.seek d C₀) ρ w := by
  refine ((semantics s C₀).scope e).give (e d) w₀ x₀ p ?_
  rw [Bounded.entry]
  exact h

theorem Meant.choose [Layered.Fits j] [Deep i] (h : Meant E i j F M D₁ (.seek d C₀) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (p : Fixed E M l P₀)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (DomainTests.member i j (F ∘ m) (M.to m) (D₁ ∘ m) y (ρ d ∘ m)) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) C₀ (SetLogic.cons y (change ρ m)) v →
      Has L (P₀ ∘ m) v) : Has E P₀ w := by
  refine ((semantics s C₀).scope e).useAt (e d) w₀ p h ?_
  intro Y L m v y r v₀ z y₀ x₀ j₀
  rw [Bounded.shiftOpen,Bounded.entry] at j₀
  exact f r v₀ z y₀ x₀ j₀

theorem Meant.valid [Layered.Fits j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ) (P : Code k) :
    Fixed E M j (Bounded.val i j F M D₁ P ρ) := (semantics s P).valid (.refl E) e

theorem Meant.mp [Layered.Fits j] [Deep i] (h : Meant E i j F M D₁ (into P Q) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (b : Meant E i j F M D₁ P ρ w) : Meant E i j F M D₁ Q ρ w :=
  s.core.site.arrive (Meant.valid s e P) (Meant.valid s e Q) w₀ h b

theorem Meant.intro [Layered.Fits j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) P (change ρ m) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) Q (change ρ m) v) :
    Meant E i j F M D₁ (into P Q) ρ w := by
  refine s.core.site.produce (Meant.valid s e P) (Meant.valid s e Q) w₀ ?_
  intro Y L m v r v₀ z d
  rw [Bounded.shiftVal] at d ⊢
  exact f r v₀ z d

theorem Meant.member [Deep i] [Layered.Fits j] (h : Meant E i j F M D₁ (each d C₀) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (p : Has E (DomainTests.member i j F M D₁ x (ρ d)) w) :
    Meant E i j F M D₁ C₀ (SetLogic.cons x ρ) w := by
  let u := Meant.valid s (e.more x₀) C₀
  refine u.extract w₀ (s.core.site.dismiss (s.core.site.fitsNo u.typed) w₀ ?_)
  intro Y L m v r v₀ z n
  let t := s.pull r
  let y := (s.memberAt x₀ (e d)).move r (w₀.pull r) v₀ z (p.pull r)
  let g := h.push s e w₀ r v₀ z
  let b := Meant.valid t (e.pull r) (.seek d (.deny C₀))
  refine t.core.site.against b.typed v₀ g (Meant.item t (e.pull r) v₀ (x₀.pull r) y ?_)
  change Has L (no (M.to m) (Bounded.val i j F M D₁ C₀ (SetLogic.cons x ρ) ∘ m)) v at n
  rw [Bounded.shiftVal,VTree.Bounded.consChange] at n
  exact n

theorem Meant.all [Layered.Fits j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (DomainTests.member i j (F ∘ m) (M.to m) (D₁ ∘ m) y (ρ d ∘ m)) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) C₀ (SetLogic.cons y (change ρ m)) v) :
    Meant E i j F M D₁ (each d C₀) ρ w := by
  refine s.core.site.dismiss (Meant.valid s e (.seek d (.deny C₀))).typed w₀ ?_
  intro Y L m v r v₀ z n
  rw [Bounded.shiftVal] at n
  let b : Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) (.seek d (.deny C₀)) (change ρ m) v := n
  refine b.choose (s.pull r) (e.pull r) v₀ (s.pull r).core.site.stopped ?_
  intro Z K n u y a u₀ q y₀ y₁ d'
  let l := r.comp a
  let g := s.core.site.chain l (w₀.pull l) (v₀.pull a) u₀ (z.pull a) q
  exact (s.pull l).core.site.against (Meant.valid (s.pull l) ((e.pull l).more y₀) C₀).typed
    u₀ d' (f l u₀ g y₀ y₁)

end LocalTruth

namespace Relativized
open DomainTests.LocalTruth (Meant)

theorem joined [Deep i] [Layered.Fits j] (s : Sense E i j F N D) (e : Env E i F ρ) (w₀ : Here E N w)
    (p q : Code k) :
    Meant E i j F N D (.meet p q) ρ w ↔
      Meant E i j F N D p ρ w ∧ Meant E i j F N D q ρ w :=
  paired (Meant.valid s e p) (Meant.valid s e q) w₀

end Relativized

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D G H : Grid X} {P Q π : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
open Guard.Outer
variable {a₀ : Field X} {c : Guard.Outer.Table X} {R : Place.Matrix X}
variable [WithComputation] [Charged 0] [Charged i] [Deep i]

theorem Interpretation.matrix (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code k) (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w) :
    Force E i M a₀ π (c.entry w) (localCode i M B ρ) ↔
      DomainTests.LocalTruth.Meant E i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ w :=
  outerMatrix s B h w₀

/-! A single domain contains the original parameter and preserves all pointwise
replies to the binary formula, with their terms, addresses, successor positions and
witnesses. -/
theorem Interpretation.served (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (u : Branches E i W V A C (localNames i M))
    (g : ∀ n, Hull.Has E (Name i (localNames i M)) W A (ρ n))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (w₀ : Here E (c.room i) w)
    (t : Force E i M a₀ π (c.entry w) (serves i M W A (script i M B ρ) y)) :
    TransitiveDomain E i (i+1) (localNames i M) (c.room i) (localDeck i M G) (domain i M W A) ρ ∧
    AllSolved E i (i+1) (localNames i M) (c.room i) (localDeck i M G)
      (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ)
      (domain i M W A) (domain i M W A) w := by
  let p := (s.positions.actual w₀).origin.source
  let d := s.names.namesTy
  have f := relationAt p B h d d.var
  exact ⟨House.bundle (Interpretation.top s) (s.lit p) u h g,
    Interpretation.closed s u f y₀ (Interpretation.questions s B h)
      (Bounded.regular (Interpretation.top s) B h) w₀ t⟩

end

end Annotated.Layered.Mahlo.VTree.DomainTests

end

/-! Along any conservative projection, the presentation registers the image of all old
names as a transitive domain. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Speech
open AddressClosure.LocalFields.LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

open Bounded (image)
open Relativized

structure Display (E : Base X) (i j : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) (G : Grid X) (F : Obj X) (N : Room X) (D : Grid X)
    (σ : Place.Row X) (A V t : Obj X) : Prop where
  seen : Interpretation E i M a π c G
  shape : Shift E i (i+1) j (localNames i M) F (c.room i) N G D σ A V
  path : Reserved E (i+1) j (c.room i) N σ
  lit : Lit E F N D t

namespace Display
variable (s : Display E i j M a π c G F N D σ A V t)
include s

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Display L i j (M.to m) (a.to m) (π ∘ m) (c.to m) (G ∘ m) (F ∘ m)
      (N.to m) (D ∘ m) (σ ∘ m) (A ∘ m) (V ∘ m) (t ∘ m) :=
  ⟨s.seen.pull r,s.shape.pull r,s.path.pull r,s.lit.pull r⟩

set_option maxHeartbeats 400000 in
theorem based [Deep (i + 1)] [Deep i] [Deep j] (e : Env E i (localNames i M) ρ) (w₀ : Here E N w) :
    Relativized.Based E (i+1) j F N D 0 Fin.succ
      (SetLogic.cons (residence i (localNames i M) F t V) (Bounded.image i (localNames i M) F V ρ)) w := by
  refine ⟨s.shape.target,(e.imageAt s.shape).more (s.shape.occupants s.lit).code,w₀,?_,?_⟩
  · change Transmits _ _ _ _ _ _ (residence i (localNames i M) F t V)
    intro Y L m v x y r v₀ x₀ y₀ d e₀
    rw [residencePull] at d ⊢
    exact (s.shape.pull r).transitive (s.lit.pull r) y₀ x₀ v₀ d e₀
  · intro l
    exact s.shape.enter s.lit (e l) w₀
end Display

end Speech
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Restrict the universal-existential assertion in the target domain to the image of
the old names. Both the universal inputs and the existential replies use old
addresses. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Speech
open AddressClosure.LocalFields.LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

open Bounded (image)
open Relativized

def testing (i : Nat) (B F : Obj X) (N : Room X) (T V : Obj X) (R : Place.Matrix X) : Grid X :=
  fun u x => someAt N T (crossing i B F R V (hold x)) u

theorem testAt [Deep (i + 1)] [Deep i] [Deep j] (s : Display E i j M a π c G F N D σ A V t) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) :
    Moves E (c.room i) N σ (i+1) (i+1) j (candidates i M)
      (solutions (c.room i) (candidates i M) (Bounded.binary i (i+1) (localNames i M) (c.room i) G P ρ))
      (testing i (localNames i M) F N (candidates i M) V (Bounded.binary (i+1) j F N D P (Bounded.image i (localNames i M) F V ρ))) := by
  let f := Bounded.reflects s.shape s.path P e
  refine ⟨s.seen.names.namesTy,?_⟩
  intro Y L m x r x₀
  exact (s.path.pull r).someRow ((f.pull r).moves x₀) (Nat.le_refl _)

set_option maxHeartbeats 400000 in
theorem tested [Deep i] [Deep (i + 1)] [Deep j] (s : Display E i j M a π c G F N D σ A V t) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (w₀ : Here E N w)
    (h : AllSolved E (i+1) j F N D (Bounded.binary (i+1) j F N D P (Bounded.image i (localNames i M) F V ρ))
      (residence i (localNames i M) F t V) (residence i (localNames i M) F t V) w) :
    Has E (Place.gather (candidates i M)
      (testing i (localNames i M) F N (candidates i M) V (Bounded.binary (i+1) j F N D P (Bounded.image i (localNames i M) F V ρ)))) w := by
  let f := Bounded.reflects s.shape s.path P e
  apply (testAt s P e).second.bring w₀
  intro Y L m x r x₀
  let v₀ := w₀.pull r
  let d := s.shape.pull r
  have b₀ := h r v₀ (s.shape.target.site.stay r v₀) (d.map x₀)
  rw [residencePull] at b₀
  have b := b₀ (d.enter (s.lit.pull r) x₀ v₀)
  exact (f.pull r).candidates x₀ (s.lit.pull r) v₀ b

end Speech
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Preserve the bounded test for each given parameter and witness. Existence of a
witness still has its relative interpretation. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Speech
open AddressClosure.LocalFields.LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

open Bounded (image)
open Relativized

def inScope (i j : Nat) (M : Room X) (F : Obj X) (N : Room X) (D : Grid X)
    (V : Obj X) (p : Code (k+1)) (ρ : Fin k → Obj X) : Grid X :=
  fun x y => Bounded.val (i+1) j F N D p (SetLogic.cons (call (Name i (localNames i M)) (Name (i+1) F) V (hold y)) (Bounded.image i (localNames i M) F V ρ)) x

omit [Book] [WithTrees] in
theorem checkAt (i j : Nat) (M : Room X) (F : Obj X) (N : Room X) (D : Grid X)
    (V x : Obj X) (p : Code (k+1)) (ρ : Fin k → Obj X) :
    Place.right (inScope i j M F N D V p ρ) x =
      Bounded.val (i+1) j F N D p (SetLogic.cons (call (Name i (localNames i M)) (Name (i+1) F) V x) (Bounded.image i (localNames i M) F V ρ)) := by
  funext u
  apply Bounded.agrees p (SetLogic.cons (call (Name i (localNames i M)) (Name (i+1) F) V (hold (x u))) (Bounded.image i (localNames i M) F V ρ))
  intro l
  cases l using Fin.cases <;> rfl

omit [Book] [WithTrees] in
theorem moveScope (i j : Nat) (M : Room X) (F : Obj X) (N : Room X) (D : Grid X)
    (V : Obj X) (p : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) : (inScope i j M F N D V p ρ ∘ m) =
      inScope i j (M.to m) (F ∘ m) (N.to m) (D ∘ m) (V ∘ m) p (change ρ m) := by
    funext u a
    have eq := congrFun (Bounded.shiftVal (i:=i+1) (j:=j) (F:=F) (M:=N) (D₀:=D)
      p (SetLogic.cons (call (Name i (localNames i M)) (Name (i+1) F) V (hold a)) (Bounded.image i (localNames i M) F V ρ)) m) u
    rw [Bounded.consChange,Bounded.imageChange] at eq
    exact eq

set_option maxHeartbeats 400000 in
theorem checkMoves [Deep (i + 1)] [Deep i] [Deep j] (s : Display E i j M a π c G F N D σ A V t) (p : Code (k+1))
    (e : Env E i (localNames i M) ρ) :
    Moves E (c.room i) N σ (i+1) (i+1) j (candidates i M)
      (Bounded.openAt i (i+1) (localNames i M) (c.room i) G p ρ) (inScope i j M F N D V p ρ) := by
  refine ⟨s.seen.names.namesTy,?_⟩
  intro Y L m x r x₀
  rw [Bounded.shiftOpen,Bounded.entry]
  rw [moveScope,checkAt,← Bounded.imageCons]
  exact Bounded.portable _ _ _ p (s.shape.pull r) (s.path.pull r) ((e.pull r).more x₀)

end Speech
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! For induction on closing the parameters, restrict to the image of the old names.
Relative existence and extensional substitution handle the choice of each open
parameter. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Speech
open AddressClosure.LocalFields.LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

open Bounded (image)
open Relativized

def Parameters (E : Base X) (i j : Nat) (F : Obj X) (M N : Room X) (D : Grid X)
    (V t : Obj X) (P : Code (k+1)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {ρ : Fin k → Obj Y},
    Arrow L E m → Here L (N.to m) v → Env L i (localNames i (M.to m)) ρ →
    Meant L (i+1) j (F ∘ m) (N.to m) (D ∘ m) P
      (SetLogic.cons (residence i (localNames i M) F t V ∘ m) (Bounded.image i (localNames i (M.to m)) (F ∘ m) (V ∘ m) ρ)) v

theorem one [Deep j] [Deep i] [Deep (i + 1)] (s : Display E i j M a π c G F N D σ A V t) {P : Code (k+2)}
    (h : Parameters E i j F M N D V t P)
    (e : Env E i (localNames i M) ρ) (x₀ : TermAt E x (Name (i+1) F))
    (b : Has E (VTree.member (i+1) j F N D x (residence i (localNames i M) F t V)) w)
    (w₀ : Here E N w) :
    Meant E (i+1) j F N D P
      (SetLogic.cons (residence i (localNames i M) F t V) (SetLogic.cons x (Bounded.image i (localNames i M) F V ρ))) w := by
  let ty := (s.shape.occupants s.lit).code
  let m₀ := e.imageAt s.shape
  let c₀ := (m₀.more x₀).more ty
  refine s.shape.caseAt s.lit x₀ w₀ (Meant.valid s.shape.target c₀ _) b ?_
  intro Y L m v y r v₀ _ y₀ q
  let u := s.shape.pull r
  let d := (m₀.pull r).more (u.map y₀)
  have a₀ := h r v₀ ((e.pull r).more y₀)
  rw [Bounded.imageCons] at a₀
  rw [Bounded.shiftVal,Bounded.consChange,Bounded.consChange]
  refine (Bounded.semantics s.shape.target P).cohere r (d.more (ty.pull r))
    (((m₀.pull r).more (x₀.pull r)).more (ty.pull r)) v₀ ?_ a₀
  have h₀ := ((m₀.pull r).align u.target v₀).more q
  exact (h₀.symm u.target ((m₀.pull r).more (x₀.pull r)) d v₀).more (u.target.self (ty.pull r) v₀)

end Speech
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Each closure step eliminates the relative witness for the member currently given.
Iterate over all object parameters. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Speech
open AddressClosure.LocalFields.LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

open Bounded (image)
open Relativized

theorem step [Deep (i + 1)] [Deep i] [Deep j] (s : Display E i j M a π c G F N D σ A V t) {P : Code (k+2)}
    (h : Parameters E i j F M N D V t P) :
    Parameters E i j F M N D V t (LocalTruth.wrap P) := by
  intro Y L m v ρ r v₀ e
  let u := s.pull r
  refine Meant.all u.shape.target ((e.imageAt u.shape).more (u.shape.occupants u.lit).code) v₀ ?_
  intro Z K n w x b w₀ _ x₀ x₁
  rw [Meant,Bounded.consChange,Bounded.imageChange,rewire,swapAt]
  exact one (u.pull b) (P:=P) (fun c => h ((r.comp b).comp c)) (e.pull b) x₀ x₁ w₀

theorem fold [Deep j] [Deep (i + 1)] [Deep i] (s : Display E i j M a π c G F N D σ A V t) {P : Code (k+1)}
    (h : Parameters E i j F M N D V t P) (w₀ : Here E N w) :
    Meant E (i+1) j F N D (foldCode P) (unitEnv (residence i (localNames i M) F t V)) w := by
  induction k with
  | zero =>
    have y := h (GeneralIIR.Tight.Section.Arrow.refl E) (ρ:=Fin.elim0) w₀ (fun j => Fin.elim0 j)
    have e : Bounded.image i (localNames i (M.to id)) (F ∘ id) (V ∘ id) (Fin.elim0 : Fin 0 → Obj X) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [e] at y
    exact y
  | succ k ih => exact ih (step s h)

end Speech
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! In every conservative target the displayed domain satisfies the relativised
two-block reflection sentence with all its parameters. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Speech
open AddressClosure.LocalFields.LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

open Bounded (image)
open Relativized

theorem display [Deep (i + 1)] [Deep i] (s : Interpretation E i M a π c G)
    (r : Reserved E (i+1) (i+1) (c.room i) N σ) :
    Display E i (i+1) M a π c G (family (i+1) N.pt) N (words (i+1) N) σ
      (Place.Registry.quoted (i+1) N (localNames i M) (forwards N σ G)) (translate i N σ G (localNames i M)) (bright (i+1) N) :=
  ⟨s,shiftAt s.names r.toView (Nat.le_refl _),r,alwaysOn r.target⟩

end Speech
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! The same relativised domain satisfies the seven fixed sentences and the full
reflection sentence for any standard two-block matrix. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Speech
open AddressClosure.LocalFields.LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

open Bounded (image)
open Relativized

def universeAt [Charged 0] [Deep i] [Deep (i + 1)] (s : Interpretation E i M a π c G)
    (r : Reserved E (i+1) (i+1) (c.room i) N σ) (w₀ : Here E N w) :
    (point r.target w₀).D :=
  let d := display s r
  ⟨_,(d.shape.occupants d.lit).code⟩

end Speech
end VTree.Guard.Outer

end Annotated.Layered.Mahlo
