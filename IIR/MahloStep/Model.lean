module

public import IIR.MahloStep.Infinity

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3000
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {G H : Grid X} {P Q π H₀ θ σ τ : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
variable {l : Nat} {D₁ : Deck X}
  {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l}
  {u₁ v₁ : Code k} {R : Place.Matrix X}

namespace Relativized
open Guard.Outer.Relativized (clip clipOf output renamed formulaAll formulaInto formulaOutput)
open DomainTests.LocalTruth (Meant)

def Exact (p : Code k) :=
  ∀ {X : Type} {E : Base X} {i j l : Nat} [Deep i] [Layered.Fits j] {F : Obj X} {N : Room X}
    {D : Deck X} {d : Fin l} {r : SetLogic.Ren k l} {η : Fin l → Obj X} {w : Obj X},
    Based E i j F N D d r η w →
    (Meant E i j F N D (clip d r p) η w ↔
      Meant E i j F N D p (η ∘ r) w)

omit [WithTrees] in
theorem apart [Layered.Fits j] [Deep i] (h : Based E i j F N D d₁ g₁ η w)
    (p : Code (k+1)) (a : Exact p)
    (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x (η d₁)) w) :
    Meant E i j F N D (clip d₁.succ (SetLogic.up g₁) p) (SetLogic.cons x η) w ↔
      Meant E i j F N D p (SetLogic.cons x (η ∘ g₁)) w := by
  have b := a (h.more x₀ x₁)
  rw [SetLogic.cons_up] at b
  exact b
theorem seek (d : Fin k) (p : Code (k+1)) (a : Exact p) :
    Exact (.seek d p) := by
  intro X E i j l di dj F N D u r ρ w h
  rw [clip]
  constructor
  · intro y
    refine y.choose h.s h.env h.here (Meant.valid h.s h.source (.seek d p)) ?_
    intro Y L m v x j₀ v₀ b x₀ x₁ z
    rw [Bounded.shiftVal]
    let q := h.jump j₀ v₀ b
    obtain ⟨c,f⟩ := (joined q.s (q.env.more x₀) v₀ _ _).mp z
    exact Meant.item q.s q.source v₀ x₀ c ((apart q p a x₀ x₁).mp f)
  · intro y
    let c := Code.meet (.mem 0 (r d).succ) (clip u.succ (SetLogic.up r) p)
    refine y.choose h.s h.source h.here (Meant.valid h.s h.env (.seek u c)) ?_
    intro Y L m v x j₀ v₀ b x₀ x₁ z
    rw [Bounded.shiftVal]
    let q := h.jump j₀ v₀ b
    have g := q.down (.refl L) v₀ x₀ (q.source d) (q.stored d) x₁
    exact Meant.item q.s q.env v₀ x₀ g ((joined q.s (q.env.more x₀) v₀ _ _).mpr
      ⟨x₁,(apart q p a x₀ g).mpr z⟩)
theorem flip (p : Code k) (a : Exact p) : Exact (.deny p) := by
  intro X E i j l di dj F N D u r ρ w h
  rw [clip]
  constructor
  · intro y
    refine h.s.core.site.dismiss (Meant.valid h.s h.source p).typed h.here ?_
    intro Y L m v j₀ v₀ b z
    rw [Bounded.shiftVal] at z
    let q := h.jump j₀ v₀ b
    exact q.s.core.site.against (Meant.valid q.s q.env (clip u r p)).typed v₀
      (y.push h.s h.env h.here j₀ v₀ b) ((a q).mpr z)
  · intro y
    refine h.s.core.site.dismiss (Meant.valid h.s h.env (clip u r p)).typed h.here ?_
    intro Y L m v j₀ v₀ b z
    rw [Bounded.shiftVal] at z
    let q := h.jump j₀ v₀ b
    exact q.s.core.site.against (Meant.valid q.s q.source p).typed v₀
      (y.push h.s h.source h.here j₀ v₀ b) ((a q).mp z)

theorem exactClip (p : Code k) : Exact p := by
  induction p with
  | mem => intro;intros;exact Iff.rfl
  | deny q a => exact flip q a
  | meet p q a b =>
    intro X E i j l di dj F N D u r ρ w h
    rw [clip,joined h.s h.env h.here,joined h.s h.source h.here,a h,b h]
  | seek d q a => exact seek d q a

end Relativized

section
open DomainTests.Bounded (Align)
variable {τ₀ : Fin k → Obj X} {P₀ : Place.Row X}

omit [Recipes] [WithTrees] in
theorem Bounded.Align.consParts {ρ : Fin (k+1) → Obj X} (h : Has E (similar i j F M D₁ (ρ 0) x) w)
    (p : Align E i j F M D₁ (ρ ∘ Fin.succ) τ₀ w) :
    Align E i j F M D₁ ρ (SetLogic.cons x τ₀) w := by
  intro a
  cases a using Fin.cases with
  | zero => exact h
  | succ a => exact p a
theorem selectAddresses [Deep i] [Layered.Fits j] (s : Sense E i j F M D₁) (p : Shows E i j F M (marks D₁) W G A z)
    (e : Env E i F ρ) (w₀ : Here E M w) (h : TogetherIn E i j F M D₁ z ρ w)
    (d : Fixed E M l P₀)
    (ask : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {θ : Fin k → Obj Y},
      Arrow L E m → Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      Env L i (F ∘ m) θ → AtCode L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) θ →
      Align L i j (F ∘ m) (M.to m) (D₁ ∘ m) (change ρ m) θ v → Has L (P₀ ∘ m) v) :
    Has E P₀ w := by
  induction k generalizing X with
  | zero =>
    exact ask (.refl E) w₀ (s.core.site.stay (.refl E) w₀) e (fun t => Fin.elim0 t) (Bounded.align e s w₀)
  | succ k ih =>
    refine s.casesAt p (e 0) w₀ d (h 0) ?_
    intro Y L m v t r v₀ j₀ t₀ _ b
    let s' := s.pull r
    let g := (p.pull r).actual s'.core t₀
    let q := TogetherIn.later h s e p.code w₀ r v₀ j₀
    have e₀ : Env L i (F ∘ m) (change ρ m ∘ Fin.succ) := fun t => e.pull r t.succ
    refine ih s' (p.pull r) e₀ v₀ (fun t => q t.succ) (d.pull r) ?_
    intro Z K n u θ a u₀ t' h' x' l'
    let c := r.comp a
    let j₁ := s.core.site.chain c (w₀.pull c) (v₀.pull a) u₀ (j₀.pull a) t'
    refine ask c u₀ j₁ (h'.more (g.pull a)) (AtCode.cons ⟨_,t₀.pull a,?_⟩ x')
      (Align.consParts ?_ l')
    · exact (g.pull a).same
    · exact (s'.similarAt ((e 0).pull r) g).move a (v₀.pull a) u₀ t' (b.pull a)

end

namespace LocalTruth
open AddressClosure.LocalFields.LocalTruth (unitEnv foldCode wrap swapAt)
variable {b₁ : Code (k+2)} {C₀ : Code (k+1)}

def Universal (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (P : Code (k+1)) (z : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {θ : Fin k → Obj Y},
    Arrow L E m → Here L (M.to m) v → Env L i (F ∘ m) θ →
    TogetherIn L i j (F ∘ m) (M.to m) (D ∘ m) (z ∘ m) θ v →
    Meant L i j (F ∘ m) (M.to m) (D ∘ m) P (SetLogic.cons (z ∘ m) θ) v

theorem Universal.step [Layered.Fits j] [Deep i] (h : Universal E i j F M D₁ b₁ z) (s : Sense E i j F M D₁)
    (z₀ : TermAt E z (Name i F)) :
    Universal E i j F M D₁ (wrap b₁) z := by
  intro Y L m v θ r v₀ p d
  refine Meant.all (s.pull r) (p.more (z₀.pull r)) v₀ ?_
  intro Z K n u y a u₀ g y₀ j₀
  rw [Meant,VTree.Bounded.consChange,rewire,swapAt]
  let x := d.later (s.pull r) p (z₀.pull r) v₀ a u₀ g
  exact h (r.comp a) u₀ ((p.pull a).more y₀) (TogetherIn.more x j₀)

theorem Universal.deliver [Layered.Fits j] [Deep i] (h : Universal E i j F M D₁ C₀ z) (s : Sense E i j F M D₁)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w) :
    Meant E i j F M D₁ (foldCode C₀) (unitEnv z) w := by
  induction k with
  | zero =>
    exact h (.refl E) (θ:=Fin.elim0) w₀ (fun z => Fin.elim0 z) (fun z => Fin.elim0 z)
  | succ k ih =>
    exact ih (Universal.step h s z₀)

end LocalTruth

namespace Relativized
open Guard.Outer.Relativized (clip clipOf output renamed formulaAll formulaInto formulaOutput)
open DomainTests.LocalTruth (Meant)
open Guard.Outer
open Guard.Outer.Relativized (foldOf)
open AddressClosure.LocalFields.LocalTruth (foldCode unitEnv)
open DomainTests.LocalTruth (Universal)
variable {P₀ : Code (k+1)} {u : Imprint.Act k}

section
structure Setting (E : Base X) (i j : Nat) (M N : Room X) (G : Grid X)
    (W V A C : Obj X) : Prop where
  base : Site E i M
  laws : Model.Laws E i j (family i M.pt) (bright i M) N G
  light : Lit E (localNames i M) N G (topGate i M)
  data : Branches E i W V A C (localNames i M)

namespace Setting
variable (h : Setting E i j M N G W V A C)
include h
omit [WithTrees] in
theorem pull (r : Arrow L E m) : Setting L i j (M.to m) (N.to m) (G ∘ m)
    (W ∘ m) (V ∘ m) (A ∘ m) (C ∘ m) := by
  refine ⟨h.base.pull r,h.laws.pull r,?_,h.data.pull r⟩
  rw [← topMove]
  exact h.light.pull r

variable [Deep i] [Layered.Fits j]

theorem target : Sense E i j (localNames i M) N (localDeck i M G) := read h.laws

theorem here :
    Shows E i j (localNames i M) N G W (unrestricted j) A (domain i M W A) :=
  House.occupants h.target h.light h.data

theorem admits (x₀ : TermAt E x (sky i M)) (w₀ : Here E N w)
    (p : Hull.Has E (sky i M) W A x) :
    Has E (member i j (localNames i M) N (localDeck i M G) x (domain i M W A)) w :=
  House.enter h.target h.light h.data x₀ w₀ p

theorem descends :
    Transmits E i j (localNames i M) N (localDeck i M G) (domain i M W A) := by
  intro Y L m v x y r v₀ x₀ y₀
  rw [domainMove]
  let q := h.pull r
  exact House.transitive q.target q.light q.data x₀ y₀ v₀

end Setting

theorem outputOf [Deep i] [Layered.Fits j] (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (p : Code (k+1))
    (e : Env E i F ρ) (w₀ : Here E N w)
    (a : TogetherIn E i j F N D z ρ w)
    (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x z) w)
    (t : Meant E i j F N D p (SetLogic.cons x ρ) w) :
    Meant E i j F N D (Guard.Outer.Relativized.output p) (SetLogic.cons z ρ) w := by
  let q : Based E i j F N D (0 : Fin (k+1)) (Fin.succ : Fin k → _) (SetLogic.cons z ρ) w :=
    ⟨s,e.more z₀,w₀,h,a⟩
  exact Meant.item s (e.more z₀) w₀ x₀ x₁ ((apart q p (exactClip p) x₀ x₁).mpr t)

def Reliable (P : Code (k+1)) (u : Imprint.Act k) :=
  ∀ {X : Type} {E : Base X} {i j : Nat} [Deep i] [Layered.Fits j] {M N : Room X} {G : Grid X}
      {ρ : Fin k → Obj X} {w W V A C : Obj X},
    Setting E i j M N G W V A C → Env E i (localNames i M) ρ → Here E N w →
    Meant E i j (localNames i M) N (localDeck i M G) P (SetLogic.cons (u i M ρ) ρ) w

end

section
theorem assigned [Deep i] [Layered.Fits j] (h : Setting E i j M N G W V A C)
    (p : Imprint.Method u) (g : Imprint.Closed E i M W A u) (b : Reliable P₀ u)
    (e : Env E i (localNames i M) ρ) (w₀ : Here E N w)
    (a : TogetherIn E i j (localNames i M) N (localDeck i M G) (domain i M W A) ρ w) :
    Meant E i j (localNames i M) N (localDeck i M G) (Guard.Outer.Relativized.output P₀) (SetLogic.cons (domain i M W A) ρ) w := by
  let s := h.target
  let r := Meant.valid s (e.more h.here.code) (Guard.Outer.Relativized.output P₀)
  refine DomainTests.selectAddresses s h.here e w₀ a r ?_
  intro Y L m v θ k₀ v₀ d θ₀ r₀ u₀
  let q := h.pull k₀
  let t := q.target
  let x₀ := p.checked (ρ:=θ) q.base θ₀
  let x₁ := q.admits x₀ v₀ (g k₀ θ₀ r₀)
  let u₁ := a.later s e h.here.code w₀ k₀ v₀ d
  rw [Bounded.shiftVal,VTree.Bounded.consChange,domainMove]
  rw [domainMove] at u₁
  refine outputOf t q.here.code q.descends P₀ (e.pull k₀) v₀ u₁ x₀ x₁ ?_
  let z := u₀.symm t (e.pull k₀) θ₀ v₀
  exact (Bounded.semantics t P₀).cohere (.refl L) (θ₀.more x₀)
    ((e.pull k₀).more x₀) v₀ (z.more (t.self x₀ v₀)) (b q θ₀ v₀)

end

section
def envelope (P : Code (k+1)) : Code 1 := foldCode (Guard.Outer.Relativized.output P)

omit [Recipes] [Book] [WithTrees] in
theorem formulaEnvelope (P : Code (k+1)) :
    VTree.Bounded.formula (envelope P) =
      SetLogic.restrict 0 (SetLogic.embed (SetLogic.close (.ex (VTree.Bounded.formula P)))) := by
  rw [envelope,foldOf _ (formulaOutput P)]
  have e : (Fin.succ : SetLogic.Ren 0 1) = Fin.elim0 := by funext x;exact Fin.elim0 x
  unfold Tower.limit SetLogic.wk
  rw [e]
  rfl

omit [Book] [WithTrees] in
theorem reindexLocalAddress (i : Nat) (M : Room X) (m : Y → X) :
    localNames i M ∘ m = localNames i (M.to m) := rfl

omit [Book] [WithTrees] in
theorem reindexDeck (i : Nat) (M : Room X) (G : Grid X) (m : Y → X) :
    localDeck i M G ∘ m = localDeck i (M.to m) (G ∘ m) := rfl

theorem completeAddresses [Deep i] [Layered.Fits j] (h : Setting E i j M N G W V A C)
    (p : Imprint.Method u) (g : Imprint.Closed E i M W A u) (b : Reliable P₀ u)
    : Universal E i j (localNames i M) N (localDeck i M G) (Guard.Outer.Relativized.output P₀) (domain i M W A) := by
  intro Y L m v θ a v₀ d q
  have gm : Imprint.Closed L i (M.to m) (W ∘ m) (A ∘ m) u := fun r => g (a.comp r)
  rw [reindexLocalAddress] at d
  rw [domainMove,reindexLocalAddress,reindexDeck] at q ⊢
  exact assigned (P₀:=P₀) (ρ:=θ) (h.pull a) p gm b d v₀ q

theorem grant [Deep i] [Layered.Fits j] (h : Setting E i j M N G W V A C)
    (p : Imprint.Method u) (g : Imprint.Closed E i M W A u) (b : Reliable P₀ u)
    (w₀ : Here E N w) :
    Meant E i j (localNames i M) N (localDeck i M G) (envelope P₀) (unitEnv (domain i M W A)) w := by
  exact Universal.deliver (C₀:=Guard.Outer.Relativized.output P₀) (z:=domain i M W A)
    (completeAddresses h p g b) h.target h.here.code w₀

end

section
def adjoin : Code 3 := .meet (.mem 2 0) (.mem 1 0)

theorem pairWorks [Charged 0] : Reliable adjoin Imprint.pair := by
  intro X E i j di dj M N G ρ w W V A C s e w₀
  let a := s.target
  let b := e.more (Imprint.pairMethod.checked s.base e)
  refine (joined a b w₀ _ _).mpr ?_
  exact a.pairing s.light (e 1) (e 0) w₀

theorem pairActual [Charged 0] [Deep i] [Layered.Fits j] {S : List Imprint.Index}
    (h : Setting E i j M N G W V A C) (t : Imprint.Intact E i M W A S) (w₀ : Here E N w) :
    Meant E i j (localNames i M) N (localDeck i M G) (envelope adjoin) (unitEnv (domain i M W A)) w :=
  grant h Imprint.pairMethod t.pairs pairWorks w₀

omit [Recipes] [Book] [WithTrees] in
theorem literalPair :
    VTree.Bounded.formula (envelope adjoin) = SetLogic.restrict 0 (SetLogic.embed SetLogic.pair) := by
  rw [formulaEnvelope]
  rfl

def gather : Code 2 := AddressClosure.LocalFields.LocalTruth.each 1 (AddressClosure.LocalFields.LocalTruth.each 0 (.mem 0 2))

theorem uniformUnion [Deep i] [Layered.Fits j] (a : Sense E i j F N D) (l : Lit E F N (marks D) t)
    {ρ : Fin 1 → Obj X} (e : Env E i F ρ) (w₀ : Here E N w)
    (h : TermAt E z (Name i F)) (eqn : z = unionName i F t (ρ 0)) :
    Meant E i j F N D gather (SetLogic.cons z ρ) w := by
  let b := e.more h
  refine Meant.all a b w₀ ?_
  intro Y L m v y r v₀ _ y₀ y₁
  refine Meant.all (a.pull r) ((b.pull r).more y₀) v₀ ?_
  intro Z K n u x t u₀ g x₀ x₁
  let j₀ := r.comp t
  let y₂ := ((a.pull r).memberAt y₀ ((e 0).pull r)).move t (v₀.pull t) u₀ g (y₁.pull t)
  change Has K (member i j (F ∘ (m ∘ n)) (N.to (m ∘ n)) (D ∘ (m ∘ n)) x (z ∘ (m ∘ n))) u
  rw [eqn,VTree.Sense.unionPull]
  exact (a.pull j₀).unionBound (l.pull j₀) ((e 0).pull j₀)
    (y₀.pull t) x₀ u₀ y₂ x₁

theorem unionWorks : Reliable gather Imprint.join := by
  intro X E i j di dj M N G ρ w W V A C s e w₀
  exact uniformUnion s.target s.light e w₀ (s.laws.target.unionAt s.light (e 0)) rfl

theorem gatherActual [Charged 0] [Deep i] [Layered.Fits j] {S : List Imprint.Index}
    (h : Setting E i j M N G W V A C) (t : Imprint.Intact E i M W A S) (w₀ : Here E N w) :
    Meant E i j (localNames i M) N (localDeck i M G) (envelope gather) (unitEnv (domain i M W A)) w :=
  grant h Imprint.joinMethod t.unions unionWorks w₀

omit [Recipes] [Book] [WithTrees] in
theorem literalUnion :
    VTree.Bounded.formula (envelope gather) = SetLogic.restrict 0 (SetLogic.embed SetLogic.unionAx) := by
  rw [formulaEnvelope,gather,formulaAll,formulaAll]
  rfl

end

section
open scoped Annotated.Layered.Starting

def inhabit (d : Fin k) : Code k := .seek d (AddressClosure.LocalFields.LocalTruth.each 0 (.mem 0 1))
def growth (d : Fin k) : Code k := AddressClosure.LocalFields.LocalTruth.each d (.seek d.succ (.mem 1 0))
def infinite (d : Fin k) : Code k := .meet (inhabit d) (growth d)

omit [Recipes] [Book] [WithTrees] in
theorem infiniteOf (d : Fin k) :
    VTree.Bounded.formula (infinite d) = SetLogic.infinite d := by
  rw [infinite,inhabit,growth,VTree.Bounded.formula,VTree.Bounded.formula,formulaAll,formulaAll]
  rfl

theorem starts [Deep i] [Layered.Fits j] [Charged 0] (s : Sense E i j F N D) (h : Lit E F N (marks D) t)
    (e : Env E i F ρ) (d : Fin k) (r : ρ d = VTree.Infinite.forever i F t) (w₀ : Here E N w) :
    Meant E i j F N D (inhabit d) ρ w := by
  let u := Infinite.full s h
  let a := VTree.Infinite.zeroType E i
  let x := u.actual s.core a
  refine Meant.item s e w₀ x ?_ (Meant.all s (e.more x) w₀ ?_)
  · rw [r]
    exact s.put u w₀ a (yesAt _ _ _)
  · intro Y L m v y r v₀ d y₀ y₁
    exact y₁

theorem progresses [Deep i] [Layered.Fits j] [Charged 0] (s : Sense E i j F N D) (h : Lit E F N (marks D) t)
    (e : Env E i F ρ) (d : Fin k) (r : ρ d = VTree.Infinite.forever i F t) (w₀ : Here E N w) :
    Meant E i j F N D (growth d) ρ w := by
  refine Meant.all s e w₀ ?_
  intro Y L m v y b v₀ _ y₀ y₁
  let a := s.pull b
  let q := Infinite.full a (h.pull b)
  let z := (e.pull b).more y₀
  let p := Meant.valid a z (.seek d.succ (.mem 1 0))
  rw [r] at y₁
  refine a.casesAt q y₀ v₀ p y₁ ?_
  intro Z K n x u g x₀ _ u₀ _ c
  let a' := a.pull g
  let h' := (h.pull b).pull g
  let q' := Infinite.full a' h'
  let t₀ := q'.actual a'.core u₀
  let t₁ := q'.actual a'.core (VTree.Infinite.succType u₀)
  rw [Bounded.shiftVal]
  refine Meant.item a' (z.pull g) x₀ t₁ ?_ ?_
  · change Has K (member i j _ _ _ _ ((ρ d ∘ m) ∘ n)) x
    rw [r]
    exact a'.put q' x₀ (VTree.Infinite.succType u₀) (yesAt _ _ _)
  · exact a'.changeMember t₀ (y₀.pull g) t₁ x₀ (a'.sym (y₀.pull g) t₀ x₀ c)
      (Infinite.successor a' h' u₀ x₀)

def basic (d : Fin k) : Code k :=
  .meet (AddressClosure.LocalFields.LocalTruth.each d (AddressClosure.LocalFields.LocalTruth.each 0 (.mem 0 d.succ.succ))) (.seek d (infinite 0))

omit [Recipes] [Book] [WithTrees] in
theorem basicOf (d : Fin k) : VTree.Bounded.formula (basic d) = SetLogic.inside d [] := by
  rw [basic,VTree.Bounded.formula,formulaAll,formulaAll,VTree.Bounded.formula,VTree.Bounded.formula,infiniteOf]
  rfl

theorem basicAt [Deep i] [Layered.Fits j] [Charged 0] {S : List Imprint.Index}
    (s : Setting E i j M N G W V A C) (t : Imprint.Intact E i M W A S)
    (e : Env E i (localNames i M) ρ) (d : Fin k)
    (q : ρ d = domain i M W A) (w₀ : Here E N w) :
    Meant E i j (localNames i M) N (localDeck i M G) (basic d) ρ w := by
  let a := s.target
  refine (joined a e w₀ _ _).mpr ⟨?_,?_⟩
  · refine Meant.all a e w₀ ?_
    intro Y L m v x r v₀ _ x₀ x₁
    refine Meant.all (a.pull r) ((e.pull r).more x₀) v₀ ?_
    intro Z K n u y h u₀ g y₀ y₁
    let x₂ := ((a.pull r).memberAt x₀ ((e d).pull r)).move h
      (v₀.pull h) u₀ g (x₁.pull h)
    change Has K (member i j _ _ _ y ((ρ d ∘ m) ∘ n)) u
    rw [q] at x₂ ⊢
    exact s.descends (r.comp h) u₀ y₀ (x₀.pull h) x₂ y₁
  · let f := (Infinite.full a s.light).code
    have y : Hull.Has E (sky i M) W A (VTree.Infinite.forever i (localNames i M) (topGate i M)) :=
      t.infinite (.refl E) (ρ:=Fin.elim0) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    refine Meant.item a e w₀ f ?_ ?_
    · rw [q]
      exact s.admits f w₀ y
    · let z := e.more f
      exact (joined a z w₀ _ _).mpr
        ⟨starts a s.light z 0 rfl w₀,progresses a s.light z 0 rfl w₀⟩

end

section
open DomainTests.LocalTruth (rewire)

def test (p : Code (k+1)) := AddressClosure.LocalFields.LocalTruth.relabel (SetLogic.up SetLogic.shift₂) p

def subset (p : Code (k+1)) :=
  Code.meet (AddressClosure.LocalFields.LocalTruth.each 0 (.meet (.mem 0 2) (test p))) (AddressClosure.LocalFields.LocalTruth.each 1 (AddressClosure.LocalFields.LocalTruth.into (test p) (.mem 0 1)))

omit [Recipes] [Book] [WithTrees] in
theorem literalSep (p : Code (k+1)) :
    VTree.Bounded.formula (envelope (subset p)) =
      SetLogic.restrict 0 (SetLogic.embed (SetLogic.close (SetLogic.separate (VTree.Bounded.formula p)))) := by
  rw [formulaEnvelope,subset,VTree.Bounded.formula,formulaAll,formulaAll,formulaInto]
  simp only [test,VTree.Bounded.formula,renamed]
  rfl

omit [Book] [WithTrees] in
theorem atTest (p : Code (k+1)) (x z y : Obj X) (ρ : Fin k → Obj X) :
    Bounded.val i j F N D (test p) (SetLogic.cons x (SetLogic.cons z (SetLogic.cons y ρ))) =
    Bounded.val i j F N D p (SetLogic.cons x ρ) := by
  rw [test,rewire,SetLogic.cons_up]
  rfl

theorem sliceOf [Deep i] [Layered.Fits j] (s : Setting E i j M N G W V A C)
    (p : Code (k+1)) (h : Env E i (localNames i M) ρ)
    (y₀ : TermAt E y (sky i M)) (g : Arrow L E m) {v t : Obj Y}
    (t₀ : TermAt L t (sky i (M.to m))) (v₀ : Here L (N.to m) v) :
    Has L (member i j (localNames i M ∘ m) (N.to m) (localDeck i M G ∘ m)
      t (Imprint.slice p i M (SetLogic.cons y ρ) ∘ m)) v ↔
      Has L (member i j (localNames i M ∘ m) (N.to m) (localDeck i M G ∘ m) t (y ∘ m)) v ∧
      Has L (Bounded.val i j (localNames i M ∘ m) (N.to m) (localDeck i M G ∘ m) p
        (SetLogic.cons t (change ρ m))) v := by
  rw [(Imprint.sliceMethod p).maps,VTree.Bounded.consChange]
  exact DomainTests.sliced (s.pull g).laws p (h.pull g) (y₀.pull g) t₀ v₀

theorem sliceRow [Deep i] [Layered.Fits j] (s : Setting E i j M N G W V A C) (p : Code (k+1))
    (h : Env E i (localNames i M) ρ) (y₀ : TermAt E y (sky i M)) (w₀ : Here E N w) :
    Meant E i j (localNames i M) N (localDeck i M G) (subset p)
      (SetLogic.cons (Imprint.slice p i M (SetLogic.cons y ρ)) (SetLogic.cons y ρ)) w := by
  let e := h.more y₀
  let t := e.more ((Imprint.sliceMethod p).checked s.base e)
  let a := s.target
  refine (joined a t w₀ _ _).mpr ⟨Meant.all a t w₀ ?_,Meant.all a t w₀ ?_⟩
  · intro Y L m v x r v₀ _ x₀ x₁
    have d := (sliceOf s p h y₀ r x₀ v₀).mp x₁
    refine (joined (a.pull r) ((t.pull r).more x₀) v₀ _ _).mpr ⟨d.1,?_⟩
    rw [Meant,VTree.Bounded.consChange,VTree.Bounded.consChange,atTest]
    exact d.2
  · intro Y L m v x r v₀ _ x₀ x₁
    refine Meant.intro (a.pull r) ((t.pull r).more x₀) v₀ ?_
    intro Z K n u b u₀ g p₀
    let x₂ := ((a.pull r).memberAt x₀ (y₀.pull r)).move b
      (v₀.pull b) u₀ g (x₁.pull b)
    rw [Meant,VTree.Bounded.consChange,VTree.Bounded.consChange,VTree.Bounded.consChange,
      VTree.Bounded.consChange,VTree.Bounded.consChange,atTest] at p₀
    exact (sliceOf s p h y₀ (r.comp b) (x₀.pull b) u₀).mpr ⟨x₂,p₀⟩

theorem sliceWorks (p : Code (k+1)) : Reliable (subset p) (Imprint.slice p) := by
  intro X E i j di dj M N G ρ w W V A C s e w₀
  let η := ρ ∘ Fin.succ
  let y := ρ 0
  have h : Env E i (localNames i M) η := fun t => e t.succ
  have z : ρ = SetLogic.cons y η := by
    funext t
    cases t using Fin.cases <;> rfl
  rw [z]
  exact sliceRow s p h (e 0) w₀

theorem sliceActual [Deep i] [Layered.Fits j] {S : List Imprint.Index}
    (h : Setting E i j M N G W V A C) (t : Imprint.Intact E i M W A S) (w₀ : Here E N w)
    (p : Code (k+1)) (a : (⟨k,p⟩ : Imprint.Index) ∈ S) :
    Meant E i j (localNames i M) N (localDeck i M G) (envelope (subset p)) (unitEnv (domain i M W A)) w :=
  grant h (Imprint.sliceMethod p) (t.filters ⟨k,p⟩ a) (sliceWorks p) w₀

end

end Relativized

end Annotated.Layered.Mahlo.VTree.DomainTests
