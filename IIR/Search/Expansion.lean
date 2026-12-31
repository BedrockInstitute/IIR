module

public import IIR.Search.Streams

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
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

section
open Annotated.Layered.Mahlo.Canopy hiding Valid
open Annotated.Layered.StableTest.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
namespace Plant
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
  (c : Form E C (i+1)) (d : Form E T (i+1))
include c d

/-- Induction on the actual open subtrees. The motive need only be
representable, and may use every displayed parameter. -/
theorem induction [Fits j] (p : Say (trees c d).bind j V)
    (x₀ : TermAt E x (Tree i C T))
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
      TermAt L y (Tree i (C ∘ m) (T ∘ m)) →
      (∀ {Z : Type} {J : Base Z} {n : Z → Y} {a : Obj Z}, Arrow J L n →
        TermAt J a (pos i (C ∘ m) (T ∘ m) y ∘ n) →
        V J (fun z => (m (n z), sub i (C ∘ m ∘ n) (T ∘ m ∘ n) (y ∘ n) a z))) →
      V L (fun v => (m v,y v))) :
    V E (fun v => (v,x v)) := by
  obtain ⟨R,h⟩ := p
  let v := trees c d
  let P : Pred X := fun x y => R (x,y)
  have u : Mahlo.Canopy.Valid E (i+1) j (label i C T) (arity i C T) P := by
    intro Y L m y f y₀
    exact h.form.wk (insertOver f v y₀)
  refine (h.read (insertOver (.refl E) v x₀)).mp
    ((WithTrees.realize (system c d)).induct u x₀ ?_)
  intro Y L m y f y₀ b
  refine (h.read (insertOver f v y₀)).mpr (step f y₀ ?_)
  intro Z J n a g a₀
  let r := f.comp g
  let c₁ := c.wk r
  let d₁ := d.wk r
  let t₁ := trees c₁ d₁
  let y₁ := y₀.pull g
  let e := width c₁ d₁ (rootAt c₁ d₁ y₁)
  let w := a₀.conv e.rev
  let z := arrowAlong e t₁.same ((system c₁ d₁).familyBelow y₁).same w.same
  let h₁ := u (r.comp t₁.drop) t₁.var
  exact (h.read (insertOver r v z.second)).mp
    ((b g w).byEq (sameFill t₁ h₁ z.first z.second z))

end Plant

end

section
/-! A predicate is locally represented by object types. Quantifying
over predicates in these lemmas is external to the displayed calculus. -/
structure Test (X : Type) [Book] where
  run : ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Prop

namespace Test
variable {F G : Test X}

def to (F : Test X) (m : Y → X) : Test Y :=
  ⟨fun L n => F.run L (m ∘ n)⟩

def here (F : Test X) (E : Base X) (x : Obj X) := F.run E id x

def bind (F : Test X) : Question (X × Word) :=
  fun L m => F.run L (Prod.fst ∘ m) (Prod.snd ∘ m)

def join (F G : Test X) : Test X :=
  ⟨fun L m x => F.run L m x ∧ G.run L m x⟩

def atVar (F : Test X) (x : Obj X) : Question X := fun L m => F.run L m (x ∘ m)

def Real (E : Base X) (j : Nat) (A : Obj X) (F : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → Say L j ((F.to m).atVar x)
def Below (E : Base X) (A : Obj X) (F G : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → F.run L m x → G.run L m x

namespace Real
variable (h : Real E j A F)
include h

theorem pull (r : Arrow L E m) : Real L j (A ∘ m) (F.to m) :=
  fun s => h (r.comp s)
theorem atTerm (t₀ : TermAt E t A) : Say E j (F.atVar t) := h (.refl E) t₀
theorem display (a : Form E A i) : Say a.bind j F.bind := h a.drop a.var

theorem join [Fits j] (s : Real E j A G) : Real E j A (F.join G) :=
  fun r t => (h r t).pair (s r t)

theorem further (t₀ : TermAt E t A) (v : F.here E t) (r : Arrow L E m) :
    F.run L m (t ∘ m) := persist (P := F.atVar t) (h.atTerm t₀) r v

theorem transport [Fits i] [Fits j] (a : Form E A i)
    (x₀ : TermAt E x A) (y₀ : TermAt E y A) (e : Coin E i A x y)
    (v : F.here E x) : F.here E y :=
  e.subst a x₀ y₀ (h.display a) v
end Real
end Test

end

section
structure Rule (X : Type) [Book] where
  act : ∀ {Y : Type}, (Y → X) → Test Y → Test Y
  natural : ∀ {Y Z : Type} (m : Y → X) (n : Z → Y) (P : Test Y),
    (act m P).to n = act (m ∘ n) (P.to n)

def Rule.to (s : Rule X) (m : Y → X) : Rule Y :=
  ⟨fun n => s.act (m ∘ n),fun n f => s.natural (m ∘ n) f⟩

/-- The rule is positive only on represented predicates. In particular
we do not require an object universe closed under taking all subobjects. -/
structure Positive (E : Base X) (j : Nat) (A : Obj X) (s : Rule X) : Prop where
  real : ∀ {Y : Type} {L : Base Y} {m : Y → X} {F : Test Y}, Arrow L E m →
    Test.Real L j (A ∘ m) F → Test.Real L j (A ∘ m) (s.act m F)
  mono : ∀ {Y : Type} {L : Base Y} {m : Y → X} {F G : Test Y}, Arrow L E m →
    Test.Real L j (A ∘ m) F → Test.Real L j (A ∘ m) G →
    Test.Below L (A ∘ m) F G → Test.Below L (A ∘ m) (s.act m F) (s.act m G)

variable {s : Rule X} {F G : Test X}

theorem Positive.pull (p : Positive E j A s) (r : Arrow L E m) :
    Positive L j (A ∘ m) (s.to m) :=
  ⟨fun a => p.real (r.comp a),fun a => p.mono (r.comp a)⟩

theorem Rule.push (p : Positive E j A s) (f : Test.Real E j A F)
    (t₀ : TermAt E t A) (w : (s.act id F).here E t) (r : Arrow L E m) :
    (s.act m (F.to m)).here L (t ∘ m) := by
  have e := Test.Real.further (p.real (.refl E) f) t₀ w r
  change ((s.act id F).to m).here L (t ∘ m) at e
  rw [s.natural] at e
  exact e

def Range (j : Nat) (A B : Obj X) (q : Family X) : Test X :=
  ⟨fun L m x => ∃ a : Obj _, TermAt L a (B ∘ m) ∧
    Coin L j (A ∘ m) (fun z => q (m z,a z)) x⟩

theorem covered [Fits j] {q : Family X} (h : Form E A j) (k : Form E B j)
    (w : TermAt k.bind q (A ∘ Prod.fst)) : Test.Real E j A (Range j A B q) := by
  intro Y L m t r t₀
  let b := k.wk r
  let v := w.pull (r.pair k)
  exact Say.reply b (sayCoin (h.wk (r.comp b.drop)) v (t₀.pull b.drop)) (Nat.le_refl _)

theorem offer [Fits j] {q : Family X} (h : Form E A j) (k : Form E B j)
    (w : TermAt k.bind q (A ∘ Prod.fst)) (v : TermAt E t B) :
    (Range j A B q).here E (fill q t) :=
  ⟨_,v,Coin.refl h (specialize k w v)⟩

end

section
open Annotated.Layered.Mahlo.Canopy hiding Valid
open Annotated.Layered.StableTest.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}

section
variable [Recipes]

def forest (i : Nat) (C T x : Obj X) : Family X :=
  sub i (C ∘ Prod.fst) (T ∘ Prod.fst) (x ∘ Prod.fst) Prod.snd

def edges (i : Nat) (C T x : Obj X) : Test X :=
  Range (i+1) (Tree i C T) (pos i C T x) (forest i C T x)

def branches (i : Nat) (C T x : Obj X) : Test X :=
  Range (i+1) T (pos i C T x) (fun p => dataAt i (C ∘ Prod.fst) (T ∘ Prod.fst)
    (forest i C T x) p)

/-- An occurrence of a child is witnessed by its slot. Different
branches may give the same premise. -/
def premise (i : Nat) (C T : Obj X) (s : Rule X) : Test X :=
  ⟨fun L m x => (s.act m (branches i (C ∘ m) (T ∘ m) x)).here L
    (dataAt i (C ∘ m) (T ∘ m) x)⟩

structure Model (E : Base X) (i : Nat) (C T : Obj X) (s : Rule X)
    (H : Grid X) (D : Row X) : Prop where
  graph : Graph E (i+1) (Tree i C T) H D
  down : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
    TermAt L a (Tree i (C ∘ m) (T ∘ m)) → TermAt L b (Tree i (C ∘ m) (T ∘ m)) →
    (Able L (Mahlo.Place.cell (H ∘ m) a b) ↔ (edges i (C ∘ m) (T ∘ m) a).here L b)
  fits : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (Tree i (C ∘ m) (T ∘ m)) →
    (Able L (atW (D ∘ m) a) ↔ (premise i C T s).run L m a)

theorem Model.pull (h : Model E i C T s H D) (r : Arrow L E m) :
    Model L i (C ∘ m) (T ∘ m) (s.to m) (H ∘ m) (D ∘ m) :=
  ⟨h.graph.pull r,fun e => h.down (r.comp e),fun e => h.fits (r.comp e)⟩

variable [WithTrees] [WithComputation] [Deep i]
variable (c : Form E C (i+1)) (d : Form E T (i+1))
include c d

theorem realEdges (p : TermAt E x (Tree i C T)) :
    Test.Real E (i+1) (Tree i C T) (edges i C T x) :=
  let a := positions c d p
  covered (trees c d) a (child (c.wk a.drop) (d.wk a.drop) (p.pull a.drop) a.var)

theorem realBranches (p : TermAt E x (Tree i C T)) :
    Test.Real E (i+1) T (branches i C T x) :=
  let a := positions c d p
  let c₁ := c.wk a.drop
  let d₁ := d.wk a.drop
  covered d a (payload c₁ d₁ (child c₁ d₁ (p.pull a.drop) a.var))

theorem realPremise (p : Positive E (i+1) T s) :
    Test.Real E (i+1) (Tree i C T) (premise i C T s) := by
  intro Y L m x r t₀
  let f := c.wk r
  let e := d.wk r
  let b := branches i (C ∘ m) (T ∘ m) x
  refine (Test.Real.atTerm (p.real r (realBranches f e t₀)) (payload f e t₀)).congr ?_
  intro Z K n g
  change ((s.act m b).to n).here K (dataAt i _ _ x ∘ n) ↔ _
  rw [s.natural]
  rfl

theorem display (p : Positive E (i+1) T s) :
    ∃ H D, Model E i C T s H D := by
  let h := trees c d
  let k := h.wk h.drop
  obtain ⟨R,r⟩ := Test.Real.display (realEdges (c.wk h.drop) (d.wk h.drop) h.var) k
  obtain ⟨B,b⟩ := Test.Real.display (realPremise c d p) h
  refine ⟨(fun v a b => R ((v,a),b)),(fun v a => B (v,a)),⟨h,?_,?_⟩,?_,?_⟩
  · intro Y L m x y e x₀ y₀
    exact r.form.wk (insertOver (insertOver e h x₀) k y₀)
  · intro Y L m x e x₀
    exact b.form.wk (insertOver e h x₀)
  · intro Y L m x y e x₀ y₀
    exact r.read (insertOver (insertOver e h x₀) k y₀)
  · intro Y L m x e x₀
    exact b.read (insertOver e h x₀)

end

section
variable [Recipes]

def checkedProof (i : Nat) (C T : Obj X) (H : Grid X) (D : Row X) : Test X :=
  ⟨fun L m a => Valid L (i+1) (Tree i (C ∘ m) (T ∘ m)) (H ∘ m) (D ∘ m) a⟩

def proved (i : Nat) (C T : Obj X) (H : Grid X) (D : Row X) : Test X :=
  ⟨fun L m a => ∃ w,
    TermAt L w (Tree i (C ∘ m) (T ∘ m)) ∧ (checkedProof i C T H D).run L m w ∧
    Coin L (i+1) (T ∘ m) (dataAt i (C ∘ m) (T ∘ m) w) a⟩

namespace Model
variable (h : Model E i C T s H D)
include h

theorem realCheck [Fits (i+1)] :
    Test.Real E (i+1) (Tree i C T) (checkedProof i C T H D) :=
  fun r t => (h.graph.pull r).sayValid t

variable [WithTrees] [WithComputation] [Deep i]
variable (c : Form E C (i+1)) (d : Form E T (i+1))
include c d

theorem real : Test.Real E (i+1) T (proved i C T H D) := by
  intro Y L m a r p
  let e := h.pull r
  let w := e.graph.domain
  let c₁ := c.wk (r.comp w.drop)
  let d₁ := d.wk (r.comp w.drop)
  let k := (e.realCheck w.drop w.var).pair
    (sayCoin d₁ (payload c₁ d₁ w.var) (p.pull w.drop))
  exact Say.reply w k (Nat.le_refl _)

theorem reached (x₀ : TermAt E x (Tree i C T)) (u₀ : TermAt E u (pos i C T x)) :
    Able E (Mahlo.Place.cell H x (sub i C T x u)) :=
  (h.down (.refl E) x₀ (child c d x₀ u₀)).mpr
    ⟨_,u₀,Coin.refl h.graph.domain (child c d x₀ u₀)⟩

theorem premiseProof (x₀ : TermAt E x (Tree i C T))
    (v : Valid E (i+1) (Tree i C T) H D x) :
    Test.Below E T (branches i C T x) (proved i C T H D) := by
  intro Y L m t r t₀ k
  obtain ⟨u,u₀,e⟩ := k
  let z := h.pull r
  let c₁ := c.wk r
  let d₁ := d.wk r
  let p := x₀.pull r
  let a := child c₁ d₁ p u₀
  exact ⟨_,a,z.graph.follow p a (v.pull r) (z.reached c₁ d₁ p u₀),e⟩
end Model

end

namespace Model
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable (h : Model E i C T s H D)
  (c : Form E C (i+1)) (d : Form E T (i+1))
include h c d

section
/-- From one valid proof at every slot in an open position, assemble
a node all of whose children validate. No choice over closed terms. -/
theorem children (v : TermAt E I (Marks i C)) (t₀ : TermAt E t T)
    {q : Family X} (u : TermAt (slotsAt c v).bind q (Tree i C T ∘ Prod.fst))
    (a : (checkedProof i C T H D).run (slotsAt c v).bind Prod.fst q) :
    let f := funOf (Slots i C I) (Tree i C T) q
    let w := node i C T I t f
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (Tree i C T ∘ m) → Able L (Mahlo.Place.cell (H ∘ m) (w ∘ m) x) →
      Valid L (i+1) (Tree i C T ∘ m) (H ∘ m) (D ∘ m) x := by
  intro f w Y L m x r x₀ e
  let b := slotsAt c v
  let g := h.graph.domain
  let f₀ := funLam b g u
  let w₀ := formNode c d v t₀ f₀
  obtain ⟨p,p₀,b₀⟩ := (h.down r (w₀.pull r) x₀).mp e
  let c₁ := c.wk r
  let d₁ := d.wk r
  let v₁ := v.pull r
  let t₁ := t₀.pull r
  let p₁ := p₀.conv ((posEq c d v t₀ f₀).pull r)
  let g₁ := g.wk r
  let e₁ := (subEq c₁ d₁ v₁ t₁ (f₀.pull r) p₁).thenEq
    (beta (b.wk r) (g₁.wk (b.wk r).drop) (u.pull (r.pair b)) p₁)
  let j₁ := insertOver r b p₁
  have s := Test.Real.further ((h.pull b.drop).realCheck) u a j₁
  have i₁ := (Coin.ofEq g₁ e₁.second e₁.rev).trans b₀ g₁ e₁.second e₁.first x₀
  exact (h.graph.pull r).roll e₁.second x₀ i₁ s

end

section
theorem fitInput (p : Positive E (i+1) T s)
    (v : TermAt E I (Marks i C)) (t₀ : TermAt E t T)
    {q k : Family X} (u : TermAt (slotsAt c v).bind q (Tree i C T ∘ Prod.fst))
    (k₀ : TermAt (slotsAt c v).bind k (T ∘ Prod.fst))
    (a : Coin (slotsAt c v).bind (i+1) (T ∘ Prod.fst)
      (dataAt i (C ∘ Prod.fst) (T ∘ Prod.fst) q) k)
    (z : (s.act id (Range (i+1) T (Slots i C I) k)).here E t) :
    let f := funOf (Slots i C I) (Tree i C T) q
    Able E (atW D (node i C T I t f)) := by
  intro f
  let w := node i C T I t f
  let b := slotsAt c v
  let g := trees c d
  let f₀ := funLam b g u
  let w₀ := formNode c d v t₀ f₀
  let e := dataEq c d v t₀ f₀
  let F := Range (i+1) T (Slots i C I) k
  let G := branches i C T w
  have p₀ : Test.Real E (i+1) T F := covered d b k₀
  have p₁ : Test.Real E (i+1) T G := realBranches c d w₀
  have z₀ := Test.Real.transport (p.real (.refl E) p₀) d t₀ e.first (Coin.ofEq d t₀ e.rev) z
  refine (h.fits (.refl E) w₀).mpr
    (p.mono (.refl E) p₀ p₁ ?_ (.refl E) e.first z₀)
  intro Y L m y r y₀ w₁
  obtain ⟨l,l₀,e₀⟩ := w₁
  let c₁ := c.wk r
  let d₁ := d.wk r
  let g₁ := g.wk r
  let q₁ := (subEq c₁ d₁ (v.pull r) (t₀.pull r) (f₀.pull r) l₀).thenEq
    (beta (b.wk r) (g₁.wk (b.wk r).drop) (u.pull (r.pair b)) l₀)
  let d₂ := payload (c₁.wk g₁.drop) (d₁.wk g₁.drop) g₁.var
  let e₁ := sameBody g₁ (d₁.wk g₁.drop) d₂ q₁.first q₁.second q₁
  let r₁ := insertOver r b l₀
  let q₂ := k₀.pull r₁
  have j₀ := (Coin.ofEq d₁ e₁.first e₁).trans (a.pull r₁) d₁ e₁.first e₁.second q₂
  exact ⟨_,l₀.conv ((posEq c d v t₀ f₀).rev.pull r),j₀.trans e₀ d₁ e₁.first q₂ y₀⟩

end

section
theorem assemble (p : Positive E (i+1) T s) (v : TermAt E I (Marks i C))
    (t₀ : TermAt E t T) {k : Family X}
    (k₀ : TermAt (slotsAt c v).bind k (T ∘ Prod.fst))
    (u : (proved i C T H D).run (slotsAt c v).bind Prod.fst k)
    (z : (s.act id (Range (i+1) T (Slots i C I) k)).here E t) :
    (proved i C T H D).here E t := by
  obtain ⟨q,q₀,b₀,e⟩ := u
  let r := funLam (slotsAt c v) (trees c d) q₀
  let w := formNode c d v t₀ r
  exact ⟨_,w,h.graph.close w (h.fitInput c d p v t₀ q₀ k₀ e z) (h.children c d v t₀ q₀ b₀),
    Coin.ofEq d (payload c d w) (dataEq c d v t₀ r)⟩

theorem unroll [BottomRoom] (p : Positive E (i+1) T s)
    (t₀ : TermAt E t T) (v : (proved i C T H D).here E t) :
    (s.act id (proved i C T H D)).here E t := by
  obtain ⟨w,w₀,a,e⟩ := v
  have g : Test.Real E (i+1) T (proved i C T H D) := h.real c d
  let u := payload c d w₀
  have x := (h.fits (.refl E) w₀).mp (h.graph.origin w₀ a)
  have r := p.mono (.refl E) (realBranches c d w₀) g (h.premiseProof c d w₀ a) (.refl E) u x
  exact Test.Real.transport (p.real (.refl E) g) d u t₀ e r

end

end Model

section
def motive [Recipes] (i : Nat) (C T : Obj X) (H : Grid X) (D : Row X) (G : Test X) :
    Test X :=
  ⟨fun L m x => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n →
    (checkedProof i C T H D).run K (m ∘ n) (x ∘ n) →
    G.run K (m ∘ n) (dataAt i (C ∘ m) (T ∘ m) x ∘ n)⟩

def ProgressiveFor (E : Base X) (T : Obj X) (s : Rule X) (F G : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → F.run L m x →
    (s.act m ((F.join G).to m)).here L x → G.run L m x

namespace Model
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable (h : Model E i C T s H D)
  (c : Form E C (i+1)) (d : Form E T (i+1))
include h c d

theorem representedMotive (g : Test.Real E (i+1) T P₀) :
    Test.Real E (i+1) (Tree i C T) (motive i C T H D P₀) := by
  intro Y L m x r x₀
  exact (h.realCheck r x₀).arrow (g r (payload (c.wk r) (d.wk r) x₀))

theorem reduce [BottomRoom] (p : Positive E (i+1) T s)
    (g : Test.Real E (i+1) T P₀)
    (step : ProgressiveFor E T s (proved i C T H D) P₀)
    (x₀ : TermAt E x (Tree i C T))
    (below : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
      TermAt L u (pos i C T x ∘ m) →
      (motive i C T H D P₀).run L m (sub i (C ∘ m) (T ∘ m) (x ∘ m) u))
    (a : Valid E (i+1) (Tree i C T) H D x) : P₀.here E (dataAt i C T x) := by
  let y := payload c d x₀
  have e := (h.fits (.refl E) x₀).mp (h.graph.origin x₀ a)
  refine step (.refl E) y ⟨_,x₀,a,Coin.refl d y⟩
    (p.mono (.refl E) (realBranches c d x₀) (Test.Real.join (h.real c d) g) ?_ (.refl E) y e)
  intro Y L m t r t₀ k
  refine ⟨h.premiseProof c d x₀ a r t₀ k,?_⟩
  obtain ⟨u,u₀,v⟩ := k
  let c₁ := c.wk r
  let d₁ := d.wk r
  let z := x₀.pull r
  let b := child c₁ d₁ z u₀
  have j₁ := (h.pull r).reached c₁ d₁ z u₀
  have j₂ := (h.graph.pull r).follow z b (a.pull r) j₁
  exact Test.Real.transport (g.pull r) d₁ (payload c₁ d₁ b) t₀ v (below r u₀ (.refl _) j₂)
end Model

end

end Growth

end

end Annotated.Layered.Tableau
