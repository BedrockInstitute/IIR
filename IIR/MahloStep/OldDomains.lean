module

public import IIR.MahloStep.Prerequisites

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}

section
/-! Combine the individual truths on the inner field into the full small universal
assertion, allowing arbitrary further open substitutions. -/
variable {I : Obj X}

theorem Sentences.revealed [Deep i] (p : Counting E i s c) (a : Alternatives E i s u)
    (h : Sentences E i s I f)
    (all : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
      TermAt L t (I ∘ m) → Revealed L i (s.to m) (c.to m) (call (I ∘ m) (localNames i (s.base.to m)) (f ∘ m) t)) :
    Revealed E i s c (universalAtHome i s I f) := by
  intro Y L m w r w₀
  let v := (p.table.known.book.original.compose p.view).pull r
  let d := (p.pull r).actual w₀
  rw [universalHereMove]
  refine ((h.pull r).exchange (p.table.known.pull r) (a.pull r) d).trans
    (Iff.trans ?_ ((h.pull r).read v w₀).symm)
  constructor
  · intro l Z K n t j t₀
    exact (all (r.comp j) t₀ (.refl _) (w₀.pull j)).mp (l j t₀)
  · intro l Z K n t j t₀
    exact (all (r.comp j) t₀ (.refl _) (w₀.pull j)).mpr (l j t₀)

theorem bySame [Deep i] (x₀ : TermAt E x (localNames i s.base))
    (y₀ : TermAt E y (localNames i s.base)) (e : EqAt E x y (localNames i s.base)) :
    SameReading E i s x y := by
  intro Y L m N π w r h w₀
  let a := (Guard.read h).guardEq (x₀.pull r) (y₀.pull r) (e.pull r) w₀
  exact ⟨fun p => p.byEq a,fun p => p.byEq a.rev⟩

end

section
/-! The induction step on the inner field uses only the interpretation of registered
nodes at each open child. -/
def Children (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (horns i s.base x ∘ m) →
      Revealed L i (s.to m) (c.to m) (twig i (s.base.to m) (x ∘ m) t)

theorem Clause.ray [Charged 0] [Deep i] (h : Clause E i s x) (p : Counting E i s c)
    (b : Lamps E i s.base s.width s.text)
    (t₀ : TermAt E t (LocalFields.horns i s.base x))
    (r : Revealed E i s c (twig i s.base x t)) :
    Revealed E i s c (call (LocalFields.horns i s.base x) (localNames i s.base) (rays i s x) t) := by
  let k := p.table.known
  let d := h.pairCode k b t₀
  let z := (h.light k b).each (.refl E) t₀
  have e : SameReading E i s (reverseOf i s (flare i s.base x t)) (call (LocalFields.horns i s.base x) (localNames i s.base) (rays i s x) t) :=
    bySame (d.opposite k).typed z.typed (h.beta k b t₀).rev
  have l : Revealed E i s c (flare i s.base x t) :=
    Revealed.dual p (h.lamp k b t₀) (h.twigs k t₀) (h.leafReads p t₀) r
  exact fun {_ _ _ _} j w₀ => SameReading.read e p (Revealed.negative p d l) j w₀

omit [WithTrees] in
theorem spectrumMove (i : Nat) (s : Booklet X) (x : Obj X) (m : Y → X) :
    spectrum i s x ∘ m = spectrum i (s.to m) (x ∘ m) := by
  unfold spectrum
  rw [universalHereMove,raysMove]
  rfl

theorem Clause.reveal [Charged 0] [Deep i] (h : Clause E i s x) (p : Counting E i s c)
    (b : Lamps E i s.base s.width s.text) (a : Alternatives E i s u)
    (r : Children E i s c x) :
    Revealed E i s c x := by
  let k := p.table.known
  have e : SameReading E i s (spectrum i s x) x := by
    intro Y L m N π w j v w₀
    rw [spectrumMove]
    exact (h.pull j).fold (k.pull j) (Lamps.pull b j) v w₀
  intro Z K n w j₀ w₀
  refine SameReading.read e p ?_ j₀ w₀
  intro Z' K' n' w' j₁ w₁
  refine Sentences.revealed p a (h.light k b) ?_ j₁ w₁
  intro Y L m t j t₀
  rw [raysMove]
  exact fun d₀ d₁ => (h.pull j).ray (p.pull j) (Lamps.pull b j) t₀ (r j t₀) d₀ d₁

end

end Place.AddressClosure.LocalFields

end

section
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}

/-! Transport only representable predicates on the fibres. The second argument of the
motive is a path and does not occur in its body. -/
namespace Section
variable {D₀ : Family X}

def alongId (i j : Nat) (A x : Obj X) (D : Family X) : Obj X :=
  fun r => lam (A r) (fun t => ident i (A r) (x r) t ⟶ U j)
    (fun t => fn (ident i (A r) (x r) t) (U j) fun _ => D (r,t))

theorem alongIdTyped [Layered.Fits i] [Layered.Fits j] (h : Form E A i) (x₀ : TermAt E x A) (d : Form h.bind D₀ j) :
    TermAt E (alongId i j A x D₀) (atPath i j A x) :=
  let z := idForm (h.wk h.drop) (x₀.pull h.drop) h.var
  Script.lambda h (funSpace z (univ _ j)) (chooseType z (d.wk z.drop))

theorem atPathBeta [Layered.Fits i] [Layered.Fits j] (h : Form E A i) (x₀ : TermAt E x A)
    (d : Form h.bind D₀ j) (y₀ : TermAt E y A)
    (e : TermAt E u (Mahlo.path i A x y)) :
    Same E (fun r => Annotated.Write.result i j (A r) (x r) (alongId i j A x D₀ r) (y r) (u r)) (fill D₀ y) j := by
  let z := idForm (h.wk h.drop) (x₀.pull h.drop) h.var
  let q := Script.beta h (funSpace z (univ _ j)) (chooseType z (d.wk z.drop)) y₀
  exact (arrowEq (idForm h x₀ y₀) (univ E j) q e e.same).thenEq
    (constBeta (idForm h x₀ y₀) e (d.wk (Mahlo.along (.refl E) h y₀)))

end Section

section
open Guard
namespace Section
variable {R₀ : Property X} {D₀ : Family X}

section
/-! Path elimination transports an open question while keeping its answer a term of
the object calculus. -/
theorem carry [Layered.Fits j] [Layered.Fits i] (h : Form E A i) (x₀ : TermAt E x A)
    (d : Form h.bind D₀ j) (y₀ : TermAt E y A)
    (e : Able E (Mahlo.path i A x y)) (p : Able E (fill D₀ x)) :
    Able E (fill D₀ y) := by
  obtain ⟨_,t⟩ := e
  obtain ⟨_,u⟩ := p
  let v := u.conv (atPathBeta h x₀ d x₀ (Script.reflexive h x₀)).rev
  exact ⟨_,(Script.path h x₀ (alongIdTyped h x₀ d) v y₀ t).conv (atPathBeta h x₀ d y₀ t)⟩

theorem homotopy [Layered.Fits i] (h : Form E A i) (x₀ : TermAt E x A)
    (y₀ : TermAt E y A) (e : EqAt E x y A) : Able E (Mahlo.path i A x y) :=
  let z := idForm (h.wk h.drop) (x₀.pull h.drop) h.var
  ⟨_,(Script.reflexive h x₀).conv (sameFill h z x₀ y₀ e)⟩

theorem invoke [Layered.Fits j] [Layered.Fits i] (h : Form E A i) (f₀ : Say h.bind j (Guard.asks R₀))
    (x₀ : TermAt E x A) (y₀ : TermAt E y A) (e : Able E (Mahlo.path i A x y))
    (p : R₀ E id x) : R₀ E id y := by
  obtain ⟨_,a⟩ := f₀
  exact (a.read (Mahlo.along (.refl E) h y₀)).mp (carry h x₀ a.form y₀ e
    ((a.read (Mahlo.along (.refl E) h x₀)).mpr p))

end

section
/-! Each valid address in the table denotes the original name. Representability
persists under subsequent changes of base. -/
def rest (R : Property X) (m : Y → X) : Property Y :=
  fun K n x => R K (m ∘ n) x

def HasSay (E : Base X) (j : Nat) (A : Obj X) (R : Property X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (A ∘ m) →
    Say L j (fun K n => R K (m ∘ n) (x ∘ n))

theorem HasSay.pull (h : HasSay E j A R₀) (r : Arrow L E m) :
    HasSay L j (A ∘ m) (rest R₀ m) := fun g => h (r.comp g)

theorem HasSay.test (h : HasSay E j A R₀) (t : Form E A i) :
    Say t.bind j (Guard.asks R₀) := h t.drop t.var

def Summons (i : Nat) (A W C : Obj X) (R : Property X) : Property X :=
  fun L m x =>
    ∀ {Z : Type} {K : Base Z} {n : Z → _} {t : Obj Z},
      Arrow K L n → TermAt K t (W ∘ m ∘ n) →
      Able K (Mahlo.path i (A ∘ m ∘ n) (x ∘ n) (call (W ∘ m ∘ n) (A ∘ m ∘ n) (C ∘ m ∘ n) t)) →
      R K (m ∘ n) (call (W ∘ m ∘ n) (A ∘ m ∘ n) (C ∘ m ∘ n) t)

theorem issue [Deep i] (w : Form E W i) (h : Form E A (i+1)) (c₀ : TermAt E C (line W A))
    (x₀ : TermAt E x A) (k : HasSay E i A R₀) :
    Say E (i+1) (fun L m => Summons (i+1) A W C R₀ L m (x ∘ m)) := by
  let b := w.drop
  let t := use (w.wk b) (h.wk b) (c₀.pull b) w.var
  let r := idForm (h.wk b) (x₀.pull b) t
  let p := Say.each w ((Say.embody r).send (k b t)) (Nat.le_max_right _ i)
  have e : max (i+1) i = i+1 := Nat.max_eq_left (Nat.le_succ _)
  refine (p.transport e).congr ?_
  intro Y L m j
  constructor
  · intro a Z K n u l u₀ g
    exact a l u₀ (.refl K) g
  · intro a Z K n u l u₀ V B o f g
    exact a (l.comp f) (u₀.pull f) g

theorem advertised [Deep i] (w : Form E W i) (h : Form E A (i+1)) (c₀ : TermAt E C (line W A))
    (k : HasSay E i A R₀) :
    HasSay E (i+1) A (Summons (i+1) A W C R₀) :=
  fun r x => issue (R₀:=rest R₀ _) (w.wk r) (h.wk r) (c₀.pull r) x (HasSay.pull k r)

end

end Section

end

end Place.AddressClosure.LocalFields

end

section
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields

section
/-! The induction hypothesis is itself an open question in the object calculus, so it
can be transported along a path between parent names. -/
open VTree
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
open Guard
namespace Section
variable {R₀ : Property X} {D₀ : Family X}

def familyBelow (i : Nat) (F : Obj X) (R : Property X) : Property X :=
  fun L m x =>
    ∀ {Z : Type} {K : Base Z} {n : Z → _} {t : Obj Z},
      Arrow K L n → TermAt K t (Ix i (F ∘ m) x ∘ n) →
      R K (m ∘ n) (below i (F ∘ m ∘ n) (x ∘ n) t)

theorem families [Deep i] (h : Form E F (i+1)) (k : HasSay E (i+1) (Name i F) R₀) :
    HasSay E (i+1) (Name i F) (familyBelow i F R₀) := by
  intro Y L m x j x₀
  let a := h.wk j
  let w := size a x₀
  let z := use (w.wk w.drop) ((names a).wk w.drop) ((children a x₀).pull w.drop) w.var
  let p := k (j.comp w.drop) z
  refine (Say.each w p (Nat.le_succ _)).congr ?_
  intro Z K n b
  exact Iff.rfl

theorem moved [Deep i] (h : Form E F (i+1)) (k : HasSay E (i+1) (Name i F) R₀)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (e : Able E (Mahlo.path (i+1) (Name i F) x y))
    (b : familyBelow i F R₀ E id x) : familyBelow i F R₀ E id y :=
  invoke (R₀:=familyBelow i F R₀) (names h) (HasSay.test (families h k) (names h)) x₀ y₀ e b

end Section

end

section
/-! Supply the required reply for an addressed name. Equality of readings in the small
domain only rewrites the interpretation of the same syntactic term. -/
open VTree
variable [Book] [Recipes] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
open Guard
namespace Section
variable {R₀ : Property X} {D₀ : Family X}

omit [Recipes] in
theorem extract [Deep i] (h : Form E A (i+1)) (k : HasSay E i A R₀)
    (w : Form E W i) (c₀ : TermAt E C (line W A))
    (x₀ : TermAt E x A) (s₀ : Hull.Has E A W C x)
    (b : Summons (i+1) A W C R₀ E id x) : R₀ E id x := by
  obtain ⟨_,l,e⟩ := s₀
  let t := use w h c₀ l
  let j := b (.refl E) l (homotopy h x₀ t e.rev)
  exact invoke (R₀:=R₀) h (HasSay.test k h) t x₀ (homotopy h t x₀ e) j

structure Descends (E : Base X) (i : Nat) (F W C : Obj X) : Prop where
  labels : Form E F (i+1)
  points : Form E W i
  decode : TermAt E C (line W (Name i F))
  next : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x t : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) →
    Hull.Has L (Name i (F ∘ m)) (W ∘ m) (C ∘ m) x →
    TermAt L t (Ix i (F ∘ m) x) →
    Hull.Has L (Name i (F ∘ m)) (W ∘ m) (C ∘ m) (below i (F ∘ m) x t)

theorem Descends.pull (h : Descends E i F W C) (r : Arrow L E m) :
    Descends L i (F ∘ m) (W ∘ m) (C ∘ m) :=
  ⟨h.labels.wk r,h.points.wk r,h.decode.pull r,fun e => h.next (r.comp e)⟩

def Admissible (E : Base X) (i : Nat) (F W C : Obj X) (R : Property X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) →
    Hull.Has L (Name i (F ∘ m)) (W ∘ m) (C ∘ m) x →
      familyBelow i F R L m x → R L m x

theorem Admissible.pull (h : Admissible E i F W C R₀) (r : Arrow L E m) :
    Admissible L i (F ∘ m) (W ∘ m) (C ∘ m) (rest R₀ m) :=
  fun a => h (r.comp a)

end Section

end

section
/-! Invoke the induction step only through the given registration table from the
preceding level. The path goes from an arbitrary open parent to a coded parent. -/
open VTree
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
open Guard
namespace Section
variable {R₀ : Property X} {D₀ : Family X}

def guarded (i : Nat) (F W C : Obj X) (R : Property X) : Property X :=
  Summons (i+1) (Name i F) W C R

theorem Descends.caseAt [Deep i] (h : Descends E i F W C) (k : HasSay E i (Name i F) R₀)
    (b : Admissible E i F W C R₀)
    (x₀ : TermAt E x (Name i F))
    (d : familyBelow i F (guarded i F W C R₀) E id x)
    (t₀ : TermAt E t W)
    (e : Able E (Mahlo.path (i+1) (Name i F) x (call W (Name i F) C t))) :
    R₀ E id (call W (Name i F) C t) := by
  let v := use h.points (names h.labels) h.decode t₀
  have o : Hull.Has E (Name i F) W C (call W (Name i F) C t) := ⟨t,t₀,v.same⟩
  have g : familyBelow i F (guarded i F W C R₀) E id (call W (Name i F) C t) :=
    moved (R₀:=guarded i F W C R₀) h.labels (advertised h.points (names h.labels)
      h.decode k) x₀ v e d
  refine b (.refl E) v o ?_
  intro Y L m u r u₀
  let a := h.pull r
  let w := v.pull r
  let p := use (size a.labels w) (names a.labels) (children a.labels w) u₀
  have q : Hull.Has L (Name i (F ∘ m)) (W ∘ m) (C ∘ m) (call (W ∘ m) (Name i (F ∘ m)) (C ∘ m) (t ∘ m)) :=
    ⟨_,t₀.pull r,w.same⟩
  exact extract (R₀:=rest R₀ m) (names a.labels) (HasSay.pull k r)
    a.points a.decode p (h.next r w q u₀) (g r u₀)

theorem Descends.guide [Deep i] (h : Descends E i F W C) (k : HasSay E i (Name i F) R₀)
    (b : Admissible E i F W C R₀)
    (x₀ : TermAt E x (Name i F))
    (d : familyBelow i F (guarded i F W C R₀) E id x) :
    guarded i F W C R₀ E id x := by
  intro Y L m t r t₀ e
  refine (h.pull r).caseAt (R₀:=rest R₀ m) (HasSay.pull k r) (Admissible.pull b r)
    (x₀.pull r) ?_ t₀ e
  intro Z K n y u y₀
  exact d (r.comp u) y₀

theorem Descends.infer [Deep i] (h : Descends E i F W C) (k : HasSay E i (Name i F) R₀)
    (b : Admissible E i F W C R₀)
    (x₀ : TermAt E x (Name i F)) (d : Hull.Has E (Name i F) W C x) :
    R₀ E id x := by
  have u : HasSay E (i+1) (Name i F) (guarded i F W C R₀) :=
    advertised h.points (names h.labels) h.decode k
  refine extract (names h.labels) k h.points h.decode x₀ d ?_
  apply Guard.infer (T:=guarded i F W C R₀) h.labels (HasSay.test u (names h.labels)) x₀
  intro Y L m y r y₀ l
  exact (h.pull r).guide (R₀:=rest R₀ m) (HasSay.pull k r) (Admissible.pull b r) y₀ l

end Section

end

section
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}

/-! Express pointwise equivalence of two small truth values as an open formula at any
position of the inner field. -/
namespace Section

def coincides (N : Room X) (P Q : Place.Row X) : Question X :=
  fun L m =>
    ∀ {Z : Type} {K : Base Z} {n : Z → _} {v : Obj Z},
      Arrow K L n → Here K (N.to (m ∘ n)) v →
      (Has K (P ∘ m ∘ n) v ↔ Has K (Q ∘ m ∘ n) v)

omit [Recipes] [WithTrees] in
theorem pointwise [Layered.Fits i] (t : Site E i N) (p : Fits E N i P₀) (q : Fits E N i Q₀) :
    Say E i (coincides N P₀ Q₀) := by
  let a := t.points
  let b := Say.embody (p a.drop a.var)
  let d := Say.embody (q a.drop a.var)
  refine (Say.each a ((b.arrow d).pair (d.arrow b)) (Nat.le_refl i)).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n v e v₀
    exact ⟨(h e v₀).1 (.refl _),(h e v₀).2 (.refl _)⟩
  · intro h Z K n v e v₀
    exact ⟨fun {_ _ _} u => (h (e.comp u) (v₀.pull u)).mp,
      fun {_ _ _} u => (h (e.comp u) (v₀.pull u)).mpr⟩

def disclose (i : Nat) (s : Booklet X) (c : Counter X) : Property X :=
  fun L m x => Revealed L i (s.to m) (c.to m) x

theorem sayOnce [Deep i] (p : Counting E i s c) (x₀ : TermAt E x (localNames i s.base)) :
    Say E i (fun L m => Revealed L i (s.to m) (c.to m) (x ∘ m)) := by
  obtain ⟨_,h⟩ := p.force x₀
  let u := p.table.known.book.original.compose p.view
  have a : Fits E (c.room i) i (meaning i s.base (c.room i) (raw c.home s.route) x) :=
    (Guard.fixed (Guard.along u) x₀).typed
  refine (pointwise p.site h.stable.typed a).congr ?_
  intro Y L m r
  constructor
  · intro g Z K n v t v₀
    have d := (h.read (r.comp t) v₀).symm.trans (g t v₀)
    rw [meaningMove] at d
    exact d
  · intro g Z K n v t v₀
    rw [meaningMove]
    exact (h.read (r.comp t) v₀).trans (g t v₀)

theorem sayAll [Deep i] (p : Counting E i s c) :
    HasSay E i (localNames i s.base) (disclose i s c) :=
  fun r x₀ => sayOnce (p.pull r) x₀

end Section

section
/-! Registered guards give a domain of names closed under all the children that occur.
Use that domain to index induction in the object calculus. -/
namespace Section

omit [WithTrees] in
theorem down [Deep i] (k : Built E i s) :
    Descends E i (family i s.base.pt) s.width s.text := by
  let v := k.book.names.toBranches
  refine ⟨(localWords k.book.original.source).syntaxTy,v.base.small,v.expr,?_⟩
  intro Y L m x t r x₀ d t₀
  exact (((Atlas.parts k) r x₀ d).2 t₀).1

theorem entitled [Charged 0] [Deep i] (p : Counting E i s c) (a : Alternatives E i s u)
    (b : Lamps E i s.base s.width s.text) :
    Admissible E i (family i s.base.pt) s.width s.text (disclose i s c) := by
  intro Y L m x r x₀ d e
  have j : Clause L i (s.to m) x := ⟨x₀,d⟩
  intro Z K n y w y₀
  exact j.reveal (p.pull r) (Lamps.pull b r) (a.pull r) e w y₀

end Section

theorem Clause.exactRead [Charged 0] [Deep i] (h : Clause E i s x) (p : Counting E i s c)
    (a : Alternatives E i s u) (b : Lamps E i s.base s.width s.text) :
    Revealed E i s c x := by
  intro Y L m v r v₀
  exact (Section.down p.table.known).infer (R₀:=Section.disclose i s c)
    (Section.sayAll p) (Section.entitled p a b) h.typed h.code r v₀

end

end

end Place.AddressClosure.LocalFields

end

end Annotated.Layered.Mahlo
