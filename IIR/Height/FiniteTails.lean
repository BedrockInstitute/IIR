module

public import IIR.Successor.Membership

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 2400
set_option maxHeartbeats 570000
namespace Annotated.Layered.StableTest.Width.SameLevel.Recover
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Script
open Annotated.Write hiding U

section
/-! One more level of elimination suffices to replace the comparison table obtained
from the top signature by ordinary recursion on names. -/
variable [Book]
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X} {i j : Nat}
variable {M : Room X} {F I J a b x y z w : Obj X}
variable {G H : Grid X} {D D' : Mahlo.Place.Matrix X} {R : DomainTests.Deck X}

section
variable [Annotated.Layered.Fits j]
def Coincide (E : Base X) (M : Room X) (I J : Obj X) (D D' : Mahlo.Place.Matrix X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a b : Obj Y⦄,
    Arrow L E m → Here L (M.to m) w → TermAt L a (I ∘ m) → TermAt L b (J ∘ m) →
    (Has L (Mahlo.Place.right (slice (D ∘ m) a) b) w ↔ Has L (Mahlo.Place.right (slice (D' ∘ m) a) b) w)

theorem line (p : Table E M i j I J G H D) (q : Table E M i j I J G H D')
    (e : Coincide E M I J D D') (w₀ : Here E M w)
    (h : Has E (coversEach j M I J G H D) w) :
    Has E (coversEach j M I J G H D') w := by
  refine q.write w₀ ?_
  intro Y L m z a r z₀ t a₀ α
  refine (p.pull r).proceed ((q.pull r).any a₀) z₀ (p.cover.move r (w₀.pull r) z₀ t (h.pull r)) a₀ α ?_
  intro Z K n w b y w₁ _ b₀ β j₀
  exact (q.pull (r.comp y)).chooseAt w₁ (a₀.pull y) b₀ β
    ((e (r.comp y) w₁ (a₀.pull y) b₀).mp j₀)

theorem bothLines (p : Table E M i j I J G H D) (q : Table E M i j I J G H D')
    (e : Coincide E M I J D D') (w₀ : Here E M w) :
    Has E (compareAt j M I J G H D) w ↔ Has E (compareAt j M I J G H D') w := by
  rw [p.bothWays w₀,q.bothWays w₀]
  exact and_congr ⟨line p q e w₀,line q p (@fun _ _ _ _ _ _ r t a b => (e r t a b).symm) w₀⟩
    ⟨line p.switch q.switch (@fun _ _ _ _ _ _ r t b a => e r t a b) w₀,
      line q.switch p.switch (@fun _ _ _ _ _ _ r t b a => (e r t a b).symm) w₀⟩
end

end

section
variable [Book] [Recipes] [WithTrees]
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X} {i j : Nat}
variable {M : Room X} {F I J a b x y z w : Obj X}
variable {G H : Grid X} {D D' : Mahlo.Place.Matrix X} {R : DomainTests.Deck X}

section
/-! At the next level, ordinary recursion on the left name supplies a valid
interpretation of the top comparison. -/
variable [Deep i] [Deep (i+1)]
variable (h : DomainTests.Sense E i (i+1) F M R)
include h

def canonical (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) : DomainTests.Deck X :=
  fun q => ⟨D q,testPoint i (i+1) (F q) (M.pt q) (M.rel q) (M.stop q) (D q)⟩

omit h in
theorem standard (s : Sense E i (i+1) F M G) :
    DomainTests.Sense E i (i+1) F M (canonical i F M G) := by
  refine ⟨s, fun r => (s.pull r).similarAt,?_⟩
  intro Y L m x y w r x₀ y₀ w₀
  let v := s.pull r
  refine (v.unfoldPair x₀ y₀ w₀).trans (bothLines (v.table x₀ y₀) ?_ ?_ w₀)
  · exact ⟨v.site, v.width, v.lights x₀, v.lights y₀, fun t a b =>
      (v.pull t).similarAt ((v.pull t).sub (x₀.pull t) a) ((v.pull t).sub (y₀.pull t) b)⟩
  · intro Z K n z a b t z₀ a₀ b₀
    exact (v.pull t).matchChildren (x₀.pull t) (y₀.pull t) a₀ b₀ z₀

end

section
/-! The two interpretations agree on all names. Only the elimination height increases
by one, with no change in the number of effective levels. -/
variable [Deep i]

def vary (R : DomainTests.Deck X) (D : Mahlo.Place.Matrix X) : DomainTests.Deck X :=
  fun q => ⟨(R q).marks,D q⟩
variable (h : DomainTests.Sense E i (i+1) F M R)
    (h₁ : DomainTests.Sense E i (i+1) F M (vary R D))
include h h₁

def row (i : Nat) (F : Obj X) (M : Room X) (R : DomainTests.Deck X) (D : Mahlo.Place.Matrix X) (x : Obj X) : Grid X :=
  fun q y => bi (i+1) M (DomainTests.similar i (i+1) F M R x (fun _ => y))
    (DomainTests.similar i (i+1) F M (vary R D) x (fun _ => y)) q
def motive (i : Nat) (F : Obj X) (M : Room X) (R : DomainTests.Deck X) (D : Mahlo.Place.Matrix X) : Grid X :=
  fun q x => gather (Name i F) (row i F M R D (fun _ => x)) q

theorem rowAt (x₀ : TermAt E x (Name i F)) :
    Mahlo.Place.Batch E M (i+1) (i+1) (Name i F) (row i F M R D x) := by
  refine ⟨h.core.namesTy,?_⟩
  intro Y L m y r y₀
  let z := h.pull r
  exact biAt z.core.site (z.similarAt (x₀.pull r) y₀) ((h₁.pull r).similarAt (x₀.pull r) y₀)

theorem motiveAt : Mahlo.Place.Batch E M (i+1) (i+1) (Name i F) (motive i F M R D) :=
  ⟨h.core.namesTy,fun r x₀ =>
    (((rowAt (h.pull r) (h₁.pull r) x₀).valid (h.core.site.pull r)).levelAt (Nat.max_self _))⟩

theorem read (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Has E (Mahlo.Place.right (motive i F M R D) x) w) (y₀ : TermAt E y (Name i F)) :
    Has E (DomainTests.similar i (i+1) F M R x y) w ↔
    Has E (DomainTests.similar i (i+1) F M (vary R D) x y) w :=
  biUse h.core.site (h.similarAt x₀ y₀) (h₁.similarAt x₀ y₀) w₀ ((rowAt h h₁ x₀).apply w₀ p y₀)

theorem build (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Mahlo.VTree.Earlier E i F M x (motive i F M R D)) :
    Has E (Mahlo.Place.right (motive i F M R D) x) w := by
  refine (rowAt h h₁ x₀).bring w₀ ?_
  intro Y L m y r y₀
  let g := h.pull r
  refine biGive g.core.site (g.similarAt (x₀.pull r) y₀)
    ((h₁.pull r).similarAt (x₀.pull r) y₀) (w₀.pull r) ?_
  intro Z K n t e t₀
  let d := r.comp e
  let q := h.pull d
  let a := x₀.pull d
  let b := y₀.pull e
  refine (q.unfoldPair a b t₀).trans ((bothLines (q.table a b)
    ((h₁.pull d).table a b) ?_ t₀).trans ((h₁.pull d).unfoldPair a b t₀).symm)
  intro W N o v x' y' k v₀ x₁ y₁
  let l := d.comp k
  let f := h.pull l
  exact read f (h₁.pull l) (f.core.sub (x₀.pull l) x₁) v₀ (p l v₀ x₁)
    (f.core.sub (b.pull k) y₁)

theorem comparison (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (DomainTests.similar i (i+1) F M R x y) w ↔
    Has E (DomainTests.similar i (i+1) F M (vary R D) x y) w :=
  read h h₁ x₀ w₀ (everyWorld h.core.syntaxTy h.core.site (motiveAt h h₁) x₀ w₀
    (fun r => build (h.pull r) (h₁.pull r))) y₀

end

section
/-! With one further level, equality and membership computed from the signature agree
with the results of a single elimination. -/
variable [Deep i] [Deep (i+1)]
variable (h : DomainTests.Sense E i (i+1) F M R)
include h

theorem same (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (DomainTests.similar i (i+1) F M R x y) w ↔
    Has E (Mahlo.VTree.similar i (i+1) F M (DomainTests.marks R) x y) w :=
  comparison (D:=fun q => (canonical i F M (DomainTests.marks R) q).pair) h
    (standard h.core) x₀ y₀ w₀

theorem inside (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (DomainTests.member i (i+1) F M R x y) w ↔
    Has E (Mahlo.VTree.member i (i+1) F M (DomainTests.marks R) x y) w := by
  constructor
  · intro p
    refine h.byMember x₀ y₀ w₀ (h.core.memberAt x₀ y₀) p ?_
    intro Y L m v b r v₀ _ b₀ d e
    let z := h.pull r
    exact z.core.offer (rev := false) (x₀.pull r) (y₀.pull r) v₀ b₀ d
      ((same z (x₀.pull r) (z.core.sub (y₀.pull r) b₀) v₀).mp e)
  · intro p
    refine h.core.byMember x₀ y₀ w₀ (h.memberAt x₀ y₀) p ?_
    intro Y L m v b r v₀ _ b₀ d e
    let z := h.pull r
    exact z.offer (rev := false) (x₀.pull r) (y₀.pull r) v₀ b₀ d
      ((same z (x₀.pull r) (z.core.sub (y₀.pull r) b₀) v₀).mpr e)

end

end

end Annotated.Layered.StableTest.Width.SameLevel.Recover

end

set_option maxRecDepth 2900
set_option maxHeartbeats 520000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard.Outer.Speech

section
/-! Read names one level up at the same site. A single name with every branch enabled
represents the old domain. -/
open Width.SameLevel (Recover.inside)
open SetLogic (F Pure)
variable {k : Nat} {A : F k} {p : ReflectionStep.Point}
variable (p) [Deep (p.i+1)] [BottomRoom]

abbrev upper : Tower.World := point p.site p.here

def root : (upper p).D :=
  ⟨_,((shiftAt p.view.core (seated p.site).toView (Nat.le_refl _)).occupants
    (alwaysOn p.site)).code⟩

def image (x : p.D) : (upper p).D :=
  ⟨_,(shiftAt p.view.core (seated p.site).toView (Nat.le_refl _)).map x.property⟩

theorem enters (x : p.D) : Tower.inside (upper p) (image p x) (root p) :=
  (shiftAt p.view.core (seated p.site).toView (Nat.le_refl _)).enter
    (alwaysOn p.site) x.property p.here

theorem atoms (x y : p.D) :
    ReflectionStep.inside p x y ↔ Tower.inside (upper p) (image p x) (image p y) := by
  let s := seated p.site
  let j := shiftAt p.view.core s.toView (Nat.le_refl _)
  exact (Width.SameLevel.Recover.inside p.view x.property y.property p.here).trans
    (Guard.directEq p.site (j.membership s x.property y.property) (.refl _) p.here)

theorem closed (x y : (upper p).D) (l : Tower.inside (upper p) x (root p))
    (h : Tower.inside (upper p) y x) :
    Tower.inside (upper p) y (root p) :=
  (shiftAt p.view.core (seated p.site).toView (Nat.le_refl _)).transitive
    (alwaysOn p.site) x.property y.property p.here l h

end

section
open SetLogic (F Pure)
open Annotated.Layered.Mahlo.VTree.Tower
open Rise (Equal Extends Packed Part ClosedUnder)

section
/-! The domain of all old names occurs as a transitive member in the ordinary tower of
names. -/
variable {w v : World} {k : Nat} {x y z : w.D}

theorem extent (w : World) (x y : w.D) :
    related w x y ↔ Equal localDiagram (w:=w) x y := by
  rw [Tower.extent Tower.flat w x y]
  exact ⟨fun h => ⟨fun _ a z => (h a z).mp,fun _ a z => (h a z).mpr⟩,
    fun h {_} a z => ⟨h.1 a z,h.2 a z⟩⟩

theorem extended (w : World) : Extends localDiagram w := by
  intro v _ x y z e h
  exact (resize ((extent v x y).mpr e) (relatedRefl z)).mp h

open IIR.Beth.Frame

def allOld {A : Frame} {d : Diagram A} {p : A.World} {z : A.D p}
    (s : ClosedUnder d z) : Packed d z where
  old := fun {_} f x => d.Has x (A.send f z)
  lands := fun {_} _ _ h => h
  exhaust := by
    intro v f x h j
    refine j A.stay x ?_ ?_
    · rw [A.path,A.here]
      exact h
    · rw [A.here]
      exact (Equal.refl d x).1
  children := by
    intro v f x y e h j
    refine j A.stay y ?_ ?_
    · rw [A.path,A.here]
      exact (s f x e).here h
    · rw [A.here]
      exact Equal.refl _ _

variable (p : ReflectionStep.Point) [Deep (p.i+1)] [BottomRoom]
theorem inheritance : ClosedUnder localDiagram (w:=upper p) (root p) := by
  intro v f x h u g y l
  have j : inside u (send g x) (send (.comp f g) (root p)) := persist g h
  revert j
  refine single (.comp f g) (fun v d =>
    ∀ (x y : v.D), inside v y x → inside v x (d (root p)) → inside v y (d (root p))) ?_ _ _ l
  intro Y L m t r u _ x y b a
  letI : Deep ((p.after r u).i+1) := (inferInstance : Deep (p.i+1))
  exact closed (p.after r u) x y a b

end

section
variable {w v u : World} {k : Nat} {x y z : w.D}

section
/-! Transfer the old names into the ordinary world Tower.flat for relativization. -/
abbrev observed (w : World) (ρ : w.args k) (C : SetLogic.F k) := localDiagram.Holds (w:=w) ρ C

open SetLogic (F cons ren neg up restrict ball bex Pure Matrix)
open StableTest.Rise (Equal Same Local Passage)
variable {p : Scene} {j : p.D → w.D} {n : Nat} {r : Fin k → Fin n} {d : Fin n}

abbrev shifted (p : Scene) (o : p.space.World) : Scene :=
  ⟨p.space,p.graph,o⟩

abbrev Route := ∀ (p : Scene) (w : World), w.D → (p.D → w.D) → Prop

structure Link (B : Route) : Prop where
  stops : ∀ {p w z j}, B p w z j → (p.last ↔ w.endAt)
  atom : ∀ {p w z j}, B p w z j → ∀ a b, p.graph.Has a b ↔ inside w (j a) (j b)
  hits : ∀ {p w z j}, B p w z j → ∀ a, inside w (j a) z
  next : ∀ {p w z j}, B p w z j → ∀ {o} (e : p.space.Map p.pos o),
    ∃ (v : World) (f : Step Tower.flat w v) (l : p.space.D o → v.D),
        B (shifted p o) v (send f z) l ∧ ∀ a, l (p.space.send e a) = send f (j a)
  prev : ∀ {p w z j}, B p w z j → ∀ {v} (f : Step Tower.flat w v),
    ∃ (o : p.space.World) (e : p.space.Map p.pos o) (l : p.space.D o → v.D),
        B (shifted p o) v (send f z) l ∧ ∀ a, l (p.space.send e a) = send f (j a)
  cover : ∀ {p w z j}, B p w z j → ∀ x, inside w x z →
    (∀ {o} (e : p.space.Map p.pos o) {v} (f : Step Tower.flat w v) (l : p.space.D o → v.D),
      B (shifted p o) v (send f z) l → (∀ a, l (p.space.send e a) = send f (j a)) →
      ∀ a, related v (send f x) (l a) → v.endAt) → w.endAt

structure Mirrors (B : Route) (d : Fin n) (r : Fin k → Fin n) (A : F k) (C : F n) : Prop where
  atSite : ∀ {p w z j}, B p w z j → ∀ (ρ : p.env k) (σ : w.args n),
    σ d = z → (∀ i, σ (r i) = j (ρ i)) → (p.sees ρ A ↔ observed w σ C)

variable {B : Route} {A A' : F k} {C C' : F n}

theorem Mirrors.atom (b : Link B) (i l : Fin k) :
    Mirrors B d r (.mem i l) (.mem (r i) (r l)) := by
  constructor
  intro p w z j h ρ σ _ c
  change _ ↔ inside w (σ (r i)) (σ (r l))
  rw [Scene.sees,Diagram.lookup,c i,c l]
  exact b.atom h _ _

theorem Mirrors.deny (b : Link B) (t : Mirrors B d r A C) :
    Mirrors B d r (neg A) (neg C) := by
  constructor
  intro p w z j h ρ σ t₀ c
  unfold Scene.sees observed Diagram.Holds
  rw [Diagram.opposite,Diagram.opposite]
  constructor
  · intro m v f l
    obtain ⟨o,e,g,k,u⟩ := b.prev h f
    exact (b.stops k).mp (m e ((t.atSite k (p.space.move e ρ) (move f σ)
      (congrArg (send f) t₀) (fun i => (congrArg (send f) (c i)).trans (u _).symm)).mpr l))
  · intro m o e l
    obtain ⟨v,f,g,k,u⟩ := b.next h e
    exact (b.stops k).mpr (m f ((t.atSite k (p.space.move e ρ) (move f σ)
      (congrArg (send f) t₀) (fun i => (congrArg (send f) (c i)).trans (u _).symm)).mp l))

theorem Mirrors.both (a : Mirrors B d r A C) (b : Mirrors B d r A' C') :
    Mirrors B d r (.and A A') (.and C C') :=
  ⟨fun h ρ σ t c => and_congr (a.atSite h ρ σ t c) (b.atSite h ρ σ t c)⟩

theorem Mirrors.either (b : Link B) (a : Mirrors B d r A C) (c : Mirrors B d r A' C') :
    Mirrors B d r (.or A A') (.or C C') := by
  simpa only [SetLogic.neg,SetLogic.neg_neg] using Mirrors.deny b
    ((Mirrors.deny b a).both (Mirrors.deny b c))

end

section
open SetLogic (F cons ren neg up restrict ball bex Pure Matrix)
open StableTest.Rise (Equal Same Local Passage)
variable {p : Scene} {j : p.D → w.D} {n : Nat} {r : Fin k → Fin n} {d : Fin n}

section
/-! Transport the parameters of the old world into Tower.flat for relativization. -/
variable {B : Route} {A : F (k+1)} {C : F (n+1)}

theorem Mirrors.body (h : Mirrors B d.succ (up r) A C)
    (a : B p w z j) (ρ : p.env k) (σ : w.args n)
    (t : σ d = z) (b : ∀ i, σ (r i) = j (ρ i)) (x : p.D) :
    p.sees (cons x ρ) A ↔ observed w (cons (j x) σ) C := by
  apply h.atSite a _ _ t
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact b i

theorem exchangeHead (g : Pure C) {σ : w.args n} (h : related w x y) :
    observed w (cons x σ) C ↔ observed w (cons y σ) C := by
  refine StableTest.Rise.Same.invariant (extended w) ?_ g
  intro i
  cases i using Fin.cases with
  | zero => exact (extent w x y).mp h
  | succ i => exact Equal.refl _ _

theorem Mirrors.every (b : Link B) (c : Pure C) (h : Mirrors B d.succ (up r) A C) :
    Mirrors B d r (.all A) (ball d C) := by
  constructor
  intro p w z j a ρ σ t q
  subst z
  refine Iff.trans ?_ (StableTest.Rise.allIn localDiagram (w:=w) σ d C).symm
  constructor
  · intro g v f x m
    apply (localDiagram.val C).stable
    intro u e stop
    obtain ⟨o,l,J,s,E⟩ := b.prev a (.comp f e)
    refine b.cover s (send e x) (persist e m) ?_
    intro o' l' t f' j' s' E' y d'
    let σ' := move (.comp (.comp f e) f') σ
    let ρ' := p.space.move l' (p.space.move l ρ)
    have u' : ∀ i, σ' (r i) = j' (ρ' i) := by
      intro i
      exact (congrArg (send f') ((congrArg (send (.comp f e)) (q i)).trans (E _).symm)).trans (E' _).symm
    have t' : observed t (cons (j' y) σ') C := by
      apply (h.body s' ρ' σ' rfl u' y).mp
      have l₀ := g (p.space.comp l l') y
      rw [Frame.past] at l₀
      exact l₀
    apply stop f'
    rw [Frame.insert,Frame.insert (M:=Tower.frame Tower.flat) (w:=u) (v:=t) f']
    exact (exchangeHead c d').mpr t'
  · intro g o l x
    obtain ⟨v,f,J,s,E⟩ := b.next a l
    exact (h.body s (p.space.move l ρ) (move f σ) rfl
      (fun i => (congrArg (send f) (q i)).trans (E _).symm) x).mpr
      (g f (J x) (b.hits s x))

theorem Mirrors.some (b : Link B) (c : Pure C) (h : Mirrors B d.succ (up r) A C) :
    Mirrors B d r (.ex A) (bex d C) := by
  simpa only [SetLogic.ball,SetLogic.bex,SetLogic.neg,SetLogic.neg_neg] using
    Mirrors.deny b (Mirrors.every b c.dual (Mirrors.deny b h))

end

section
/-! Relativize formulas to the old domain in the ordinary world Tower.flat. -/
variable {B : Route} {A : F k}

theorem Link.pure (b : Link B) (g : Pure A) (d : Fin n) (r : Fin k → Fin n) :
    Mirrors B d r A (restrict d (ren r A)) := by
  induction g generalizing n with
  | pos => exact Mirrors.atom b _ _
  | @negative m i j => exact Mirrors.deny b (Mirrors.atom (r:=r) (d:=d) b i j)
  | both _ _ h k => exact (h d r).both (k d r)
  | join _ _ h k => exact Mirrors.either b (h d r) (k d r)
  | each p h =>
    exact Mirrors.every b ((p.rename (up r)).within d.succ).pure (h d.succ (up r))
  | some p h =>
    exact Mirrors.some b ((p.rename (up r)).within d.succ).pure (h d.succ (up r))

theorem Link.relative (b : Link B) (h : B p w z j) (g : Pure A) (ρ : p.env k) :
    p.sees ρ A ↔ StableTest.Rise.Local localDiagram (w:=w) z (j ∘ ρ) A :=
  (b.pure g 0 Fin.succ).atSite h ρ (cons z (j ∘ ρ)) rfl (fun _ => rfl)

theorem Link.sentence (b : Link B) (h : B p w z j) {C : F 0} (g : Pure C) :
    Present p.graph p.pos C ↔ StableTest.Rise.Local localDiagram (w:=w) z Fin.elim0 C :=
  (b.pure g 0 Fin.succ).atSite h Fin.elim0 (cons z Fin.elim0) rfl (fun i => Fin.elim0 i)

end

end

section
/-! Place the whole old domain at the same site. A representative for each later query
can be chosen at the site of that query. -/
variable [BottomRoom]

inductive Travel : Route where
  | via (p : ReflectionStep.Point) [Deep (p.i+1)] :
    Travel (ReflectionStep.scene p) (upper p) (root p) (image p)

theorem journey : Link Travel where
  stops := by intro p w z j h; cases h; exact Iff.rfl
  atom := by intro p w z j h; cases h with | via a => exact atoms a
  hits := by intro p w z j h; cases h with | via a => exact enters a
  next := by
    intro p w z j h o g
    cases h with
    | via p =>
      refine ReflectionStep.single g (fun o d => ∃ (v : World) (f : Step Tower.flat (upper p) v)
        (l : o.D → v.D), Travel (ReflectionStep.scene o) v (send f (root p)) l ∧
          ∀ x, l (d x) = send f (image p x)) ?_
      intro Y L m t r u e
      letI : Deep ((p.after r u).i+1) := (inferInstance : Deep (p.i+1))
      exact ⟨_,.along (upper p) r u e,_,.via (p.after r u),fun _ => rfl⟩
  prev := by
    intro p w z j h v f
    cases h with
    | via p =>
      refine single f (fun v d => ∃ (o : ReflectionStep.Point) (g : ReflectionStep.Step p o)
        (l : o.D → v.D), Travel (ReflectionStep.scene o) v (d (root p)) l ∧
          ∀ x, l (ReflectionStep.send g x) = d (image p x)) ?_
      intro Y L m t r u e
      letI : Deep ((p.after r u).i+1) := (inferInstance : Deep (p.i+1))
      exact ⟨_,.along p r u e,_,.via (p.after r u),fun _ => rfl⟩
  cover := by
    intro p w z j h x t k
    cases h with
    | via p =>
      let a := shiftAt p.view.core (seated p.site).toView (Nat.le_refl _)
      refine a.caseAt (alwaysOn p.site) x.property p.here p.site.stopped t ?_
      intro Y L m v y r u e y₀ α
      letI : Deep ((p.after r u).i+1) := (inferInstance : Deep (p.i+1))
      exact k (ReflectionStep.Step.along p r u e) (.along (upper p) r u e)
        _ (.via (p.after r u)) (fun _ => rfl) ⟨y,y₀⟩ α

end

end

end

end Annotated.Layered.StableTest.HeightTransfer
