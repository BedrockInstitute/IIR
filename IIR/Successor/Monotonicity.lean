module

public import IIR.Successor.Admissibility

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

section
open SetLogic (F cons ren neg up restrict ball bex Pure Matrix)
open StableTest.Rise (Equal Same Local Passage)
variable {p : Scene} {j : p.D → w.D} {n : Nat} {r : Fin k → Fin n} {d : Fin n}

section
/-! Relating old scenes and their packed names in a common room. The
pointed relation must account for every future in both directions. -/
abbrev shifted (p : Scene) (o : p.space.World) : Scene :=
  ⟨p.space,p.graph,o⟩

abbrev Route := ∀ (p : Scene) (w : Point), w.D → (p.D → w.D) → Prop

structure Link (B : Route) : Prop where
  stops : ∀ {p w z j}, B p w z j → (p.last ↔ w.endAt)
  atom : ∀ {p w z j}, B p w z j → ∀ a b, p.graph.Has a b ↔ inside w (j a) (j b)
  hits : ∀ {p w z j}, B p w z j → ∀ a, inside w (j a) z
  next : ∀ {p w z j}, B p w z j → ∀ {o} (e : p.space.Map p.pos o),
    ∃ (v : Point) (f : Step w v) (l : p.space.D o → v.D),
        B (shifted p o) v (send f z) l ∧ ∀ a, l (p.space.send e a) = send f (j a)
  prev : ∀ {p w z j}, B p w z j → ∀ {v} (f : Step w v),
    ∃ (o : p.space.World) (e : p.space.Map p.pos o) (l : p.space.D o → v.D),
        B (shifted p o) v (send f z) l ∧ ∀ a, l (p.space.send e a) = send f (j a)
  cover : ∀ {p w z j}, B p w z j → ∀ x, inside w x z →
    (∀ {o} (e : p.space.Map p.pos o) {v} (f : Step w v) (l : p.space.D o → v.D),
      B (shifted p o) v (send f z) l → (∀ a, l (p.space.send e a) = send f (j a)) →
      ∀ a, related v (send f x) (l a) → v.endAt) → w.endAt

structure Mirrors (B : Route) (d : Fin n) (r : Fin k → Fin n) (A : F k) (C : F n) : Prop where
  atSite : ∀ {p w z j}, B p w z j → ∀ (ρ : p.env k) (σ : w.args n),
    σ d = z → (∀ i, σ (r i) = j (ρ i)) → (p.sees ρ A ↔ At w σ C)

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
  unfold Scene.sees At Diagram.Holds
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
/-! Under a universal challenge, the image of an old name can be
selected only after a real visit, with equality at that later point. -/
variable {B : Route} {A : F (k+1)} {C : F (n+1)}

theorem Mirrors.body (h : Mirrors B d.succ (up r) A C)
    (a : B p w z j) (ρ : p.env k) (σ : w.args n)
    (t : σ d = z) (b : ∀ i, σ (r i) = j (ρ i)) (x : p.D) :
    p.sees (cons x ρ) A ↔ At w (cons (j x) σ) C := by
  apply h.atSite a _ _ t
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact b i

theorem exchangeHead (g : Pure C) {σ : w.args n} (h : related w x y) :
    At w (cons x σ) C ↔ At w (cons y σ) C := by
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
    have t' : At t (cons (j' y) σ') C := by
      apply (h.body s' ρ' σ' rfl u' y).mp
      have l₀ := g (p.space.comp l l') y
      rw [Frame.past] at l₀
      exact l₀
    apply stop f'
    rw [Frame.insert,Frame.insert (M:=frame) (w:=u) (v:=t) f']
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
/-! Relativisation at arbitrary columns; the packed domain is not
required to be one of its own entries. -/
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
open Annotated.Layered.Mahlo.VTree

section
open Annotated.Layered.Mahlo.VTree.DomainTests (marks)
namespace Ahead

/-- A change of syntax with the same room and the same condition. -/
structure Letter (v : ReflectionStep.Point) where
  T : Obj v.X
  s : Ops v.X
  D : Grid v.X
  f : Obj v.X
  view : Logic v.base v.i (Initial.carrier v.i v.F) T s v.room D
  typed : TermAt v.base f (Mahlo.line v.F T)
  quote : Quoted v.base v.room v.F T f (marks v.deck) D

namespace Letter
variable {p : ReflectionStep.Point} (a : Letter p)

def pull {Y : Type} {L : Base Y} {m : Y → p.X} {t : Obj Y}
    (r : Arrow L p.base m) (u : Here L (p.room.to m) t) : Letter (p.after r u) where
  T := a.T ∘ m
  s := a.s.to m
  D := a.D ∘ m
  f := a.f ∘ m
  view := a.view.pull r
  typed := a.typed.pull r
  quote := by intro Z K n v g e; exact a.quote (r.comp e)

abbrev C := Initial.carrier p.i p.F
abbrev encode := Initial.liftAll p.i p.F a.T p.seed.val a.f
abbrev top := Initial.collect p.i p.F a.T p.seed.val a.f a.s.light

theorem total : HoldsOver p.base p.i p.names (C (p:=p)) a.T a.s.light a.encode a.top :=
  Initial.full p.view.core.syntaxTy p.seed.property a.view.syntaxAt.syntaxTy
    a.typed a.view.syntaxAt.light

def target : Point :=
  ⟨p.X,p.base,p.i,p.bound,C (p:=p),a.T,a.s,p.room,a.D,a.view,p.term,p.here,
    ⟨a.top,(a.total (.refl _)).name⟩⟩

abbrev root : a.target.D := a.target.seed

theorem holds : Collects a.target a.root p.names a.encode := a.total

def image (x : p.D) : a.target.D := Collects.put a.holds x.property

theorem member (x y : p.D) :
    (ReflectionStep.scene p).graph.Has x y ↔ inside a.target (a.image x) (a.image y) :=
  (Initial.transfer p.view a.view p.seed.property a.typed a.quote
    x.property y.property p.here).2

end Letter

end Ahead

end

namespace Ahead

inductive Enter : Route where
  | via {p : ReflectionStep.Point} (a : Letter p) : Enter (ReflectionStep.scene p) a.target a.root a.image

theorem travel : Link Enter where
  stops := by intro p w z j h; cases h; exact Iff.rfl
  atom := by intro p w z j h; cases h with | via a => exact a.member
  hits := by
    intro p w z j h x
    cases h with
    | via a => exact Collects.registeredAt a.holds x.property
  next := by
    intro p w z j h o g
    cases h with
    | @via p a =>
      refine ReflectionStep.single g (fun o d => ∃ (v : Point) (f : Step a.target v)
        (l : o.D → v.D), Enter (ReflectionStep.scene o) v (send f a.root) l ∧
          ∀ x, l (d x) = send f (a.image x)) ?_
      intro Y L m t r u e
      exact ⟨_,.along a.target r u e,_,.via (a.pull r u),fun _ => rfl⟩
  prev := by
    intro p w z j h v f
    cases h with
    | @via p a =>
      refine single f (fun v d => ∃ (o : ReflectionStep.Point) (g : ReflectionStep.Step p o)
        (l : o.D → v.D), Enter (ReflectionStep.scene o) v (d a.root) l ∧
          ∀ x, l (ReflectionStep.send g x) = d (a.image x)) ?_
      intro Y L m t r u e
      exact ⟨_,.along p r u e,_,.via (a.pull r u),fun _ => rfl⟩
  cover := by
    intro p w z j h x t k
    cases h with
    | @via p a =>
      refine visit t ?_
      intro Y L m v y r u e y₀ _ α
      obtain ⟨b,b₀,β⟩ := ((a.total r).exactAt y₀).2
      refine k (ReflectionStep.Step.along p r u e) (.along a.target r u e)
        _ (.via (a.pull r u)) (fun _ => rfl) ⟨b,b₀⟩ ?_
      exact ((vaultAt (a.view.pull r)).change u (x.property.pull r).same β).mp α

end Ahead

end

namespace Renew

section
/-- A change of syntax with the same room and the same condition. -/
structure Letter (v : Point) where
  branch : {c : Obj v.X // TermAt v.base c (Bin v.C)}
  T : Obj v.X
  s : Ops v.X
  D : Grid v.X
  f : Obj v.X
  view : Logic v.base v.i (Next.carrier v.i v.C v.T) T s v.room D
  typed : TermAt v.base f (Mahlo.line v.T T)
  quote : Quoted v.base v.room v.T T f v.deck D

namespace Letter
variable {p : Point} (a : Letter p)

def pull {Y : Type} {L : Base Y} {m : Y → p.X} {t : Obj Y}
    (r : Arrow L p.base m) (u : Here L (p.room.to m) t) : Letter (p.after r u) where
  branch := ⟨_,a.branch.property.pull r⟩
  T := a.T ∘ m
  s := a.s.to m
  D := a.D ∘ m
  f := a.f ∘ m
  view := a.view.pull r
  typed := a.typed.pull r
  quote := by intro Z K n v g e; exact a.quote (r.comp e)

abbrev C := Next.carrier p.i p.C p.T
abbrev encode := Next.liftAll p.i p.C p.T a.T p.seed.val a.f
abbrev top := Next.collect p.i p.C p.T a.T p.seed.val a.f a.s.light

theorem total : HoldsOver p.base p.i p.names (C (p:=p)) a.T a.s.light a.encode a.top :=
  Next.full p.view.syntaxAt.content p.view.syntaxAt.syntaxTy a.view.syntaxAt.syntaxTy
    a.typed p.seed.property a.branch.property a.view.syntaxAt.light

def target : Point :=
  ⟨p.X,p.base,p.i,p.bound,C (p:=p),a.T,a.s,p.room,a.D,a.view,p.term,p.here,
    ⟨a.top,(a.total (.refl _)).name⟩⟩

abbrev root : a.target.D := a.target.seed

theorem holds : Collects a.target a.root p.names a.encode := a.total

def image (x : p.D) : a.target.D := Collects.put a.holds x.property

theorem member (x y : p.D) :
    (scene p).graph.Has x y ↔ inside a.target (a.image x) (a.image y) :=
  (Next.transfer p.view a.view p.seed.property a.typed a.quote
    x.property y.property p.here).2

end Letter

end

section
inductive Enter : Route where
  | via {p : Point} (a : Letter p) : Enter (scene p) a.target a.root a.image

theorem travel : Link Enter where
  stops := by intro p w z j h; cases h; exact Iff.rfl
  atom := by intro p w z j h; cases h with | via a => exact a.member
  hits := by
    intro p w z j h x
    cases h with
    | via a => exact Collects.registeredAt a.holds x.property
  next := by
    intro p w z j h o g
    cases h with
    | @via p a =>
      refine single g (fun o d => ∃ (v : Point) (f : Step a.target v)
        (l : o.D → v.D), Enter (scene o) v (send f a.root) l ∧
          ∀ x, l (d x) = send f (a.image x)) ?_
      intro Y L m t r u e
      exact ⟨_,.along a.target r u e,_,.via (a.pull r u),fun _ => rfl⟩
  prev := by
    intro p w z j h v f
    cases h with
    | @via p a =>
      refine single f (fun v d => ∃ (o : Point) (g : Step p o)
        (l : o.D → v.D), Enter (scene o) v (d a.root) l ∧
          ∀ x, l (send g x) = d (a.image x)) ?_
      intro Y L m t r u e
      exact ⟨_,.along p r u e,_,.via (a.pull r u),fun _ => rfl⟩
  cover := by
    intro p w z j h x t k
    cases h with
    | @via p a =>
      refine visit t ?_
      intro Y L m v y r u e y₀ _ α
      obtain ⟨b,b₀,β⟩ := ((a.total r).exactAt y₀).2
      refine k (Step.along p r u e) (.along a.target r u e)
        _ (.via (a.pull r u)) (fun _ => rfl) ⟨b,b₀⟩ ?_
      exact ((vaultAt (a.view.pull r)).change u (x.property.pull r).same β).mp α

end

end Renew

section
/-! A passage in one room. This stage does not yet replace the room
of the source or activate the subsequent roster. -/
open SetLogic (F cons ren neg up restrict ball bex Pure Matrix)
open StableTest.Rise (Equal Same Local Passage)
variable {p : Scene} {j : p.D → w.D} {n : Nat} {r : Fin k → Fin n} {d : Fin n}
open Annotated.Layered.Mahlo.VTree

abbrev PureRows (L : List (F 0)) := ∀ C ∈ L, Pure C
omit [Book] [Recipes] [WithTrees] [WithComputation] in
theorem PureRows.withInfinity {L : List (F 0)} (a : PureRows L) :
    PureRows (SetLogic.infAx :: L) := by
  intro C h
  cases h with
  | head => exact SetLogic.KP.inf.pure
  | tail _ h => exact a _ h

variable {L : List (F 0)} {A : F k}

def Link.parcel {B : Route} (b : Link B) (h : B p w z j)
    (a : StableTest.Rise.Packed localDiagram (w:=w) z)
    (o : ∀ x, a.old frame.stay (j x))
    (l : PureRows L) (g : Pure A) (ρ : p.env k) :
    StableTest.Rise.Passage p (scene w) L A ρ where
  z := z
  ext := extended w
  packed := a
  image := j ∘ ρ
  old := fun i => o (ρ i)
  table := fun _ e => (b.sentence h (PureRows.withInfinity l _ e)).mp
  ask := (b.relative h g ρ).mp

def Ahead.Letter.parcel {p : ReflectionStep.Point} (a : Ahead.Letter p)
    (l : PureRows L) (g : Pure A) (ρ : p.args k) :
    StableTest.Rise.Passage (ReflectionStep.scene p) (scene a.target) L A ρ :=
  Ahead.travel.parcel (.via a) (Collects.containsAll a.holds).support
    (fun x => Collects.recorded a.holds x.property) l g ρ

def Renew.Letter.parcel {p : Point} (a : Renew.Letter p)
    (l : PureRows L) (g : Pure A) (ρ : p.args k) :
    StableTest.Rise.Passage (scene p) (scene a.target) L A ρ :=
  Renew.travel.parcel (.via a) (Collects.containsAll a.holds).support
    (fun x => Collects.recorded a.holds x.property) l g ρ

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

set_option maxRecDepth 2600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}
open StableTest.Rise (Current Jobs Passage Local)
open Annotated.Layered.Mahlo.VTree
open SetLogic (F Pure)
variable {A : F k} {L : List (F 0)} {p : Scene}

section
/-! Change domains using only the parameters of the current question. -/
def due (p : Scene) (L : List (F 0)) {k : Nat} (A : F k) (e : p.env k)
    (J : StableTest.Sheet SetLogic.KP) : Prop :=
  ∀ q, Full q → StableTest.Rise.Passage p q L A e → Jobs q J → q.last

variable {q : Scene} {e : p.env k} {a₁ : q.env k} {J : StableTest.Sheet SetLogic.KP}

theorem settle (m : Moving) (d : Ready w) (r : Charged w.i) {X f : Obj w.X}
    (t : Collects w z X f) (g : q.D → {x : Obj w.X // TermAt w.base x X})
    (l : PureRows L) (a : Pure A)
    (b : StableTest.Rise.Passage q (scene w) L A a₁) (u : b.z = z)
    (h : ∀ j, b.image j = Collects.put t (g (a₁ j)).property)
    (t₀ : StableTest.Rise.Current q L) (y : q.sees a₁ A)
    (s : due p L A e J) :
    w.endAt := by
  let j := sendPacket m d t g (PureRows.withInfinity l) a b u h
  let n : StableTest.Rise.Passage p (scene (online w d)) L A e :=
    ⟨j.z,j.ext,j.packed,j.image,j.old,fun C i _ => j.table C i (t₀ C i),fun _ => j.ask y⟩
  exact (onlineStops d).mp (s _ (onlineFull d r) n (onlineJobs d J))

end

section
/-! Use the same coordinates to connect the translation of either kind of old domain
to the field of lists. -/
variable {e : p.env k} {J : StableTest.Sheet SetLogic.KP}

theorem Ahead.Letter.obtainAt {v : ReflectionStep.Point} (m : Moving) (a : Ahead.Letter v)
    (r : Charged v.i) (l : PureRows L) (b : Pure A)
    (c : StableTest.Rise.Current (ReflectionStep.scene v) L) (x : v.args k)
    (y : (ReflectionStep.scene v).sees x A) (s : due p L A e J) :
    v.endAt := by
  have d : Ready a.target := Roster.Equipped.first v.view.core.syntaxTy
    v.seed.property a.view.syntaxAt.syntaxTy a.typed a.view.syntaxAt.light
  exact settle (w:=a.target) m d r a.holds id l b (a.parcel l b x) rfl (fun _ => rfl) c y s

theorem Renew.Letter.obtainAt (m : Moving) (a : Renew.Letter v) (t : Ready v)
    (r : Charged v.i) (l : PureRows L) (b : Pure A)
    (c : StableTest.Rise.Current (scene v) L) (x : v.args k)
    (y : (scene v).sees x A) (s : due p L A e J) :
    v.endAt := by
  have d : Ready a.target := Roster.Equipped.after v.view.syntaxAt.content v.view.syntaxAt.syntaxTy
    a.view.syntaxAt.syntaxTy a.typed v.seed.property t.parts a.view.syntaxAt.light
  exact settle (w:=a.target) m d r a.holds id l b (a.parcel l b x) rfl (fun _ => rfl) c y s

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain
