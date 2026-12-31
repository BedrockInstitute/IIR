module

public import IIR.LeastHeight.Preservation

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 4000
set_option maxHeartbeats 760000
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.StableTest (Class Scene)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place

section
/-! An inverse image specified up to judgemental equality still works for old
parameters and supplies a hit for each actual child. -/
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}
variable {A f b : Obj w.X}

def ContainsAll.support (h : ContainsAll w z) : Packed localDiagram (w:=w) z where
  old := fun {v} j x => ∃ y, Listed v (send j z) y ∧ related v y x
  lands := by
    intro v j x p
    obtain ⟨y,t,s⟩ := p
    exact (resize s (relatedRefl (send j z))).mp ((h.later j).insideName t)
  exhaust := by
    intro v j x i q
    refine h.packed.exhaust j x i ?_
    intro u g x' t s
    exact q g x' ⟨x',t,relatedRefl x'⟩ s
  children := by
    intro v j x y p m q
    obtain ⟨x',t,s⟩ := p
    have m' : inside v y x' := (resize (relatedRefl y) s).mpr m
    refine h.packed.children j x' y t m' ?_
    intro u g y' c r
    exact q g y' ⟨y',c,relatedRefl y'⟩ r

/-- A concrete old domain and its inclusion in the new room. -/
def Collects (w : Point) (z : w.D) (A f : Obj w.X) : Prop :=
  HoldsOver w.base w.i A w.C w.T w.s.light f z.val

namespace Collects
variable (h : Collects w z A f)
include h

def put (t : TermAt w.base b A) : w.D :=
  let q := h (GeneralIIR.Tight.Section.Arrow.refl _)
  ⟨_,use q.ground (treeAt q.base q.color) q.rise t⟩

omit [WithTrees]
  [WithComputation] in
theorem containsAll : ContainsAll w z := ⟨A,f,h⟩

theorem recorded (t : TermAt w.base b A) :
    h.containsAll.support.old frame.stay (h.put t) := by
  let q := h (GeneralIIR.Tight.Section.Arrow.refl _)
  obtain ⟨a,a₀,u⟩ := q.admits t
  let y := realChild w z a₀
  refine ⟨y,⟨a,a₀,rfl⟩,?_⟩
  exact ((vaultAt w.view).change w.here y.property.same u).mp (relatedRefl y)

theorem registeredAt (t : TermAt w.base b A) :
    inside w (h.put t) z :=
  h.containsAll.support.lands frame.stay _ (h.recorded t)

end Collects

end

section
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
    StableTest.Present p.graph p.pos C ↔ StableTest.Rise.Local localDiagram (w:=w) z Fin.elim0 C :=
  (b.pure g 0 Fin.succ).atSite h Fin.elim0 (cons z Fin.elim0) rfl (fun i => Fin.elim0 i)

end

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

def Renew.Letter.parcel {p : Point} (a : Renew.Letter p)
    (l : PureRows L) (g : Pure A) (ρ : p.args k) :
    StableTest.Rise.Passage (scene p) (scene a.target) L A ρ :=
  Renew.travel.parcel (.via a) (Collects.containsAll a.holds).support
    (fun x => Collects.recorded a.holds x.property) l g ρ

end

end

section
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
/-! Use the same table to package an original name at the old and new sites, keeping
all actual coordinates. -/
def sendPacket (m : Moving) (d : Ready w) {e : p.env k} {X f : Obj w.X}
    (t : Collects w z X f) (g : p.D → {x : Obj w.X // TermAt w.base x X})
    (l : ∀ C ∈ SetLogic.infAx :: L, Pure C) (a : Pure A)
    (b : StableTest.Rise.Passage p (scene w) L A e) (u : b.z = z)
    (h : ∀ j, b.image j = Collects.put t (g (e j)).property) :
    StableTest.Rise.Passage p (scene (online w d)) L A e where
  z := z
  ext := extended _
  packed := (Collects.containsAll (w:=online w d) (z:=z) (A:=X) (f:=f) t).support
  image := b.image
  old := by
    intro j
    rw [h j]
    exact Collects.recorded (w:=online w d) (z:=z) (A:=X) (f:=f) t (g (e j)).property
  table := by
    intro C i r
    subst z
    exact m w d (l C i) b.z Fin.elim0 (b.table C i r)
  ask := by
    intro r
    subst z
    exact m w d a b.z b.image (b.ask r)

end

section
/-! Every continuation within the level preserves the original height, whether or not
the level is effective. -/
variable {i : Nat}

def owe (i : Nat) (p : Scene) (L : List (F 0)) {k : Nat} (A : F k) (e : p.env k)
    (J : StableTest.Sheet SetLogic.KP) : Prop :=
  ∀ q, Station i q → StableTest.Rise.Passage p q L A e → Jobs q J → q.last

variable {q : Scene} {e : p.env k} {a₁ : q.env k} {J : StableTest.Sheet SetLogic.KP}

theorem discharge (m : Moving) (d : Ready w) (r : w.i = i) {X f : Obj w.X}
    (t : Collects w z X f) (g : q.D → {x : Obj w.X // TermAt w.base x X})
    (l : PureRows L) (a : Pure A)
    (b : StableTest.Rise.Passage q (scene w) L A a₁) (u : b.z = z)
    (h : ∀ j, b.image j = Collects.put t (g (a₁ j)).property)
    (t₀ : StableTest.Rise.Current q L) (y : q.sees a₁ A)
    (s : owe i p L A e J) :
    w.endAt := by
  let j := sendPacket m d t g (PureRows.withInfinity l) a b u h
  let n : StableTest.Rise.Passage p (scene (online w d)) L A e :=
    ⟨j.z,j.ext,j.packed,j.image,j.old,fun C i _ => j.table C i (t₀ C i),fun _ => j.ask y⟩
  exact (onlineStops d).mp (s _ ⟨online w d,r,d,rfl⟩ n (onlineJobs d J))

theorem Renew.Letter.atHeight (m : Moving) (a : Renew.Letter v) (t : Ready v)
    (r : v.i = i) (l : PureRows L) (b : Pure A)
    (c : StableTest.Rise.Current (scene v) L) (x : v.args k)
    (y : (scene v).sees x A) (s : owe i p L A e J) :
    v.endAt := by
  have d : Ready a.target := Roster.Equipped.again v.view.syntaxAt.content v.view.syntaxAt.syntaxTy
    a.view.syntaxAt.syntaxTy v.seed.property t.parts
  exact discharge (w:=a.target) m d r a.holds id l b (a.parcel l b x) rfl (fun _ => rfl) c y s

end

end

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

end

set_option maxHeartbeats 760000
set_option maxRecDepth 4000
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.StableTest (Class Scene)
open Annotated.Layered.Ground.Width.SameLevel.Citation
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
open SetLogic (F Pure cons)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {k : Nat} {w v : Point}

def incidence (w : Point) : Mahlo.Place.Matrix w.X :=
  fun q a b => w.deck q (member w.i w.C w.T w.s (fun _ => a) (fun _ => b) q)

def inspect (w : Point) (q : Branch k) (ρ : w.args k) :=
  Branch.value w.i w.names w.room (incidence w) q (values w ρ)
def part (w : Point) (q : Branch (k+1)) (ρ : w.args k) :=
  Branch.family w.i w.names w.room (incidence w) q (values w ρ)

omit [WithTrees] [WithComputation] in
theorem partAt (w : Point) (q : Branch (k+1)) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
    (x : (w.after r u).D) :
    Mahlo.Place.right (part w q ρ ∘ m) x.val =
      inspect (w.after r u) q (cons x fun j => w.past r u (ρ j)) := by
  let a := w.after r u
  let σ := fun j => w.past r u (ρ j)
  change Atom (Branch.family a.i a.names a.room (incidence a) q (values a σ)) x.val = _
  rw [Branch.insert]
  have e : cons x.val (values a σ) = values a (cons x σ) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [e]
  rfl

omit [WithTrees] [WithComputation] in
theorem incId (w : Point) (x y : Obj w.X) :
    atPair (incidence w) x y = belongs w.i w.C w.T w.s w.deck x y := by
  funext j
  change w.deck j (member w.i w.C w.T w.s (fun _ => x j) (fun _ => y j) j) =
    w.deck j (member w.i w.C w.T w.s x y j)
  congr 1

omit [WithTrees] [WithComputation] in
theorem atomAt' (w : Point) (x y : Fin k) (ρ : w.args k) :
    inspect w (.atom x y) ρ = atPair (incidence w) (ρ x).val (ρ y).val := rfl

def Tracks (q : Branch k) :=
  ∀ (w : Point) (ρ : w.args k), Fixed w.base w.room w.i (inspect w q ρ) ∧
      ((q.truth localDiagram).atW (w:=w) ρ ↔ w.sees (inspect w q ρ))

theorem trackAtom (x y : Fin k) : Tracks (.atom x y) := by
  intro w ρ
  rw [atomAt',incId]
  exact ⟨belongsAt w.view (ρ x).property (ρ y).property,Iff.rfl⟩

theorem trackAnti {q : Branch k} (h : Tracks q) : Tracks (.anti q) := by
  intro w ρ
  let f := (h w ρ).1
  refine ⟨f.flip w.site,?_⟩
  constructor
  · intro g
    refine w.site.dismiss f.typed w.here ?_
    intro Y L m t r u l b
    exact g (.along w r u l) ((h (w.after r u) (move (.along w r u l) ρ)).2.mpr b)
  · intro g v a
    refine single a (fun v b => (q.truth localDiagram).atW (w:=v) (fun i => b (ρ i)) → v.endAt) ?_
    intro Y L m t r u e b
    exact (w.site.pull r).refute (f.typed.pull r) (w.here.pull r) (g.pull r) u e
      ((h (w.after r u) (move (.along w r u e) ρ)).2.mp b)

theorem trackPair {p q : Branch k} (hp : Tracks p) (hq : Tracks q) :
    Tracks (.pair p q) := by
  intro w ρ
  obtain ⟨a,g⟩ := hp w ρ
  obtain ⟨b,h⟩ := hq w ρ
  exact ⟨w.site.meetAt a b,(and_congr g h).trans (paired a b w.here).symm⟩

theorem trackEach {q : Branch (k+1)} (h : Tracks q) : Tracks (.each q) := by
  intro w ρ
  have b : Batch w.base w.room w.i w.i w.names (part w q ρ) := by
    refine ⟨treeAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy,?_⟩
    intro Y L m a r x
    let u := w.here.pull r
    rw [partAt w q ρ r u ⟨a,x⟩]
    exact (h (w.after r u) _).1
  let d := (b.valid w.site).levelAt (Nat.max_self _)
  refine ⟨d,?_⟩
  constructor
  · intro t
    refine b.bring w.here ?_
    intro Y L m a r x
    let u := w.here.pull r
    let f := Step.along w r u (w.site.stay r u)
    let o : (w.after r u).D := ⟨a,x⟩
    rw [partAt w q ρ r u o]
    exact (h _ _).2.mp (t f o)
  · intro t v a
    refine single a (fun v f => ∀ x : v.D, (q.truth localDiagram).atW (w:=v)
      (cons x (fun j => f (ρ j)))) ?_
    intro Y L m z r u g x
    apply (h _ _).2.mpr
    erw [← partAt w q ρ r u x]
    exact (b.pull r).apply u (d.move r (w.here.pull r) u g (t.pull r)) x.property

theorem interpret (q : Branch k) : Tracks q := by
  induction q with
  | atom x y => exact trackAtom x y
  | anti _ h => exact trackAnti h
  | pair _ _ hp hq => exact trackPair hp hq
  | each _ h => exact trackEach h

theorem pureAt (w : Point) (ρ : w.args k) {B : F k} (h : Pure B) :
    (scene w).sees ρ B ↔ w.sees (inspect w (Branch.code B) ρ) := by
  have l := (interpret (Branch.code B) w ρ).2
  rw [Branch.pure localDiagram h] at l
  exact l

end Annotated.Layered.Ground.Width.SameLevel.NextDomain
