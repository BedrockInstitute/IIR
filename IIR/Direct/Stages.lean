module

public import IIR.Height.Levels

@[expose] public section

set_option autoImplicit false

/-! The starting world, the application at level zero and the operations needed at each next level. -/

/-! The portions of Height.Closure and Height.Sharpness that deal with
a general finite table rather than the special fixed test. Both are
needed before the unbounded lower theorem. -/

section
set_option maxRecDepth 3600
set_option maxHeartbeats 720000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script

section
/-! Transport the initial finite table at the same index. This step does not require
the current level to be effective. -/
open Annotated.Layered.Mahlo.VTree
open SetLogic (F)
open Citation
variable [Book] [Recipes] [WithTrees] [WithComputation] [BottomRoom]

theorem Ahead.equalHeight (p : ReflectionStep.Point) (u : ∃ a, TermAt p.base a p.F)
    (o : Citation.Offer p.base p.i (Initial.carrier p.i p.F) p.room)
    {L : List (F 0)} (l : PureRows L) (c : StableTest.Rise.Current (ReflectionStep.scene p) L)
    {k : Nat} {B : F k} (t : SetLogic.Matrix B) (e : p.args k) (r : (ReflectionStep.scene p).sees e B) :
    ∃ v : ReflectionStep.Point, v.i = p.i ∧ Nonempty (Ahead.Letter v) ∧
    StableTest.Rise.Current (ReflectionStep.scene v) L ∧
    (∃ e' : v.args k, (ReflectionStep.scene v).sees e' B) ∧ (v.endAt → p.endAt) := by
  obtain ⟨a,a₀⟩ := u
  obtain ⟨q,b,U₀,h⟩ := Citation.install o p.site p.view.core.namesTy
    (SummitData.bothPages p.view a₀ p.seed.property) (cost L B)
  obtain ⟨D,f,s,g,g'⟩ := SummitData.transfer p.view a₀ p.seed.property h
  obtain ⟨z,w₀,endAt,keep⟩ := b.entry.start p.here
  let v : ReflectionStep.Point :=
    ⟨p.X,p.base,p.i,p.bound,p.F,b.room,D,s.reopened (nine L B),z,w₀,p.seed⟩
  obtain ⟨j,j₀,hj⟩ := Extension.register (p:=q) b g
  have q₀ : Vocabulary U₀ (ReflectionStep.incidence p) (ReflectionStep.incidence v) :=
    ⟨Initial.whole p.view.core.syntaxTy,fun d x y => (s.pull d).membership x y
      (Nat.le_trans (by decide : 4 ≤ 9) (nine L B))⟩
  let a : Start U₀ p.term z := ⟨p.here,w₀,keep⟩
  refine ⟨v,rfl,⟨⟨b.T,b.ops,b.deck,j,b.logic,j₀,?_⟩⟩,
    ?_,⟨e,?_⟩,endAt⟩
  · rw [← g'] at hj
    exact hj
  · intro C hC
    let m := l.withInfinity C hC
    have y := (ReflectionStep.pureAt p Fin.elim0 m).mp (c C hC)
    have j := a.carry (σ := ReflectionStep.values p Fin.elim0) q₀ (Branch.code C)
      (Citation.listed B hC) (fun j => Fin.elim0 j) y
    exact (ReflectionStep.pureAt v Fin.elim0 m).mpr j
  · have y := (ReflectionStep.pureAt p e t.pure).mp r
    have j := a.carry (σ := ReflectionStep.values p e) q₀ (Branch.code B)
      (Nat.le_max_right _ _) (fun j => (e j).property) y
    exact (ReflectionStep.pureAt v e t.pure).mpr j

end

section
/-! Transport a successor table at the same index without requiring the current level
to be effective. -/
open SetLogic (F)
open Citation
variable [Book] [Recipes] [WithTrees] [WithComputation] [BottomRoom]

theorem Renew.equalHeight (p : Point) (u : Roster.Equipped p.base p.i p.C p.T)
    (o : Citation.Offer p.base p.i (Next.carrier p.i p.C p.T) p.room)
    {L : List (F 0)} (l : PureRows L) (c : StableTest.Rise.Current (scene p) L)
    {k : Nat} {B : F k} (t : SetLogic.Matrix B) (e : p.args k) (r : (scene p).sees e B) :
    ∃ v : Point, v.i = p.i ∧ Nonempty (Renew.Letter v) ∧ Roster.Equipped v.base v.i v.C v.T ∧
    StableTest.Rise.Current (scene v) L ∧
    (∃ e' : v.args k, (scene v).sees e' B) ∧ (v.endAt → p.endAt) := by
  let g := p.view.syntaxAt
  obtain ⟨i,i₀⟩ := Roster.Equipped.inhabit g.content u.parts
  let y : Citation.Sheet p.base p.room p.i :=
    ⟨p.T,p.deck,⟨g.syntaxTy,fun r => p.view.fixed r⟩,⟨_,g.light⟩⟩
  obtain ⟨q,b,U₀,h⟩ := Citation.install o p.site (treeAt g.content g.syntaxTy) y (cost L B)
  have e₀ : (U₀.chain.row 0).Contains y := by rw [h]; exact Citation.Sheet.self _
  obtain ⟨f,d⟩ := Loaded.issue (U₀ := U₀) e₀
  obtain ⟨z,w₀,endAt,keep⟩ := b.entry.start p.here
  let v : Point := ⟨p.X,p.base,p.i,p.bound,p.C,p.T,p.s,b.room,_,
    reinstate U₀.ticket p.view d.issued p.seed.property,z,w₀,p.seed⟩
  obtain ⟨j,j₀,hj⟩ := Extension.register (p:=q) b d.issued
  have q₀ : Vocabulary U₀ (incidence p) (incidence v) := by
    refine ⟨Next.whole g.content g.syntaxTy i₀,?_⟩
    intro Y K m x y a t₀ s₀
    exact ((d.pull a).read (memberAt (g.pull a) t₀ s₀)).lift (Nat.zero_le _)
  let a : Start U₀ p.term z := ⟨p.here,w₀,keep⟩
  refine ⟨v,rfl,⟨⟨⟨i,i₀⟩,b.T,b.ops,b.deck,j,b.logic,j₀,hj⟩⟩,
    u,?_,⟨e,?_⟩,endAt⟩
  · intro C hC
    let m := l.withInfinity C hC
    have y := (pureAt p Fin.elim0 m).mp (c C hC)
    have j := a.carry (σ := values p Fin.elim0) q₀ (Branch.code C)
      (Citation.listed B hC) (fun j => Fin.elim0 j) y
    exact (pureAt v Fin.elim0 m).mpr j
  · have y := (pureAt p e t.pure).mp r
    have j := a.carry (σ := values p e) q₀ (Branch.code B)
      (Nat.le_max_right _ _) (fun j => (e j).property) y
    exact (pureAt v e t.pure).mpr j

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

section
/-! Every continuation within the level preserves the original height, whether or not
the level is effective. -/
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
variable {i : Nat}

def Station (i : Nat) : Class := fun p =>
  ∃ w : Point, w.i = i ∧ Ready w ∧ p = scene w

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

theorem Ahead.Letter.atHeight {v : ReflectionStep.Point} (m : Moving) (a : Ahead.Letter v)
    (r : v.i = i) (l : PureRows L) (b : Pure A)
    (c : StableTest.Rise.Current (ReflectionStep.scene v) L) (x : v.args k)
    (y : (ReflectionStep.scene v).sees x A) (s : owe i p L A e J) :
    v.endAt := by
  have d : Ready a.target := Roster.Equipped.first v.view.core.syntaxTy
    v.seed.property a.view.syntaxAt.syntaxTy a.typed a.view.syntaxAt.light
  exact discharge (w:=a.target) m d r a.holds id l b (a.parcel l b x) rfl (fun _ => rfl) c y s

theorem Renew.Letter.atHeight (m : Moving) (a : Renew.Letter v) (t : Ready v)
    (r : v.i = i) (l : PureRows L) (b : Pure A)
    (c : StableTest.Rise.Current (scene v) L) (x : v.args k)
    (y : (scene v).sees x A) (s : owe i p L A e J) :
    v.endAt := by
  have d : Ready a.target := Roster.Equipped.after v.view.syntaxAt.content v.view.syntaxAt.syntaxTy
    a.view.syntaxAt.syntaxTy a.typed v.seed.property t.parts a.view.syntaxAt.light
  exact discharge (w:=a.target) m d r a.holds id l b (a.parcel l b x) rfl (fun _ => rfl) c y s

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

section
set_option maxRecDepth 2900
set_option maxHeartbeats 550000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Script
open IIR.Beth
open SetLogic (F Pure)
open StableTest.Rise (Current rates)
variable [Book] [Recipes] [WithTrees]
open Annotated.Layered.Mahlo.VTree.Tower (World)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Rise (Names Passage Road)
variable [WithComputation] [BottomRoom]
variable {i n k : Nat} {L : List (F 0)} {B : F k} {A : F 1}

section
/-! Each step along the tail keeps the index i. The operation required by a letter is
available at an effective level or with one extra universe. -/
def Anchor (i : Nat) : Class := fun p =>
  ∃ v : ReflectionStep.Point, v.i = i ∧ (∃a, TermAt v.base a v.F) ∧ p = ReflectionStep.scene v

theorem initial (i : Nat) (l : PureRows L) :
    Rise.Step (Anchor i) (Station i) L := by
  intro p a c J n B b e x h
  obtain ⟨v,id,u,rfl⟩ := a
  obtain ⟨q,j,⟨f⟩,d,⟨g,o⟩,m⟩ := Ahead.equalHeight v u
    (Tableau.provide (baseInitial v)) l c b e x
  exact m (f.atHeight rosterMove (j.trans id) l b.pure d g o
    (show owe i (ReflectionStep.scene v) L B e J from h))

theorem more (i : Nat) (l : PureRows L) :
    Rise.Step (Station i) (Station i) L := by
  intro p a c J n B b e x h
  obtain ⟨v,id,d,rfl⟩ := a
  obtain ⟨q,j,⟨f⟩,t,c',⟨g,o⟩,m⟩ := Renew.equalHeight v d
    (Tableau.provide (baseNext v d)) l c b e x
  exact m (f.atHeight rosterMove t (j.trans id) l b.pure c' g o
    (show owe i (Width.SameLevel.NextDomain.scene v) L B e J from h))

end

section
/-! Pass the table of an ordinary response and the current bounded observation to the
end of the tail. Any finite number of renamings along the tail preserves the height
index. -/
theorem move (i : Nat) (l : PureRows L) (a : Names L A)
    (J : Sheet SetLogic.KP) (n : Nat) :
    Roll (Rise.Root (Anchor i) L) (Road J n) A := by
  intro p c
  exact Rise.leap (Q:=Road J n) a p
    ((initial i l).pass (more i ratesPure) c.1 c.2 J n)

omit [WithComputation] in
theorem advanceTo (i : Nat) [Deep (i+1)] (l : PureRows L) (a : Names L A) :
    Roll (Rise.Root (Anchor i) L) (Store (i+1)) A := by
  intro p c k B b e t r
  obtain ⟨⟨v,j,_,rfl⟩,o⟩ := c
  letI : Deep (v.i+1) := j.symm ▸ (inferInstance : Deep (i+1))
  let h : Rise.Passage (ReflectionStep.scene v) (scene (upper v)) L B e :=
    { z := root v
      ext := HeightTransfer.extended _
      packed := allOld (inheritance v)
      image := image v ∘ e
      old := fun _ => enters v _
      table := fun _ u => (journey.sentence (.via v) (PureRows.withInfinity l _ u)).mp
      ask := (journey.relative (.via v) b.pure e).mp }
  obtain ⟨h₀,m₀,u₀⟩ := h.retain a o b t
  exact r (scene (upper v)) ⟨upper v,congrArg Nat.succ j,rfl⟩ h.z h₀ h.image m₀ u₀

end

end Annotated.Layered.StableTest.HeightTransfer

end

section
set_option maxHeartbeats 500000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (PureRows fixedPure ratesPure FixedList)
open IIR.Beth IIR.FiniteTarget
open SetLogic (F Pure Matrix)
open StableTest.Rise (rates Current Names)
variable {A H : F 0} {L : List (F 0)} {p : Scene} {k i n : Nat} {B : F k}

section
/-! A local obligation at an ordinary level passes to the same final level or to an
ordinary world one level up. -/
variable [Book] [Recipes] [WithTrees]
variable {Q : Class} {R : F 1}
open Rise (Road Root)

def Port (i : Nat) (L : List (F 0)) :=
  ∀ (u : Tower.World), u.height = i →
    ∀ {k : Nat} {B : F k}, SetLogic.Matrix B → ∀ e : u.args k, Tower.At u e B →
    ∃ p : ReflectionStep.Point, p.i = i ∧ (∃ a, Script.TermAt p.base a p.F) ∧
      (p.endAt → u.endAt) ∧ Current (ReflectionStep.scene p) L ∧
      (∃ f : p.args k, (ReflectionStep.scene p).sees f B)

theorem Port.transfer (p : Port i L) (q : Roll (Root (Anchor i) L) Q R) :
    Roll (Store i) Q R := by
  intro s u k B b e t h
  obtain ⟨w,j,rfl⟩ := u
  obtain ⟨v,g,a,z,c,f,x⟩ := p w j b e t
  exact z (q (ReflectionStep.scene v) ⟨⟨v,g,a,rfl⟩,c⟩ B b f x h)

variable [WithComputation] [Charged 0]

theorem Port.run (p : Port i L) (l : PureRows L) (a : Names L R) (J : Sheet SetLogic.KP)
    (n : Nat) : Roll (Store i) (Road J n) R :=
  p.transfer (move i l a J n)

omit [WithComputation] in
theorem Port.lift [Deep (i+1)] (p : Port i L) (l : PureRows L) (a : Names L R) :
    Roll (Store i) (Store (i+1)) R :=
  p.transfer (advanceTo i l a)

end
end Annotated.Layered.StableTest.HeightTransfer
end
