module

public import IIR.Direct.Stages

@[expose] public section

set_option autoImplicit false

/-! Reflection over a given finite list of KP axioms and parameterized matrices. -/

/-!
The two uses of a spare universe.  The whole summit is a transitive set at
the next level. A transitive subdomain of the summit is a transitive set
there as well, by bounded absoluteness. Thus one proof of induction in
Tower handles both the parent and the domain returned by reflection.
-/
namespace Annotated.Layered.Direct
open IIR.Beth
open Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.VTree StableTest StableTest.Rise StableTest.HeightTransfer
open SetLogic (F cons KP Matrix)

variable [Book] [Recipes] [WithTrees] {k : Nat} {A : F k}

def Universal (C : F k) :=
  ∀ {w : Tower.World} {d : w.D} {ρ : w.args k},
    Tower.Hereditary w d → Tower.Within w d ρ → Tower.Real w d ρ C

theorem Universal.each {P : F (k+1)} (p : Universal P) : Universal (.all P) := by
  intro w d ρ h a
  rw [Tower.realAll]
  intro v f x t
  exact p (h.sendOn f) ((a.sendOn f).more t)

theorem Universal.close (p : Universal A) : Universal (SetLogic.close A) := by
  induction k with
  | zero => exact p
  | succ k ih => exact ih p.each

theorem extension : Universal SetLogic.ext := by
  apply Universal.each
  apply Universal.each
  apply Universal.each
  intro w d ρ h a
  exact Tower.extBody h ρ a

theorem inductionIn {P : F (k+1)} (r : SetLogic.Pure P) :
    Universal (SetLogic.close (SetLogic.found P)) :=
  Universal.close (A:=SetLogic.found P) (fun {_ _ ρ} h _ => Tower.inFoundation r ρ h)

theorem rootClosed (p : ReflectionStep.Point) [Deep (p.i+1)] [BottomRoom] :
    Tower.Hereditary (upper p) (root p) :=
  fun _ x _ e => (inheritance p _ x e).here

variable {p : ReflectionStep.Point} [Deep (p.i+1)] [BottomRoom] {H : F 0}

theorem Universal.current (b : SetLogic.Pure H) (a : Universal H) :
    Present ReflectionStep.localDiagram p H :=
  (journey.sentence (.via p) b).mpr (a (rootClosed p) (fun i => Fin.elim0 i))

theorem above (x : p.D) {B : F 1} (b : Matrix B) :
    Here ReflectionStep.localDiagram (w:=p) x B ↔ Tower.At (upper p) (cons (image p x) Fin.elim0) B := by
  let ρ : p.args 1 := cons x Fin.elim0
  have j := (journey.relative (.via p) b.pure ρ).trans
    (readBack b (inheritance p) (fun i => enters p (ρ i)))
  have a : image p ∘ ρ = cons (image p x) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun n => Fin.elim0 n) i
  erw [a] at j
  exact j

theorem Universal.localAt (b : SetLogic.Pure H) (a : Universal H)
    (x : p.D) (h : Here ReflectionStep.localDiagram (w:=p) x (SetLogic.tran 0)) :
    Here ReflectionStep.localDiagram (w:=p) x (SetLogic.restrict 0 (SetLogic.embed H)) := by
  apply (above x ((b.rename _).within _)).mpr
  have t : Tower.Hereditary (upper p) (image p x) := by
    apply (Tower.tranAt (cons (image p x) Fin.elim0) 0).mp
    apply (above x (SetLogic.matrix_tran 0)).mp
    exact @h
  have j : (Fin.elim0 : Fin 0 → Fin 1) = Fin.succ := funext fun i => Fin.elim0 i
  rw [j]
  exact a (ρ:=Fin.elim0) @t (fun i => Fin.elim0 i)

end Annotated.Layered.Direct

namespace Annotated.Layered.Direct
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.VTree StableTest StableTest.Rise
open SetLogic (F cons KP Matrix)
open Guard.Outer

section
variable {M : Frame} {d : Diagram M} {w : M.World} {z : M.D w}

/-- The witness of infinity carried by the basic domain is sufficient
for its own relativized infinity axiom. -/
theorem infinity (a : Here d z (SetLogic.inside 0 [])) :
    Here d z (SetLogic.restrict 0 (SetLogic.embed SetLogic.infAx)) := by
  let ρ := cons z (Fin.elim0 : M.Env 0 w)
  have h := (boundedSet d ρ 0).mp a.1
  have e : (Fin.elim0 : Fin 0 → Fin 1) = Fin.succ := funext fun i => Fin.elim0 i
  unfold SetLogic.embed
  rw [e]
  let C := SetLogic.restrict 1 (SetLogic.ren (SetLogic.up Fin.succ) (SetLogic.infinite (0 : Fin 1)))
  apply (someIn d ρ 0 C).mpr
  intro v f n
  refine (someIn d ρ 0 (SetLogic.infinite 0)).mp a.2 f ?_
  intro u g x l t
  apply n g x l
  let σ := cons x (M.move g (M.move f ρ))
  have j : Columns d σ (Fin.succ 0) (SetLogic.up Fin.succ : Fin 1 → Fin 2) :=
    ⟨(h.next f).next g,fun i => Fin.cases l (fun j => Fin.elim0 j) i⟩
  apply (absolute (SetLogic.matrix_infinite 0) j).mpr
  have r : σ ∘ SetLogic.up Fin.succ = σ ∘ (fun _ : Fin 1 => (0 : Fin 2)) :=
    funext fun i => Fin.cases rfl (fun k => Fin.elim0 k) i
  rw [r]
  have y : d.Holds σ (SetLogic.ren (fun _ : Fin 1 => (0 : Fin 2)) (SetLogic.infinite 0)) := t
  unfold Diagram.Holds at y
  rw [renamed] at y
  exact y

end

variable [Book] [Recipes] [WithTrees] [BottomRoom]
variable {p : ReflectionStep.Point} {x : p.D}
abbrev HereIn (p : ReflectionStep.Point) (x : p.D) (H : F 0) :=
  Here ReflectionStep.localDiagram (w:=p) x (SetLogic.restrict 0 (SetLogic.embed H))

/-- Two finite lists are sufficient. In particular the collection list
is permitted to contain matrices of different arities. -/
structure Rows (p : ReflectionStep.Point) (x : p.D) (S : List Imprint.Index) (R : Folio.Data) : Prop where
  base : Here ReflectionStep.localDiagram (w:=p) x (SetLogic.inside 0 [])
  pairs : HereIn p x SetLogic.pair
  unions : HereIn p x SetLogic.unionAx
  sep : ∀ q ∈ S, HereIn p x (SetLogic.close (SetLogic.separate (Bounded.formula q.2)))
  col : ∀ q ∈ R, HereIn p x (SetLogic.close (SetLogic.collect (Bounded.formula q.2)))

def Reads (S : List Imprint.Index) (R : Folio.Data) (B : F 1) :=
  ∀ {p : ReflectionStep.Point} [Deep (p.i+1)] {x : p.D}, Rows p x S R →
    Here ReflectionStep.localDiagram (w:=p) x B

omit [BottomRoom] in
theorem Rows.restrict {S T : List Imprint.Index} {R U : Folio.Data}
    (s : Rows p x T U) (e : S ⊆ T) (a : R ⊆ U) : Rows p x S R :=
  ⟨s.base,s.pairs,s.unions,fun _ h => s.sep _ (e h),fun _ h => s.col _ (a h)⟩

theorem requestsFor {H : F 0} (h : KP H) :
    ∃ S R, Reads S R (SetLogic.restrict 0 (SetLogic.embed H)) := by
  cases h with
  | extAx => exact ⟨[],[],fun x => extension.localAt KP.extAx.pure _ x.base.1⟩
  | ind A g =>
    exact ⟨[],[],fun x => Universal.localAt (KP.ind A g).pure (inductionIn g) _ x.base.1⟩
  | pairAx => exact ⟨[],[],fun x => x.pairs⟩
  | union => exact ⟨[],[],fun x => x.unions⟩
  | inf => exact ⟨[],[],fun x => infinity x.base⟩
  | @sep k A g =>
    obtain ⟨q,rfl⟩ := Bounded.reify g
    exact ⟨[⟨k,q⟩],[],fun x => x.sep _ (.head _)⟩
  | @col k A g =>
    obtain ⟨q,rfl⟩ := Bounded.reify g
    exact ⟨[],[⟨k,q⟩],fun x => x.col _ (.head _)⟩

theorem requests (L : SetLogic.Fragment) :
    ∃ S R, Reads S R (SetLogic.inside 0 L) := by
  induction L with
  | nil => exact ⟨[],[],fun x => x.base⟩
  | cons h _ ih =>
    obtain ⟨S,R,q⟩ := requestsFor h.property
    obtain ⟨T,U,r⟩ := ih
    refine ⟨S ++ T,R ++ U,?_⟩
    intro p _ x g
    rw [SetLogic.inside]
    exact ⟨q (g.restrict (List.subset_append_left ..) (List.subset_append_left ..)),
      r (g.restrict (List.subset_append_right ..) (List.subset_append_right ..))⟩

end Annotated.Layered.Direct

section
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Annotated.Layered.Direct
open IIR.Beth
open Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Script Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree
open Place
open StableTest (Present)
open StableTest.Rise (Bound ClosedUnder Columns)
open Guard Guard.Outer ReflectionStep
open SetLogic (F KP Matrix cons)

variable [Book] [Recipes] [WithTrees]
variable [WithComputation] {X : Type} {E : Base X}
  {i : Nat} [Deep i] [Charged 0] [Charged i] [Deep (i+1)]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Place.Grid X}
  {c : Guard.Outer.Table X} {w : Obj X} {k : Nat}
variable (s : Place.Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Place.Here E (c.room i) w)

def Reflect (p : Point) (L : SetLogic.Fragment) {A : F (k+2)} (_b : Matrix A) :=
  ∀ ρ : p.args k, At p ρ (IIR.RecursiveMahlo.ask A) →
    (∀ ⦃v : Point⦄ (f : Step p v) (z : v.D),
      At v (cons z (move f ρ)) (IIR.RecursiveMahlo.localAsk L A) → v.endAt) → p.endAt

/-- One operation on the two lists. The address space is chosen after
receiving the request and its parameters, not once for the whole theory. -/
theorem actual (L : SetLogic.Fragment) {A : F (k+2)} (b : Matrix A) :
    Reflect (point s d w₀) L b := by
  obtain ⟨P,rfl⟩ := Bounded.reify b
  obtain ⟨S,R,read⟩ := requests L
  intro ρ guardHere done
  let u := point s d w₀
  refine DomainTests.Folio.extractList d P R S (valuesAt _ ρ) w₀ (requested s d w₀ P ρ guardHere)
    d.positions.site.stopped ?_
  intro Y H m v W V B C r v₀ e intact issued
  erw [DomainTests.Bounded.binaryChange,DomainTests.Relativized.reindexDeck,
    DomainTests.Relativized.reindexLocalAddress] at issued
  let j := d.pull r
  let l := (j.positions.actual v₀).origin.source
  let h : DomainTests.Relativized.Setting H i (i+1) (M.to m) ((c.room i).to m)
      (G ∘ m) W V B C := ⟨l,Model.outer l j,j.lit l,issued.shape⟩
  let p := u.after r v₀
  let f := Step.along u r v₀ e
  let z : p.D := ⟨_,issued.domain.typed⟩
  have rows : Rows p z S R := by
    have basic := DomainTests.Relativized.basicAt h intact
      (AddressClosure.LocalFields.LocalTruth.unitAt issued.domain.typed) 0 rfl v₀
    constructor
    · rw [← DomainTests.Relativized.basicOf]
      exact readSingle (u:=p) (z:=z) _ basic
    · unfold HereIn
      rw [← DomainTests.Relativized.literalPair]
      exact readSingle (u:=p) (z:=z) _ (DomainTests.Relativized.pairActual h intact v₀)
    · unfold HereIn
      rw [← DomainTests.Relativized.literalUnion]
      exact readSingle (u:=p) (z:=z) _ (DomainTests.Relativized.gatherActual h intact v₀)
    · intro q t
      unfold HereIn
      rw [← DomainTests.Relativized.literalSep]
      exact readSingle (u:=p) (z:=z) _ (DomainTests.Relativized.sliceActual h intact v₀ q.2 t)
    · intro q t
      unfold HereIn
      rw [← Guard.Outer.Tax.exactCodeOf]
      exact readSingle (u:=p) (z:=z) _
        (DomainTests.Tax.fromActual h.target v₀ (issued.select h.target v₀ q (.tail _ t)))
  have cl : ClosedUnder localDiagram (w:=p) z := by
    intro y g t a v e' x q
    have a' := persist (x:=t) (y:=send g z) e' a
    refine single (.comp g e') (fun y r => ∀ t, inside y t (r z) →
      ∀ x, inside y x t → inside y x (r z)) ?_ (send e' t) a' x q
    intro Z K n t a t₀ _ y j₀ x h₀
    exact issued.domain.transitive a t₀ x.property y.property j₀ h₀
  letI : Deep (p.i+1) := (inferInstance : Deep (i+1))
  refine done f z (Bound.localize (L:=L) (ρ:=move f ρ) (z:=z) (d:=localDiagram)
    (read rows) ⟨cl,fun i => issued.domain.contains (.refl _) v₀ i⟩ ?_ b)
  exact bounds (u:=p) (A:=P) (z:=z) (ρ:=move f ρ) issued.answers

theorem reflected (L : SetLogic.Fragment) {A : F (k+2)} (b : Matrix A) :
    Present localDiagram (point s d w₀) (IIR.RecursiveMahlo.principle L A) := by
  apply StableTest.Rise.install (L:=L) (A:=A)
  intro v f
  change Reflect v L b
  refine single f (fun y _ => Reflect y L b) ?_
  intro Y H m a r v₀ _
  rw [pointMove s d w₀ r v₀]
  exact actual (s.pull r) (d.pull r) v₀ L b

end Annotated.Layered.Direct

end

namespace Annotated.Layered.Direct
open Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Script Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree
open StableTest (Present)
open StableTest.Rise (Current Pairs Unions ListOf Root Names)
open StableTest.Width.SameLevel.NextDomain (PureRows)
open IIR.RecursiveMahlo (KPM)
open Guard Guard.Outer ReflectionStep Place
open SetLogic (F KP Matrix cons)

variable [Book] [Recipes] [WithTrees]
variable [WithComputation] {X : Type} {E : Base X}
  {i : Nat} [Deep i] [Charged 0] [Charged i] [Deep (i+1)]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Guard.Outer.Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G) (w₀ : Here E (c.room i) w)

/-- Every standard instance, including every instance with a new inner
fragment, holds at a single point. The reflected witnesses may differ. -/
theorem allAt {H : F 0} (h : KPM H) :
    Present localDiagram (point s d w₀) H := by
  letI : Deep ((point s d w₀).i+1) := (inferInstance : Deep (i+1))
  have t : Light (point s d w₀) := ⟨_,pointLit s d w₀⟩
  cases h with
  | reflect L _ a => exact reflected s d w₀ L a
  | base r =>
    cases r with
    | extAx => exact fun {_} => Universal.current KP.extAx.pure extension
    | ind A g => exact Universal.current (KP.ind A g).pure (inductionIn g)
    | pairAx => exact fun {_} => Pairs.fulfills (pairs t)
    | union => exact fun {_} => Unions.fulfills (unions t)
    | inf => exact fun {_} => Chain.infinity (pointLit s d w₀)
    | sep _ b => exact separate s d w₀ b
    | col _ b => exact collect s d w₀ b

/-- Only the requested finite part travels to the next scene. -/
theorem access (L : IIR.RecursiveMahlo.Part) : StableTest.HeightTransfer.Port i (ListOf L) := by
  intro u e n B b ρ h
  subst i
  obtain ⟨m,j,g,a,v,t,f,η,q⟩ := enter u b ρ h
  exact ⟨point u.site a t,rfl,⟨_,(pointLit u.site a t).typed⟩,f,by
    intro H y
    rcases List.mem_cons.mp y with rfl|k
    · exact allAt u.site a t (.base .inf)
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp k
    exact allAt u.site a t h.property,η,q⟩

omit [Book] [Recipes] [WithTrees] [WithComputation] [Charged 0] in
theorem pure (L : IIR.RecursiveMahlo.Part) : PureRows (ListOf L) := by
  intro C h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact a.property.pure

end Annotated.Layered.Direct
