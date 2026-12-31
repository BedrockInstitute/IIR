module

public import IIR.Ordinary.Relativization

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3500
set_option maxHeartbeats 520000
namespace Annotated.Layered.Mahlo.VTree.SmallNames.Gallery
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)
open Bounded (Code formula)
open SetLogic (cons)
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k n : Nat}
variable {ρ σ : Args w k} {x y z : Large w}

section
/-! Relativise the quantifiers of a pure formula to all small trees. A witness may
appear later, so in the forward direction use stability and then represent the large
name that is actually supplied. -/
open StableTest.Rise (Extends Equal Part ClosedUnder Same Local)
open SetLogic (F Pure neg ren restrict up ball bex)
variable {r : Fin k → Fin n} {d : Fin n}
variable {A A' : F k} {C C' : F n}

theorem Matches.every {A : F (k+1)} {C : F (n+1)}
    (g : Pure C) (h : Matches d.succ (up r) A C) :
    Matches d r (.all A) (ball d C) := by
  intro w δ τ p
  refine Iff.trans ?_ (StableTest.Rise.allIn diagram (w:=w) τ d C).symm
  constructor
  · intro t (v : World) a x m
    apply (diagram.val C).stable
    intro (u : World) b stop
    let l := (p.next a).next b
    refine l.home.cover (x:=sent b x) (Diagram.ship (d:=diagram) b m) ?_
    intro (y : World) c z e
    apply stop c
    rw [Frame.insert (M:=stage) b,Frame.insert (M:=stage) c]
    exact (change g e).mpr ((h ((l.next c).body z)).mp
      (t (.comp (.comp a b) c) z))
  · intro t (v : World) a x
    exact (h ((p.next a).body x)).mpr (t a (image v x) ((p.next a).home.hits x))

theorem Matches.some {A : F (k+1)} {C : F (n+1)}
    (g : Pure C) (h : Matches d.succ (up r) A C) :
    Matches d r (.ex A) (bex d C) := by
  simpa only [SetLogic.neg,SetLogic.ball,SetLogic.bex,SetLogic.neg_neg] using
    Matches.deny (Matches.every g.dual (Matches.deny h))

theorem matchesPure (g : Pure A) (d : Fin n) (r : Fin k → Fin n) :
    Matches d r A (SetLogic.restrict d (ren r A)) := by
  induction g generalizing n with
  | pos => exact Matches.atom _ _
  | @negative j i l => exact Matches.deny (Matches.atom (r:=r) (d:=d) i l)
  | both _ _ h t => exact Matches.both (h d r) (t d r)
  | join _ _ h t => exact Matches.either (h d r) (t d r)
  | each p h => exact Matches.every ((p.rename (up r)).within d.succ).pure (h d.succ (up r))
  | some p h => exact Matches.some ((p.rename (up r)).within d.succ).pure (h d.succ (up r))

theorem Home.relative (h : Home w z) (g : Pure A) (δ : w.args k) :
    SmallNames.At w δ A ↔ Local diagram (w:=w) z (image w ∘ δ) A :=
  matchesPure g 0 Fin.succ (δ:=δ) (τ:=cons z (image w ∘ δ)) ⟨h,fun _ => rfl⟩

theorem Home.sentence {C : F 0} (h : Home w z) (g : Pure C) :
    StableTest.Present localDiagram w C ↔ Local diagram (w:=w) z Fin.elim0 C :=
  matchesPure g 0 Fin.succ (δ:=Fin.elim0) (τ:=cons z Fin.elim0) ⟨h,fun j => Fin.elim0 j⟩

end

section
/-! Use exactly the seven sentences, infinity and extensionality specified by the
original assertion. The last step accepts any bounded code for that assertion. -/
open StableTest.Rise (Names Local rates addInside)
open Guard.Outer.Relativized (renRestrict)

def Current (w : World) :=
  ∀ C ∈ SetLogic.infAx :: rates, StableTest.Present localDiagram w C

def Complete (w : World) (L : SetLogic.Fragment) :=
  ∀ C ∈ SetLogic.infAx :: L.map Subtype.val, StableTest.Present localDiagram w C

theorem Home.interior (L : SetLogic.Fragment) (h : Home w z) (a : Complete w L) :
    StableTest.Rise.Here diagram (w:=w) z (SetLogic.inside 0 L) := by
  refine (Names.finite L).run (M:=stage) (d:=diagram) (w:=w) (z:=z) h.closed ?_ ?_
  · exact (h.sentence (SetLogic.KP.pure .inf)).mp (a _ (.head _))
  · intro B b
    have q : SetLogic.Pure B := by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp b
      exact x.property.pure
    exact (h.sentence q).mp (a _ (.tail _ b))

theorem Home.external (h : Home w z) (x : Large w) {B : SetLogic.F 0}
    (t : SetLogic.Pure B) (j : StableTest.Present localDiagram w B) :
    At w (cons z (cons x Fin.elim0)) (SetLogic.restrict 0 (SetLogic.embed B)) := by
  have e : Local diagram (w:=w) z Fin.elim0 B := (h.sentence t).mp j
  let r : SetLogic.Ren 1 2 := fun _ => 0
  have f : StableTest.Rise.Here diagram (w:=w) z (SetLogic.restrict 0 (SetLogic.embed B)) :=
    StableTest.Rise.Local.clause e
  let σ : Args w 2 := cons z (cons x Fin.elim0)
  have l : σ ∘ r = cons z Fin.elim0 := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  have t : At w σ (SetLogic.ren r (SetLogic.restrict 0 (SetLogic.embed B))) := by
    unfold At Diagram.Holds
    rw [Diagram.renamed]
    change At w (σ ∘ r) _
    rw [l]
    exact f
  rw [renRestrict,SetLogic.ren_embed] at t
  exact t

theorem Home.codeFor (L : SetLogic.Fragment) (h : Home w z) (a : Complete w L)
    (p : belongs w x z) {B : SetLogic.F 0} (t : SetLogic.Pure B)
    (j : StableTest.Present localDiagram w B) (c : Code 2)
    (d : formula c = SetLogic.F.and (.mem 1 0)
      (.and (SetLogic.inside 0 L) (SetLogic.restrict 0 (SetLogic.embed B)))) :
    reads w c (cons z (cons x Fin.elim0)) := by
  apply (matrixAt _ _ _).mp
  rw [d]
  refine ⟨p,?_,h.external x t j⟩
  exact addInside (d:=diagram) (w:=w) (z:=z) L (h.interior L a) (cons x Fin.elim0)

theorem Home.code (h : Home w z) (a : Current w) (p : belongs w x z)
    (c : Code 2) (d : formula c = SetLogic.Increment.cell SetLogic.ext) :
    reads w c (cons z (cons x Fin.elim0)) :=
  Home.codeFor (x:=x) SetLogic.Seven.table h a p (SetLogic.KP.pure .extAx)
    (SmallNames.extended w).fulfills c d

end

end Annotated.Layered.Mahlo.VTree.SmallNames.Gallery

end

section
set_option maxRecDepth 3600
set_option maxHeartbeats 600000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Annotated.Write hiding U
open Annotated.Layered.Script Place Guard
open Canopy (Recipes WithTrees)
open ObjectTrees (FamilyOf)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}
variable {p q : Obj X} {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}
open Orchard (owner roster Seed)
open Press (Library tracks)
variable {d : Press.Settings X}
variable [WithW] [Deep i] [WithTrees] [Annotated.Layered.Zero.Up i] [BottomRoom]

section
/-! Fix one covering set independently of the position where it is tested, the
evidence of stopping and the later choice of a seed for the small trees. -/
def house (i : Nat) (M : Room X) (V A J B : Obj X) :=
  envelope i (localNames i M) V A (Press.small i V A J)
    (Press.expand i M V A J B) (Outer.topGate i M)

omit [WithW] [Deep i] [WithTrees] [Annotated.Layered.Zero.Up i] [BottomRoom] in
theorem houseMove (i : Nat) (M : Room X) (V A J B : Obj X) (m : Y → X) :
    house i M V A J B ∘ m =
      house i (M.to m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) := by
  unfold house
  rw [envelopeShift,Press.expandMove,Outer.topMove]
  rfl

abbrev ArborSeed (E : Base X) (i : Nat) (V A J : Obj X) :=
  {y : Obj X // TermAt E y (tree i V A (Press.small i V A J))}

variable (e : View E i i M N π) (u : Library E i M p V A J B d)

def based (w₀ : Here E N w) (b : ArborSeed E i V A J) : World :=
  ⟨X,E,i,inferInstance,inferInstance,V,A,Press.small i V A J,
    Press.expand i M V A J B,Press.operations i V A J d,N,
    localNames i M,priorGrid i M N π,placement u.program e,w,w₀,b⟩

include e u
theorem houseAt : TermAt E (house i M V A J B) (Name i (localNames i M)) :=
  ((placement u.program e).wraps (litTop e)).code

theorem shelter (w₀ : Here E N w) (b : ArborSeed E i V A J) :
    Gallery.Home (based e u w₀ b) ⟨_,houseAt e u⟩ :=
  ⟨_,litTop e,rfl⟩

end

section
open Bounded (Code formula)
open SetLogic (cons)
variable (e : View E i i M N π) (u : Library E i M p V A J B d)
    (x₀ : TermAt E x (Name i (localNames i M)))
    (hit : Seed E i (Name i (localNames i M)) p x)
include e u x₀ hit

section
/-! Verify the original binary matrix in the object syntax. The same covering set
works at every position and for every code representing that formula. -/
theorem cellAt (w₀ : Here E N w)
    (g : ∀ b, Gallery.Current (based e u w₀ b))
    (c : Code 2) (hc : Bounded.formula c = SetLogic.Increment.cell SetLogic.ext) :
    Has E (Bounded.val i i (localNames i M) N (priorGrid i M N π) c
      (cons (house i M V A J B) (cons x Fin.elim0))) w := by
  have r := original u e x₀ hit
  obtain ⟨z,v,_⟩ := r
  let b : ArborSeed E i V A J := ⟨z,v⟩
  let S := based e u w₀ b
  let q : Gallery.Large S := ⟨x,x₀⟩
  let W : Gallery.Large S := ⟨_,houseAt e u⟩
  have j : Gallery.belongs S q W :=
    (placement u.program e).among (litTop e) x₀ w₀ (original u e x₀ hit)
  have t := Gallery.Home.code (w:=S) (z:=W) (x:=q) (shelter e u w₀ b) (g b) j c hc
  unfold Gallery.reads Gallery.test at t
  rw [Gallery.valuesCons,Gallery.valuesCons] at t
  have h : Gallery.values S (k:=0) Fin.elim0 = Fin.elim0 := funext fun j => Fin.elim0 j
  rw [h] at t
  exact t

end

section
/-! Choose the set before testing the matrix pointwise under every open renaming and
at every position. -/
theorem cellEverywhere
    (g : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y} (r : Arrow L E m)
      (w₀ : Here L (N.to m) w) (b : ArborSeed L i (V ∘ m) (A ∘ m) (J ∘ m)),
      Gallery.Current (based (e.pull r) (u.pull r) w₀ b))
    (c : Code 2) (hc : Bounded.formula c = SetLogic.Increment.cell SetLogic.ext) :
    Place.Everywhere E N (Bounded.val i i (localNames i M) N (priorGrid i M N π) c
      (cons (house i M V A J B) (cons x Fin.elim0))) := by
  intro Y L m v r v₀
  rw [Bounded.shiftVal,priorMove,Bounded.consChange,houseMove,Bounded.consChange]
  have t : Bounded.change (Fin.elim0 : Fin 0 → Obj X) m = Fin.elim0 := funext fun j => Fin.elim0 j
  rw [t]
  exact cellAt (e.pull r) (u.pull r) (x₀.pull r) (hit.pull r) v₀ (g r v₀) c hc

end

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

section
/-! In an ordinary layer with sufficient iteration room collection costs no extra hypothesis.
The outstanding assertion is local existence of a transitive admissible domain. -/
set_option maxRecDepth 4000
set_option maxHeartbeats 650000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open Guard Guard.Outer StableTest StableTest.Rise StableTest.HeightTransfer
variable [Book] [Recipes] [WithTrees] [BottomRoom]

theorem needDomain {i : Nat} [Deep i] [Annotated.Layered.Zero.Up i] [WithComputation]
    (a : remaining (i:=i) coversMembers) : Host i := by
  letI : AddressClosure.Walk i := freeSteps
  exact supply a (supplyCollection i)

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

section
set_option maxRecDepth 4200
set_option maxHeartbeats 550000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
open Guard Guard.Outer
open AddressClosure AddressClosure.Registering
open Bounded (Code Env)
variable [Book] [Recipes]

/-- A single witness after the extension. Its bounded reading is valid at
all positions of that new field, including open substitutions. -/
def Admit (i : Nat) (c : Code 2) : Prop :=
  ∀ {X : Type} {E : Base X} {M : Room X} {d : Field X}
    {π : Place.Row X} {x : Obj X},
    Ground E i d → View E i i M d.room π → TermAt E x (Name i (localNames i M)) →
    ∃ e θ τ z, Ground E i e ∧ Enlarges E i d e θ τ ∧
      TermAt E z (Name i (localNames i M)) ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
        Arrow L E m → Here L (e.room.to m) w →
        Has L (Bounded.val i i (localNames i M) e.room
          (SmallNames.priorGrid i M e.room (Place.raw θ π)) c
          (SetLogic.cons z (SetLogic.cons x Fin.elim0)) ∘ m) w

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

section
set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}
open Canopy (Recipes WithTrees)
open Annotated.Layered.Tableau
variable [Recipes] {V A W T R B S F : Obj X} {M N : Room X} {π : Place.Row X}
  {j : Cases X} {o : Press.Ops X} {c : Table X}
variable {U₀ : Obj X} {δ : Press.Settings X}
open Guard SmallNames
variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom] [WithComputation]

section
theorem checkpoint (h : Fitted E i M N π V A J B)
    {M' N' : Room X} {σ : Place.Row X}
    (a : Width.Inventory E i V A M' N' σ j J B S F)
    (v₀ : View E i i M N π) (l : Press.Library E i M U₀ V A J B δ)
    (w₀ : Here E N w) (b : ArborSeed E i V A J) :
    Gallery.Current (based v₀ l w₀ b) := by
  let y := based v₀ l w₀ b
  exact tableAt (equipped y a) (payEverywhere y h)

end

section
theorem houseFor (c : Bounded.Code 2) (hc : Bounded.formula c = SetLogic.Increment.cell SetLogic.ext) :
    ReflectionStep.Admit i c := by
  intro X E M D π x g f x₀
  obtain ⟨D',θ,τ,p,V,A,J,B,δ,h,a,l,t,⟨N,σ,j,d⟩,u⟩ := fit g f x₀
  let r := f.compose a.down.view
  refine ⟨D',θ,τ,_,h,a,SmallNames.houseAt r l,?_⟩
  refine fun {_ _ _ _} s a₀ => SmallNames.cellEverywhere r l x₀ t ?_ c hc s a₀
  intro Y L m w b w₀ seed
  exact checkpoint (u.pull b) (d.pull b) (r.pull b) (l.pull b) w₀ seed

end

end Annotated.Layered.Mahlo.VTree.Inner

end

set_option maxRecDepth 4200
set_option maxHeartbeats 550000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
open Guard Guard.Outer
open AddressClosure AddressClosure.Registering
open Bounded (Code Env)
variable [Book] [Recipes]
variable [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {m : Y → X} {n : Z → Y} {i : Nat} [Deep i]
variable {M N : Room X} {π σ θ τ : Place.Row X} {a d e : Field X}
variable {x y z w : Obj X} {p : Guard.Outer.World X} {c : Code 2}
namespace Admit

def Everywhere (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X) (y : Obj X) : Prop :=
 ∀ {Y : Type} {L : Base Y} {m:Y→X} {w:Obj Y}, Arrow L E m → Here L (N.to m) w →
 Has L (meaning i (M.to m) (N.to m) (π ∘ m) (y ∘ m)) w

theorem pay (s : Guard.Outer.Valid E i M a π p) (d₀ : Ground E i d) (h : Projection E i p.field d σ)
    (y₀ : TermAt E y (localNames i M)) (r : Guard.Outer.Refute E i M a π p y)
    (g : Everywhere E i M d.room (Place.raw σ (p.route a π)) y) :
    Guard.Outer.Response E i M d (Place.raw σ (p.route a π)) (Place.raw σ p.test) p.prior := by
  obtain ⟨e,θ,τ,e₀,j,v⟩ := preserved d₀ (s.view.compose h.view) y₀
  apply Response.before j
  let b := h.compose j.down
  apply r.pays s y₀ e₀ b (b.view.form s.small) (rawGrows b.view s.rising) (fun _ _ q => q)
  intro Y L m l δ w u l₀ k w₀ _
  let z₀ := (j.down.pull u).compose k
  exact (v u l₀ k).liftAt z₀.view w₀ (g u (z₀.view.old w₀))

end Admit
end Annotated.Layered.Mahlo.VTree.ReflectionStep
