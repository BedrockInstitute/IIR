module

public import IIR.Height.FiniteTails
public import IIR.Height.FirstLayer

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 2900

section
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
open SetLogic (F Pure)
open Annotated.Layered.Mahlo.VTree.Tower
open Rise (Equal Extends Packed Part ClosedUnder)
variable {w v u : World} {k : Nat} {x y z : w.D}
open StableTest.Width.SameLevel.NextDomain (FixedList fixedPure)
open StableTest.Rise (Names Current Jobs Passage)
open IIR.RecursiveMahlo (fixedPart many)

section
/-! Keep the full fixed list of KPM axioms and the current request. The world one
level up interprets them at the original site. -/
open MahloDomains (Tails.tower)
variable [BottomRoom] {n i b : Nat} {Q : Class}

abbrev scene (u : World) : Scene := ⟨Tower.frame Tower.flat,localDiagram,u⟩
def Store (i : Nat) : Class :=
  fun p => ∃ t : World, t.height = i ∧ p = scene t

def pass (p : ReflectionStep.Point) [Deep (p.i+1)] {A : F k} (b : Pure A) (e : p.args k) :
    Rise.Passage (ReflectionStep.scene p) (scene (upper p)) FixedList A e where
  z := root p
  ext := extended _
  packed := allOld (inheritance p)
  image := image p ∘ e
  old := fun _ => enters p _
  table := fun _ h => (journey.sentence (.via p)
      (StableTest.Width.SameLevel.NextDomain.PureRows.withInfinity fixedPure _ h)).mp
  ask := (journey.relative (.via p) b e).mp

omit [BottomRoom] in
theorem groundAxis {A : F k} : Axis (Store 0) A :=
  fun h w r => h (scene w) ⟨w,r,rfl⟩

end

section
open MahloDomains.Tails (tower)
variable [Charged 0] {n i b : Nat} {Q : Class}
variable [WithComputation]

section
/-! At every effective level, pass the original parameters to the KPM world and
represent that world by a transitive member at the next level. -/
theorem roll [Charged i] [Deep (i+1)] :
    Roll (Store i) (Store (i+1)) (tower 0 0) := by
  intro p h k A b e j g
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨d,c,G,a,v,t,f,η,z⟩ := ReflectionStep.enter u b e j
  let q := ReflectionStep.point u.site a t
  letI : Deep (q.i + 1) := (inferInstance : Deep (u.height+1))
  let h := pass q b.pure η
  obtain ⟨g₀,m₀,u₀⟩ := h.retain Rise.Names.full (ReflectionStep.today u.site a t) b z
  exact f (g _ ⟨upper q,rfl,rfl⟩ h.z g₀ h.image m₀ u₀)

open StableTest.Width.SameLevel.NextDomain (Offering Repeatable Startable Full tailStep baseInitial rosterMove fixedPure)
open StableTest.Rise (Road)
open SetLogic (KP)

theorem cap [Charged i] (r : Offering) (a : Startable) (s : Repeatable)
    (J : Sheet KP) (n : Nat) :
    Roll (Store i) (Road J n) (tower 0 0) := by
  intro p h k B b e j g
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨d,c,G,z,v,t,f,η,x⟩ := ReflectionStep.enter u b e j
  let q := ReflectionStep.point u.site z t
  letI : Charged q.i := (inferInstance : Charged u.height)
  obtain ⟨q',l,⟨y⟩,h',⟨e',x'⟩,m⟩ := a q ⟨_,(ReflectionStep.pointLit u.site z t).typed⟩
    (r (baseInitial q)) (ReflectionStep.today u.site z t) b η x
  apply f
  apply m
  cases n with
  | zero =>
    refine y.obtainAt (p:=ReflectionStep.scene q) (e:=η) (J:=J) rosterMove l fixedPure b.pure h' e' x' ?_
    intro v _ i j
    have t' := ReflectionStep.today u.site z t
    obtain ⟨r₀,m₀,j₀⟩ := i.retain Rise.Names.full t' b x
    exact g v (i.finish t' j) i.z r₀ i.image m₀ j₀
  | succ n =>
    refine y.obtainAt (p:=ReflectionStep.scene q) (e:=η) (J:=Rise.extra) rosterMove l fixedPure b.pure h' e' x' ?_
    intro v m i j
    have t' := ReflectionStep.today u.site z t
    obtain ⟨r₀,m₀,j₀⟩ := i.retain Rise.Names.full t' b x
    exact g v ((tailStep r s).pass (tailStep r s) m (i.finish t' j).proper J n) i.z r₀ i.image m₀ j₀

end

section
/-! With all levels available, representing the current model takes just the next
level each time. The world for finite lists handles the top step. -/
open StableTest.Width.SameLevel.NextDomain (Offering Repeatable Startable)
variable {B : F k}

def UpTo [Book] (i : Nat) := ∀ j ≤ i, Charged j ∧ Deep j

theorem withdraw (b : SetLogic.Matrix B) (h : UpTo i)
    (r : Roll (Store i) Q (tower 0 0)) (t : EndAt Q B (tower i 0)) : Dismiss B := by
  induction i generalizing Q with
  | zero => exact groundAxis (r.opening b t)
  | succ i ih =>
    letI : Charged i := (h i (Nat.le_succ _)).1
    letI : Deep (i+1) := (h _ (Nat.le_refl _)).2
    exact ih (fun j g => h j (Nat.le_succ_of_le g)) roll
      (r.back b (MahloDomains.Tails.matrix i 0) t)

theorem passage (r : Offering) (a : Startable) (s : Repeatable)
    (h : UpTo i) (b : SetLogic.Matrix B) : Stage B (tower i 0) := by
  letI : Charged i := (h _ (Nat.le_refl _)).1
  intro J n t
  exact withdraw b h (cap r a s J n) (Rise.Road.verify b (MahloDomains.Tails.matrix i 0) t)

end

end

end Annotated.Layered.StableTest.HeightTransfer

end

section
set_option maxHeartbeats 540000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (Offering Repeatable Startable)
open Stratification.FiniteBounds (joint limited)
open SetLogic (PR Provable)
open MahloDomains.Tails (Theory tower)
variable {q : PR 2} {k b : Nat}

section
/-! For each externally specified height the count applies directly to the original
judgement derivation. No extra vacant level is needed. -/
def Ports [Book] [Recipes] [WithTrees] [WithComputation] : Prop :=
  Offering ∧ Startable ∧ Repeatable

def Installed (k : Nat) : Prop :=
  letI := ledger k (k+1)
  ∃ r : Recipes, ∃ t : @WithTrees (ledger k (k+1)) r,
    @Ports (ledger k (k+1)) r t inferInstance

theorem arrives (h : Installed k) : Transport k (k+1) (UniverseLevels.Mixed.base k (k+1)) := by
  letI := ledger k (k+1)
  letI : Charged 0 := ⟨Nat.succ_pos k⟩
  obtain ⟨r,t,a,s,l⟩ := h
  letI : Recipes := r
  letI : WithTrees := t
  have u : UpTo k := fun j e => ⟨⟨Nat.lt_succ_of_le e⟩,⟨Nat.add_le_add_right e 2⟩⟩
  unfold UniverseLevels.Mixed.base
  rw [ite_eq_left (Nat.lt_succ_self k)]
  exact ⟨r,t,fun {_} _ g => passage a s l u g⟩

theorem level (h : Installed k) : limited (k+2) q ↔ Provable (Theory k) (PR.WF q) :=
  ((arrives h).landing q).height

theorem jointAt (h : Installed k) (u : k < b) :
    joint (k+2) b q ↔ Provable (Theory k) (PR.WF q) :=
  ⟨fun r => (level h).mp r.project.1,
   fun r => (UniverseLevels.Mixed.oneBudget ((level h).mpr r)).relax (Nat.le_refl _) (show k+1 ≤ b from u)⟩

theorem atThree (h : Installed 1) : joint 3 2 q ↔ Provable (Theory 1) (PR.WF q) :=
  jointAt h (Nat.lt_succ_self 1)

end

section
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds UniverseLevels.Mixed
variable {h : Nat}

section
/-! Relaxing ordinary type theory annotations or raising the bound on effective levels
beyond saturation adds no programs. -/
theorem openTypes (p : Installed k) (u : k < b) :
    boundedIIR (k+2) b q ↔ Provable (Theory k) (PR.WF q) := by
  constructor
  · intro r
    have v := freeBase r
    rw [atFull u] at v
    exact v
  · exact fun r => allowExtra ((jointAt p u).mpr r)

theorem compress (p : Installed k) (u : k < b) (r : boundedIIR (k+2) b q) :
    joint (k+2) (k+1) q :=
  (jointAt p (Nat.lt_succ_self _)).mpr ((openTypes p u).mp r)

theorem measuredSize (p : Installed k) :
    Stratification.FiniteBounds.size (k+2) = o (Theory k) := by
  have h : limited (k+2) = fun q => Provable (Theory k) (PR.WF q) :=
    funext (fun _ => propext (level p))
  unfold Stratification.FiniteBounds.size
  rw [h]
  rfl

theorem measuredJoint (p : Installed k) (u : k < b) :
    measured (joint (k+2) b) = o (Theory k) := by
  have h : joint (k+2) b = fun q => Provable (Theory k) (PR.WF q) :=
    funext (fun _ => propext (jointAt p u))
  rw [h]
  rfl

theorem measuredOpen (p : Installed k) (u : k < b) :
    measured (boundedIIR (k+2) b) = o (Theory k) := by
  have h : boundedIIR (k+2) b = fun q => Provable (Theory k) (PR.WF q) :=
    funext (fun _ => propext (openTypes p u))
  rw [h]
  rfl

end

section
/-! At each bound, a fixed primitive recursive linear order requires both the
indicated height and the indicated number of effective levels. Its exclusion at lower
bounds is independent of how the lists are transported. -/
theorem lines {k : Nat} (v : Provable (Thin.theory k) (PR.WF q)) :
    Provable (Theory k) (PR.WF q) :=
  (steps k q).2.2.1 ((steps k q).2.1 v)

theorem denied (k : Nat) : ¬budget k (UniverseLevels.separator k) := by
  intro p
  obtain ⟨f,h,g⟩ := Increment.includes (UniverseLevels.pureUniform k) (UniverseLevels.separator k)
    ⟨(UniverseLevels.accepted k).1,UniverseLevels.pack (UniverseLevels.sameCode p)⟩
  exact (Ribbon.rel k _ (UniverseLevels.accepted k)).induction 0
    (C:=fun x => PR.holds (UniverseLevels.separator k) (f x) x → False)
    (fun x z l => z _ l (g _ _ l)) (Increment.top (UniverseLevels.uniform k) _ (h 0))

theorem lowerHeight (p : limited h (UniverseLevels.separator k)) : k+2 ≤ h := by
  have e := UniverseLevels.minimum p
  apply Classical.byContradiction
  intro z
  exact denied k ((oneBudget p).relax (Nat.le_refl _) (show h-1 ≤ k by omega)).project.2

theorem cost (p : Installed k) :
    joint h b (UniverseLevels.separator k) ↔ k+2 ≤ h ∧ k+1 ≤ b := by
  constructor
  · intro r
    refine ⟨lowerHeight r.project.1,?_⟩
    apply Classical.byContradiction
    intro u
    exact denied k (r.relax (Nat.le_refl _) (show b ≤ k by omega)).project.2
  · intro v
    exact ((jointAt p (Nat.lt_succ_self _)).mpr (lines (UniverseLevels.accepted k).2)).relax v.1 v.2

theorem strictly (p : Installed k) :
    measured (budget k) < Stratification.FiniteBounds.size (k+2) := by
  rw [measuredSize p]
  exact lt_of_le (UniverseLevels.improves k) (Increment.relation (fun _ => lines))

end

section
/-! The same linear order detects the effective level bound across the reference
theories. -/
open UniverseLevels (External separator)
open IIR.RecursiveMahlo (same_stage)
variable {j : Nat}

theorem liftOuter (d : Provable (External j) (PR.WF q)) (e : j ≤ k) :
    Provable (External k) (PR.WF q) := by
  rcases Nat.eq_or_lt_of_le e with rfl|l
  · exact d
  have r := forward (higher (j:=k) (c:=k) d (by unfold marks; omega))
  rwa [marks,Nat.min_eq_left (Nat.le_succ _)] at r

theorem fromThin (d : Provable (Thin.theory k) (PR.WF q)) (e : k < marks j b) :
    Provable (theory j b) (PR.WF q) := by
  have t (i : Nat) (a : k ≤ i) : Provable (Theory i) (PR.WF q) :=
    (steps i _).2.2.1 ((same_stage i _).mpr (FiniteTarget.step a
      ((same_stage k _).mp ((steps _ _).2.1 d))))
  unfold marks at e
  rcases split j b with ⟨_,s⟩|⟨_,s⟩ <;> rw [s]
  · exact t j (by omega)
  · cases b with
    | zero => omega
    | succ b => exact UniverseLevels.Mixed.below (UniverseLevels.extend (Nat.zero_le _) (fromAd (t b (by omega))))

theorem detected (k j b : Nat) :
    Provable (theory j b) (PR.WF (separator k)) ↔ k < marks j b :=
  ⟨fun p => Nat.lt_of_not_ge (fun a => (UniverseLevels.finalBoundary k).2.1 (liftOuter (forward p) a)),
    fromThin (UniverseLevels.accepted k).2⟩

theorem openCost (p : Installed k) :
    boundedIIR (j+2) b (separator k) ↔ k ≤ j ∧ k < b := by
  constructor
  · intro h
    have z := (detected k j b).mp (freeBase h)
    unfold marks at z
    omega
  · intro h
    exact allowExtra ((cost p).mpr (by omega : k+2 ≤ j+2 ∧ k+1 ≤ b))

end

section
/-! Programs at height k+1 require at most k effective levels. Even with unrestricted
height, k effective levels do not suffice for all programs at height k+2. -/
open UniverseLevels (separator)

theorem boundedCost (p : Installed k) : budget b (separator k) ↔ k+1 ≤ b := by
  constructor
  · intro r
    apply Nat.lt_of_not_ge
    exact fun t => (UniverseLevels.finalBoundary k).2.1 (liftOuter (UniverseLevels.sameCode r) t)
  · intro r
    exact ((cost p).mpr ⟨Nat.le_refl _,r⟩).project.2

theorem heightCost (p : Installed k) : limited h (separator k) ↔ k+2 ≤ h :=
  ⟨lowerHeight,fun t => ((cost p).mpr ⟨t,Nat.le_refl _⟩).project.1⟩

theorem sizeBudget (k : Nat) :
    Stratification.FiniteBounds.size (k+1) ≤ measured (budget k) := by
  apply sup_le
  intro c
  exact le_sup (fun x : LineFor (budget k) => lineType x.val x.property.1.1 x.property.2)
    ⟨_,⟨c.property.1.1,(oneBudget c.property.1.2).project.2⟩,c.property.2⟩

theorem ascending (p : Installed k) :
    Stratification.FiniteBounds.size (k+1) < Stratification.FiniteBounds.size (k+2) ∧
    measured (budget k) < measured (budget (k+1)) :=
  ⟨le_lt (sizeBudget k) (strictly p),lt_of_le (strictly p) (sizeBudget (k+1))⟩

theorem noRecode {t : PR 2} (c : SetLogic.Line.Strict (PR.holds t)) (e : budget k t) :
    ¬ Tracks (PR.holds (separator k)) (PR.holds t) := by
  obtain ⟨f,u,g⟩ := Increment.includes (UniverseLevels.pureUniform k) t ⟨c,UniverseLevels.pack (UniverseLevels.sameCode e)⟩
  exact noStep (Ribbon.rel k _ (UniverseLevels.accepted k)) f
    (fun x => Increment.top _ _ (u x)) g

end

end

section
/-! Instantiate the derivation trees, logic of finite lists and tables. For the two
kinds of old domains it remains to transport the requested finite list with its actual
parameters. -/
open scoped Annotated.Layered.Nova.Paid
open Annotated.Layered.Nova.Upper

def First := ∀ [Book] [Recipes] [WithTrees] [WithComputation] [Charged 0], Startable
def Again := ∀ [Book] [Recipes] [WithTrees] [WithComputation] [Charged 0], Repeatable

theorem install (start : First) (again : Again) (k : Nat) : Installed k := by
  letI := ledger k (k+1)
  letI : Charged 0 := ⟨Nat.succ_pos k⟩
  exact ⟨topRecipes,available,Tableau.offerAll,@start _ _ _ _ _,@again _ _ _ _ _⟩

theorem stages (start : First) (again : Again) (k : Nat) :
    Transport k (k+1) (UniverseLevels.Mixed.base k (k+1)) :=
  arrives (install start again k)

theorem levels (start : First) (again : Again) (k : Nat) (q : PR 2) :
    limited (k+2) q ↔ Provable (Theory k) (PR.WF q) :=
  level (install start again k)

end

end Annotated.Layered.StableTest.HeightTransfer

end
