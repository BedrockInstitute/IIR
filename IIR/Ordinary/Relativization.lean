module

public import IIR.Ordinary.Quantifiers

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3600
set_option maxHeartbeats 600000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Annotated.Write hiding U
open Annotated.Layered.Script Place Guard
open Canopy (Recipes WithTrees)
open ObjectTrees (FamilyOf)

section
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
/-! Extract one small letter for each edge of the old list, avoiding any prior coding
of all large names. -/
def priorGrid (i : Nat) (M N : Room X) (π : Place.Row X) :=
  Annotated.Layered.Mahlo.VTree.Guard.values i (family i M.pt) N (forwards N π (words i M))

omit [Book] [WithW] [Deep i] [WithTrees] [Annotated.Layered.Zero.Up i] [BottomRoom] in
theorem priorMove (i : Nat) (M N : Room X) (π : Place.Row X) (m : Y → X) :
    priorGrid i M N π ∘ m = priorGrid i (M.to m) (N.to m) (π ∘ m) := by
  unfold priorGrid
  rw [valueMove]
  rfl

variable (u : Library E i M p V A J B d) (e : View E i i M N π)
include u e

theorem onBranch (a₀ : TermAt E a (roster i (localNames i M) p))
    (b₀ : TermAt E b (Ix i (localNames i M) (owner i (localNames i M) p a))) :
    ∃ t, TermAt E t (Press.small i V A J) ∧
      Guard.Equivalent E N (Place.right (tracks i M N π V A J B) t)
        (visible i (localNames i M) (priorGrid i M N π) (owner i (localNames i M) p a) b) := by
  obtain ⟨v,v₀,eq⟩ := u.letters.lamp (.refl E) a₀ b₀
  refine ⟨_,u.image v₀,?_⟩
  intro Y L m w r w₀
  let h := (u.holds e v₀).reads r w₀
  let k := ((Guard.read e).pull r).guardEq (eq.first.pull r) (eq.second.pull r) (eq.pull r) w₀
  exact h.trans ⟨fun l => l.byEq k,fun l => l.byEq k.rev⟩

end

section
/-! Each original name on the given list has a small representative along every open
projection. -/
variable (u : Library E i M p V A J B d) (e : View E i i M N π)
include u e

theorem prepared :
    Prepared E i V A (Press.small i V A J) (Press.expand i M V A J B) N
      (localNames i M) (priorGrid i M N π) p := by
  refine ⟨u.names,u.after,?_⟩
  intro Y L m a r a₀ c
  let k := placement u.program e
  let t := Orchard.listed (k.big.syntaxTy.wk r) (u.names.pull r) a₀
  refine (k.pull r).furnish t ⟨u.sees r a₀,?_,?_⟩
  · intro Z K n b j b₀
    let f := r.comp j
    have l := onBranch (u.pull f) (e.pull f) (a₀.pull j) b₀
    obtain ⟨z,z₀,q⟩ := l
    refine ⟨z,z₀,?_⟩
    rw [valueMove,Press.expandMove,hiMove,valueMove,Press.expandMove]
    exact q
  · intro Z K n b j b₀
    exact c j b₀

theorem original (x₀ : TermAt E x (Name i (localNames i M)))
    (a : Seed E i (Name i (localNames i M)) p x) :
    Recorded E i V A (Press.small i V A J) (Press.expand i M V A J B) N
      (localNames i M) (priorGrid i M N π) x :=
  (placement u.program e).recover (prepared u e) x₀ a

end

end

section
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y u v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}
variable {p q : Obj X} {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}

section
/-! All small trees together represent a transitive set in the large domain. Its child
names arise from branches of the given trees. -/
variable {t : Obj X}

def envelope (i : Nat) (F V A T R t : Obj X) :=
  plainFamily i F t (tree i V A T) (unroll i F V A T R)

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

variable (h : Lit E F N G t)
include h

theorem wraps : Shows E i i F N G (tree i V A T) (unrestricted i)
    (unroll i F V A T R) (envelope i F V A T R t) :=
  let k := u₀.small.syntaxAt
  u₀.big.entire h (treeAt k.content k.syntaxTy)
    (unrollAt k.content k.syntaxTy u₀.big.syntaxTy u₀.maps)

theorem into (x₀ : TermAt E x (tree i V A T)) (w₀ : Here E N w) :
    Has E (VTree.member i i F N G (scene i F V A T R x) (envelope i F V A T R t)) w :=
  (u₀.wraps h).put u₀.big w₀ x₀ (yesAt _ _ _)

theorem among (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (e : Recorded E i V A T R N F G x) :
    Has E (VTree.member i i F N G x (envelope i F V A T R t)) w := by
  obtain ⟨a,a₀,z⟩ := e
  exact (u₀.wraps h).enter u₀.big x₀ w₀ a₀ (yesAt _ _ _) (z (.refl _) w₀)

theorem transitive (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w)
    (k : Has E (VTree.member i i F N G y (envelope i F V A T R t)) w)
    (e : Has E (VTree.member i i F N G x y) w) :
    Has E (VTree.member i i F N G x (envelope i F V A T R t)) w := by
  let d := u₀.wraps h
  let b := u₀.big
  let c := b.memberAt x₀ d.code
  refine d.casesAt b y₀ w₀ c k ?_
  intro Y L m v r f v₀ i₀ r₀ _ j
  let u := u₀.pull f
  let p := (b.memberAt x₀ y₀).move f (w₀.pull f) v₀ i₀ (e.pull f)
  let z := u.big.changeSet (x₀.pull f) (y₀.pull f) (u.imageAt r₀) v₀ j p
  refine u.fromSon r₀ (x₀.pull f) v₀ (c.pull f) z ?_
  intro Z K n w' a g w'₀ _ a₀ _ x'
  let q := f.comp g
  let l := u₀.pull q
  let a₁ := sonAt l.small.syntaxAt.content l.small.syntaxAt.syntaxTy (r₀.pull g) a₀
  exact (d.pull q).enter l.big (x₀.pull q) w'₀ a₁ (yesAt _ _ _) x'

end Placing

end

section
/-! Present this transitive domain over any field admitting further projections. The
original parameters are restricted to names on the list. -/
variable {t : Obj X} {k : Nat} {ρ : Fin k → Obj X}

omit [Book] in
theorem unrollShift (i : Nat) (F V A T R : Obj X) (m : Y → X) :
    unroll i F V A T R ∘ m = unroll i (F ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m) := rfl

omit [Book] in
theorem sceneShift (i : Nat) (F V A T R x : Obj X) (m : Y → X) :
    scene i F V A T R x ∘ m =
      scene i (F ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m) (x ∘ m) := by
  unfold scene
  rw [← unrollShift]
  rfl

omit [Book] in
theorem envelopeShift (i : Nat) (F V A T R t : Obj X) (m : Y → X) :
    envelope i F V A T R t ∘ m =
      envelope i (F ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m) (t ∘ m) := by
  unfold envelope
  rw [← unrollShift]
  rfl

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem zipped (h : Lit E F N G t) (g : Bounded.Env E i F ρ)
    (a : ∀ j, Recorded E i V A T R N F G (ρ j)) :
    Outer.TransitiveDomain E i i F N G (envelope i F V A T R t) ρ := by
  refine ⟨(u₀.wraps h).code,?_,?_⟩
  · intro Y L m v r v₀ j
    obtain ⟨q,q₀,p⟩ := a j
    exact ((u₀.wraps h).pull r).enter (u₀.big.pull r) ((g j).pull r) v₀ (q₀.pull r)
      (yesAt _ _ _) (p r v₀)
  · intro Y L m v x y r v₀ x₀ y₀
    rw [envelopeShift]
    exact (u₀.pull r).transitive (h.pull r) x₀ y₀ v₀

end Placing

theorem litTop [Deep i] [WithTrees] [BottomRoom] (e : View E i i M N π) :
    Lit E (localNames i M) N (priorGrid i M N π) (Outer.topGate i M) :=
  by
  refine ⟨Guard.vacantAt (Guard.along e).syntaxTy,?_⟩
  change Place.Everywhere E N (Guard.formula i (family i M.pt) N
    (forwards N π (words i M)) (Guard.vacant i (family i M.pt)))
  exact Guard.trueEverywhere (Guard.along e)

end

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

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

section
/-! The two domains of names share a field, its positions and its open arrows. Each
has its own range of quantification. -/
abbrev Large (w : World) := {x : Obj w.X // TermAt w.base x (Name w.i w.F)}
abbrev Args (w : World) (k : Nat) := Fin k → Large w

def image (w : World) (x : w.D) : Large w :=
  ⟨_,w.placement.imageAt x.property⟩

def sent : {w v : World} → Step w v → Large w → Large v
  | _, _, .stay _, x => x
  | _, _, .comp a b, x => sent b (sent a x)
  | _, _, .along _ r _ _, x => ⟨_,x.property.pull r⟩

def stage : Frame where
  World := World
  D := Large
  Map := Step
  stay := .stay _
  comp := .comp
  send := sent
  here _ := rfl
  path _ _ _ := rfl
  stop := World.endAt
  keep := pass
  seed w := image w w.seed

theorem imageMove (a : Step w v) (x : w.D) : sent a (image w x) = image v (send a x) := by
  induction a with
  | stay => rfl
  | comp c d h k => exact (congrArg (sent d) (h x)).trans (k _)
  | along w r z b => exact Subtype.ext (sceneShift w.i w.F w.V w.A w.T w.R x.val _)

def past (w : World) {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (z : Here L (w.room.to m) t) (x : Large w) :
    Large (w.after r z) := ⟨_,x.property.pull r⟩

omit [WithTrees]
  [WithW] in
theorem direct (a : Step w v)
    (P : (v : World) → (Large w → Large v) → Prop)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t → P (w.after r u) (past w r u)) : P v (sent a) := by
  induction a with
  | stay w => exact h (GeneralIIR.Tight.Section.Arrow.refl _) w.here (w.site.stay (GeneralIIR.Tight.Section.Arrow.refl _) w.here)
  | along w r z e => exact h r z e
  | @comp w v u a b k l =>
    refine k (fun v f => ∀ {u : World} (g : Large v → Large u),
      (∀ (R : (t : World) → (Large v → Large t) → Prop),
        (∀ {Y : Type} {L : Base Y} {m : Y → v.X} {t : Obj Y}
          (r : Arrow L v.base m) (z : Here L (v.room.to m) t),
          Way L (v.room.to m) (v.term ∘ m) t → R (v.after r z) (past v r z)) →
        R u g) → P u (g ∘ f)) ?_ (sent b) l
    intro Y L m t r z e u g i
    apply i (fun u g => P u (g ∘ past w r z))
    intro Z K n f d f₀ j
    exact h (r.comp d) f₀
      (w.site.chain (r.comp d) (w.here.pull (r.comp d)) (z.pull d) f₀ (e.pull d) j)

end

section
variable {ρ σ : Args w k} {x y z : Large w}

section
/-! Use the clauses for denial and conjunction to preserve the reading of bounded
formulas when quantifiers range over the large domain. -/
def values (w : World) (ρ : Args w k) : Fin k → Obj w.X := fun z => (ρ z).val
omit [WithTrees]
  [WithW] in
theorem valuesAt (w : World) (ρ : Args w k) :
    Bounded.Env w.base w.i w.F (values w ρ) := fun t => (ρ t).property

def move (a : Step w v) (ρ : Args w k) : Args v k := fun t => sent a (ρ t)
def test (w : World) (A : Code k) (ρ : Args w k) :=
  Bounded.val w.i w.i w.F w.room w.big A (values w ρ)
abbrev reads (w : World) (A : Code k) (ρ : Args w k) := w.sees (test w A ρ)

omit [WithW] in
theorem fixed (w : World) (A : Code k) (ρ : Args w k) :
    Fixed w.base w.room w.i (test w A ρ) :=
  (Bounded.semantics w.placement.big A).point (valuesAt w ρ)

omit [WithTrees]
  [WithW] in
theorem rolled {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (z : Here L (w.room.to m) t)
    (e : Way L (w.room.to m) (w.term ∘ m) t) (A : Code k) (ρ : Args w k) :
    test w A ρ ∘ m = test (w.after r z) A (move (Step.along w r z e) ρ) :=
  Bounded.shiftVal (i:=w.i) (j:=w.i) (F:=w.F) (M:=w.room) (D₀:=w.big) A (values w ρ) m

omit [WithW] in
theorem pushed (A : Code k) (a : Step w v) (h : reads w A ρ) :
    reads v A (move a ρ) := by
  induction a with
  | stay => exact h
  | comp _ _ g k => exact k (g h)
  | along w r z e =>
    unfold reads
    rw [← rolled]
    exact (fixed w A ρ).move r (w.here.pull r) z e (h.pull r)
omit [WithW] in
theorem contradicted (w : World) (A : Code k) (ρ : Args w k)
    (h : reads w (.deny A) ρ) (p : reads w A ρ) : w.endAt :=
  w.site.against (fixed w A ρ).typed w.here h p

omit [WithW] in
theorem absence (w : World) (A : Code k) (ρ : Args w k) :
    reads w (.deny A) ρ ↔
      ∀ {v : World} (a : Step w v), reads v A (move a ρ) → v.endAt := by
  constructor
  · intro p v a h
    exact contradicted v A _ (pushed _ a p) h
  · intro f
    refine w.site.dismiss (fixed w A ρ).typed w.here ?_
    intro Y L m t r z e h
    change Has L (test w A ρ ∘ m) t at h
    rw [rolled r z e] at h
    exact f (.along w r z e) h

omit [WithW] in
theorem restore (A : Code k) (ρ : Args w k)
    (e : ∀ {v : World} (a : Step w v),
      (∀ {u : World} (b : Step v u), reads u A (move b (move a ρ)) → u.endAt) → v.endAt) :
    reads w A ρ :=
  (fixed w A ρ).extract w.here
    ((absence w (.deny A) ρ).mpr fun a h => e a ((absence _ A _).mp h))
def truth (A : Code k) : stage.Truth k where
  atW := fun {w} ρ => reads w A ρ
  push := fun {_ _} a {_} h => pushed A a h
  stable := fun {_ _} h => restore A _ h

omit [WithTrees]
  [WithW] in
theorem valuesCons (x : Large w) (ρ : Args w k) :
    values w (cons x ρ) = cons x.val (values w ρ) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem notAt (A : Code k) :
    truth (.deny A) = (truth A).deny :=
  Frame.Truth.equal fun ρ => absence _ A ρ

theorem bothAt (A B : Code k) :
    truth (.meet A B) = (truth A).meet (truth B) :=
  Frame.Truth.equal (fun {w : World} ρ => paired (fixed w A ρ) (fixed w B ρ) (World.here w))

def condition (d : Fin k) (A : Code (k+1)) := Code.meet (.mem 0 d.succ) A

end

section
/-! Challenge an existential over large names and interpret its bounded matrix. -/
open Place.AddressClosure.LocalFields.LocalTruth

def blank : stage.Truth 1 where
  atW := fun {_} _ => True
  push := fun {_ _} _ {_} _ => trivial
  stable := fun {_ _} _ => trivial

def diagram : Diagram stage := ⟨truth (.mem 0 1),blank⟩
abbrev At (w : World) (ρ : Args w k) (A : SetLogic.F k) :=
  diagram.Holds (w:=w) ρ A

omit [WithW] in
theorem witness (d : Fin k) (A : Code (k+1)) (x : Large w)
    (h : reads w (condition d A) (cons x ρ)) : reads w (.seek d A) ρ := by
  let t := (paired (fixed w (.mem 0 d.succ) (cons x ρ)) (fixed w A (cons x ρ)) w.here).mp h
  refine Meant.item (C₀:=A) (d:=d) w.placement.big (valuesAt w ρ) w.here x.property t.1 ?_
  rw [← valuesCons]
  exact t.2

omit [WithW] in
theorem useChild (d : Fin k) (A : Code (k+1))
    (h : reads w (.seek d A) ρ)
    (g : ∀ {v : World} (a : Step w v) (x : Large v),
      reads v (condition d A) (cons x (move a ρ)) → v.endAt) : w.endAt := by
  refine Meant.choose (C₀:=A) (d:=d) h w.placement.big (valuesAt w ρ) w.here w.site.stopped ?_
  intro Y L m v x r v₀ l x₀ y₀ b
  let u := w.after r v₀
  let a := Step.along w r v₀ l
  let t : Large u := ⟨x,x₀⟩
  let σ := cons t (move a ρ)
  apply g a t
  refine (paired (fixed u (.mem 0 d.succ) σ) (fixed u A σ) v₀).mpr ⟨y₀,?_⟩
  unfold test σ
  rw [valuesCons]
  exact b

theorem seekAt (d : Fin k) (A : Code (k+1)) :
    truth (.seek d A) = (truth (condition d A)).someAt := by
  apply Frame.Truth.equal
  intro w ρ
  constructor
  · intro h v a k₀
    exact useChild d A (w:=v) (ρ:=move a ρ) (pushed _ a h)
      (fun b x e => k₀ b x (Step.stay _) e)
  · intro h
    refine restore (.seek d A) ρ ?_
    intro v a e
    apply h a
    intro u b x o c jh
    have r := Frame.insert (M:=stage) c (stage.move b (stage.move a ρ)) x
    rw [r] at jh
    exact e (.comp b c) (witness d A _ jh)

theorem interpretation (A : Code k) :
    diagram.val (formula A) = truth A := by
  induction A with
  | mem x y => rfl
  | deny t h => rw [formula,Diagram.opposite,h,notAt]
  | meet t u h g => rw [formula,Diagram.val,h,g,bothAt]
  | seek y t h =>
    rw [formula,SetLogic.bex,Diagram.val,Diagram.val,h,seekAt,condition,bothAt]
    rfl

theorem matrixAt (w : World) (ρ : Args w k) (A : Code k) :
    At w ρ (formula A) ↔ reads w A ρ := by
  unfold At Diagram.Holds
  rw [interpretation]
  rfl

end

section
open StableTest.Rise (Extends Equal Part ClosedUnder Same Local)
open SetLogic (F Pure neg ren restrict up ball bex)

section
/-! Establish extensionality for large names. Quantification over small and large
names follows the same chain of composable open arrows. -/
abbrev belongs (w : World) (x y : Large w) :=
  w.sees (VTree.member w.i w.i w.F w.room w.big x.val y.val)
abbrev related (w : World) (x y : Large w) :=
  w.sees (VTree.similar w.i w.i w.F w.room w.big x.val y.val)

theorem extent (w : World) (x y : Large w) :
    related w x y ↔ Equal diagram (w:=w) x y := by
  rw [related,World.sees,w.placement.big.extension x.property y.property w.here]
  constructor
  · intro h
    have m {v : World} (a : Step w v) (z : Large v) :
        belongs v z (sent a x) ↔ belongs v z (sent a y) := by
      revert z
      refine direct a (fun v f => ∀ z : Large v, belongs v z (f x) ↔ belongs v z (f y)) ?_
      intro Y L m t r t₀ l z
      exact h r t₀ l z.property
    exact ⟨fun _ a z => (m a z).mp,fun _ a z => (m a z).mpr⟩
  · intro h Y L m t z r t₀ l z₀
    let a := Step.along w r t₀ l
    let y : Large (w.after r t₀) := ⟨z,z₀⟩
    exact ⟨h.1 a y,h.2 a y⟩

theorem extension (w : World) : Extends diagram w := by
  intro (v : World) _ x y z e h
  exact v.placement.big.changeMember x.property y.property z.property v.here
    ((extent v x y).mpr e) h

theorem change {A : F (n+1)} {σ : Args w n} (g : Pure A) (h : related w x y) :
    At w (cons x σ) A ↔ At w (cons y σ) A := by
  refine Same.invariant (extension w) ?_ g
  intro j
  cases j using Fin.cases with
  | zero => exact (extent w x y).mp h
  | succ i => exact Equal.refl _ _

end

section
/-! Eliminate membership in the large domain locally using small tree representatives.
The conclusion here is stopping under denial of every representative supplied later. -/
def Home (w : World) (z : Large w) : Prop :=
  ∃ t, Lit w.base w.F w.room w.big t ∧
    z.val = envelope w.i w.F w.V w.A w.T w.R t

namespace Home

omit [WithTrees]
  [WithW] in
theorem next (h : Home w z) (a : Step w v) : Home v (sent a z) := by
  induction a with
  | stay => exact h
  | comp _ _ j k => exact k (j h)
  | along w r v₀ _ =>
    obtain ⟨t,b,e⟩ := h
    refine ⟨_,b.pull r,?_⟩
    exact (congrArg (fun f => f ∘ _) e).trans
      (envelopeShift w.i w.F w.V w.A w.T w.R t _)

theorem hits (h : Home w z) (x : w.D) : belongs w (image w x) z := by
  obtain ⟨t,b,e⟩ := h
  unfold belongs
  rw [e]
  exact w.placement.into b x.property w.here

theorem cover (h : Home w z) (q : belongs w x z)
    (f : ∀ {v : World} (a : Step w v) (y : v.D),
      related v (sent a x) (image v y) → v.endAt) : w.endAt := by
  obtain ⟨t,b,e⟩ := h
  unfold belongs at q
  rw [e] at q
  refine (w.placement.wraps b).casesAt w.placement.big x.property w.here w.site.stopped q ?_
  intro Y L m v y a v₀ k y₀ _ j
  rw [unrollShift] at j
  exact f (.along w a v₀ k) ⟨_,y₀⟩ j

theorem under (h : Home w z) (u : belongs w y z) (b : belongs w x y) :
    belongs w x z := by
  obtain ⟨t,c,e⟩ := h
  unfold belongs at u ⊢
  rw [e] at u ⊢
  exact w.placement.transitive c x.property y.property w.here u b

theorem closed (h : Home w z) : ClosedUnder diagram (w:=w) z := by
  intro (v : World) a t e (u : World) b s y₀
  refine ((h.next a).next b).under (x:=s) (y:=sent b t) ?_ y₀
  exact Diagram.ship (d:=diagram) b e

end Home

end

section
/-! Aligned environments may place the domain parameter in any coordinate. Open
changes of base preserve the direction of interpretation. -/
variable {r : Fin k → Fin n} {d : Fin n}
variable {A A' : F k} {C C' : F n}

structure Align (w : World) (d : Fin n) (r : Fin k → Fin n)
    (ρ : w.args k) (σ : Args w n) : Prop where
  home : Home w (σ d)
  entries : ∀ j, σ (r j) = image w (ρ j)

variable {δ : w.args k} {τ : Args w n}

theorem Align.next (p : Align w d r δ τ) (a : Step w v) :
    Align v d r (SmallNames.move a δ) (move a τ) :=
  ⟨p.home.next a,fun j => (congrArg (sent a) (p.entries j)).trans (imageMove a (δ j))⟩

theorem Align.body (p : Align w d r δ τ) (x : w.D) :
    Align w d.succ (up r) (cons x δ) (cons (image w x) τ) := by
  refine ⟨p.home,?_⟩
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact p.entries j

def Matches (d : Fin n) (r : Fin k → Fin n) (A : F k) (C : F n) : Prop :=
  ∀ ⦃w : World⦄ ⦃δ : w.args k⦄ ⦃τ : Args w n⦄,
    Align w d r δ τ → (SmallNames.At w δ A ↔ At w τ C)

theorem Matches.atom (j l : Fin k) : Matches d r (.mem j l) (.mem (r j) (r l)) := by
  intro w δ τ p
  change inside w (δ j) (δ l) ↔ belongs w (τ (r j)) (τ (r l))
  rw [p.entries,p.entries]
  exact w.placement.occurs (δ j).property (δ l).property w.here

theorem Matches.deny (h : Matches d r A C) : Matches d r (neg A) (neg C) := by
  intro w δ τ p
  unfold SmallNames.At At Diagram.Holds
  rw [Diagram.opposite,Diagram.opposite]
  exact ⟨fun g {_} a x => g a ((h (p.next a)).mpr x),
    fun g {_} a x => g a ((h (p.next a)).mp x)⟩

theorem Matches.both (p : Matches d r A C) (q : Matches d r A' C') :
    Matches d r (.and A A') (.and C C') :=
  fun _ _ _ h => and_congr (p h) (q h)

theorem Matches.either (p : Matches d r A C) (q : Matches d r A' C') :
    Matches d r (.or A A') (.or C C') := by
  simpa only [SetLogic.neg,SetLogic.neg_neg] using Matches.deny (Matches.both (Matches.deny p) (Matches.deny q))

end

end

end

end Annotated.Layered.Mahlo.VTree.SmallNames.Gallery
