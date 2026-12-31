module

public import IIR.Ordinary.Types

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
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y u v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}

section
/-! Read branches in both directions. When extracting a child, the argument may
continue with a stable conclusion at any successor. -/
variable {p q : Obj X} {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}
namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀
variable (x₀ : TermAt E x (tree i V A T))
include x₀

theorem imageAt : TermAt E (scene i F V A T R x) (Name i F) :=
  sceneAt u₀.small.syntaxAt.content u₀.small.syntaxAt.syntaxTy u₀.big.syntaxTy u₀.maps x₀

theorem agreesAt (w₀ : Here E N w) :
    Has E (VTree.similar i i F N G (scene i F V A T R x) (outlined i F V A T R x)) w :=
  let u := u₀.big
  (u.linkedVia u.computeAt (u₀.imageAt x₀) (u₀.showsAt x₀).code
    (u₀.showsAt x₀).code w₀ (outlines u₀.small.syntaxAt.content
      u₀.small.syntaxAt.syntaxTy u.syntaxTy u₀.maps x₀)).mpr (u.self (u₀.showsAt x₀).code w₀)

theorem imageChild (a₀ : TermAt E a (area i V A T x)) :
    EqAt E (Script.call (area i V A T x) (Name i F) (offspring i F V A T R x) a)
      (scene i F V A T R (son i V A T x a)) (Name i F) :=
  let h := u₀.small.syntaxAt.content
  let k := u₀.small.syntaxAt.syntaxTy
  chainBeta (areaAt h k x₀) (treeAt h k) u₀.big.namesTy
    (unrollAt h k u₀.big.syntaxTy u₀.maps) (sonsAt h k x₀) a₀

theorem atSon (w₀ : Here E N w) (a₀ : TermAt E a (area i V A T x))
    (on₀ : Has E (Place.right (hi G T F R) (door i V A T x a)) w) :
    Has E (VTree.member i i F N G (scene i F V A T R (son i V A T x a))
      (scene i F V A T R x)) w := by
  let o := u₀.big
  let u := u₀.showsAt x₀
  let t := u₀.imageChild x₀ a₀
  exact o.changeSet t.second u.code (u₀.imageAt x₀) w₀
    (o.sym (u₀.imageAt x₀) u.code w₀ (u₀.agreesAt x₀ w₀))
    (u.enter o t.second w₀ a₀ on₀ (o.conform t.second t.first w₀ t.rev))

theorem fromSon {Q : Place.Row X} (y₀ : TermAt E y (Name i F)) (w₀ : Here E N w)
    (q : Fixed E N l Q)
    (a₁ : Has E (VTree.member i i F N G y (scene i F V A T R x)) w)
    (b₁ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y},
      Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      TermAt L a (area i V A T x ∘ m) →
      Has L (Place.right (hi G T F R ∘ m)
        (door i (V ∘ m) (A ∘ m) (T ∘ m) (x ∘ m) a)) v →
      Has L (VTree.similar i i (F ∘ m) (N.to m) (G ∘ m) (y ∘ m)
        (scene i (F ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m)
          (son i (V ∘ m) (A ∘ m) (T ∘ m) (x ∘ m) a))) v →
      Has L (Q ∘ m) v) : Has E Q w := by
  let o := u₀.big
  let d := u₀.showsAt x₀
  let u := o.changeSet y₀ (u₀.imageAt x₀) d.code w₀ (u₀.agreesAt x₀ w₀) a₁
  refine d.casesAt o y₀ w₀ q u ?_
  intro Y L m v a r v₀ p a₀ g₀ t₀
  let z := (u₀.pull r).imageChild (x₀.pull r) a₀
  let b := o.pull r
  exact b₁ r v₀ p a₀ g₀ (b.trans (y₀.pull r) z.first z.second v₀ t₀
    (b.conform z.first z.second v₀ z))

end Placing

end

section
/-! Fix a table of comparisons indexed by branches. Two-way comparison of children in
open contexts turns one direction of the cover into inclusion of members. -/
variable {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}
variable {C : Place.Matrix X}

def Attached (E : Base X) (i : Nat) (V A T R : Obj X) (N : Room X)
    (F : Obj X) (G : Grid X) (x y : Obj X) (C : Place.Matrix X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a b : Obj Y}, Arrow L E m →
    Here L (N.to m) v → TermAt L a (area i V A T x ∘ m) → TermAt L b (area i V A T y ∘ m) →
    (Has L (Place.right (Place.slice (C ∘ m) a) b) v ↔
      Has L (VTree.similar i i (F ∘ m) (N.to m) (G ∘ m)
        (scene i (F ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m)
          (son i (V ∘ m) (A ∘ m) (T ∘ m) (x ∘ m) a))
        (scene i (F ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m)
          (son i (V ∘ m) (A ∘ m) (T ∘ m) (y ∘ m) b))) v)

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

variable (x₀ : TermAt E x (tree i V A T)) (y₀ : TermAt E y (tree i V A T))
    (p : Place.Table E N i i (area i V A T x) (area i V A T y)
      (lights i V A T (hi G T F R) x) (lights i V A T (hi G T F R) y) C)
    (t : Attached E i V A T R N F G x y C)
include x₀ y₀ p t

omit p in
theorem turn : Attached E i V A T R N F G y x (Place.turn C) := by
  intro Y L m v a b r v₀ a₀ b₀
  let u := u₀.pull r
  let h := u.small.syntaxAt.content
  let k := u.small.syntaxAt.syntaxTy
  let w := u.imageAt (sonAt h k (x₀.pull r) b₀)
  let z := u.imageAt (sonAt h k (y₀.pull r) a₀)
  exact (t r v₀ b₀ a₀).trans ⟨u.big.sym w z v₀, u.big.sym z w v₀⟩

theorem pass (w₀ : Here E N w)
    (a₁ : Has E (coversEach i N (area i V A T x) (area i V A T y)
      (lights i V A T (hi G T F R) x) (lights i V A T (hi G T F R) y) C) w)
    (z₀ : TermAt E z (Name i F))
    (a₂ : Has E (VTree.member i i F N G z (scene i F V A T R x)) w) :
    Has E (VTree.member i i F N G z (scene i F V A T R y)) w := by
  let h := u₀.big.memberAt z₀ (u₀.imageAt y₀)
  refine u₀.fromSon x₀ z₀ w₀ h a₂ ?_
  intro Y L m v a r v₀ q a₀ g₀ j
  let e := p.cover.move r (w₀.pull r) v₀ q (a₁.pull r)
  refine (p.pull r).proceed (h.pull r) v₀ e a₀ g₀ ?_
  intro Z K n v' b l v'₀ q₁ b₀ g₁ j₁
  let f := r.comp l
  let u := u₀.pull f
  let x' := (u₀.pull r).imageChild (x₀.pull r) a₀
  let y' := u.imageChild (y₀.pull f) b₀
  let j' := ((u₀.pull r).big.similarAt (z₀.pull r) x'.second).move l (v₀.pull l) v'₀ q₁ (j.pull l)
  let k := u.big.trans (z₀.pull f) (x'.second.pull l) y'.second v'₀ j'
    ((t f v'₀ (a₀.pull l) b₀).mp j₁)
  exact u.big.changeMember y'.second (z₀.pull f) (u.imageAt (y₀.pull f)) v'₀
    (u.big.sym (z₀.pull f) y'.second v'₀ k) (u.atSon (y₀.pull f) v'₀ b₀ g₁)

theorem write (w₀ : Here E N w)
    (a₁ : Has E (VTree.similar i i F N G (scene i F V A T R x) (scene i F V A T R y)) w) :
    Has E (coversEach i N (area i V A T x) (area i V A T y)
      (lights i V A T (hi G T F R) x) (lights i V A T (hi G T F R) y) C) w := by
  refine p.write w₀ ?_
  intro Y L m v a r v₀ q a₀ g₀
  let u := u₀.pull r
  let z := (u.imageChild (x₀.pull r) a₀).second
  let e := ((u₀.big.extension (u₀.imageAt x₀) (u₀.imageAt y₀) w₀).mp a₁ r v₀ q z).mp
    (u.atSon (x₀.pull r) v₀ a₀ g₀)
  refine u.fromSon (y₀.pull r) z v₀ ((p.pull r).any a₀) e ?_
  intro Z K n v' b l v'₀ _ b₀ g₁ j₁
  let f := r.comp l
  exact (p.pull f).chooseAt v'₀ (a₀.pull l) b₀ g₁ ((t f v'₀ (a₀.pull l) b₀).mpr j₁)

end Placing

end

section
variable {p q : Obj X} {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}

/-! Agreement at every child yields both directions of the equality test at the
parent. -/
namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem exchange (x₀ : TermAt E x (tree i V A T)) (y₀ : TermAt E y (tree i V A T))
    (w₀ : Here E N w)
    (t : Attached E i V A T R N F G x y (pairs i V A T s (hi G T F R) x y)) :
    Has E (similar i V A T s (hi G T F R) x y) w ↔
    Has E (VTree.similar i i F N G (scene i F V A T R x) (scene i F V A T R y)) w := by
  let p := table u₀.small x₀ y₀
  let eq := (matchesAt u₀.small x₀ y₀ w₀).trans (p.bothWays w₀)
  have b : Attached E i V A T R N F G y x (Place.turn (pairs i V A T s (hi G T F R) x y)) := u₀.turn x₀ y₀ t
  refine eq.trans ⟨?_,?_⟩
  · intro d
    refine (u₀.big.extension (u₀.imageAt x₀) (u₀.imageAt y₀) w₀).mpr ?_
    intro Y L m v z r v₀ l z₀
    let u := u₀.pull r
    let a := (p.cover.move r (w₀.pull r) v₀ l (d.1.pull r))
    let j := (p.switch.cover.move r (w₀.pull r) v₀ l (d.2.pull r))
    exact ⟨u.pass (x₀.pull r) (y₀.pull r) (p.pull r) (fun z => t (r.comp z)) v₀ a z₀,
           u.pass (y₀.pull r) (x₀.pull r) (p.switch.pull r) (fun z => b (r.comp z)) v₀ j z₀⟩
  · intro d
    exact ⟨u₀.write x₀ y₀ p t w₀ d,u₀.write y₀ x₀ p.switch b w₀
      (u₀.big.sym (u₀.imageAt x₀) (u₀.imageAt y₀) w₀ d)⟩

end Placing

section
/-! The comparison motive quantifies only over a second small tree and an existing
position at the current level. Large names occur in it solely through decoding. -/
def SameRead (E : Base X) (i : Nat) (V A T R : Obj X) (s : Press.Ops X)
    (N : Room X) (F : Obj X) (G : Grid X) (x y : Obj X) : Prop :=
  Guard.Equivalent E N (similar i V A T s (hi G T F R) x y)
    (VTree.similar i i F N G (scene i F V A T R x) (scene i F V A T R y))

def Aligned (E : Base X) (i : Nat) (V A T R : Obj X) (s : Press.Ops X)
    (N : Room X) (F : Obj X) (G : Grid X) (x : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃y : Obj Y⦄,
    Arrow L E m → TermAt L y (tree i V A T ∘ m) →
    SameRead L i (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m) (s.to m)
      (N.to m) (F ∘ m) (G ∘ m) (x ∘ m) y

def align (i : Nat) (V A T R : Obj X) (s : Press.Ops X)
    (N : Room X) (F : Obj X) (G : Grid X) : Guard.Property X :=
  fun L m x => Aligned L i (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m)
    (s.to m) (N.to m) (F ∘ m) (G ∘ m) x

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem requested (x₀ : TermAt E x (tree i V A T)) :
    Say E i (fun L m => align i V A T R s N F G L m (x ∘ m)) := by
  let a := treeAt u₀.small.syntaxAt.content u₀.small.syntaxAt.syntaxTy
  let d := u₀.pull a.drop
  let x₁ := x₀.pull a.drop
  let t := Model.sayAgreement d.small.site (similarAt d.small x₁ a.var)
    (d.big.similarAt (d.imageAt x₁) (d.imageAt a.var))
  exact Say.each a t .refl

theorem sayAligned :
    Say (treeAt u₀.small.syntaxAt.content u₀.small.syntaxAt.syntaxTy).bind i
      (Guard.asks (align i V A T R s N F G)) :=
  let a := treeAt u₀.small.syntaxAt.content u₀.small.syntaxAt.syntaxTy
  (u₀.pull a.drop).requested a.var

end Placing

end

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

section
/-! Comparing small trees agrees with comparing the corresponding names at every
position. -/
theorem parallel (x₀ : TermAt E x (tree i V A T)) :
    Aligned E i V A T R s N F G x := by
  refine SmallNames.infer u₀.small.syntaxAt.content u₀.small.syntaxAt.syntaxTy
    u₀.sayAligned x₀ ?_
  intro Y L m a r a₀ ih Z K n b p b₀ H O e w l w₀
  let q := p.comp l
  let z := u₀.pull (r.comp q)
  refine z.exchange (a₀.pull q) (b₀.pull l) w₀ ?_
  intro J U j v t g f v₀ t₀ g₀
  let c := u₀.pull (r.comp (q.comp f))
  let y₀ := sonAt c.small.syntaxAt.content c.small.syntaxAt.syntaxTy (b₀.pull (l.comp f)) g₀
  exact ih (q.comp f) t₀ (.refl U) y₀ (.refl U) v₀

theorem agrees (x₀ : TermAt E x (tree i V A T)) (y₀ : TermAt E y (tree i V A T))
    (w₀ : Here E N w) :
    Has E (similar i V A T s (hi G T F R) x y) w ↔
    Has E (VTree.similar i i F N G (scene i F V A T R x) (scene i F V A T R y)) w :=
  u₀.parallel x₀ (.refl E) y₀ (.refl E) w₀

end

section
/-! To recover membership in the original interpretation, use the guard here and
equality at successor positions. -/
theorem occurs (x₀ : TermAt E x (tree i V A T)) (y₀ : TermAt E y (tree i V A T))
    (w₀ : Here E N w) :
    Has E (belongs i V A T s (hi G T F R) x y) w ↔
    Has E (VTree.member i i F N G (scene i F V A T R x) (scene i F V A T R y)) w := by
  let h := u₀.small
  let j := (lightsAt h y₀).batch
  let q := (neighborsAt h x₀ y₀).batch
  let p := j.guarded h.site q
  let t := u₀.imageAt x₀
  let b := u₀.big
  refine (contains h x₀ y₀ w₀).trans ⟨?_,?_⟩
  · intro a
    refine p.obtainSome h.site (b.memberAt t (u₀.imageAt y₀)) w₀ a ?_
    intro Y L m v g r v₀ _ g₀ w₁
    let u := u₀.pull r
    let f := u.small.syntaxAt
    let c := sonAt f.content f.syntaxTy (y₀.pull r) g₀
    let z := (paired (j.item r g₀) (q.item r g₀) v₀).mp w₁
    let e := (u.agrees (x₀.pull r) c v₀).mp z.2
    exact u.big.changeMember (u.imageAt c) (t.pull r) (u.imageAt (y₀.pull r)) v₀
      (u.big.sym (t.pull r) (u.imageAt c) v₀ e) (u.atSon (y₀.pull r) v₀ g₀ z.1)
  · intro a
    refine u₀.fromSon y₀ t w₀ (p.anyRow h.site) a ?_
    intro Y L m v g r v₀ _ g₀ w₁ eq
    let u := u₀.pull r
    let f := u.small.syntaxAt
    let c := sonAt f.content f.syntaxTy (y₀.pull r) g₀
    exact (p.pull r).witness u.small.site v₀ g₀
      ((paired (j.item r g₀) (q.item r g₀) v₀).mpr
        ⟨w₁,(u.agrees (x₀.pull r) c v₀).mpr eq⟩)

end

end Placing

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

set_option maxRecDepth 3800
set_option maxHeartbeats 550000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths FamilyOf)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script
open Press (Ops)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C B₀ T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}
open Bounded (Code change)
variable {k : Nat} {ρ σ : Fin k → Obj X}

section
def Env (E : Base X) (i : Nat) (C B₀ T : Obj X) (ρ : Fin k → Obj X) :=
  ∀ z, TermAt E (ρ z) (tree i C B₀ T)

theorem Env.pull (h : Env E i C B₀ T ρ) (r : Arrow L E m) :
    Env L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (change ρ m) := fun z => (h z).pull r

theorem Env.more (h : Env E i C B₀ T ρ) (x₀ : TermAt E x (tree i C B₀ T)) :
    Env E i C B₀ T (SetLogic.cons x ρ) := by
  intro z
  cases z using Fin.cases with
  | zero => exact x₀
  | succ a => exact h a

def onBranches (i : Nat) (C B₀ T y : Obj X) (ρ : Fin k → Obj X) : Fin (k+1) → Obj (X × Word) :=
  SetLogic.cons (son i (next C) (next B₀) (next T) (next y) Prod.snd) (change ρ Prod.fst)

def matrix (i : Nat) : {X : Type} → Obj X → Obj X → Obj X → Ops X →
    {k : Nat} → Code k → (Fin k → Obj X) → Obj X
  | _, C, B₀, T, s, _, .mem x y, ρ => member i C B₀ T s (ρ x) (ρ y)
  | _, C, B₀, T, s, _, .deny p, ρ => s.flip (matrix i C B₀ T s p ρ)
  | _, C, B₀, T, s, _, .meet p q, ρ => s.pair (matrix i C B₀ T s p ρ) (matrix i C B₀ T s q ρ)
  | _, C, B₀, T, s, _, .seek y p, ρ =>
    selected i C B₀ T s (width i C B₀ T (ρ y)) (signs i C B₀ T (ρ y))
      (Function.curry (matrix i (next C) (next B₀) (next T) (s.to Prod.fst)
        p (onBranches i C B₀ T (ρ y) ρ)))

def val (i : Nat) (C B₀ T : Obj X) (s : Ops X) (N : Room X) (D : Grid X) :
    {k : Nat} → Code k → (Fin k → Obj X) → Place.Row X
  | _, .mem x y, ρ => belongs i C B₀ T s D (ρ x) (ρ y)
  | _, .deny p, ρ => Place.no N (val i C B₀ T s N D p ρ)
  | _, .meet p q, ρ => both i (val i C B₀ T s N D p ρ) (val i C B₀ T s N D q ρ)
  | _, .seek y p, ρ =>
    someAt N (area i C B₀ T (ρ y))
      (guardPair i (lights i C B₀ T D (ρ y))
        (fun q a => val i C B₀ T s N D p (SetLogic.cons (son i C B₀ T (ρ y) (hold a)) ρ) q))

def childBodies (i : Nat) (C B₀ T : Obj X) (s : Ops X) (N : Room X) (D : Grid X)
    (p : Code (k+1)) (ρ : Fin k → Obj X) (y : Obj X) : Grid X :=
  fun q a => val i C B₀ T s N D p (SetLogic.cons (son i C B₀ T y (hold a)) ρ) q

end

section
omit [Book] in
theorem branchChange (i : Nat) (C B₀ T y : Obj X) (ρ : Fin k → Obj X) (m : Y → X) (a : Obj Y) :
    change (onBranches i C B₀ T y ρ) (fun u => (m u,a u)) =
      SetLogic.cons (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (y ∘ m) a) (change ρ m) := by
  unfold onBranches
  rw [Bounded.consChange]
  rfl

omit [Book] in
theorem compareShift (i : Nat) (C B₀ T : Obj X) (s : Ops X) (m : Y → X) :
    compareAll i C B₀ T s ∘ m =
      compareAll i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) := rfl

omit [Book] in
theorem equalMove (i : Nat) (C B₀ T : Obj X) (s : Ops X) (x y : Obj X) (m : Y → X) :
    equal i C B₀ T s x y ∘ m = equal i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) (x ∘ m) (y ∘ m) := by
  unfold equal compareOne
  rw [← compareShift]
  rfl

omit [Book] in
theorem memberMove (i : Nat) (C B₀ T : Obj X) (s : Ops X) (x y : Obj X) (m : Y → X) :
    member i C B₀ T s x y ∘ m = member i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) (x ∘ m) (y ∘ m) := by
  unfold member related equal compareOne
  rw [← compareShift]
  rfl

omit [Book] in
theorem selectedMove (i : Nat) (C B₀ T : Obj X) (s : Ops X) (I : Obj X)
    (U V : Strip X) (m : Y → X) :
    selected i C B₀ T s I U V ∘ m =
      selected i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) (I ∘ m) (U ∘ m) (V ∘ m) := rfl

end

section
omit [Book] in
theorem matrixMove (i : Nat) (C B₀ T : Obj X) (s : Ops X)
    (c : Code k) (ρ : Fin k → Obj X) (m : Y → X) :
    matrix i C B₀ T s c ρ ∘ m =
      matrix i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) c (change ρ m) := by
  induction c generalizing X Y with
  | mem x y => exact memberMove i C B₀ T s (ρ x) (ρ y) m
  | deny p h =>
    change (s.to m).flip (matrix i C B₀ T s p ρ ∘ m) = _
    rw [h,matrix]
  | meet p q h l =>
    change (s.to m).pair (matrix i C B₀ T s p ρ ∘ m) (matrix i C B₀ T s q ρ ∘ m) = _
    rw [h,l,matrix]
  | seek y p h =>
    have e : Function.curry (matrix i (next C) (next B₀) (next T) (s.to Prod.fst) p
        (onBranches i C B₀ T (ρ y) ρ)) ∘ m =
        Function.curry (matrix i (next (C ∘ m)) (next (B₀ ∘ m)) (next (T ∘ m)) ((s.to m).to Prod.fst)
          p (onBranches i (C ∘ m) (B₀ ∘ m) (T ∘ m) (change ρ m y) (change ρ m))) := by
      let u : Y × Word → X × Word := fun q => (m q.1,q.2)
      have g : change (onBranches i C B₀ T (ρ y) ρ) u =
          onBranches i (C ∘ m) (B₀ ∘ m) (T ∘ m) (change ρ m y) (change ρ m) :=
        branchChange i C B₀ T (ρ y) ρ (m ∘ Prod.fst) Prod.snd
      have z := h (next C) (next B₀) (next T) (s.to Prod.fst) (onBranches i C B₀ T (ρ y) ρ) u
      rw [g] at z
      exact congrArg Function.curry z
    rw [matrix,matrix,selectedMove,e]
    rfl

omit [Book] in
theorem matrixAtSon (i : Nat) (C B₀ T : Obj X) (s : Ops X)
    (p : Code (k+1)) (ρ : Fin k → Obj X) (y : Obj X) (m : Y → X) (a : Obj Y) :
    get (Function.curry (matrix i (next C) (next B₀) (next T) (s.to Prod.fst)
      p (onBranches i C B₀ T y ρ)) ∘ m) a =
    matrix i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) p
      (SetLogic.cons (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (y ∘ m) a) (change ρ m)) := by
  have e := matrixMove i (next C) (next B₀) (next T) (s.to Prod.fst)
    p (onBranches i C B₀ T y ρ) (fun q => (m q,a q))
  rw [branchChange] at e
  exact e

end

section
omit [Book] in
theorem valMove (i : Nat) (C B₀ T : Obj X) (s : Ops X) (N : Room X) (D : Grid X)
    (c : Code k) (ρ : Fin k → Obj X) (m : Y → X) :
    val i C B₀ T s N D c ρ ∘ m =
      val i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) (N.to m) (D ∘ m) c (change ρ m) := by
  induction c generalizing X Y with
  | mem x y =>
    change Place.right (D ∘ m) (member i C B₀ T s (ρ x) (ρ y) ∘ m) = _
    rw [memberMove]
    rfl
  | deny p h =>
    change Place.no (N.to m) (val i C B₀ T s N D p ρ ∘ m) = _
    rw [h,val]
  | meet p q h l =>
    change both i (val i C B₀ T s N D p ρ ∘ m) (val i C B₀ T s N D q ρ ∘ m) = _
    rw [h,l,val]
  | seek y p h =>
    have e : childBodies i C B₀ T s N D p ρ (ρ y) ∘ m =
        childBodies i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) (N.to m) (D ∘ m)
          p (change ρ m) (change ρ m y) := by
      funext q a
      have t := h C B₀ T s N D (SetLogic.cons (son i C B₀ T (ρ y) (hold a)) ρ) m
      rw [Bounded.consChange] at t
      exact congrFun t q
    change someAt (N.to m) (area i C B₀ T (ρ y) ∘ m)
      (guardPair i (lights i C B₀ T D (ρ y) ∘ m)
        (childBodies i C B₀ T s N D p ρ (ρ y) ∘ m)) = _
    rw [e]
    rfl

omit [Book] in
theorem valAtSon (i : Nat) (C B₀ T : Obj X) (s : Ops X) (N : Room X) (D : Grid X)
    (p : Code (k+1)) (ρ : Fin k → Obj X) (y : Obj X) (m : Y → X) (a : Obj Y) :
    Place.right (childBodies i C B₀ T s N D p ρ y ∘ m) a =
    val i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) (N.to m) (D ∘ m) p
      (SetLogic.cons (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (y ∘ m) a) (change ρ m)) := by
  funext q
  let l := fun _ : Unit => q
  let z := SetLogic.cons (son i C B₀ T y (hold (a q))) ρ
  let z' := SetLogic.cons (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (y ∘ m) a) (change ρ m)
  have e : change z (m ∘ l) = change z' l := by
    unfold z z'
    rw [Bounded.consChange,Bounded.consChange]
    rfl
  have p₀ := valMove i C B₀ T s N D p z (m ∘ l)
  have p₁ := valMove i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) (N.to m) (D ∘ m) p z' l
  rw [e] at p₀
  exact (congrFun p₀ ()).trans (congrFun p₁ ()).symm

end

end Annotated.Layered.Mahlo.VTree.SmallNames
