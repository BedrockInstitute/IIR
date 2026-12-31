module

public import IIR.Ordinary.Comparison

@[expose] public section

set_option autoImplicit false

section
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

def Realizes (i : Nat) (c : Code k) :=
  ∀ {X : Type} {E : Base X} {C B₀ T : Obj X} {s : Ops X} {N : Room X} {D : Grid X}
    {ρ : Fin k → Obj X}, Circuit E i C B₀ T s N D → Env E i C B₀ T ρ →
    Express E i T N D (matrix i C B₀ T s c ρ) (val i C B₀ T s N D c ρ)

variable [WithW] [Deep i]

theorem subRows {p : Code (k+1)} (u : Realizes i p)
    (h : Circuit E i C B₀ T s M D) (g : Env E i C B₀ T ρ)
    (b : TermAt E y (tree i C B₀ T)) :
    Rows E i T M D (area i C B₀ T y)
      (Function.curry (matrix i (next C) (next B₀) (next T) (s.to Prod.fst)
        p (onBranches i C B₀ T y ρ))) (childBodies i C B₀ T s M D p ρ y) := by
  let a := h.syntaxAt
  refine ⟨areaAt a.content a.syntaxTy b,?_⟩
  intro Y L m x r x₀
  rw [matrixAtSon,valAtSon]
  let v := a.pull r
  exact u (h.pull r) ((g.pull r).more (sonAt v.content v.syntaxTy (b.pull r) x₀))

theorem matrixSound (i : Nat) [Deep i] (c : Code k) : Realizes i c := by
  induction c with
  | mem x y =>
    intro X E C B₀ T s N D ρ h g
    exact Express.atom h (memberAt h.syntaxAt (g x) (g y))
  | deny p w =>
    intro X E C B₀ T s N D ρ h g
    exact (w h g).dual h
  | meet p q w e =>
    intro X E C B₀ T s N D ρ h g
    exact (w h g).meet h (e h g)
  | seek y p w =>
    intro X E C B₀ T s N D ρ h g
    exact someRead h (widthAt h.syntaxAt.content h.syntaxAt.syntaxTy (g y))
      (lightsAt h (g y)) (subRows w h g (g y))

end Annotated.Layered.Mahlo.VTree.SmallNames

end

section
set_option maxHeartbeats 545000
set_option maxRecDepth 4000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)

section
/-! Work with the actual small names. A placement retains the comparison with
the large interpretations but requires no closure assumption on the domain. -/
variable [Book]

structure World where
  X : Type
  base : Base X
  i : Nat
  bound : Deep i
  above : Annotated.Layered.Zero.Up i
  V : Obj X
  A : Obj X
  T : Obj X
  R : Obj X
  ops : Press.Ops X
  room : Room X
  F : Obj X
  big : Grid X
  placement : Placing base i V A T R ops room F big
  term : Obj X
  here : Here base room term
  seed : {x : Obj X // TermAt base x (tree i V A T)}

namespace World
variable (w : World)
instance width : Deep w.i := w.bound
instance positive : Annotated.Layered.Zero.Up w.i := w.above
abbrev site := w.placement.small.site
abbrev sense := w.placement.small
abbrev deck := hi w.big w.T w.F w.R
abbrev names := tree w.i w.V w.A w.T
abbrev D := {x : Obj w.X // TermAt w.base x w.names}
abbrev endAt := Halt w.base w.room w.term
abbrev args (k : Nat) := Fin k → w.D
abbrev sees (P : Place.Row w.X) := Has w.base P w.term

def after {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) : World :=
  ⟨Y,L,w.i,w.bound,w.above,w.V ∘ m,w.A ∘ m,w.T ∘ m,w.R ∘ m,w.ops.to m,
    w.room.to m,w.F ∘ m,w.big ∘ m,w.placement.pull r,t,u,⟨_,w.seed.property.pull r⟩⟩

def past {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) (x : w.D) :
    (w.after r u).D := ⟨x.val ∘ m,x.property.pull r⟩
end World

inductive Step : World → World → Type 1 where
  | stay (w : World) : Step w w
  | comp {w v u : World} (a : Step w v) (b : Step v u) : Step w u
  | along (w : World) {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
      (l : Way L (w.room.to m) (w.term ∘ m) t) : Step w (w.after r u)

variable {w v u : World} {k : Nat}

def send : {w v : World} → Step w v → w.D → v.D
  | _, _, .stay _, x => x
  | _, _, .comp a b, x => send b (send a x)
  | _, _, .along w r u _, x => w.past r u x

theorem pass (a : Step w v) : w.endAt → v.endAt := by
  induction a with
  | stay => exact id
  | comp _ _ h k => exact k ∘ h
  | along w r u l =>
    exact fun h => w.site.pass r (w.here.pull r) u l (h.pull r)

def frame : Frame where
  World := World
  D := World.D
  Map := Step
  stay := .stay _
  comp := .comp
  send := send
  here _ := rfl
  path _ _ _ := rfl
  stop := World.endAt
  keep := pass
  seed := World.seed

theorem single (a : Step w v)
    (P : (v : World) → (w.D → v.D) → Prop)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t → P (w.after r u) (w.past r u)) : P v (send a) := by
  induction a with
  | stay w => exact h (GeneralIIR.Tight.Section.Arrow.refl _) w.here (w.site.stay (GeneralIIR.Tight.Section.Arrow.refl _) w.here)
  | along w r z e => exact h r z e
  | @comp w v u a b k l =>
    refine k (fun v f => ∀ {u : World} (g : v.D → u.D),
      (∀ (R : (t : World) → (v.D → t.D) → Prop),
        (∀ {Y : Type} {L : Base Y} {m : Y → v.X} {t : Obj Y}
          (r : Arrow L v.base m) (z : Here L (v.room.to m) t),
          Way L (v.room.to m) (v.term ∘ m) t → R (v.after r z) (v.past r z)) →
        R u g) → P u (g ∘ f)) ?_ (send b) l
    intro Y L m t r z e u g i
    apply i (fun u g => P u (g ∘ w.past r z))
    intro Z K n f d f₀ j
    exact h (r.comp d) f₀
      (w.site.chain (r.comp d) (w.here.pull (r.comp d)) (z.pull d) f₀ (e.pull d) j)

end

section
variable [Book] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

section
abbrev sameName (w : World) (x y : w.D) :=
  w.sees (similar w.i w.V w.A w.T w.ops w.deck x.val y.val)
abbrev inside (w : World) (x y : w.D) :=
  w.sees (belongs w.i w.V w.A w.T w.ops w.deck x.val y.val)

theorem persist (a : Step w v) (p : inside w x y) :
    inside v (send a x) (send a y) := by
  induction a with
  | stay => exact p
  | comp _ _ t f => exact f (t p)
  | along w r z e =>
    have g := (belongsAt w.sense x.property y.property).move r
      (w.here.pull r) z e (p.pull r)
    change Has _ (Place.right (w.deck ∘ _) (member w.i w.V w.A w.T w.ops x.val y.val ∘ _)) _ at g
    rw [memberMove] at g
    exact g

theorem sameNext (a : Step w v) (p : sameName w x y) :
    sameName v (send a x) (send a y) := by
  induction a with
  | stay => exact p
  | comp _ _ t f => exact f (t p)
  | along w r z e =>
    have g := (similarAt w.sense x.property y.property).move r
      (w.here.pull r) z e (p.pull r)
    change Has _ (Place.right (w.deck ∘ _) (equal w.i w.V w.A w.T w.ops x.val y.val ∘ _)) _ at g
    rw [equalMove] at g
    exact g

end

section
theorem recover (x y : w.D) (h : ∀ {v : World} (a : Step w v),
    (∀ {u : World} (b : Step v u), inside u (send b (send a x)) (send b (send a y)) → u.endAt) →
    v.endAt) : inside w x y := by
  let d := belongsAt w.sense x.property y.property
  refine d.extract w.here (w.site.dismiss (w.site.fitsNo d.typed) w.here ?_)
  intro Y L m t r z e p
  refine h (.along w r z e) ?_
  intro u b
  refine single b (fun u f => inside u (f (w.past r z x)) (f (w.past r z y)) → u.endAt) ?_
  intro Z K n v s v₀ δ a
  refine (w.site.pull (r.comp s)).refute (d.typed.pull (r.comp s)) (z.pull s)
    (p.pull s) v₀ δ ?_
  change Has _ (Place.right (w.deck ∘ m ∘ n)
    (member w.i w.V w.A w.T w.ops x.val y.val ∘ m ∘ n)) _
  rw [memberMove]
  exact a

def membership : frame.Truth 2 where
  atW := fun {w} ρ => inside w (ρ 0) (ρ 1)
  push := fun {_ _} a {_} h => persist a h
  stable := fun {_ ρ} h => recover (ρ 0) (ρ 1) h

def blank : frame.Truth 1 where
  atW := fun {_} _ => True
  push := fun {_ _} _ {_} _ => trivial
  stable := fun {_ _} _ => trivial

def localDiagram : Diagram frame := ⟨membership,blank⟩
abbrev At (w : World) (ρ : w.args k) (A : SetLogic.F k) :=
  localDiagram.Holds (w:=w) ρ A

end

end

section
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

section
theorem sameRefl (x : w.D) : sameName w x x :=
  let h := w.placement
  (h.agrees x.property x.property w.here).mpr (h.big.self (h.imageAt x.property) w.here)

theorem sameSym (p : sameName w x y) : sameName w y x :=
  let h := w.placement
  (h.agrees y.property x.property w.here).mpr
    (h.big.sym (h.imageAt x.property) (h.imageAt y.property) w.here
      ((h.agrees x.property y.property w.here).mp p))

theorem sameTrans (p : sameName w x y) (q : sameName w y z) : sameName w x z :=
  let h := w.placement
  (h.agrees x.property z.property w.here).mpr
    (h.big.trans (h.imageAt x.property) (h.imageAt y.property) (h.imageAt z.property) w.here
      ((h.agrees x.property y.property w.here).mp p) ((h.agrees y.property z.property w.here).mp q))

theorem resize {x' y' : w.D} (p : sameName w x x') (q : sameName w y y') :
    inside w x y ↔ inside w x' y' :=
  let h := w.placement
  (h.occurs x.property y.property w.here).trans
    ((h.big.replace (h.imageAt x.property) (h.imageAt y.property) (h.imageAt x'.property)
      (h.imageAt y'.property) w.here
      ((h.agrees x.property x'.property w.here).mp p)
      ((h.agrees y.property y'.property w.here).mp q)).trans
      (h.occurs x'.property y'.property w.here).symm)

end

section
abbrev World.image (w : World) (x : w.D) := scene w.i w.F w.V w.A w.T w.R x.val

abbrev World.look (w : World) (t : Obj w.X) (x : w.D) :=
  w.sees (VTree.member w.i w.i w.F w.room w.big t (w.image x))

theorem partAt (x y : w.D)
    (h : ∀ {v : World} (a : Step w v) (z : v.D), inside v z (send a x) → inside v z (send a y))
    {t : Obj w.X} (t₀ : TermAt w.base t (Name w.i w.F)) (p : w.look t x) : w.look t y := by
  let l := w.placement
  refine l.fromSon x.property t₀ w.here (l.big.memberAt t₀ (l.imageAt y.property)) p ?_
  intro Y L m v a r v₀ e a₀ s k
  let j := w.after r v₀
  let f := j.placement
  let d := Step.along w r v₀ e
  let u := j.sense.syntaxAt
  let z : j.D := ⟨_,sonAt u.content u.syntaxTy (x.property.pull r) a₀⟩
  have g : inside j z (send d x) :=
    (f.occurs z.property (send d x).property j.here).mpr
      (f.atSon (send d x).property j.here a₀ s)
  let q := (f.occurs z.property (send d y).property j.here).mp (h d z g)
  let b := f.imageAt z.property
  exact f.big.changeMember b (t₀.pull r) (f.imageAt (send d y).property) j.here
    (f.big.sym (t₀.pull r) b j.here k) q

end

section
theorem extent (w : World) (x y : w.D) :
    sameName w x y ↔ ∀ {v : World} (a : Step w v) (z : v.D),
      (inside v z (send a x) ↔ inside v z (send a y)) := by
  constructor
  · exact fun p {_} a z => resize (sameRefl z) (sameNext a p)
  · intro h
    let q := w.placement
    refine (q.agrees x.property y.property w.here).mpr
      ((q.big.extension (q.imageAt x.property) (q.imageAt y.property) w.here).mpr ?_)
    intro Y L m v t r v₀ e t₀
    let a := Step.along w r v₀ e
    exact ⟨partAt (send a x) (send a y) (fun b z => (h (.comp a b) z).mp) t₀,
      partAt (send a y) (send a x) (fun b z => (h (.comp a b) z).mpr) t₀⟩

open Annotated.Layered.StableTest.Rise

theorem extensional (w : World) (x y : w.D) :
    sameName w x y ↔ Equal localDiagram (w:=w) x y := by
  rw [extent]
  exact ⟨fun h => ⟨fun _ a z => (h a z).mp,fun _ a z => (h a z).mpr⟩,
    fun h {_} a z => ⟨h.1 a z,h.2 a z⟩⟩

theorem extended (w : World) : Extends localDiagram w := by
  intro v _ x y z e h
  exact (resize ((extensional v x y).mpr e) (sameRefl z)).mp h

end

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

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
variable {p q : Obj X} {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}

section
/-! Combine an object identity with the occurrence of a branch. Keep the existential
data in the form supplied by Includes. -/
variable {t : Obj X}

abbrev Takes (E : Base X) (i : Nat) (V A T t p x : Obj X) : Prop :=
  ∃ z, TermAt E z (area i V A T p) ∧ EqAt E (door i V A T p z) t T ∧
    Coin E i (tree i V A T) x (son i V A T p z)

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem identical (x₀ : TermAt E x (tree i V A T)) (y₀ : TermAt E y (tree i V A T))
    (w₀ : Here E N w) (c : Coin E i (tree i V A T) x y) :
    Has E (VTree.similar i i F N G (scene i F V A T R x) (scene i F V A T R y)) w := by
  let d := treeAt u₀.small.syntaxAt.content u₀.small.syntaxAt.syntaxTy
  let a := u₀.imageAt x₀
  let b := u₀.imageAt y₀
  let s := u₀.big
  let v := (u₀.pull d.drop).imageAt d.var
  have h : Coin E (i+1) (Name i F) (scene i F V A T R x) (scene i F V A T R y) :=
    c.lift d x₀ y₀ (idForm (s.namesTy.wk d.drop) (a.pull d.drop) v) (Coin.refl s.namesTy a)
  exact (s.linkedVia s.computeAt a b b w₀ h).mpr (s.self b w₀)

theorem includesHere (x₀ : TermAt E x (tree i V A T)) (p₀ : TermAt E p (tree i V A T))
    (w₀ : Here E N w) (c : Takes E i V A T t p x) (lit : Has E (Place.right (hi G T F R) t) w) :
    Has E (VTree.member i i F N G (scene i F V A T R x) (scene i F V A T R p)) w := by
  obtain ⟨z,z₀,e,d⟩ := c
  let k := u₀.small.syntaxAt.syntaxTy
  let q := arrowEq k u₀.big.syntaxTy u₀.maps.same e.first e
  let a := lit.byEq (u₀.big.guardEq q.first q.second q w₀).rev
  let y₀ := sonAt u₀.small.syntaxAt.content k p₀ z₀
  let s := u₀.big
  let b := u₀.imageAt y₀
  let u := u₀.imageAt x₀
  exact s.changeMember b u (u₀.imageAt p₀) w₀
    (s.sym u b w₀ (u₀.identical x₀ y₀ w₀ d)) (u₀.atSon p₀ w₀ z₀ a)

theorem subsumes (x₀ : TermAt E x (tree i V A T)) (p₀ : TermAt E p (tree i V A T))
    (w₀ : Here E N w) (c : Takes E i V A T t p x) (lit : Has E (Place.right (hi G T F R) t) w) :
    Has E (belongs i V A T s (hi G T F R) x p) w :=
  (u₀.occurs x₀ p₀ w₀).mpr (u₀.includesHere x₀ p₀ w₀ c lit)

end Placing

end

/-! Interpret bounded existence over the given width. Any extensional predicate may
appear on the right, and the comparison needs only a proof for each branch. -/
namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀
variable {H L₀ : Grid X}

theorem seekAt (y₀ : TermAt E y (tree i V A T))
    (p : Batch E N i i (area i V A T y) L₀)
    (q : Statement E i i F N G H) (w₀ : Here E N w)
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (N.to m) v → TermAt L a (area i V A T y ∘ m) →
      (Has L (Place.right (L₀ ∘ m) a) v ↔ Has L (Place.right (H ∘ m)
        (scene i (F ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m)
          (son i (V ∘ m) (A ∘ m) (T ∘ m) (y ∘ m) a))) v)) :
    Has E (someAt N (area i V A T y)
      (guardPair i (lights i V A T (hi G T F R) y) L₀)) w ↔
    Has E (VTree.find i i F N G (scene i F V A T R y) H) w := by
  let e := u₀.small.site
  let d := (lightsAt u₀.small y₀).batch
  let k := d.guarded e p
  let z := u₀.imageAt y₀
  let l := k.anyRow e
  constructor
  · intro t
    refine k.obtainSome e (q.belowAt z) w₀ t ?_
    intro Y L m v a r v₀ _ a₀ h
    let j := (paired (d.item r a₀) (p.item r a₀) v₀).mp h
    let u := u₀.pull r
    exact (q.pull r).give (z.pull r) v₀ (u.imageChild (y₀.pull r) a₀).second
      (u.atSon (y₀.pull r) v₀ a₀ j.1) ((b r v₀ a₀).mp j.2)
  · intro t
    refine q.useAt z w₀ l t ?_
    intro Y L m v a r v₀ _ a₀ member₀ h
    refine (u₀.pull r).fromSon (y₀.pull r) a₀ v₀ (l.pull r) member₀ ?_
    intro Z K n w' c j w'₀ way c₀ g₀ eq
    let r' := r.comp j
    let u := u₀.pull r'
    let v' := u.imageChild (y₀.pull r') c₀
    let z' := (q.dataAt.item r a₀).move j (v₀.pull j) w'₀ way (h.pull j)
    let m₀ := q.same r' (a₀.pull j) v'.second w'₀ eq z'
    exact (k.pull r').witness u.small.site w'₀ c₀
      ((paired (d.item r' c₀) (p.item r' c₀) w'₀).mpr ⟨g₀,(b r' w'₀ c₀).mpr m₀⟩)

end Placing

section
/-! Translate the parameters and the existential step of each formula. At successors
in the full domain, test only branches whose guards hold. -/
open Bounded (Code change)
variable {k : Nat} {ρ : Fin k → Obj X}

def imageList (i : Nat) (F V A T R : Obj X) (ρ : Fin k → Obj X) :=
  fun t => scene i F V A T R (ρ t)

omit [Book] in
theorem imageCons (i : Nat) (F V A T R x : Obj X) (ρ : Fin k → Obj X) :
    imageList i F V A T R (SetLogic.cons x ρ) =
    SetLogic.cons (scene i F V A T R x) (imageList i F V A T R ρ) := by
  funext a
  cases a using Fin.cases <;> rfl

def Correct (i : Nat) (c : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {V A T R F : Obj X} {s : Press.Ops X}
    {N : Room X} {G : Grid X} {ρ : Fin k → Obj X} {w : Obj X},
    Placing E i V A T R s N F G → Env E i V A T ρ → Here E N w →
    (Has E (SmallNames.val i V A T s N (hi G T F R) c ρ) w ↔
     Has E (Bounded.val i i F N G c (imageList i F V A T R ρ)) w)

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem images (p₀ : Env E i V A T ρ) :
    Bounded.Env E i F (imageList i F V A T R ρ) := fun t => u₀.imageAt (p₀ t)

omit u₀ in
theorem seekCorrect {c : Code (k+1)} (y : Fin k) (pr : Correct i c) :
    Correct i (.seek y c) := by
  intro X E V A T R F s N G ρ w h d w₀
  let q := (Bounded.semantics h.big c).scope (h.images d)
  let v := subRows (matrixSound i c) h.small d (d y)
  refine h.seekAt (L₀ := childBodies i V A T s N (hi G T F R) c ρ (ρ y))
    (H := Bounded.openAt i i F N G c (imageList i F V A T R ρ)) (d y) v.batch q w₀ ?_
  intro Y L m v a r v₀ a₀
  rw [valAtSon,Bounded.shiftOpen,Bounded.entry]
  let t := (h.pull r).small.syntaxAt
  let b := sonAt t.content t.syntaxTy ((d y).pull r) a₀
  have eq := pr (h.pull r) ((d.pull r).more b) v₀
  rw [imageCons] at eq
  exact eq

end Placing

end

end Annotated.Layered.Mahlo.VTree.SmallNames
