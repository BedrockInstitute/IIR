module

public import IIR.Ordinary.Truth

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
variable {p q : Obj X} {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}
open Bounded (Code change)
variable {k : Nat} {ρ : Fin k → Obj X}

/-! For every bounded formula, the original field gives the same reading on the
arguments decoded one by one. -/
namespace Placing

theorem correct (i : Nat) [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
    (c : Code k) : Correct i c := by
  induction c with
  | mem a b =>
    intro X E V A T R F s N G ρ w h d w₀
    exact h.occurs (d a) (d b) w₀
  | meet p q ip iq =>
    intro X E V A T R F s N G ρ w h d w₀
    let l := paired (matrixSound i p h.small d).stable (matrixSound i q h.small d).stable w₀
    let u := h.images d
    let r := paired ((Bounded.semantics h.big p).point u)
      ((Bounded.semantics h.big q).point u) w₀
    exact l.trans ((and_congr (ip h d w₀) (iq h d w₀)).trans r.symm)
  | deny p ip =>
    intro X E V A T R F s N G ρ w h d w₀
    let l := (matrixSound i p h.small d).stable
    let a := (Bounded.semantics h.big p).point (h.images d)
    refine h.big.site.exchange l.typed a.typed w₀ ?_
    intro Y L m v r v₀
    rw [valMove,Bounded.shiftVal]
    exact ip (h.pull r) (d.pull r) v₀
  | seek y p ip =>
    exact seekCorrect y ip

theorem interpreted [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
    (p : Press.Program E i M V A T R s) (e : View E i i M N π)
    (c : Code k) (d : Env E i V A T ρ) (w₀ : Here E N w) :
    Has E (Press.den i M N π T R (matrix i V A T s c ρ)) w ↔
    Has E (Guard.evaluated i M N π c (imageList i (localNames i M) V A T R ρ)) w := by
  let h := placement p e
  exact ((matrixSound i c h.small d).here w₀).trans (correct i c h d w₀)

end Placing

section
/-! Replacing each argument by an extensionally equal name preserves bounded formulas
in the small domain. -/
variable {σ : Fin k → Obj X}
namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem rewriteAt (c : Code k) (d : Env E i V A T ρ) (e : Env E i V A T σ)
    (w₀ : Here E N w)
    (p₀ : ∀ j, Has E (similar i V A T s (hi G T F R) (ρ j) (σ j)) w)
    (a₀ : Has E (SmallNames.val i V A T s N (hi G T F R) c ρ) w) :
    Has E (SmallNames.val i V A T s N (hi G T F R) c σ) w :=
  (correct i c u₀ e w₀).mpr ((Bounded.semantics u₀.big c).cohere (.refl E)
    (u₀.images d) (u₀.images e) w₀ (fun j => (u₀.agrees (d j) (e j) w₀).mp (p₀ j))
    ((correct i c u₀ d w₀).mp a₀))

end Placing

end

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
variable [Book] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)

def values (w : World) (ρ : w.args k) : Fin k → Obj w.X := fun z => (ρ z).val
omit [WithW] in
theorem valuesAt (w : World) (ρ : w.args k) :
    Env w.base w.i w.V w.A w.T (values w ρ) := fun t => (ρ t).property

def move (a : Step w v) (ρ : w.args k) : v.args k := fun t => send a (ρ t)
def test (w : World) (A : Code k) (ρ : w.args k) :=
  val w.i w.V w.A w.T w.ops w.room w.deck A (values w ρ)
abbrev reads (w : World) (A : Code k) (ρ : w.args k) := w.sees (test w A ρ)

theorem fixed (w : World) (A : Code k) (ρ : w.args k) :
    Fixed w.base w.room w.i (test w A ρ) :=
  (matrixSound w.i A w.sense (valuesAt w ρ)).stable

omit [WithW] in
theorem rolled {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (z : Here L (w.room.to m) t)
    (e : Way L (w.room.to m) (w.term ∘ m) t) (A : Code k) (ρ : w.args k) :
    test w A ρ ∘ m = test (w.after r z) A (move (Step.along w r z e) ρ) :=
  valMove w.i w.V w.A w.T w.ops w.room w.deck A (values w ρ) m

theorem pushed (A : Code k) (a : Step w v) (h : reads w A ρ) :
    reads v A (move a ρ) := by
  induction a with
  | stay => exact h
  | comp _ _ g k => exact k (g h)
  | along w r z e =>
    unfold reads
    rw [← rolled]
    exact (fixed w A ρ).move r (w.here.pull r) z e (h.pull r)
theorem contradicted (w : World) (A : Code k) (ρ : w.args k)
    (h : reads w (.deny A) ρ) (p : reads w A ρ) : w.endAt :=
  w.site.against (fixed w A ρ).typed w.here h p

theorem absence (w : World) (A : Code k) (ρ : w.args k) :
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

theorem restore (A : Code k) (ρ : w.args k)
    (e : ∀ {v : World} (a : Step w v),
      (∀ {u : World} (b : Step v u), reads u A (move b (move a ρ)) → u.endAt) → v.endAt) :
    reads w A ρ :=
  (fixed w A ρ).extract w.here
    ((absence w (.deny A) ρ).mpr fun a h => e a ((absence _ A _).mp h))
def truth (A : Code k) : frame.Truth k where
  atW := fun {w} ρ => reads w A ρ
  push := fun {_ _} a {_} h => pushed A a h
  stable := fun {_ _} h => restore A _ h

omit [WithW] in
theorem valuesCons (x : w.D) (ρ : w.args k) :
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
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)

section
theorem witness (d : Fin k) (A : Code (k+1)) (x : w.D)
    (h : reads w (condition d A) (cons x ρ)) : reads w (.seek d A) ρ := by
  let p := w.placement
  let a := valuesAt w ρ
  let t := (Bounded.semantics p.big A).scope (p.images a)
  let u := (paired (fixed w (.mem 0 d.succ) (cons x ρ)) (fixed w A (cons x ρ)) w.here).mp h
  apply (Placing.correct w.i (.seek d A) p a w.here).mpr
  refine t.give (p.imageAt (ρ d).property) w.here (p.imageAt x.property)
    ((p.occurs x.property (ρ d).property w.here).mp u.1) ?_
  have y := (Placing.correct w.i A p (valuesAt w (cons x ρ)) w.here).mp u.2
  rw [valuesCons,imageCons] at y
  rw [Bounded.entry]
  exact y

end

section
theorem useChild (d : Fin k) (A : Code (k+1))
    (h : reads w (.seek d A) ρ)
    (g : ∀ {v : World} (a : Step w v) (x : v.D),
      reads v (condition d A) (cons x (move a ρ)) → v.endAt) : w.endAt := by
  let l := (lightsAt w.sense (ρ d).property).batch
  let j := (subRows (matrixSound w.i A) w.sense (valuesAt w ρ) (ρ d).property).batch
  refine (l.guarded w.site j).handle w.site w.here h ?_
  intro Y L m t a r z e a₀ u
  let v := w.after r z
  let b := Step.along w r z e
  let s := v.sense.syntaxAt
  let y := send b (ρ d)
  let x : v.D := ⟨_,sonAt s.content s.syntaxTy y.property a₀⟩
  obtain ⟨c,o⟩ := (paired (l.item r a₀) (j.item r a₀) z).mp u
  apply g b x
  let σ := cons x (move b ρ)
  refine (paired (fixed v (.mem 0 d.succ) σ) (fixed v A σ) v.here).mpr ⟨?_,?_⟩
  · exact (v.placement.occurs x.property y.property v.here).mpr
      (v.placement.atSon y.property v.here a₀ c)
  · unfold test
    rw [valuesCons]
    rw [valAtSon] at o
    exact o

end

section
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
    have r := Frame.insert (M:=frame) c (frame.move b (frame.move a ρ)) x
    rw [r] at jh
    exact e (.comp b c) (witness d A _ jh)

theorem interpretation (A : Code k) :
    localDiagram.val (formula A) = truth A := by
  induction A with
  | mem x y => rfl
  | deny t h => rw [formula,Diagram.opposite,h,notAt]
  | meet t u h g => rw [formula,Diagram.val,h,g,bothAt]
  | seek y t h =>
    rw [formula,SetLogic.bex,Diagram.val,Diagram.val,h,seekAt,condition,bothAt]
    rfl

theorem matrixAt (w : World) (ρ : w.args k) (A : Code k) :
    At w ρ (formula A) ↔ reads w A ρ := by
  unfold At Diagram.Holds
  rw [interpretation]
  rfl

theorem matrixCode (w : World) (ρ : w.args k) (A : Code k) :
    At w ρ (formula A) ↔ w.sees (Place.right w.deck (matrix w.i w.V w.A w.T w.ops A (values w ρ))) :=
  (matrixAt w ρ A).trans ((matrixSound w.i A w.sense (valuesAt w ρ)).here w.here).symm

end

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
open ObjectTrees.Free
open Annotated.Layered.Tableau
variable {p q r h₀ u e d r₀ : Obj X}

section
def plant (i : Nat) (V A T v g f : Obj X) :=
  step i V A T (Menu.tag i V A T v g) f

variable [Deep i] [WithW] {V A : Obj X} (h : FamilyOf E i V A) (k : Form E T i)
    (v₀ : TermAt E v V) (g₀ : TermAt E g (line (see i V A v) T))
    (f₀ : TermAt E f (line (see i V A v) (tree i V A T)))
include h k v₀ g₀ f₀

theorem sprig :
    TermAt E f (ObjectTrees.branch i (Menu.list i V A T) (arms i V A T) (Menu.tag i V A T v g)) :=
  let u := h.field v₀
  let w := (armsEq h k (Menu.tagAt h k v₀ g₀)).thenEq (Menu.tagDom h k v₀ g₀)
  f₀.conv (funEq u w.rev (treeAt h k).same)

theorem plantAt : TermAt E (plant i V A T v g f) (tree i V A T) :=
  (plan h k).cons (Menu.tagAt h k v₀ g₀) (sprig h k v₀ g₀ f₀)

theorem widthOn : EqAt E (width i V A T (plant i V A T v g f)) v V :=
  let z := Menu.tagAt h k v₀ g₀
  let a := (plan h k).headingBeta z (sprig h k v₀ g₀ f₀)
  let b := Menu.listAt h k
  let e := sameBody b (h.base.wk b.drop) (Menu.codeAt (h.pull b.drop) (k.wk b.drop) b.var)
    a.first a.second a
  e.thenEq (Menu.tagCode h k v₀ g₀)

theorem areaOn : Same E (area i V A T (plant i V A T v g f)) (see i V A v) i :=
  let e := widthOn h k v₀ g₀ f₀
  imageSame h.base h.fibers e.first e

theorem sonsOn :
    EqAt E (sons i V A T (plant i V A T v g f)) f (line (see i V A v) (tree i V A T)) :=
  let z := Menu.tagAt h k v₀ g₀
  let e := (armsEq h k z).thenEq (Menu.tagDom h k v₀ g₀)
  ((plan h k).lowerBeta z (sprig h k v₀ g₀ f₀)).conv (funEq e.first e (treeAt h k).same)

theorem sonOn (x₀ : TermAt E x (see i V A v)) :
    EqAt E (son i V A T (plant i V A T v g f) x) (Script.call (see i V A v) (tree i V A T) f x)
      (tree i V A T) :=
  (arrowAlong (areaOn h k v₀ g₀ f₀).rev (treeAt h k).same (sonsOn h k v₀ g₀ f₀).rev x₀.same).rev

theorem doorOn (x₀ : TermAt E x (see i V A v)) :
    EqAt E (door i V A T (plant i V A T v g f) x) (Script.call (see i V A v) T g x) T :=
  let z := Menu.tagAt h k v₀ g₀
  let a := (plan h k).headingBeta z (sprig h k v₀ g₀ f₀)
  let b := Menu.listAt h k
  let r := b.drop
  let t := Menu.domAt (h.pull r) (k.wk r) b.var
  let e := sameBody b (funSpace t (k.wk r)) (Menu.readAt (h.pull r) (k.wk r) b.var)
    a.first a.second a
  let l := areaOn h k v₀ g₀ f₀
  let j := e.conv (funEq l.first l k.same)
  (arrowAlong l.rev k.same (j.thenEq (Menu.tagRead h k v₀ g₀)).rev x₀.same).rev

end

section
structure Presents (E : Base X) (i : Nat) (C B₀ T x I : Obj X) (G H : Strip X) : Prop where
  node : TermAt E x (tree i C B₀ T)
  size : Same E (area i C B₀ T x) I i
  gates : ∀ {Y : Type} {L : Base Y} {m : Y → X} {z : Obj Y}, Arrow L E m →
    TermAt L z (I ∘ m) → EqAt L (door i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) z)
      (get (G ∘ m) z) (T ∘ m)
  children : ∀ {Y : Type} {L : Base Y} {m : Y → X} {z : Obj Y}, Arrow L E m →
    TermAt L z (I ∘ m) → EqAt L (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) z)
      (get (H ∘ m) z) (tree i C B₀ T ∘ m)

variable {U V : Strip X}

namespace Presents
variable (l : Presents E i C B₀ T x I U V)
include l

theorem pull (r : Arrow L E m) :
    Presents L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) (I ∘ m) (U ∘ m) (V ∘ m) :=
  ⟨l.node.pull r,l.size.pull r,fun d => l.gates (r.comp d),fun d => l.children (r.comp d)⟩

theorem gate (z₀ : TermAt E z I) :
    EqAt E (door i C B₀ T x z) (get U z) T := l.gates (.refl E) z₀

theorem child (z₀ : TermAt E z I) :
    EqAt E (son i C B₀ T x z) (get V z) (tree i C B₀ T) := l.children (.refl E) z₀

end Presents

variable [Deep i] [WithW] (h : FamilyOf E i C B₀) (k : Form E T i)
include h k

theorem byCode (v₀ : TermAt E v C) (e : Same E (see i C B₀ v) I i)
    (u : Typed E I T U) (q : Typed E I (tree i C B₀ T) V) :
    Presents E i C B₀ T
      (plant i C B₀ T v (pack I T U) (pack I (tree i C B₀ T) V)) I U V := by
  let t := treeAt h k
  let l := (u.packAt e.second k).conv (funEq e.second e.rev k.same)
  let j := (q.packAt e.second t).conv (funEq e.second e.rev t.same)
  refine ⟨plantAt h k v₀ l j,(areaOn h k v₀ l j).thenEq e,?_,?_⟩
  · intro Y L m z d z₀
    let r := e.pull d
    let a := z₀.conv r.rev
    let b := doorOn (h.pull d) (k.wk d) (v₀.pull d) (l.pull d) (j.pull d) a
    exact (b.thenEq (arrowAlong r (k.wk d).same (l.pull d).same a.same)).thenEq
      (Typed.computes (u.pull d) r.second (k.wk d) z₀)
  · intro Y L m z d z₀
    let r := e.pull d
    let a := z₀.conv r.rev
    let b := sonOn (h.pull d) (k.wk d) (v₀.pull d) (l.pull d) (j.pull d) a
    exact (b.thenEq (arrowAlong r (t.wk d).same (j.pull d).same a.same)).thenEq
      (Typed.computes (q.pull d) r.second (t.wk d) z₀)

theorem present (z : Width.Shows E i C B₀ I)
    (u : Typed E I T U) (q : Typed E I (tree i C B₀ T) V) :
    ∃ x, Presents E i C B₀ T x I U V := by
  obtain ⟨v,v₀,e⟩ := z
  exact ⟨_,byCode h k v₀ e u q⟩

end

section
def repeatOf (x : Obj X) : Strip X := fun q _ => x q

theorem sameAt {B : Obj X} (x₀ : TermAt E x B) : Typed E I B (repeatOf x) :=
  fun r _ => x₀.pull r

def Offers (E : Base X) (i : Nat) (C B₀ T t p x : Obj X) :=
  ∃ z, TermAt E z (area i C B₀ T p) ∧ EqAt E (door i C B₀ T p z) t T ∧
    EqAt E (son i C B₀ T p z) x (tree i C B₀ T)

def Includes (E : Base X) (i : Nat) (C B₀ T t p x : Obj X) :=
  ∃ z, TermAt E z (area i C B₀ T p) ∧ EqAt E (door i C B₀ T p z) t T ∧
    Coin E i (tree i C B₀ T) x (son i C B₀ T p z)

theorem Offers.pull (a : Offers E i C B₀ T t p x) (r : Arrow L E m) :
    Offers L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m) (p ∘ m) (x ∘ m) := by
  obtain ⟨_,v,u,w⟩ := a
  exact ⟨_,v.pull r,u.pull r,w.pull r⟩

theorem Includes.pull (a : Includes E i C B₀ T t p x) (r : Arrow L E m) :
    Includes L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m) (p ∘ m) (x ∘ m) := by
  obtain ⟨_,v,u,w⟩ := a
  exact ⟨_,v.pull r,u.pull r,w.pull r⟩

theorem Presents.offers {V : Strip X} (e : Presents E i C B₀ T p I (repeatOf t) V)
    (a₀ : TermAt E a I) (u : EqAt E (get V a) x (tree i C B₀ T)) :
    Offers E i C B₀ T t p x :=
  ⟨_,a₀.conv e.size.rev,e.gate a₀,(e.child a₀).thenEq u⟩

variable [Deep i] [WithW] (h : FamilyOf E i C B₀) (k : Form E T i)
include h k

theorem Offers.includes (a : Offers E i C B₀ T t p x) : Includes E i C B₀ T t p x := by
  obtain ⟨_,j,l,w⟩ := a
  exact ⟨_,j,l,Coin.ofEq (treeAt h k) w.second w.rev⟩

theorem Offers.along (e : EqAt E p q (tree i C B₀ T)) (b : Offers E i C B₀ T t p x) :
    Offers E i C B₀ T t q x := by
  obtain ⟨z,z₀,r,a⟩ := b
  let u := treeAt h k
  let l := h.pull u.drop
  let j := k.wk u.drop
  let g := areaAt l j u.var
  let d := (ObjectTrees.reflChange (.refl E)).more u e.first e.second e
  let v := z₀.conv (d.onValue (univ E i |>.wk u.drop) g)
  let c := d.more g z₀ v z₀.same
  let s := u.drop.comp g.drop
  have k₁ := k.wk s
  let f := h.pull s
  let o := u.var.pull g.drop
  exact ⟨_,v,(c.onValue k₁ (doorAt f k₁ o g.var)).rev.thenEq r,
    (c.onValue (u.wk s) (sonAt f k₁ o g.var)).rev.thenEq a⟩

end

section
def childrenList (i : Nat) (C B₀ T x : Obj X) :=
  ObjectTrees.Free.Menu.tag i C B₀ (tree i C B₀ T) (width i C B₀ T x) (sons i C B₀ T x)

variable [Deep i] [WithW] (h : FamilyOf E i C B₀) (k : Form E T i)
include h k

theorem listed (x₀ : TermAt E x (tree i C B₀ T)) :
    TermAt E (childrenList i C B₀ T x) (ObjectTrees.Free.Menu.list i C B₀ (tree i C B₀ T)) :=
  ObjectTrees.Free.Menu.tagAt h (treeAt h k) (widthAt h k x₀) (sonsAt h k x₀)

theorem fromMenu (t₀ : TermAt E t T)
    (p₀ : TermAt E p (ObjectTrees.Free.Menu.list i C B₀ (tree i C B₀ T))) :
    ∃ x, Presents E i C B₀ T x (ObjectTrees.Free.Menu.dom i C B₀ (tree i C B₀ T) p) (repeatOf t)
      (samples (ObjectTrees.Free.Menu.dom i C B₀ (tree i C B₀ T) p) (tree i C B₀ T)
        (ObjectTrees.Free.Menu.read i C B₀ (tree i C B₀ T) p)) :=
  let a := treeAt h k
  present h k (Width.Shows.atIndex h (ObjectTrees.Free.Menu.codeAt h a p₀)) (sameAt t₀)
    (samplesAt (ObjectTrees.Free.Menu.domAt h a p₀) a (ObjectTrees.Free.Menu.readAt h a p₀))

theorem included (v : TermAt E p (ObjectTrees.Free.Menu.list i C B₀ (tree i C B₀ T)))
    (a : Presents E i C B₀ T x (ObjectTrees.Free.Menu.dom i C B₀ (tree i C B₀ T) p) (repeatOf t)
      (samples (ObjectTrees.Free.Menu.dom i C B₀ (tree i C B₀ T) p) (tree i C B₀ T)
        (ObjectTrees.Free.Menu.read i C B₀ (tree i C B₀ T) p)))
    (y₀ : TermAt E y (tree i C B₀ T))
    (u : ObjectTrees.Free.Menu.Includes E i C B₀ (tree i C B₀ T) (childrenList i C B₀ T y) p)
    (z₀ : TermAt E z (area i C B₀ T y)) :
    Includes E i C B₀ T t x (son i C B₀ T y z) := by
  let d := treeAt h k
  let l := widthAt h k y₀
  let f := sonsAt h k y₀
  obtain ⟨b,b₀,c⟩ := u (.refl E) (z₀.conv (ObjectTrees.Free.Menu.tagDom h d l f).rev)
  let r := ObjectTrees.Free.Menu.tagged h d l f z₀
  let m := ObjectTrees.Free.Menu.itemAt h d v b₀
  let j := Coin.ofEq d r.second r.rev
  let e := a.child b₀
  let w := Coin.ofEq d m e.rev
  exact ⟨b,b₀.conv a.size.rev,a.gate b₀,
    (j.trans c d r.second r.first m).trans w d r.second m e.first⟩

end

end Annotated.Layered.Mahlo.VTree.SmallNames
