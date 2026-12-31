module

public import IIR.Ordinary.Parameters

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 4200

section
set_option maxHeartbeats 550000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)
open Annotated.Layered.StableTest (Present)
open Annotated.Layered.StableTest.Rise
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
variable {t a b : Obj w.X}

section
abbrev AtIndex (w : World) (x : w.D) (a : Obj w.X) :=
  TermAt w.base a (area w.i w.V w.A w.T x.val)

def branchOf (w : World) (x : w.D) {a : Obj w.X} (a₀ : AtIndex w x a) : w.D :=
  ⟨_,sonAt w.sense.syntaxAt.content w.sense.syntaxAt.syntaxTy x.property a₀⟩

abbrev litAt (w : World) (x : w.D) (a : Obj w.X) :=
  w.sees (Place.right w.deck (door w.i w.V w.A w.T x.val a))

theorem isChild (a₀ : AtIndex w x a) (p : litAt w x a) :
    inside w (branchOf w x a₀) x :=
  (w.placement.occurs (branchOf w x a₀).property x.property w.here).mpr
    (w.placement.atSon x.property w.here a₀ p)

theorem visit (p : inside w y x)
    (g : ∀ {v : World} (f : Step w v) {a : Obj v.X} (a₀ : AtIndex v (send f x) a),
      litAt v (send f x) a → sameName v (send f y) (branchOf v (send f x) a₀) → v.endAt) :
    w.endAt := by
  let h := w.placement
  refine h.fromSon x.property (h.imageAt y.property) w.here w.site.stopped
    ((h.occurs y.property x.property w.here).mp p) ?_
  intro Y L m t a r z l a₀ u j
  let b := Step.along w r z l
  let d := w.after r z
  let k := branchOf d (send b x) a₀
  exact g b a₀ u ((d.placement.agrees (send b y).property k.property d.here).mpr j)

theorem offered (h : Offers w.base w.i w.V w.A w.T t x.val y.val)
    (p : w.sees (Place.right w.deck t)) : inside w y x :=
  w.placement.subsumes y.property x.property w.here
    (Offers.includes w.sense.syntaxAt.content w.sense.syntaxAt.syntaxTy h) p

end

section
theorem presentedYes (w : World) :
    ∃ t, TermAt w.base t w.T ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {v : Obj Y},
        Arrow L w.base m → Here L (w.room.to m) v →
        Has L (Place.right (w.deck ∘ m) (t ∘ m)) v := by
  refine ⟨_,equalAt w.sense.syntaxAt w.seed.property w.seed.property,?_⟩
  intro Y L m v r v₀
  rw [equalMove]
  exact sameRefl (w.past r v₀ w.seed)

open ObjectTrees.Free.Menu (list dom item itemAt)
theorem fromList (w : World) {l : Obj w.X} (l₀ : TermAt w.base l (list w.i w.V w.A w.names)) :
    ∃ y : w.D, ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {v t : Obj Y}
      (r : Arrow L w.base m) (v₀ : Here L (w.room.to m) v),
      TermAt L t (dom w.i w.V w.A w.names l ∘ m) →
      ∃ h, inside (w.after r v₀) ⟨item w.i (w.V ∘ m) (w.A ∘ m) (w.names ∘ m) (l ∘ m) t,h⟩
        (w.past r v₀ y) := by
  obtain ⟨t,t₀,p⟩ := presentedYes w
  let d := w.sense.syntaxAt
  obtain ⟨y,b⟩ := fromMenu d.content d.syntaxTy t₀ l₀
  refine ⟨⟨y,b.node⟩,?_⟩
  intro Y L m u a r u₀ a₀
  let k := d.pull r
  let z := itemAt k.content (treeAt k.content k.syntaxTy) (l₀.pull r) a₀
  refine ⟨z,?_⟩
  exact offered ((b.pull r).offers a₀ z.same) (p r u₀)

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

section
set_option maxHeartbeats 245000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)
open Annotated.Layered.StableTest (Present)
open Annotated.Layered.StableTest.Rise
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
variable {t a b : Obj w.X}
namespace Child

abbrev indices (w : World) (x : w.D) := area w.i w.V w.A w.T x.val

omit [Recipes] [WithTrees] in
theorem indicesAt (w : World) (x : w.D) : Form w.base (indices w x) w.i :=
  areaAt w.sense.syntaxAt.content w.sense.syntaxAt.syntaxTy x.property

abbrev fresh (w : World) (x : w.D) : World :=
  let r := (indicesAt w x).drop
  w.after r (w.here.pull r)

def line (w : World) (x : w.D) : Step w (fresh w x) :=
  let r := (indicesAt w x).drop
  .along w r (w.here.pull r) (w.site.stay r (w.here.pull r))

omit [Recipes] [WithTrees] [WithW] [Book] in
theorem areaMoves {X Y : Type} (i : Nat) (V A T x : Obj X) (m : Y → X) :
    area i V A T x ∘ m = area i (V ∘ m) (A ∘ m) (T ∘ m) (x ∘ m) := rfl

omit [Recipes] [WithTrees] [WithW] in
theorem address {Y : Type} {L : Base Y} {m : Y → w.X}
    (_r : Arrow L w.base m) (x : w.D) {a : Obj Y}
    (a₀ : TermAt L a (indices w x ∘ m)) :
    TermAt L a (area w.i (w.V ∘ m) (w.A ∘ m) (w.T ∘ m) (x.val ∘ m)) := by
  rw [← areaMoves]
  exact a₀

def item (w : World) (x : w.D) : (fresh w x).D :=
  let b := indicesAt w x
  let h := w.sense.syntaxAt.pull b.drop
  ⟨_,sonAt h.content h.syntaxTy (x.property.pull b.drop) (address b.drop x b.var)⟩

abbrev guard (w : World) (x : w.D) :=
  Place.right (w.deck ∘ Prod.fst)
    (door w.i (w.V ∘ Prod.fst) (w.A ∘ Prod.fst) (w.T ∘ Prod.fst)
      (x.val ∘ Prod.fst) (Prod.snd : Obj (w.X × Word)))

def active (w : World) (x : w.D) {v : World} (a : Step (fresh w x) v) : Prop :=
  ∀ P : (v : World) → ((fresh w x).D → v.D) → Prop,
    (∀ {Y : Type} {L : Base Y} {m : Y → (fresh w x).X} {t : Obj Y}
      (r : Arrow L (fresh w x).base m) (u : Here L ((fresh w x).room.to m) t),
      Way L ((fresh w x).room.to m) ((fresh w x).term ∘ m) t →
      Has L (guard w x ∘ m) t → P ((fresh w x).after r u) ((fresh w x).past r u)) →
    P v (send a)

omit [Recipes] [WithTrees] in
theorem activate {Y : Type} {L : Base Y} {m : Y → (fresh w x).X} {t : Obj Y}
    (r : Arrow L (fresh w x).base m) (u : Here L ((fresh w x).room.to m) t)
    (e : Way L ((fresh w x).room.to m) ((fresh w x).term ∘ m) t)
    (g : Has L (guard w x ∘ m) t) :
    active w x (.along (fresh w x) r u e) :=
  fun _ p => p r u e g

theorem hits (a : Step (fresh w x) v) (g : active w x a) :
    inside v (send a (item w x)) (send a (send (line w x) x)) := by
  refine g (fun v f => inside v (f (item w x)) (f (send (line w x) x))) ?_
  intro Y L m t r u _ h
  let p := indicesAt w x
  let d := p.drop.comp r
  let s := w.placement.pull d
  let y₀ := x.property.pull d
  let u₀ := address d x (p.var.pull r)
  let z₀ := sonAt s.small.syntaxAt.content s.small.syntaxAt.syntaxTy y₀ u₀
  exact (s.occurs z₀ y₀ u).mpr (s.atSon y₀ u u₀ h)

end Child
end Annotated.Layered.Mahlo.VTree.SmallNames

end

section
set_option maxHeartbeats 550000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)
open Annotated.Layered.StableTest (Present)
open Annotated.Layered.StableTest.Rise
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
variable {t a b : Obj w.X}
namespace Child

def Returns (w : World) (x : w.D) (v : World) (f : w.D → v.D) : Prop :=
  ∀ z : v.D, inside v z (f x) →
    (∀ ⦃u : World⦄ (a : Step v u) (b : Step (fresh w x) u),
       (∀ y, send a (f y) = send b (send (line w x) y)) →
       Equal localDiagram (w:=u) (send b (item w x)) (send a z) → active w x b → u.endAt) →
    v.endAt

theorem cover (x : w.D) (f : Step w v) : Returns w x v (send f) := by
  refine single f (Returns w x) ?_
  intro Y L m t r v₀ path z p k
  let u := w.after r v₀
  let y := w.past r v₀ x
  let h := u.placement
  refine h.fromSon y.property (h.imageAt z.property) u.here u.site.stopped
    ((h.occurs z.property y.property u.here).mp p) ?_
  intro Z N n o a g o₀ edge a₀ sig link
  let j := r.comp g
  let b := insertOver j (indicesAt w x) a₀
  let l := w.site.chain j (w.here.pull j) (v₀.pull g) o₀ (path.pull g) edge
  let s := Step.along (fresh w x) b o₀ l
  let t' := Step.along u g o₀ edge

  refine k t' s (fun _ => rfl) ?_ (activate b o₀ l sig)
  let t := send t' z
  let d := send s (item w x)
  let q := u.after g o₀
  apply (extensional q d t).mp
  exact sameSym ((q.placement.agrees t.property d.property q.here).mpr link)

def slot (w : World) (x : w.D) : Slot localDiagram (w:=w) x where
  fresh := fresh w x
  line := line w x
  item := item w x
  active := fun ⦃_⦄ f => active w x f
  hits := fun {_} f => hits f
  cover := fun {_} f => cover x f

end Child
end Annotated.Layered.Mahlo.VTree.SmallNames

end

end

section
set_option maxHeartbeats 545000
set_option maxRecDepth 4000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)
open Inner (Possible)
open ObjectTrees.Free
open Annotated.Layered.StableTest StableTest.Rise
open IIR.Beth.Frame IIR.Beth.Diagram
open ObjectTrees.Free.Menu (list dom item)

section
open Child (indicesAt fresh)

theorem Supplied.bound (d : Supplied w) (x : w.D)
    (A : Code (k+1)) (σ : (fresh w x).args k)
    (h : At (fresh w x) σ (.ex (formula A))) :
    ∃ l, TermAt w.base l (w.indexed.lists w.i) ∧
      RoomFor (fresh w x) A σ (l ∘ Prod.fst) := by
  let j := indicesAt w x
  let a := w.sense.syntaxAt
  let e := Width.Shows.atIndex a.content (widthAt a.content a.syntaxTy x.property)
  obtain ⟨l,l₀,ans⟩ := d.unify j e (questionsAt (fresh w x) A σ) (possibleOf A h)
  refine ⟨l,l₀,?_⟩
  intro Y L m r
  exact ans (j.drop.comp r) (j.var.pull r)

end

section
theorem Supplied.provide (d : Supplied w) (x : w.D)
    (A : Code (k+2)) (b : SetLogic.Matrix (formula A)) (ρ : w.args k)
    (h : At w ρ (IIR.RecursiveMahlo.ask (formula A))) :
    ∃ y, Bound localDiagram (formula A) (w:=w) ρ x y := by
  let a := Child.line w x
  let j := Child.indicesAt w x
  let z := Child.item w x
  let σ := cons z (move a ρ)
  obtain ⟨l,l₀,t⟩ := d.bound x A σ (h a z)
  obtain ⟨y,g⟩ := fromList w l₀
  have e : Serves w l y := g
  have q : Serves (Child.fresh w x) (l ∘ Prod.fst) (send a y) := e.future j.drop (w.here.pull j.drop)
  refine ⟨y,(Child.slot w x).enough (extended w) b ?_⟩
  intro v f _ no
  refine t.enough q f ?_
  intro u p i m n
  apply no p i m
  change At u (cons i (frame.move p (frame.move f (cons z (move a ρ))))) (formula A) at n
  change At u (cons i (cons (send p (send f z)) (move p (move f (move a ρ))))) (formula A)
  erw [Frame.insert (M:=frame) f (move a ρ) z, Frame.insert (M:=frame) p] at n
  exact n

end

section
variable {C : SetLogic.F (k+2)}

theorem smallBound (d : Supplied w) (b : SetLogic.Matrix C)
    (t : Rise.Ready localDiagram C (w:=w) ρ x) :
    ∃ y, Bound localDiagram C (w:=w) ρ x y := by
  obtain ⟨A,g⟩ := Bounded.reify (guardBounded b)
  have h : At w (cons x ρ) (IIR.RecursiveMahlo.ask (guardMatrix C)) := t.global
  have c := guardBounded b
  rw [← g] at h c
  obtain ⟨y,j⟩ := d.provide x A c _ h
  rw [g] at j
  exact ⟨y,j.unguard⟩

def Provision (w : World) : Prop :=
  ∀ ⦃v : World⦄, Step w v → Supplied v

theorem collection (d : Provision w) (b : SetLogic.Matrix C) :
    Present localDiagram w (SetLogic.close (SetLogic.collect C)) := by
  apply withParams
  intro v f ρ u a x
  apply Diagram.imply (A:=Rise.query C) (B:=.ex (Rise.result C))
  intro t m h
  rw [Frame.insert] at h ⊢
  obtain ⟨y,p⟩ := smallBound (d (.comp f (.comp a m))) b (Rise.ask h)
  apply Frame.Truth.pack _ y
  exact p.answer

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
def Above (E : Base X) (i : Nat) (C B₀ T t p x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
    TermAt L a (area i C B₀ T x ∘ m) →
    TermAt L b (area i (C ∘ m) (B₀ ∘ m) (T ∘ m)
      (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) a)) →
    Includes L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m) (p ∘ m)
      (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) a) b)

theorem Above.pull (u : Above E i C B₀ T t p x) (r : Arrow L E m) :
    Above L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m) (p ∘ m) (x ∘ m) :=
  fun z => u (r.comp z)

variable [Deep i] [WithW] (h : FamilyOf E i C B₀) (k : Form E T i)
include h k

def SpansBranches (E : Base X) (i : Nat) (C B₀ T t p I : Obj X) (d : Family X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) →
    TermAt L b (area i (C ∘ m) (B₀ ∘ m) (T ∘ m) (fill (relabel d m) a)) →
    Includes L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m) (p ∘ m)
      (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (fill (relabel d m) a) b)

omit h k [Book] in
theorem childrenMove (i : Nat) (C B₀ T x : Obj X) (m : Y → X) :
    childrenList i C B₀ T x ∘ m =
      childrenList i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) := rfl

omit h k [Book] in
theorem treeMove (i : Nat) (C B₀ T : Obj X) (m : Y → X) :
    tree i C B₀ T ∘ m = tree i (C ∘ m) (B₀ ∘ m) (T ∘ m) := rfl

omit h k [Book] in
theorem listMove (i : Nat) (C B₀ T : Obj X) (m : Y → X) :
    ObjectTrees.Free.Menu.list i C B₀ T ∘ m = ObjectTrees.Free.Menu.list i (C ∘ m) (B₀ ∘ m) (T ∘ m) := rfl

theorem loaded {v : Family X} (d : Form E I i)
    (y₀ : TermAt d.bind v (next (tree i C B₀ T))) :
    TermAt d.bind (childrenList i (next C) (next B₀) (next T) v)
      (next (ObjectTrees.Free.Menu.list i C B₀ (tree i C B₀ T))) := by
  change TermAt _ _ (ObjectTrees.Free.Menu.list i C B₀ (tree i C B₀ T) ∘ Prod.fst)
  rw [listMove, treeMove]
  exact listed (h.pull d.drop) (k.wk d.drop) y₀

theorem collectFamily (c : Width.Closed E i C B₀) (t₀ : TermAt E t T)
    {v : Family X} (d : Form E I i) (z : Width.Shows E i C B₀ I)
    (y₀ : TermAt d.bind v (next (tree i C B₀ T))) :
    ∃ p, TermAt E p (tree i C B₀ T) ∧ SpansBranches E i C B₀ T t p I v := by
  let l := loaded h k d y₀
  obtain ⟨q,q₀,u⟩ := ObjectTrees.Free.Menu.merge h (treeAt h k) c d z l
  obtain ⟨p,b⟩ := fromMenu h k t₀ q₀
  refine ⟨p,b.node,?_⟩
  intro Y L m x y r x₁ y₁
  let e := along r d x₁
  have hq := ObjectTrees.Free.Menu.Includes.pull u e
  rw [childrenMove] at hq
  exact included (h.pull r) (k.wk r) (q₀.pull r) (b.pull r)
    (y₀.pull e) hq y₁

omit h k [Book] in
theorem sonMove (i : Nat) (C B₀ T x : Obj X) (m : Y → X) (a : Obj Y) :
    fill (relabel (son i (next C) (next B₀) (next T) (next x) Prod.snd) m) a =
      son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) a := rfl

omit h k [Deep i] [WithW] in
theorem asAbove
    (l : SpansBranches E i C B₀ T t p (area i C B₀ T x)
      (son i (next C) (next B₀) (next T) (next x) Prod.snd)) :
    Above E i C B₀ T t p x := by
  intro Y L m a b r a₀ b₀
  rw [← sonMove] at b₀ ⊢
  exact l r a₀ b₀

theorem unionBound (c : Width.Closed E i C B₀) (t₀ : TermAt E t T)
    (x₀ : TermAt E x (tree i C B₀ T)) :
    ∃ p, TermAt E p (tree i C B₀ T) ∧ Above E i C B₀ T t p x := by
  let d := areaAt h k x₀
  let j := h.pull d.drop
  let a := k.wk d.drop
  let y₀ := sonAt j a (x₀.pull d.drop) d.var
  obtain ⟨p,p₀,b⟩ := collectFamily h k c t₀ d (Width.Shows.atIndex h (widthAt h k x₀)) y₀
  exact ⟨p,p₀,asAbove b⟩

end

section
open Place.Registry (pad plus down retract)
open Annotated.Layered.Script.Arithmetic (branchSame branchLeft branchRight toggle)

def chooseTwo (i : Nat) (W x y : Obj X) : Strip X :=
  fun q z => toggle i W x y (Place.atW (down 0 i (hold Write.bool)) (hold z)) q

theorem twoTyped [Layered.Fits i] {W : Obj X}
    (a : Form E W i) (x₀ : TermAt E x W) (y₀ : TermAt E y W) :
    Typed E (pad 0 i (hold Write.bool)) W (chooseTwo i W x y) :=
  fun r z₀ => Arithmetic.branchAt (a.wk r) (x₀.pull r) (y₀.pull r)
      (project (bit _) (one _ i) z₀)

variable [Deep i] [WithW] (h : FamilyOf E i C B₀) (k : Form E T i)
include h k

theorem pairing (u : Width.Shows E i C B₀ (pad 0 i (hold Write.bool))) (t₀ : TermAt E t T)
    (x₀ : TermAt E x (tree i C B₀ T)) (y₀ : TermAt E y (tree i C B₀ T)) :
    ∃ p, TermAt E p (tree i C B₀ T) ∧ Offers E i C B₀ T t p x ∧ Offers E i C B₀ T t p y := by
  let a := treeAt h k
  obtain ⟨p,v⟩ := present h k u (sameAt t₀) (twoTyped a x₀ y₀)
  let b := bit E
  let r := (branchSame a x₀ y₀ (retract (j := i) b (trueBit E))).thenEq
    (branchLeft a x₀ y₀)
  let l := (branchSame a x₀ y₀ (retract (j := i) b (falseBit E))).thenEq
    (branchRight a x₀ y₀)
  exact ⟨p,v.node, v.offers (plus (j := i) b (trueBit E)) r,
    v.offers (plus (j := i) b (falseBit E)) l⟩

theorem empty (u : Width.Shows E i C B₀ (void i)) (t₀ : TermAt E t T) :
    ∃ p, TermAt E p (tree i C B₀ T) ∧ Same E (area i C B₀ T p) (void i) i := by
  let a := treeAt h k
  obtain ⟨p,r⟩ := present h k u (sameAt t₀) (samplesAt (voidType E i) a (trivializeAt i a))
  exact ⟨p,r.node,r.size⟩

end

section
open Place.Registry (pad plus down retract up)
open Annotated.Layered.Script.Arithmetic (Success Course Num)

def singletonOf (i : Nat) (C B₀ T t v x : Obj X) :=
  plant i C B₀ T v (pack (hold (unit i)) T (repeatOf t))
    (pack (hold (unit i)) (tree i C B₀ T) (repeatOf x))
def onward (i : Nat) (C B₀ T t v : Obj X) : Success X :=
  fun q _ a => singletonOf i C B₀ T t v (hold a) q

def seq (i : Nat) (W z : Obj X) (l : Success X) (n : Obj X) :=
  Arithmetic.applied i (next W) (Arithmetic.runNat i (next W) z l) n

section
variable [Deep i] [WithW] (h : FamilyOf E i C B₀) (k : Form E T i)
  (t₀ : TermAt E t T) (v₀ : TermAt E v C) (e₀ : Same E (see i C B₀ v) (hold (unit i)) i)
include h k t₀ v₀ e₀

theorem singleAt (x₀ : TermAt E x (tree i C B₀ T)) :
    TermAt E (singletonOf i C B₀ T t v x) (tree i C B₀ T) :=
  (byCode h k v₀ e₀ (sameAt t₀) (sameAt x₀)).node

theorem singleHas (x₀ : TermAt E x (tree i C B₀ T)) :
    Offers E i C B₀ T t (singletonOf i C B₀ T t v x) x :=
  (byCode h k v₀ e₀ (sameAt t₀) (sameAt x₀)).offers (Script.sole E i) x₀.same

omit h k t₀ v₀ e₀ [Book] in
theorem onwardMove (i : Nat) (C B₀ T t v : Obj X) (m : Y → X) (n x : Obj Y) :
    (fun y => onward i C B₀ T t v (m y) (n y) (x y)) =
      singletonOf i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m) (v ∘ m) x := rfl

theorem course (z₀ : TermAt E z (tree i C B₀ T)) :
    Course E i (next (tree i C B₀ T)) z (onward i C B₀ T t v) := by
  refine ⟨(treeAt h k).wk (Arithmetic.nat E).drop,z₀,?_⟩
  intro Y L m n x r _ x₀
  rw [onwardMove]
  exact singleAt (h.pull r) (k.wk r) (t₀.pull r) (v₀.pull r) (e₀.pull r) x₀

omit h k t₀ v₀ e₀ [WithW] [Book] in
theorem seqMove (i : Nat) (W z : Obj X) (l : Success X) (x : Obj X) :
    fill (seq i (next W) (next z) (l ∘ Prod.fst) Prod.snd) x = seq i W z l x := rfl

end
variable [Deep i] [WithComputation]
theorem seqEq {W : Obj X} {l : Success X}
    (a₀ : Form E W i) (c : Course E i (next W) z l) (e : EqAt E x y (hold Counting.ℕᵢ)) :
    EqAt E (seq i W z l x) (seq i W z l y) W := by
  let p := Arithmetic.nat E
  let b : TermAt p.bind (seq i (next W) (next z) (l ∘ Prod.fst) Prod.snd) (next W) :=
    (c.pull p.drop).apply p.var
  rw [← seqMove i W z l x, ← seqMove i W z l y]
  exact sameBody p (a₀.wk p.drop) b e.first e.second e

end

end Annotated.Layered.Mahlo.VTree.SmallNames
