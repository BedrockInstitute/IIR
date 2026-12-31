module

public import IIR.Ordinary.Extension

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
open ObjectTrees.Free
open Annotated.Layered.Tableau

section
variable {p q r h₀ u e d r₀ : Obj X}
open Place.Registry (pad plus down retract up)
open Annotated.Layered.Script.Arithmetic (Success Course Num)

section
def terms (i : Nat) (W z : Obj X) (l : Success X) : Strip X :=
  fun q x => seq i W z l (atW (down 0 i (hold Counting.ℕᵢ)) (hold x)) q

def naturals (i : Nat) : Obj X := pad 0 i (hold Counting.ℕᵢ)

omit [Book] in
theorem termsEq (i : Nat) (W z : Obj X) (l : Success X) (m : Y → X) (x : Obj Y) :
    get (terms i W z l ∘ m) x =
    seq i (W ∘ m) (z ∘ m) (l ∘ m) (atW (down 0 i (hold Counting.ℕᵢ)) x) := rfl

variable [WithComputation] [Deep i]

theorem termsTyped {W : Obj X} {l : Success X} (c : Course E i (next W) z l) :
    Typed E (naturals i) W (terms i W z l) := by
  intro Y L m a r a₀
  rw [termsEq]
  exact (c.pull r).apply (project (Arithmetic.nat L) (one L i) a₀)

theorem termsOn {W : Obj X} {l : Success X}
    (h : Form E W i) (c : Course E i (next W) z l) (x₀ : Num E x) :
    EqAt E (get (terms i W z l) (up 0 i (hold Counting.ℕᵢ) x)) (seq i W z l x) W := by
  have a := termsEq i W z l id (up 0 i (hold Counting.ℕᵢ) x)
  change get (terms i W z l) (up 0 i (hold Counting.ℕᵢ) x) = _ at a
  rw [a]
  exact seqEq h c (retract (j := i) (Arithmetic.nat E) x₀)

variable [WithW] (h : FamilyOf E i C B₀) (k : Form E T i)
  (t₀ : TermAt E t T) (v₀ : TermAt E v C) (e₀ : Same E (see i C B₀ v) (hold (unit i)) i)
include h k t₀ v₀ e₀

def term (i : Nat) (C B₀ T t v z n : Obj X) :=
  seq i (tree i C B₀ T) z (onward i C B₀ T t v) n

theorem nextTerm (z₀ : TermAt E z (tree i C B₀ T)) (x₀ : Num E x) :
    Offers E i C B₀ T t (term i C B₀ T t v z (Arithmetic.succ x))
      (term i C B₀ T t v z x) := by
  let c := course h k t₀ v₀ e₀ z₀
  have e := c.endEq x₀
  have f := onwardMove i C B₀ T t v id x (term i C B₀ T t v z x)
  change EqAt E (term i C B₀ T t v z (Arithmetic.succ x))
    (fun y => onward i C B₀ T t v y (x y) (term i C B₀ T t v z x y)) (tree i C B₀ T) at e
  change _ = singletonOf i C B₀ T t v (term i C B₀ T t v z x) at f
  have b := singleHas h k t₀ v₀ e₀ (c.apply x₀)
  rw [show (fun y => onward i C B₀ T t v y (x y) (term i C B₀ T t v z x y)) = _ from f] at e
  exact Offers.along h k e.rev b

end

section
/-- Every position of this label sequence has a later set containing the same label.
The source child guard need not be known to be true. -/
structure Endless (E : Base X) (i : Nat) (C B₀ T t p : Obj X) : Prop where
  node : TermAt E p (tree i C B₀ T)
  starts : ∃ a, TermAt E a (area i C B₀ T p) ∧ EqAt E (door i C B₀ T p a) t T
  advances : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (area i C B₀ T p ∘ m) → ∃ b, TermAt L b (area i C B₀ T p ∘ m) ∧
      EqAt L (door i (C ∘ m) (B₀ ∘ m) (T ∘ m) (p ∘ m) b) (t ∘ m) (T ∘ m) ∧
      Offers L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m)
        (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (p ∘ m) b)
        (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (p ∘ m) a)

theorem Endless.pull (u : Endless E i C B₀ T t p) (r : Arrow L E m) :
    Endless L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m) (p ∘ m) :=
  ⟨u.node.pull r,by
    obtain ⟨a,a₀,e⟩ := u.starts
    exact ⟨_,a₀.pull r,e.pull r⟩,fun d => u.advances (r.comp d)⟩

theorem Offers.adjust (u : Offers E i C B₀ T t p x) (e : EqAt E x y (tree i C B₀ T)) :
    Offers E i C B₀ T t p y := by
  obtain ⟨a,a₀,f,d⟩ := u
  exact ⟨a,a₀,f,d.thenEq e⟩

def Represents (E : Base X) (i : Nat) (C B₀ T t v z p : Obj X) : Prop :=
  Presents E i C B₀ T p (naturals i) (repeatOf t)
    (terms i (tree i C B₀ T) z (onward i C B₀ T t v))

theorem Represents.pull (u : Represents E i C B₀ T t v z p) (r : Arrow L E m) :
    Represents L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (t ∘ m) (v ∘ m) (z ∘ m) (p ∘ m) :=
  Presents.pull u r

end

end

section
variable {p q r h₀ e d r₀ : Obj X}
open Place.Registry (pad plus down retract up)
open Annotated.Layered.Script.Arithmetic (Success Course Num)
variable [Deep i] [WithW] [WithComputation]
  (h : FamilyOf E i C B₀) (k : Form E T i)
  (t₀ : TermAt E t T) (v₀ : TermAt E v C) (e₀ : Same E (see i C B₀ v) (hold (unit i)) i)
  (z₀ : TermAt E z (tree i C B₀ T)) (u : Represents E i C B₀ T t v z p)
include h k t₀ v₀ e₀ z₀ u

theorem reach (x₀ : Num E x) :
    Offers E i C B₀ T t p (term i C B₀ T t v z x) :=
  Presents.offers u (plus (j := i) (Arithmetic.nat E) x₀)
    (termsOn (treeAt h k) (course h k t₀ v₀ e₀ z₀) x₀)

theorem ascend (a₀ : TermAt E a (area i C B₀ T p)) :
    ∃ b, TermAt E b (area i C B₀ T p) ∧ EqAt E (door i C B₀ T p b) t T ∧
      Offers E i C B₀ T t (son i C B₀ T p b) (son i C B₀ T p a) := by
  let a₁ := a₀.conv (Presents.size u)
  let n₀ := project (Arithmetic.nat E) (one E i) a₁
  obtain ⟨b,b₀,f,g⟩ := reach h k t₀ v₀ e₀ z₀ u (Arithmetic.increment n₀)
  let j := nextTerm h k t₀ v₀ e₀ z₀ n₀
  let l := Presents.child u a₁
  exact ⟨b,b₀,f,(Offers.along h k g.rev j).adjust l.rev⟩

theorem buildEndless : Endless E i C B₀ T t p := by
  refine ⟨Presents.node u,?_,?_⟩
  · obtain ⟨a,a₀,g,_⟩ := reach h k t₀ v₀ e₀ z₀ u (Arithmetic.start E)
    exact ⟨a,a₀,g⟩
  intro Y L m a r a₀
  exact ascend (h.pull r) (k.wk r) (t₀.pull r) (v₀.pull r)
    (e₀.pull r) (z₀.pull r) (u.pull r) a₀

omit v₀ e₀ z₀ u in
theorem infinite (l₀ : Width.Shows E i C B₀ (void i))
    (l₁ : Width.Shows E i C B₀ (hold (unit i))) (ln : Width.Shows E i C B₀ (naturals i)) :
    ∃ p, Endless E i C B₀ T t p := by
  obtain ⟨z,z₀,_⟩ := empty h k l₀ t₀
  obtain ⟨v,v₀,e⟩ := l₁
  let c := course h k t₀ v₀ e z₀
  obtain ⟨p,r⟩ := present h k ln (sameAt t₀) (termsTyped c)
  exact ⟨p,buildEndless h k t₀ v₀ e z₀ r⟩

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

section
set_option maxRecDepth 4200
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
open Place.Registry (pad)

/-- Data on the width family and one guard lit at this world. -/
structure EquippedAt (w : World) : Prop where
  sum : ObjectTrees.Free.Width.Closed w.base w.i w.V w.A
  lower : ObjectTrees.Free.Width.Shows w.base w.i w.V w.A (void w.i)
  one : ObjectTrees.Free.Width.Shows w.base w.i w.V w.A (hold (unit w.i))
  two : ObjectTrees.Free.Width.Shows w.base w.i w.V w.A (pad 0 w.i (hold Write.bool))
  number : ObjectTrees.Free.Width.Shows w.base w.i w.V w.A (naturals w.i)
  yes : ∃ t, TermAt w.base t w.T ∧ w.sees (Place.right w.deck t)

omit [Recipes] [WithTrees] [WithW] in
theorem EquippedAt.next (d : EquippedAt w) (f : Step w v) : EquippedAt v := by
  induction f with
  | stay => exact d
  | comp _ _ g l => exact l (g d)
  | along w r u e =>
    obtain ⟨t,t₀,h⟩ := d.yes
    let s := w.sense.fixed (GeneralIIR.Tight.Section.Arrow.refl _) t₀
    exact ⟨d.sum.pull r,d.lower.pull r,d.one.pull r,d.two.pull r,d.number.pull r,
      _,t₀.pull r,s.move r (w.here.pull r) u e (h.pull r)⟩

theorem twoMembers (d : EquippedAt w) (x y : w.D) :
    ∃ z : w.D, inside w x z ∧ inside w y z := by
  obtain ⟨t,t₀,h⟩ := d.yes
  let q := w.sense.syntaxAt
  obtain ⟨z,z₀,a,b⟩ := pairing q.content q.syntaxTy d.two t₀ x.property y.property
  exact ⟨⟨z,z₀⟩,offered a h,offered b h⟩

theorem pairProperty (d : EquippedAt w) : Pairs localDiagram w :=
  fun _ b => twoMembers (d.next b)

end

section
def ContainsPairs (w : World) (x z : w.D) : Prop :=
  ∃ t, TermAt w.base t w.T ∧ w.sees (Place.right w.deck t) ∧
    Above w.base w.i w.V w.A w.T t z.val x.val

omit [Recipes] [WithTrees] [WithW] in
theorem ContainsPairs.next (h : ContainsPairs w x z) (f : Step w v) :
    ContainsPairs v (send f x) (send f z) := by
  induction f with
  | stay => exact h
  | comp _ _ g l => exact l (g h)
  | along w r u e =>
    obtain ⟨t,t₀,h,q⟩ := h
    let s := w.sense.fixed (GeneralIIR.Tight.Section.Arrow.refl _) t₀
    exact ⟨_,t₀.pull r,s.move r (w.here.pull r) u e (h.pull r),q.pull r⟩

theorem ContainsPairs.includes (h : ContainsPairs w x z)
    (a₀ : AtIndex w x a) (b₀ : AtIndex w (branchOf w x a₀) b) :
    inside w (branchOf w (branchOf w x a₀) b₀) z := by
  obtain ⟨t,_,d,q⟩ := h
  let y := branchOf w (branchOf w x a₀) b₀
  exact w.placement.subsumes y.property z.property w.here
    (q (GeneralIIR.Tight.Section.Arrow.refl _) a₀ b₀) d

omit [Recipes] [WithTrees] in
theorem childAfter (f : Step w v) (a₀ : AtIndex w x a) :
    ∃ b, ∃ b₀ : AtIndex v (send f x) b, send f (branchOf w x a₀) = branchOf v (send f x) b₀ := by
  refine single f (fun u g => ∃ b, ∃ b₀ : AtIndex u (g x) b,
      g (branchOf w x a₀) = branchOf u (g x) b₀) ?_
  intro Y L m t r j _
  exact ⟨a ∘ m,a₀.pull r,rfl⟩

end

section
theorem underTwo {p : w.D} (h : ContainsPairs w x z) (e : inside w y x) (d : inside w p y) :
    inside w p z := by
  refine recover p z ?_
  intro v f reject
  refine visit (persist f e) ?_
  intro u g a a₀ _ eq
  let i := f.comp g
  have j := (resize (sameRefl (send i p)) eq).mp (persist i d)
  refine visit j ?_
  intro l q b b₀ _ eq'
  apply reject (g.comp q)
  apply (resize eq' (sameRefl (send (i.comp q) z))).mpr
  obtain ⟨a',a₁,y'⟩ := childAfter q a₀
  have r : ∀ {y : l.D} (o : y = branchOf l (send (i.comp q) x) a₁)
      (b₁ : AtIndex l y b), inside l (branchOf l y b₁) (send (i.comp q) z) := by
    intro y₁ c b₁
    subst y₁
    exact (h.next (i.comp q)).includes a₁ b₁
  exact r y' b₀

theorem unionProperty (d : EquippedAt w) : Unions localDiagram w := by
  intro (v : World) (f : Step w v) (x : v.D)
  let l := d.next f
  obtain ⟨t,t₀,p⟩ := l.yes
  let j := v.sense.syntaxAt
  obtain ⟨z,z₀,r⟩ := unionBound j.content j.syntaxTy l.sum t₀ x.property
  let b : v.D := ⟨z,z₀⟩
  have u : ContainsPairs v x b := ⟨t,t₀,p,r⟩
  refine ⟨b,?_⟩
  intro o g y e q a m k
  exact underTwo (u.next (g.comp a)) (persist a e) k

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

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
variable {c : Code (k+1)}

structure Slice (E : Base X) (i : Nat) (C B₀ T : Obj X) (s : Ops X)
    (c : Code (k+1)) (ρ : Fin k → Obj X) (x y : Obj X) : Prop where
  node : TermAt E y (tree i C B₀ T)
  size : Same E (area i C B₀ T y) (area i C B₀ T x) i
  children : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (area i C B₀ T x ∘ m) →
    EqAt L (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (y ∘ m) a)
      (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) a) (tree i C B₀ T ∘ m)
  tests : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (area i C B₀ T x ∘ m) →
    EqAt L (door i (C ∘ m) (B₀ ∘ m) (T ∘ m) (y ∘ m) a)
      ((s.to m).pair (door i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) a)
        (matrix i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) c
          (SetLogic.cons (son i (C ∘ m) (B₀ ∘ m) (T ∘ m) (x ∘ m) a) (change ρ m)))) (T ∘ m)

theorem Slice.pull (u : Slice E i C B₀ T s c ρ x y) (r : Arrow L E m) :
    Slice L i (C ∘ m) (B₀ ∘ m) (T ∘ m) (s.to m) c (change ρ m) (x ∘ m) (y ∘ m) :=
  ⟨u.node.pull r, u.size.pull r, fun d => u.children (r.comp d), fun d => u.tests (r.comp d)⟩

variable [Deep i] [WithW] (h : Circuit E i C B₀ T s M D)
include h

theorem restrictBy (g : Env E i C B₀ T ρ)
    (x₀ : TermAt E x (tree i C B₀ T)) (c : Code (k+1)) :
    ∃ y, Slice E i C B₀ T s c ρ x y := by
  let p := lightsAt h x₀
  let q := subRows (matrixSound i c) h g x₀
  let f := h.syntaxAt.content
  let t := h.syntaxAt.syntaxTy
  let z := ObjectTrees.Free.Width.Shows.atIndex f (widthAt f t x₀)
  obtain ⟨y,d⟩ := present f t z (p.joint h q).typed
    (samplesAt p.size (treeAt f t) (sonsAt f t x₀))
  refine ⟨y,d.node,d.size,fun r => d.children r,?_⟩
  intro Y L m a r a₀
  have e := d.gates r a₀
  rw [← matrixAtSon]
  exact e

theorem Slice.read (u : Slice E i C B₀ T s c ρ x y)
    (g : Env E i C B₀ T ρ) (x₀ : TermAt E x (tree i C B₀ T))
    (a₀ : TermAt E a (area i C B₀ T x)) (w₀ : Here E M w) :
    Has E (Mahlo.Place.right D (door i C B₀ T y a)) w ↔
      Has E (Mahlo.Place.right D (door i C B₀ T x a)) w ∧
      Has E (val i C B₀ T s M D c (SetLogic.cons (son i C B₀ T x a) ρ)) w := by
  let f := h.syntaxAt.content
  let t := h.syntaxAt.syntaxTy
  let b := (lightsAt h x₀).item (.refl E) a₀
  let d := matrixSound i c h (g.more (sonAt f t x₀ a₀))
  have e := u.tests (.refl E) a₀
  exact ((Express.change (Express.meet b h d) h e).here w₀).trans (paired b.stable d.stable w₀)

end Annotated.Layered.Mahlo.VTree.SmallNames

end

set_option maxRecDepth 4200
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
open SetLogic (cons)

section
open Annotated.Layered.Tableau
open ObjectTrees.Free
open Bounded (Code)
variable {c : Code (k+1)}

def Selection (w : World) (c : Code (k+1)) (ρ : w.args k) (x z : w.D) :=
  Slice w.base w.i w.V w.A w.T w.ops c (values w ρ) x.val z.val

omit [Recipes] [WithTrees] [WithW] in
theorem Selection.next (h : Selection w c ρ x z) (f : Step w v) :
    Selection v c (move f ρ) (send f x) (send f z) := by
  induction f with
  | stay => exact h
  | comp _ _ g l => exact l (g h)
  | along w r u _ => exact Slice.pull h r

theorem exchangeOne (c : Code (k+1)) (ρ : w.args k)
    (eq : sameName w x y) (d : reads w c (cons x ρ)) : reads w c (cons y ρ) := by
  apply w.placement.rewriteAt c (valuesAt w (cons x ρ)) (valuesAt w (cons y ρ)) w.here _ d
  intro j
  cases j using Fin.cases with
  | zero => exact eq
  | succ j => exact sameRefl (ρ j)

theorem Selection.sameChild (h : Selection w c ρ x z)
    (a₀ : AtIndex w x a) (a₁ : AtIndex w z a) :
    sameName w (branchOf w z a₁) (branchOf w x a₀) := by
  let p := branchOf w z a₁
  let q := branchOf w x a₀
  let e := Slice.children h (GeneralIIR.Tight.Section.Arrow.refl _) a₀
  let d := treeAt w.sense.syntaxAt.content w.sense.syntaxAt.syntaxTy
  exact (w.placement.agrees p.property q.property w.here).mpr
    (w.placement.identical p.property q.property w.here (Coin.ofEq d p.property e))

omit [Recipes] [WithTrees] in
theorem Selection.criterion (h : Selection w c ρ x z) (a₀ : AtIndex w x a) :
    litAt w z a ↔ litAt w x a ∧ reads w c (cons (branchOf w x a₀) ρ) := by
  unfold reads test
  rw [valuesCons]
  exact Slice.read w.sense h (valuesAt w ρ) x.property a₀ w.here

end

section
open Bounded (Code)
variable {c : Code (k+1)}

section
theorem Selection.visit (h : Selection w c ρ x z) (q : inside w y z)
    (g : ∀ {v : World} (f : Step w v), inside v (send f y) (send f x) →
        reads v c (cons (send f y) (move f ρ)) → v.endAt) : w.endAt := by
  refine SmallNames.visit q ?_
  intro v f a a₀ u e
  let t := h.next f
  let a₁ := a₀.conv (Slice.size t)
  let b := sameTrans e (t.sameChild a₁ a₀)
  obtain ⟨u₀,p⟩ := (t.criterion a₁).mp u
  exact g f ((resize b (sameRefl _)).mpr (isChild a₁ u₀))
    (exchangeOne c _ (sameSym b) p)

omit [Recipes] [WithTrees] [WithW] in
theorem moveCons (f : Step w v) (x : w.D) (ρ : w.args k) :
    move f (cons x ρ) = cons (send f x) (move f ρ) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem Selection.parts (h : Selection w c ρ x z) (q : inside w y z) :
    inside w y x ∧ reads w c (cons y ρ) := by
  constructor
  · refine recover y x ?_
    intro v f reject
    exact (h.next f).visit (persist f q) (fun g o _ => reject g o)
  · refine restore c (cons y ρ) ?_
    intro v f reject
    refine (h.next f).visit (persist f q) ?_
    intro u g _ p
    apply reject g
    rw [moveCons,moveCons]
    exact p

theorem Selection.make (h : Selection w c ρ x z) (q : inside w y x)
    (o : reads w c (cons y ρ)) : inside w y z := by
  refine recover y z ?_
  intro v f reject
  refine SmallNames.visit (persist f q) ?_
  intro u g a a₀ d e
  let r := f.comp g
  let l := h.next r
  let a₁ := a₀.conv (Slice.size l).rev
  have p := pushed c r o
  rw [moveCons] at p
  have b := (l.criterion a₀).mpr ⟨d,exchangeOne c _ e p⟩
  let j := l.sameChild a₀ a₁
  exact reject g ((resize (sameTrans e (sameSym j)) (sameRefl _)).mpr (isChild a₁ b))

end

section
theorem Selection.exact (h : Selection w c ρ x z) (y : w.D) :
    inside w y z ↔ inside w y x ∧ At w (cons y ρ) (Bounded.formula c) := by
  rw [matrixAt]
  exact ⟨fun a => h.parts a,fun a => h.make a.1 a.2⟩

theorem filterCode (w : World) (c : Code (k+1)) :
    StableTest.Rise.Filter localDiagram w (Bounded.formula c) := by
  intro (v : World) _ (ρ : v.args k) (x : v.D)
  obtain ⟨z,a⟩ := restrictBy v.sense (valuesAt v ρ) x.property c
  let p : v.D := ⟨z,a.node⟩
  have h : Selection v c ρ x p := a
  refine ⟨p,?_⟩
  intro t f y
  exact (h.next f).exact y

theorem filter (w : World) {A : SetLogic.F (k+1)} (p : SetLogic.Matrix A) :
    StableTest.Rise.Filter localDiagram w A := by
  obtain ⟨c,rfl⟩ := Bounded.reify p
  exact filterCode w c

theorem separate (w : World) {A : SetLogic.F (k+1)} (p : SetLogic.Matrix A) :
    Present localDiagram w (SetLogic.close (SetLogic.separate A)) :=
  (filter w p).fulfills

end

end

end Annotated.Layered.Mahlo.VTree.SmallNames
