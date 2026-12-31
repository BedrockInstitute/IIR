module

public import IIR.Search.Representation

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

section
/-! At the next step, form the collecting name again at the same level using the
available width. Include both the original carrier and all the previous higher widths. -/
variable [Recipes]
namespace Next
open Width.Rise (core coreAt base baseAt readA insertA toA readB insertB toB)
variable [WithTrees] [WithComputation] [Deep i]

def shade (i : Nat) (B F T f a : Obj X) :=
  chain (width i B F a) F T f (rule i B F a)
def shading (i : Nat) (B F T f : Obj X) : Family X :=
  shade i (B ∘ Prod.fst) (F ∘ Prod.fst) (T ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd
def recipe (i : Nat) (B F T x f : Obj X) :=
  supply i (Label i B F) (arity i B F) (carrier i B F) T (dilation i B F x)
    (shading i B F T f)

def liftAll (i : Nat) (B F T x f : Obj X) :=
  convert i (Label i B F) (arity i B F) (carrier i B F) T (recipe i B F T x f)
def collect (i : Nat) (B F T x f b : Obj X) :=
  archive i (Label i B F) (arity i B F) (carrier i B F) T (recipe i B F T x f)
    (always i (carrier i B F)) (feed (readA i (Tree i B F) (Bin B)) (proj i (carrier i B F))) b

variable (b₁ : Form E B (i+1)) (f₁ : Form E F (i+1))
  (t₀ : Form E T (i+1)) (f₀ : TermAt E f (line F T))
  (x₀ : TermAt E x (Tree i B F)) (c₀ : TermAt E c (Bin B)) (b₀ : TermAt E b T)
include b₁ f₁ t₀ f₀

omit [Recipes] [WithTrees] in
theorem shadeAt (a₀ : TermAt E a (Label i B F)) :
    TermAt E (shade i B F T f a) (line (width i B F a) T) :=
  let e := (widthEq b₁ f₁ a₀).rev
  compose e.second f₁ t₀ f₀ ((ruleAt b₁ f₁ a₀).conv (funEq e.first e f₁.same))

omit [Recipes] [WithTrees] in
theorem shadingAt :
    TermAt (labelAt b₁ f₁).bind (shading i B F T f)
      (line (called i (Label i B F) (arity i B F)) (T ∘ Prod.fst)) :=
  let q := labelAt b₁ f₁
  shadeAt (b₁.wk q.drop) (f₁.wk q.drop) (t₀.wk q.drop) (f₀.pull q.drop) q.var

include x₀
theorem real :
    ValidMap E i (Label i B F) (arity i B F) (carrier i B F) T (recipe i B F T x f) :=
  (design b₁ f₁ x₀).valid t₀ (shadingAt b₁ f₁ t₀ f₀)

include c₀ b₀
theorem full :
    HoldsOver E i (Tree i B F) (carrier i B F) T b (liftAll i B F T x f) (collect i B F T x f b) :=
  let q := carrierAt b₁ f₁
  (real b₁ f₁ t₀ f₀ x₀).hold (alwaysAt q)
    ((extract q).chain (toA (treeAt b₁ f₁) (bin b₁) c₀)) b₀

end Next

end

section
/-! Iterate the tables at fixed height for any externally given finite number of
steps. Each step accepts new guards and references to old codes. -/
variable [Recipes]

structure Page (E : Base X) (i : Nat) where
  alphabet : Obj X
  guards : Obj X
  seed : Obj X
  root : Obj X
  lit : Obj X
  formed : Form E alphabet (i+1)
  admissible : Form E guards (i+1)
  sample : TermAt E seed (Bin alphabet)
  seated : TermAt E root (Tree i alphabet guards)
  light : TermAt E lit guards

namespace Page
def domain (p : Page E i) := Tree i p.alphabet p.guards
def Takes (p : Page E i) (A : Obj X) :=
  ∃ e, HoldsOver E i A p.alphabet p.guards p.lit e p.root

structure Quote (p : Page E i) where
  code : Obj X
  T : Obj X
  on : Obj X
  formed : Form E T (i+1)
  embed : TermAt E code (line p.guards T)
  lit : TermAt E on T

variable [WithTrees] [WithComputation] [Deep i]
def firstPage (f₁ : Form E F (i+1)) (x₀ : TermAt E x (Annotated.Layered.Mahlo.VTree.Name i F))
    (t₀ : Form E T (i+1)) (f₀ : TermAt E f (line F T)) (b₀ : TermAt E b T) : Page E i :=
  let q := Initial.full f₁ x₀ t₀ f₀ b₀ (GeneralIIR.Tight.Section.Arrow.refl E)
  ⟨_,_,_,_,_,q.base,q.color,Initial.pointAt f₁ x₀,q.name,q.lit⟩

theorem firstStep (f₁ : Form E F (i+1)) (x₀ : TermAt E x (Annotated.Layered.Mahlo.VTree.Name i F))
    (t₀ : Form E T (i+1)) (f₀ : TermAt E f (line F T)) (b₀ : TermAt E b T) :
    (firstPage f₁ x₀ t₀ f₀ b₀).Takes (Annotated.Layered.Mahlo.VTree.Name i F) := by
  refine ⟨Initial.liftAll i F T x f,?_⟩
  intro Y L m h
  exact Initial.full f₁ x₀ t₀ f₀ b₀ h

def advance (p : Page E i) (r : p.Quote) : Page E i :=
  let k := Next.full p.formed p.admissible r.formed r.embed p.seated p.sample r.lit
    (GeneralIIR.Tight.Section.Arrow.refl E)
  let c := Rise.baseAt (treeAt p.formed p.admissible) (bin p.formed) p.seated p.sample
  ⟨_,_,_,_,_,k.base,k.color,embedAt k.base c,k.name,k.lit⟩

theorem step (p : Page E i) (r : p.Quote) : (p.advance r).Takes p.domain := by
  refine ⟨Next.liftAll i p.alphabet p.guards r.T p.root r.code,?_⟩
  intro Y L m h
  exact Next.full p.formed p.admissible r.formed r.embed p.seated p.sample r.lit h

def retain (p : Page E i) : p.Quote :=
  ⟨_,_,_,p.admissible,funLam p.admissible p.admissible p.admissible.var,p.light⟩

def roll (p : Page E i) (op : Nat → (q : Page E i) → q.Quote) : Nat → Page E i
  | 0 => p
  | n + 1 => let q := roll p op n; q.advance (op n q)

theorem each (p : Page E i) (op : Nat → (q : Page E i) → q.Quote) (n : Nat) :
    (p.roll op (n+1)).Takes (p.roll op n).domain :=
  (p.roll op n).step (op n (p.roll op n))

end Page

end

section
/-! Every old coordinate has a matching new coordinate and conversely. Both directions
preserve guards and children, without requiring a bijection of indices. -/
variable [Recipes]

structure Align (E : Base X) (I J T F : Obj X) (g c h d : Family X) : Prop where
  send : ∀ {x}, TermAt E x I → ∃ y, TermAt E y J ∧
    EqAt E (fill g x) (fill h y) T ∧ EqAt E (fill c x) (fill d y) F
  back : ∀ {y}, TermAt E y J → ∃ x, TermAt E x I ∧
    EqAt E (fill g x) (fill h y) T ∧ EqAt E (fill c x) (fill d y) F

namespace Align
variable {G H R S K P : Family X}

omit [Recipes] in
theorem compose (u : Align E I J T F G H R S) (v : Align E J A T F R S K P) :
    Align E I A T F G H K P := by
  constructor
  · intro x x₀
    obtain ⟨y,y₀,e,f⟩ := u.send x₀
    obtain ⟨z,z₀,g,h⟩ := v.send y₀
    exact ⟨z,z₀,e.thenEq g,f.thenEq h⟩
  · intro z z₀
    obtain ⟨y,y₀,g,h⟩ := v.back z₀
    obtain ⟨x,x₀,e,f⟩ := u.back y₀
    exact ⟨x,x₀,e.thenEq g,f.thenEq h⟩
end Align

def actAt (A B f : Obj X) : Family X :=
  call (A ∘ Prod.fst) (B ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd

def splice (B F g : Obj X) (f : Family X) : Family X :=
  call (B ∘ Prod.fst) (F ∘ Prod.fst) (g ∘ Prod.fst) f

def mounted (i : Nat) (A B C T : Obj X) (p : Codec X) (x : Obj X) : Family X :=
  splice (old i A B) (Tree i C T) (convert i A B C T p)
    (actAt (see (i+1) A B (headAt (i+1) A B x)) (old i A B) (Annotated.Layered.Mahlo.Canopy.lower (i+1) A B x))
def flames (i : Nat) (C T y : Obj X) : Family X :=
  gate i (C ∘ Prod.fst) (T ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd
def nodes (i : Nat) (C T y : Obj X) : Family X :=
  child i (C ∘ Prod.fst) (T ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd

end

section
/-! When the width is enlarged by adding unused positions, the displayed node still
copies the old node coordinate by coordinate. -/
variable [Recipes]
variable [WithTrees] [WithComputation] [Deep i]
namespace Design
variable {w : Dilate X} {D : Family X} (d : Design E i A B C w)
  (t₀ : Form E T (i+1))
  (h : TermAt d.src.base.bind D (line (called i A B) (T ∘ Prod.fst)))
  (x₀ : TermAt E x (old i A B))
include d t₀ h x₀

theorem align : let p := supply i A B C T w D; let a := headAt (i+1) A B x; let y := display i A B C T p x; Align E (see (i+1) A B a) (items i C T y) T (Tree i C T)
      (actAt (see (i+1) A B a) T (fill D a)) (mounted i A B C T p x)
      (flames i C T y) (nodes i C T y) := by
  let v := d.valid t₀ h
  let a := d.src.heading x₀
  let j := d.src.field a
  let e := v.domAt x₀
  constructor
  · intro u u₀
    let z₀ := d.copy a u₀
    let r := d.copyEq (T:=T) (D:=D) a u₀
    let g := (v.read x₀ z₀).thenEq (d.recover t₀ h a u₀)
    let k := arrowEq j d.src.tree (d.src.familyBelow x₀).same r.first r
    let l := arrowEq d.src.tree (treeAt d.base t₀) v.transfer.same k.first k
    exact ⟨_,z₀.conv e.rev,g.rev,((v.replay x₀ z₀).thenEq l).rev⟩
  · intro z z₀
    let b := z₀.conv e
    exact ⟨_,v.input x₀ b,((v.read x₀ b).thenEq (d.read t₀ h a b)).rev,(v.replay x₀ b).rev⟩

end Design

end

section
/-! At each successor position the projection accounts both for the original label and
for the given subtree argument. -/
variable [Recipes]
namespace Next
variable [WithTrees] [WithComputation] [Deep i]
  (b₁ : Form E B (i+1)) (f₁ : Form E F (i+1))
  (t₀ : Form E T (i+1)) (f₀ : TermAt E f (line F T))
  (x₀ : TermAt E x (Tree i B F)) (y₀ : TermAt E y (Tree i B F))
include b₁ f₁ t₀ f₀ x₀ y₀

def opened (i : Nat) (B F T x f y : Obj X) :=
  display i (Label i B F) (arity i B F) (carrier i B F) T (recipe i B F T x f) y

theorem along {z : Obj X} (z₀ : TermAt E z (width i B F (top i B F y))) :
    EqAt E (call F T f (gate i B F y z))
      (call (width i B F (top i B F y)) T (shade i B F T f (top i B F y)) z) T ∧
    EqAt E (call (Tree i B F) (Tree i (carrier i B F) T) (liftAll i B F T x f)
      (child i B F y z)) (fill (mounted i (Label i B F) (arity i B F)
        (carrier i B F) T (recipe i B F T x f) y) z) (Tree i (carrier i B F) T) := by
  let q := topAt b₁ f₁ y₀
  let w := widthEq b₁ f₁ q
  let h := (ruleAt b₁ f₁ q).conv (funEq w.second w.rev f₁.same)
  let g := arrowAlong w f₁.same h.same z₀.same
  let d := arrowAlong w (treeAt b₁ f₁).same ((system b₁ f₁).familyBelow y₀).same z₀.same
  let e := composeBeta w.first f₁ t₀ f₀ h z₀
  let v := real b₁ f₁ t₀ f₀ x₀
  exact ⟨(e.thenEq (arrowEq f₁ t₀ f₀.same g.first g)).rev,
    (arrowEq v.src.tree (treeAt v.base t₀) v.transfer.same d.first d).rev⟩

theorem align :
    Align E (items i B F y) (items i (carrier i B F) T (opened i B F T x f y)) T
      (Tree i (carrier i B F) T) (splice F T f (flames i B F y))
      (splice (Tree i B F) (Tree i (carrier i B F) T) (liftAll i B F T x f) (nodes i B F y))
      (flames i (carrier i B F) T (opened i B F T x f y))
      (nodes i (carrier i B F) T (opened i B F T x f y)) := by
  refine Align.compose ?_ ((design b₁ f₁ x₀).align t₀ (shadingAt b₁ f₁ t₀ f₀) y₀)
  let e := widthEq b₁ f₁ (topAt b₁ f₁ y₀)
  constructor
  · intro z z₀
    exact ⟨z,z₀.conv e.rev,along b₁ f₁ t₀ f₀ x₀ y₀ (z₀.conv e.rev)⟩
  · intro z z₀
    exact ⟨z,z₀.conv e,along b₁ f₁ t₀ f₀ x₀ y₀ z₀⟩

end Next

end

section
/-! At the first step remove the unit coordinate from the width of the original name.
The two directions use the unit law and computation for pairs respectively. -/
variable [Recipes]
namespace Initial
open Annotated.Layered.Mahlo.VTree (Name Ix root names spine size gates children tailAt span spanBeta)
open Annotated.Layered.Mahlo.Place.Registry (pad up forget plus retract)
variable [WithTrees] [WithComputation] [Deep i]
  (f₁ : Form E F (i+1)) (x₀ : TermAt E x (Name i F))
  (t₀ : Form E T (i+1)) (f₀ : TermAt E f (line F T))
  (y₀ : TermAt E y (Name i F))
include f₁ x₀ t₀ f₀ y₀

def opened (i : Nat) (F T x f y : Obj X) :=
  display i (Annotated.Layered.Mahlo.VTree.label i F) (span i F) (carrier i F) T (recipe i F T x f) y

def oldFlame (i : Nat) (F y : Obj X) : Family X :=
  actAt (Ix i F y) F (Annotated.Layered.Mahlo.VTree.gate i F y)
def oldNode (i : Nat) (F y : Obj X) : Family X :=
  actAt (Ix i F y) (Name i F) (Annotated.Layered.Mahlo.VTree.child i F y)
def atHead (i : Nat) (F y : Obj X) :=
  see (i+1) (Annotated.Layered.Mahlo.VTree.label i F) (span i F) (Annotated.Layered.Mahlo.VTree.root i F y)

theorem along (a₀ : TermAt E a (Ix i F y)) (z₀ : TermAt E z (atHead i F y))
    (e : EqAt E (forget i (i+1) (Ix i F y) z) a (Ix i F y))
    (d : EqAt E (up i (i+1) (Ix i F y) a) z (pad i (i+1) (Ix i F y))) :
    EqAt E (call F T f (fill (oldFlame i F y) a))
      (call (atHead i F y) T (shade i F T f (Annotated.Layered.Mahlo.VTree.root i F y)) z) T ∧
    EqAt E (call (Name i F) (Tree i (carrier i F) T) (liftAll i F T x f)
      (fill (oldNode i F y) a)) (fill (mounted i (Annotated.Layered.Mahlo.VTree.label i F) (span i F)
        (carrier i F) T (recipe i F T x f) y) z) (Tree i (carrier i F) T) := by
  let q := (spine f₁).heading y₀
  let w := spanBeta f₁ q
  let h := originalAt f₁ q
  let g := arrowAlong w f₁.same h.same z₀.same
  let s := Annotated.Layered.Mahlo.VTree.spreadBeta (size f₁ y₀) f₁ (Annotated.Layered.Mahlo.VTree.gates f₁ y₀) (z₀.conv w)
  let a₁ := arrowEq (size f₁ y₀) f₁ (Annotated.Layered.Mahlo.VTree.gates f₁ y₀).same e.first e
  let j := g.thenEq (s.thenEq a₁)
  let p := Annotated.Layered.Mahlo.VTree.restrictBeta (size f₁ y₀) (names f₁) (tailAt f₁ y₀) a₀
  let t := p.thenEq (arrowAlong w.rev (names f₁).same (tailAt f₁ y₀).same d)
  let h₀ := composeBeta w.first f₁ t₀ f₀ h z₀
  let v := real f₁ x₀ t₀ f₀
  exact ⟨(h₀.thenEq (arrowEq f₁ t₀ f₀.same j.first j)).rev,
    arrowEq v.src.tree (treeAt v.base t₀) v.transfer.same t.first t⟩

theorem align :
    Align E (Ix i F y) (items i (carrier i F) T (opened i F T x f y)) T
      (Tree i (carrier i F) T) (splice F T f (oldFlame i F y))
      (splice (Name i F) (Tree i (carrier i F) T) (liftAll i F T x f) (oldNode i F y))
      (flames i (carrier i F) T (opened i F T x f y))
      (nodes i (carrier i F) T (opened i F T x f y)) := by
  refine Align.compose ?_ ((design (carrierAt f₁) (pointAt f₁ x₀) f₁).align t₀ (shadingAt f₁ t₀ f₀) y₀)
  let e := spanBeta f₁ ((spine f₁).heading y₀)
  let r := size f₁ y₀
  constructor
  · intro a a₀
    let z₀ := plus (j:=i+1) r a₀
    exact ⟨_,z₀.conv e.rev,along f₁ x₀ t₀ f₀ y₀ a₀ (z₀.conv e.rev)
      (retract r a₀) z₀.same⟩
  · intro z z₀
    let w := z₀.conv e
    let a₀ := Annotated.Layered.Script.project r (Annotated.Layered.Script.one E (i+1)) w
    exact ⟨_,a₀,along f₁ x₀ t₀ f₀ y₀ a₀ z₀ a₀.same (Annotated.Layered.Mahlo.VTree.recover r w)⟩

end Initial

end

section
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}

section
/-! Compare two tables of indices over the same field. Convert a coordinate only where
its guard holds. -/
def ShiftAt (E : Base X) (M : Room X) (A B T : Obj X) (G H : Grid X) (P Q : Family X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄,
    Arrow L E m → Here L (M.to m) w → TermAt L a (A ∘ m) → Has L (Mahlo.Place.right (G ∘ m) a) w →
      ∃ b, TermAt L b (B ∘ m) ∧ Has L (Mahlo.Place.right (H ∘ m) b) w ∧
        EqAt L (fill (rebase P m) a) (fill (rebase Q m) b) (T ∘ m)

def Paired (E : Base X) (M : Room X) (A B A' B' T : Obj X) (P Q R S : Family X)
    (J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a b c d : Obj Y⦄,
    Arrow L E m → Here L (M.to m) w → TermAt L a (A ∘ m) → TermAt L b (B ∘ m) →
    TermAt L c (A' ∘ m) → TermAt L d (B' ∘ m) →
    EqAt L (fill (rebase P m) a) (fill (rebase Q m) c) (T ∘ m) →
    EqAt L (fill (rebase R m) b) (fill (rebase S m) d) (T ∘ m) →
    (Has L (Mahlo.Place.right (slice (J₀ ∘ m) a) b) w ↔ Has L (Mahlo.Place.right (slice (J₁ ∘ m) c) d) w)

theorem Paired.flip (p : Paired E M A B A' B' T P Q R S J₀ J₁) :
    Paired E M B A B' A' T R S P Q (turn J₀) (turn J₁) :=
  @fun _ _ _ _ _ _ _ _ t h b a d c q r => p t h a b c d r q

theorem Paired.reverse (p : Paired E M A B A' B' T P Q R S J₀ J₁) :
    Paired E M A' B' A B T Q P S R J₁ J₀ :=
  @fun _ _ _ _ _ _ _ _ t h c d a b r s => (p t h a b c d r.rev s.rev).symm

variable [Annotated.Layered.Fits j] (p : Table E M i j A B G H J₀)
  (q : Table E M k j A' B' G' H' J₁)
include p q

theorem Paired.forward (s : Paired E M A B A' B' T P Q R S J₀ J₁)
    (u : ShiftAt E M A' A T G' G Q P) (v : ShiftAt E M B B' T H H' R S)
    (w₀ : Here E M w) (h : Has E (coversEach j M A B G H J₀) w) :
    Has E (coversEach j M A' B' G' H' J₁) w := by
  refine q.write w₀ ?_
  intro Y L m z a r z₀ t a₀ α
  obtain ⟨c,c₀,γ,e⟩ := u r z₀ a₀ α
  refine (p.pull r).proceed ((q.pull r).any a₀) z₀ (p.cover.move r (w₀.pull r) z₀ t (h.pull r)) c₀ γ ?_
  intro Z K n w b y w₁ _ b₀ β j₀
  obtain ⟨d,d₀,δ,f⟩ := v (r.comp y) w₁ b₀ β
  exact (q.pull (r.comp y)).chooseAt w₁ (a₀.pull y) d₀ δ
    ((s (r.comp y) w₁ (c₀.pull y) b₀ (a₀.pull y) d₀ (e.pull y).rev f).mp j₀)

end

section
/-! Combine transport of matching guards with comparison of the children in both
directions. -/
structure Orbit (E : Base X) (M : Room X) (A B T : Obj X) (G H : Grid X) (P Q : Family X) : Prop where
  send : ShiftAt E M A B T G H P Q
  back : ShiftAt E M B A T H G Q P

theorem Paired.both [Annotated.Layered.Fits j] (p : Table E M i j A B G H J₀)
    (q : Table E M k j A' B' G' H' J₁)
    (s : Paired E M A B A' B' T P Q R S J₀ J₁)
    (u : Orbit E M A A' T G G' P Q) (v : Orbit E M B B' T H H' R S)
    (w₀ : Here E M w) :
    Has E (compareAt j M A B G H J₀) w ↔ Has E (compareAt j M A' B' G' H' J₁) w := by
  rw [p.bothWays w₀,q.bothWays w₀]
  exact and_congr ⟨s.forward p q u.back v.send w₀,s.reverse.forward q p u.send v.back w₀⟩
    ⟨s.flip.forward p.switch q.switch v.back u.send w₀,
      s.reverse.flip.forward q.switch p.switch v.send u.back w₀⟩

/-- Only ask about the current guard, under actual substitution. -/
def Quoted (E : Base X) (M : Room X) (F T f : Obj X) (G D : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄,
    Arrow L E m → Here L (M.to m) w → TermAt L a (F ∘ m) →
    (Has L (Mahlo.Place.right (G ∘ m) a) w ↔
      Has L (Mahlo.Place.right (D ∘ m) (call (F ∘ m) (T ∘ m) (f ∘ m) a)) w)

def loom (G : Grid X) (P : Family X) : Grid X := fun q a => G q (P (q,a))

theorem traceOrbit {s : Ops X}
    (h : Logic E i C T s M D) (v : Quoted E M F T f G D)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y},
      Arrow L E m → TermAt L a (A ∘ m) → TermAt L (fill (rebase P m) a) (F ∘ m))
    (e : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Align L (A ∘ m) (B ∘ m) (T ∘ m) (I ∘ m)
        (rebase (splice F T f P) m) (rebase Q m) (rebase R m) (rebase S m)) :
    Orbit E M A B I (loom G P) (loom D R) Q S := by
  constructor
  · intro Y L m w a r u x₀ α
    obtain ⟨b,y₀,g,k⟩ := (e r).send x₀
    exact ⟨b,y₀,(guardEq (h.pull r) g u).mp ((v r u (p r x₀)).mp α),k⟩
  · intro Y L m w b r u y₀ β
    obtain ⟨a,x₀,g,k⟩ := (e r).back y₀
    exact ⟨a,x₀,(v r u (p r x₀)).mpr ((guardEq (h.pull r) g u).mpr β),k.rev⟩

end

section
/-! Record the old coordinates, children and guards together with a reference to old
equality. The target field already interprets that reference, so only the two
directions of pointwise matching remain. -/
structure Pattern (X : Type) where
  A : Obj X
  coords : Mahlo.Place.Row X
  glow : Mahlo.Place.Matrix X
  branch : Grid X
  link : Mahlo.Place.Matrix X

namespace Pattern
variable (r : Pattern X)
def to (m : Y → X) : Pattern Y :=
  ⟨r.A ∘ m, r.coords ∘ m, r.glow ∘ m, r.branch ∘ m, r.link ∘ m⟩
def size (x : Obj X) := atW r.coords x
def light (x : Obj X) := slice r.glow x
def kids (x : Obj X) : Family X := fun p => r.branch p.1 (x p.1) p.2
def cell (x y : Obj X) := Mahlo.Place.right (slice r.link x) y
def matrix (x y : Obj X) : Mahlo.Place.Matrix X :=
  fun q a b => r.link q (r.branch q (x q) a) (r.branch q (y q) b)
def window (j : Nat) (M : Room X) (x y : Obj X) :=
  compareAt j M (r.size x) (r.size y) (r.light x) (r.light y) (r.matrix x y)
end Pattern

structure Charted (E : Base X) (i j : Nat) (M : Room X) (r : Pattern X) : Prop where
  names : Form E r.A j
  site : Site E j M
  below : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x a : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → TermAt L a ((r.to m).size x) →
    TermAt L (fill ((r.to m).kids x) a) (r.A ∘ m)
  stable : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → TermAt L y (r.A ∘ m) → Fixed L (M.to m) j ((r.to m).cell x y)
  panel : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → TermAt L y (r.A ∘ m) →
    Table L (M.to m) i j ((r.to m).size x) ((r.to m).size y)
      ((r.to m).light x) ((r.to m).light y) ((r.to m).matrix x y)
  unfold : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → TermAt L y (r.A ∘ m) → Here L (M.to m) w →
    (Has L ((r.to m).cell x y) w ↔ Has L ((r.to m).window j (M.to m) x y) w)

theorem Charted.pull {r : Pattern X} (h : Charted E i j M r) (t : Arrow L E m) :
    Charted L i j (M.to m) (r.to m) :=
  ⟨h.names.wk t,h.site.pull t,fun u => h.below (t.comp u),fun u => h.stable (t.comp u),
    fun u => h.panel (t.comp u),fun u => h.unfold (t.comp u)⟩

end

section
/-! When the displayed new name is identified with the image by internal identity
alone, transport the comparison back along that path. -/
variable {r t₁ : Pattern X} {e : Obj X}

namespace Charted
variable (h : Charted E i j M r)
include h

theorem change (w₀ : Here E M w) (p : EqAt E x a r.A) (q : EqAt E y b r.A) :
    Has E (r.cell x y) w ↔ Has E (r.cell a b) w := by
  let v := h.names
  let t := w₀.pull v.drop
  let s := (h.stable v.drop v.var (q.first.pull v.drop)).typed.use t
  let u := (h.stable v.drop (p.second.pull v.drop) v.var).typed.use t
  let l := sameFill v s p.first p.second p
  let o := sameFill v u q.first q.second q
  exact ⟨fun z => z.byEq (l.thenEq o), fun z => z.byEq (l.thenEq o).rev⟩

theorem shift [Annotated.Layered.Fits j] (x₀ : TermAt E x r.A) (a₀ : TermAt E a r.A)
    (y₀ : TermAt E y r.A) (b₀ : TermAt E b r.A) (w₀ : Here E M w)
    (p : Able E (equate j r.A x a)) (q : Able E (equate j r.A y b)) :
    Has E (r.cell x y) w ↔ Has E (r.cell a b) w := by
  let v := h.names
  let t := w₀.pull v.drop
  let s := (h.stable v.drop v.var (y₀.pull v.drop)).typed.use t
  let u := (h.stable v.drop (a₀.pull v.drop) v.var).typed.use t
  exact (Mahlo.ObjectTrees.bothPaths v s x₀ a₀ p).trans (Mahlo.ObjectTrees.bothPaths v u y₀ b₀ q)
end Charted

def planted (r t₁ : Pattern X) (e x : Obj X) := call r.A t₁.A e x
def shoots (r t₁ : Pattern X) (e x : Obj X) := splice r.A t₁.A e (r.kids x)

structure Correspond (E : Base X) (i k j : Nat) (M : Room X) (r t₁ : Pattern X) (e : Obj X)
    : Prop where
  src : Charted E i j M r
  dst : Charted E k j M t₁
  map : TermAt E e (line r.A t₁.A)
  showAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → ∃ u, TermAt L u (t₁.A ∘ m) ∧
    Able L (equate j (t₁.A ∘ m) u (planted (r.to m) (t₁.to m) (e ∘ m) x)) ∧
    Orbit L (M.to m) ((r.to m).size x) ((t₁.to m).size u) (t₁.A ∘ m)
      ((r.to m).light x) ((t₁.to m).light u) (shoots (r.to m) (t₁.to m) (e ∘ m) x) ((t₁.to m).kids u)

namespace Correspond
variable (p : Correspond E i k j M r t₁ e)
include p

theorem pull (z : Arrow L E m) :
    Correspond L i k j (M.to m) (r.to m) (t₁.to m) (e ∘ m) :=
  ⟨p.src.pull z,p.dst.pull z,p.map.pull z,fun u => p.showAt (z.comp u)⟩

theorem put (x₀ : TermAt E x r.A) : TermAt E (planted r t₁ e x) t₁.A :=
  use p.src.names p.dst.names p.map x₀

end Correspond

end

end

end Annotated.Layered.StableTest.Width.SameLevel
