module

public import IIR.LeastHeight.Arithmetic

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4000
set_option maxHeartbeats 760000

namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}

section
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

section
/-! Interpret names, guards and lower-level equality in the current world. -/
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}
variable [Recipes] [WithTrees] [WithComputation] [Low i]

def vault (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) : Pattern X :=
  ⟨Tree i C T, fun q x => items i C T (fun _ => x) q,
    fun q x => lights i C T D (fun _ => x) q,
    fun q x a => child i C T (fun _ => x) (fun _ => a) q,
    fun q x y => similar i C T s D (fun _ => x) (fun _ => y) q⟩

theorem vaultAt {s : Ops X} (h : Logic E i C T s M D) :
    Charted E i i M (vault i C T s D) :=
  let c := h.syntaxAt
  ⟨treeAt c.content c.syntaxTy,h.site,fun q => childAt (c.content.wk q) (c.syntaxTy.wk q),
    fun q => similarAt (h.pull q),fun q => table (h.pull q),fun q => matchesAt (h.pull q)⟩

theorem vaultActive {s : Ops X} (h : Logic E i C T s M D) :
    ActiveOn E M i (vault i C T s D) := by
  intro Y L m t H x w p x₀ w₀ g
  exact openMotive (H:=H) (h.pull t) (fun u z => (p.item u z).typed) x₀ w₀ g

end

section
/-! For each sparse widening, the displayed node copies the old node at every
coordinate. -/
variable [Recipes]
variable [WithTrees] [WithComputation] [Low i]
namespace Design
variable {w : Dilate X} {D : Family X} (d : Design E i A B C w)
  (t₀ : Form E T i)
  (h : TermAt d.src.base.bind D (line (called i A B) (T ∘ Prod.fst)))
  (x₀ : TermAt E x (old i A B))
include d t₀ h x₀

theorem align : let p := supply i A B C T w D; let a := headAt i A B x; let y := display i A B C T p x; Align E (see i A B a) (items i C T y) T (Tree i C T)
      (actAt (see i A B a) T (fill D a)) (mounted i A B C T p x)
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
/-! Project from each successor site, keeping both the old label and the actual
subtree argument. -/
variable [Recipes]
namespace Next
variable [WithTrees] [WithComputation] [Low i]
  (b₁ : Form E B i) (f₁ : Form E F i)
  (t₀ : Form E T i) (f₀ : TermAt E f (line F T))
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
variable [Recipes]

omit [Book] in
theorem pullDisplayed (p : Codec X) (m : Y → X) (i : Nat) :
    display i A B C T p y ∘ m =
      display i (A ∘ m) (B ∘ m) (C ∘ m) (T ∘ m) (p.to m) (y ∘ m) := rfl

omit [Book] in
theorem pullConvert (p : Codec X) (m : Y → X) (i : Nat) :
    convert i A B C T p ∘ m = convert i (A ∘ m) (B ∘ m) (C ∘ m) (T ∘ m) (p.to m) := rfl

namespace Next
omit [Book] in
theorem pullRecipe (m : Y → X) (i : Nat) :
    (recipe i B F T x f).to m = recipe i (B ∘ m) (F ∘ m) (T ∘ m) (x ∘ m) (f ∘ m) := rfl

omit [Book] in
theorem pullOpened (m : Y → X) (i : Nat) :
    opened i B F T x f y ∘ m = opened i (B ∘ m) (F ∘ m) (T ∘ m) (x ∘ m) (f ∘ m) (y ∘ m) := by
  unfold opened
  rw [pullDisplayed, pullRecipe]
  rfl

omit [Book] in
theorem pullLift (m : Y → X) (i : Nat) :
    liftAll i B F T x f ∘ m = liftAll i (B ∘ m) (F ∘ m) (T ∘ m) (x ∘ m) (f ∘ m) := by
  unfold liftAll
  rw [pullConvert, pullRecipe]
  rfl
end Next

end

section
/-! Project from each successor site, keeping both the old label and the actual
subtree argument. -/
variable [Recipes]
namespace Next
variable [WithTrees] [WithComputation] [Low i]
  (b₁ : Form E B i) (f₁ : Form E F i)
  (t₀ : Form E T i) (f₀ : TermAt E f (line F T))
  (x₀ : TermAt E x (Tree i B F)) (y₀ : TermAt E y (Tree i B F))
include b₁ f₁ t₀ f₀ x₀ y₀

theorem alignPull (r : Arrow L E m) :
    Align L (items i B F y ∘ m) (items i (carrier i B F) T (opened i B F T x f y) ∘ m) (T ∘ m)
      (Tree i (carrier i B F) T ∘ m) (rebase (splice F T f (flames i B F y)) m)
      (rebase (splice (Tree i B F) (Tree i (carrier i B F) T) (liftAll i B F T x f) (nodes i B F y)) m)
      (rebase (flames i (carrier i B F) T (opened i B F T x f y)) m)
      (rebase (nodes i (carrier i B F) T (opened i B F T x f y)) m)
  := by
  have h := align (b₁.wk r) (f₁.wk r) (t₀.wk r) (f₀.pull r) (x₀.pull r) (y₀.pull r)
  rw [← pullOpened,← pullLift] at h
  exact h

end Next

end

end

section
variable {A B C T a b c u z x y s t f n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}

section
/-! For the first reverse interpretation use the given representations and their open
tree equations. No registration of all future finite tables is assumed. -/
theorem Quoted.pull (v : Quoted E M F T f G D) (t : Arrow L E m) :
    Quoted L (M.to m) (F ∘ m) (T ∘ m) (f ∘ m) (G ∘ m) (D ∘ m) := by
  intro Z K n w a k
  exact v (t.comp k)

variable [Recipes] [WithTrees] [WithComputation] [Low i]

end

section
/-! The successor step starts from the same-level formula as reinterpreted via its
representation. The old and new widths may differ. -/
variable [Recipes] [WithTrees] [WithComputation] [Low i]

omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem getFlames (u : Obj Y) (m : Y → X) (i : Nat) :
    fill (rebase (flames i B F y) m) u = gate i (B ∘ m) (F ∘ m) (y ∘ m) u := rfl

omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem vaultPull (i : Nat) (s₀ : Ops X) (m : Y → X) :
    (vault i B F s₀ G).to m = vault i (B ∘ m) (F ∘ m) (s₀.to m) (G ∘ m) := rfl

omit [WithTrees] [WithComputation] [Low i] in
theorem transferOrbit {s₀ s₁ : Ops X} {v : Obj X}
    (h : Orbit E M (items i B F y) (items i C T v) (Tree i C T)
       (loom G (flames i B F y)) (loom D (flames i C T v))
       (splice (Tree i B F) (Tree i C T) f (nodes i B F y)) (nodes i C T v)) :
    Orbit E M ((vault i B F s₀ G).size y) ((vault i C T s₁ D).size v)
      (Tree i C T)
      ((vault i B F s₀ G).light y) ((vault i C T s₁ D).light v)
      (shoots (vault i B F s₀ G) (vault i C T s₁ D) f y)
      ((vault i C T s₁ D).kids v) := h

namespace Next
variable {s₀ s₁ : Ops X} (a₁ : Logic E i B F s₀ M G)
  (b₁ : Logic E i (carrier i B F) T s₁ M D)
  (x₀ : TermAt E x (Tree i B F)) (f₀ : TermAt E f (line F T))
  (g : Quoted E M F T f G D)
include a₁ b₁ x₀ f₀ g

theorem stepOrbit (y₀ : TermAt E y (Tree i B F)) :
    Orbit E M (items i B F y) (items i (carrier i B F) T (opened i B F T x f y))
      (Tree i (carrier i B F) T)
      (loom G (flames i B F y)) (loom D (flames i (carrier i B F) T (opened i B F T x f y)))
      (splice (Tree i B F) (Tree i (carrier i B F) T) (liftAll i B F T x f) (nodes i B F y))
      (nodes i (carrier i B F) T (opened i B F T x f y)) := by
  refine traceOrbit b₁ g ?_ ?_
  · intro Z K n u r u₀
    rw [getFlames]
    exact gateAt (a₁.syntaxAt.content.wk r) (a₁.syntaxAt.syntaxTy.wk r) (y₀.pull r) u₀
  · intro Z K n r
    exact alignPull a₁.syntaxAt.content a₁.syntaxAt.syntaxTy b₁.syntaxAt.syntaxTy f₀ x₀ y₀ r

theorem follow :
    Correspond E i i i M (vault i B F s₀ G)
      (vault i (carrier i B F) T s₁ D) (liftAll i B F T x f) := by
  let c := a₁.syntaxAt.content
  let h := a₁.syntaxAt.syntaxTy
  let t := b₁.syntaxAt.syntaxTy
  refine ⟨vaultAt a₁,vaultAt b₁,(real c h t f₀ x₀).transfer,?_⟩
  intro Y L m y k y₀
  rw [pullLift (B:=B) (F:=F) (T:=T) (x:=x) (f:=f) m i]
  let v := real (c.wk k) (h.wk k) (t.wk k) (f₀.pull k) (x₀.pull k)
  refine ⟨_,(v.openEq y₀).second,v.path y₀,?_⟩
  rw [vaultPull,vaultPull]
  exact transferOrbit (s₀:=s₀.to m) (s₁:=s₁.to m)
    (stepOrbit (a₁.pull k) (b₁.pull k) (x₀.pull k) (f₀.pull k) (g.pull k) y₀)

end Next

end

end

section
/-! Recover the original equality and membership in two successive rounds from
representations of the specified old guards in one world. -/
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}
variable [Recipes] [WithTrees] [WithComputation] [Low i]

theorem vaultTransfer {s₀ s₁ : Ops X} {e : Obj X} (a₁ : Logic E i B F s₀ M G)
    (b₁ : Logic E i C T s₁ M D)
    (p : Correspond E i i i M (vault i B F s₀ G) (vault i C T s₁ D) e)
    (a₀ : TermAt E a (Tree i B F)) (b₀ : TermAt E b (Tree i B F)) (w₀ : Here E M w) :
    (Has E (similar i B F s₀ G a b) w ↔
     Has E (similar i C T s₁ D (call (Tree i B F) (Tree i C T) e a) (call (Tree i B F) (Tree i C T) e b)) w) ∧
    (Has E (belongs i B F s₀ G a b) w ↔
     Has E (belongs i C T s₁ D (call (Tree i B F) (Tree i C T) e a) (call (Tree i B F) (Tree i C T) e b)) w) := by
  let u := vaultActive a₁
  exact ⟨p.comparison (u (.refl _)) a₀ b₀ w₀,(contains a₁ a₀ b₀ w₀).trans
    ((p.member u a₀ b₀ w₀).trans (contains b₁ (p.put a₀) (p.put b₀) w₀).symm)⟩

namespace Next
variable {s₀ s₁ : Ops X} (a₁ : Logic E i B F s₀ M G)
  (b₁ : Logic E i (carrier i B F) T s₁ M D)
  (x₀ : TermAt E x (Tree i B F)) (f₀ : TermAt E f (line F T))
  (g₀ : Quoted E M F T f G D)
include a₁ b₁ x₀ f₀ g₀
def named (i : Nat) (B F T x f y : Obj X) :=
  call (Tree i B F) (Tree i (carrier i B F) T) (liftAll i B F T x f) y

theorem transfer (a₀ : TermAt E a (Tree i B F)) (b₀ : TermAt E b (Tree i B F)) (w₀ : Here E M w) :
    (Has E (similar i B F s₀ G a b) w ↔
     Has E (similar i (carrier i B F) T s₁ D (named i B F T x f a) (named i B F T x f b)) w) ∧
    (Has E (belongs i B F s₀ G a b) w ↔
     Has E (belongs i (carrier i B F) T s₁ D (named i B F T x f a) (named i B F T x f b)) w) := by
  exact vaultTransfer a₁ b₁ (follow a₁ b₁ x₀ f₀ g₀) a₀ b₀ w₀

end Next

end

end Annotated.Layered.Ground.Width.SameLevel

namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.StableTest (Class Scene)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}

section
/-! Eliminate membership only into stopping at this site, continuing at arbitrary
successors and actual coordinates. -/
abbrev Marked (w : Point) (z : w.D) (a : Obj w.X) :=
  TermAt w.base a (items w.i w.C w.T z.val)
abbrev LightAt (w : Point) (z : w.D) (a : Obj w.X) :=
  w.sees (lit w.i w.C w.T w.deck z.val a)

def realChild (w : Point) (z : w.D) {a : Obj w.X} (r : Marked w z a) : w.D :=
  ⟨_,childAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy z.property r⟩

def Listed (w : Point) (z x : w.D) : Prop :=
  ∃ (a : Obj w.X) (r : Marked w z a), x = realChild w z r

def ContainsAll (w : Point) (z : w.D) : Prop :=
  ∃ A f, HoldsOver w.base w.i A w.C w.T w.s.light f z.val

theorem visit (h : inside w x y)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t a : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t →
      (a₀ : TermAt L a (items w.i w.C w.T y.val ∘ m)) →
      LightAt (w.after r u) (w.past r u y) a →
      related (w.after r u) (w.past r u x)
        (realChild (w.after r u) (w.past r u y) a₀) → Halt L (w.room.to m) t) : w.endAt := by
  let e := w.view
  let h₀ := (contains e x.property y.property w.here).mp h
  let g := (lightsAt e y.property).batch
  let n := (neighborsAt e x.property y.property).batch
  refine (g.guarded e.site n).handle e.site w.here h₀ ?_
  intro Y L m t a r u path a₀ q
  let b := (paired (g.item r a₀) (n.item r a₀) u).mp q
  exact p r u path a₀ b.1 b.2

omit [WithTrees]
  [WithComputation] in
theorem ContainsAll.later (h : ContainsAll w z) (j : Step w v) : ContainsAll v (send j z) := by
  obtain ⟨A,f,q⟩ := h
  refine single j (fun v g => ContainsAll v (g z)) ?_
  intro Y L m t r u _
  exact ⟨A ∘ m,f ∘ m,fun s => q (r.comp s)⟩

end

section
/-! The packaged name contains the image of every old name. Two successive membership
steps lead back into the same package. -/
theorem relatedVia (p : related w x y)
    (h : Mahlo.Able w.base (Mahlo.ObjectTrees.equate w.i w.names y.val z.val)) :
    related w x z :=
  let s := vaultAt w.view
  let a := s.names
  let k := (s.stable a.drop (x.property.pull a.drop) a.var).typed.use (w.here.pull a.drop)
  (Mahlo.ObjectTrees.bothPaths a k y.property z.property h).mp p

theorem ContainsAll.insideName (h : ContainsAll w z) (t : Listed w z x) : inside w x z := by
  obtain ⟨A,f,p⟩ := h
  obtain ⟨a,r,rfl⟩ := t
  let q := p (GeneralIIR.Tight.Section.Arrow.refl _)
  let l := (guardEq w.view (q.exactAt r).1 w.here).mpr (w.view.light (.refl _) w.here)
  exact registered w.view z.property w.here r l

theorem ContainsAll.complete (h : ContainsAll w z) (t : Listed w z x) (b₀ : Marked w x a) :
    ∃ y, Listed w z y ∧
      Mahlo.Able w.base (Mahlo.ObjectTrees.equate w.i w.names (realChild w x b₀).val y.val) := by
  obtain ⟨A,f,p⟩ := h
  obtain ⟨b,r,rfl⟩ := t
  obtain ⟨c,c₀,_,g⟩ := (p (GeneralIIR.Tight.Section.Arrow.refl _)).stable r b₀
  exact ⟨realChild w z c₀,⟨c,c₀,rfl⟩,g⟩

def ContainsAll.packed (h : ContainsAll w z) : Packed localDiagram (w:=w) z where
  old := fun {v} j x => Listed v (send j z) x
  lands := fun {v} j _ t => (h.later j).insideName t
  exhaust := by
    intro v j x i g
    refine visit (x:=x) (y:=send j z) i ?_
    intro Y L m t a r u path a₀ _ p
    exact g (.along v r u path) _ ⟨a,a₀,rfl⟩ (intoPart p)
  children := by
    intro v j x y b t f
    obtain ⟨a,a₀,rfl⟩ := b
    refine visit (x:=y) (y:=realChild v (send j z) a₀) t ?_
    intro Y L m n c r u path c₀ _ q
    let d := Step.along v r u path
    let l : Listed (v.after r u) (send d (send j z))
        (send d (realChild v (send j z) a₀)) := ⟨_,a₀.pull r,rfl⟩
    obtain ⟨y',t',e⟩ := ((h.later j).later d).complete l c₀
    let s : related (v.after r u) (send d y) y' := relatedVia q e
    let k := ((extent (v.after r u) _ _).mp s)
    exact f d y' t' ⟨k.2,k.1⟩

theorem ContainsAll.transitive (h : ContainsAll w z) :
    ClosedUnder localDiagram (w:=w) z :=
  h.packed.under (extended w)

end

end Annotated.Layered.Ground.Width.SameLevel.NextDomain
