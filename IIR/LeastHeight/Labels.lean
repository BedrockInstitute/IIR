module

public import IIR.LeastHeight.Quotation

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! In the original syntax a hit supplies an old witness and an identity proof
connecting it to the image. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]

def matchAt (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) : Family X :=
  equate i (Tree i (C ∘ Prod.fst) (T ∘ Prod.fst)) (y ∘ Prod.fst)
    (image i (A ∘ Prod.fst) (B ∘ Prod.fst) (C ∘ Prod.fst) (T ∘ Prod.fst)
      (p.to Prod.fst) Prod.snd)
def hits (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) :=
  abs (old i A B) (K (U i)) (matchAt i A B C T p y)
def saved (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) :=
  sum i i (old i A B) (hits i A B C T p y)
def Hit (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) : Obj X :=
  fun q => (saved i A B C T p y q).ty

variable [WithTrees] [WithComputation] [Low i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

theorem target : Form E (Tree i C T) i := treeAt v.base v.guards

variable (y₀ : TermAt E y (Tree i C T))
include y₀

theorem matchType : Form v.src.tree.bind (matchAt i A B C T p y) i :=
  let w := v.src.tree
  idForm (v.target.wk w.drop) (y₀.pull w.drop) ((v.pull w.drop).apply w.var)

theorem row : TermAt E (hits i A B C T p y) (line (old i A B) (K (U i))) :=
  chooseType v.src.tree (v.matchType y₀)

theorem hitAt : Form E (Hit i A B C T p y) i :=
  (sumForm v.src.tree (v.row y₀)).level (Nat.max_self _)

theorem found (x₀ : TermAt E x (old i A B)) (r : EqAt E y (image i A B C T p x) (Tree i C T)) :
    Able E (Hit i A B C T p y) := by
  obtain ⟨s,h⟩ := Annotated.Layered.Mahlo.ObjectTrees.byRefl v.target y₀ (v.apply x₀) r
  exact ⟨_,pack v.src.tree (v.row y₀) x₀ (h.conv (letType v.src.tree (v.matchType y₀) x₀).rev)⟩

theorem locate (q : Able E (Hit i A B C T p y)) :
    ∃ x, TermAt E x (old i A B) ∧ Able E (equate i (Tree i C T) y (image i A B C T p x)) := by
  obtain ⟨z,h⟩ := q
  let k := proj₁ v.src.tree (v.row y₀) h
  let s := proj₂ v.src.tree (v.row y₀) h
  exact ⟨_,k,_,s.conv (letType v.src.tree (v.matchType y₀) k)⟩

end ValidMap
end Annotated.Layered.Ground.Width.SameLevel

/-! Every child of the image of an old name lies in the image, even when its guard
fails. For open terms construct a ΠΣ certificate at the expanded image, then transport
it back by identity elimination at the same level. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]

def perChild (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) : Family X :=
  Hit i (A ∘ Prod.fst) (B ∘ Prod.fst) (C ∘ Prod.fst) (T ∘ Prod.fst) (p.to Prod.fst)
    (child i (C ∘ Prod.fst) (T ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd)

def Inward (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) :=
  prod (items i C T y) (perChild i A B C T p y)

variable [WithTrees] [WithComputation] [Low i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

theorem perAt (y₀ : TermAt E y (Tree i C T)) :
    Form (itemsAt v.base v.guards y₀).bind (perChild i A B C T p y) i := by
  let d := itemsAt v.base v.guards y₀
  let g := v.pull d.drop
  exact g.hitAt (childAt g.base g.guards (y₀.pull d.drop) d.var)

theorem inwardAt (y₀ : TermAt E y (Tree i C T)) :
    Form E (Inward i A B C T p y) i :=
  (makePi (itemsAt v.base v.guards y₀) (v.perAt y₀)).level (Nat.max_self _)

theorem displayed (x₀ : TermAt E x (old i A B)) :
    Able E (Inward i A B C T p (display i A B C T p x)) := by
  let y₀ := (v.openEq x₀).second
  let d := itemsAt v.base v.guards y₀
  let u := d.drop
  let w := v.pull u
  let z₀ := d.var.conv ((v.domAt x₀).pull u)
  let r := w.replay (x₀.pull u) z₀
  obtain ⟨s,h⟩ := w.found r.first (w.below (x₀.pull u) z₀) r
  exact ⟨_,lambda d (v.perAt y₀) h⟩

theorem moveInward (y₀ : TermAt E y (Tree i C T)) (z₀ : TermAt E z (Tree i C T))
    (q : Able E (equate i (Tree i C T) y z)) (a : Able E (Inward i A B C T p y)) :
    Able E (Inward i A B C T p z) := by
  let t := v.target
  let b := (v.pull t.drop).inwardAt t.var
  obtain ⟨s,e⟩ := q
  obtain ⟨d,h⟩ := a
  let l := Script.move t (chooseType t b) y₀ z₀ e (h.conv (letType t b y₀).rev)
  exact ⟨_,l.conv (letType t b z₀)⟩

theorem inward (x₀ : TermAt E x (old i A B)) :
    Able E (Inward i A B C T p (image i A B C T p x)) :=
  v.moveInward (v.openEq x₀).second (v.apply x₀) (v.path x₀) (v.displayed x₀)

theorem inside (y₀ : TermAt E y (Tree i C T)) (h : Able E (Inward i A B C T p y))
    (z₀ : TermAt E z (items i C T y)) :
    ∃ x, TermAt E x (old i A B) ∧ Able E
      (equate i (Tree i C T) (child i C T y z) (image i A B C T p x)) := by
  obtain ⟨d,r⟩ := h
  exact v.locate (childAt v.base v.guards y₀ z₀)
    ⟨_,applyTerm (itemsAt v.base v.guards y₀) (v.perAt y₀) r z₀⟩

end ValidMap
end Annotated.Layered.Ground.Width.SameLevel

/-! In one universe form a name whose children are exactly the images of all old
names. Give each child the specified constant guard. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]

def archive (i : Nat) (A B C T : Obj X) (p : Codec X) (I : Obj X) (P : Family X) (b : Obj X) :=
  issue i C T I (funOf (Slots i C I) T (b ∘ Prod.fst))
    (chain (Slots i C I) (old i A B) (Tree i C T) (convert i A B C T p)
      (funOf (Slots i C I) (old i A B) P))

variable [WithTrees] [WithComputation] [Low i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

variable {P S : Family X}
variable (i₀ : TermAt E I (Marks i C)) (l : Split (slotsAt v.base i₀) v.src.tree P S) (b₀ : TermAt E b T)
include i₀ l b₀

theorem archiveAt : TermAt E (archive i A B C T p I P b) (Tree i C T) := by
  let d := slotsAt v.base i₀
  exact issueAt v.base v.guards i₀ (funLam d v.guards (b₀.pull d.drop))
    (compose d v.src.tree v.target v.transfer (funLam d v.src.tree l.value))

theorem archiveWidth :
    Same E (items i C T (archive i A B C T p I P b)) (Slots i C I) i := by
  let d := slotsAt v.base i₀
  exact itemsEq v.base v.guards i₀ (funLam d v.guards (b₀.pull d.drop))
    (compose d v.src.tree v.target v.transfer (funLam d v.src.tree l.value))

theorem lit (u : TermAt E a (items i C T (archive i A B C T p I P b))) :
    EqAt E (gate i C T (archive i A B C T p I P b) a) b T := by
  let d := slotsAt v.base i₀
  let z₀ := u.conv (v.archiveWidth i₀ l b₀)
  let h := compose d v.src.tree v.target v.transfer (funLam d v.src.tree l.value)
  exact (gateEq v.base v.guards i₀ (funLam d v.guards (b₀.pull d.drop)) h z₀).thenEq
    (Script.beta d (v.guards.wk d.drop) (b₀.pull d.drop) z₀)

theorem recover (u : TermAt E a (items i C T (archive i A B C T p I P b))) :
    EqAt E (child i C T (archive i A B C T p I P b) a) (image i A B C T p (fill P a)) (Tree i C T) := by
  let d := slotsAt v.base i₀
  let z₀ := u.conv (v.archiveWidth i₀ l b₀)
  let k := funLam d v.src.tree l.value
  let h := compose d v.src.tree v.target v.transfer k
  let x₀ := Script.beta d (v.src.tree.wk d.drop) l.value z₀
  exact (childEq v.base v.guards i₀ (funLam d v.guards (b₀.pull d.drop)) h z₀).thenEq
    ((composeBeta d v.src.tree v.target v.transfer k z₀).thenEq
      (arrowEq v.src.tree v.target v.transfer.same x₀.first x₀))

theorem enter (x₀ : TermAt E x (old i A B)) :
    TermAt E (fill S x) (items i C T (archive i A B C T p I P b)) :=
  (specialize v.src.tree l.push x₀).conv (v.archiveWidth i₀ l b₀).rev

theorem original (x₀ : TermAt E x (old i A B)) :
    EqAt E (child i C T (archive i A B C T p I P b) (fill S x)) (image i A B C T p x)
      (Tree i C T) := by
  let h := l.restore.pull (x₀.insert v.src.tree)
  exact (v.recover i₀ l b₀ (v.enter i₀ l b₀ x₀)).thenEq
    (arrowEq v.src.tree v.target v.transfer.same h.first h)

end ValidMap
end Annotated.Layered.Ground.Width.SameLevel

/-! The collecting name is closed under taking children. The conclusion is an
object-level identity, requiring neither η for the whole tree nor an extensionality
axiom. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]

variable [WithTrees] [WithComputation] [Low i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

variable {P S : Family X}
variable (i₀ : TermAt E I (Marks i C)) (l : Split (slotsAt v.base i₀) v.src.tree P S) (b₀ : TermAt E b T)
include i₀ l b₀

variable (a₀ : TermAt E a (items i C T (archive i A B C T p I P b)))
include a₀

theorem archiveHit :
    Able E (Inward i A B C T p (child i C T (archive i A B C T p I P b) a)) := by
  let x₀ := specialize (slotsAt v.base i₀) l.value (a₀.conv (v.archiveWidth i₀ l b₀))
  let e := (v.recover i₀ l b₀ a₀).rev
  exact v.moveInward e.first e.second (Mahlo.ObjectTrees.byRefl v.target e.first e.second e)
    (v.inward (x:=fill P a) x₀)

theorem transitive (z₀ : TermAt E z
    (items i C T (child i C T (archive i A B C T p I P b) a))) :
    ∃ r, TermAt E r (items i C T (archive i A B C T p I P b)) ∧
      EqAt E (gate i C T (archive i A B C T p I P b) r) b T ∧
      Able E (equate i (Tree i C T)
        (child i C T (child i C T (archive i A B C T p I P b) a) z)
        (child i C T (archive i A B C T p I P b) r)) := by
  let y := (v.recover i₀ l b₀ a₀).first
  obtain ⟨x,x₀,s,h⟩ := v.inside y (v.archiveHit i₀ l b₀ a₀) z₀
  let q := v.enter i₀ l b₀ x₀
  let e := (v.original i₀ l b₀ x₀).rev
  let d := v.target.drop
  let m := idForm (v.target.wk d) ((childAt v.base v.guards y z₀).pull d) v.target.var
  exact ⟨_,q,v.lit i₀ l b₀ q,s,h.conv (sameFill v.target m e.first e.second e)⟩

end ValidMap
end Annotated.Layered.Ground.Width.SameLevel

/-! List all old names at the same site. Each child has a corresponding old term, and
each grandchild has an identity proof returning it to the list. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]

structure Holding (E : Base X) (i : Nat) (A C T b e d : Obj X) : Prop where
  ground : Form E A i
  base : Form E C i
  color : Form E T i
  lit : TermAt E b T
  rise : TermAt E e (line A (Tree i C T))
  name : TermAt E d (Tree i C T)
  admits : ∀ {x}, TermAt E x A →
    ∃ a, TermAt E a (items i C T d) ∧
      EqAt E (child i C T d a) (call A (Tree i C T) e x) (Tree i C T)
  exactAt : ∀ {a}, TermAt E a (items i C T d) →
    EqAt E (gate i C T d a) b T ∧
    ∃ x, TermAt E x A ∧ EqAt E (child i C T d a) (call A (Tree i C T) e x) (Tree i C T)
  stable : ∀ {a}, TermAt E a (items i C T d) → ∀ {z}, TermAt E z (items i C T (child i C T d a)) →
    ∃ r, TermAt E r (items i C T d) ∧ EqAt E (gate i C T d r) b T ∧
      Able E (equate i (Tree i C T) (child i C T (child i C T d a) z) (child i C T d r))

def HoldsOver (E : Base X) (i : Nat) (A C T b e d : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
    Holding L i (A ∘ m) (C ∘ m) (T ∘ m) (b ∘ m) (e ∘ m) (d ∘ m)

variable [WithTrees] [WithComputation] [Low i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

variable {P S : Family X}
variable (i₀ : TermAt E I (Marks i C)) (l : Split (slotsAt v.base i₀) v.src.tree P S) (b₀ : TermAt E b T)
include i₀ l b₀

theorem keep : Holding E i (old i A B) C T b (convert i A B C T p)
    (archive i A B C T p I P b) := by
  refine ⟨v.src.tree,v.base,v.guards,b₀,v.transfer,v.archiveAt i₀ l b₀,?_,?_,?_⟩
  · exact fun x₀ => ⟨_,v.enter i₀ l b₀ x₀,v.original i₀ l b₀ x₀⟩
  · intro a a₀
    let w := a₀.conv (v.archiveWidth i₀ l b₀)
    exact ⟨v.lit i₀ l b₀ a₀,_,specialize (slotsAt v.base i₀) l.value w,v.recover i₀ l b₀ a₀⟩
  · intro a a₀ z z₀
    exact v.transitive i₀ l b₀ a₀ z₀

theorem hold : HoldsOver E i (old i A B) C T b (convert i A B C T p)
    (archive i A B C T p I P b) := by
  intro Y L m h
  exact (v.pull h).keep (i₀.pull h) (l.pull h) (b₀.pull h)

end ValidMap
end Annotated.Layered.Ground.Width.SameLevel

/-! Repeat the same-level collection of names in the next round at its actual width.
This collects the original carrier and all previous large widths. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]

namespace Next
open Width.Rise (core coreAt base baseAt readA insertA toA readB insertB toB)
variable [WithTrees] [WithComputation] [Low i]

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

variable (b₁ : Form E B i) (f₁ : Form E F i)
  (t₀ : Form E T i) (f₀ : TermAt E f (line F T))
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
end Annotated.Layered.Ground.Width.SameLevel

/-! Identify readings by a duplicated conjunction. Quoted letters
are not required to have unique codes or to satisfy a test of equality. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {i j : Nat} {A C T a b c e f I x y z w : Obj X}
variable {M N : Room X} {G D : Grid X} {s : Ops X}
open Annotated.Layered.Script.Arithmetic hiding K
variable {B u v t : Obj X} {α β γ : Mahlo.Place.Row X}

variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}

variable [Low i] {p : Sheet E M i}

namespace Transfer
variable (t₀ : Transfer E i C M N p H)
include t₀

theorem same (a₀ : TermAt E a p.A) (b₀ : TermAt E b p.A)
    (g : Coincide E M (p.atCode a) (p.atCode b)) :
    Coincide E N (Atom H a) (Atom H b) := by
  have h : Coincide E M (p.atCode a)
      (Mahlo.Place.both i (p.atCode b) (p.atCode b)) := by
    intro Y L m w r u
    let h := p.batch.item r (b₀.pull r)
    exact (g r u).trans ((show _ ↔ _ ∧ _ from ⟨fun x => ⟨x,x⟩,And.left⟩).trans (paired h h u).symm)
  intro Y L m w r u
  have s := t₀.rules.meet (.refl _) a₀ b₀ b₀ h r u
  let k := t₀.new.item r (b₀.pull r)
  exact s.trans ((paired k k u).trans ⟨And.left,fun x => ⟨x,x⟩⟩)

theorem recover (d : Dual p N H α β) (a₀ : TermAt E a p.A)
    (g : Coincide E M (p.atCode a) α) :
    Coincide E N (Atom H a) β := by
  obtain ⟨b,b₀,k,f⟩ := d
  have h : Coincide E N (Atom H a) (Atom H b) := t₀.same a₀ b₀ (by intro Y L m w r u; exact (g r u).trans (k r u).symm)
  intro Y L m w r u
  exact (h r u).trans (f r u)

theorem denial (d : Dual p N H α β) (a₀ : Fixed E M i α)
    (b₀ : Fixed E N i β) (v : p.Prints (no M α)) :
    Dual p N H (no M α) (no N β) := by
  obtain ⟨x,d₀,g,k⟩ := d
  obtain ⟨y,e,t⟩ := v
  refine ⟨y,e,t,?_⟩
  have l : Coincide E M (no M (p.atCode x)) (no M α) := coincideNeg t₀.src (p.batch.part d₀) a₀ g
  have h : Coincide E N (Atom H y) (no N (Atom H x)) := t₀.rules.deny (.refl _) e d₀ (by intro Y L m w r u; exact (t r u).trans (l r u).symm)
  have j : Coincide E N (no N (Atom H x)) (no N β) := coincideNeg t₀.tgt (t₀.new.part d₀) b₀ k
  intro Y L m w r u
  exact (h r u).trans (j r u)

theorem join (d : Dual p N H α α') (f : Dual p N H β β') (a₀ : Fixed E M i α)
    (b₀ : Fixed E M i β) (a₁ : Fixed E N i α')
    (b₁ : Fixed E N i β') (v : p.Prints (Mahlo.Place.both i α β)) :
    Dual p N H (Mahlo.Place.both i α β) (Mahlo.Place.both i α' β') := by
  obtain ⟨x,d₀,g,k⟩ := d
  obtain ⟨y,e₀,a,b⟩ := f
  obtain ⟨z,e,t⟩ := v
  refine ⟨z,e,t,?_⟩
  have l : Coincide E M (Mahlo.Place.both i (p.atCode x) (p.atCode y)) (Mahlo.Place.both i α β) := coincideBoth (p.batch.part d₀) (p.batch.part e₀) a₀ b₀ g a
  have h : Coincide E N (Atom H z) (Mahlo.Place.both i (Atom H x) (Atom H y)) := t₀.rules.meet (.refl _) e d₀ e₀ (by
    intro Y L m w r u
    exact (t r u).trans (l r u).symm)
  have j : Coincide E N (Mahlo.Place.both i (Atom H x) (Atom H y)) (Mahlo.Place.both i α' β') := coincideBoth (t₀.new.part d₀) (t₀.new.part e₀) a₁ b₁ k b
  intro Y L m w r u
  exact (h r u).trans (j r u)

end Transfer
end Annotated.Layered.Ground.Width.SameLevel.Citation

namespace Annotated.Layered.Ground.Width.SameLevel.Citation
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {i j : Nat} {A C T a b c e f I x y z w : Obj X}
variable {M N : Room X} {G D : Grid X} {s : Ops X}
open Annotated.Layered.Script.Arithmetic hiding K
variable {B u v t : Obj X} {α β γ : Mahlo.Place.Row X}

variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}

variable [Low i] {p : Sheet E M i}

variable {d k l : Nat} {U₀ : Window E i d A C M N p H}

namespace Read
theorem cite (h : (U₀.chain.row k).Prints α) (z : k ≤ d) : p.Prints α :=
  h.raise (Sheet.Contains.through U₀.paid (U₀.chain.mono z))

theorem negate (h : Read U₀ k α β) (z : k+1 ≤ d) :
    Read U₀ (k+1) (no M α) (no N β) := by
  have a := (Sheet.printsNeg U₀.chain.src h.old h.saved).raise (U₀.chain.after k).neg
  exact ⟨h.old.flip U₀.ticket.src,h.new.flip U₀.ticket.tgt,a,
    U₀.ticket.denial h.quoted h.old h.new (cite (U₀ := U₀) a z)⟩

theorem andAt (h : Read U₀ k α α') (g : Read U₀ k β β') (z : k+1 ≤ d) :
    Read U₀ (k+1) (Mahlo.Place.both i α β) (Mahlo.Place.both i α' β') := by
  have a := (Sheet.printsBoth U₀.chain.src h.old g.old h.saved g.saved).raise (U₀.chain.after k).pairs
  exact ⟨U₀.ticket.src.meetAt h.old g.old,U₀.ticket.tgt.meetAt h.new g.new,a,
    U₀.ticket.join h.quoted g.quoted h.old g.old h.new g.new (cite (U₀ := U₀) a z)⟩

theorem allNames (e : Spans E i C A i)
    (h : Read (U₀.pull U₀.chain.names.drop) k
      (Atom (P ∘ Prod.fst) Prod.snd) (Atom (Q ∘ Prod.fst) Prod.snd))
    (z : k+1 ≤ d) : Read U₀ (k+1) (gather A P) (gather A Q) := by
  let a := U₀.chain.names
  let b : Batch E M i i A P := ⟨a,fun r x => h.old.pull (insertOver r a x)⟩
  let c : Batch E N i i A Q := ⟨a,fun r x => h.new.pull (insertOver r a x)⟩
  have v := (Sheet.printsLarge U₀.chain.src b (P := U₀.chain.row k) h.saved).raise
    (U₀.chain.after k).high
  exact ⟨(b.valid U₀.ticket.src).levelAt (Nat.max_self _),
    (c.valid U₀.ticket.tgt).levelAt (Nat.max_self _),v,
    U₀.ticket.allAt b c e (Nat.le_refl _) h.quoted (cite (U₀ := U₀) v z)⟩

end Read
end Annotated.Layered.Ground.Width.SameLevel.Citation
