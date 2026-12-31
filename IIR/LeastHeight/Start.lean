module

public import IIR.MahloStep.Transfer
public import IIR.UniverseModels.Counting

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 4096
set_option maxHeartbeats 520000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer StableTest StableTest.Rise
open Bounded (Code Env formula)
variable [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [Charged 0] [Charged i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)
open IIR.RecursiveMahlo (fixedPart)
open SetLogic.Seven (sPair sUnion sRow sPack)

theorem request (A : SetLogic.F (k+2)) (b : SetLogic.Matrix A) :
    Present localDiagram (point s d w₀) (IIR.RecursiveMahlo.principle SetLogic.Seven.table A) :=
  (reflects s d w₀).principle b

theorem separate {B : SetLogic.F (k+1)} (b : SetLogic.Matrix B) :
    Present localDiagram (point s d w₀) (SetLogic.close (SetLogic.separate B)) :=
  Rise.Filter.fulfills (filters s d w₀ b)

theorem collect {B : SetLogic.F (k+2)} (b : SetLogic.Matrix B) :
    Present localDiagram (point s d w₀) (SetLogic.close (SetLogic.collect B)) :=
  (reflects s d w₀).collect b

theorem today : Current (scene (point s d w₀)) (ListOf fixedPart) := by
  let b := pointLit s d w₀
  have t : Light (point s d w₀) := ⟨_,b⟩
  intro C g
  change Present localDiagram (point s d w₀) C
  change C ∈ [SetLogic.infAx, IIR.RecursiveMahlo.principle SetLogic.Seven.table SetLogic.Triple.universal.delta,
    SetLogic.pair,SetLogic.unionAx,SetLogic.close (SetLogic.separate sPair.form),SetLogic.close (SetLogic.separate sUnion.form),
    SetLogic.close (SetLogic.separate sRow.form),SetLogic.close (SetLogic.separate sPack.form),SetLogic.close (SetLogic.collect SetLogic.Seven.C)] at g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Chain.infinity b
  · exact request (k:=1) s d w₀ SetLogic.Triple.universal.delta SetLogic.Triple.universal.bounded
  · exact Pairs.fulfills (pairs t)
  · exact Unions.fulfills (unions t)
  · exact separate (B:=sPair.form) s d w₀ sPair.cert
  · exact separate (B:=sUnion.form) s d w₀ sUnion.cert
  · exact separate (B:=sRow.form) s d w₀ sRow.cert
  · exact separate (B:=sPack.form) s d w₀ sPack.cert
  · exact collect (B:=SetLogic.Seven.C) s d w₀ SetLogic.Seven.bounded

theorem atSource (p : Scene) (e : Source p) : Current p (ListOf fixedPart) := by
  obtain ⟨X,E,M,s,b,c,G,d,v,w₀,rfl⟩ := e
  exact today s d w₀

theorem withTail {Q : Class} (a : Rise.Step Source Q (ListOf fixedPart))
    (r : Rise.Step Q Q rates) {n} (B : SetLogic.F n) (b : SetLogic.Matrix B) :
    Stage B (UniverseLevels.Mixed.base 0 1) :=
  Entrance.immediate atSource a r B b

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! A node label for a new name at the same level gives its width code and one guard
per entry. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u v z x y s t f g n F I J : Obj X} {i j k l : Nat}

def Rules (i : Nat) (C T I : Obj X) := line (Slots i C I) T
def tags (i : Nat) (C T : Obj X) :=
  funOf (Marks i C) (K (U i)) (Rules i (C ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd)
def range (i : Nat) (C T I : Obj X) :=
  call (Marks i C) (K (U i)) (tags i C T) I
def label (i : Nat) (C T : Obj X) :=
  sum i i (Marks i C) (tags i C T)
def Label (i : Nat) (C T : Obj X) : Obj X := fun q => (label i C T q).ty
def mark (i : Nat) (C T a : Obj X) : Obj X := fun q => (label i C T q).fst (a q)
def rule (i : Nat) (C T a : Obj X) : Obj X := fun q => (label i C T q).snd (a q)
def tag (i : Nat) (C T I g : Obj X) : Obj X := fun q => (label i C T q).pair (I q) (g q)

variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (t₀ : Form E T i)
include c₀ t₀

theorem rulesAt (h : TermAt E I (Marks i C)) : Form E (Rules i C T I) i :=
  (funSpace (slotsAt c₀ h) t₀).level (Nat.max_self _)

theorem tagsAt : TermAt E (tags i C T) (line (Marks i C) (K (U i))) := by
  let h := marksAt c₀
  exact chooseType h (rulesAt (c₀.wk h.drop) (t₀.wk h.drop) h.var)

theorem labelAt : Form E (Label i C T) i :=
  (sumForm (marksAt c₀) (tagsAt c₀ t₀)).level (Nat.max_self _)

theorem tagsEq (h : TermAt E I (Marks i C)) :
    Same E (range i C T I) (Rules i C T I) i := by
  let d := marksAt c₀
  exact letType d (rulesAt (c₀.wk d.drop) (t₀.wk d.drop) d.var) h

theorem markAt (h : TermAt E a (Label i C T)) : TermAt E (mark i C T a) (Marks i C) :=
  proj₁ (marksAt c₀) (tagsAt c₀ t₀) h

theorem ruleAt (h : TermAt E a (Label i C T)) :
    TermAt E (rule i C T a) (Rules i C T (mark i C T a)) :=
  (proj₂ (marksAt c₀) (tagsAt c₀ t₀) h).conv (tagsEq c₀ t₀ (markAt c₀ t₀ h))

variable (u₀ : TermAt E I (Marks i C)) (g₀ : TermAt E g (Rules i C T I))
include u₀ g₀

theorem tagAt : TermAt E (tag i C T I g) (Label i C T) :=
  pack (marksAt c₀) (tagsAt c₀ t₀) u₀ (g₀.conv (tagsEq c₀ t₀ u₀).rev)

theorem markEq : EqAt E (mark i C T (tag i C T I g)) I (Marks i C) :=
  firstBeta (marksAt c₀) (tagsAt c₀ t₀) u₀ (g₀.conv (tagsEq c₀ t₀ u₀).rev)

theorem ruleEq : EqAt E (rule i C T (tag i C T I g)) g (Rules i C T I) :=
  (secondBeta (marksAt c₀) (tagsAt c₀ t₀) u₀ (g₀.conv (tagsEq c₀ t₀ u₀).rev)).conv
    (tagsEq c₀ t₀ u₀)

end Annotated.Layered.Ground.Width.SameLevel

/-! The width function computes on labels. T serves only as the type of guards. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u v z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

def arity (i : Nat) (C T : Obj X) :=
  funOf (Label i C T) (K (U i))
    (Slots i (C ∘ Prod.fst) (mark i (C ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd))

def width (i : Nat) (C T a : Obj X) :=
  call (Label i C T) (K (U i)) (arity i C T) a

variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (t₀ : Form E T i)
include c₀ t₀

theorem system : FamilyOf E i (Label i C T) (arity i C T) := by
  let h := labelAt c₀ t₀
  let d := c₀.wk h.drop
  exact ⟨h,chooseType h (slotsAt d (markAt d (t₀.wk h.drop) h.var))⟩

theorem widthEq (p : TermAt E a (Label i C T)) :
    Same E (width i C T a) (Slots i C (mark i C T a)) i := by
  let h := labelAt c₀ t₀
  let d := c₀.wk h.drop
  exact letType h (slotsAt d (markAt d (t₀.wk h.drop) h.var)) p

omit t₀ in
theorem slotEq (e : EqAt E I J (Marks i C)) : Same E (Slots i C I) (Slots i C J) i :=
  let h := marksAt c₀
  sameFill h (slotsAt (c₀.wk h.drop) h.var) e.first e.second e

theorem widthTag (u₀ : TermAt E I (Marks i C)) (g₀ : TermAt E g (Rules i C T I)) :
    Same E (width i C T (tag i C T I g)) (Slots i C I) i :=
  (widthEq c₀ t₀ (tagAt c₀ t₀ u₀ g₀)).thenEq (slotEq c₀ (markEq c₀ t₀ u₀ g₀))

variable [Recipes]
def Tree (i : Nat) (C T : Obj X) :=
  treeOf i (Label i C T) (arity i C T)
def top (i : Nat) (C T x : Obj X) :=
  headAt i (Label i C T) (arity i C T) x
def down (i : Nat) (C T x : Obj X) :=
  lower i (Label i C T) (arity i C T) x
def dom (i : Nat) (C T x : Obj X) := mark i C T (top i C T x)
def items (i : Nat) (C T x : Obj X) := Slots i C (dom i C T x)
def sign (i : Nat) (C T x : Obj X) := rule i C T (top i C T x)
def child (i : Nat) (C T x b : Obj X) := call (items i C T x) (Tree i C T) (down i C T x) b
def gate (i : Nat) (C T x b : Obj X) := call (items i C T x) T (sign i C T x) b
def issue (i : Nat) (C T I g f : Obj X) :=
  sup i (Label i C T) (arity i C T) (tag i C T I g) f

variable [WithTrees]

theorem treeAt : Form E (Tree i C T) i := (system c₀ t₀).tree

theorem topAt (h : TermAt E x (Tree i C T)) : TermAt E (top i C T x) (Label i C T) :=
  (system c₀ t₀).heading h

theorem domAt (h : TermAt E x (Tree i C T)) : TermAt E (dom i C T x) (Marks i C) :=
  markAt c₀ t₀ (topAt c₀ t₀ h)

theorem itemsAt (h : TermAt E x (Tree i C T)) : Form E (items i C T x) i :=
  slotsAt c₀ (domAt c₀ t₀ h)

theorem signAt (h : TermAt E x (Tree i C T)) :
    TermAt E (sign i C T x) (line (items i C T x) T) :=
  ruleAt c₀ t₀ (topAt c₀ t₀ h)

theorem downAt (h : TermAt E x (Tree i C T)) :
    TermAt E (down i C T x) (line (items i C T x) (Tree i C T)) := by
  let p := widthEq c₀ t₀ (topAt c₀ t₀ h)
  exact ((system c₀ t₀).familyBelow h).conv (funEq p.first p (treeAt c₀ t₀).same)

theorem childAt (h : TermAt E x (Tree i C T)) (s : TermAt E b (items i C T x)) :
    TermAt E (child i C T x b) (Tree i C T) :=
  use (itemsAt c₀ t₀ h) (treeAt c₀ t₀) (downAt c₀ t₀ h) s

theorem gateAt (h : TermAt E x (Tree i C T)) (s : TermAt E b (items i C T x)) :
    TermAt E (gate i C T x b) T := use (itemsAt c₀ t₀ h) t₀ (signAt c₀ t₀ h) s

end Annotated.Layered.Ground.Width.SameLevel

/-! Recover width, children and guards on an actual node. No equation for a whole open
tree is assumed. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u v z x y s t f g n F I J : Obj X} {i j k l : Nat}

open Annotated.Layered.Ground.Canopy

variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable (c₀ : Form E C i) (t₀ : Form E T i)
include c₀ t₀

variable (i₀ : TermAt E I (Marks i C))
  (g₀ : TermAt E g (Rules i C T I))
  (f₀ : TermAt E f (line (Slots i C I) (Tree i C T)))
include i₀ g₀ f₀

theorem offered : TermAt E f (line (width i C T (tag i C T I g)) (Tree i C T)) :=
  let e := (widthTag c₀ t₀ i₀ g₀).rev
  f₀.conv (funEq e.first e (treeAt c₀ t₀).same)

theorem issueAt : TermAt E (issue i C T I g f) (Tree i C T) :=
  (system c₀ t₀).cons (tagAt c₀ t₀ i₀ g₀) (offered c₀ t₀ i₀ g₀ f₀)

theorem topEq : EqAt E (top i C T (issue i C T I g f)) (tag i C T I g) (Label i C T) :=
  (system c₀ t₀).headingBeta (tagAt c₀ t₀ i₀ g₀) (offered c₀ t₀ i₀ g₀ f₀)

theorem domEq : EqAt E (dom i C T (issue i C T I g f)) I (Marks i C) := by
  let h := labelAt c₀ t₀
  let q := topEq c₀ t₀ i₀ g₀ f₀
  let r := markAt (c₀.wk h.drop) (t₀.wk h.drop) h.var
  exact (sameBody h ((marksAt c₀).wk h.drop) r q.first q.second q).thenEq
    (markEq c₀ t₀ i₀ g₀)

theorem itemsEq : Same E (items i C T (issue i C T I g f)) (Slots i C I) i :=
  slotEq c₀ (domEq c₀ t₀ i₀ g₀ f₀)

theorem downEq :
    EqAt E (down i C T (issue i C T I g f)) f (line (items i C T (issue i C T I g f)) (Tree i C T)) :=
  let p := (widthTag c₀ t₀ i₀ g₀).thenEq (itemsEq c₀ t₀ i₀ g₀ f₀).rev
  ((system c₀ t₀).lowerBeta (tagAt c₀ t₀ i₀ g₀) (offered c₀ t₀ i₀ g₀ f₀)).conv
    (funEq p.first p (treeAt c₀ t₀).same)

theorem signEq :
    EqAt E (sign i C T (issue i C T I g f)) g (line (items i C T (issue i C T I g f)) T) := by
  let h := labelAt c₀ t₀
  let q := topEq c₀ t₀ i₀ g₀ f₀
  let r := ruleAt (c₀.wk h.drop) (t₀.wk h.drop) h.var
  let u := rulesAt (c₀.wk h.drop) (t₀.wk h.drop) (markAt (c₀.wk h.drop) (t₀.wk h.drop) h.var)
  let p := (itemsEq c₀ t₀ i₀ g₀ f₀).rev
  exact (sameBody h u r q.first q.second q).thenEq
    ((ruleEq c₀ t₀ i₀ g₀).conv (funEq p.first p t₀.same))

theorem childEq (a₀ : TermAt E a (Slots i C I)) :
    EqAt E (child i C T (issue i C T I g f) a) (call (Slots i C I) (Tree i C T) f a) (Tree i C T) :=
  let p := itemsEq c₀ t₀ i₀ g₀ f₀
  arrowAlong p (treeAt c₀ t₀).same (downEq c₀ t₀ i₀ g₀ f₀) (a₀.conv p.rev).same

theorem gateEq (a₀ : TermAt E a (Slots i C I)) :
    EqAt E (gate i C T (issue i C T I g f) a) (call (Slots i C I) T g a) T :=
  let p := itemsEq c₀ t₀ i₀ g₀ f₀
  arrowAlong p t₀.same (signEq c₀ t₀ i₀ g₀ f₀) (a₀.conv p.rev).same

end Annotated.Layered.Ground.Width.SameLevel

/-! Induct on the actual children of new names at the same level with any well-formed
motive. The open tree is used directly. -/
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

variable [Recipes]

def Hypotheses (E : Base X) (i : Nat) (C T : Obj X) (P : Pred X) (x : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a : Obj Y⦄, Arrow L E m →
    TermAt L a (items i C T x ∘ m) →
    Able L (atTree (P ∘ m) (child i (C ∘ m) (T ∘ m) (x ∘ m) a))

def Motive (E : Base X) (i j : Nat) (C T : Obj X) (P : Pred X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃y : Obj Y⦄, Arrow L E m →
    TermAt L y (Tree i (C ∘ m) (T ∘ m)) → Form L (atTree (P ∘ m) y) j

variable [WithTrees] [WithComputation] [Low i] [Deep j]
  (c₀ : Form E C i) (t₀ : Form E T i) {P : Pred X} (k₀ : Motive E i j C T P)
include c₀ t₀ k₀

theorem induction (x₀ : TermAt E x (Tree i C T))
    (next : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (Tree i (C ∘ m) (T ∘ m)) →
      Hypotheses L i (C ∘ m) (T ∘ m) (P ∘ m) y → Able L (atTree (P ∘ m) y)) :
    Able E (atTree P x) := by
  refine (WithTrees.realize (system c₀ t₀)).induct (l:=j) (P:=P) k₀ x₀ ?_
  intro Y L m y u h below
  refine next u h ?_
  intro Z N n a r w
  let q := u.comp r
  let c := c₀.wk q
  let t := t₀.wk q
  let g := treeAt c t
  let e := widthEq c t (topAt c t (h.pull r))
  let p := w.conv e.rev
  let v := (system c t).familyBelow (h.pull r)
  let z := arrowAlong e g.same v.same p.same
  let m₀ := k₀ (q.comp g.drop) g.var
  exact (below r p).byEq (sameFill g m₀ z.first z.second z)

end Annotated.Layered.Ground.Width.SameLevel

/-! A formula language for the last universe. Both the labels of the
width and its arguments are data. No quantification over U i. -/
namespace Annotated.Layered.Ground.Width
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {C T : Obj X}
  {D : Grid X} {M : Room X}

structure Ops (X : Type) where
  light : Obj X
  opposite : X → Term → Term
  joint : X → Term → Term → Term
  total : X → Term → Term → Term

namespace Ops
variable (s : Ops X)
def to (m : Y → X) : Ops Y :=
  ⟨s.light ∘ m,s.opposite ∘ m,s.joint ∘ m,s.total ∘ m⟩
def deny (x : Obj X) : Obj X := fun p => s.opposite p (x p)
def meet (x y : Obj X) : Obj X := fun p => s.joint p (x p) (y p)
def each (I f : Obj X) : Obj X := fun p => s.total p (I p) (f p)
end Ops

variable {s : Ops X}
structure Syntax (E : Base X) (i : Nat) (C T : Obj X) (s : Ops X) : Prop where
  content : Form E C i
  syntaxTy : Form E T i
  light : TermAt E s.light T
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L ((s.to m).deny x) (T ∘ m)
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L y (T ∘ m) → TermAt L ((s.to m).meet x y) (T ∘ m)
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f : Obj Y}, Arrow L E m →
    TermAt L I (Marks i (C ∘ m)) → TermAt L f (line (Slots i (C ∘ m) I) (T ∘ m)) →
    TermAt L ((s.to m).each I f) (T ∘ m)

theorem Syntax.pull (h : Syntax E i C T s) (r : Arrow L E m) :
    Syntax L i (C ∘ m) (T ∘ m) (s.to m) :=
  ⟨h.content.wk r,h.syntaxTy.wk r,h.light.pull r,fun a => h.deny (r.comp a),
   fun a => h.meet (r.comp a),fun a => h.each (r.comp a)⟩

structure Logic (E : Base X) (i : Nat) (C T : Obj X) (s : Ops X) (M : Room X) (D : Grid X) : Prop where
  syntaxAt : Syntax E i C T s
  site : Site E i M
  fixed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
    TermAt L f (T ∘ m) → Fixed L (M.to m) i (Annotated.Layered.Mahlo.Place.right (D ∘ m) f)
  light : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (M.to m) w → Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) (s.light ∘ m)) w
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x w : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → Here L (M.to m) w →
    (Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) ((s.to m).deny x)) w ↔ Has L (Annotated.Layered.Mahlo.Place.no (M.to m) (Annotated.Layered.Mahlo.Place.right (D ∘ m) x)) w)
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L y (T ∘ m) → Here L (M.to m) w →
    (Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) ((s.to m).meet x y)) w ↔
      Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) x) w ∧ Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) y) w)
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f w : Obj Y}, Arrow L E m →
    TermAt L I (Marks i (C ∘ m)) → TermAt L f (line (Slots i (C ∘ m) I) (T ∘ m)) →
    Here L (M.to m) w →
    (Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) ((s.to m).each I f)) w ↔
      Has L (gather (Slots i (C ∘ m) I) (hi (D ∘ m) (Slots i (C ∘ m) I) (T ∘ m) f)) w)

theorem Logic.pull (h : Logic E i C T s M D) (r : Arrow L E m) :
    Logic L i (C ∘ m) (T ∘ m) (s.to m) (M.to m) (D ∘ m) :=
  ⟨h.syntaxAt.pull r,h.site.pull r,fun a => h.fixed (r.comp a),fun a => h.light (r.comp a),
    fun a => h.deny (r.comp a),fun a => h.meet (r.comp a),fun a => h.each (r.comp a)⟩
end Annotated.Layered.Ground.Width
