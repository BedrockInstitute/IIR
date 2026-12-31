module

public import IIR.Sites.Equality

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J : Obj X} {i j k l : Nat}

section
variable {P S : Family X} [WithComputation] [Deep i]
variable (c₀ : Form E C (i+1)) (b₀ : Form E B (i+1))
  (s₀ : Split (bin c₀) (bin b₀) P S) (e : TermAt E I (Marks i B))
include c₀ b₀ s₀ e

section
/-! When an old width is already a dependent list from the preceding step, pull the
small fibres back along the projection to its base. -/
def shiftCode (i : Nat) (C B I : Obj X) (P : Family X) :=
  funOf (Bin C) (K (U i)) (field i (B ∘ Prod.fst) (I ∘ Prod.fst) P)

def clip (i : Nat) (C B I : Obj X) (P : Family X) (x : Obj X) :=
  point i B I (fill P (root i C (shiftCode i C B I P) x))
    (key i C (shiftCode i C B I P) x)

def putBack (i : Nat) (C B I : Obj X) (P S : Family X) (x : Obj X) :=
  point i C (shiftCode i C B I P) (fill S (root i B I x)) (key i B I x)

theorem shiftAt : TermAt E (shiftCode i C B I P) (Marks i C) :=
  let d := (bin c₀).drop
  chooseType (bin c₀) (fieldAt (b₀.wk d) (e.pull d) s₀.value)

theorem shiftEq (p : TermAt E a (Bin C)) :
    Same E (field i C (shiftCode i C B I P) a) (field i B I (fill P a)) i :=
  let d := (bin c₀).drop
  letType (bin c₀) (fieldAt (b₀.wk d) (e.pull d) s₀.value) p

theorem clipAt (h : TermAt E a (Slots i C (shiftCode i C B I P))) :
    TermAt E (clip i C B I P a) (Slots i B I) :=
  let r := shiftAt c₀ b₀ s₀ e
  let p := rootAt c₀ r h
  pointAt b₀ e (specialize (bin c₀) s₀.value p)
    ((keyAt c₀ r h).conv (shiftEq c₀ b₀ s₀ e p))

theorem fixedKey (h : TermAt E a (Slots i B I)) :
    Same E (field i C (shiftCode i C B I P) (fill S (root i B I a)))
      (field i B I (root i B I a)) i :=
  let p := rootAt b₀ e h
  let r := specialize (bin b₀) s₀.push p
  (shiftEq c₀ b₀ s₀ e r).thenEq (fieldEq b₀ e (s₀.restore.pull (p.insert (bin b₀))))

theorem backAt (h : TermAt E a (Slots i B I)) :
    TermAt E (putBack i C B I P S a) (Slots i C (shiftCode i C B I P)) :=
  pointAt c₀ (shiftAt c₀ b₀ s₀ e) (specialize (bin b₀) s₀.push (rootAt b₀ e h))
    ((keyAt b₀ e h).conv (fixedKey c₀ b₀ s₀ e h).rev)

end

section
/-! The projection from the new width has an open section at each index of the
preceding stage. -/
def clipRow (i : Nat) (C B I : Obj X) (P : Family X) : Family X :=
  clip i (C ∘ Prod.fst) (B ∘ Prod.fst) (I ∘ Prod.fst) (rebase P Prod.fst) Prod.snd

def backRow (i : Nat) (C B I : Obj X) (P S : Family X) : Family X :=
  putBack i (C ∘ Prod.fst) (B ∘ Prod.fst) (I ∘ Prod.fst)
    (rebase P Prod.fst) (rebase S Prod.fst) Prod.snd

theorem backEq (h : TermAt E a (Slots i B I)) :
    EqAt E (clip i C B I P (putBack i C B I P S a)) a (Slots i B I) := by
  let p := rootAt b₀ e h
  let k := keyAt b₀ e h
  let m := shiftAt c₀ b₀ s₀ e
  let d := specialize (bin b₀) s₀.push p
  let z := fixedKey c₀ b₀ s₀ e h
  let r := firstBeta (bin c₀) m d (k.conv z.rev)
  let t := secondBeta (bin c₀) m d (k.conv z.rev)
  let u := sameBody (bin c₀) ((bin b₀).wk (bin c₀).drop) s₀.value r.first d r
  let j := u.thenEq (s₀.restore.pull (p.insert (bin b₀)))
  exact (pointEq b₀ e j ((t.conv z).conv (fieldEq b₀ e j).rev)).thenEq (pointRestore b₀ e h)

theorem refit :
    Split (slotsAt c₀ (shiftAt c₀ b₀ s₀ e)) (slotsAt b₀ e)
      (clipRow i C B I P) (backRow i C B I P S) := by
  let d := slotsAt c₀ (shiftAt c₀ b₀ s₀ e)
  let k := (slotsAt b₀ e)
  let h := k.drop
  exact ⟨clipAt (c₀.wk d.drop) (b₀.wk d.drop) (s₀.pull d.drop) (e.pull d.drop) d.var,
    backAt (c₀.wk h) (b₀.wk h) (s₀.pull h) (e.pull h) k.var,
    backEq (c₀.wk h) (b₀.wk h) (s₀.pull h) (e.pull h) k.var⟩

end

end

section
/-! The next base uses only the original names, the base of the old widths and one
Boolean coordinate. All three lie at levels at most i+1. -/
theorem Split.changeLevels {a₀ : Form E A i} {b₀ : Form E B j}
    {a₁ : Form E A k} {b₁ : Form E B l} {P S : Family X} (r : Split a₀ b₀ P S) :
    Split a₁ b₁ P S := ⟨r.value,r.push,r.restore⟩

namespace Rise
def tail (i : Nat) (B : Obj X) := Duo (i+1) 0 B (K bool)
def core (i : Nat) (A B : Obj X) := Duo (i+1) (i+1) A (tail i B)
def base (i : Nat) (A B a b : Obj X) := put (i+1) (i+1) A (tail i B) a (put (i+1) 0 B (K bool) b (K yes))
def readA (i : Nat) (A B : Obj X) := feed (fst (i+1) (i+1) A (tail i B)) (look (core i A B))
def insertA (i : Nat) (A B b : Obj X) :=
  feed (wrap (core i A B)) (place (i+1) (i+1) A (tail i B) (put (i+1) 0 B (K bool) b (K yes)))

def readT (i : Nat) (A B : Obj X) := feed (snd (i+1) (i+1) A (tail i B)) (look (core i A B))
def insertT (i : Nat) (A B a : Obj X) :=
  feed (wrap (core i A B)) (other (i+1) (i+1) A (tail i B) a)

def readB (i : Nat) (A B : Obj X) := feed (fst (i+1) 0 B (K bool)) (readT i A B)
def insertB (i : Nat) (A B a : Obj X) := feed (insertT i A B a) (place (i+1) 0 B (K bool) (K yes))
def readBit (i : Nat) (A B : Obj X) := feed (snd (i+1) 0 B (K bool)) (readT i A B)
def insertBit (i : Nat) (A B a b : Obj X) := feed (insertT i A B a) (other (i+1) 0 B (K bool) b)

variable [Deep i]
variable (a₀ : Form E A (i+1)) (b₀ : Form E B (i+1))
include a₀ b₀

omit a₀ in
theorem tailAt : Form E (tail i B) (i+1) := (duo b₀ (bit E)).level (Nat.max_eq_left (Nat.zero_le _))

theorem coreAt : Form E (core i A B) (i+1) := (duo a₀ (tailAt b₀)).level (Nat.max_self _)

theorem baseAt (u : TermAt E a A) (v : TermAt E b B) :
    TermAt E (base i A B a b) (core i A B) :=
  putAt a₀ (tailAt b₀) u (putAt b₀ (bit E) v (trueBit E))

variable [WithComputation]

theorem toA (v : TermAt E b B) :
    Split (bin (coreAt a₀ b₀)) a₀ (readA i A B) (insertA i A B b) :=
  (observe (coreAt a₀ b₀)).chain (fstSplit a₀ (tailAt b₀) (putAt b₀ (bit E) v (trueBit E))).changeLevels

theorem toT (u : TermAt E a A) :
    Split (bin (coreAt a₀ b₀)) (tailAt b₀) (readT i A B) (insertT i A B a) :=
  (observe (coreAt a₀ b₀)).chain (sndSplit a₀ (tailAt b₀) u).changeLevels

theorem toB (u : TermAt E a A) :
    Split (bin (coreAt a₀ b₀)) b₀ (readB i A B) (insertB i A B a) :=
  (toT a₀ b₀ u).chain (fstSplit b₀ (bit E) (trueBit E))

theorem toBit (u : TermAt E a A) (v : TermAt E b B) :
    Split (bin (coreAt a₀ b₀)) (bit E) (readBit i A B) (insertBit i A B a b) :=
  (toT a₀ b₀ u).chain (sndSplit b₀ (bit E) v)

end Rise

end

end Annotated.Layered.StableTest.Width

end

section
/-! Map all old names into the next level by recursion on trees. Only a translation of
guards is required, with no prior choice of a subfamily of names. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

variable {φ : Obj X}

def revised (i : Nat) (F O φ a : Obj X) :=
  Canopy.chain (pad i (i+1) (classOf i F a)) F O φ (spread i (i+1) (classOf i F a) F (guardAt i F a))
def transfer (i : Nat) (F O φ : Obj X) : ObjectTrees.Handler X :=
  fun q a _ t => node (i+1) O (pad i (i+1) (classOf i F (hold a)))
    (revised i F O φ (hold a)) (hold t) q
def embed (i : Nat) (F O φ : Obj X) :=
  Canopy.iterate (i+1) (i+2) (label i F) (span i F) (Name (i+1) O) (transfer i F O φ)

omit [Recipes] [WithTrees] in
theorem compose (a₀ : Form E A i) (b₀ : Form E B j) (q : Form E V l)
    (k : TermAt E f (line B V)) (t₀ : TermAt E g (line A B)) :
    TermAt E (Canopy.chain A B V f g) (line A V) := by
  let r := a₀.drop
  exact funLam a₀ q (use (b₀.wk r) (q.wk r) (k.pull r)
    (use (a₀.wk r) (b₀.wk r) (t₀.pull r) a₀.var))

omit [Recipes] [WithTrees] in
theorem composeBeta (a₀ : Form E A i) (b₀ : Form E B j) (q : Form E V l)
    (k : TermAt E f (line B V)) (t₀ : TermAt E g (line A B)) (r₀ : TermAt E t A) :
    EqAt E (call A V (Canopy.chain A B V f g) t) (call B V f (call A B g t)) V := by
  let r := a₀.drop
  exact Script.beta a₀ (q.wk r) (use (b₀.wk r) (q.wk r) (k.pull r)
    (use (a₀.wk r) (b₀.wk r) (t₀.pull r) a₀.var)) r₀

omit [Book] [WithTrees] in
theorem shape (i : Nat) (F O φ a b t : Obj X) :
    ObjectTrees.applied (transfer i F O φ) a b t =
      node (i+1) O (pad i (i+1) (classOf i F a)) (revised i F O φ a) t := rfl

omit [Book] [WithTrees] in
theorem moveTransfer (i : Nat) (F O φ : Obj X) (m : Y → X) :
    transfer i F O φ ∘ m = transfer i (F ∘ m) (O ∘ m) (φ ∘ m) := rfl

omit [Recipes] [WithTrees] in
theorem composeDomain {A' : Obj X} (d : Same E A A' i) (k : Form E B j) (q : Form E V l)
    (s : TermAt E f (line B V)) (r : TermAt E g (line A B)) :
    EqAt E (Canopy.chain A B V f g) (Canopy.chain A' B V f g) (line A V) := by
  let e := Form.drop d.first
  let t := arrowAlong (d.pull e) (k.wk e).same (r.pull e).same (Form.var d.first).same
  let w := arrowEq (k.wk e) (q.wk e) (s.pull e).same t.first t
  exact lambdaAlong d (q.wk e).same w

variable (h : Form E F (i+1)) (o : Form E O (i+2)) (c : TermAt E φ (line F O))
include h o c

omit [Recipes] [WithTrees] in
theorem revision [Deep i] (t₀ : TermAt E a (label i F)) :
    TermAt E (revised i F O φ a) (line (pad i (i+1) (classOf i F a)) O) :=
  compose (timesForm (arity h t₀) (one E (i+1))) h o c
    (spreadAt (arity h t₀) h (gateAt h t₀))

theorem transferAt [Deep (i + 1)] [Deep i] (a₀ : TermAt E a (label i F))
    (t₀ : TermAt E t (line (see (i+1) (label i F) (span i F) a) (Name (i+1) O))) :
    TermAt E (node (i+1) O (pad i (i+1) (classOf i F a)) (revised i F O φ a) t)
      (Name (i+1) O) := by
  let y₀ := (timesForm (arity h a₀) (one E (i+1))).level (Nat.max_eq_right (Nat.le_succ _))
  let y₁ := funEq ((spine h).field a₀) (spanBeta h a₀) (names o).same
  exact make o y₀ (revision h o c a₀) (t₀.conv y₁)

theorem transferStep [Deep (i + 1)] [Deep i] :
    Canopy.Step E (i+1) (label i F) (span i F) (Name (i+1) O) (transfer i F O φ) := by
  intro Y L m a b t r a₀ _ t₀
  rw [moveTransfer, shape]
  exact transferAt (h.wk r) (o.wk r) (c.pull r) a₀ t₀

theorem embedding [Deep (i + 1)] [Deep i] :
    TermAt E (embed i F O φ) (line (Name i F) (Name (i+1) O)) :=
  (spine h).iterates (names o) (transferStep h o c)

theorem transferBeta [Deep (i + 1)] [Deep i] (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Canopy.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (call (Name i F) (Name (i+1) O) (embed i F O φ) (raw i F a b))
      (node (i+1) O (pad i (i+1) (classOf i F a)) (revised i F O φ a)
        (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F) (Name (i+1) O) (embed i F O φ) b)) (Name (i+1) O) :=
  by
    rw [← shape i F O φ a b (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F) (Name (i+1) O) (embed i F O φ) b)]
    exact (spine h).iteratesBeta (names o) (transferStep h o c) a₀ b₀

end VTree

end Annotated.Layered.Mahlo

/-! Apply the maps of guards and names to separate rows. Embedding atomic names
preserves the indices of their children, using a unit coordinate to account for the
level change. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

variable {φ : Obj X}

def row (i : Nat) (F O I φ f : Obj X) := Canopy.chain (pad i (i+1) I) F O φ (spread i (i+1) I F f)
def image (i : Nat) (F O φ I f t : Obj X) :=
  node (i+1) O (pad i (i+1) I) (row i F O I φ f) t

variable (h : Form E F (i+1)) (o : Form E O (i+2)) (c : TermAt E φ (line F O))
include h o c

omit [Recipes] [WithTrees] in
theorem rowAt [Deep i] (k : Form E I i) (s : TermAt E f (line I F)) :
    TermAt E (row i F O I φ f) (line (pad i (i+1) I) O) :=
  compose (timesForm k (one _ (i+1))) h o c (spreadAt k h s)

theorem imageAt [Deep (i + 1)] [Deep i] (k : Form E I i) (s : TermAt E f (line I F))
    (t₀ : TermAt E t (line (pad i (i+1) I) (Name (i+1) O))) :
    TermAt E (image i F O φ I f t) (Name (i+1) O) :=
  make o ((timesForm k (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ _)))
    (rowAt h o c k s) t₀

theorem adjust [Deep (i + 1)] [Deep i] (k : Form E I i) (s : TermAt E f (line I F))
    (t₀ : TermAt E t (line (pad i (i+1) I) (Name (i+1) O))) :
    EqAt E (node (i+1) O (pad i (i+1) (classOf i F (tag i F I f)))
      (revised i F O φ (tag i F I f)) t) (image i F O φ I f t) (Name (i+1) O) := by
  let u₀ := univ E i
  let a₀ := tagAt h k s
  let z := (ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more u₀ k (arity h a₀) (tagBeta h k s).rev
  let l₀ := funSpace u₀.var (h.wk u₀.drop)
  let z₀ := z.more l₀ s (gateAt h a₀) (tagGuard h k s).rev
  let r := u₀.drop.comp l₀.drop
  let m₀ := funSpace (timesForm (u₀.var.pull l₀.drop) (one _ (i+1))) ((names o).wk r)
  let y₁ := z₀.atType m₀
  let z₁ := z₀.more m₀ t₀ (t₀.conv y₁) t₀.same
  let r₁ := r.comp m₀.drop
  let t' := imageAt (h.wk r₁) (o.wk r₁) (c.pull r₁)
    (u₀.var.pull (l₀.drop.comp m₀.drop)) (l₀.var.pull m₀.drop) m₀.var
  exact (z₁.onValue ((names o).wk r₁) t').rev

theorem mapChildren [Deep (i + 1)] [Deep i] (k : Form E I i) (v₀ : TermAt E g (line I (Name i F))) :
    TermAt E (row i (Name i F) (Name (i+1) O) I (embed i F O φ) g) (line (pad i (i+1) I) (Name (i+1) O)) :=
  compose (timesForm k (one _ (i+1))) (names h) (names o)
    (embedding h o c) (spreadAt k (names h) v₀)

theorem transferChange [Deep (i + 1)] [Deep i] {v : Obj X} (a₀ : TermAt E a (label i F))
    (e : EqAt E t v (line (see (i+1) (label i F) (span i F) a) (Name (i+1) O))) :
    EqAt E (node (i+1) O (pad i (i+1) (classOf i F a)) (revised i F O φ a) t)
      (node (i+1) O (pad i (i+1) (classOf i F a)) (revised i F O φ a) v)
      (Name (i+1) O) := by
  let r := funSpace ((spine h).field a₀) (names o)
  let m := transferAt (h.wk r.drop) (o.wk r.drop) (c.pull r.drop)
    (a₀.pull r.drop) r.var
  exact sameBody r ((names o).wk r.drop) m e.first e.second e

theorem embedNode [Deep (i + 1)] [Deep i] (k : Form E I i) (s : TermAt E f (line I F))
    (v₀ : TermAt E g (line I (Name i F))) :
    EqAt E (call (Name i F) (Name (i+1) O) (embed i F O φ) (node i F I f g))
      (node (i+1) O (pad i (i+1) I) (row i F O I φ f) (row i (Name i F) (Name (i+1) O) I (embed i F O φ) g))
      (Name (i+1) O) :=
  by
    let a₀ := tagAt h k s
    let b₀ := lifted h k s v₀
    let z := univ E i
    let d := sameFill z ((timesForm z.var (one _ (i+1))).level
      (Nat.max_eq_right (Nat.le_succ _))) (arity h a₀) k (tagBeta h k s)
    let e := composeDomain ((spanBeta h a₀).thenEq d) (names h) (names o)
      (embedding h o c) b₀
    let g' := transferChange h o c a₀ e
    exact (transferBeta h o c a₀ b₀).thenEq
      (g'.thenEq (adjust h o c k s (mapChildren h o c k v₀)))
end VTree

end Annotated.Layered.Mahlo

/-! Project any large index to a small one and lift the small index in the reverse
direction. Both substitutions give judgemental equations on open terms. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

variable {φ : Obj X}

omit [Recipes] [WithTrees] in
theorem rowBeta [Deep i] (h : Form E F l) (o : Form E O d) (c : TermAt E φ (line F O))
    (k : Form E I i) (s : TermAt E f (line I F)) (r : TermAt E t (pad i (i+1) I)) :
    EqAt E (call (pad i (i+1) I) O (row i F O I φ f) t) (call F O φ (call I F f (forget i (i+1) I t))) O := by
  let a' := spreadAt (j := i+1) k h s
  let b' := timesForm k (one _ (i+1))
  exact (composeBeta b' h o c a' r).thenEq
    (arrowEq h o c.same (use b' h a' r) (spreadBeta k h s r))

omit [Recipes] [WithTrees] in
theorem rowUp [Deep i] (h : Form E F l) (o : Form E O d) (c : TermAt E φ (line F O))
    (k : Form E I i) (s : TermAt E f (line I F)) (r : TermAt E t I) :
    EqAt E (call (pad i (i+1) I) O (row i F O I φ f) (up i (i+1) I t)) (call F O φ (call I F f t)) O := by
  let t₀ := Place.Registry.plus (j := i+1) k r
  let z₀ := project k (one _ (i+1)) t₀
  let e' := arrowEq k h s.same z₀ (retract k r)
  exact (rowBeta h o c k s t₀).thenEq (arrowEq h o c.same (use k h s z₀) e')

end VTree

end Annotated.Layered.Mahlo

end

set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k l : Nat}
open Annotated.Layered.Mahlo.Canopy

section
/-! A general translation of names assigns to each old label a new width, guards and a
projection back to the old branches. -/
open Annotated.Layered.Mahlo (see )
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

structure Codec (X : Type) where
  choice : Family X
  guards : Family X
  indices : Family X

def Codec.to (p : Codec X) (m : Y → X) : Codec Y :=
  ⟨rebase p.choice m,rebase p.guards m,rebase p.indices m⟩

structure ValidMap (E : Base X) (i : Nat) (A B C T : Obj X) (p : Codec X) : Prop where
  src : FamilyOf E (i+1) A B
  base : Form E C (i+1)
  guards : Form E T (i+1)
  code : TermAt src.base.bind p.choice (Marks i (C ∘ Prod.fst))
  signs : TermAt src.base.bind p.guards (line (Slots i (C ∘ Prod.fst) p.choice) (T ∘ Prod.fst))
  points : TermAt src.base.bind p.indices (line (Slots i (C ∘ Prod.fst) p.choice)
    (see (i+1) (A ∘ Prod.fst) (B ∘ Prod.fst) Prod.snd))

variable [Recipes]
def old (i : Nat) (A B : Obj X) := treeOf (i+1) A B
def remap (i : Nat) (A B C T : Obj X) (p : Codec X) (a t : Obj X) :=
  issue i C T (fill p.choice a) (fill p.guards a)
    (chain (Slots i C (fill p.choice a)) (see (i+1) A B a) (Tree i C T) t (fill p.indices a))

def action (i : Nat) (A B C T : Obj X) (p : Codec X) : Handler X :=
  fun x a _ t => remap i A B C T p (K a) (K t) x

def convert (i : Nat) (A B C T : Obj X) (p : Codec X) :=
  iterate (i+1) (i+1) A B (Tree i C T) (action i A B C T p)

def image (i : Nat) (A B C T : Obj X) (p : Codec X) (x : Obj X) :=
  call (old i A B) (Tree i C T) (convert i A B C T p) x

namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

omit [Recipes] in
theorem pull (h : Arrow L E m) :
    ValidMap L i (A ∘ m) (B ∘ m) (C ∘ m) (T ∘ m) (p.to m) :=
  ⟨v.src.pull h,v.base.wk h,v.guards.wk h,v.code.pull (h.pair v.src.base),
   v.signs.pull (h.pair v.src.base),v.points.pull (h.pair v.src.base)⟩

omit [Recipes] in
theorem choose (h : TermAt E a A) :
    TermAt E (fill p.choice a) (Marks i C) := specialize v.src.base v.code h

omit [Recipes] in
theorem sign (h : TermAt E a A) :
    TermAt E (fill p.guards a) (Rules i C T (fill p.choice a)) :=
  specialize v.src.base v.signs h

omit [Recipes] in
theorem project (h : TermAt E a A) :
    TermAt E (fill p.indices a) (line (Slots i C (fill p.choice a)) (see (i+1) A B a)) :=
  specialize v.src.base v.points h

variable [WithTrees] [WithComputation] [Deep i]
theorem build (h : TermAt E a A) (k : TermAt E t (line (see (i+1) A B a) (Tree i C T))) :
    TermAt E (remap i A B C T p a t) (Tree i C T) :=
  issueAt v.base v.guards (v.choose h) (v.sign h)
    (compose (slotsAt v.base (v.choose h)) (v.src.field h) (treeAt v.base v.guards) k (v.project h))

theorem step : Step E (i+1) A B (Tree i C T) (action i A B C T p) := by
  intro Y L m a b t u e _ w
  exact (v.pull u).build e w

theorem transfer : TermAt E (convert i A B C T p) (line (old i A B) (Tree i C T)) :=
  v.src.iterates (treeAt v.base v.guards) v.step

theorem apply (h : TermAt E x (old i A B)) : TermAt E (image i A B C T p x) (Tree i C T) :=
  use v.src.tree (treeAt v.base v.guards) v.transfer h

end ValidMap

end

section
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

section
/-! Unfold the image of an arbitrary open tree using identity of the fold results
alone. -/
variable [Recipes]

def rowImage (i : Nat) (A B C T : Obj X) (p : Codec X) (a b : Obj X) :=
  chain (see (i+1) A B a) (old i A B) (Tree i C T) (convert i A B C T p) b

def display (i : Nat) (A B C T : Obj X) (p : Codec X) (x : Obj X) :=
  let a := headAt (i+1) A B x
  remap i A B C T p a (rowImage i A B C T p a (lower (i+1) A B x))

variable [WithTrees] [WithComputation] [Deep i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

theorem beta (a₀ : TermAt E a A) (b₀ : TermAt E b (branch (i+1) A B a)) :
    EqAt E (image i A B C T p (sup (i+1) A B a b))
      (remap i A B C T p a (rowImage i A B C T p a b)) (Tree i C T) :=
  v.src.iteratesBeta (treeAt v.base v.guards) v.step a₀ b₀

theorem openEq (h : TermAt E x (old i A B)) :
    EqAt E (image i A B C T p (rebuilt (i+1) A B x))
      (display i A B C T p x) (Tree i C T) :=
  v.beta (v.src.heading h) (v.src.familyBelow h)

theorem path (h : TermAt E x (old i A B)) :
    Able E (equate (i+1) (Tree i C T) (display i A B C T p x) (image i A B C T p x)) := by
  let u := treeAt v.base v.guards
  obtain ⟨f,k⟩ := v.src.foldPath u v.step h
  let e := v.openEq h
  let d := idForm (u.wk u.drop) u.var ((v.apply h).pull u.drop)
  exact ⟨f,k.conv (sameFill u d e.first e.second e)⟩

theorem rowAt (h : TermAt E a A) (k : TermAt E b (branch (i+1) A B a)) :
    TermAt E (rowImage i A B C T p a b) (line (see (i+1) A B a) (Tree i C T)) :=
  compose (v.src.field h) v.src.tree (treeAt v.base v.guards) v.transfer k

theorem domAt (h : TermAt E x (old i A B)) :
    Same E (items i C T (display i A B C T p x))
      (Slots i C (fill p.choice (headAt (i+1) A B x))) (i+1) :=
  let a := v.src.heading h
  let s := v.choose a
  itemsEq v.base v.guards s (v.sign a)
    (compose (slotsAt v.base s) (v.src.field a) (treeAt v.base v.guards)
      (v.rowAt a (v.src.familyBelow h)) (v.project a))

end ValidMap

end

section
/-! At each branch of the unfolded image of an open tree, recover the guard at the
projected index and the image of the corresponding old child. -/
def inspect (i : Nat) (A B C : Obj X) (p : Codec X) (a z : Obj X) :=
  call (Slots i C (fill p.choice a)) (see (i+1) A B a) (fill p.indices a) z

variable [Recipes]
def fetch (i : Nat) (A B C : Obj X) (p : Codec X) (x z : Obj X) :=
  let a := headAt (i+1) A B x
  call (see (i+1) A B a) (old i A B) (lower (i+1) A B x) (inspect i A B C p a z)

variable [WithTrees] [WithComputation] [Deep i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

variable (x₀ : TermAt E x (old i A B))
  (z₀ : TermAt E z (Slots i C (fill p.choice (headAt (i+1) A B x))))
include x₀ z₀

theorem input : TermAt E (inspect i A B C p (headAt (i+1) A B x) z)
    (see (i+1) A B (headAt (i+1) A B x)) :=
  let a := v.src.heading x₀
  use (slotsAt v.base (v.choose a)) (v.src.field a) (v.project a) z₀

theorem below : TermAt E (fetch i A B C p x z) (old i A B) :=
  use (v.src.field (v.src.heading x₀)) v.src.tree (v.src.familyBelow x₀) (v.input x₀ z₀)

theorem replay :
    EqAt E (child i C T (display i A B C T p x) z) (image i A B C T p (fetch i A B C p x z))
      (Tree i C T) := by
  let a := v.src.heading x₀
  let d := v.src.field a
  let h := v.choose a
  let t := treeAt v.base v.guards
  let g := v.rowAt a (v.src.familyBelow x₀)
  let b := compose (slotsAt v.base h) d t g (v.project a)
  let u := childEq v.base v.guards h (v.sign a) b z₀
  let j := composeBeta (slotsAt v.base h) d t g (v.project a) z₀
  let w := composeBeta d v.src.tree t v.transfer (v.src.familyBelow x₀) (v.input x₀ z₀)
  exact u.thenEq (j.thenEq w)

theorem read :
    EqAt E (gate i C T (display i A B C T p x) z)
      (call (Slots i C (fill p.choice (headAt (i+1) A B x))) T
        (fill p.guards (headAt (i+1) A B x)) z) T :=
  let a := v.src.heading x₀
  let h := v.choose a
  let g := v.rowAt a (v.src.familyBelow x₀)
  gateEq v.base v.guards h (v.sign a)
    (compose (slotsAt v.base h) (v.src.field a) (treeAt v.base v.guards) g (v.project a)) z₀

end ValidMap

end

section
/-! In the object syntax, an occurrence carries an old witness and an identity from
the given name to its image. -/
variable [Recipes]

def matchAt (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) : Family X :=
  equate (i+1) (Tree i (C ∘ Prod.fst) (T ∘ Prod.fst)) (y ∘ Prod.fst)
    (image i (A ∘ Prod.fst) (B ∘ Prod.fst) (C ∘ Prod.fst) (T ∘ Prod.fst)
      (p.to Prod.fst) Prod.snd)
def hits (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) :=
  abs (old i A B) (K (U (i+1))) (matchAt i A B C T p y)
def saved (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) :=
  sum (i+1) (i+1) (old i A B) (hits i A B C T p y)
def Hit (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) : Obj X :=
  fun q => (saved i A B C T p y q).ty

variable [WithTrees] [WithComputation] [Deep i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

theorem target : Form E (Tree i C T) (i+1) := treeAt v.base v.guards

variable (y₀ : TermAt E y (Tree i C T))
include y₀

theorem matchType : Form v.src.tree.bind (matchAt i A B C T p y) (i+1) :=
  let w := v.src.tree
  idForm (v.target.wk w.drop) (y₀.pull w.drop) ((v.pull w.drop).apply w.var)

theorem row : TermAt E (hits i A B C T p y) (line (old i A B) (K (U (i+1)))) :=
  chooseType v.src.tree (v.matchType y₀)

theorem hitAt : Form E (Hit i A B C T p y) (i+1) :=
  (sumForm v.src.tree (v.row y₀)).level (Nat.max_self _)

theorem found (x₀ : TermAt E x (old i A B)) (r : EqAt E y (image i A B C T p x) (Tree i C T)) :
    Able E (Hit i A B C T p y) := by
  obtain ⟨s,h⟩ := Annotated.Layered.Mahlo.ObjectTrees.byRefl v.target y₀ (v.apply x₀) r
  exact ⟨_,pack v.src.tree (v.row y₀) x₀ (h.conv (letType v.src.tree (v.matchType y₀) x₀).rev)⟩

theorem locate (q : Able E (Hit i A B C T p y)) :
    ∃ x, TermAt E x (old i A B) ∧ Able E (equate (i+1) (Tree i C T) y (image i A B C T p x)) := by
  obtain ⟨z,h⟩ := q
  let k := proj₁ v.src.tree (v.row y₀) h
  let s := proj₂ v.src.tree (v.row y₀) h
  exact ⟨_,k,_,s.conv (letType v.src.tree (v.matchType y₀) k)⟩

end ValidMap

end

section
/-! All children of an image lie in the image, including those with false guards. For
an open term construct a ΠΣ witness on the unfolded image, then transport it back to
the actual image by Id-elimination at the same level. -/
variable [Recipes]

def perChild (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) : Family X :=
  Hit i (A ∘ Prod.fst) (B ∘ Prod.fst) (C ∘ Prod.fst) (T ∘ Prod.fst) (p.to Prod.fst)
    (child i (C ∘ Prod.fst) (T ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd)

def Inward (i : Nat) (A B C T : Obj X) (p : Codec X) (y : Obj X) :=
  prod (items i C T y) (perChild i A B C T p y)

variable [WithTrees] [WithComputation] [Deep i]
namespace ValidMap
variable {p : Codec X} (v : ValidMap E i A B C T p)
include v

theorem perAt (y₀ : TermAt E y (Tree i C T)) :
    Form (itemsAt v.base v.guards y₀).bind (perChild i A B C T p y) (i+1) := by
  let d := itemsAt v.base v.guards y₀
  let g := v.pull d.drop
  exact g.hitAt (childAt g.base g.guards (y₀.pull d.drop) d.var)

theorem inwardAt (y₀ : TermAt E y (Tree i C T)) :
    Form E (Inward i A B C T p y) (i+1) :=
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
    (q : Able E (equate (i+1) (Tree i C T) y z)) (a : Able E (Inward i A B C T p y)) :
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
      (equate (i+1) (Tree i C T) (child i C T y z) (image i A B C T p x)) := by
  obtain ⟨d,r⟩ := h
  exact v.locate (childAt v.base v.guards y₀ z₀)
    ⟨_,applyTerm (itemsAt v.base v.guards y₀) (v.perAt y₀) r z₀⟩

end ValidMap

end

end

end Annotated.Layered.StableTest.Width.SameLevel
