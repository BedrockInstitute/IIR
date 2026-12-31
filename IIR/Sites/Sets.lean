module

public import IIR.Sites.EmptyElimination
public import IIR.Sites.Membership

@[expose] public section

set_option autoImplicit false

section
/-! A family of guards is interpreted by a single open object term. If positions lie
at level i, λ-abstraction codes each stable family of guards at level i. -/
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

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {H : Grid X}

def words (i : Nat) (M : Room X) : Grid X :=
  fun q a => closedAt M (fun _ w => fibre (M.pt q) i a w) q

def cite (i : Nat) (M : Room X) (I : Obj X) (H : Grid X) (g : Obj X) :=
  node i (family i M.pt) I (quoted i M I H) g

omit [Recipes] [WithTrees] in
theorem localWords [Layered.Fits i] (s : Site E i M) :
    Sense E i i (family i M.pt) M (words i M) := by
  refine ⟨famTy s.points,s,Nat.le_refl _,?_⟩
  intro Y L m f r h
  have u : Place.Fits L (M.to m) i (fun q w => fibre (M.pt (m q)) i (f q) w) := by
    intro Z K n v e v₀
    exact mapType (s.points.wk (r.comp e)) (h.pull e) v₀
  exact ((s.pull r).stable u).levelAt (Nat.max_self _)

theorem localPresentation [Deep i] (s : Site E i M) (k : Batch E M i i I H)
    (u : TermAt E g (line I (Name i (family i M.pt)))) :
    Shows E i i (family i M.pt) M (words i M) I H g (cite i M I H g) :=
  ((localWords s).showNode k.size (Registry.quoteAt s k) u).alternative k
    fun r w₀ a₀ => Registry.sameRow (s.pull r) (k.pull r) a₀ w₀

end VTree

end Annotated.Layered.Mahlo

/-! Use the internal identity of the two distinct Booleans as the empty index.
Transport by J gives any required result from a contradiction. The guard type F is
arbitrary and need not have a true guard. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Place.Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Place.Row X} {T : Place.Row X} {c e : Nat}

omit [Recipes] [WithTrees] in
theorem Site.stopped (s : Site E i R₀) : Fixed E R₀ i R₀.stop := by
  refine ⟨s.stops,?_,?_⟩
  · intro Y L m v w r u₀ v₀ h z
    exact s.pass r u₀ v₀ h z
  · intro Y L m w r u₀ h
    let q := s.pull r
    exact q.against (q.fitsNo q.stops) u₀ h (q.dismiss q.stops u₀ fun _ _ _ z => z)

def yesRow (j : Nat) : Place.Row X := fun _ _ => unit j

omit [Recipes] [WithTrees] in
theorem yesAt (E : Base X) (j : Nat) [Layered.Fits j] (w : Obj X) : Has E (yesRow j) w :=
  ⟨_,Script.sole E j⟩

omit [Recipes] [WithTrees] in
theorem yesFixed (E : Base X) (M : Room X) (j : Nat) [Layered.Fits j] : Fixed E M j (yesRow j) :=
  ⟨fun ⦃_ _ _ _⦄ _ _ => one _ _,
    fun ⦃_ _ _ _ _⦄ _ _ _ _ _ => yesAt _ _ _, fun _ _ _ => yesAt _ _ _⟩
def unrestricted (j : Nat) : Grid X := fun _ _ _ => unit j
omit [Recipes] [WithTrees] in
theorem allInput (M : Room X) (j : Nat) [Layered.Fits j] (k : Form E A i) :
    Batch E M i j A (unrestricted j) :=
  ⟨k,fun _ _ => yesFixed _ _ _⟩

end Place

open Place
open Place.Registry (pad up forget retract)
namespace VTree
variable {F g : Obj X} {M : Room X} {D₀ : Grid X}

def contradiction : Obj X := hold (ident 0 Write.bool Write.yes Write.no)
omit [Recipes] [WithTrees] in
theorem contraTy (E : Base X) : Form E contradiction 0 :=
  idForm (bit E) (trueBit E) (falseBit E)
def toBase (i : Nat) (x : Obj X) :=
  match i with
  | 0 => x
  | j+1 => forget 0 (j+1) contradiction x

omit [Recipes] [WithTrees] in
theorem toBaseAt [Layered.Fits i] (x₀ : TermAt E x (void i)) : TermAt E (toBase i x) contradiction := by
  cases i with
  | zero => exact x₀
  | succ j => exact project (contraTy E) (one E (j+1)) x₀

def trivialize (i j : Nat) (A : Obj X) := funOf (void i) A (fun q =>
  transport 0 j Write.bool (either j (hold (unit j)) A q.1)
    Write.yes Write.no (toBase i Prod.snd q) (star j))

omit [Recipes] [WithTrees] in
theorem trivializeAt [Deep j] (i : Nat) [Layered.Fits i] (k : Form E A j) :
    TermAt E (trivialize i j A) (line (void i) A) := by
  let n := voidType E i
  let B := k.wk n.drop
  let u₀ := one n.bind j
  let e := toBaseAt n.var
  let q := Annotated.Layered.Mahlo.branchType u₀ B
  let b := (Script.sole n.bind j).conv (chooseSide u₀ B true).rev
  exact funLam n k
    ((Script.move (bit n.bind) q (trueBit _) (falseBit _) e b).conv (chooseSide u₀ B false))

omit [Recipes] [WithTrees] in
theorem impossible [Deep j] [Layered.Fits i] (k : Form E A j) (x₀ : TermAt E x (void i)) : Able E A :=
  ⟨_,use (voidType E i) k (trivializeAt i k) x₀⟩

def empty (i : Nat) (F : Obj X) :=
  node i F (void i) (trivialize i (i+1) F) (trivialize i (i+1) (Name i F))

theorem emptyAt [Deep (i + 1)] [Deep i] (h : Form E F (i+1)) : TermAt E (empty i F) (Name i F) :=
  make h (voidType E i) (trivializeAt i h) (trivializeAt i (names h))

theorem Sense.emptyIndex [Deep (i + 1)] [Deep i] (s : Sense E i j F M D₀) :
    Same E (Ix i F (empty i F)) (void i) i :=
  sizeBeta s.syntaxTy (voidType E i) (trivializeAt i s.syntaxTy) (trivializeAt i s.namesTy)

theorem Sense.emptyHasNone [Deep (i + 1)] [Deep i] [Deep j] (s : Sense E i j F M D₀) (x₀ : TermAt E x (Name i F)) :
    Everywhere E M (Place.no M (member i j F M D₀ x (empty i F))) := by
  intro Y L m w r w₀
  let u := s.pull r
  let t := (emptyAt s.syntaxTy).pull r
  refine u.site.dismiss (u.memberAt (x₀.pull r) t).typed w₀ ?_
  intro Z K n v e v₀ _ h
  let c := r.comp e
  let d := s.pull c
  refine d.byMember (x₀.pull c) (t.pull e) v₀ d.site.stopped h ?_
  intro _ _ _ _ _ e₀ k₀ _ a₀ _ _
  let z := c.comp e₀
  exact impossible (s.site.bottom z k₀) (a₀.conv (s.emptyIndex.pull z))

end VTree

end Annotated.Layered.Mahlo

/-! A true guard admits any given family of names. This represents both all lifted
names from an old domain and any open family of parameters supplied by a new request. -/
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

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {H : Grid X}

structure Lit (E : Base X) (F : Obj X) (M : Room X) (D : Grid X) (t : Obj X) : Prop where
  typed : TermAt E t F
  on : Everywhere E M (Place.right D t)

omit [Recipes] [WithTrees] in
theorem Lit.pull (p : Lit E F M D₀ t) (r : Arrow L E m) :
    Lit L (F ∘ m) (M.to m) (D₀ ∘ m) (t ∘ m) :=
  ⟨p.typed.pull r,Everywhere.pull p.on r⟩

def bright (i : Nat) (M : Room X) : Obj X := simple M.pt i (hold (unit i))

omit [Recipes] [WithTrees] in
theorem alwaysOn [Layered.Fits i] (s : Site E i M) : Lit E (family i M.pt) M (words i M) (bright i M) := by
  let h := constant s.points (one E i)
  refine ⟨h,?_⟩
  intro Y L m v r v₀
  let u := s.pull r
  have z₀ : Place.Fits L (M.to m) i (fun q w => fibre (M.pt (m q)) i (bright i M (m q)) w) := by
    intro Z K n w e t₀
    exact mapType (s.points.wk (r.comp e)) (h.pull (r.comp e)) t₀
  refine u.dismiss (u.fitsNo z₀) v₀ ?_
  intro Z K n w e t₀ _ k
  let b := s.points.wk (r.comp e)
  let a := (Script.sole K i).conv (constBeta b t₀ (one K i)).rev
  exact (u.pull e).against (z₀.pull e) t₀ k ⟨_,a⟩

def plainFamily (i : Nat) (F t I g : Obj X) :=
  node i F I (funOf I F (next t)) g

theorem Sense.entire [Layered.Fits j] [Deep i] (s : Sense E i j F M D₀) (p : Lit E F M D₀ t)
    (h : Form E I i) (u : TermAt E g (line I (Name i F))) :
    Shows E i j F M D₀ I (unrestricted j) g (plainFamily i F t I g) := by
  let b := funLam h s.syntaxTy (p.typed.pull h.drop)
  refine (s.showNode h b u).alternative (allInput M j h) ?_
  intro Y L m w a r w₀ a₀
  refine ⟨fun _ => yesAt _ _ _,fun _ => ?_⟩
  let e := s.syntaxTy.wk r
  let k := h.wk r
  let z := Script.beta k (e.wk k.drop) (p.typed.pull (r.comp k.drop)) a₀
  let b₀ := use k e (b.pull r) a₀
  exact (p.on r w₀).byEq ((s.pull r).guardEq (p.typed.pull r) b₀ z.rev w₀)

theorem Sense.atAll [Deep i] [Deep j] (s : Sense E i j F M D₀) (p : Lit E F M D₀ t)
    (h : Form E I i) (u : TermAt E g (line I (Name i F)))
    (w₀ : Here E M w) (a₀ : TermAt E a I) :
    Has E (member i j F M D₀ (call I (Name i F) g a) (plainFamily i F t I g)) w :=
  (s.entire p h u).put s w₀ a₀ (yesAt E j w)

theorem Sense.each [Deep i] [Deep j] (s : Sense E i j F M D₀) (p : Lit E F M D₀ t)
    (h : Form E I i) (u : TermAt E g (line I (Name i F)))
    (w₀ : Here E M w) (a₀ : TermAt E a I)
    (x₀ : TermAt E x (Name i F)) (r₀ : EqAt E (call I (Name i F) g a) x (Name i F)) :
    Has E (member i j F M D₀ x (plainFamily i F t I g)) w := by
  let d := s.entire p h u
  exact d.enter s x₀ w₀ a₀ (yesAt E j w) (s.conform x₀ (d.actual s a₀) w₀ r₀.rev)

end VTree

end Annotated.Layered.Mahlo

/-! KP pairing asks only that both arguments belong to the result. Branch over a
lifted Boolean and compute the two judgemental equations for open terms in the same
context. -/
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

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

def chooseName (i : Nat) (F x y : Obj X) : Obj X := fun q =>
  fn Write.bool (Name i F q) (choose (i+1) (fn Write.bool (U (i+1)) fun _ => Name i F q) (x q) (y q))

def pairNames (i : Nat) (F t x y : Obj X) :=
  plainFamily i F t (pad 0 i (hold Write.bool)) (spread 0 i (hold Write.bool) (Name i F) (chooseName i F x y))

namespace Sense
variable (s : Sense E i j F M D₀)
include s
theorem chooseCase [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (a₀ : TermAt E a (hold Write.bool)) :
    TermAt E (fun q => choose (i+1) (fn Write.bool (U (i+1)) fun _ => Name i F q) (x q) (y q) (a q)) (Name i F) := by
  let b := bit E
  let k := s.namesTy
  let p := constant b k
  let u := x₀.conv (constBeta b (trueBit _) k).rev
  let v := y₀.conv (constBeta b (falseBit _) k).rev
  exact (byBit p u v a₀).conv (constBeta b a₀ k)

theorem choicesAt [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    TermAt E (chooseName i F x y) (line (hold Write.bool) (Name i F)) := by
  let b := bit E
  exact funLam b s.namesTy ((s.pull b.drop).chooseCase (x₀.pull b.drop) (y₀.pull b.drop) b.var)

theorem chooseNameBeta [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (r : Bool) :
    EqAt E (call (hold Write.bool) (Name i F) (chooseName i F x y) (Place.side r)) (if r then x else y) (Name i F) := by
  let b := bit E
  let k := s.namesTy
  let p := constant b k
  let u := x₀.conv (constBeta b (trueBit _) k).rev
  let v := y₀.conv (constBeta b (falseBit _) k).rev
  let q := ((s.pull b.drop).chooseCase (x₀.pull b.drop) (y₀.pull b.drop) b.var)
  refine (Script.beta b (k.wk b.drop) q (sideAt E r)).thenEq ?_
  exact (bitBeta p u v r).conv (constBeta b (sideAt E r) k)

theorem pairedAt [Layered.Fits j] [Deep i] (p : Lit E F M D₀ t)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    TermAt E (pairNames i F t x y) (Name i F) :=
  (s.entire p ((timesForm (bit E) (one E i)).level (Nat.zero_max _))
    (spreadAt (bit E) s.namesTy (s.choicesAt x₀ y₀))).code

theorem pairedSide [Deep j] [Deep i] (p : Lit E F M D₀ t)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (r : Bool) :
    Has E (member i j F M D₀ (if r then x else y) (pairNames i F t x y)) w := by
  let b := bit E
  let k := s.namesTy
  let c := s.choicesAt x₀ y₀
  let a := sideAt E r
  let u := Registry.plus (j := i) b a
  let e := spreadBeta b k c u
  let d := arrowEq b k c.same (project b (one E i) u) (retract b a)
  have z : TermAt E (if r then x else y) (Name i F) := by
    cases r
    · exact y₀
    · exact x₀
  exact s.each p ((timesForm b (one E i)).level (Nat.zero_max _))
    (spreadAt b k c) w₀ u z ((e.thenEq d).thenEq (s.chooseNameBeta x₀ y₀ r))

theorem pairing [Deep j] [Deep i] (p : Lit E F M D₀ t)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (member i j F M D₀ x (pairNames i F t x y)) w ∧
      Has E (member i j F M D₀ y (pairNames i F t x y)) w :=
  ⟨s.pairedSide p x₀ y₀ w₀ true,s.pairedSide p x₀ y₀ w₀ false⟩

end Sense
end VTree

end Annotated.Layered.Mahlo

/-! Index a family of small types by a small type. Package the two arguments in a Σ
and use the explicit substitution rules to compute a binary body on a pair of open
terms. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

namespace ObjectTrees
variable {T : Obj X} {d : Family X} {V : Obj ((X × Word) × Word)}

def unpacked (i : Nat) (A : Obj X) (d : Family X) : X × Word → (X × Word) × Word :=
  fun q => ((q.1,fst i A d (hold q.2) q.1),snd i A d (hold q.2) q.1)
def flatten (i : Nat) (T B A : Obj X) (d : Family X) (V : Obj ((X × Word) × Word)) :=
  funOf T B (V ∘ unpacked i A d)
def insertTwo (V : Obj ((X × Word) × Word)) (a b : Obj X) : Obj X :=
  fun q => V ((q,a q),b q)

namespace Pairing
variable (p : Pairing E i T A d)
include p

omit [Recipes] [WithTrees] in
theorem unpacking [Layered.Fits i] : Arrow p.total.bind p.tail.bind (unpacked i A d) := by
  let q := p.pull p.total.drop
  let v := p.total.var
  exact along (along p.total.drop p.first (q.left v)) p.tail (q.right v)

omit [Recipes] [WithTrees] in
theorem flatAt [Layered.Fits i] (k : Form E B j) (v₀ : TermAt p.tail.bind V (again B)) :
    TermAt E (flatten i T B A d V) (line T B) :=
  funLam p.total k (v₀.pull p.unpacking)

omit [Recipes] [WithTrees] in
theorem flatBeta [Layered.Fits i] (k : Form E B j) (v₀ : TermAt p.tail.bind V (again B))
    (a₀ : TermAt E a A) (b₀ : TermAt E b (fill d a)) :
    EqAt E (call T B (flatten i T B A d V) (link i A d a b)) (insertTwo V a b) B := by
  let z := p.join a₀ b₀
  let c := (reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more p.first a₀ (p.left z) (p.beta₁ a₀ b₀).rev
  let e := c.more p.tail b₀ (p.right z) (p.beta₂ a₀ b₀).rev
  let u := Script.beta p.total (k.wk p.total.drop) (v₀.pull p.unpacking) z
  exact u.thenEq (e.onValue (k.wk (p.first.drop.comp p.tail.drop)) v₀).rev

end Pairing
end ObjectTrees

end Annotated.Layered.Mahlo

/-! A name bounding the union may have additional children. The inclusion required by
KP follows by indexing branches with a small Σ and using a constantly true guard. -/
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

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

def nested (i : Nat) (F x : Obj X) : Family X :=
  Ix i (next F) (below i (next F) (next x) Prod.snd)
def twoLevels (i : Nat) (F x : Obj X) := sumOf i (Ix i F x) (funOf (Ix i F x) (hold (U i)) (nested i F x))
def grand (i : Nat) (F x : Obj X) : Obj ((X × Word) × Word) :=
  call (next (nested i F x)) (again (Name i F)) (next (child i (next F) (below i (next F) (next x) Prod.snd))) Prod.snd
def collectTwo (i : Nat) (F x : Obj X) :=
  ObjectTrees.flatten i (twoLevels i F x) (Name i F) (Ix i F x) (nested i F x) (grand i F x)
def unionName (i : Nat) (F t x : Obj X) :=
  plainFamily i F t (twoLevels i F x) (collectTwo i F x)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem pairOfIndices [Deep i] (x₀ : TermAt E x (Name i F)) :
    ObjectTrees.Pairing E i (twoLevels i F x) (Ix i F x) (nested i F x) := by
  let u := size s.syntaxTy x₀
  let v := s.pull u.drop
  let c := size v.syntaxTy (v.sub (x₀.pull u.drop) u.var)
  let k := (sumForm u (chooseType u c)).level (Nat.max_self _)
  exact ⟨k,u,c,k.same⟩

theorem grandAt [Deep i] (x₀ : TermAt E x (Name i F)) :
    TermAt (s.pairOfIndices x₀).tail.bind (grand i F x) (again (Name i F)) := by
  let p := s.pairOfIndices x₀
  let u := s.pull p.first.drop
  let c := u.sub (x₀.pull p.first.drop) p.first.var
  let h := children u.syntaxTy c
  let z := use (p.tail.wk p.tail.drop) (u.namesTy.wk p.tail.drop) (h.pull p.tail.drop) p.tail.var
  exact z

theorem collectAt [Deep i] (x₀ : TermAt E x (Name i F)) :
    TermAt E (collectTwo i F x) (line (twoLevels i F x) (Name i F)) :=
  (s.pairOfIndices x₀).flatAt s.namesTy (s.grandAt x₀)

theorem unionAt [Layered.Fits j] [Deep i] (p : Lit E F M D₀ t) (x₀ : TermAt E x (Name i F)) :
    TermAt E (unionName i F t x) (Name i F) :=
  (s.entire p (s.pairOfIndices x₀).total (s.collectAt x₀)).code

theorem collected [Deep j] [Deep i] (p : Lit E F M D₀ t) (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a (Ix i F x)) (b₀ : TermAt E b (Ix i F (below i F x a))) :
    Has E (member i j F M D₀ (below i F (below i F x a) b) (unionName i F t x)) w := by
  let u := s.pairOfIndices x₀
  exact s.each p u.total (s.collectAt x₀) w₀ (u.join a₀ b₀) (s.sub (s.sub x₀ a₀) b₀)
    (u.flatBeta s.namesTy (s.grandAt x₀) a₀ b₀)

end Sense
end VTree

end Annotated.Layered.Mahlo

/-! Construct the union bound in the order of the two membership tests. The first
equality rewrites the name containing the second member, and the second equality
rewrites the child obtained there. -/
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

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {R₀ : Place.Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

omit [Book] [WithTrees] s in
theorem unionPull (i : Nat) (F t x : Obj X) (m : Y → X) :
    unionName i F t x ∘ m = unionName i (F ∘ m) (t ∘ m) (x ∘ m) := rfl

theorem unionBound [Deep i] [Deep j] (p : Lit E F M D₀ t) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (member i j F M D₀ y x) w) (k : Has E (member i j F M D₀ z y) w) :
    Has E (member i j F M D₀ z (unionName i F t x)) w := by
  let c := s.unionAt p x₀
  let q := s.memberAt z₀ c
  refine s.byMember y₀ x₀ w₀ q h ?_
  intro Y L m v a r v₀ e a₀ _ j₀
  let u := s.pull r
  let d := u.sub (x₀.pull r) a₀
  let k' := (s.memberAt z₀ y₀).move r (w₀.pull r) v₀ e (k.pull r)
  let k'' := u.changeSet (z₀.pull r) (y₀.pull r) d v₀ j₀ k'
  refine u.byMember (z₀.pull r) d v₀ (q.pull r) k'' ?_
  intro Z K n b t' l b₀ _ t₀ _ g₀
  let r' := r.comp l
  let u' := s.pull r'
  let d' := d.pull l
  rw [memberPull,memberPull,unionPull,unionPull]
  let m₀ := u'.sub d' t₀
  let z' := z₀.pull r'
  let m' := u'.sym z' m₀ b₀ g₀
  let l' := u'.collected (p.pull r') (x₀.pull r') b₀ (a₀.pull l) t₀
  exact u'.changeMember m₀ z'
    (u'.unionAt (p.pull r') (x₀.pull r')) b₀ m' l'

end Sense
end VTree

end Annotated.Layered.Mahlo

end

/-! A nullary guarded name requires no universe above its own ambient type.
The empty branch is discharged by the common bottom interface. -/
namespace Annotated.Layered.Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] {X : Type} {E : Base X} {i j : Nat} {F : Obj X}
  {M : Room X} {D : Grid X}

def clear (i : Nat) (F : Obj X) :=
  funOf (void i) F (fun q => BottomRoom.blast (i+1) (F q.1) (toBase i Prod.snd q))

theorem clearAt [BottomRoom] [Deep i] (h : Form E F (i+1)) :
    TermAt E (clear i F) (line (void i) F) := by
  let k := voidType E i
  exact funLam k h (BottomRoom.blastAt (h.wk k.drop) (toBaseAt k.var))

variable [Recipes] [WithTrees]
def vacant (i : Nat) (F : Obj X) :=
  node i F (void i) (clear i F) (clear i (Name i F))

theorem vacantAt [BottomRoom] [Deep i] (h : Form E F (i+1)) :
    TermAt E (vacant i F) (Name i F) :=
  make h (voidType E i) (clearAt h) (clearAt (names h))

theorem vacantIndex [BottomRoom] [Deep i] (s : Sense E i j F M D) :
    Same E (Ix i F (vacant i F)) (void i) i :=
  sizeBeta s.syntaxTy (voidType E i) (clearAt s.syntaxTy) (clearAt s.namesTy)

end Annotated.Layered.Mahlo.VTree.Guard
