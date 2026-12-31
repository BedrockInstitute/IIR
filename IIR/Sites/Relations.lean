module

public import IIR.Sites.Extension

@[expose] public section

set_option autoImplicit false

section
/-! On a small space, use object-level Π for stable implication and relative
existence. Eliminating the witness requires only stability of the goal. The width of
the quantifier and the universe of the goal may be chosen independently. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

theorem Fixed.flip (p : Fixed E R₀ i P) (s : Site E i R₀) :
    Fixed E R₀ i (no R₀ P) := by
  simpa only [Nat.max_self] using s.negative p.typed p.move

theorem Fixed.crash (p : Fixed E R₀ j P) (s : Site E i R₀) (w₀ : Here E R₀ w)
    (h : Halt E R₀ w) : Has E P w :=
  p.extract w₀ (s.dismiss (s.fitsNo p.typed) w₀
    fun r v₀ a₀ _ => s.pass r (w₀.pull r) v₀ a₀ (h.pull r))

theorem Site.arrow [Layered.Fits i] (s : Site E i R₀) (p : Fixed E R₀ i P) (q : Fixed E R₀ i Q) :
    Fixed E R₀ i (arrowTo i R₀ P Q) :=
  (s.meetAt p (q.flip s)).flip s

theorem Site.produce [Layered.Fits i] (s : Site E i R₀) (p : Fixed E R₀ i P)
    (q : Fixed E R₀ i Q) (w₀ : Here E R₀ w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v →
      Has L (P ∘ m) v → Has L (Q ∘ m) v) :
    Has E (arrowTo i R₀ P Q) w := by
  let a₀ := q.flip s
  refine s.dismiss (s.meetAt p a₀).typed w₀ ?_
  intro Y L m v r v₀ e k₀
  obtain ⟨u,b₀⟩ := (paired (p.pull r) (a₀.pull r) v₀).mp k₀
  exact (s.pull r).against (q.typed.pull r) v₀ b₀ (h r v₀ e u)

theorem Site.arrive [Layered.Fits i] (s : Site E i R₀) (p : Fixed E R₀ i P)
    (q : Fixed E R₀ i Q) (w₀ : Here E R₀ w)
    (h : Has E (arrowTo i R₀ P Q) w) (u₀ : Has E P w) : Has E Q w := by
  let a₀ := q.flip s
  refine q.extract w₀ (s.dismiss (s.fitsNo q.typed) w₀ ?_)
  intro Y L m v r v₀ e k₀
  exact (s.pull r).refute ((s.meetAt p a₀).typed.pull r) (w₀.pull r) (h.pull r) v₀ e
    ((paired (p.pull r) (a₀.pull r) v₀).mpr ⟨p.move r (w₀.pull r) v₀ e (u₀.pull r),k₀⟩)

theorem Fixed.levelAt (p : Fixed E R₀ i P) (e₀ : i = j) : Fixed E R₀ j P :=
  e₀ ▸ p

namespace Batch
variable (p : Batch E R₀ l j A G) (s : Site E i R₀)
include p s

theorem anyRow : Fixed E R₀ (max i (max l j)) (someAt R₀ A G) := by
  let f₀ := (p.stops s).valid s
  exact (show Fixed E R₀ (max i (max l (max i j))) _ from s.negative f₀.typed f₀.move) |>.levelAt
    (by omega)

theorem witness (w₀ : Here E R₀ w) (a₀ : TermAt E a A) (h : Has E (right G a) w) :
    Has E (someAt R₀ A G) w := by
  let z := p.stops s
  refine s.dismiss z.fits w₀ ?_
  intro Y L m v r v₀ e k₀
  let p₀ := p.part a₀
  exact (s.pull r).against (p₀.typed.pull r) v₀
    ((z.pull r).apply v₀ k₀ (a₀.pull r)) (p₀.move r (w₀.pull r) v₀ e (h.pull r))

theorem handle (w₀ : Here E R₀ w) (h : Has E (someAt R₀ A G) w)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v → TermAt L a (A ∘ m) →
      Has L (right (G ∘ m) a) v → Halt L (R₀.to m) v) :
    Halt E R₀ w := by
  let z := p.stops s
  refine s.against z.fits w₀ h (z.bring w₀ ?_)
  intro Y L m a r a₀
  refine (s.pull r).dismiss (p.item r a₀).typed (w₀.pull r) ?_
  intro Z K n v v₁ v₀ e k₀
  exact f₀ (r.comp v₁) v₀ e (a₀.pull v₁) k₀

theorem obtainSome (q : Fixed E R₀ d Q) (w₀ : Here E R₀ w)
    (h : Has E (someAt R₀ A G) w)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v → TermAt L a (A ∘ m) →
      Has L (right (G ∘ m) a) v → Has L (Q ∘ m) v) :
    Has E Q w := by
  refine q.extract w₀ (s.dismiss (s.fitsNo q.typed) w₀ ?_)
  intro Y L m v r v₀ e n₀
  refine (p.pull r).handle (s.pull r) v₀ ((p.anyRow s).move r (w₀.pull r) v₀ e (h.pull r)) ?_
  intro Z K n t a c₀ t₀ v₁ a₀ k₀
  let b₀ := r.comp c₀
  exact (s.pull b₀).refute (q.typed.pull b₀) (v₀.pull c₀) (n₀.pull c₀) t₀ v₁
    (f₀ b₀ t₀ (s.chain b₀ (w₀.pull b₀) (v₀.pull c₀) t₀ (e.pull c₀) v₁) a₀ k₀)

end Batch

end Place

end Annotated.Layered.Mahlo

/-! Attach a varying guard to each row on either side. The relation matrix takes two
indices and a position. Both directions of matching use the same relation, without
assuming symmetry. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

abbrev Matrix (X : Type) := X → Word → Word → Word → Word
variable {I J : Obj X} {G' H H' : Grid X} {C : Matrix X}

def slice (C : Matrix X) (a : Obj X) : Grid X := fun q => C q (a q)
def turn (C : Matrix X) : Matrix X := fun q t u => C q u t
def guardPair (j : Nat) (G H : Grid X) : Grid X :=
  fun q a => both j (fun x => G x a) (fun x => H x a) q
def requireMatch (j : Nat) (M : Room X) (J : Obj X) (G H : Grid X) (C : Matrix X) : Grid X :=
  fun q a => arrowTo j M (fun x => G x a)
    (someAt M J (guardPair j H (slice C (hold a)))) q

def coversEach (j : Nat) (M : Room X) (I J : Obj X) (G H : Grid X) (C : Matrix X) : Row X :=
  gather I (requireMatch j M J G H C)

def compareAt (j : Nat) (M : Room X) (I J : Obj X) (G H : Grid X) (C : Matrix X) : Row X :=
  both j (coversEach j M I J G H C) (coversEach j M J I H G (turn C))

structure Table (E : Base X) (M : Room X) (i j : Nat)
    (I J : Obj X) (G H : Grid X) (C : Matrix X) : Prop where
  site : Site E j M
  width : i ≤ j
  left : Batch E M i j I G
  rightSide : Batch E M i j J H
  entry : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y},
    Arrow L E m → TermAt L a (I ∘ m) → TermAt L b (J ∘ m) →
    Fixed L (M.to m) j (right (slice (C ∘ m) a) b)

theorem Batch.guarded [Layered.Fits j] (p : Batch E R₀ i j I G) (s : Site E j R₀) (q : Batch E R₀ i j I H) :
    Batch E R₀ i j I (guardPair j G H) :=
  ⟨p.size,fun r a₀ => (s.pull r).meetAt (p.item r a₀) (q.item r a₀)⟩

namespace Table
variable (p : Table E R₀ i j I J G H C)
include p

theorem pull (r : Arrow L E m) :
    Table L (R₀.to m) i j (I ∘ m) (J ∘ m) (G ∘ m) (H ∘ m) (C ∘ m) :=
  ⟨p.site.pull r,p.width,p.left.pull r,p.rightSide.pull r,fun e₀ => p.entry (r.comp e₀)⟩

theorem switch : Table E R₀ i j J I H G (turn C) :=
  ⟨p.site,p.width,p.rightSide,p.left,fun r b₀ a₀ => p.entry r a₀ b₀⟩

theorem row (a₀ : TermAt E a I) : Batch E R₀ i j J (slice C a) :=
  ⟨p.rightSide.size,fun r => p.entry r (a₀.pull r)⟩

theorem matchRow [Layered.Fits j] (a₀ : TermAt E a I) :
    Batch E R₀ i j J (guardPair j H (slice C a)) :=
  p.rightSide.guarded p.site (p.row a₀)

theorem any [Layered.Fits j] (a₀ : TermAt E a I) :
    Fixed E R₀ j (someAt R₀ J (guardPair j H (slice C a))) :=
  ((p.matchRow a₀).anyRow p.site).levelAt (by have := p.width; omega)

theorem rows [Layered.Fits j] :
    Batch E R₀ i j I (requireMatch j R₀ J G H C) :=
  ⟨p.left.size,fun r a₀ => (p.site.pull r).arrow (p.left.item r a₀) ((p.pull r).any a₀)⟩

theorem cover [Layered.Fits j] : Fixed E R₀ j (coversEach j R₀ I J G H C) :=
  (p.rows.valid p.site).levelAt (Nat.max_eq_right p.width)

theorem valid [Layered.Fits j] : Fixed E R₀ j (compareAt j R₀ I J G H C) :=
  p.site.meetAt p.cover p.switch.cover

theorem chooseAt [Layered.Fits j] (w₀ : Here E R₀ w) (a₀ : TermAt E a I) (b₀ : TermAt E b J)
    (gate : Has E (right H b) w)
    (link : Has E (right (slice C a) b) w) :
    Has E (someAt R₀ J (guardPair j H (slice C a))) w :=
  (p.matchRow a₀).witness p.site w₀ b₀
    ((paired (p.rightSide.part b₀) ((p.row a₀).part b₀) w₀).mpr ⟨gate,link⟩)

theorem read [Layered.Fits j] (w₀ : Here E R₀ w) (r : Has E (coversEach j R₀ I J G H C) w)
    (a₀ : TermAt E a I) (g₀ : Has E (right G a) w) :
    Has E (someAt R₀ J (guardPair j H (slice C a))) w :=
  p.site.arrive (p.left.part a₀) (p.any a₀) w₀ (p.rows.apply w₀ r a₀) g₀

theorem proceed [Layered.Fits j] (q : Fixed E R₀ d Q) (w₀ : Here E R₀ w)
    (r : Has E (coversEach j R₀ I J G H C) w)
    (a₀ : TermAt E a I) (g₀ : Has E (right G a) w)
    (k₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v → TermAt L b (J ∘ m) →
      Has L (right (H ∘ m) b) v → Has L (right (slice (C ∘ m) (a ∘ m)) b) v →
      Has L (Q ∘ m) v) :
    Has E Q w := by
  refine (p.matchRow a₀).obtainSome p.site q w₀ (p.read w₀ r a₀ g₀) ?_
  intro Y L m v b f₀ v₀ z b₀ h
  let e₀ := (paired (p.rightSide.item f₀ b₀) (p.entry f₀ (a₀.pull f₀) b₀) v₀).mp h
  exact k₀ f₀ v₀ z b₀ e₀.1 e₀.2

theorem write [Layered.Fits j] (w₀ : Here E R₀ w)
    (k₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v → TermAt L a (I ∘ m) →
      Has L (right (G ∘ m) a) v →
      Has L (someAt (R₀.to m) (J ∘ m) (guardPair j (H ∘ m) (slice (C ∘ m) a))) v) :
    Has E (coversEach j R₀ I J G H C) w := by
  refine p.rows.bring w₀ ?_
  intro Y L m a r a₀
  refine (p.site.pull r).produce (p.left.item r a₀) ((p.pull r).any a₀) (w₀.pull r) ?_
  intro Z K n u e u₀ c₀ h
  exact k₀ (r.comp e) u₀ c₀ (a₀.pull e) h

theorem bothWays [Layered.Fits j] (w₀ : Here E R₀ w) :
    Has E (compareAt j R₀ I J G H C) w ↔
      Has E (coversEach j R₀ I J G H C) w ∧
      Has E (coversEach j R₀ J I H G (turn C)) w :=
  paired p.cover p.switch.cover w₀
end Table
end Place

end Annotated.Layered.Mahlo

end

namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

section
/-! For variable guards on names use only their stable values at each position.
Formation and substitution use open IIR judgements. The right name may be supplied
later in a larger context. -/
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

structure Sense (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Prop where
  syntaxTy : Form E F (i+1)
  site : Site E j M
  width : i ≤ j
  light : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
    TermAt L f (F ∘ m) → Fixed L (M.to m) j (Place.right (D ∘ m) f)

def hi (D : Grid X) (I F f : Obj X) : Grid X :=
  fun q a => D q (val (I q) (F q) (f q) a)
def lantern (i : Nat) (F : Obj X) (D : Grid X) (x : Obj X) : Grid X :=
  hi D (Ix i F x) F (gate i F x)
def below (i : Nat) (F x a : Obj X) := call (Ix i F x) (Name i F) (child i F x) a
def output (i j : Nat) (F : Obj X) (M : Room X) := line (Name i F) (family j M.pt)
def readPair (i j : Nat) (F : Obj X) (M : Room X) (o y : Obj X) := closedAt M (testAt j M (Name i F) o y)
def compareTo (i j : Nat) (F : Obj X) (M : Room X) (I t y : Obj X) : Matrix X :=
  fun q a b => readPair i j F M (call I (output i j F M) t (hold a)) (below i F y (hold b)) q
def clause (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (I f t y : Obj X) : Place.Row X :=
  compareAt j M I (Ix i F y) (hi D I F f) (lantern i F D y) (compareTo i j F M I t y)
def instructions (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (I f t : Obj X) : Grid X :=
  fun q y => clause i j F M D I f t (hold y) q

namespace Sense
variable (s : Sense E i j F M D₀)
include s

omit [Recipes] [WithTrees] in
theorem pull (r : Arrow L E m) :
    Sense L i j (F ∘ m) (M.to m) (D₀ ∘ m) :=
  ⟨s.syntaxTy.wk r,s.site.pull r,s.width,fun e₀ => s.light (r.comp e₀)⟩

theorem namesTy [Deep i] : Form E (Name i F) (i+1) := names s.syntaxTy
theorem outTy [Deep i] [Layered.Fits j] : Form E (output i j F M) (j+1) :=
  (funSpace s.namesTy (famTy s.site.points)).level (by have := s.width; omega)

theorem sub [Deep i] (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    TermAt E (below i F x a) (Name i F) :=
  use (size s.syntaxTy x₀) s.namesTy (children s.syntaxTy x₀) a₀

omit [Recipes] [WithTrees] in
theorem guards (k : Form E I i) (p : TermAt E f (line I F)) :
    Batch E M i j I (hi D₀ I F f) :=
  ⟨k,fun r a₀ => s.light r (use (k.wk r) (s.syntaxTy.wk r) (p.pull r) a₀)⟩

theorem lights [Deep i] (x₀ : TermAt E x (Name i F)) :
    Batch E M i j (Ix i F x) (lantern i F D₀ x) :=
  s.guards (size s.syntaxTy x₀) (gates s.syntaxTy x₀)

theorem readTest [Deep i] [Layered.Fits j] (h : TermAt E o (output i j F M)) (y₀ : TermAt E y (Name i F)) :
    Place.Fits E M j (testAt j M (Name i F) o y) := by
  intro Y L m w r w₀
  exact mapType (s.site.points.wk r)
    ((use s.namesTy (famTy s.site.points) h y₀).pull r) w₀

theorem read [Layered.Fits j] [Deep i] (h : TermAt E o (output i j F M)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (readPair i j F M o y) :=
  (s.site.stable (s.readTest h y₀)).levelAt (Nat.max_self _)

theorem pairedUp [Deep i] [Layered.Fits j] (k : Form E I i) (p : TermAt E f (line I F))
    (r₀ : TermAt E t (line I (output i j F M))) (y₀ : TermAt E y (Name i F)) :
    Table E M i j I (Ix i F y) (hi D₀ I F f) (lantern i F D₀ y) (compareTo i j F M I t y) :=
  ⟨s.site,s.width,s.guards k p,s.lights y₀,fun r a₀ b₀ =>
    (s.pull r).read (use (k.wk r) (s.outTy.wk r) (r₀.pull r) a₀)
      ((s.pull r).sub (y₀.pull r) b₀)⟩

theorem draft [Deep i] [Layered.Fits j] (k : Form E I i) (p : TermAt E f (line I F))
    (r₀ : TermAt E t (line I (output i j F M))) :
    Batch E M (i+1) j (Name i F) (instructions i j F M D₀ I f t) :=
  ⟨s.namesTy,fun r y₀ =>
    ((s.pull r).pairedUp (k.wk r) (p.pull r) (r₀.pull r) y₀).valid⟩

end Sense

end VTree

end

section
/-! One W-elimination on the left tree computes equality with every open right tree.
The family returned by recursion lies at level j+1, while each truth value lies at
level j. -/
variable [Book] [Recipes] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}
variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}

namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry

omit [Recipes] in
theorem rowBody [Layered.Fits j] (s : Site E j R₀) (p : Batch E R₀ i j A G) :
    TermAt p.size.bind (innerCode j R₀ G) (family j R₀.pt ∘ Prod.fst) := by
  let v₀ := s.pull p.size.drop
  exact chooseType v₀.points (inside v₀ (p.item p.size.drop p.size.var).typed)

omit [Recipes] in
theorem byIndex [Layered.Fits j] (s : Site E j R₀) (p : Batch E R₀ i j A G) :
    TermAt E (quoted j R₀ A G) (line A (family j R₀.pt)) :=
  funLam p.size (famTy s.points) (rowBody s p)

omit [Recipes] in
theorem byIndexBeta [Layered.Fits j] (s : Site E j R₀) (p : Batch E R₀ i j A G)
    (a₀ : TermAt E a A) (v₀ : Here E R₀ w) :
    Same E (atW (testAt j R₀ A (quoted j R₀ A G) a) w) (atW (right G a) w) j := by
  let b' := Script.beta p.size ((famTy s.points).wk p.size.drop) (rowBody s p) a₀
  exact (arrowEq s.points (univ E j) b' v₀ v₀.same).thenEq
    (letType s.points (inside s (p.part a₀).typed) v₀)

end Registry
end Place

open Place.Registry (pad up forget retract testAt quoted column innerCode inside)
open Place
namespace VTree
variable {I F g o w : Obj X} {M : Room X} {D₀ : Grid X}

variable [WithTrees]

def simStep (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : ObjectTrees.Handler X :=
  fun q a _ t => quoted j M (Name i F) (instructions i j F M D (classOf i F (hold a))
    (guardAt i F (hold a)) (restrict i (i+1) (classOf i F (hold a)) (output i j F M) (hold t))) q

def compute (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) :=
  Canopy.iterate (i+1) (j+1) (label i F) (span i F) (output i j F M) (simStep i j F M D)
abbrev GridAt := Word → Word → Word
def focus (p : Word) (a : GridAt) (z : Word → Word) : Room Unit :=
  ⟨hold p,fun _ => a,fun _ => z⟩

def testPoint (i j : Nat) (F p : Word) (a : GridAt) (z : Word → Word)
    (D : GridAt) (x y : Word) : Word → Word :=
  let M := focus p a z
  let u := hold F
  readPair i j u M (call (Name i u) (output i j u M)
    (compute i j u M (fun _ => D)) (hold x)) (hold y) ()

def similar (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  fun q => testPoint i j (F q) (M.pt q) (M.rel q) (M.stop q) (D q) (x q) (y q)

omit [Book] [WithTrees] in
theorem moveStep (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    simStep i j F M D ∘ m = simStep i j (F ∘ m) (M.to m) (D ∘ m) := rfl

omit [Recipes] [Book] [WithTrees] in
theorem matchLocal {I' J J' : Obj X} {G G' H H' : Grid X} {C C' : Matrix X}
    (M : Room X) (j : Nat) (q : X)
    (h₁ : I q = I' q) (h₂ : J q = J' q) (h₃ : G q = G' q)
    (h₄ : H q = H' q) (h₅ : C q = C' q) :
    compareAt j M I J G H C q = compareAt j M I' J' G' H' C' q := by
  funext w
  simp only [compareAt,both,coversEach,gather,requireMatch,arrowTo,Place.no,someAt,
    denied,guardPair,slice,turn,h₁,h₂,h₃,h₄,h₅,hold]

omit [Recipes] [Book] [WithTrees] in
theorem localQuote (i : Nat) (M : Room X) (A : Obj X) {G G' : Grid X} (q : X)
    (e : G q = G' q) :
    quoted i M A G q = quoted i M A G' q := by
  unfold quoted
  rw [e]

omit [Book] [WithTrees] in
theorem stepShape (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (a b t : Obj X) :
    ObjectTrees.applied (simStep i j F M D) a b t = quoted j M (Name i F)
      (instructions i j F M D (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) (output i j F M) t)) := by
  funext q
  unfold ObjectTrees.applied simStep
  apply localQuote
  funext y
  unfold instructions clause
  apply matchLocal <;> rfl

omit [Book] [WithTrees] in
theorem instructionAt (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (I f t y : Obj X) :
    Place.right (instructions i j F M D I f t) y = clause i j F M D I f t y := by
  funext q
  unfold Place.right instructions clause
  apply matchLocal <;> rfl

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem restrictStep [Layered.Fits j] [Deep i] (a₀ : TermAt E a (label i F))
    (t₀ : TermAt E t (line (see (i+1) (label i F) (span i F) a) (output i j F M))) :
    TermAt E (restrict i (i+1) (classOf i F a) (output i j F M) t) (line (classOf i F a) (output i j F M)) := by
  let h := s.syntaxTy
  exact restrictAt (arity h a₀) s.outTy (t₀.conv
    (funEq ((spine h).field a₀) (spanBeta h a₀) s.outTy.same))

theorem step [Layered.Fits j] [Deep i] :
    Canopy.Step E (i+1) (label i F) (span i F) (output i j F M) (simStep i j F M D₀) := by
  intro Y L m a b t r a₀ _ t₀
  let v₀ := s.pull r
  let h := v₀.syntaxTy
  rw [moveStep,stepShape]
  exact Registry.byIndex v₀.site
    (v₀.draft (arity h a₀) (gateAt h a₀) (v₀.restrictStep a₀ t₀))

theorem computeAt [Deep j] [Deep i] :
    TermAt E (compute i j F M D₀) (line (Name i F) (output i j F M)) :=
  (spine s.syntaxTy).iterates s.outTy s.step

theorem eval [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) :
    TermAt E (call (Name i F) (output i j F M) (compute i j F M D₀) x) (output i j F M) :=
  use s.namesTy s.outTy s.computeAt x₀

theorem similarAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (similar i j F M D₀ x y) :=
  s.read (s.eval x₀) y₀

theorem computeBeta [Deep j] [Deep i] (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Canopy.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (call (Name i F) (output i j F M) (compute i j F M D₀) (raw i F a b))
      (quoted j M (Name i F) (instructions i j F M D₀ (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) (output i j F M) (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F) (output i j F M) (compute i j F M D₀) b))))
      (output i j F M) := by
  rw [← stepShape i j F M D₀ a b (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F) (output i j F M) (compute i j F M D₀) b)]
  exact (spine s.syntaxTy).iteratesBeta s.outTy s.step a₀ b₀

theorem evalBeta [Deep j] [Deep i] (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Canopy.branch (i+1) (label i F) (span i F) a))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Same E (atW (testAt j M (Name i F) (call (Name i F) (output i j F M) (compute i j F M D₀) (raw i F a b)) y) w)
      (atW (clause i j F M D₀ (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) (output i j F M) (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F) (output i j F M) (compute i j F M D₀) b)) y) w) j := by
  let h := s.syntaxTy
  let u₀ := compose ((spine h).field a₀) s.namesTy s.outTy s.computeAt b₀
  let p := s.draft (arity h a₀) (gateAt h a₀) (s.restrictStep a₀ u₀)
  let e₀ := arrowEq s.namesTy (famTy s.site.points) (s.computeBeta a₀ b₀) y₀ y₀.same
  rw [← instructionAt]
  exact (arrowEq s.site.points (univ E j) e₀ w₀ w₀.same).thenEq
    (Registry.byIndexBeta s.site p y₀ w₀)

end Sense
end VTree

end

end Annotated.Layered.Mahlo
