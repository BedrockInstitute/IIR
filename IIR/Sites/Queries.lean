module

public import IIR.Sites.Sets

@[expose] public section

set_option autoImplicit false

section
/-! Lists use small indices in the object language. Combine a family of lists indexed
by a small type. Under every extension of context, each original term has a
judgementally equal entry on the combined list. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

def item (i : Nat) (A p x : Obj X) := call (classOf i A p) A (guardAt i A p) x
abbrev Ready (E : Base X) (i : Nat) (A p : Obj X) := TermAt E p (label i A)

theorem itemAt [Deep i] (h : Form E A (i+1)) (u₀ : Ready E i A p)
    (a₀ : TermAt E a (classOf i A p)) : TermAt E (item i A p a) A :=
  use (arity h u₀) h (gateAt h u₀) a₀

def Includes (E : Base X) (i : Nat) (A p q : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a : Obj Y⦄,
  Arrow L E m → TermAt L a (classOf i A p ∘ m) →
  ∃ b, TermAt L b (classOf i A q ∘ m) ∧
    EqAt L (item i (A ∘ m) (p ∘ m) a) (item i (A ∘ m) (q ∘ m) b) (A ∘ m)

theorem Includes.pull (u₀ : Includes E i A p q) (r : Arrow L E m) :
    Includes L i (A ∘ m) (p ∘ m) (q ∘ m) := by
  intro Z K n b e
  exact u₀ (r.comp e)

theorem Includes.chain (u₀ : Includes E i A p q) (v₀ : Includes E i A q c) :
    Includes E i A p c := by
  intro Y L m a r a₀
  obtain ⟨b,b₀,e⟩ := u₀ r a₀
  obtain ⟨d,d₀,h⟩ := v₀ r b₀
  exact ⟨d,d₀,e.thenEq h⟩

theorem Includes.stay [Deep i] (h : Form E A (i+1)) (u₀ : Ready E i A p) :
    Includes E i A p p := by
  intro Y L m a r a₀
  exact ⟨a,a₀,(itemAt (h.wk r) (u₀.pull r) a₀).same⟩

theorem tagged [Deep i] (h : Form E A (i+1)) (k : Form E I i)
    (u₀ : TermAt E f (line I A)) (a₀ : TermAt E a I) :
    EqAt E (item i A (tag i A I f) a) (call I A f a) A :=
  (arrowAlong (tagBeta h k u₀).rev h.same (tagGuard h k u₀).rev a₀.same).rev

variable {d₀ : Family X}
def indices (i : Nat) (A : Obj X) (d₀ : Family X) : Family X :=
  classOf i (next A) d₀
def listed (i : Nat) (A : Obj X) (d₀ : Family X) : Obj ((X × Word) × Word) :=
  item i (again A) (next d₀) Prod.snd
def domain (i : Nat) (A I : Obj X) (d₀ : Family X) :=
  sumOf i I (funOf I (hold (U i)) (indices i A d₀))
def enumerator (i : Nat) (A I : Obj X) (d₀ : Family X) :=
  ObjectTrees.flatten i (domain i A I d₀) A I (indices i A d₀) (listed i A d₀)
def merge (i : Nat) (A I : Obj X) (d₀ : Family X) :=
  tag i A (domain i A I d₀) (enumerator i A I d₀)

variable (h : Form E A (i+1)) (k : Form E I i) (u₀ : Ready k.bind i (next A) d₀)
include h k u₀

theorem shape [Deep i] :
    ObjectTrees.Pairing E i (domain i A I d₀) I (indices i A d₀) := by
  let v₀ := arity (h.wk k.drop) u₀
  let b₀ := (sumForm k (chooseType k v₀)).level (Nat.max_self _)
  exact ⟨b₀,k,v₀,b₀.same⟩

theorem listing [Deep i] :
    TermAt (shape h k u₀).tail.bind (listed i A d₀) (again A) := by
  let t := (shape h k u₀).tail
  exact itemAt (h.wk (k.drop.comp t.drop)) (u₀.pull t.drop) t.var

theorem enumeration [Deep i] : TermAt E (enumerator i A I d₀) (line (domain i A I d₀) A) :=
  (shape h k u₀).flatAt h (listing h k u₀)

theorem merged [Deep i] : Ready E i A (merge i A I d₀) :=
  tagAt h (shape h k u₀).total (enumeration h k u₀)

theorem partOf [Deep i] (r : Arrow L E m) {a : Obj Y} (a₀ : TermAt L a (I ∘ m)) :
    Includes L i (A ∘ m) (fill (relabel d₀ m) a) (merge i A I d₀ ∘ m) := by
  intro Z K n b e b₀
  let t := r.comp e
  let s := (shape h k u₀).pull t
  let a₁ := a₀.pull e
  let c := s.join a₁ b₀
  let f₀ := (enumeration h k u₀).pull t
  let z := along (t.comp s.first.drop) k s.first.var
  let d := (listing h k u₀).pull (along (z.comp s.tail.drop) (shape h k u₀).tail s.tail.var)
  exact ⟨_,c.conv (tagBeta (h.wk t) s.total f₀).rev,
    (s.flatBeta (h.wk t) d a₁ b₀).rev.thenEq (tagged (h.wk t) s.total f₀ c).rev⟩

end Menu
end VTree

end Annotated.Layered.Mahlo

/-! Each large position carries a condition on every candidate, valued at the old
small level. Relative double denial at the old position first makes arbitrary input
rows usable. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

structure Shelf (E : Base X) (i : Nat) (M : Room X) (A : Obj X) : Prop where
  site : Site E i M
  objects : Form E A (i+1)

abbrev Stamp (E : Base X) (i : Nat) (M : Room X) (A Γ : Obj X) :=
  TermAt E Γ (info i M A)

def bits (i : Nat) (A p : Obj X) (G : Grid X) : Grid X :=
  fun r a => G r (val (classOf i A p r) (A r) (guardAt i A p r) a)
def requests (i : Nat) (A p : Obj X) (G : Grid X) :=
  gather (classOf i A p) (bits i A p G)
def ask (i : Nat) (M : Room X) (A Γ p : Obj X) :=
  requests i A p (entries i M A Γ)
def bill (i : Nat) (M : Room X) (A Γ p : Obj X) :=
  Place.no M (ask i M A Γ p)

theorem respect (h : Batch E M l j A G)
    (w₀ : Here E M w) (x₀ : TermAt E x A) (y₀ : TermAt E y A) (z₀ : EqAt E x y A) :
    Same E (cell G x w) (cell G y w) j :=
  sameFill h.size (h.inside w₀) x₀ y₀ z₀

theorem bitsAt [Deep i] (h : Batch E M (i+1) j A G) (p₀ : Ready E i A p) :
    Batch E M i j (classOf i A p) (bits i A p G) :=
  ⟨arity h.size p₀,fun r a₀ => h.item r (itemAt (h.size.wk r) (p₀.pull r) a₀)⟩

theorem Includes.restrict [Deep i] (e : Includes E i A p q)
    (h : Batch E M (i+1) j A G) (p₀ : Ready E i A p) (q₀ : Ready E i A q)
    (w₀ : Here E M w) (d : Has E (requests i A q G) w) :
    Has E (requests i A p G) w := by
  refine (bitsAt h p₀).bring w₀ ?_
  intro Y L m a r a₀
  obtain ⟨b,b₀,c⟩ := e r a₀
  let x₀ := itemAt (h.size.wk r) (p₀.pull r) a₀
  let y₀ := itemAt (h.size.wk r) (q₀.pull r) b₀
  let t := w₀.pull r
  exact (((bitsAt h q₀).pull r).apply t (d.pull r) b₀).byEq
    (respect (h.pull r) t x₀ y₀ c).rev

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem pull (r : Arrow L E m) : Shelf L i (M.to m) (A ∘ m) :=
  ⟨s.site.pull r,s.objects.wk r⟩

theorem terms [Layered.Fits i] : Form E (info i M A) (i+1) :=
  (funSpace s.objects (famTy s.site.points)).level (Nat.max_self _)

theorem current [Layered.Fits i] (g₀ : Stamp E i M A Γ) (a₀ : TermAt E a A) :
    Place.Fits E M i (testAt i M A Γ a) := by
  let v₀ := use s.objects (famTy s.site.points) g₀ a₀
  intro Y L m v r t
  exact mapType (s.site.points.wk r) (v₀.pull r) t

theorem page [Layered.Fits i] (g₀ : Stamp E i M A Γ) : Batch E M (i+1) i A (entries i M A Γ) := by
  refine ⟨s.objects,?_⟩
  intro Y L m a r a₀
  let t := s.pull r
  exact (t.site.stable (t.current (g₀.pull r) a₀)).levelAt (Nat.max_self _)

theorem question [Deep i] (g₀ : Stamp E i M A Γ) (p₀ : Ready E i A p) :
    Fixed E M i (ask i M A Γ p) :=
  ((bitsAt (s.page g₀) p₀).valid s.site).levelAt (Nat.max_self _)

theorem amount [Deep i] (g₀ : Stamp E i M A Γ) (p₀ : Ready E i A p) :
    Fixed E M i (bill i M A Γ p) :=
  (s.question g₀ p₀).flip s.site
end Shelf

end Menu
end VTree

end Annotated.Layered.Mahlo

/-! Strengthening the condition requires only pointwise implication between old rows.
This can be coded at the successor level. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

def Entails (E : Base X) (i : Nat) (M : Room X) (A Γ Δ : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a w : Obj Y⦄,
  Arrow L E m → TermAt L a (A ∘ m) → Here L (M.to m) w →
    Has L (Place.right (entries i M A Γ ∘ m) a) w →
    Has L (Place.right (entries i M A Δ ∘ m) a) w

theorem Entails.pull (e : Entails E i M A Γ Δ) (r : Arrow L E m) :
    Entails L i (M.to m) (A ∘ m) (Γ ∘ m) (Δ ∘ m) := by
  intro Z K n a w t
  exact e (r.comp t)
theorem Entails.stay : Entails E i M A Γ Γ := by
  intro _ _ _ _ _ _ _ _ k
  exact k
theorem Entails.chain (e : Entails E i M A Γ Δ) (d : Entails E i M A Δ Θ) :
    Entails E i M A Γ Θ := by
  intro Y L m a w r a₀ w₀ k
  exact d r a₀ w₀ (e r a₀ w₀ k)

def compareAt (i : Nat) (M : Room X) (A Γ Δ a : Obj X) : Family X :=
  line (cell (entries i M A Γ ∘ Prod.fst) (next a) Prod.snd)
    (cell (entries i M A Δ ∘ Prod.fst) (next a) Prod.snd)
def compareOne (i : Nat) (M : Room X) (A Γ Δ a : Obj X) :=
  prod M.pt (compareAt i M A Γ Δ a)
def compareEach (i : Nat) (M : Room X) (A Γ Δ : Obj X) : Family X :=
  compareOne i (M.to Prod.fst) (next A) (next Γ) (next Δ) Prod.snd
def compareAll (i : Nat) (M : Room X) (A Γ Δ : Obj X) :=
  prod A (compareEach i M A Γ Δ)

namespace Shelf
variable (s : Shelf E i M A)
include s
section
variable (g₀ : Stamp E i M A Γ) (d₀ : Stamp E i M A Δ)
include g₀ d₀

theorem checkWord [Layered.Fits i] (a₀ : TermAt E a A) :
    Form s.site.points.bind (compareAt i M A Γ Δ a) i := by
  let q := s.site.points
  exact (funSpace (((s.page g₀).part a₀).typed q.drop q.var)
    (((s.page d₀).part a₀).typed q.drop q.var)).level (Nat.max_self _)

theorem checklist [Layered.Fits i] :
    Form s.objects.bind (compareEach i M A Γ Δ) i := by
  let q := s.objects
  let z := s.pull q.drop
  exact (makePi z.site.points
    (z.checkWord (g₀.pull q.drop) (d₀.pull q.drop) q.var)).level (Nat.max_self _)

theorem law [Layered.Fits i] : Form E (compareAll i M A Γ Δ) (i+1) :=
  (makePi s.objects (s.checklist g₀ d₀)).level (Nat.max_eq_left (Nat.le_succ _))

theorem comparison [Layered.Fits i] : Able E (compareAll i M A Γ Δ) ↔ Entails E i M A Γ Δ := by
  constructor
  · intro e Y L m a w r a₀ w₀ v
    let t := s.pull r
    let u := g₀.pull r
    let p := d₀.pull r
    let q := Able.atPoint t.objects (t.checklist u p) (e.pull r) a₀
    let z := Able.atPoint t.site.points (t.checkWord u p a₀) q w₀
    exact z.arg (((t.page u).part a₀).typed.use w₀) (((t.page p).part a₀).typed.use w₀) v
  · intro d
    let a := s.objects
    let r := a.drop
    let t := s.pull r
    let k := t.site.points
    let e := r.comp k.drop
    refine Able.all a (s.checklist g₀ d₀) (Able.all k
      (t.checkWord (g₀.pull r) (d₀.pull r) a.var) ?_)
    let c := ((s.page g₀).item r a.var).typed k.drop k.var
    let b := ((s.page d₀).item r a.var).typed k.drop k.var
    refine assumeAt c b ?_
    intro Y L m f v
    exact d (e.comp f) (a.var.pull (k.drop.comp f)) (k.var.pull f) v

theorem weaker [Deep i] (w₀ : Here E M w) (p₀ : Ready E i A p) (d : Entails E i M A Γ Δ)
    (z : Has E (ask i M A Γ p) w) : Has E (ask i M A Δ p) w := by
  refine (bitsAt (s.page d₀) p₀).bring w₀ ?_
  intro Y L m a r a₀
  exact d r (itemAt (s.objects.wk r) (p₀.pull r) a₀) (w₀.pull r)
    (((bitsAt (s.page g₀) p₀).pull r).apply (w₀.pull r) (z.pull r) a₀)

theorem exchange [Deep i] (w₀ : Here E M w) (p₀ : Ready E i A p) (d : Entails E i M A Γ Δ)
    (z : Has E (bill i M A Δ p) w) : Has E (bill i M A Γ p) w := by
  refine s.site.dismiss (s.question g₀ p₀).typed w₀ ?_
  intro Y L m v r v₀ e h
  exact (s.site.pull r).refute ((s.question d₀ p₀).typed.pull r) (w₀.pull r) (z.pull r)
    v₀ e ((s.pull r).weaker (g₀.pull r) (d₀.pull r) v₀ (p₀.pull r) (d.pull r) h)

theorem agrees [Layered.Fits i] (e : EqAt E Γ Δ (info i M A)) : Entails E i M A Γ Δ := by
  intro Y L m a w r a₀ w₀ h
  let t := s.pull r
  let q := t.terms
  let c := (ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl L)).more q (g₀.pull r) (d₀.pull r) (e.pull r)
  exact h.byEq (c.atType (((t.pull q.drop).page q.var).part
    (a₀.pull q.drop) |>.typed.use (w₀.pull q.drop)))
end
end Shelf
end Menu
end VTree

end Annotated.Layered.Mahlo

/-! A new position pairs an old position with a current condition. Advance includes
both old advance and strengthening of the condition. A product across levels preserves
the judgemental equations for both coordinates without cumulativity. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

def place (i : Nat) (M : Room X) (A : Obj X) : Obj X :=
  fun q => (times i (i+1) (M.pt q) (info i M A q)).ty
def seat (i : Nat) (M : Room X) (A w Γ : Obj X) : Obj X :=
  fun q => (times i (i+1) (M.pt q) (info i M A q)).pair (w q) (Γ q)
def prior (i : Nat) (M : Room X) (A : Obj X) : Place.Row X :=
  fun q => (times i (i+1) (M.pt q) (info i M A q)).fst
def script (i : Nat) (M : Room X) (A : Obj X) : Place.Row X :=
  fun q => (times i (i+1) (M.pt q) (info i M A q)).snd
def old (i : Nat) (M : Room X) (A x : Obj X) := atW (prior i M A) x
def notes (i : Nat) (M : Room X) (A x : Obj X) := atW (script i M A) x
def go (i : Nat) (M : Room X) (A : Obj X) : Grid X :=
  fun r x y => (times i (i+1) (M.rel r (prior i M A r x) (prior i M A r y))
    (compareAll i M A (notes i M A (hold y)) (notes i M A (hold x)) r)).ty
abbrev Desk (E : Base X) (i : Nat) (M : Room X) (A u : Obj X) :=
  TermAt E u (place i M A)

theorem timesAny [Layered.Fits i] [Layered.Fits j] (p₀ : Form E P i) (q₀ : Form E Q j) :
    Able E (fun r => (times i j (P r) (Q r)).ty) ↔ Able E P ∧ Able E Q := by
  constructor
  · rintro ⟨_,v⟩
    let u := project p₀ q₀ v
    exact ⟨⟨_,u⟩,⟨_,(proj₂ p₀ (constant p₀ q₀) v).conv (constBeta p₀ u q₀)⟩⟩
  · rintro ⟨⟨_,a⟩,⟨_,b⟩⟩
    exact ⟨_,pairOf p₀ q₀ a b⟩

namespace Shelf
variable (s : Shelf E i M A)
include s
theorem position [Deep i] : Form E (place i M A) (i+1) :=
  (timesForm s.site.points s.terms).level (Nat.max_eq_right (Nat.le_succ _))

theorem atSeat [Deep i] (w₀ : Here E M w) (g₀ : Stamp E i M A Γ) :
    Desk E i M A (seat i M A w Γ) :=
  pairOf s.site.points s.terms w₀ g₀

theorem first [Deep i] (u₀ : Desk E i M A u) : Here E M (old i M A u) :=
  project s.site.points s.terms u₀

theorem stamp [Deep i] (u₀ : Desk E i M A u) : Stamp E i M A (notes i M A u) :=
  (proj₂ s.site.points (constant s.site.points s.terms) u₀).conv
    (constBeta s.site.points (s.first u₀) s.terms)

theorem former [Deep i] (w₀ : Here E M w) (g₀ : Stamp E i M A Γ) :
    EqAt E (old i M A (seat i M A w Γ)) w M.pt :=
  firstBeta s.site.points (constant s.site.points s.terms) w₀
    (g₀.conv (constBeta s.site.points w₀ s.terms).rev)

theorem latter [Deep i] (w₀ : Here E M w) (g₀ : Stamp E i M A Γ) :
    EqAt E (notes i M A (seat i M A w Γ)) Γ (info i M A) := by
  let e := constBeta s.site.points w₀ s.terms
  exact (secondBeta s.site.points (constant s.site.points s.terms) w₀ (g₀.conv e.rev)).conv e

theorem onRoad [Deep i] (u₀ : Desk E i M A u) (v₀ : Desk E i M A v) :
    Form E (cell (go i M A) u v) (i+1) :=
  (timesForm (s.site.passage (GeneralIIR.Tight.Section.Arrow.refl E) (s.first u₀) (s.first v₀))
    (s.law (s.stamp v₀) (s.stamp u₀))).level (Nat.max_eq_right (Nat.le_succ _))

theorem road [Deep i] (u₀ : Desk E i M A u) (v₀ : Desk E i M A v) :
    Able E (cell (go i M A) u v) ↔
      Way E M (old i M A u) (old i M A v) ∧
      Entails E i M A (notes i M A v) (notes i M A u) :=
  (timesAny (s.site.passage (GeneralIIR.Tight.Section.Arrow.refl E) (s.first u₀) (s.first v₀))
    (s.law (s.stamp v₀) (s.stamp u₀))).trans
      (and_congr_right fun _ => s.comparison (s.stamp v₀) (s.stamp u₀))
end Shelf
end Menu
end VTree

end Annotated.Layered.Mahlo

end

/-! Stopping requires a small list. Simultaneous satisfaction of the old conditions at
all entries must imply stopping at the old point. The same list remains usable when
the conditions are strengthened. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

def charge (i : Nat) (M : Room X) (A Γ w : Obj X) : Family X :=
  pad i (i+1) (atW (bill i (M.to Prod.fst) (next A) (next Γ) Prod.snd) (next w))
def total (i : Nat) (M : Room X) (A Γ w : Obj X) :=
  sumOf (i+1) (label i A) (funOf (label i A) (hold (U (i+1))) (charge i M A Γ w))
def settled (i : Nat) (M : Room X) (A : Obj X) : Place.Row X :=
  fun r u => total i M A (notes i M A (hold u)) (old i M A (hold u)) r
def room (i : Nat) (M : Room X) (A : Obj X) : Room X :=
  ⟨place i M A,go i M A,settled i M A⟩

omit [Book] in
theorem sumValue (i : Nat) (A : Obj X) (g h : Family X) (r : X)
    (e : ∀ t, g (r,t) = h (r,t)) :
    sumOf i A (funOf A (hold (U i)) g) r =
    sumOf i A (funOf A (hold (U i)) h) r :=
  congrArg (fun D : Word → Word => (SumTy.mk i i (A r) (fn (A r) (U i) D)).ty) (funext e)

omit [Book] in
theorem settledAt (i : Nat) (M : Room X) (A u : Obj X) :
    atW (settled i M A) u = total i M A (notes i M A u) (old i M A u) := by
  funext r
  refine sumValue (i+1) (label i A) (charge i M A (notes i M A (hold (u r)))
    (old i M A (hold (u r)))) (charge i M A (notes i M A u) (old i M A u)) r ?_
  intro a
  rfl

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem invoice [Deep i] (w₀ : Here E M w) (g₀ : Stamp E i M A Γ) :
    ObjectTrees.Pairing E (i+1) (total i M A Γ w) (label i A) (charge i M A Γ w) := by
  let p := (tags s.objects).total
  let v := ((s.pull p.drop).amount (g₀.pull p.drop) p.var).typed.use (w₀.pull p.drop)
  let k := (timesForm v (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ _))
  let t := (sumForm p (chooseType p k)).level (Nat.max_self _)
  exact ⟨t,p,k,t.same⟩

theorem stop [Deep i] (u₀ : Desk E i M A u) :
    Halt E (room i M A) u ↔
    ∃ p, Ready E i A p ∧ Has E (bill i M A (notes i M A u) p) (old i M A u) := by
  change Able E (atW (settled i M A) u) ↔ _
  rw [settledAt]
  let k := s.invoice (s.first u₀) (s.stamp u₀)
  constructor
  · rintro ⟨_,v⟩
    let t := k.left v
    exact ⟨_,t, (Registry.packProof (j := i+1)
      ((s.amount (s.stamp u₀) t).typed.use (s.first u₀))).mp ⟨_,k.right v⟩⟩
  · rintro ⟨_,t,_,v⟩
    exact ⟨_,k.join t (Registry.plus
      ((s.amount (s.stamp u₀) t).typed.use (s.first u₀)) v)⟩

theorem chart [Deep i] : Chart E (i+1) (room i M A) :=
  by
    refine ⟨s.position,fun r => (s.pull r).onRoad,?_⟩
    intro Y L m u r u₀
    change Form L (atW (settled i (M.to m) (A ∘ m)) u) (i+1)
    rw [settledAt]
    exact ((s.pull r).invoice ((s.pull r).first u₀) ((s.pull r).stamp u₀)).total

theorem forward [Deep i] (u₀ : Desk E i M A u) (v₀ : Desk E i M A v)
    (k : Way E (room i M A) u v) (b₀ : Halt E (room i M A) u) :
    Halt E (room i M A) v := by
  obtain ⟨p,p₀,z⟩ := (s.stop u₀).mp b₀
  let e := (s.road u₀ v₀).mp k
  let b := (s.amount (s.stamp u₀) p₀).move (GeneralIIR.Tight.Section.Arrow.refl _) (s.first u₀) (s.first v₀) e.1 z
  exact (s.stop v₀).mpr ⟨p,p₀,s.exchange (s.stamp v₀) (s.stamp u₀) (s.first v₀) p₀ e.2 b⟩

theorem enlarged [Deep i] : Site E (i+1) (room i M A) := by
  refine ⟨s.chart,?_,?_,fun r => (s.pull r).forward⟩
  · intro Y L m u r u₀
    let t := s.pull r
    exact (t.road u₀ u₀).mpr ⟨s.site.stay r (t.first u₀),Entails.stay⟩
  · intro Y L m u v w r u₀ v₀ w₀ e d
    let t := s.pull r
    let e' := (t.road u₀ v₀).mp e
    let d' := (t.road v₀ w₀).mp d
    exact (t.road u₀ w₀).mpr
      ⟨s.site.chain r (t.first u₀) (t.first v₀) (t.first w₀) e'.1 d'.1,
        d'.2.chain e'.2⟩

theorem retire [Deep (i + 1)] [Deep i] (u₀ : Desk E i M A u) (p : Halt E M (old i M A u)) :
    Halt E (room i M A) u := by
  let p₀ := tagAt s.objects (voidType E i) (trivializeAt i s.objects)
  refine (s.stop u₀).mpr ⟨_,p₀,s.site.dismiss (s.question (s.stamp u₀) p₀).typed (s.first u₀) ?_⟩
  intro Y L m v r v₀ k _
  exact s.site.pass r ((s.first u₀).pull r) v₀ k (p.pull r)

theorem view [Deep (i + 1)] [Deep i] : View E i (i+1) M (room i M A) (prior i M A) :=
  ⟨s.site,s.enlarged,fun r => (s.pull r).first,fun r u₀ v₀ k =>
    (((s.pull r).road u₀ v₀).mp k).1,fun r => (s.pull r).retire⟩

end Shelf
end Menu
end VTree

end Annotated.Layered.Mahlo

/-! Keep the current condition and move to any successor of the old point. The two
directions of this construction use only judgemental computation. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem toSeat [Deep i] (u₀ : Desk E i M A u) (w₀ : Here E M w) (g₀ : Stamp E i M A Γ)
    (e : Way E M (old i M A u) w) (d : Entails E i M A Γ (notes i M A u)) :
    Way E (room i M A) u (seat i M A w Γ) := by
  let v₀ := s.atSeat w₀ g₀
  let h := s.site.sameAt (s.site.paths (s.first u₀)) (s.first v₀) w₀ (s.former w₀ g₀)
  exact (s.road u₀ v₀).mpr ⟨e.byEq h.rev,
    (s.agrees (s.stamp v₀) g₀ (s.latter w₀ g₀)).chain d⟩

theorem receipt [Deep i] (w₀ : Here E M w) (g₀ : Stamp E i M A Γ)
    (b : Halt E (room i M A) (seat i M A w Γ)) :
    ∃ p, Ready E i A p ∧ Has E (bill i M A Γ p) w := by
  let u := s.atSeat w₀ g₀
  obtain ⟨p,p₀,d⟩ := (s.stop u).mp b
  let c := s.agrees g₀ (s.stamp u) (s.latter w₀ g₀).rev
  let z := s.exchange g₀ (s.stamp u) (s.first u) p₀ c d
  exact ⟨p,p₀,z.byEq (s.site.sameAt (s.amount g₀ p₀).typed
    (s.first u) w₀ (s.former w₀ g₀))⟩

theorem atFuture [Deep (i + 1)] [Deep i] (p : Place.Fits E M l R₀) (u₀ : Desk E i M A u)
    (k₀ : Has E (Place.no (room i M A) (Place.raw (prior i M A) R₀)) u)
    (w₀ : Here E M w) (e : Way E M (old i M A u) w) (c : Has E R₀ w) :
    ∃ t, Ready E i A t ∧ Has E (bill i M A (notes i M A u) t) w := by
  let d := s.stamp u₀
  let v₀ := s.atSeat w₀ d
  let z := s.toSeat u₀ w₀ d e Entails.stay
  let b := c.byEq (s.site.sameAt p (s.first v₀) w₀ (s.former w₀ d)).rev
  exact s.receipt w₀ d (s.enlarged.refute (s.view.form p) u₀ k₀ v₀ z b)
end Shelf
end Menu
end VTree

end Annotated.Layered.Mahlo

/-! In denying an old small assertion the list may depend on the future point,
evidence of reachability and the reply there. Combine the three dependent sums into
one list from which refusal can later be recovered at any argument. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

namespace Shelf
variable (s : Shelf E i M A)
include s

def Obstructs (E : Base X) (i : Nat) (M : Room X) (A Γ w p : Obj X)
    (R : Place.Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v : Obj Y⦄,
  Arrow L E m → Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    Has L (R ∘ m) v → Has L (ask i M A Γ p ∘ m) v → Halt L (M.to m) v

theorem uniform [Deep (i + 1)] [Deep i] (p : Place.Fits E M i R₀) (u₀ : Desk E i M A u)
    (k₀ : Has E (Place.no (room i M A) (Place.raw (prior i M A) R₀)) u) :
    ∃ q, Ready E i A q ∧ Obstructs E i M A (notes i M A u) (old i M A u) q R₀ := by
  let j := s.site.points
  let j₁ := s.site.passage j.drop ((s.first u₀).pull j.drop) j.var
  let e := j.drop.comp j₁.drop
  let w₀ := j.var.pull j₁.drop
  let j₂ := p e w₀
  let r := e.comp j₂.drop
  let t := s.pull r
  obtain ⟨q,q₀,b⟩ := t.atFuture (p.pull r) (u₀.pull r) (k₀.pull r) (w₀.pull j₂.drop)
    ⟨_,j₁.var.pull j₂.drop⟩ ⟨_,j₂.var⟩
  let q₁ := merged (s.objects.wk e) j₂ q₀
  let q₂ := merged (s.objects.wk j.drop) j₁ q₁
  let q₃ := merged s.objects j q₂
  refine ⟨_,q₃,?_⟩
  rintro Y L m v a v₀ ⟨x,x₀⟩ ⟨y,y₀⟩ d
  let a₁ := along a j v₀
  let a₂ := along a₁ j₁ x₀
  let a₃ := along a₂ j₂ y₀
  let e₁ := partOf (s.objects.wk e) j₂ q₀ a₂ y₀
  let e₂ := partOf (s.objects.wk j.drop) j₁ q₁ a₁ x₀
  let e₃ := partOf s.objects j q₂ a v₀
  let reject := (e₁.chain (e₂.chain e₃)).restrict
    ((s.page (s.stamp u₀)).pull a) (q₀.pull a₃) (q₃.pull a) v₀ d
  exact (s.site.pull a).against ((t.question (s.stamp u₀ |>.pull r) q₀).typed.pull a₃)
    v₀ (b.pull a₃) reject

theorem block [Deep i] (p : Place.Fits E M i R₀) (u₀ : Desk E i M A u)
    (g₀ : Stamp E i M A Γ) (q₀ : Ready E i A q)
    (e : Obstructs E i M A Γ (old i M A u) q R₀)
    (v₀ : Here E M v) (m : Way E M (old i M A u) v) (d : Has E (ask i M A Γ q) v) :
    Has E (Place.no M R₀) v := by
  refine s.site.dismiss p v₀ ?_
  intro Y L n x r x₀ b h
  exact e r x₀ (s.site.chain r ((s.first u₀).pull r) (v₀.pull r) x₀ (m.pull r) b)
    h ((s.question g₀ q₀).move r (v₀.pull r) x₀ b (d.pull r))

end Shelf
end Menu
end VTree

end Annotated.Layered.Mahlo

/-! Combine the two given lists with a Boolean tag and a unit coordinate. No check for
overlapping entries is required. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

theorem Includes.same [Deep i] (h : Form E A (i+1)) (p₀ : Ready E i A p) (q₀ : Ready E i A q)
    (d₀ : EqAt E p q (label i A)) : Includes E i A p q := by
  intro Y L m a r a₀
  let t := (tags (h.wk r)).total
  let x := arity (h.wk (r.comp t.drop)) t.var
  let d := (ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl L)).more t (p₀.pull r) (q₀.pull r) (d₀.pull r)
  let b₀ := a₀.conv (d.atType x)
  let e := d.more x a₀ b₀ a₀.same
  let z := r.comp (t.drop.comp x.drop)
  exact ⟨_,b₀,e.onValue (h.wk z) (itemAt (h.wk z) (t.var.pull x.drop) x.var)⟩

def pick (l : Nat) (A x y b : Obj X) : Obj X :=
  fun r => choose l (fn Write.bool (U l) fun _ => A r) (x r) (y r) (b r)

theorem pickAt [Layered.Fits l] (h : Form E A l) (x₀ : TermAt E x A) (y₀ : TermAt E y A)
    (b₀ : TermAt E b (hold Write.bool)) : TermAt E (pick l A x y b) A :=
  (byBit (constant (bit E) h) (x₀.conv (constBeta (bit E) (trueBit E) h).rev)
    (y₀.conv (constBeta (bit E) (falseBit E) h).rev) b₀).conv (constBeta (bit E) b₀ h)

theorem pickBeta [Layered.Fits i] [Layered.Fits l] (h : Form E A l) (x₀ : TermAt E x A) (y₀ : TermAt E y A) (r : Bool) :
    EqAt E (pick l A x y (forget 0 i (hold Write.bool) (up 0 i (hold Write.bool) (Place.side r))))
      (if r then x else y) A := by
  let t := bit E
  let a := Place.sideAt E r
  let e := Registry.plus (j := i) t a
  let b := project t (one E i) e
  let f := pickAt (h.wk t.drop) (x₀.pull t.drop) (y₀.pull t.drop) t.var
  let v := sameBody t (h.wk t.drop) f b a (retract t a)
  let z := constant t h
  let l₀ := x₀.conv (constBeta t (trueBit E) h).rev
  let r₀ := y₀.conv (constBeta t (falseBit E) h).rev
  exact v.thenEq ((bitBeta z l₀ r₀ r).conv (constBeta t a h))

theorem together [Deep i] (h : Form E A (i+1)) (p₀ : Ready E i A p) (q₀ : Ready E i A q) :
    ∃ c, Ready E i A c ∧ Includes E i A p c ∧ Includes E i A q c := by
  let u := (timesForm (bit E) (one E i)).level (Nat.zero_max i)
  let l := (tags h).total
  let t := pickAt (l.wk u.drop) (p₀.pull u.drop) (q₀.pull u.drop)
    (project (bit u.bind) (one u.bind i) u.var)
  let v := merged h u t
  refine ⟨_,v,?_,?_⟩
  · let b := Registry.plus (j := i) (bit E) (trueBit E)
    let d := partOf h u t (GeneralIIR.Tight.Section.Arrow.refl E) b
    exact (Includes.same h p₀ (t.pull (b.insert u)) (pickBeta l p₀ q₀ true).rev).chain d
  · let b := Registry.plus (j := i) (bit E) (falseBit E)
    let d := partOf h u t (GeneralIIR.Tight.Section.Arrow.refl E) b
    exact (Includes.same h q₀ (t.pull (b.insert u)) (pickBeta l p₀ q₀ false).rev).chain d
end Menu
end VTree

end Annotated.Layered.Mahlo
