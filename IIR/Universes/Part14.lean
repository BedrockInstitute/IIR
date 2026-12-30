import IIR.Universes.Part13

set_option autoImplicit false

section
/-! 每一大位置带一条对所有候选的约束，取值在旧的小真值层。
    先在旧位取相对双重否定，使任意原始输入均可用。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

structure Shelf (E : Base X) (i : Nat) (M : Room X) (A : Obj X) : Prop where
  site : Site E i M
  objects : Form E A (i+1)

abbrev Stamp (E : Base X) (i : Nat) (M : Room X) (A Γ : Obj X) :=
  TermAt E Γ (info i M A)

def bits (i : Nat) (A p : Obj X) (G : Grid X) : Grid X :=
  fun r a => G r (guardAt i A p r ⬝ a)
def requests (i : Nat) (A p : Obj X) (G : Grid X) :=
  gather (classOf i A p) (bits i A p G)
def ask (i : Nat) (M : Room X) (A Γ p : Obj X) :=
  requests i A p (entries M Γ)
def bill (i : Nat) (M : Room X) (A Γ p : Obj X) :=
  Place.no M (ask i M A Γ p)

theorem respect (h : Batch E M l j A G)
    (w₀ : Here E M w) (x₀ : TermAt E x A) (y₀ : TermAt E y A) (z₀ : EqAt E x y A) :
    Same E (cell G x w) (cell G y w) j :=
  sameFill h.size (h.inside w₀) x₀ y₀ z₀

theorem bitsAt (h : Batch E M (i+1) j A G) (p₀ : Ready E i A p) :
    Batch E M i j (classOf i A p) (bits i A p G) :=
  ⟨arity h.size p₀,fun r a₀ => h.item r (itemAt (h.size.wk r) (p₀.pull r) a₀)⟩

theorem Includes.restrict (e : Includes E i A p q)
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

theorem terms : Form E (info i M A) (i+1) :=
  (funSpace s.objects (famTy s.site.points)).level (Nat.max_self _)

theorem current (g₀ : Stamp E i M A Γ) (a₀ : TermAt E a A) :
    Fits E M i (testAt Γ a) := by
  let v₀ := use s.objects (famTy s.site.points) g₀ a₀
  intro Y L m v r t
  exact mapType (s.site.points.wk r) (v₀.pull r) t

theorem page (g₀ : Stamp E i M A Γ) : Batch E M (i+1) i A (entries M Γ) := by
  refine ⟨s.objects,?_⟩
  intro Y L m a r a₀
  let t := s.pull r
  exact (t.site.stable (t.current (g₀.pull r) a₀)).levelAt (Nat.max_self _)

theorem question (g₀ : Stamp E i M A Γ) (p₀ : Ready E i A p) :
    Fixed E M i (ask i M A Γ p) :=
  ((bitsAt (s.page g₀) p₀).valid s.site).levelAt (Nat.max_self _)

theorem amount (g₀ : Stamp E i M A Γ) (p₀ : Ready E i A p) :
    Fixed E M i (bill i M A Γ p) :=
  (s.question g₀ p₀).flip s.site
end Shelf

end Menu
end VTree

end IIR.Mahlo

end

section
/-! 约束缩小时只需旧表逐项蕴涵，此条件可编码于后继层。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

def Entails (E : Base X) (M : Room X) (A Γ Δ : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a w : Obj Y⦄,
  Arrow L E m → TermAt L a (A ∘ m) → Here L (M.to m) w →
    Has L (Place.right (entries M Γ ∘ m) a) w →
    Has L (Place.right (entries M Δ ∘ m) a) w

theorem Entails.pull (e : Entails E M A Γ Δ) (r : Arrow L E m) :
    Entails L (M.to m) (A ∘ m) (Γ ∘ m) (Δ ∘ m) := by
  intro Z K n a w t
  exact e (r.comp t)
theorem Entails.stay : Entails E M A Γ Γ := by
  intro _ _ _ _ _ _ _ _ k
  exact k
theorem Entails.chain (e : Entails E M A Γ Δ) (d : Entails E M A Δ Θ) :
    Entails E M A Γ Θ := by
  intro Y L m a w r a₀ w₀ k
  exact d r a₀ w₀ (e r a₀ w₀ k)

def compareAt (M : Room X) (Γ Δ a : Obj X) : Family X :=
  line (cell (entries M Γ ∘ Prod.fst) (next a) Prod.snd)
    (cell (entries M Δ ∘ Prod.fst) (next a) Prod.snd)
def compareOne (M : Room X) (Γ Δ a : Obj X) :=
  prod M.pt (compareAt M Γ Δ a)
def compareEach (M : Room X) (Γ Δ : Obj X) : Family X :=
  compareOne (M.to Prod.fst) (next Γ) (next Δ) Prod.snd
def compareAll (M : Room X) (A Γ Δ : Obj X) :=
  prod A (compareEach M Γ Δ)

namespace Shelf
variable (s : Shelf E i M A)
include s
section
variable (g₀ : Stamp E i M A Γ) (d₀ : Stamp E i M A Δ)
include g₀ d₀

theorem checkWord (a₀ : TermAt E a A) :
    Form s.site.points.bind (compareAt M Γ Δ a) i := by
  let q := s.site.points
  exact (funSpace (((s.page g₀).part a₀).typed q.drop q.var)
    (((s.page d₀).part a₀).typed q.drop q.var)).level (Nat.max_self _)

theorem checklist :
    Form s.objects.bind (compareEach M Γ Δ) i := by
  let q := s.objects
  let z := s.pull q.drop
  exact (makePi z.site.points
    (z.checkWord (g₀.pull q.drop) (d₀.pull q.drop) q.var)).level (Nat.max_self _)

theorem law : Form E (compareAll M A Γ Δ) (i+1) :=
  (makePi s.objects (s.checklist g₀ d₀)).level (Nat.max_eq_left (Nat.le_succ _))

theorem comparison : Able E (compareAll M A Γ Δ) ↔ Entails E M A Γ Δ := by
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

theorem weaker (w₀ : Here E M w) (p₀ : Ready E i A p) (d : Entails E M A Γ Δ)
    (z : Has E (ask i M A Γ p) w) : Has E (ask i M A Δ p) w := by
  refine (bitsAt (s.page d₀) p₀).bring w₀ ?_
  intro Y L m a r a₀
  exact d r (itemAt (s.objects.wk r) (p₀.pull r) a₀) (w₀.pull r)
    (((bitsAt (s.page g₀) p₀).pull r).apply (w₀.pull r) (z.pull r) a₀)

theorem exchange (w₀ : Here E M w) (p₀ : Ready E i A p) (d : Entails E M A Γ Δ)
    (z : Has E (bill i M A Δ p) w) : Has E (bill i M A Γ p) w := by
  refine s.site.dismiss (s.question g₀ p₀).typed w₀ ?_
  intro Y L m v r v₀ e h
  exact (s.site.pull r).refute ((s.question d₀ p₀).typed.pull r) (w₀.pull r) (z.pull r)
    v₀ e ((s.pull r).weaker (g₀.pull r) (d₀.pull r) v₀ (p₀.pull r) (d.pull r) h)

theorem agrees (e : EqAt E Γ Δ (info i M A)) : Entails E M A Γ Δ := by
  intro Y L m a w r a₀ w₀ h
  let t := s.pull r
  let q := t.terms
  let c := (Grove.reflChange (Arrow.refl L)).more q (g₀.pull r) (d₀.pull r) (e.pull r)
  exact h.byEq (c.atType (((t.pull q.drop).page q.var).part
    (a₀.pull q.drop) |>.typed.use (w₀.pull q.drop)))
end
end Shelf
end Menu
end VTree

end IIR.Mahlo

end

section
/-! 新位置由旧位置与一项当前约束组成。位置间的前进同时给旧前进和约束缩小。
    用非累积层间的二元积，分别保留两个分量的判断计算律。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

def place (i : Nat) (M : Room X) (A : Obj X) : Obj X :=
  fun q => (times i (i+1) (M.pt q) (info i M A q)).ty
def seat (i : Nat) (M : Room X) (A w Γ : Obj X) : Obj X :=
  fun q => (times i (i+1) (M.pt q) (info i M A q)).pair (w q) (Γ q)
def prior (i : Nat) (M : Room X) (A : Obj X) : Row X :=
  fun q => (times i (i+1) (M.pt q) (info i M A q)).fst
def script (i : Nat) (M : Room X) (A : Obj X) : Row X :=
  fun q => (times i (i+1) (M.pt q) (info i M A q)).snd
def old (i : Nat) (M : Room X) (A x : Obj X) := atW (prior i M A) x
def notes (i : Nat) (M : Room X) (A x : Obj X) := atW (script i M A) x
def go (i : Nat) (M : Room X) (A : Obj X) : Grid X :=
  fun r x y => (times i (i+1) (M.rel r (prior i M A r x) (prior i M A r y))
    (compareAll M A (notes i M A (hold y)) (notes i M A (hold x)) r)).ty
abbrev Desk (E : Base X) (i : Nat) (M : Room X) (A u : Obj X) :=
  TermAt E u (place i M A)

theorem timesAny (p₀ : Form E P i) (q₀ : Form E Q j) :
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
theorem position : Form E (place i M A) (i+1) :=
  (timesForm s.site.points s.terms).level (Nat.max_eq_right (Nat.le_succ _))

theorem atSeat (w₀ : Here E M w) (g₀ : Stamp E i M A Γ) :
    Desk E i M A (seat i M A w Γ) :=
  pairOf s.site.points s.terms w₀ g₀

theorem first (u₀ : Desk E i M A u) : Here E M (old i M A u) :=
  project s.site.points s.terms u₀

theorem stamp (u₀ : Desk E i M A u) : Stamp E i M A (notes i M A u) :=
  (proj₂ s.site.points (constant s.site.points s.terms) u₀).conv
    (constBeta s.site.points (s.first u₀) s.terms)

theorem former (w₀ : Here E M w) (g₀ : Stamp E i M A Γ) :
    EqAt E (old i M A (seat i M A w Γ)) w M.pt :=
  firstBeta s.site.points (constant s.site.points s.terms) w₀
    (g₀.conv (constBeta s.site.points w₀ s.terms).rev)

theorem latter (w₀ : Here E M w) (g₀ : Stamp E i M A Γ) :
    EqAt E (notes i M A (seat i M A w Γ)) Γ (info i M A) := by
  let e := constBeta s.site.points w₀ s.terms
  exact (secondBeta s.site.points (constant s.site.points s.terms) w₀ (g₀.conv e.rev)).conv e

theorem onRoad (u₀ : Desk E i M A u) (v₀ : Desk E i M A v) :
    Form E (cell (go i M A) u v) (i+1) :=
  (timesForm (s.site.passage (Arrow.refl E) (s.first u₀) (s.first v₀))
    (s.law (s.stamp v₀) (s.stamp u₀))).level (Nat.max_eq_right (Nat.le_succ _))

theorem road (u₀ : Desk E i M A u) (v₀ : Desk E i M A v) :
    Able E (cell (go i M A) u v) ↔
      Way E M (old i M A u) (old i M A v) ∧
      Entails E M A (notes i M A v) (notes i M A u) :=
  (timesAny (s.site.passage (Arrow.refl E) (s.first u₀) (s.first v₀))
    (s.law (s.stamp v₀) (s.stamp u₀))).trans
      (and_congr_right fun _ => s.comparison (s.stamp v₀) (s.stamp u₀))
end Shelf
end Menu
end VTree

end IIR.Mahlo

end

section
/-! 终止需一个实在的小名单。所有项的旧约束同时成立会导致旧位置终止，
    并且这张名单在以后缩小约束时仍可使用。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

def charge (i : Nat) (M : Room X) (A Γ w : Obj X) : Family X :=
  pad i (i+1) (atW (bill i (M.to Prod.fst) (next A) (next Γ) Prod.snd) (next w))
def total (i : Nat) (M : Room X) (A Γ w : Obj X) :=
  sumOf (i+1) (label i A) (abs (charge i M A Γ w))
def settled (i : Nat) (M : Room X) (A : Obj X) : Row X :=
  fun r u => total i M A (notes i M A (hold u)) (old i M A (hold u)) r
def room (i : Nat) (M : Room X) (A : Obj X) : Room X :=
  ⟨place i M A,go i M A,settled i M A⟩

theorem settledAt (i : Nat) (M : Room X) (A u : Obj X) :
    atW (settled i M A) u = total i M A (notes i M A u) (old i M A u) := by
  funext r
  simp only [atW,settled,total,sumOf,sum,abs,charge,pad,bill,Place.no,ask,requests,gather,
    bits,Registry.entries,closedAt,old,notes,hold,next,Function.comp_apply,Room.to]

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem invoice (w₀ : Here E M w) (g₀ : Stamp E i M A Γ) :
    Grove.Pairing E (i+1) (total i M A Γ w) (label i A) (charge i M A Γ w) := by
  let p := (tags s.objects).total
  let v := ((s.pull p.drop).amount (g₀.pull p.drop) p.var).typed.use (w₀.pull p.drop)
  let k := (timesForm v (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ _))
  let t := (sumForm p (chooseType p k)).level (Nat.max_self _)
  exact ⟨t,p,k,t.same⟩

theorem stop (u₀ : Desk E i M A u) :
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

theorem chart : Chart E (i+1) (room i M A) :=
  by
    refine ⟨s.position,fun r => (s.pull r).onRoad,?_⟩
    intro Y L m u r u₀
    change Form L (atW (settled i (M.to m) (A ∘ m)) u) (i+1)
    rw [settledAt]
    exact ((s.pull r).invoice ((s.pull r).first u₀) ((s.pull r).stamp u₀)).total

theorem forward (u₀ : Desk E i M A u) (v₀ : Desk E i M A v)
    (k : Way E (room i M A) u v) (b₀ : Halt E (room i M A) u) :
    Halt E (room i M A) v := by
  obtain ⟨p,p₀,z⟩ := (s.stop u₀).mp b₀
  let e := (s.road u₀ v₀).mp k
  let b := (s.amount (s.stamp u₀) p₀).move (Arrow.refl _) (s.first u₀) (s.first v₀) e.1 z
  exact (s.stop v₀).mpr ⟨p,p₀,s.exchange (s.stamp v₀) (s.stamp u₀) (s.first v₀) p₀ e.2 b⟩

theorem enlarged : Site E (i+1) (room i M A) := by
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

theorem retire (u₀ : Desk E i M A u) (p : Halt E M (old i M A u)) :
    Halt E (room i M A) u := by
  let p₀ := tagAt s.objects (voidType E i) (trivializeAt i s.objects)
  refine (s.stop u₀).mpr ⟨_,p₀,s.site.dismiss (s.question (s.stamp u₀) p₀).typed (s.first u₀) ?_⟩
  intro Y L m v r v₀ k _
  exact s.site.pass r ((s.first u₀).pull r) v₀ k (p.pull r)

theorem view : View E i (i+1) M (room i M A) (prior i M A) :=
  ⟨s.site,s.enlarged,fun r => (s.pull r).first,fun r u₀ v₀ k =>
    (((s.pull r).road u₀ v₀).mp k).1,fun r => (s.pull r).retire⟩

end Shelf
end Menu
end VTree

end IIR.Mahlo

end
