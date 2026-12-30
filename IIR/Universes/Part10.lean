import IIR.Universes.Part09

set_option autoImplicit false

section
/-! 成员关系使用相对存在，反向也临时保留相同的递归等式方向。
    每一侧都可以在更晚位置才取得真实指标。 -/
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

def visible (i : Nat) (F : Obj X) (D : Grid X) (x a : Obj X) := Place.right (lantern i F D x) a

def oriented (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (rev : Bool) (x y : Obj X) :=
  fun q => if rev then similar i j F M D y x q else similar i j F M D x y q

def checks (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (rev : Bool) (x y : Obj X) :
    Grid X :=
  fun q b => oriented i j F M D rev x (below i F y (hold b)) q

def lookupAt (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (rev : Bool) (x y : Obj X) :=
  someAt M (Ix i F y)
    (guardPair j (lantern i F D y) (checks i j F M D rev x y))

def member (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  lookupAt i j F M D false x y

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem visibleAt (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    Fixed E M j (visible i F D₀ x a) :=
  (s.lights x₀).part a₀

theorem orientedAt (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (oriented i j F M D₀ rev x y) := by
  cases rev
  · exact s.similarAt x₀ y₀
  · exact s.similarAt y₀ x₀

theorem testsAt (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E M i j (Ix i F y) (checks i j F M D₀ rev x y) :=
  ⟨size s.syntaxTy y₀,fun r b₀ =>
    (s.pull r).orientedAt rev (x₀.pull r) ((s.pull r).sub (y₀.pull r) b₀)⟩

theorem terms (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E M i j (Ix i F y)
      (guardPair j (lantern i F D₀ y) (checks i j F M D₀ rev x y)) :=
  (s.lights y₀).guarded s.site (s.testsAt rev x₀ y₀)

theorem lookup (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (lookupAt i j F M D₀ rev x y) :=
  ((s.terms rev x₀ y₀).anyRow s.site).levelAt (by have := s.width; omega)

theorem memberAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (member i j F M D₀ x y) := s.lookup false x₀ y₀

theorem offer {rev : Bool} (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (b₀ : TermAt E b (Ix i F y))
    (h : Has E (visible i F D₀ y b) w)
    (h₀ : Has E (oriented i j F M D₀ rev x (below i F y b)) w) :
    Has E (lookupAt i j F M D₀ rev x y) w :=
  (s.terms rev x₀ y₀).witness s.site w₀ b₀
    ((paired (s.visibleAt y₀ b₀) ((s.testsAt rev x₀ y₀).part b₀) w₀).mpr ⟨h,h₀⟩)

theorem seek {R₀ : Row X} {rev : Bool} (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (r₀ : Fixed E M d R₀) (h : Has E (lookupAt i j F M D₀ rev x y) w)
    (u₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      TermAt L b (Ix i (F ∘ m) (y ∘ m)) →
      Has L (visible i (F ∘ m) (D₀ ∘ m) (y ∘ m) b) v →
      Has L (oriented i j (F ∘ m) (M.to m) (D₀ ∘ m) rev (x ∘ m)
        (below i (F ∘ m) (y ∘ m) b)) v → Has L (R₀ ∘ m) v) : Has E R₀ w := by
  refine (s.terms rev x₀ y₀).obtainSome s.site r₀ w₀ h ?_
  intro Y L m v b r v₀ z b₀ h₀
  let u := (paired ((s.lights y₀).item r b₀) ((s.testsAt rev x₀ y₀).item r b₀) v₀).mp h₀
  exact u₀ r v₀ z b₀ u.1 u.2

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 相等的双向消去给出每个已点亮孩子的相对成员资格。逆向按真实指标
    续取证人，两侧允许不同的后续位置。 -/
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

def Matched (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (rev : Bool) (x y w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L a (Ix i (F ∘ m) (x ∘ m)) →
    Has L (visible i (F ∘ m) (D ∘ m) (x ∘ m) a) v →
    Has L (lookupAt i j (F ∘ m) (M.to m) (D ∘ m) rev
      (below i (F ∘ m) (x ∘ m) a) (y ∘ m)) v

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem forward (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w)
    (a₀ : TermAt E a (Ix i F x)) (r₀ : Has E (visible i F D₀ x a) w) :
    Has E (member i j F M D₀ (below i F x a) y) w := by
  let p := s.table x₀ y₀
  let p₀ := ((p.bothWays w₀).mp ((s.unfoldPair x₀ y₀ w₀).mp h)).1
  refine p.proceed (s.memberAt (s.sub x₀ a₀) y₀) w₀ p₀ a₀ r₀ ?_
  intro Y L m v b r v₀ _ b₀ f₀ t₀
  let u := s.pull r
  let z := u.matchChildren (x₀.pull r) (y₀.pull r) (a₀.pull r) b₀ v₀
  exact u.offer (rev := false) ((s.sub x₀ a₀).pull r) (y₀.pull r) v₀ b₀ f₀ (z.mp t₀)

theorem backward (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w)
    (b₀ : TermAt E b (Ix i F y)) (r₀ : Has E (visible i F D₀ y b) w) :
    Has E (lookupAt i j F M D₀ true (below i F y b) x) w := by
  let p := s.table x₀ y₀
  let p₀ := ((p.bothWays w₀).mp ((s.unfoldPair x₀ y₀ w₀).mp h)).2
  refine p.switch.proceed (s.lookup true (s.sub y₀ b₀) x₀) w₀ p₀ b₀ r₀ ?_
  intro Y L m v a r v₀ _ a₀ f₀ t₀
  let u := s.pull r
  let z := u.matchChildren (x₀.pull r) (y₀.pull r) a₀ (b₀.pull r) v₀
  exact u.offer (rev := true) ((s.sub y₀ b₀).pull r) (x₀.pull r) v₀ a₀ f₀ (z.mp t₀)

theorem fromChildren (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h₁ : Matched E i j F M D₀ false x y w)
    (h₂ : Matched E i j F M D₀ true y x w) :
    Has E (similar i j F M D₀ x y) w := by
  let p := s.table x₀ y₀
  refine (s.unfoldPair x₀ y₀ w₀).mpr ((p.bothWays w₀).mpr
    ⟨p.write w₀ ?_,p.switch.write w₀ ?_⟩)
  · intro Y L m v a r v₀ z a₀ u₀
    let u := s.pull r
    refine u.seek (rev := false) (u.sub (x₀.pull r) a₀) (y₀.pull r) v₀
      ((p.pull r).any a₀) (h₁ r v₀ z a₀ u₀) ?_
    intro Z K n t b e t₀ _ b₀ f₀ e₀
    let r' := r.comp e
    let w := (s.pull r').matchChildren (x₀.pull r') (y₀.pull r') (a₀.pull e) b₀ t₀
    exact (p.pull r').chooseAt t₀ (a₀.pull e) b₀ f₀ (w.mpr e₀)
  · intro Y L m v b r v₀ z b₀ u₀
    let u := s.pull r
    refine u.seek (rev := true) (u.sub (y₀.pull r) b₀) (x₀.pull r) v₀
      ((p.pull r).switch.any b₀) (h₂ r v₀ z b₀ u₀) ?_
    intro Z K n t a e t₀ _ a₀ f₀ e₀
    let r' := r.comp e
    let w := (s.pull r').matchChildren (x₀.pull r') (y₀.pull r') a₀ (b₀.pull e) t₀
    exact (p.pull r').switch.chooseAt t₀ (b₀.pull e) a₀ f₀ (w.mpr e₀)

theorem criterion (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔
    Matched E i j F M D₀ false x y w ∧ Matched E i j F M D₀ true y x w := by
  refine ⟨fun q => ⟨?_,?_⟩,fun q => s.fromChildren x₀ y₀ w₀ q.1 q.2⟩
  · intro Y L m v a r v₀ z a₀ u₀
    exact (s.pull r).forward (x₀.pull r) (y₀.pull r) v₀
      ((s.similarAt x₀ y₀).move r (w₀.pull r) v₀ z (q.pull r)) a₀ u₀
  · intro Y L m v b r v₀ z b₀ u₀
    exact (s.pull r).backward (x₀.pull r) (y₀.pull r) v₀
      ((s.similarAt x₀ y₀).move r (w₀.pull r) v₀ z (q.pull r)) b₀ u₀

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 逐实际孩子的名字归纳。对象域内以 Π 量化位置，证明的归纳假设能对
    此后才在新语境中给出的位置以及新选指标反复使用。 -/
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

variable {J : Predicate X} {H : Grid X}

theorem Valid.convert (h : Form E F (i+1)) (p : Valid E i l F J)
    (k : Form E I i) (s : TermAt E f (line I F)) (v₀ : TermAt E g (line I (Name i F)))
    (r₀ : Hypotheses E J I g) :
    Hypotheses E J (Ix i F (node i F I f g)) (child i F (node i F I f g)) := by
  intro Y L m u r u₀
  let w := h.wk r
  let a₀ := u₀.conv ((sizeBeta h k s v₀).pull r)
  let z := make h k s v₀
  let t₀ := (children h z).conv (funEq (size h z) (sizeBeta h k s v₀) (names h).same)
  let x₀ := use (k.wk r) (names w) (v₀.pull r) a₀
  let y₀ := use (k.wk r) (names w) (t₀.pull r) a₀
  let e₀ := arrowEq (k.wk r) (names w) ((childBeta h k s v₀).rev.pull r) a₀ a₀.same
  exact (r₀ r a₀).byEq ((p.pull r).compare w x₀ y₀ e₀)

theorem descendants (h : Form E F (i+1)) (p : Valid E i l F J)
    (x₀ : TermAt E x (Name i F))
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) →
      Hypotheses L (J ∘ m) (Ix i (F ∘ m) y) (child i (F ∘ m) y) →
      Able L (onName (J ∘ m) y)) : Able E (onName J x) := by
  refine induction h p x₀ ?_
  intro Y L m I f g r k u₀ v₀ p₀
  exact step r (make (h.wk r) k u₀ v₀) ((p.pull r).convert (h.wk r) k u₀ v₀ p₀)

def throughout (M : Room X) (H : Grid X) : Predicate X :=
  fun q y => pi (M.pt q) (H q y)

def Earlier (E : Base X) (i : Nat) (F : Obj X) (M : Room X) (x : Obj X)
    (H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄, Arrow L E m →
    Here L (M.to m) w → TermAt L a (Ix i (F ∘ m) (x ∘ m)) →
    Has L (Place.right (H ∘ m) (below i (F ∘ m) (x ∘ m) a)) w

theorem Earlier.pull (p : Earlier E i F M x H) (r : Arrow L E m) :
    Earlier L i (F ∘ m) (M.to m) (x ∘ m) (H ∘ m) :=
  fun ⦃_ _ _ _ _⦄ e => p (r.comp e)

theorem openMotive (h : Form E F (i+1)) (s : Site E j M)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
      TermAt L y (Name i (F ∘ m)) → Fits L (M.to m) l (Place.right (H ∘ m) y)) (x₀ : TermAt E x (Name i F))
    (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
      Earlier L i (F ∘ m) (M.to m) y (H ∘ m) →
      Has L (Place.right (H ∘ m) y) v) :
    Has E (Place.right H x) w := by
  have r₀ : Valid E i (max j l) F (throughout M H) := by
    intro Y L m y r y₀
    let v₀ := s.pull r
    exact makePi v₀.points (inside v₀ (p r y₀))
  refine Able.atPoint s.points (inside s (p (Arrow.refl E) x₀)) (descendants h r₀ x₀ ?_) w₀
  intro Y L m y r y₀ ih
  let q := s.pull r
  let a₀ := q.points
  let e := r.comp a₀.drop
  refine Able.all a₀ (inside q (p r y₀)) (step e (y₀.pull a₀.drop) a₀.var ?_)
  intro Z K n v a b₀ z₀ u₀
  let c := e.comp b₀
  let k := a₀.drop.comp b₀
  let h' := h.wk c
  let x' := y₀.pull k
  let t₀ := use (size h' x') (names h') (children h' x') u₀
  exact Able.atPoint (s.points.wk c) (inside (s.pull c) (p c t₀)) (ih k u₀) z₀

theorem everyWorld (h : Form E F (i+1)) (s : Site E j M)
    (p : Batch E M (i+1) l (Name i F) H) (x₀ : TermAt E x (Name i F))
    (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
      Earlier L i (F ∘ m) (M.to m) y (H ∘ m) →
      Has L (Place.right (H ∘ m) y) v) :
    Has E (Place.right H x) w :=
  openMotive h s (H := H) (fun r y₀ => (p.item r y₀).typed) x₀ w₀ step

end VTree

end IIR.Mahlo

end

section
/-! 同名的自反性在所有位置按左树归纳。任一名字的实有孩子在守卫已答后是其成员。 -/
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

variable {R₀ : Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

def diagonal (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  fun q x => similar i j F M D (hold x) (hold x) q

theorem diagonalBatch :
    Batch E M (i+1) j (Name i F) (diagonal i j F M D₀) :=
  ⟨s.namesTy,fun r z => (s.pull r).similarAt z z⟩

theorem selfStep (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (diagonal i j F M D₀)) :
    Has E (similar i j F M D₀ x x) w := by
  refine s.fromChildren x₀ x₀ w₀ ?_ ?_
  · intro Y L m v a r v₀ _ a₀ k₀
    let z := x₀.pull r
    let u := s.pull r
    exact u.offer (rev := false) (u.sub z a₀) z v₀ a₀ k₀ (p r v₀ a₀)
  · intro Y L m v a r v₀ _ a₀ k₀
    let z := x₀.pull r
    let u := s.pull r
    exact u.offer (rev := true) (u.sub z a₀) z v₀ a₀ k₀ (p r v₀ a₀)

theorem self (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x x) w :=
  everyWorld s.syntaxTy s.site s.diagonalBatch x₀ w₀
    fun r y₀ v₀ h => (s.pull r).selfStep y₀ v₀ h

theorem given (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a (Ix i F x)) (r₀ : Has E (visible i F D₀ x a) w) :
    Has E (member i j F M D₀ (below i F x a) x) w :=
  s.offer (rev := false) (s.sub x₀ a₀) x₀ w₀ a₀ r₀ (s.self (s.sub x₀ a₀) w₀)

theorem byMember (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (r₀ : Fixed E M l R₀)
    (h : Has E (member i j F M D₀ x y) w)
    (u₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      TermAt L b (Ix i (F ∘ m) (y ∘ m)) →
      Has L (visible i (F ∘ m) (D₀ ∘ m) (y ∘ m) b) v →
      Has L (similar i j (F ∘ m) (M.to m) (D₀ ∘ m) (x ∘ m)
        (below i (F ∘ m) (y ∘ m) b)) v → Has L (R₀ ∘ m) v) : Has E R₀ w :=
  s.seek (rev := false) x₀ y₀ w₀ r₀ h u₀

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 同名的对称性。保持原矩阵中的递归方向，到达真实左右孩子时才用归纳假设。 -/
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

variable {R₀ : Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

def exchangeRow (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) : Grid X :=
  fun q y => arrowTo j M (similar i j F M D x (hold y))
      (similar i j F M D (hold y) x) q

def invertRows (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  fun q x => gather (Name i F) (exchangeRow i j F M D (hold x)) q

theorem exchangeAt (x₀ : TermAt E x (Name i F)) :
    Batch E M (i+1) j (Name i F) (exchangeRow i j F M D₀ x) :=
  ⟨s.namesTy,fun r y₀ =>
    let u := s.pull r
    let z := x₀.pull r
    u.site.arrow (u.similarAt z y₀) (u.similarAt y₀ z)⟩

theorem invertAt :
    Batch E M (i+1) (max (i+1) j) (Name i F) (invertRows i j F M D₀) :=
  ⟨s.namesTy,fun r y₀ => ((s.pull r).exchangeAt y₀).valid (s.site.pull r)⟩

theorem useSwap (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (u₀ : Has E (Place.right (invertRows i j F M D₀) x) w)
    (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w :=
  s.site.arrive (s.similarAt x₀ y₀) (s.similarAt y₀ x₀) w₀
    ((s.exchangeAt x₀).apply w₀ u₀ y₀) h

theorem swapAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Earlier E i F M x (invertRows i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w := by
  let k := (s.criterion x₀ y₀ w₀).mp h
  refine s.fromChildren y₀ x₀ w₀ ?_ ?_
  · intro Y L m v b r v₀ z b₀ g₀
    let u := s.pull r
    let c := u.sub (y₀.pull r) b₀
    refine u.seek (rev := true) c (x₀.pull r) v₀ (u.lookup false c (x₀.pull r))
      (k.2 r v₀ z b₀ g₀) ?_
    intro Z K n t a e t₀ _ a₀ f₀ h₀
    let r' := r.comp e
    let d' := s.pull r'
    let b' := c.pull e
    let x' := x₀.pull r'
    let j' := d'.useSwap (d'.sub x' a₀) b' t₀ (p r' t₀ a₀) h₀
    exact d'.offer (rev := false) b' x' t₀ a₀ f₀ j'
  · intro Y L m v a r v₀ z a₀ g₀
    let u := s.pull r
    let c := u.sub (x₀.pull r) a₀
    refine u.seek (rev := false) c (y₀.pull r) v₀ (u.lookup true c (y₀.pull r))
      (k.1 r v₀ z a₀ g₀) ?_
    intro Z K n t b e t₀ _ b₀ f₀ h₀
    let r' := r.comp e
    let d' := s.pull r'
    let a' := c.pull e
    let y' := y₀.pull r'
    let j' := d'.useSwap a' (d'.sub y' b₀) t₀ (p r' t₀ (a₀.pull e)) h₀
    exact d'.offer (rev := true) a' y' t₀ b₀ f₀ j'

theorem exchangeStep (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (invertRows i j F M D₀)) :
    Has E (Place.right (invertRows i j F M D₀) x) w := by
  refine (s.exchangeAt x₀).bring w₀ ?_
  intro Y L m y r y₀
  let c := s.pull r
  let t₀ := x₀.pull r
  refine c.site.produce (c.similarAt t₀ y₀) (c.similarAt y₀ t₀) (w₀.pull r) ?_
  intro Z K n v e v₀ _ h
  let r' := r.comp e
  exact (s.pull r').swapAt (x₀.pull r') (y₀.pull e) v₀ (p.pull r') h

theorem sym (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w) :
    Has E (similar i j F M D₀ y x) w := by
  refine s.useSwap x₀ y₀ w₀ (everyWorld s.syntaxTy s.site s.invertAt x₀ w₀ ?_) h
  intro Y L m v w r v₀ c₀ e₀
  exact (s.pull r).exchangeStep v₀ c₀ e₀

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 各取同向的成员关系作外延性判据。见证只进入对方树的成员公式，
    尚不需跨环境的一致选择或整个世界上的共同匹配函数。 -/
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

variable {R₀ : Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem inverseMember (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (member i j F M D₀ x y) w) :
    Has E (lookupAt i j F M D₀ true x y) w := by
  refine s.byMember x₀ y₀ w₀ (s.lookup true x₀ y₀) h ?_
  intro Y L m v b r v₀ _ b₀ f₀ k₀
  let d := s.pull r
  let h' := d.sym (x₀.pull r) (d.sub (y₀.pull r) b₀) v₀ k₀
  exact d.offer (rev := true) (x₀.pull r) (y₀.pull r) v₀ b₀ f₀ h'

theorem byExtent (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Matched E i j F M D₀ false x y w)
    (q : Matched E i j F M D₀ false y x w) : Has E (similar i j F M D₀ x y) w := by
  refine s.fromChildren x₀ y₀ w₀ p ?_
  intro Y L m v b r v₀ u₀ b₀ f₀
  let d := s.pull r
  exact d.inverseMember (d.sub (y₀.pull r) b₀) (x₀.pull r) v₀ (q r v₀ u₀ b₀ f₀)

theorem meaning (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔
      Matched E i j F M D₀ false x y w ∧ Matched E i j F M D₀ false y x w :=
  ⟨fun h => ⟨((s.criterion x₀ y₀ w₀).mp h).1,
    ((s.criterion y₀ x₀ w₀).mp (s.sym x₀ y₀ w₀ h)).1⟩,
    fun h => s.byExtent x₀ y₀ w₀ h.1 h.2⟩

def triangle (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y z w : Obj X) :=
  line (atW (similar i j F M D x y) w)
    (line (atW (similar i j F M D x z) w) (atW (similar i j F M D y z) w))
def wedge (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y w : Obj X) :=
  prod (Name i F)
    (triangle i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next x) (next y) Prod.snd (next w))
def allTwo (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x w : Obj X) :=
  prod (Name i F) (wedge i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next x) Prod.snd (next w))
def triangles (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  fun q x w => allTwo i j F M D (hold x) (hold w) q

theorem triangleAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w) :
    Form E (triangle i j F M D₀ x y z w) j :=
  (funSpace ((s.similarAt x₀ y₀).typed.use w₀)
    (funSpace ((s.similarAt x₀ z₀).typed.use w₀)
      ((s.similarAt y₀ z₀).typed.use w₀))).level (by omega)

theorem wedgeAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Form E (wedge i j F M D₀ x y w) (max (i+1) j) := by
  let r := s.namesTy.drop
  exact makePi s.namesTy ((s.pull r).triangleAt (x₀.pull r) (y₀.pull r) s.namesTy.var (w₀.pull r))

theorem trianglesAt (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Form E (atW (Place.right (triangles i j F M D₀) x) w) (max (i+1) j) := by
  let r := s.namesTy.drop
  exact (makePi s.namesTy ((s.pull r).wedgeAt (x₀.pull r) s.namesTy.var
    (w₀.pull r))).level (by omega)

theorem useTriangle (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Has E (Place.right (triangles i j F M D₀) x) w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Has E (similar i j F M D₀ y z) w := by
  let n := s.namesTy
  let r := n.drop
  let u := s.pull r
  let a := x₀.pull r
  let b := y₀.pull r
  let d := w₀.pull r
  let q := Able.atPoint n (u.wedgeAt a n.var d) p y₀
  let c := Able.atPoint n (u.triangleAt a b n.var d) q z₀
  let e := (s.similarAt x₀ z₀).typed.use w₀
  let f := (s.similarAt y₀ z₀).typed.use w₀
  exact (Able.arg c ((s.similarAt x₀ y₀).typed.use w₀) (funSpace e f) h).arg e f k

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 按中间名字归纳，保持两遍真实见证。第一遍访问的孩子正是第二遍归纳的载体。 -/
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

variable {R₀ : Row X}
namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem matchHere (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w)
    (b₀ : TermAt E b (Ix i F y)) (g₀ : Has E (visible i F D₀ y b) w) :
    Has E (member i j F M D₀ (below i F y b) z) w := by
  let c₀ := s.sub y₀ b₀
  let q := s.memberAt c₀ z₀
  refine s.seek (rev := true) c₀ x₀ w₀ q (s.backward x₀ y₀ w₀ h b₀ g₀) ?_
  intro Y L m v a r v₀ l₀ a₀ t₀ e₀
  let d := s.pull r
  let e := d.sub (x₀.pull r) a₀
  let z' := z₀.pull r
  let k' := (s.similarAt x₀ z₀).move r (w₀.pull r) v₀ l₀ (k.pull r)
  let h' := d.forward (x₀.pull r) z' v₀ k' a₀ t₀
  refine d.byMember e z' v₀ (q.pull r) h' ?_
  intro Z K n u c l u₀ e' c' g' f'
  let r' := r.comp l
  let d' := s.pull r'
  let j' := z₀.pull r'
  let y' := c₀.pull r'
  let a' := e.pull l
  let h₁ := (d.similarAt e (c₀.pull r)).move l (v₀.pull l) u₀ e' (e₀.pull l)
  let h₂ := d'.useTriangle a' y' (d'.sub j' c') u₀ (p r' u₀ (a₀.pull l)) h₁ f'
  exact d'.offer (rev := false) y' j' u₀ c' g' h₂

theorem viaMiddle (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀))
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Matched E i j F M D₀ false y z w := by
  intro Y L m v b r v₀ n b₀ g₀
  let h' := (s.similarAt x₀ y₀).move r (w₀.pull r) v₀ n (h.pull r)
  let k' := (s.similarAt x₀ z₀).move r (w₀.pull r) v₀ n (k.pull r)
  exact (s.pull r).matchHere (x₀.pull r) (y₀.pull r) (z₀.pull r) v₀
    (p.pull r) h' k' b₀ g₀

theorem checkedHere (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀)) :
    Able E (triangle i j F M D₀ x y z w) := by
  let c := (s.similarAt x₀ y₀).typed.use w₀
  let d := (s.similarAt x₀ z₀).typed.use w₀
  let e := (s.similarAt y₀ z₀).typed.use w₀
  refine assumeAt c (funSpace d e) ?_
  intro Y L m r h
  refine assumeAt (d.wk r) (e.wk r) ?_
  intro Z K n t k
  let r' := r.comp t
  let u := s.pull r'
  let x' := x₀.pull r'
  let y' := y₀.pull r'
  let z' := z₀.pull r'
  let w' := w₀.pull r'
  exact u.byExtent y' z' w' (u.viaMiddle x' y' z' w' (p.pull r') (h.pull t) k)
    (u.viaMiddle x' z' y' w' (p.pull r') k (h.pull t))

theorem wedgeStep (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (p : Earlier E i F M x (triangles i j F M D₀)) :
    Able E (wedge i j F M D₀ x y w) := by
  let r := s.namesTy.drop
  let u := s.pull r
  let x' := x₀.pull r
  let y' := y₀.pull r
  let w' := w₀.pull r
  exact Able.all s.namesTy (u.triangleAt x' y' s.namesTy.var w')
    (u.checkedHere x' y' s.namesTy.var w' (p.pull r))

theorem checkStep (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (p : Earlier E i F M x (triangles i j F M D₀)) :
    Has E (Place.right (triangles i j F M D₀) x) w := by
  let r := s.namesTy.drop
  let u := s.pull r
  let x' := x₀.pull r
  let w' := w₀.pull r
  exact Able.all s.namesTy (u.wedgeAt x' s.namesTy.var w')
    (u.wedgeStep x' s.namesTy.var w' (p.pull r))

theorem middle (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ x z) w) :
    Has E (similar i j F M D₀ y z) w := by
  refine s.useTriangle x₀ y₀ z₀ w₀ (openMotive s.syntaxTy s.site (l := max (i+1) j)
    (H := triangles i j F M D₀) ?_ x₀ w₀ ?_) h k
  · intro Y L m a r a₀ Z K n v e v₀
    exact (s.pull (r.comp e)).trianglesAt (a₀.pull e) v₀
  · intro Y L m a v r a₀ v₀ e₀
    exact (s.pull r).checkStep a₀ v₀ e₀

theorem trans (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (similar i j F M D₀ y z) w) :
    Has E (similar i j F M D₀ x z) w :=
  s.middle y₀ x₀ z₀ w₀ (s.sym x₀ y₀ w₀ h) k

end Sense
end VTree

end IIR.Mahlo

end
