import IIR.Universes.Part07

set_option autoImplicit false

section
/-! W 的两项投影在任意实参处按原判断计算。第二项的类型依赖第一项。
    用同时换元搬运该依赖，不将命题等式当作转换。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace Grove

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p

theorem moveTop (u₀ : TermAt E u (cargo i A B)) (v₀ : TermAt E v (cargo i A B))
    (c₀ : EqAt E u v (cargo i A B)) :
    EqAt E (top i A B u) (top i A B v) A := by
  let r := p.incoming
  exact sameBody r (p.base.wk r.drop) ((p.pull r.drop).root r.var) u₀ v₀ c₀

theorem moveDown (u₀ : TermAt E u (cargo i A B)) (v₀ : TermAt E v (cargo i A B))
    (c₀ : EqAt E u v (cargo i A B)) :
    EqAt E (down i A B u) (down i A B v) (branch i A B (top i A B u)) := by
  let r := p.incoming
  let k := p.pull r.drop
  exact sameBody r (k.domain (k.root r.var)) (k.below r.var) u₀ v₀ c₀

section
variable (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
include a₀ b₀
local notation "M" => make i A B a b
local notation "Tree" => sup i A B a b

theorem headingBeta : EqAt E (headAt i A B Tree) a A :=
  (p.moveTop (p.projection (p.cons a₀ b₀)) (p.packed a₀ b₀)
    (p.projectionBeta a₀ b₀)).thenEq (p.pair.beta₁ a₀ (p.packAt a₀ b₀))

theorem unpackChild : EqAt E (down i A B M) b (branch i A B a) := by
  let c := p.pair
  let y := p.packed a₀ b₀
  let s := (reflChange (Arrow.refl E)).more p.base a₀
    (p.root y) (c.beta₁ a₀ (p.packAt a₀ b₀)).rev
  let t' := s.more c.tail (p.packAt a₀ b₀) (c.right y)
    (c.beta₂ a₀ (p.packAt a₀ b₀)).rev
  let q := p.pull (p.base.drop.comp c.tail.drop)
  let r := p.base.var.pull c.tail.drop
  let e' := slotEq q.decoder q.base q.fibers r
  let j' := fieldPair q.decoder (q.field r)
  let z₀ := t'.onValue (q.domain r) (j'.left (c.tail.var.conv e'))
  exact z₀.rev.thenEq ((fieldPair p.decoder (p.field a₀)).beta₁ b₀
    (nilAt p.decoder (p.field a₀) b₀))

theorem lowerBeta :
    EqAt E (lower i A B Tree) b (branch i A B a) := by
  let q := p.moveDown (p.projection (p.cons a₀ b₀)) (p.packed a₀ b₀)
    (p.projectionBeta a₀ b₀)
  let d₀ := sameFill p.base p.second (p.heading (p.cons a₀ b₀)) a₀ (p.headingBeta a₀ b₀)
  exact (q.conv d₀).thenEq (p.unpackChild a₀ b₀)
end
end FamilyOf

end Grove

end IIR.Mahlo

end

section
/-! 上提小指标并扩展分枝函数，两个复合均为原判断等式。
    在任意大指标输入处先用单位型唯一性与 Σ 的重构律。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

theorem expandFun (h : Form E A i) (k : Form E B j) (p : TermAt E f (line A B)) :
    EqAt E (abs (act (next f) Prod.snd)) f (line A B) := by
  intro Γ x r
  have m := h.fresh r
  let z := h.wk h.drop
  let e := k.wk h.drop
  have o := (p.sub (E.proj r (h.has r))).sym
  have v₀ := (Deriv.app o (h.var.has m)).conv ((e.wk z.drop).sub (z.visit m h.var))
  change Deriv (.tm _ (.app _ _) (.app _ (bound Γ.length (atΓ Γ A x :: Γ).length)) _) at v₀
  rw [newest] at v₀
  exact (Deriv.lam (h.has r) (e.has m) v₀).trans (p.has r).eta

theorem recover (h : Form E A i) (s : TermAt E x (pad i j A)) :
    EqAt E (up i j A (forget i j A x)) x (pad i j A) := by
  let k := constant h (one _ j)
  let z := proj₁ h k s
  let t := proj₂ h k s
  let e := constBeta h z (one _ j)
  let u₀ := (t.conv e)
  let e' := ((unique E j).arg u₀).eq
  let c := (one E j)
  let v := pairOf (h.wk c.drop) (one _ j) (z.pull c.drop) c.var
  let w := sameBody c ((timesForm h c).wk c.drop) v (Script.sole _ j) u₀ e'.rev
  exact w.thenEq ((((etaLaw E i j).arg h).arg k).arg s).eq

def spread (i j : Nat) (A f : Obj X) : Obj X :=
  abs (act (next f) (forget i j (next A) Prod.snd))
def restrict (i j : Nat) (A f : Obj X) : Obj X :=
  abs (act (next f) (up i j (next A) Prod.snd))

theorem spreadAt (h : Form E A i) (k : Form E B l) (s : TermAt E f (line A B)) :
    TermAt E (spread i j A f) (line (pad i j A) B) := by
  let q := timesForm h (one E j)
  exact funLam q k (use (h.wk q.drop) (k.wk q.drop) (s.pull q.drop)
    (project (h.wk q.drop) (one _ j) q.var))

theorem restrictAt (h : Form E A i) (k : Form E B l)
    (s : TermAt E f (line (pad i j A) B)) : TermAt E (restrict i j A f) (line A B) := by
  let q := timesForm h (one E j)
  exact funLam h k (use (q.wk h.drop) (k.wk h.drop)
    (s.pull h.drop) (Place.Registry.plus (j := j) (h.wk h.drop) h.var))
end VTree

end IIR.Mahlo

end

section
/-! 小分枝和上提后的分枝之间的计算可在任意开项处使用。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable (h : Form E A i) (k : Form E B l)
include h k

theorem spreadBeta (s : TermAt E f (line A B)) (t₀ : TermAt E t (pad i j A)) :
    EqAt E (act (spread i j A f) t) (act f (forget i j A t)) B := by
  let q := timesForm h (one E j)
  exact Script.beta q (k.wk q.drop) (use (h.wk q.drop) (k.wk q.drop) (s.pull q.drop)
    (project (h.wk q.drop) (one _ j) q.var)) t₀

theorem restrictBeta (s : TermAt E f (line (pad i j A) B)) (t₀ : TermAt E t A) :
    EqAt E (act (restrict i j A f) t) (act f (up i j A t)) B := by
  let q := timesForm h (one E j)
  exact Script.beta h (k.wk h.drop) (use (q.wk h.drop) (k.wk h.drop)
    (s.pull h.drop) (Place.Registry.plus (j := j) (h.wk h.drop) h.var)) t₀

theorem upDown (s : TermAt E f (line (pad i j A) B)) :
    EqAt E (spread i j A (restrict i j A f)) f (line (pad i j A) B) := by
  let u₀ := timesForm h (one E j)
  let r := u₀.drop
  let a₀ := h.wk r
  let b₀ := k.wk r
  let t₀ := project a₀ (one _ j) u₀.var
  let p := s.pull r
  let w := restrictBeta a₀ b₀ p t₀
  let z := arrowEq (u₀.wk r) b₀ p.same
    (Place.Registry.plus (j := j) a₀ t₀) (recover a₀ u₀.var)
  exact (lamEq u₀ b₀ (w.thenEq z)).thenEq (expandFun u₀ k s)

theorem downUp (s : TermAt E f (line A B)) :
    EqAt E (restrict i j A (spread i j A f)) f (line A B) := by
  let r := h.drop
  let a₀ := h.wk r
  let b₀ := k.wk r
  let t₀ := Place.Registry.plus (j := j) a₀ h.var
  let p := s.pull r
  let w := spreadBeta a₀ b₀ p t₀
  let z := arrowEq a₀ b₀ p.same (project a₀ (one _ j) t₀) (retract a₀ h.var)
  exact (lamEq h b₀ (w.thenEq z)).thenEq (expandFun h k s)
end VTree

end IIR.Mahlo

end

section
/-! 名字取 W，标签由任意小指标 I 和一个 I→F 的守卫族组成。
    子树的实际公开指标为 I，内部实现按单位分量提升一层。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

def details (F : Obj X) : Family X := line Prod.snd (next F)
def label (i : Nat) (F : Obj X) := sumOf (i+1) (hold (U i)) (abs (details F))
def classOf (i : Nat) (F a : Obj X) := Grove.fst (i+1) (hold (U i)) (details F) a
def guardAt (i : Nat) (F a : Obj X) := Grove.snd (i+1) (hold (U i)) (details F) a
def tag (i : Nat) (F I f : Obj X) := Grove.link (i+1) (hold (U i)) (details F) I f
def span (i : Nat) (F : Obj X) := abs (pad i (i+1) (classOf i (next F) Prod.snd))
def Name (i : Nat) (F : Obj X) := treeOf (i+1) (label i F) (span i F)

def raw (i : Nat) (F a b : Obj X) :=
  Grove.sup (i+1) (label i F) (span i F) a b
def root (i : Nat) (F x : Obj X) := Grove.headAt (i+1) (label i F) (span i F) x
def tail (i : Nat) (F x : Obj X) := Grove.lower (i+1) (label i F) (span i F) x

def Ix (i : Nat) (F x : Obj X) := classOf i F (root i F x)
def gate (i : Nat) (F x : Obj X) := guardAt i F (root i F x)
def child (i : Nat) (F x : Obj X) := restrict i (i+1) (Ix i F x) (tail i F x)
def node (i : Nat) (F I f g : Obj X) := raw i F (tag i F I f) (spread i (i+1) I g)
def rejoin (i : Nat) (F x : Obj X) := node i F (Ix i F x) (gate i F x) (child i F x)

variable {I : Obj X}

theorem tags (h : Form E F (i+1)) :
    Grove.Pairing E (i+1) (label i F) (hold (U i)) (details F) := by
  let u₀ := univ E i
  let b₀ := (funSpace u₀.var (h.wk u₀.drop)).level
    (Nat.max_eq_right (Nat.le_succ i))
  let h₀ := (sumForm u₀ (chooseType u₀ b₀)).level (Nat.max_self _)
  exact ⟨h₀,u₀,b₀,h₀.same⟩

theorem arity (h : Form E F (i+1)) (t₀ : TermAt E a (label i F)) :
    Form E (classOf i F a) i := (tags h).left t₀
theorem gateAt (h : Form E F (i+1)) (t₀ : TermAt E a (label i F)) :
    TermAt E (guardAt i F a) (line (classOf i F a) F) :=
  (tags h).right t₀

theorem spine (h : Form E F (i+1)) :
    Grove.FamilyOf E (i+1) (label i F) (span i F) := by
  let q := (tags h).total
  exact ⟨q,chooseType q ((timesForm (arity (h.wk q.drop) q.var) (one _ (i+1))).level
    (Nat.max_eq_right (Nat.le_succ i)))⟩

theorem spanBeta (h : Form E F (i+1)) (t₀ : TermAt E a (label i F)) :
    Same E (act (span i F) a) (pad i (i+1) (classOf i F a)) (i+1) := by
  let q := (tags h).total
  exact letType q ((timesForm (arity (h.wk q.drop) q.var) (one _ (i+1))).level
    (Nat.max_eq_right (Nat.le_succ i))) t₀

theorem names (h : Form E F (i+1)) : Form E (Name i F) (i+1) := (spine h).tree

theorem size (h : Form E F (i+1)) (s : TermAt E x (Name i F)) :
    Form E (Ix i F x) i :=
  arity h ((spine h).heading s)

theorem gates (h : Form E F (i+1)) (s : TermAt E x (Name i F)) :
    TermAt E (gate i F x) (line (Ix i F x) F) :=
  gateAt h ((spine h).heading s)

theorem tailAt (h : Form E F (i+1)) (s : TermAt E x (Name i F)) :
    TermAt E (tail i F x) (line (pad i (i+1) (Ix i F x)) (Name i F)) :=
  ((spine h).familyBelow s).conv
    (funEq ((spine h).field ((spine h).heading s))
      (spanBeta h ((spine h).heading s)) (names h).same)

theorem children (h : Form E F (i+1)) (s : TermAt E x (Name i F)) :
    TermAt E (child i F x) (line (Ix i F x) (Name i F)) :=
  restrictAt (size h s) (names h) (tailAt h s)

end VTree

end IIR.Mahlo

end

section
/-! 由真实小族给出名字，并在任意变量输入上取回指标、守卫与孩子。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

theorem branchType (h : Form E F (i+1)) (t₀ : TermAt E a (label i F)) :
    Same E (Grove.branch (i+1) (label i F) (span i F) a)
      (line (pad i (i+1) (classOf i F a)) (Name i F)) (i+1) := by
  have z₀ := funEq ((spine h).field t₀) (spanBeta h t₀) (names h).same
  rw [Nat.max_self] at z₀
  exact z₀

theorem changeArity (h : Form E F (i+1)) (u₀ : Form E A i) (v₀ : Form E B i)
    (e₀ : Same E A B i) :
    Same E (line (pad i (i+1) A) (Name i F))
      (line (pad i (i+1) B) (Name i F)) (i+1) := by
  let z := univ E i
  let p := (timesForm z.var (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ i))
  exact sameFill z ((funSpace p ((names h).wk z.drop)).level (Nat.max_self _)) u₀ v₀ e₀

section
variable (h : Form E F (i+1)) (k : Form E I i) (s : TermAt E f (line I F))
variable (v₀ : TermAt E g (line I (Name i F)))
include h k s

theorem tagAt : TermAt E (tag i F I f) (label i F) := (tags h).join k s

theorem tagBeta : Same E (classOf i F (tag i F I f)) I i := (tags h).beta₁ k s

theorem tagGuard : EqAt E (guardAt i F (tag i F I f)) f (line I F) := (tags h).beta₂ k s

include v₀

theorem lifted :
    TermAt E (spread i (i+1) I g)
      (Grove.branch (i+1) (label i F) (span i F) (tag i F I f)) := by
  let c := tagAt h k s
  let z₀ := (branchType h c).thenEq (changeArity h (arity h c) k (tagBeta h k s))
  exact (spreadAt k (names h) v₀).conv z₀.rev

theorem make : TermAt E (node i F I f g) (Name i F) :=
  (spine h).cons (tagAt h k s) (lifted h k s v₀)

theorem rootBeta : EqAt E (root i F (node i F I f g)) (tag i F I f) (label i F) :=
  (spine h).headingBeta (tagAt h k s) (lifted h k s v₀)

theorem sizeBeta : Same E (Ix i F (node i F I f g)) I i := by
  let p := (tags h).total
  let b₀ := (spine h).heading (make h k s v₀)
  exact (sameFill p (arity (h.wk p.drop) p.var) b₀ (tagAt h k s)
    (rootBeta h k s v₀)).thenEq (tagBeta h k s)

theorem gatesBeta : EqAt E (gate i F (node i F I f g)) f (line I F) := by
  let p := (tags h).total
  let b₀ := (spine h).heading (make h k s v₀)
  let q := h.wk p.drop
  let f' := funSpace (arity q p.var) q
  let t' := sameBody p f' (gateAt q p.var) b₀ (tagAt h k s) (rootBeta h k s v₀)
  let u' := funEq (size h (make h k s v₀)) (sizeBeta h k s v₀) h.same
  exact (t'.conv u').thenEq (tagGuard h k s)

theorem tailBeta :
    EqAt E (tail i F (node i F I f g)) (spread i (i+1) I g)
      (line (pad i (i+1) I) (Name i F)) := by
  let c := tagAt h k s
  let z₀ := (branchType h c).thenEq (changeArity h (arity h c) k (tagBeta h k s))
  exact ((spine h).lowerBeta c (lifted h k s v₀)).conv z₀

theorem childBeta : EqAt E (child i F (node i F I f g)) g (line I (Name i F)) := by
  let q := univ E i
  let u' := size h (make h k s v₀)
  let v' := sizeBeta h k s v₀
  let j₀ := (Grove.reflChange (Arrow.refl E)).more q k u' v'.rev
  let d₀ := funSpace (timesForm q.var (one _ (i+1))) ((names h).wk q.drop)
  let c := j₀.more d₀ (spreadAt k (names h) v₀) (tailAt h (make h k s v₀))
    (tailBeta h k s v₀).rev
  let z := q.drop.comp d₀.drop
  let r := restrictAt (q.var.pull d₀.drop) ((names h).wk z) d₀.var
  let u := c.onValue (funSpace (q.var.pull d₀.drop) ((names h).wk z)) r
  exact u.rev.thenEq (downUp k (names h) v₀)
end

end VTree

end IIR.Mahlo

end

section
/-! 任何 W 原构造子均可换回配有实际小指标的 node。对任意名字有内等式重构，
    不是将 W 的 η 当作原判断等式。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

variable (h : Form E F (i+1))
include h

theorem regroup (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (node i F (classOf i F a) (guardAt i F a)
      (restrict i (i+1) (classOf i F a) b)) (raw i F a b) (Name i F) := by
  let t := arity h a₀
  let e := gateAt h a₀
  let s := spine h
  let p := b₀.conv (branchType h a₀)
  let k := restrictAt t (names h) p
  let z := (Grove.reflChange (Arrow.refl E)).more s.base a₀ (tagAt h t e)
    ((tags h).restore a₀).rev
  let w := z.more s.second b₀ (lifted h t e k)
    ((upDown t (names h) p).rev.conv (branchType h a₀).rev)
  let q := s.second.drop
  let r := s.base.drop.comp q
  exact (w.onValue (s.tree.wk r)
    ((s.pull r).cons (s.base.var.pull q) s.second.var)).rev

theorem rebuiltAt (u₀ : TermAt E x (Name i F)) :
    TermAt E (rejoin i F x) (Name i F) :=
  make h (size h u₀) (gates h u₀) (children h u₀)

theorem unwrapped (u₀ : TermAt E x (Name i F)) :
    EqAt E (rejoin i F x) (Grove.rebuilt (i+1) (label i F) (span i F) x) (Name i F) :=
  regroup h ((spine h).heading u₀) ((spine h).familyBelow u₀)

theorem repackBeta (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (rejoin i F (raw i F a b)) (raw i F a b) (Name i F) :=
  (unwrapped h ((spine h).cons a₀ b₀)).thenEq ((spine h).restoreBeta a₀ b₀)

theorem decompose (u₀ : TermAt E x (Name i F)) :
    Able E (Grove.equate (i+1) (Name i F) (rejoin i F x) x) := by
  let m := names h
  let e := idForm (m.wk m.drop) (rebuiltAt (h.wk m.drop) m.var) m.var
  refine (spine h).byConstructors e u₀ ?_
  intro Y L l a b r a₀ b₀
  let c := h.wk r
  let z := (spine c).cons a₀ b₀
  exact Grove.byRefl (names c) (rebuiltAt c z) z (repackBeta c a₀ b₀)

end VTree

end IIR.Mahlo

end

section
/-! 以实际的小指标提问的逐名归纳。假设在任意换基后的新指标上可用，
    结论用对象层的 Π 与归纳原则给出。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

abbrev Predicate (X : Type) := X → Term → Term
def onName (D : Predicate X) (x : Obj X) := Place.atW D x
def template (D : Predicate X) : Family X := fun q => D q.1 q.2

def Valid (E : Base X) (i l : Nat) (F : Obj X) (D : Predicate X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃x : Obj Y⦄,
    Arrow L E m → TermAt L x (Name i (F ∘ m)) → Form L (onName (D ∘ m) x) l

def Hypotheses (E : Base X) (D : Predicate X) (I f : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃u : Obj Y⦄,
    Arrow L E m → TermAt L u (I ∘ m) → Able L (onName (D ∘ m) (act (f ∘ m) u))

variable {J : Predicate X}

theorem Valid.pull (p : Valid E i l F J) (r : Arrow L E m) :
    Valid L i l (F ∘ m) (J ∘ m) := by
  intro Z K n u e
  exact p (r.comp e)

variable (h : Form E F (i+1)) (p : Valid E i l F J)
include h p

theorem Valid.atGeneric : Form (names h).bind (template J) l :=
  p (names h).drop (names h).var

theorem Valid.formal :
    Grove.Study E (i+1) l (label i F) (span i F) (abs (template J)) :=
  ⟨spine h,chooseType (names h) (p.atGeneric h)⟩

theorem Valid.compare (a₀ : TermAt E a (Name i F)) (b₀ : TermAt E b (Name i F))
    (c : EqAt E a b (Name i F)) :
    Same E (onName J a) (onName J b) l := sameFill (names h) (p.atGeneric h) a₀ b₀ c

theorem Valid.fetchOne (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a))
    (s : Able E (Grove.expect (span i F) a b (abs (template J))))
    (t₀ : TermAt E t (classOf i F a)) :
    Able E (onName J (act (restrict i (i+1) (classOf i F a) b) t)) := by
  let w := arity h a₀
  let t' := Place.Registry.plus (j := i+1) w t₀
  let u₀ := t'.conv (spanBeta h a₀).rev
  let f₀ := b₀.conv (branchType h a₀)
  let y₀ := use (timesForm w (one _ (i+1))) (names h) f₀ t'
  let z₀ := use w (names h) (restrictAt w (names h) f₀) t₀
  let e := restrictBeta w (names h) f₀ t₀
  let z := (p.formal h).specialize a₀ b₀ s u₀
  exact z.byEq ((letType (names h) (p.atGeneric h) y₀).thenEq (p.compare h y₀ z₀ e.rev))

theorem Valid.fetch (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a))
    (s : Able E (Grove.expect (span i F) a b (abs (template J)))) :
    Hypotheses E J (classOf i F a) (restrict i (i+1) (classOf i F a) b) := by
  intro Y L m u r t₀
  exact (p.pull r).fetchOne (h.wk r) (a₀.pull r) (b₀.pull r) (s.pull r) t₀

theorem Valid.finish (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a))
    (s : Able E (Grove.expect (span i F) a b (abs (template J))))
    (step : ∀ {I f g : Obj X}, Form E I i → TermAt E f (line I F) →
      TermAt E g (line I (Name i F)) →
      Hypotheses E J I g → Able E (onName J (node i F I f g))) :
    Able E (Grove.goal (i+1) (label i F) (span i F) (abs (template J)) a b) := by
  let u' := arity h a₀
  let v' := gateAt h a₀
  let t' := restrictAt u' (names h) (b₀.conv (branchType h a₀))
  let e' := p.compare h (make h u' v' t') ((spine h).cons a₀ b₀) (regroup h a₀ b₀)
  let z₀ := letType (names h) (p.atGeneric h) ((spine h).cons a₀ b₀)
  exact (step u' v' t' (p.fetch h a₀ b₀ s)).byEq (e'.thenEq z₀.rev)

theorem induction (u₀ : TermAt E x (Name i F))
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f g : Obj Y},
      Arrow L E m → Form L I i → TermAt L f (line I (F ∘ m)) →
      TermAt L g (line I (Name i (F ∘ m))) →
      Hypotheses L (J ∘ m) I g → Able L (onName (J ∘ m) (node i (F ∘ m) I f g))) :
    Able E (onName J x) := by
  refine Able.byEq ((p.formal h).prove u₀ ?_) (letType (names h) (p.atGeneric h) u₀)
  intro Y L m a b r a₀ b₀ rec₀
  exact (p.pull r).finish (h.wk r) a₀ b₀ rec₀ (fun u' v' t' => step r u' v' t')
end VTree

end IIR.Mahlo

end

section
/-! 在高一层把整座旧名域打成一个带恒真守卫的名字。
    这里要求已给出旧名到新名的映射，尚不约定它保持语义。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

def pack (i : Nat) (F v I f : Obj X) := node i F I (simple v) f

variable (h : Form E F (i+1))
include h
theorem Pack (s : TermAt E v F) (k : Form E I i) (p : TermAt E f (line I (Name i F))) :
    TermAt E (pack i F v I f) (Name i F) :=
  make h k (funLam k h (s.pull k.drop)) p

end VTree

end IIR.Mahlo

end

section
/-! 消去到固定类型时，原始递归假设及返回值可在普通函数类型直接用。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace Grove

def iterate (i l : Nat) (A B V : Obj X) (H : Handler X) :=
  calculate i l A B (simple V) H

def Step (E : Base X) (i : Nat) (A B V : Obj X) (H : Handler X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b t : Obj Y⦄,
    Arrow L E m → TermAt L a (A ∘ m) →
    TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
    TermAt L t (line (act (B ∘ m) a) (V ∘ m)) →
    TermAt L (applied (H ∘ m) a b t) (V ∘ m)

namespace FamilyOf
variable {H : Handler X} (p : FamilyOf E i A B) (v₀ : Form E V l)
include p v₀

theorem simpleStudy : Study E i l A B (simple V) := ⟨p, constant p.tree v₀⟩

theorem simpleNeed (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    Same E (expect B a b (simple V)) (line (act B a) V) (max i l) := by
  let h := p.field a₀
  let q := use (h.wk h.drop) (p.tree.wk h.drop) (b₀.pull h.drop) h.var
  exact piEq h h.same (constBeta (p.tree.wk h.drop) q (v₀.wk h.drop))

variable (c : Step E i A B V H)
include c

theorem runStep : Action E i A B (simple V) H := by
  intro Y L m a b t r a₀ b₀ t₀
  let q := p.pull r
  let k := v₀.wk r
  exact (c r a₀ b₀ (t₀.conv (q.simpleNeed k a₀ b₀))).conv
    (constBeta q.tree (q.cons a₀ b₀) k).rev

theorem iterates :
    TermAt E (iterate i l A B V H) (line (treeOf i A B) V) := by
  let q := p.simpleStudy v₀
  let h := p.tree
  let e := piEq h h.same (constBeta (h.wk h.drop) h.var (v₀.wk h.drop))
  exact (q.elim (q.methodThree (p.runStep v₀ c))).conv e

theorem iteratesBeta (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (act (iterate i l A B V H) (sup i A B a b))
      (applied H a b (moves (iterate i l A B V H) b)) V :=
  ((p.simpleStudy v₀).reduce (p.runStep v₀ c) a₀ b₀).conv
    (constBeta p.tree (p.cons a₀ b₀) v₀)

end FamilyOf

end Grove

end IIR.Mahlo

end

section
/-! 逐树将所有旧名字放入后一层。只要给出守卫翻译函数，不需要先选任何旧名子族。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

variable {φ : Obj X}

def revised (i : Nat) (F φ a : Obj X) :=
  Grove.moves φ (spread i (i+1) (classOf i F a) (guardAt i F a))
def transfer (i : Nat) (F O φ : Obj X) : Grove.Handler X :=
  fun q a _ t => node (i+1) O (pad i (i+1) (classOf i F (hold a)))
    (revised i F φ (hold a)) (hold t) q
def embed (i : Nat) (F O φ : Obj X) :=
  Grove.iterate (i+1) (i+2) (label i F) (span i F) (Name (i+1) O) (transfer i F O φ)

theorem compose (a₀ : Form E A i) (b₀ : Form E B j) (q : Form E V l)
    (k : TermAt E f (line B V)) (t₀ : TermAt E g (line A B)) :
    TermAt E (Grove.moves f g) (line A V) := by
  let r := a₀.drop
  exact funLam a₀ q (use (b₀.wk r) (q.wk r) (k.pull r)
    (use (a₀.wk r) (b₀.wk r) (t₀.pull r) a₀.var))

theorem composeBeta (a₀ : Form E A i) (b₀ : Form E B j) (q : Form E V l)
    (k : TermAt E f (line B V)) (t₀ : TermAt E g (line A B)) (r₀ : TermAt E t A) :
    EqAt E (act (Grove.moves f g) t) (act f (act g t)) V := by
  let r := a₀.drop
  exact Script.beta a₀ (q.wk r) (use (b₀.wk r) (q.wk r) (k.pull r)
    (use (a₀.wk r) (b₀.wk r) (t₀.pull r) a₀.var)) r₀

theorem shape (i : Nat) (F O φ a b t : Obj X) :
    Grove.applied (transfer i F O φ) a b t =
      node (i+1) O (pad i (i+1) (classOf i F a)) (revised i F φ a) t := rfl

variable (h : Form E F (i+1)) (o : Form E O (i+2)) (c : TermAt E φ (line F O))
include h o c

theorem revision (t₀ : TermAt E a (label i F)) :
    TermAt E (revised i F φ a) (line (pad i (i+1) (classOf i F a)) O) :=
  compose (timesForm (arity h t₀) (one E (i+1))) h o c
    (spreadAt (arity h t₀) h (gateAt h t₀))

theorem transferAt (a₀ : TermAt E a (label i F))
    (t₀ : TermAt E t (line (act (span i F) a) (Name (i+1) O))) :
    TermAt E (node (i+1) O (pad i (i+1) (classOf i F a)) (revised i F φ a) t)
      (Name (i+1) O) := by
  let y₀ := (timesForm (arity h a₀) (one E (i+1))).level (Nat.max_eq_right (Nat.le_succ _))
  let y₁ := funEq ((spine h).field a₀) (spanBeta h a₀) (names o).same
  exact make o y₀ (revision h o c a₀) (t₀.conv y₁)

theorem transferStep :
    Grove.Step E (i+1) (label i F) (span i F) (Name (i+1) O) (transfer i F O φ) := by
  intro Y L m a b t r a₀ _ t₀
  exact transferAt (h.wk r) (o.wk r) (c.pull r) a₀ t₀

theorem embedding :
    TermAt E (embed i F O φ) (line (Name i F) (Name (i+1) O)) :=
  (spine h).iterates (names o) (transferStep h o c)

theorem transferBeta (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (act (embed i F O φ) (raw i F a b))
      (node (i+1) O (pad i (i+1) (classOf i F a)) (revised i F φ a)
        (Grove.moves (embed i F O φ) b)) (Name (i+1) O) :=
  by
    rw [← shape i F O φ a b (Grove.moves (embed i F O φ) b)]
    exact (spine h).iteratesBeta (names o) (transferStep h o c) a₀ b₀

end VTree

end IIR.Mahlo

end
