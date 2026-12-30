import IIR.Universes.Part08

set_option autoImplicit false

section
/-! 守卫映射和名字映射分别作用在两行上，原子名的嵌入不改真实孩子的位置。
    域的层差由单位分量承接。 -/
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

def row (i : Nat) (I φ f : Obj X) := Grove.moves φ (spread i (i+1) I f)
def image (i : Nat) (O φ I f t : Obj X) :=
  node (i+1) O (pad i (i+1) I) (row i I φ f) t

variable (h : Form E F (i+1)) (o : Form E O (i+2)) (c : TermAt E φ (line F O))
include h o c

theorem rowAt (k : Form E I i) (s : TermAt E f (line I F)) :
    TermAt E (row i I φ f) (line (pad i (i+1) I) O) :=
  compose (timesForm k (one _ (i+1))) h o c (spreadAt k h s)

theorem imageAt (k : Form E I i) (s : TermAt E f (line I F))
    (t₀ : TermAt E t (line (pad i (i+1) I) (Name (i+1) O))) :
    TermAt E (image i O φ I f t) (Name (i+1) O) :=
  make o ((timesForm k (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ _)))
    (rowAt h o c k s) t₀

theorem adjust (k : Form E I i) (s : TermAt E f (line I F))
    (t₀ : TermAt E t (line (pad i (i+1) I) (Name (i+1) O))) :
    EqAt E (node (i+1) O (pad i (i+1) (classOf i F (tag i F I f)))
      (revised i F φ (tag i F I f)) t) (image i O φ I f t) (Name (i+1) O) := by
  let u₀ := univ E i
  let a₀ := tagAt h k s
  let z := (Grove.reflChange (Arrow.refl E)).more u₀ k (arity h a₀) (tagBeta h k s).rev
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

theorem mapChildren (k : Form E I i) (v₀ : TermAt E g (line I (Name i F))) :
    TermAt E (row i I (embed i F O φ) g) (line (pad i (i+1) I) (Name (i+1) O)) :=
  compose (timesForm k (one _ (i+1))) (names h) (names o)
    (embedding h o c) (spreadAt k (names h) v₀)

theorem embedNode (k : Form E I i) (s : TermAt E f (line I F))
    (v₀ : TermAt E g (line I (Name i F))) :
    EqAt E (act (embed i F O φ) (node i F I f g))
      (node (i+1) O (pad i (i+1) I) (row i I φ f) (row i I (embed i F O φ) g))
      (Name (i+1) O) :=
  (transferBeta h o c (tagAt h k s) (lifted h k s v₀)).thenEq
    (adjust h o c k s (mapChildren h o c k v₀))
end VTree

end IIR.Mahlo

end

section
/-! 大指标的任意取值落在一个小指标，反向给出该指标的提升。
    这两个实际代入都给开放判断等式。 -/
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

theorem rowBeta (h : Form E F l) (o : Form E O d) (c : TermAt E φ (line F O))
    (k : Form E I i) (s : TermAt E f (line I F)) (r : TermAt E t (pad i (i+1) I)) :
    EqAt E (act (row i I φ f) t) (act φ (act f (forget i (i+1) I t))) O := by
  let a' := spreadAt (j := i+1) k h s
  let b' := timesForm k (one _ (i+1))
  exact (composeBeta b' h o c a' r).thenEq
    (arrowEq h o c.same (use b' h a' r) (spreadBeta k h s r))

theorem rowUp (h : Form E F l) (o : Form E O d) (c : TermAt E φ (line F O))
    (k : Form E I i) (s : TermAt E f (line I F)) (r : TermAt E t I) :
    EqAt E (act (row i I φ f) (up i (i+1) I t)) (act φ (act f t)) O := by
  let t₀ := Place.Registry.plus (j := i+1) k r
  let z₀ := project k (one _ (i+1)) t₀
  let e' := arrowEq k h s.same z₀ (retract k r)
  exact (rowBeta h o c k s t₀).thenEq (arrowEq h o c.same (use k h s z₀) e')

end VTree

end IIR.Mahlo

end

section
/-! 在小位置上，稳定蕴涵与相对存在均按原 Π 实施。实取证人的消去只要求
    目标稳定，量词的宽度和目标的宇宙可独立选择。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

theorem Site.arrow (s : Site E i R₀) (p : Fixed E R₀ i P) (q : Fixed E R₀ i Q) :
    Fixed E R₀ i (arrowTo i R₀ P Q) :=
  (s.meetAt p (q.flip s)).flip s

theorem Site.produce (s : Site E i R₀) (p : Fixed E R₀ i P)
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

theorem Site.arrive (s : Site E i R₀) (p : Fixed E R₀ i P)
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

end IIR.Mahlo

end

section
/-! 给左右两列的每行附可变守卫。关系矩阵以两个实际指标和一个位置为自变量。
    双向匹配时左右一致使用同一个关系，不预设对称性。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

abbrev Matrix (X : Type) := X → Term → Term → Term → Term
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

theorem Batch.guarded (p : Batch E R₀ i j I G) (s : Site E j R₀) (q : Batch E R₀ i j I H) :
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

theorem matchRow (a₀ : TermAt E a I) :
    Batch E R₀ i j J (guardPair j H (slice C a)) :=
  p.rightSide.guarded p.site (p.row a₀)

theorem any (a₀ : TermAt E a I) :
    Fixed E R₀ j (someAt R₀ J (guardPair j H (slice C a))) :=
  ((p.matchRow a₀).anyRow p.site).levelAt (by have := p.width; omega)

theorem rows :
    Batch E R₀ i j I (requireMatch j R₀ J G H C) :=
  ⟨p.left.size,fun r a₀ => (p.site.pull r).arrow (p.left.item r a₀) ((p.pull r).any a₀)⟩

theorem cover : Fixed E R₀ j (coversEach j R₀ I J G H C) :=
  (p.rows.valid p.site).levelAt (Nat.max_eq_right p.width)

theorem valid : Fixed E R₀ j (compareAt j R₀ I J G H C) :=
  p.site.meetAt p.cover p.switch.cover

theorem chooseAt (w₀ : Here E R₀ w) (a₀ : TermAt E a I) (b₀ : TermAt E b J)
    (gate : Has E (right H b) w)
    (link : Has E (right (slice C a) b) w) :
    Has E (someAt R₀ J (guardPair j H (slice C a))) w :=
  (p.matchRow a₀).witness p.site w₀ b₀
    ((paired (p.rightSide.part b₀) ((p.row a₀).part b₀) w₀).mpr ⟨gate,link⟩)

theorem read (w₀ : Here E R₀ w) (r : Has E (coversEach j R₀ I J G H C) w)
    (a₀ : TermAt E a I) (g₀ : Has E (right G a) w) :
    Has E (someAt R₀ J (guardPair j H (slice C a))) w :=
  p.site.arrive (p.left.part a₀) (p.any a₀) w₀ (p.rows.apply w₀ r a₀) g₀

theorem proceed (q : Fixed E R₀ d Q) (w₀ : Here E R₀ w)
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

theorem write (w₀ : Here E R₀ w)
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

theorem bothWays (w₀ : Here E R₀ w) :
    Has E (compareAt j R₀ I J G H C) w ↔
      Has E (coversEach j R₀ I J G H C) w ∧
      Has E (coversEach j R₀ J I H G (turn C)) w :=
  paired p.cover p.switch.cover w₀
end Table
end Place

end IIR.Mahlo

end

section
/-! 名字上可变守卫的接口只读取逐位置的稳定值。语法形成与替换全部使用
    IIR 的真实开放判断，右边的名字可在更大的语境中临时取得。 -/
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

structure Sense (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Prop where
  syntaxTy : Form E F (i+1)
  site : Site E j M
  width : i ≤ j
  light : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
    TermAt L f (F ∘ m) → Fixed L (M.to m) j (Place.right (D ∘ m) f)

def hi (D : Grid X) (f : Obj X) : Grid X :=
  fun q a => D q (f q ⬝ a)
def lantern (i : Nat) (F : Obj X) (D : Grid X) (x : Obj X) : Grid X :=
  hi D (gate i F x)
def below (i : Nat) (F x a : Obj X) := act (child i F x) a
def output (i j : Nat) (F : Obj X) (M : Room X) := line (Name i F) (family j M.pt)
def readPair (M : Room X) (o y : Obj X) := closedAt M (testAt o y)
def compareTo (i : Nat) (F : Obj X) (M : Room X) (t y : Obj X) : Matrix X :=
  fun q a b => readPair M (act t (hold a)) (below i F y (hold b)) q
def clause (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (I f t y : Obj X) : Row X :=
  compareAt j M I (Ix i F y) (hi D f) (lantern i F D y) (compareTo i F M t y)
def instructions (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (I f t : Obj X) : Grid X :=
  fun q y => clause i j F M D I f t (hold y) q

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem pull (r : Arrow L E m) :
    Sense L i j (F ∘ m) (M.to m) (D₀ ∘ m) :=
  ⟨s.syntaxTy.wk r,s.site.pull r,s.width,fun e₀ => s.light (r.comp e₀)⟩

theorem namesTy : Form E (Name i F) (i+1) := names s.syntaxTy
theorem outTy : Form E (output i j F M) (j+1) :=
  (funSpace s.namesTy (famTy s.site.points)).level (by have := s.width; omega)

theorem sub (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    TermAt E (below i F x a) (Name i F) :=
  use (size s.syntaxTy x₀) s.namesTy (children s.syntaxTy x₀) a₀

theorem guards (k : Form E I i) (p : TermAt E f (line I F)) :
    Batch E M i j I (hi D₀ f) :=
  ⟨k,fun r a₀ => s.light r (use (k.wk r) (s.syntaxTy.wk r) (p.pull r) a₀)⟩

theorem lights (x₀ : TermAt E x (Name i F)) :
    Batch E M i j (Ix i F x) (lantern i F D₀ x) :=
  s.guards (size s.syntaxTy x₀) (gates s.syntaxTy x₀)

theorem readTest (h : TermAt E o (output i j F M)) (y₀ : TermAt E y (Name i F)) :
    Fits E M j (testAt o y) := by
  intro Y L m w r w₀
  exact mapType (s.site.points.wk r)
    ((use s.namesTy (famTy s.site.points) h y₀).pull r) w₀

theorem read (h : TermAt E o (output i j F M)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (readPair M o y) :=
  (s.site.stable (s.readTest h y₀)).levelAt (Nat.max_self _)

theorem pairedUp (k : Form E I i) (p : TermAt E f (line I F))
    (r₀ : TermAt E t (line I (output i j F M))) (y₀ : TermAt E y (Name i F)) :
    Table E M i j I (Ix i F y) (hi D₀ f) (lantern i F D₀ y) (compareTo i F M t y) :=
  ⟨s.site,s.width,s.guards k p,s.lights y₀,fun r a₀ b₀ =>
    (s.pull r).read (use (k.wk r) (s.outTy.wk r) (r₀.pull r) a₀)
      ((s.pull r).sub (y₀.pull r) b₀)⟩

theorem draft (k : Form E I i) (p : TermAt E f (line I F))
    (r₀ : TermAt E t (line I (output i j F M))) :
    Batch E M (i+1) j (Name i F) (instructions i j F M D₀ I f t) :=
  ⟨s.namesTy,fun r y₀ =>
    ((s.pull r).pairedUp (k.wk r) (p.pull r) (r₀.pull r) y₀).valid⟩

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 左树的一次 W 消去同时计算所有开放右树上的相等断言。递归返回族在
    j+1 层，计算出的每个真值仍在 j 层。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry

theorem rowBody (s : Site E j R₀) (p : Batch E R₀ i j A G) :
    TermAt p.size.bind (innerCode G) (family j R₀.pt ∘ Prod.fst) := by
  let v₀ := s.pull p.size.drop
  exact chooseType v₀.points (inside v₀ (p.item p.size.drop p.size.var).typed)

theorem byIndex (s : Site E j R₀) (p : Batch E R₀ i j A G) :
    TermAt E (quoted G) (line A (family j R₀.pt)) :=
  funLam p.size (famTy s.points) (rowBody s p)

theorem byIndexBeta (s : Site E j R₀) (p : Batch E R₀ i j A G)
    (a₀ : TermAt E a A) (v₀ : Here E R₀ w) :
    Same E (atW (testAt (quoted G) a) w) (atW (right G a) w) j := by
  let b' := Script.beta p.size ((famTy s.points).wk p.size.drop) (rowBody s p) a₀
  exact (arrowEq s.points (univ E j) b' v₀ v₀.same).thenEq
    (letType s.points (inside s (p.part a₀).typed) v₀)

end Registry
end Place

open Place.Registry (pad up forget retract testAt quoted column innerCode inside)
open Place
namespace VTree
variable {I F g o w : Obj X} {M : Room X} {D₀ : Grid X}

def simStep (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grove.Handler X :=
  fun q a _ t => quoted (instructions i j F M D (classOf i F (hold a))
    (guardAt i F (hold a)) (restrict i (i+1) (classOf i F (hold a)) (hold t))) q

def compute (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) :=
  Grove.iterate (i+1) (j+1) (label i F) (span i F) (output i j F M) (simStep i j F M D)
def similar (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  readPair M (act (compute i j F M D) x) y

theorem matchLocal {I' J J' : Obj X} {G G' H H' : Grid X} {C C' : Matrix X}
    (M : Room X) (j : Nat) (q : X)
    (h₁ : I q = I' q) (h₂ : J q = J' q) (h₃ : G q = G' q)
    (h₄ : H q = H' q) (h₅ : C q = C' q) :
    compareAt j M I J G H C q = compareAt j M I' J' G' H' C' q := by
  funext w
  simp only [compareAt,both,coversEach,gather,requireMatch,arrowTo,Place.no,someAt,
    denied,guardPair,slice,turn,h₁,h₂,h₃,h₄,h₅,hold]

theorem clauseLocal {I' f' t' y' : Obj X} (i j : Nat) (F : Obj X)
    (M : Room X) (D : Grid X) (q : X)
    (h₁ : I q = I' q) (h₂ : f q = f' q) (h₃ : t q = t' q)
    (h₄ : y q = y' q) :
    clause i j F M D I f t y q = clause i j F M D I' f' t' y' q := by
  unfold clause
  refine matchLocal M j q h₁ ?_ ?_ ?_ ?_
  · simp only [Ix,classOf,root,Grove.headAt,Grove.top,Grove.fst,Grove.separate,act,h₄]
  · funext a
    simp only [hi,h₂]
  · funext a
    simp only [lantern,hi,gate,guardAt,root,Grove.headAt,Grove.top,Grove.fst,Grove.snd,Grove.separate,act,h₄]
  · funext a b w
    simp only [compareTo,readPair,closedAt,Place.no,testAt,below,child,restrict,tail,
      Ix,classOf,root,Grove.headAt,Grove.top,Grove.fst,Grove.snd,Grove.lower,Grove.down,
      Grove.dataAt,Grove.separate,act,abs,next,Grove.kids,h₃,h₄,Function.comp_apply,up,line,sum]

theorem stepShape (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (a b t : Obj X) :
    Grove.applied (simStep i j F M D) a b t = quoted
      (instructions i j F M D (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) t)) := by
  funext q
  unfold Grove.applied simStep quoted instructions
  apply congrArg lam
  funext y
  apply congrArg lam
  exact clauseLocal i j F M D q rfl rfl rfl rfl

theorem instructionAt (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (I f t y : Obj X) :
    Place.right (instructions i j F M D I f t) y = clause i j F M D I f t y := by
  funext q
  exact clauseLocal i j F M D q rfl rfl rfl rfl

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem restrictStep (a₀ : TermAt E a (label i F))
    (t₀ : TermAt E t (line (act (span i F) a) (output i j F M))) :
    TermAt E (restrict i (i+1) (classOf i F a) t) (line (classOf i F a) (output i j F M)) := by
  let h := s.syntaxTy
  exact restrictAt (arity h a₀) s.outTy (t₀.conv
    (funEq ((spine h).field a₀) (spanBeta h a₀) s.outTy.same))

theorem step :
    Grove.Step E (i+1) (label i F) (span i F) (output i j F M) (simStep i j F M D₀) := by
  intro Y L m a b t r a₀ _ t₀
  let v₀ := s.pull r
  let h := v₀.syntaxTy
  exact Registry.byIndex v₀.site
    (v₀.draft (arity h a₀) (gateAt h a₀) (v₀.restrictStep a₀ t₀))

theorem computeAt :
    TermAt E (compute i j F M D₀) (line (Name i F) (output i j F M)) :=
  (spine s.syntaxTy).iterates s.outTy s.step

theorem eval (x₀ : TermAt E x (Name i F)) :
    TermAt E (act (compute i j F M D₀) x) (output i j F M) :=
  use s.namesTy s.outTy s.computeAt x₀

theorem similarAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (similar i j F M D₀ x y) :=
  s.read (s.eval x₀) y₀

theorem computeBeta (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (act (compute i j F M D₀) (raw i F a b))
      (quoted (instructions i j F M D₀ (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) (Grove.moves (compute i j F M D₀) b))))
      (output i j F M) := by
  rw [← stepShape i j F M D₀ a b (Grove.moves (compute i j F M D₀) b)]
  exact (spine s.syntaxTy).iteratesBeta s.outTy s.step a₀ b₀

theorem evalBeta (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Same E (atW (testAt (act (compute i j F M D₀) (raw i F a b)) y) w)
      (atW (clause i j F M D₀ (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) (Grove.moves (compute i j F M D₀) b)) y) w) j := by
  let h := s.syntaxTy
  let u₀ := compose ((spine h).field a₀) s.namesTy s.outTy s.computeAt b₀
  let p := s.draft (arity h a₀) (gateAt h a₀) (s.restrictStep a₀ u₀)
  let e₀ := arrowEq s.namesTy (famTy s.site.points) (s.computeBeta a₀ b₀) y₀ y₀.same
  rw [← instructionAt]
  exact (arrowEq s.site.points (univ E j) e₀ w₀ w₀.same).thenEq
    (Registry.byIndexBeta s.site p y₀ w₀)

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 通用换项律。只沿对象等式运输可居住性，不给任意 W 添加判断 η。
    开放判断相等时，按每次实际到达的位置更换双否定内的读数。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

theorem Chart.exchange (s : Chart E i R₀) (p : Fits E R₀ j P)
    (q : Fits E R₀ l Q) (w₀ : Here E R₀ w)
    (e₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → (Has L (P ∘ m) v ↔ Has L (Q ∘ m) v)) :
    Has E (no R₀ P) w ↔ Has E (no R₀ Q) w :=
  ⟨fun h => s.dismiss q w₀ fun r v₀ u₀ m₀ =>
      (s.pull r).refute (p.pull r) (w₀.pull r) (h.pull r) v₀ u₀ ((e₀ r v₀).mpr m₀),
    fun h => s.dismiss p w₀ fun r v₀ u₀ m₀ =>
      (s.pull r).refute (q.pull r) (w₀.pull r) (h.pull r) v₀ u₀ ((e₀ r v₀).mp m₀)⟩

theorem Chart.exchangeBoth (s : Chart E i R₀) (p : Fits E R₀ j P)
    (q : Fits E R₀ l Q) (w₀ : Here E R₀ w)
    (e₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → (Has L (P ∘ m) v ↔ Has L (Q ∘ m) v)) :
    Has E (closedAt R₀ P) w ↔ Has E (closedAt R₀ Q) w :=
  s.exchange (s.fitsNo p) (s.fitsNo q) w₀ fun r v₀ =>
    (s.pull r).exchange (p.pull r) (q.pull r) v₀ fun u₀ => e₀ (r.comp u₀)

theorem Chart.edit (s : Chart E i R₀) (p : Fits E R₀ j P)
    (q : Fits E R₀ j Q) (w₀ : Here E R₀ w)
    (e₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (R₀.to m) v → Same L (atW (P ∘ m) v) (atW (Q ∘ m) v) j) :
    Has E (closedAt R₀ P) w ↔ Has E (closedAt R₀ Q) w :=
  s.exchangeBoth p q w₀ fun r v₀ =>
    ⟨fun z => z.byEq (e₀ r v₀),fun z => z.byEq (e₀ r v₀).rev⟩

theorem Fixed.reflectAt (p : Fixed E R₀ j P) (s : Site E i R₀) (w₀ : Here E R₀ w) :
    Has E (closedAt R₀ P) w ↔ Has E P w :=
  ⟨p.extract w₀,s.positive p.typed p.move w₀⟩
end Place

namespace Grove
variable {J : Family X}

theorem byPath (h : Form E A i) (p : Form h.bind J j)
    (x₀ : TermAt E x A) (y₀ : TermAt E y A) (e₀ : Able E (equate i A x y))
    (a₀ : Able E (fill J x)) : Able E (fill J y) := by
  obtain ⟨_,v₀⟩ := e₀
  obtain ⟨_,t₀⟩ := a₀.byEq (letType h p x₀).rev
  exact ⟨_,(Script.move h (chooseType h p) x₀ y₀ v₀ t₀).conv (letType h p y₀)⟩

theorem invert (h : Form E A i) (x₀ : TermAt E x A) (y₀ : TermAt E y A)
    (e₀ : Able E (equate i A x y)) : Able E (equate i A y x) :=
  byPath h (idForm (h.wk h.drop) h.var (x₀.pull h.drop)) x₀ y₀ e₀
    ⟨_,Script.reflexive h x₀⟩

theorem bothPaths (h : Form E A i) (p : Form h.bind J j)
    (x₀ : TermAt E x A) (y₀ : TermAt E y A) (e₀ : Able E (equate i A x y)) :
    Able E (fill J x) ↔ Able E (fill J y) :=
  ⟨byPath h p x₀ y₀ e₀,byPath h p y₀ x₀ (invert h x₀ y₀ e₀)⟩
end Grove

end IIR.Mahlo

end

section
/-! 任意开项处展开同名。先在重建的 W 上得到原判断方程，再把结论沿内等式
    搬回，递归项逐小指标化为对两个真实孩子的同名。 -/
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

def recursive (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  restrict i (i+1) (Ix i F x) (Grove.moves (compute i j F M D) (tail i F x))
def cells (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  compareTo i F M (recursive i j F M D x) y
def window (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  compareAt j M (Ix i F x) (Ix i F y) (lantern i F D x) (lantern i F D y) (cells i j F M D x y)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem linkedVia {u : Obj X} (t₀ : TermAt E u (line (Name i F) (output i j F M))) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (e₀ : Able E (Grove.equate (i+1) (Name i F) x z)) :
    Has E (readPair M (act u x) y) w ↔ Has E (readPair M (act u z) y) w :=
  Grove.bothPaths s.namesTy
    (((s.pull s.namesTy.drop).read
        (use (s.namesTy.wk s.namesTy.drop) (s.outTy.wk s.namesTy.drop)
          (t₀.pull s.namesTy.drop) s.namesTy.var) (y₀.pull s.namesTy.drop)).typed.use
      (w₀.pull s.namesTy.drop)) x₀ z₀ e₀

theorem goDown (x₀ : TermAt E x (Name i F)) :
    TermAt E (recursive i j F M D₀ x) (line (Ix i F x) (output i j F M)) := by
  let h := s.syntaxTy
  let p := spine h
  let a₀ := p.heading x₀
  exact s.restrictStep a₀ (compose (p.field a₀) s.namesTy s.outTy s.computeAt (p.familyBelow x₀))

theorem table (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Table E M i j (Ix i F x) (Ix i F y) (lantern i F D₀ x) (lantern i F D₀ y)
      (cells i j F M D₀ x y) :=
  s.pairedUp (size s.syntaxTy x₀) (gates s.syntaxTy x₀) (s.goDown x₀) y₀

theorem unfoldPair (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔ Has E (window i j F M D₀ x y) w := by
  let p := spine s.syntaxTy
  let z₀ := p.reconstruction x₀
  let k₀ := (s.table x₀ y₀).valid
  refine (s.linkedVia s.computeAt z₀ y₀ x₀ w₀ (p.restore x₀)).symm.trans
    (Iff.trans ?_ (k₀.reflectAt s.site w₀))
  refine s.site.edit (s.readTest (s.eval z₀) y₀) k₀.typed w₀ ?_
  intro Y L m v r v₀
  exact (s.pull r).evalBeta ((p.heading x₀).pull r) ((p.familyBelow x₀).pull r)
    (y₀.pull r) v₀

theorem goDownBeta (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    EqAt E (act (recursive i j F M D₀ x) a)
      (act (compute i j F M D₀) (below i F x a)) (output i j F M) := by
  let h := s.syntaxTy
  let z₀ := size h x₀
  let c := timesForm z₀ (one E (i+1))
  let r := tailAt h x₀
  let d₀ := compose c s.namesTy s.outTy s.computeAt r
  let u₀ := Registry.plus (j := i+1) z₀ a₀
  let p := arrowEq s.namesTy s.outTy s.computeAt.same (s.sub x₀ a₀)
    (restrictBeta z₀ s.namesTy r a₀)
  exact ((restrictBeta z₀ s.outTy d₀ a₀).thenEq
    (composeBeta c s.namesTy s.outTy s.computeAt r u₀)).thenEq p.rev

theorem matchChildren (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (a₀ : TermAt E a (Ix i F x)) (b₀ : TermAt E b (Ix i F y)) (w₀ : Here E M w) :
    Has E (Place.right (slice (cells i j F M D₀ x y) a) b) w ↔
      Has E (similar i j F M D₀ (below i F x a) (below i F y b)) w := by
  let r := use (size s.syntaxTy x₀) s.outTy (s.goDown x₀) a₀
  let t₀ := s.sub y₀ b₀
  let h := arrowEq s.namesTy (famTy s.site.points) (s.goDownBeta x₀ a₀) t₀ t₀.same
  refine s.site.edit (s.readTest r t₀) (s.readTest (s.eval (s.sub x₀ a₀)) t₀) w₀ ?_
  intro Y L m v e v₀
  exact arrowEq (s.site.points.wk e) (univ L j) (h.pull e) v₀ v₀.same

end Sense
end VTree

end IIR.Mahlo

end
