import IIR.Universes.Part11

set_option autoImplicit false

section
/-! 两级孩子的可并性。并的名字允许额外孩子，满足 KP 并集句所问的包含方向。
    实取其分枝只需原小 Σ 和一个恒真守卫。 -/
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

def nested (i : Nat) (F x : Obj X) : Family X :=
  Ix i (next F) (below i (next F) (next x) Prod.snd)
def twoLevels (i : Nat) (F x : Obj X) := sumOf i (Ix i F x) (abs (nested i F x))
def grand (i : Nat) (F x : Obj X) : Obj ((X × Term) × Term) :=
  act (next (child i (next F) (below i (next F) (next x) Prod.snd))) Prod.snd
def collectTwo (i : Nat) (F x : Obj X) :=
  Grove.flatten i (Ix i F x) (nested i F x) (grand i F x)
def unionName (i : Nat) (F t x : Obj X) :=
  plainFamily i F t (twoLevels i F x) (collectTwo i F x)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem pairOfIndices (x₀ : TermAt E x (Name i F)) :
    Grove.Pairing E i (twoLevels i F x) (Ix i F x) (nested i F x) := by
  let u := size s.syntaxTy x₀
  let v := s.pull u.drop
  let c := size v.syntaxTy (v.sub (x₀.pull u.drop) u.var)
  let k := (sumForm u (chooseType u c)).level (Nat.max_self _)
  exact ⟨k,u,c,k.same⟩

theorem grandAt (x₀ : TermAt E x (Name i F)) :
    TermAt (s.pairOfIndices x₀).tail.bind (grand i F x) (again (Name i F)) := by
  let p := s.pairOfIndices x₀
  let u := s.pull p.first.drop
  let c := u.sub (x₀.pull p.first.drop) p.first.var
  let h := children u.syntaxTy c
  let z := use (p.tail.wk p.tail.drop) (u.namesTy.wk p.tail.drop) (h.pull p.tail.drop) p.tail.var
  exact z

theorem collectAt (x₀ : TermAt E x (Name i F)) :
    TermAt E (collectTwo i F x) (line (twoLevels i F x) (Name i F)) :=
  (s.pairOfIndices x₀).flatAt s.namesTy (s.grandAt x₀)

theorem unionAt (p : Lit E F M D₀ t) (x₀ : TermAt E x (Name i F)) :
    TermAt E (unionName i F t x) (Name i F) :=
  (s.entire p (s.pairOfIndices x₀).total (s.collectAt x₀)).code

theorem collected (p : Lit E F M D₀ t) (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a (Ix i F x)) (b₀ : TermAt E b (Ix i F (below i F x a))) :
    Has E (member i j F M D₀ (below i F (below i F x a) b) (unionName i F t x)) w := by
  let u := s.pairOfIndices x₀
  exact s.each p u.total (s.collectAt x₀) w₀ (u.join a₀ b₀) (s.sub (s.sub x₀ a₀) b₀)
    (u.flatBeta s.namesTy (s.grandAt x₀) a₀ b₀)

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 按两次成员访问的到达次序读出并集上界。第一个相等先改写第二个成员
    所属的名字，第二个相等再改写实收的孩子。 -/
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

theorem unionBound (p : Lit E F M D₀ t) (x₀ : TermAt E x (Name i F))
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
  let m₀ := u'.sub d' t₀
  let z' := z₀.pull r'
  let m' := u'.sym z' m₀ b₀ g₀
  let l' := u'.collected (p.pull r') (x₀.pull r') b₀ (a₀.pull l) t₀
  exact u'.changeMember m₀ z' (c.pull r') b₀ m' l'

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 分离只收旧名字的真实孩子。给这个小族的守卫相对目标断言作一次合取，
    只需合取后的这一个族有码，不要求能对所有高层公式取码。 -/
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

variable {H : Grid X}

def atChild (i : Nat) (F x : Obj X) (H : Grid X) : Grid X :=
  fun q a => H q (child i F x q ⬝ a)
def screened (i j : Nat) (F : Obj X) (D : Grid X) (x : Obj X) (H : Grid X) :=
  guardPair j (lantern i F D x) (atChild i F x H)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem onChild (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H) :
    Batch E M i j (Ix i F x) (atChild i F x H) :=
  ⟨size s.syntaxTy x₀,fun r u₀ => p.item r ((s.pull r).sub (x₀.pull r) u₀)⟩

theorem chooseChild (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H) :
    Batch E M i j (Ix i F x) (screened i j F D₀ x H) :=
  (s.lights x₀).guarded s.site (s.onChild x₀ p)

theorem refineAt (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H)
    (a₀ : TermAt E a (Ix i F x)) (w₀ : Here E M w) :
    Has E (Place.right (screened i j F D₀ x H) a) w ↔
    Has E (visible i F D₀ x a) w ∧ Has E (Place.right H (below i F x a)) w :=
  paired (s.visibleAt x₀ a₀) (p.part (s.sub x₀ a₀)) w₀

theorem screenedOnly (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H)
    (c : Respects E i j F M D₀ H)
    (m₀ : Shows E i j F M D₀ (Ix i F x) (screened i j F D₀ x H) (child i F x) z)
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : Has E (member i j F M D₀ y z) w) :
    Has E (member i j F M D₀ y x) w ∧ Has E (Place.right H y) w := by
  let q := s.memberAt y₀ x₀
  let k := p.part y₀
  refine (paired q k w₀).mp (m₀.casesAt s y₀ w₀ (s.site.meetAt q k) h ?_)
  intro Y L m v a r v₀ _ a₀ g₀ e₀
  let u := s.pull r
  let y' := y₀.pull r
  let x' := x₀.pull r
  let d := u.sub x' a₀
  let z' := (u.refineAt x' (p.pull r) a₀ v₀).mp g₀
  exact (paired (q.pull r) (k.pull r) v₀).mpr
    ⟨u.insert y' x' v₀ a₀ z'.1 e₀,c r d y' v₀ (u.sym y' d v₀ e₀) z'.2⟩

theorem screenedAll (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H)
    (c : Respects E i j F M D₀ H)
    (m₀ : Shows E i j F M D₀ (Ix i F x) (screened i j F D₀ x H) (child i F x) z)
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : Has E (member i j F M D₀ y x) w) (k : Has E (Place.right H y) w) :
    Has E (member i j F M D₀ y z) w := by
  refine s.byMember y₀ x₀ w₀ (s.memberAt y₀ m₀.code) h ?_
  intro Y L m v a r v₀ l₀ a₀ g₀ e₀
  let u := s.pull r
  let x' := x₀.pull r
  let y' := y₀.pull r
  let d := u.sub x' a₀
  let k' := (p.part y₀).move r (w₀.pull r) v₀ l₀ (k.pull r)
  let z' := (u.refineAt x' (p.pull r) a₀ v₀).mpr ⟨g₀,c r y' d v₀ e₀ k'⟩
  exact (m₀.pull r).enter u y' v₀ a₀ z' e₀

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 若位置在 i 层，任意保持同名的 i 层稳定谓词都有逐名分离。
    开放变量及后来的合法代入统一使用这一个实取的名字。 -/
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

def localNames (i : Nat) (M : Room X) := Name i (family i M.pt)

variable {H : Grid X}

end VTree

end IIR.Mahlo

end

section
/-! 名字搬运的输入。旧守卫必须先在旧位置解释，再沿投影取新位置的稳定包。
    λ 抽象产生守卫翻译项，递归产生名字翻译项。 -/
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

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

structure Shift (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Row X) (φ e : Obj X) : Prop where
  source : Sense E i l F M D₀
  target : Sense E (i+1) j O N D₁
  view : View E l j M N π
  code : TermAt E φ (line F O)
  guard : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
    TermAt L f (F ∘ m) → Kept L (M.to m) (N.to m) (π ∘ m) l j
      (Place.right (D₀ ∘ m) f) (Place.right (D₁ ∘ m) (act (φ ∘ m) f))
  names : TermAt E e (line (Name i F) (Name (i+1) O))
  step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J f g : Obj Y}, Arrow L E m →
    Form L J i → TermAt L f (line J (F ∘ m)) → TermAt L g (line J (Name i (F ∘ m))) →
    EqAt L (act (e ∘ m) (node i (F ∘ m) J f g))
      (node (i+1) (O ∘ m) (pad i (i+1) J) (row i J (φ ∘ m) f) (row i J (e ∘ m) g))
      (Name (i+1) (O ∘ m))

theorem Shift.pull (q : Shift E i l j F O M N D₀ D₁ π φ e) (r : Arrow L E m) :
    Shift L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m)
      (π ∘ m) (φ ∘ m) (e ∘ m) :=
  ⟨q.source.pull r,q.target.pull r,q.view.pull r,q.code.pull r,
    fun k => q.guard (r.comp k),q.names.pull r,fun k => q.step (r.comp k)⟩

def forwards (N : Room X) (π : Row X) (D : Grid X) : Grid X :=
  fun q a => reading N π (Place.right D (hold a)) q

theorem forwardsAt (s : Sense E i l F M D₀) (u : View E l j M N π) (h : l ≤ j) :
    Batch E N (i+1) j F (forwards N π D₀) := by
  refine ⟨s.syntaxTy,?_⟩
  intro Y L m f r f₀
  exact ((u.pull r).result (s.light r f₀).typed).levelAt (Nat.max_eq_left h)

def translate (i : Nat) (N : Room X) (π : Row X) (D : Grid X) (F : Obj X) :=
  embed i F (family (i+1) N.pt) (quoted (forwards N π D))

theorem embedAlong (i : Nat) (F O φ : Obj X) (m : Y → X) :
    embed i F O φ ∘ m = embed i (F ∘ m) (O ∘ m) (φ ∘ m) := rfl

theorem shiftAt (s : Sense E i l F M D₀) (u : View E l (i+1) M N π) (h : l ≤ i+1) :
    Shift E i l (i+1) F (family (i+1) N.pt) M N D₀ (words N)
      π (quoted (forwards N π D₀)) (translate i N π D₀ F) := by
  let c := localWords u.target
  let p := forwardsAt s u h
  let f₀ := Registry.quoteAt u.target p
  refine ⟨s,c,u,f₀,?_,embedding s.syntaxTy c.syntaxTy f₀,?_⟩
  · intro Y L m a r a₀
    let k := use (s.syntaxTy.wk r) (c.syntaxTy.wk r) (f₀.pull r) a₀
    refine ⟨s.light r a₀,c.light r k,?_⟩
    intro Z K n w t w₀
    exact (Registry.sameRow (u.target.pull (r.comp t)) (p.pull (r.comp t))
      (a₀.pull t) w₀).symm
  · intro Y L m J f g r
    unfold translate
    rw [embedAlong]
    exact embedNode (s.syntaxTy.wk r) (c.syntaxTy.wk r) (f₀.pull r)

end VTree

end IIR.Mahlo

end

section
/-! 旧名的像可用一个新节点逐处表示。先在对象语言中把 W 按其原头重构，
    再针对实际代入的翻译函数读出全部带单位分量的孩子。 -/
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

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

def moved (i : Nat) (F φ x a : Obj X) := act φ (act (gate i F x) a)
def exposed (i : Nat) (F : Obj X) (D : Grid X) (φ x : Obj X) : Grid X :=
  fun q a => D q ((φ q) ⬝ (gate i F x q ⬝ a))
def painted (i : Nat) (F O φ e x : Obj X) :=
  node (i+1) O (pad i (i+1) (Ix i F x))
    (row i (Ix i F x) φ (gate i F x)) (row i (Ix i F x) e (child i F x))

theorem eqMap (h : Form E A i) (k : Form E B j)
    (u₀ : TermAt E u (line A B)) (x₀ : TermAt E x A) (y₀ : TermAt E y A)
    (p : Able E (Grove.equate i A x y)) :
    Able E (Grove.equate j B (act u x) (act u y)) := by
  let a' := use h k u₀ x₀
  let h' := h.wk h.drop
  let k' := k.wk h.drop
  let b' := use h' k' (u₀.pull h.drop) h.var
  exact Grove.byPath h (idForm k' (a'.pull h.drop) b') x₀ y₀ p
    ⟨_,Script.reflexive k a'⟩

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem map (x₀ : TermAt E x (Name i F)) : TermAt E (act e x) (Name (i+1) O) :=
  use q.source.namesTy q.target.namesTy q.names x₀

theorem atGuard (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    TermAt E (moved i F φ x a) O :=
  use q.source.syntaxTy q.target.syntaxTy q.code
    (use (size q.source.syntaxTy x₀) q.source.syntaxTy (gates q.source.syntaxTy x₀) a₀)

theorem visibleMap (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    Kept E M N π l j (visible i F D₀ x a) (Place.right (exposed i F D₁ φ x) a) :=
  q.guard (Arrow.refl E)
    (use (size q.source.syntaxTy x₀) q.source.syntaxTy (gates q.source.syntaxTy x₀) a₀)

theorem tracks (x₀ : TermAt E x (Name i F)) :
    Moves E M N π i l j (Ix i F x) (lantern i F D₀ x) (exposed i F D₁ φ x) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ => (q.pull r).visibleMap (x₀.pull r) a₀⟩

theorem panel (x₀ : TermAt E x (Name i F)) :
    Shows E (i+1) j O N D₁ (pad i (i+1) (Ix i F x))
      (hi D₁ (row i (Ix i F x) φ (gate i F x))) (row i (Ix i F x) e (child i F x))
      (painted i F O φ e x) := by
  let k := size q.source.syntaxTy x₀
  let p := (timesForm k (one _ (i+1))).level (Nat.max_eq_right (Nat.le_succ _))
  exact q.target.showNode p
    (rowAt q.source.syntaxTy q.target.syntaxTy q.code k (gates q.source.syntaxTy x₀))
    (rowAt q.source.namesTy q.target.namesTy q.names k (children q.source.syntaxTy x₀))

theorem byRebuild (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w)
    (h : Has E (similar (i+1) j O N D₁ (act e (rejoin i F x)) z) w) :
    Has E (similar (i+1) j O N D₁ (act e x) z) w := by
  let s := q.source.syntaxTy
  let z := rebuiltAt s x₀
  let p := eqMap q.source.namesTy q.target.namesTy q.names z x₀ (decompose s x₀)
  exact (q.target.linkedVia q.target.computeAt (q.map z) z₀ (q.map x₀) w₀ p).mp h

theorem paintedEq (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w) :
    Has E (similar (i+1) j O N D₁ (act e x) (painted i F O φ e x)) w := by
  let s := q.source.syntaxTy
  let z := (q.panel x₀).code
  let h := q.step (Arrow.refl E) (size s x₀) (gates s x₀) (children s x₀)
  exact q.byRebuild x₀ z w₀ (q.target.conform (q.map (rebuiltAt s x₀)) z w₀ h)

end Shift
end VTree

end IIR.Mahlo

end

section
/-! 像的一切成员按旧指标作局部消去。先容许新侧实参任取，再通过首投影
    和两次原判断计算回到旧指标，故不增加关于后续位置可见性的前提。 -/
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

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem send (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (a₀ : TermAt E a (Ix i F x)) (h : Has E (Place.right (exposed i F D₁ φ x) a) w) :
    Has E (member (i+1) j O N D₁ (act e (below i F x a)) (act e x)) w := by
  let p := q.panel x₀
  let k := size q.source.syntaxTy x₀
  let u := Registry.plus (j := i+1) k a₀
  let t' := q.target
  let v₀ := use p.input.size t'.syntaxTy
    (rowAt q.source.syntaxTy t'.syntaxTy q.code k (gates q.source.syntaxTy x₀)) u
  let h₀ := t'.guardEq v₀ (q.atGuard x₀ a₀)
    (rowUp q.source.syntaxTy t'.syntaxTy q.code k (gates q.source.syntaxTy x₀) a₀) w₀
  let v₁ := p.put t' w₀ u (h.byEq h₀.rev)
  let d' := q.map (q.source.sub x₀ a₀)
  let r := p.actual t' u
  let h₁ := t'.conform r d' w₀
    (rowUp q.source.namesTy t'.namesTy q.names k (children q.source.syntaxTy x₀) a₀)
  exact t'.changeSet d' p.code (q.map x₀) w₀
    (t'.sym (q.map x₀) p.code w₀ (q.paintedEq x₀ w₀))
    (t'.changeMember r d' p.code w₀ h₁ v₁)

theorem atPad (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w) (t₀ : TermAt E t (pad i (i+1) (Ix i F x)))
    (h : Has E (Place.right (hi D₁ (row i (Ix i F x) φ (gate i F x))) t) w)
    (p₀ : Has E (similar (i+1) j O N D₁ z (act (row i (Ix i F x) e (child i F x)) t)) w) :
    ∃ a, TermAt E a (Ix i F x) ∧ Has E (Place.right (exposed i F D₁ φ x) a) w ∧
      Has E (similar (i+1) j O N D₁ z (act e (below i F x a))) w := by
  let p := q.panel x₀
  let k := size q.source.syntaxTy x₀
  let a₀ := project k (one _ (i+1)) t₀
  let t' := q.target
  let v₀ := use p.input.size t'.syntaxTy
    (rowAt q.source.syntaxTy t'.syntaxTy q.code k (gates q.source.syntaxTy x₀)) t₀
  let h₀ := t'.guardEq v₀ (q.atGuard x₀ a₀)
    (rowBeta q.source.syntaxTy t'.syntaxTy q.code k (gates q.source.syntaxTy x₀) t₀) w₀
  let d' := q.map (q.source.sub x₀ a₀)
  let r := p.actual t' t₀
  let h₁ := t'.conform r d' w₀
    (rowBeta q.source.namesTy t'.namesTy q.names k (children q.source.syntaxTy x₀) t₀)
  exact ⟨_,a₀,h.byEq h₀,t'.trans z₀ r d' w₀ p₀ h₁⟩

theorem viaOld (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w) (p : Fixed E N d R₀)
    (h : Has E (member (i+1) j O N D₁ z (act e x)) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (N.to m) v → Way L (N.to m) (w ∘ m) v → TermAt L a (Ix i F x ∘ m) →
      Has L (Place.right (exposed i F D₁ φ x ∘ m) a) v →
      Has L (similar (i+1) j (O ∘ m) (N.to m) (D₁ ∘ m) (z ∘ m)
        (act (e ∘ m) (below i (F ∘ m) (x ∘ m) a))) v →
      Has L (R₀ ∘ m) v) :
    Has E R₀ w := by
  let c := q.panel x₀
  let h' := q.target.changeSet z₀ (q.map x₀) c.code w₀ (q.paintedEq x₀ w₀) h
  refine c.casesAt q.target z₀ w₀ p h' ?_
  intro Y L m v t r v₀ l₀ t₀ h₀ g₀
  obtain ⟨_,a₀,a₁,a₂⟩ := (q.pull r).atPad (x₀.pull r) (z₀.pull r) v₀ t₀ h₀ g₀
  exact k r v₀ l₀ a₀ a₁ a₂

end Shift
end VTree

end IIR.Mahlo

end

section
/-! 当两边同时换成逐处等价的守卫，先沿投影把旧侧的等价搬进新双重否定。
    即使两侧取不同的名字表达式，结论仍然可供后续组合。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

variable {P' Q' : Row X}

theorem View.revise (g : View E i j R₀ R₁ π) (h : Kept E R₀ R₁ π l d P Q)
    (p : Fixed E R₀ c P') (q : Fixed E R₁ e Q')
    (a₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → (Has L (P ∘ m) v ↔ Has L (P' ∘ m) v))
    (b₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₁.to m) v → (Has L (Q ∘ m) v ↔ Has L (Q' ∘ m) v)) :
    Kept E R₀ R₁ π c e P' Q' := by
  refine ⟨p,q,?_⟩
  intro Y L m w r v₀
  let s := g.pull r
  refine Iff.trans ?_ ((h.agrees r v₀).trans (b₀ r v₀))
  exact s.target.exchangeBoth (s.form (p.typed.pull r)) (s.form (h.before.typed.pull r)) v₀
    fun z u₀ => (a₀ (r.comp z) (s.maps z u₀)).symm

theorem Kept.update (h : Kept E R₀ R₁ π l d P Q) (q : Fixed E R₁ e Q')
    (b₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₁.to m) v → (Has L (Q ∘ m) v ↔ Has L (Q' ∘ m) v)) :
    Kept E R₀ R₁ π l e P Q' :=
  ⟨h.before,q,fun r v₀ => (h.agrees r v₀).trans (b₀ r v₀)⟩

end Place
variable {F O : Obj X}

open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

def Synced (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Row X) (e x y : Obj X) :=
  Kept E M N π l j (similar i l F M D₀ x y)
    (similar (i+1) j O N D₁ (act e x) (act e y))

def ContainsImage (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Row X) (e x y : Obj X) :=
  Kept E M N π l j (member i l F M D₀ x y)
    (member (i+1) j O N D₁ (act e x) (act e y))

theorem Sense.interchange (s : Sense E i j F M D₀) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔ Has E (similar i j F M D₀ y x) w :=
  ⟨s.sym x₀ y₀ w₀,s.sym y₀ x₀ w₀⟩

theorem Shift.interchange (q : Shift E i l j F O M N D₀ D₁ π φ e)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : Synced E i l j F O M N D₀ D₁ π e x y) :
    Synced E i l j F O M N D₀ D₁ π e y x :=
  q.view.revise h (q.source.similarAt y₀ x₀) (q.target.similarAt (q.map y₀) (q.map x₀))
    (fun r w₀ => (q.source.pull r).interchange (x₀.pull r) (y₀.pull r) w₀)
    (fun r w₀ => (q.target.pull r).interchange ((q.map x₀).pull r) ((q.map y₀).pull r) w₀)

end VTree

end IIR.Mahlo

end

section
/-! 仅用原指标组成相对存在。像的一项成员可以按原分枝消去，
    所以其读数恰好保留。 -/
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

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

def sought (i j : Nat) (F O : Obj X) (N : Room X) (D₁ : Grid X)
    (e z x : Obj X) : Grid X :=
  fun q a => similar (i+1) j O N D₁ z (act e (below i F x (hold a))) q

def request (i j : Nat) (F O : Obj X) (N : Room X) (D₁ : Grid X)
    (φ e z x : Obj X) :=
  guardPair j (exposed i F D₁ φ x) (sought i j F O N D₁ e z x)

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem seekRows (z₀ : TermAt E z (Name (i+1) O)) (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (sought i j F O N D₁ e z x) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ =>
    (q.target.pull r).similarAt (z₀.pull r)
      ((q.pull r).map ((q.source.pull r).sub (x₀.pull r) a₀))⟩

theorem available (z₀ : TermAt E z (Name (i+1) O)) (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (request i j F O N D₁ φ e z x) :=
  (q.tracks x₀).second.guarded q.target.site (q.seekRows z₀ x₀)

theorem atImage (z₀ : TermAt E z (Name (i+1) O)) (x₀ : TermAt E x (Name i F))
    (w₀ : Here E N w) :
    Has E (someAt N (Ix i F x) (request i j F O N D₁ φ e z x)) w ↔
      Has E (member (i+1) j O N D₁ z (act e x)) w := by
  let p := q.available z₀ x₀
  let u := q.target
  constructor
  · intro h
    refine p.obtainSome u.site (u.memberAt z₀ (q.map x₀)) w₀ h ?_
    intro Y L m v a r v₀ _ a₀ h₀
    let k := q.pull r
    let x' := x₀.pull r
    let g₀ := (paired ((q.tracks x₀).second.item r a₀)
      ((q.seekRows z₀ x₀).item r a₀) v₀).mp h₀
    let d' := k.map (k.source.sub x' a₀)
    let z' := z₀.pull r
    exact k.target.changeMember d' z' (k.map x') v₀ (k.target.sym z' d' v₀ g₀.2)
      (k.send x' v₀ a₀ g₀.1)
  · intro h
    refine q.viaOld x₀ z₀ w₀ (p.anyRow u.site) h ?_
    intro Y L m v a r v₀ _ a₀ g₀ h₀
    exact (p.pull r).witness (u.site.pull r) v₀ a₀
      ((paired ((q.tracks x₀).second.item r a₀)
        ((q.seekRows z₀ x₀).item r a₀) v₀).mpr ⟨g₀,h₀⟩)

theorem migrate (b₀ : Reserved E l j M N π) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Obj Y},
      Arrow L E m → TermAt L b (Ix i F y ∘ m) →
      Synced L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m)
        (e ∘ m) (x ∘ m) (below i (F ∘ m) (y ∘ m) b)) :
    ContainsImage E i l j F O M N D₀ D₁ π e x y := by
  have u : Moves E M N π i l j (Ix i F y)
      (guardPair l (lantern i F D₀ y) (checks i l F M D₀ false x y))
      (request i j F O N D₁ φ e (act e x) y) :=
    ⟨size q.source.syntaxTy y₀,fun r t₀ =>
      (q.view.pull r).combine ((q.tracks y₀).link r t₀) (h r t₀)⟩
  exact (b₀.someRow u q.source.width).update (q.target.memberAt (q.map x₀) (q.map y₀))
    fun r w₀ => (q.pull r).atImage ((q.map x₀).pull r) (y₀.pull r) w₀

end Shift
end VTree

end IIR.Mahlo

end
