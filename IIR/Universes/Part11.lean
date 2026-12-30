import IIR.Universes.Part10

set_option autoImplicit false

section
/-! 守卫可见处的外延原则、成员的两项代换，都在相同位置和相同世界类型上取得。
    结果仍是原判断的开放证明。 -/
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

theorem insert (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (b₀ : TermAt E b (Ix i F y))
    (h : Has E (visible i F D₀ y b) w)
    (h₀ : Has E (similar i j F M D₀ x (below i F y b)) w) :
    Has E (member i j F M D₀ x y) w :=
  s.offer (rev := false) x₀ y₀ w₀ b₀ h h₀

theorem changeMember (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x y) w) (k : Has E (member i j F M D₀ x z) w) :
    Has E (member i j F M D₀ y z) w := by
  refine s.byMember x₀ z₀ w₀ (s.memberAt y₀ z₀) k ?_
  intro Y L m v b r v₀ l₀ b₀ g₀ h₀
  let t' := s.pull r
  let y' := y₀.pull r
  let z' := z₀.pull r
  let h' := (s.similarAt x₀ y₀).move r (w₀.pull r) v₀ l₀ (h.pull r)
  exact t'.insert y' z' v₀ b₀ g₀
    (t'.middle (x₀.pull r) y' (t'.sub z' b₀) v₀ h' h₀)

theorem changeSet (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ y z) w) (k : Has E (member i j F M D₀ x y) w) :
    Has E (member i j F M D₀ x z) w := by
  refine s.byMember x₀ y₀ w₀ (s.memberAt x₀ z₀) k ?_
  intro Y L m v b r v₀ l₀ b₀ g₀ h₀
  let t' := s.pull r
  let x' := x₀.pull r
  let z' := z₀.pull r
  let c := t'.sub (y₀.pull r) b₀
  let h' := ((s.criterion y₀ z₀ w₀).mp h).1 r v₀ l₀ b₀ g₀
  exact t'.changeMember c x' z' v₀ (t'.sym x' c v₀ h₀) h'

theorem replace (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (u₀ : TermAt E u (Name i F)) (v₀ : TermAt E v (Name i F)) (w₀ : Here E M w)
    (h : Has E (similar i j F M D₀ x u) w) (k : Has E (similar i j F M D₀ y v) w) :
    Has E (member i j F M D₀ x y) w ↔ Has E (member i j F M D₀ u v) w :=
  ⟨fun a => s.changeSet u₀ y₀ v₀ w₀ k (s.changeMember x₀ u₀ y₀ w₀ h a),
    fun a => s.changeSet x₀ v₀ y₀ w₀ (s.sym y₀ v₀ w₀ k)
      (s.changeMember u₀ x₀ v₀ w₀ (s.sym x₀ u₀ w₀ h) a)⟩

theorem extension (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (similar i j F M D₀ x y) w ↔
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L t (Name i (F ∘ m)) →
      (Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) t (x ∘ m)) v ↔
       Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) t (y ∘ m)) v) := by
  constructor
  · intro h Y L m v t r v₀ z t₀
    let u := s.pull r
    exact u.replace t₀ (x₀.pull r) t₀ (y₀.pull r) v₀ (u.self t₀ v₀)
      ((s.similarAt x₀ y₀).move r (w₀.pull r) v₀ z (h.pull r))
  · intro h
    refine s.byExtent x₀ y₀ w₀ ?_ ?_
    · intro Y L m v a r v₀ z a₀ k₀
      let u := s.pull r
      let c := x₀.pull r
      exact (h r v₀ z (u.sub c a₀)).mp (u.given c v₀ a₀ k₀)
    · intro Y L m v a r v₀ z a₀ k₀
      let u := s.pull r
      let c := y₀.pull r
      exact (h r v₀ z (u.sub c a₀)).mpr (u.given c v₀ a₀ k₀)

theorem conform (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : EqAt E x y (Name i F)) : Has E (similar i j F M D₀ x y) w :=
  (s.linkedVia s.computeAt y₀ y₀ x₀ w₀ (Grove.byRefl s.namesTy y₀ x₀ h.rev)).mp (s.self y₀ w₀)

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 对一个实有且在同名下不变的逐名稳定断言，通常的集合归纳从名字的 W 归纳取得。
    要求整个动机在某一指定层有对象表达式，不限定该层低于名字层。 -/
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
def Respects (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v x y : Obj Y⦄, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) x y) v →
    Has L (Place.right (H ∘ m) x) v → Has L (Place.right (H ∘ m) y) v

def MemberStep (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D H : Grid X) (x w : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v y : Obj Y⦄, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (M.to m) (D ∘ m) y (x ∘ m)) v →
    Has L (Place.right (H ∘ m) y) v

theorem Respects.pull (c : Respects E i j F M D₀ H) (r : Arrow L E m) :
    Respects L i j (F ∘ m) (M.to m) (D₀ ∘ m) (H ∘ m) :=
  fun ⦃_ _ _ _ _ _⦄ e => c (r.comp e)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem immediate (p : Batch E M (i+1) d (Name i F) H) (c : Respects E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (prior : Earlier E i F M x H) :
    MemberStep E i j F M D₀ H x w := by
  intro Y L m v y r v₀ _ y₀ k₀
  refine (s.pull r).byMember y₀ (x₀.pull r) v₀ (p.item r y₀) k₀ ?_
  intro Z K n t a e t₀ _ a₀ _ k
  let r' := r.comp e
  let u := s.pull r'
  let z := u.sub (x₀.pull r') a₀
  exact c r' z (y₀.pull e) t₀ (u.sym (y₀.pull e) z t₀ k) (prior r' t₀ a₀)

theorem setInduction (p : Batch E M (i+1) d (Name i F) H) (c : Respects E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      TermAt L y (Name i (F ∘ m)) → Here L (M.to m) v →
      MemberStep L i j (F ∘ m) (M.to m) (D₀ ∘ m) (H ∘ m) y v →
      Has L (Place.right (H ∘ m) y) v) :
    Has E (Place.right H x) w :=
  everyWorld s.syntaxTy s.site p x₀ w₀ fun r y₀ v₀ k =>
    step r y₀ v₀ ((s.pull r).immediate (p.pull r) (c.pull r) y₀ k)

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 给出一个名字的显式表示。只有构造子处要求指标和孩子的判断等式，
    守卫按每次实到的位置作逐点等价。 -/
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

structure Shows (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (I : Obj X) (H : Grid X) (g z : Obj X) : Prop where
  code : TermAt E z (Name i F)
  input : Batch E M i j I H
  body : TermAt E g (line I (Name i F))
  index : Same E (Ix i F z) I i
  childAt : EqAt E (child i F z) g (line I (Name i F))
  atGate : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w a : Obj Y},
    Arrow L E m → Here L (M.to m) w → TermAt L a (I ∘ m) →
    (Has L (visible i (F ∘ m) (D ∘ m) (z ∘ m) a) w ↔ Has L (Place.right (H ∘ m) a) w)

theorem Shows.pull (p : Shows E i j F M D₀ I H g z) (r : Arrow L E m) :
    Shows L i j (F ∘ m) (M.to m) (D₀ ∘ m) (I ∘ m) (H ∘ m) (g ∘ m) (z ∘ m) :=
  ⟨p.code.pull r,p.input.pull r,p.body.pull r,p.index.pull r,p.childAt.pull r,
    fun e => p.atGate (r.comp e)⟩

theorem Shows.alternative {H' : Grid X} (p : Shows E i j F M D₀ I H g z)
    (u : Batch E M i j I H')
    (c : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w a : Obj Y},
      Arrow L E m → Here L (M.to m) w → TermAt L a (I ∘ m) →
      (Has L (Place.right (H ∘ m) a) w ↔ Has L (Place.right (H' ∘ m) a) w)) :
    Shows E i j F M D₀ I H' g z :=
  ⟨p.code,u,p.body,p.index,p.childAt,fun r v₀ a₀ => (p.atGate r v₀ a₀).trans (c r v₀ a₀)⟩

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem guardEq (u₀ : TermAt E u F) (v₀ : TermAt E v F) (e₀ : EqAt E u v F)
    (w₀ : Here E M w) :
    Same E (atW (Place.right D₀ u) w) (atW (Place.right D₀ v) w) j := by
  let q := s.syntaxTy
  exact sameFill q ((s.light q.drop q.var).typed.use (w₀.pull q.drop)) u₀ v₀ e₀

theorem showNode (k : Form E I i) (h : TermAt E f (line I F))
    (p : TermAt E g (line I (Name i F))) :
    Shows E i j F M D₀ I (hi D₀ f) g (node i F I f g) :=
  by
    let e := s.syntaxTy
    let z₀ := make e k h p
    let t := sizeBeta e k h p
    refine ⟨z₀,s.guards k h,p,t,childBeta e k h p,?_⟩
    intro Y L m w a r w₀ a₀
    let f₀ := e.wk r
    let g₀ := (gates e z₀).conv (funEq (size e z₀) t e.same)
    let c := use (k.wk r) f₀ (g₀.pull r) a₀
    let e₀ := arrowEq (k.wk r) f₀ ((gatesBeta e k h p).pull r) a₀ a₀.same
    let b' := (s.pull r).guardEq c (use (k.wk r) f₀ (h.pull r) a₀) e₀ w₀
    exact ⟨fun z => z.byEq b',fun z => z.byEq b'.rev⟩

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 以任意已证表示直接读出集合成员，不把带点的指标当成全局可选的记录。 -/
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

variable {H : Grid X} {R₀ : Row X}

namespace Shows
variable (p : Shows E i j F M D₀ I H g z) (s : Sense E i j F M D₀)
include p

theorem field (a₀ : TermAt E a I) : TermAt E a (Ix i F z) :=
  a₀.conv p.index.rev

include s

theorem computeChild (a₀ : TermAt E a I) :
    EqAt E (below i F z a) (act g a) (Name i F) :=
  arrowEq p.input.size s.namesTy p.childAt a₀ a₀.same

theorem actual (a₀ : TermAt E a I) :
    TermAt E (act g a) (Name i F) :=
  use p.input.size s.namesTy p.body a₀

theorem put (w₀ : Here E M w) (a₀ : TermAt E a I) (h : Has E (Place.right H a) w) :
    Has E (member i j F M D₀ (act g a) z) w := by
  let c := p.field a₀
  let k := (p.atGate (Arrow.refl E) w₀ a₀).mpr h
  exact s.insert (p.actual s a₀) p.code w₀ c k
    (s.conform (p.actual s a₀) (s.sub p.code c) w₀ (p.computeChild s a₀).rev)

theorem enter (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (a₀ : TermAt E a I) (h : Has E (Place.right H a) w)
    (e₀ : Has E (similar i j F M D₀ x (act g a)) w) :
    Has E (member i j F M D₀ x z) w :=
  s.changeMember (p.actual s a₀) x₀ p.code w₀ (s.sym x₀ (p.actual s a₀) w₀ e₀)
    (p.put s w₀ a₀ h)

theorem casesAt (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (q : Fixed E M l R₀) (h : Has E (member i j F M D₀ x z) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (I ∘ m) →
      Has L (Place.right (H ∘ m) a) v →
      Has L (similar i j (F ∘ m) (M.to m) (D₀ ∘ m) (x ∘ m) (act (g ∘ m) a)) v →
      Has L (R₀ ∘ m) v) :
    Has E R₀ w := by
  refine s.byMember x₀ p.code w₀ q h ?_
  intro Y L m v a r v₀ z' a₀ b₀ h₀
  let d := s.pull r
  let p' := p.pull r
  let t := a₀.conv p'.index
  let c := p'.actual d t
  let u := d.sub p'.code a₀
  exact k r v₀ z' t ((p.atGate r v₀ t).mp b₀)
    (d.trans (x₀.pull r) u c v₀ h₀ (d.conform u c v₀ (p'.computeChild d t)))

end Shows
end VTree

end IIR.Mahlo

end

section
/-! 解释一批守卫时，实际使用的是同一条开放的对象族项。若位置本身在 i 层，
    对任意 i 层的稳定守卫族可用 λ 逐项取码。 -/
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

def words (M : Room X) : Grid X :=
  fun q a => closedAt M (fun _ w => a ⬝ w) q

def cite (i : Nat) (M : Room X) (I : Obj X) (H : Grid X) (g : Obj X) :=
  node i (family i M.pt) I (quoted H) g

theorem localWords (s : Site E i M) :
    Sense E i i (family i M.pt) M (words M) := by
  refine ⟨famTy s.points,s,Nat.le_refl _,?_⟩
  intro Y L m f r h
  have u : Fits L (M.to m) i (fun q w => f q ⬝ w) := by
    intro Z K n v e v₀
    exact mapType (s.points.wk (r.comp e)) (h.pull e) v₀
  exact ((s.pull r).stable u).levelAt (Nat.max_self _)

theorem localPresentation (s : Site E i M) (k : Batch E M i i I H)
    (u : TermAt E g (line I (Name i (family i M.pt)))) :
    Shows E i i (family i M.pt) M (words M) I H g (cite i M I H g) :=
  ((localWords s).showNode k.size (Registry.quoteAt s k) u).alternative k
    fun r w₀ a₀ => Registry.sameRow (s.pull r) (k.pull r) a₀ w₀

end VTree

end IIR.Mahlo

end

section
/-! 用真假之间的内等式作空指标。矛盾后的任意返回项是原 J 运输的结果。
    守卫可以是任意类型，因此没有预设 F 含一个真守卫。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

theorem Site.stopped (s : Site E i R₀) : Fixed E R₀ i R₀.stop := by
  refine ⟨s.stops,?_,?_⟩
  · intro Y L m v w r u₀ v₀ h z
    exact s.pass r u₀ v₀ h z
  · intro Y L m w r u₀ h
    let q := s.pull r
    exact q.against (q.fitsNo q.stops) u₀ h (q.dismiss q.stops u₀ fun _ _ _ z => z)

def yesRow (j : Nat) : Row X := fun _ _ => unit j

theorem yesAt (E : Base X) (j : Nat) (w : Obj X) : Has E (yesRow j) w :=
  ⟨_,Script.sole E j⟩

theorem yesFixed (E : Base X) (M : Room X) (j : Nat) : Fixed E M j (yesRow j) :=
  ⟨fun ⦃_ _ _ _⦄ _ _ => one _ _,
    fun ⦃_ _ _ _ _⦄ _ _ _ _ _ => yesAt _ _ _, fun _ _ _ => yesAt _ _ _⟩
def unrestricted (j : Nat) : Grid X := fun _ _ _ => unit j
theorem allInput (M : Room X) (j : Nat) (k : Form E A i) :
    Batch E M i j A (unrestricted j) :=
  ⟨k,fun _ _ => yesFixed _ _ _⟩

end Place

open Place
open Place.Registry (pad up forget retract)
namespace VTree
variable {F g : Obj X} {M : Room X} {D₀ : Grid X}

def contradiction : Obj X := hold (ident 0 Write.bool Write.yes Write.no)
theorem contraTy (E : Base X) : Form E contradiction 0 :=
  idForm (bit E) (trueBit E) (falseBit E)
def toBase (i : Nat) (x : Obj X) :=
  match i with
  | 0 => x
  | j+1 => forget 0 (j+1) contradiction x

theorem toBaseAt (x₀ : TermAt E x (void i)) : TermAt E (toBase i x) contradiction := by
  cases i with
  | zero => exact x₀
  | succ j => exact project (contraTy E) (one E (j+1)) x₀

def trivialize (i j : Nat) (A : Obj X) := abs (fun q =>
  transport 0 j Write.bool (either j (hold (unit j)) A q.1)
    Write.yes Write.no (toBase i Prod.snd q) (star j))

theorem trivializeAt (i : Nat) (k : Form E A j) :
    TermAt E (trivialize i j A) (line (void i) A) := by
  let n := voidType E i
  let B := k.wk n.drop
  let u₀ := one n.bind j
  let e := toBaseAt n.var
  let q := IIR.Mahlo.branchType u₀ B
  let b := (Script.sole n.bind j).conv (chooseSide u₀ B true).rev
  exact funLam n k
    ((Script.move (bit n.bind) q (trueBit _) (falseBit _) e b).conv (chooseSide u₀ B false))

theorem impossible (k : Form E A j) (x₀ : TermAt E x (void i)) : Able E A :=
  ⟨_,use (voidType E i) k (trivializeAt i k) x₀⟩

def empty (i : Nat) (F : Obj X) :=
  node i F (void i) (trivialize i (i+1) F) (trivialize i (i+1) (Name i F))

theorem emptyAt (h : Form E F (i+1)) : TermAt E (empty i F) (Name i F) :=
  make h (voidType E i) (trivializeAt i h) (trivializeAt i (names h))

theorem Sense.emptyIndex (s : Sense E i j F M D₀) :
    Same E (Ix i F (empty i F)) (void i) i :=
  sizeBeta s.syntaxTy (voidType E i) (trivializeAt i s.syntaxTy) (trivializeAt i s.namesTy)

theorem Sense.emptyHasNone (s : Sense E i j F M D₀) (x₀ : TermAt E x (Name i F)) :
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

end IIR.Mahlo

end

section
/-! 真守卫可带入任何一族实际名字。旧域上提后的全部名字、新要求给出的
    任一开参数族，均有这种表示。 -/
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

structure Lit (E : Base X) (F : Obj X) (M : Room X) (D : Grid X) (t : Obj X) : Prop where
  typed : TermAt E t F
  on : Everywhere E M (Place.right D t)

theorem Lit.pull (p : Lit E F M D₀ t) (r : Arrow L E m) :
    Lit L (F ∘ m) (M.to m) (D₀ ∘ m) (t ∘ m) :=
  ⟨p.typed.pull r,Everywhere.pull p.on r⟩

def bright (i : Nat) : Obj X := hold (lam fun _ => unit i)

theorem alwaysOn (s : Site E i M) : Lit E (family i M.pt) M (words M) (bright i) := by
  let h := constant s.points (one E i)
  refine ⟨h,?_⟩
  intro Y L m v r v₀
  let u := s.pull r
  have z₀ : Fits L (M.to m) i (fun q w => bright i (m q) ⬝ w) := by
    intro Z K n w e t₀
    exact mapType (s.points.wk (r.comp e)) (h.pull (r.comp e)) t₀
  refine u.dismiss (u.fitsNo z₀) v₀ ?_
  intro Z K n w e t₀ _ k
  let b := s.points.wk (r.comp e)
  let a := (Script.sole K i).conv (constBeta b t₀ (one K i)).rev
  exact (u.pull e).against (z₀.pull e) t₀ k ⟨_,a⟩

def plainFamily (i : Nat) (F t I g : Obj X) :=
  node i F I (simple t) g

theorem Sense.entire (s : Sense E i j F M D₀) (p : Lit E F M D₀ t)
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

theorem Sense.atAll (s : Sense E i j F M D₀) (p : Lit E F M D₀ t)
    (h : Form E I i) (u : TermAt E g (line I (Name i F)))
    (w₀ : Here E M w) (a₀ : TermAt E a I) :
    Has E (member i j F M D₀ (act g a) (plainFamily i F t I g)) w :=
  (s.entire p h u).put s w₀ a₀ (yesAt E j w)

theorem Sense.each (s : Sense E i j F M D₀) (p : Lit E F M D₀ t)
    (h : Form E I i) (u : TermAt E g (line I (Name i F)))
    (w₀ : Here E M w) (a₀ : TermAt E a I)
    (x₀ : TermAt E x (Name i F)) (r₀ : EqAt E (act g a) x (Name i F)) :
    Has E (member i j F M D₀ x (plainFamily i F t I g)) w := by
  let d := s.entire p h u
  exact d.enter s x₀ w₀ a₀ (yesAt E j w) (s.conform x₀ (d.actual s a₀) w₀ r₀.rev)

end VTree

end IIR.Mahlo

end

section
/-! KP 的配对只需两项都在所给名字中。这里以提升后的布尔作真实分枝，
    两个槽的开放判断计算在相同语境下进行。 -/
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

def chooseName (i : Nat) (F x y : Obj X) : Obj X := fun q =>
  lam (choose (i+1) (lam fun _ => Name i F q) (x q) (y q))

def pairNames (i : Nat) (F t x y : Obj X) :=
  plainFamily i F t (pad 0 i (hold Write.bool)) (spread 0 i (hold Write.bool) (chooseName i F x y))

namespace Sense
variable (s : Sense E i j F M D₀)
include s
theorem chooseCase (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (a₀ : TermAt E a (hold Write.bool)) :
    TermAt E (fun q => choose (i+1) (lam fun _ => Name i F q) (x q) (y q) (a q)) (Name i F) := by
  let b := bit E
  let k := s.namesTy
  let p := constant b k
  let u := x₀.conv (constBeta b (trueBit _) k).rev
  let v := y₀.conv (constBeta b (falseBit _) k).rev
  exact (byBit p u v a₀).conv (constBeta b a₀ k)

theorem choicesAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    TermAt E (chooseName i F x y) (line (hold Write.bool) (Name i F)) := by
  let b := bit E
  exact funLam b s.namesTy ((s.pull b.drop).chooseCase (x₀.pull b.drop) (y₀.pull b.drop) b.var)

theorem chooseNameBeta (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (r : Bool) :
    EqAt E (act (chooseName i F x y) (Place.side r)) (if r then x else y) (Name i F) := by
  let b := bit E
  let k := s.namesTy
  let p := constant b k
  let u := x₀.conv (constBeta b (trueBit _) k).rev
  let v := y₀.conv (constBeta b (falseBit _) k).rev
  let q := ((s.pull b.drop).chooseCase (x₀.pull b.drop) (y₀.pull b.drop) b.var)
  refine (Script.beta b (k.wk b.drop) q (sideAt E r)).thenEq ?_
  cases r
  · exact ((((bitLaw E (i+1) false).arg p).arg u).arg v).eq.conv (constBeta b (falseBit _) k)
  · exact ((((bitLaw E (i+1) true).arg p).arg u).arg v).eq.conv (constBeta b (trueBit _) k)

theorem pairedAt (p : Lit E F M D₀ t)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    TermAt E (pairNames i F t x y) (Name i F) :=
  (s.entire p ((timesForm (bit E) (one E i)).level (Nat.zero_max _))
    (spreadAt (bit E) s.namesTy (s.choicesAt x₀ y₀))).code

theorem pairedSide (p : Lit E F M D₀ t)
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

theorem pairing (p : Lit E F M D₀ t)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (member i j F M D₀ x (pairNames i F t x y)) w ∧
      Has E (member i j F M D₀ y (pairNames i F t x y)) w :=
  ⟨s.pairedSide p x₀ y₀ w₀ true,s.pairedSide p x₀ y₀ w₀ false⟩

end Sense
end VTree

end IIR.Mahlo

end

section
/-! 先取一个小指标，再按它取一列小指标。用 Σ 打包两层实际参数，
    由显式代入规则推导二元体作用于一对开项的计算律。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

namespace Grove
variable {T : Obj X} {d : Family X} {V : Obj ((X × Term) × Term)}

def unpacked (i : Nat) (A : Obj X) (d : Family X) : X × Term → (X × Term) × Term :=
  fun q => ((q.1,fst i A d (hold q.2) q.1),snd i A d (hold q.2) q.1)
def flatten (i : Nat) (A : Obj X) (d : Family X) (V : Obj ((X × Term) × Term)) :=
  abs (V ∘ unpacked i A d)
def insertTwo (V : Obj ((X × Term) × Term)) (a b : Obj X) : Obj X :=
  fun q => V ((q,a q),b q)

namespace Pairing
variable (p : Pairing E i T A d)
include p

theorem unpacking : Arrow p.total.bind p.tail.bind (unpacked i A d) := by
  let q := p.pull p.total.drop
  let v := p.total.var
  exact along (along p.total.drop p.first (q.left v)) p.tail (q.right v)

theorem flatAt (k : Form E B j) (v₀ : TermAt p.tail.bind V (again B)) :
    TermAt E (flatten i A d V) (line T B) :=
  funLam p.total k (v₀.pull p.unpacking)

theorem flatBeta (k : Form E B j) (v₀ : TermAt p.tail.bind V (again B))
    (a₀ : TermAt E a A) (b₀ : TermAt E b (fill d a)) :
    EqAt E (act (flatten i A d V) (link i A d a b)) (insertTwo V a b) B := by
  let z := p.join a₀ b₀
  let c := (reflChange (Arrow.refl E)).more p.first a₀ (p.left z) (p.beta₁ a₀ b₀).rev
  let e := c.more p.tail b₀ (p.right z) (p.beta₂ a₀ b₀).rev
  let u := Script.beta p.total (k.wk p.total.drop) (v₀.pull p.unpacking) z
  exact u.thenEq (e.onValue (k.wk (p.first.drop.comp p.tail.drop)) v₀).rev

end Pairing
end Grove

end IIR.Mahlo

end
