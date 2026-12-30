import IIR.Forcing.Part01

set_option autoImplicit false

section
/-! 输入允许是域内任意名字，未指定其原像。
    见证以稳定消去方式在该域中取得，不把局部原像误作全局选择。 -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

theorem AllSolved.change (r : Regular E i j F M D₀ C)
    (h : AllSolved E i j F M D₀ C x b w)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (v₀ : Here E M v)
    (e : Way E M w v)
    (k : Has E (similar i j F M D₀ x y) v) :
    AllSolved E i j F M D₀ C y b v := by
  intro Y L m u z d u₀ l z₀ g
  let s := r.interpret
  let c := s.site.chain d (w₀.pull d) (v₀.pull d) u₀ (e.pull d) l
  let p := (s.similarAt x₀ y₀).move d (v₀.pull d) u₀ l (k.pull d)
  let t := s.pull d
  exact h d u₀ c z₀ (t.changeSet z₀ (y₀.pull d) (x₀.pull d)
    u₀ (t.sym (x₀.pull d) (y₀.pull d) u₀ p) g)

def LocalCollection (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D₀ : Grid X)
    (C : Matrix X) (u : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w x : Obj Y}, Arrow L E m →
  Here L (M.to m) w → TermAt L x (Name i (F ∘ m)) →
  Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) x (u ∘ m)) w →
  AllSolved L i j (F ∘ m) (M.to m) (D₀ ∘ m) (C ∘ m) x (u ∘ m) w →
  ∀ {d : Nat} {P : Row Y}, Fixed L (M.to m) d P →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y} {v b : Obj Z}, Arrow K L n →
      Here K (M.to (m ∘ n)) v → Way K (M.to (m ∘ n)) (w ∘ n) v →
      TermAt K b (Name i (F ∘ (m ∘ n))) →
      Has K (member i j (F ∘ m ∘ n) (M.to (m ∘ n)) (D₀ ∘ m ∘ n) b (u ∘ m ∘ n)) v →
      AllSolved K i j (F ∘ m ∘ n) (M.to (m ∘ n)) (D₀ ∘ m ∘ n)
        (C ∘ m ∘ n) (x ∘ n) b v → Has K (P ∘ n) v) → Has L P w

end VTree

end IIR.Mahlo

end

section
/-! 每座小位置都有真正的后继位置，后者含有全部旧名组成的传递对象。
    在二元式逐对保留时，这个对象满足相应的内部收集。 -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

namespace Inner

def stage (i : Nat) (M : Room X) := later i M (family i M.pt)
def projectAt (i : Nat) (M : Room X) := back i M (family i M.pt)
def code (i : Nat) (M : Room X) := quoted (forwards (stage i M) (projectAt i M) (words M))
def carry (i : Nat) (M : Room X) :=
  translate i (stage i M) (projectAt i M) (words M) (family i M.pt)
def image (i : Nat) (M : Room X) (x : Obj X) := act (carry i M) x

variable (s : Site E i M)
include s
theorem store : Menu.Shelf E i M (localNames i M) :=
  ⟨s,(localWords s).namesTy⟩

theorem large : Site E (i+1) (stage i M) := (store s).enlarged
theorem reserved : Reserved E i (i+1) M (stage i M) (projectAt i M) := (store s).reserved
theorem shift : Shift E i i (i+1) (family i M.pt) (family (i+1) (stage i M).pt)
    M (stage i M) (words M) (words (stage i M)) (projectAt i M) (code i M) (carry i M) :=
  shiftAt (localWords s) (reserved s).toView (Nat.le_succ _)

theorem lift (x₀ : TermAt E x (localNames i M)) :
    TermAt E (image i M x) (localNames (i+1) (stage i M)) := (shift s).map x₀

end Inner
end VTree

end IIR.Mahlo

end

section
/-! 有界存在取真实小分枝，不在名字全型上取量词。
    消去时仍可将任意换基、任一未来名字作见证。 -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

variable {R₁ : Row X}

structure Statement (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D G : Grid X) :
    Prop where
  sense : Sense E i j F M D
  dataAt : Batch E M (i+1) j (Name i F) G
  same : Respects E i j F M D G

def find (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) (G : Grid X) :=
  someAt M (Ix i F x) (screened i j F D x G)

namespace Statement
variable (p : Statement E i j F M D₀ G)
include p

theorem pull (r : Arrow L E m) :
    Statement L i j (F ∘ m) (M.to m) (D₀ ∘ m) (G ∘ m) :=
  ⟨p.sense.pull r,p.dataAt.pull r,p.same.pull r⟩

theorem belowAt (x₀ : TermAt E x (Name i F)) :
    Fixed E M j (find i j F M D₀ x G) :=
  ((p.sense.chooseChild x₀ p.dataAt).anyRow p.sense.site).levelAt
    (by have := p.sense.width; omega)

theorem actual (x₀ : TermAt E x (Name i F))
    (w₀ : Here E M w) (a₀ : TermAt E a (Ix i F x))
    (g : Has E (visible i F D₀ x a) w) (d : Has E (Place.right G (below i F x a)) w) :
    Has E (find i j F M D₀ x G) w :=
  (p.sense.chooseChild x₀ p.dataAt).witness p.sense.site w₀ a₀
    ((p.sense.refineAt x₀ p.dataAt a₀ w₀).mpr ⟨g,d⟩)

theorem give (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (y₀ : TermAt E y (Name i F))
    (h : Has E (member i j F M D₀ y x) w) (d : Has E (Place.right G y) w) :
    Has E (find i j F M D₀ x G) w := by
  refine p.sense.byMember y₀ x₀ w₀ (p.belowAt x₀) h ?_
  intro Y L m v a r v₀ e a₀ g k
  let s := p.pull r
  let x' := x₀.pull r
  let z := (p.dataAt.part y₀).move r (w₀.pull r) v₀ e (d.pull r)
  exact s.actual x' v₀ a₀ g (p.same r (y₀.pull r) (s.sense.sub x' a₀) v₀ k z)

theorem useAt (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (t : Fixed E M d T) (h : Has E (find i j F M D₀ x G) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) y (x ∘ m)) v →
      Has L (Place.right (G ∘ m) y) v → Has L (T ∘ m) v) : Has E T w := by
  let s := p.sense
  refine (s.chooseChild x₀ p.dataAt).obtainSome s.site t w₀ h ?_
  intro Y L m v a r v₀ e a₀ g
  let u := s.pull r
  let x' := x₀.pull r
  let z := (u.refineAt x' (p.dataAt.pull r) a₀ v₀).mp g
  exact k r v₀ e (u.sub x' a₀) (u.given x' v₀ a₀ z.1) z.2

theorem exchange (q : Statement E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (c : Has E (similar i j F M D₀ x y) w)
    (r : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L t (Name i (F ∘ m)) →
      Has L (Place.right (G ∘ m) t) v → Has L (Place.right (H ∘ m) t) v)
    (h : Has E (find i j F M D₀ x G) w) : Has E (find i j F M D₀ y H) w := by
  refine p.useAt x₀ w₀ (q.belowAt y₀) h ?_
  intro Y L m v z d v₀ e z₀ f k
  let g := (p.sense.similarAt x₀ y₀).move d (w₀.pull d) v₀ e (c.pull d)
  let u := q.pull d
  exact u.give (y₀.pull d) v₀ z₀
    (u.sense.changeSet z₀ (x₀.pull d) (y₀.pull d) v₀ g f) (r d v₀ e z₀ k)

end Statement
end VTree

end IIR.Mahlo

end

section
/-! 像内的有界存在读成对旧分枝的相对存在。指向新树时
    允许使用未给定原像的成员，只在消去时取得真实旧指标。 -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

variable {R₁ : Row X}

def oldTrial (i j : Nat) (F : Obj X) (D₁ : Grid X) (φ e x : Obj X) (H : Grid X) :=
  guardPair j (exposed i F D₁ φ x) (fun r a => H r (e r ⬝ (child i F x r ⬝ a)))

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
variable (p : Statement E (i+1) j O N D₁ H)
include q p

theorem oldFields (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (oldTrial i j F D₁ φ e x H) := by
  refine (q.tracks x₀).second.guarded q.target.site ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a r a₀
  let z := q.pull r
  exact p.dataAt.item r (z.map (z.source.sub (x₀.pull r) a₀))

theorem byField (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (g : Has E (someAt N (Ix i F x) (oldTrial i j F D₁ φ e x H)) w) :
    Has E (find (i+1) j O N D₁ (act e x) H) w := by
  refine (q.oldFields p x₀).obtainSome q.target.site (p.belowAt (q.map x₀)) w₀ g ?_
  intro Y L m v a r v₀ _ a₀ h
  let z := q.pull r
  let u := p.pull r
  let x' := x₀.pull r
  let y := z.map (z.source.sub x' a₀)
  let c := (paired (z.visibleMap x' a₀).after (u.dataAt.part y) v₀).mp h
  exact u.give (z.map x') v₀ y (z.send x' v₀ a₀ c.1) c.2

theorem toField (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (g : Has E (find (i+1) j O N D₁ (act e x) H) w) :
    Has E (someAt N (Ix i F x) (oldTrial i j F D₁ φ e x H)) w := by
  let r := q.oldFields p x₀
  let t := r.anyRow q.target.site
  refine p.useAt (q.map x₀) w₀ t g ?_
  intro Y L m v y f v₀ _ y₀ d h
  let s := q.pull f
  refine s.viaOld (x₀.pull f) y₀ v₀ (t.pull f) d ?_
  intro Z K n u a k u₀ δ a₀ b z
  let φ := f.comp k
  let p' := p.pull φ
  let s' := q.pull φ
  let y' := s'.map (s'.source.sub (x₀.pull φ) a₀)
  let g' := (p.dataAt.item f y₀).move k (v₀.pull k) u₀ δ (h.pull k)
  let c := p.same φ (y₀.pull k) y' u₀ z g'
  exact (r.pull φ).witness s'.target.site u₀ a₀
    ((paired (s'.visibleMap (x₀.pull φ) a₀).after (p'.dataAt.part y') u₀).mpr ⟨b,c⟩)

end Shift
end VTree

end IIR.Mahlo

end

section
/-! 保留投影对有界存在封闭。仅要求原指标的全称覆盖，
    不要求所有新成员先有旧名代表。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

variable {R₁ : Row X}

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
variable (p : Statement E (i+1) j O N D₁ H)
variable (z : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
  TermAt L y (Name i (F ∘ m)) → Kept L (M.to m) (N.to m) (π ∘ m) l j
    (Place.right (G ∘ m) y) (Place.right (H ∘ m) (act (e ∘ m) y)))
include q z

theorem moving (r : Reserved E l j M N π) (x₀ : TermAt E x (Name i F)) :
    Moves E M N π i l j (Ix i F x) (screened i l F D₀ x G)
      (oldTrial i j F D₁ φ e x H) := by
  refine ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a f a₀
  let t := q.pull f
  let y := x₀.pull f
  exact (r.pull f).combine (t.visibleMap y a₀) (z f (t.source.sub y a₀))

include p
theorem existsKept (r : Reserved E l j M N π) (x₀ : TermAt E x (Name i F)) :
    Kept E M N π l j (find i l F M D₀ x G)
      (find (i+1) j O N D₁ (act e x) H) := by
  let k := r.someRow (q.moving z r x₀) q.source.width
  refine ⟨k.before,p.belowAt (q.map x₀),?_⟩
  intro Y L m w f w₀
  let t := q.pull f
  let y := x₀.pull f
  let p' := p.pull f
  exact (k.agrees f w₀).trans ⟨t.byField p' y w₀,t.toField p' y w₀⟩

end Shift
end VTree

end IIR.Mahlo

end

section
/-! 直接覆盖参照演算的全部 SetLogic.Matrix。四条规则的解码保留原公式，
    析取和有界全称仅按原 neg 的句法定义还原。 -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

variable {R₁ : Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

inductive Code : Nat → Type where
  | mem {k : Nat} (x y : Fin k) : Code k
  | deny {k : Nat} (t : Code k) : Code k
  | meet {k : Nat} (t u : Code k) : Code k
  | seek {k : Nat} (y : Fin k) (t : Code (k+1)) : Code k

def formula : {k : Nat} → Code k → SetLogic.F k
  | _, .mem x y => .mem x y
  | _, .deny t => SetLogic.neg (formula t)
  | _, .meet t u => .and (formula t) (formula u)
  | _, .seek y t => SetLogic.bex y (formula t)

theorem involution (A : SetLogic.F k) : SetLogic.neg (SetLogic.neg A) = A := by
  induction A <;> simp_all only [SetLogic.neg]

theorem reify {A : SetLogic.F k} (h : SetLogic.Matrix A) : ∃ t, formula t = A := by
  induction h with
  | @pos n x y => exact ⟨.mem x y,rfl⟩
  | @negated n x y => exact ⟨.deny (.mem x y),rfl⟩
  | both _ _ h₀ k₀ =>
    obtain ⟨t,rfl⟩ := h₀
    obtain ⟨u,rfl⟩ := k₀
    exact ⟨.meet t u,rfl⟩
  | either _ _ h₀ k₀ =>
    obtain ⟨t,rfl⟩ := h₀
    obtain ⟨u,rfl⟩ := k₀
    exact ⟨.deny (.meet (.deny t) (.deny u)),by simp only [formula,SetLogic.neg,involution]⟩
  | @every n x A _ h₀ =>
    obtain ⟨t,rfl⟩ := h₀
    exact ⟨.deny (.seek x (.deny t)),by simp only [formula,SetLogic.bex,SetLogic.ball,SetLogic.neg,involution]⟩
  | @some n x A _ h₀ =>
    obtain ⟨t,rfl⟩ := h₀
    exact ⟨.seek x t,rfl⟩

def val (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) :
    {k : Nat} → Code k → (Fin k → Obj X) → Row X
  | _, .mem x y, ρ => member i j F M D (ρ x) (ρ y)
  | _, .deny t, ρ => Place.no M (val i j F M D t ρ)
  | _, .meet t u, ρ => both j (val i j F M D t ρ) (val i j F M D u ρ)
  | _, .seek y t, ρ => find i j F M D (ρ y)
      (fun r a => val i j F M D t (SetLogic.cons (hold a) ρ) r)

def openAt (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (T : Code (k+1)) (ρ : Fin k → Obj X) : Grid X :=
  fun r a => val i j F M D T (SetLogic.cons (hold a) ρ) r
def change (ρ : Fin k → Obj X) (m : Y → X) : Fin k → Obj Y := fun t => ρ t ∘ m

theorem consChange (x : Obj X) (ρ : Fin k → Obj X) (m : Y → X) :
    change (SetLogic.cons x ρ) m = SetLogic.cons (x ∘ m) (change ρ m) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem shiftVal (A : Code k) (ρ : Fin k → Obj X) (m : Y → X) :
    val i j F M D₀ A ρ ∘ m =
      val i j (F ∘ m) (M.to m) (D₀ ∘ m) A (change ρ m) := by
  induction A with
  | mem x y => rfl
  | deny t h =>
    change Place.no (M.to m) (val i j F M D₀ t ρ ∘ m) = _
    rw [h, val]
  | meet t u h g =>
    change both j (val i j F M D₀ t ρ ∘ m) (val i j F M D₀ u ρ ∘ m) = _
    rw [h,g,val]
  | seek y t h =>
    have e : openAt i j F M D₀ t ρ ∘ m =
        openAt i j (F ∘ m) (M.to m) (D₀ ∘ m) t (change ρ m) := by
      funext r a
      have k := h (SetLogic.cons (hold a) ρ)
      rw [consChange] at k
      exact congrFun k r
    change find i j (F ∘ m) (M.to m) (D₀ ∘ m) (ρ y ∘ m)
        (openAt i j F M D₀ t ρ ∘ m) = _
    rw [e]
    rfl

theorem agrees (A : Code k) (ρ σ : Fin k → Obj X) (r : X)
    (h : ∀ t, ρ t r = σ t r) : val i j F M D₀ A ρ r = val i j F M D₀ A σ r := by
  let m := fun _ : Unit => r
  have h' : change ρ m = change σ m := funext fun t => funext fun _ => h t
  have e : val i j F M D₀ A ρ ∘ m = val i j F M D₀ A σ ∘ m := by
    rw [shiftVal,shiftVal,h']
  exact congrFun e ()

theorem shiftOpen (A : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) :
    openAt i j F M D₀ A ρ ∘ m =
      openAt i j (F ∘ m) (M.to m) (D₀ ∘ m) A (change ρ m) := by
  funext r a
  have k := shiftVal (i:=i) (j:=j) (F:=F) (M:=M) (D₀:=D₀) A (SetLogic.cons (hold a) ρ) m
  rw [consChange] at k
  exact congrFun k r

theorem entry (A : Code (k+1)) (ρ : Fin k → Obj X) (x : Obj X) :
    Place.right (openAt i j F M D₀ A ρ) x = val i j F M D₀ A (SetLogic.cons x ρ) := by
  funext r
  apply agrees A (SetLogic.cons (hold (x r)) ρ)
  intro t
  cases t using Fin.cases <;> rfl

end Bounded
end VTree

end IIR.Mahlo

end

section
/-! 参数列按真名逐项形成。替换及有界量词进入新变元时，
    保留同名的证据只要求在当前观察点成立。 -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

variable {R₁ : Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

def Env (E : Base X) (i : Nat) (F : Obj X) (ρ : Fin k → Obj X) : Prop :=
  ∀ z, TermAt E (ρ z) (Name i F)

def Align (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (ρ σ : Fin k → Obj X) (w : Obj X) : Prop :=
  ∀ z, Has E (similar i j F M D (ρ z) (σ z)) w

theorem Env.pull (h : Env E i F ρ) (r : Arrow L E m) :
    Env L i (F ∘ m) (change ρ m) := fun z => (h z).pull r

theorem Env.more (h : Env E i F ρ) (x₀ : TermAt E x (Name i F)) :
    Env E i F (SetLogic.cons x ρ) := by
  intro z
  cases z using Fin.cases with
  | zero => exact x₀
  | succ a => exact h a

theorem Align.more (h : Align E i j F M D₀ ρ σ w)
    (p : Has E (similar i j F M D₀ x y) w) :
    Align E i j F M D₀ (SetLogic.cons x ρ) (SetLogic.cons y σ) w := by
  intro z
  cases z using Fin.cases with
  | zero => exact p
  | succ a => exact h a

theorem Env.align (h : Env E i F ρ) (s : Sense E i j F M D₀) (w₀ : Here E M w) :
    Align E i j F M D₀ ρ ρ w := fun z => s.self (h z) w₀

theorem Align.symm (h : Align E i j F M D₀ ρ σ w)
    (s : Sense E i j F M D₀) (p : Env E i F ρ) (q : Env E i F σ) (w₀ : Here E M w) :
    Align E i j F M D₀ σ ρ w :=
  fun z => s.sym (p z) (q z) w₀ (h z)

theorem Align.push {u : Obj Y} (h : Align E i j F M D₀ ρ σ w)
    (s : Sense E i j F M D₀) (p : Env E i F ρ) (q : Env E i F σ) (w₀ : Here E M w)
    (r : Arrow L E m) (u₀ : Here L (M.to m) u) (z : Way L (M.to m) (w ∘ m) u) :
    Align L i j (F ∘ m) (M.to m) (D₀ ∘ m) (change ρ m) (change σ m) u :=
  fun t => (s.similarAt (p t) (q t)).move r (w₀.pull r) u₀ z ((h t).pull r)

structure Works (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (A : Code k) : Prop where
  model : Sense E i j F M D
  valid : ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ : Fin k → Obj Y}, Arrow L E m →
    Env L i (F ∘ m) ρ → Fixed L (M.to m) j (val i j (F ∘ m) (M.to m) (D ∘ m) A ρ)
  cohere : ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ σ : Fin k → Obj Y} {v : Obj Y},
    Arrow L E m → Env L i (F ∘ m) ρ → Env L i (F ∘ m) σ → Here L (M.to m) v →
    Align L i j (F ∘ m) (M.to m) (D ∘ m) ρ σ v →
    Has L (val i j (F ∘ m) (M.to m) (D ∘ m) A ρ) v →
    Has L (val i j (F ∘ m) (M.to m) (D ∘ m) A σ) v

namespace Works
variable {P : Code k} {A : Code (k+1)}

theorem pull (h : Works E i j F M D₀ P) (r : Arrow L E m) :
    Works L i j (F ∘ m) (M.to m) (D₀ ∘ m) P :=
  ⟨h.model.pull r,fun e => h.valid (r.comp e),fun e => h.cohere (r.comp e)⟩

theorem point (h : Works E i j F M D₀ P) (p : Env E i F ρ) :
    Fixed E M j (val i j F M D₀ P ρ) := h.valid (Arrow.refl E) p

theorem scope (h : Works E i j F M D₀ A) (p : Env E i F ρ) :
    Statement E i j F M D₀ (openAt i j F M D₀ A ρ) := by
  refine ⟨h.model,⟨h.model.namesTy,?_⟩,?_⟩
  · intro Y L m a r a₀
    rw [shiftOpen,entry]
    exact h.valid r ((p.pull r).more a₀)
  · intro Y L m v a b r a₀ b₀ v₀ h'
    rw [shiftOpen,entry,entry]
    let q := p.pull r
    exact h.cohere r (q.more a₀) (q.more b₀) v₀ ((q.align (h.model.pull r) v₀).more h')
end Works

end Bounded
end VTree

end IIR.Mahlo

end

section
/-! 任意实际层上的有界判断。求否定时必须在所有后续语境及位置传送同名。
    每个子公式都取得同一层的小断言和双重否定消去。 -/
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

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

variable {R₁ : Row X}

namespace Bounded
variable {k : Nat} {ρ σ : Fin k → Obj X}

namespace Works
variable {C B : Code k} {A : Code (k+1)}

theorem atom (s : Sense E i j F M D₀) (a b : Fin k) :
    Works E i j F M D₀ (.mem a b) := by
  refine ⟨s,?_,?_⟩
  · intro Y L m ρ r p
    exact (s.pull r).memberAt (p a) (p b)
  · intro Y L m ρ σ v r p q v₀ c
    exact ((s.pull r).replace (p a) (p b) (q a) (q b) v₀ (c a) (c b)).mp

theorem conj (h : Works E i j F M D₀ C) (g : Works E i j F M D₀ B) :
    Works E i j F M D₀ (.meet C B) := by
  refine ⟨h.model,?_,?_⟩
  · intro Y L m ρ r p
    exact (h.model.site.pull r).meetAt (h.valid r p) (g.valid r p)
  · intro Y L m ρ σ v r p q v₀ c hh
    let z := (paired (h.valid r p) (g.valid r p) v₀).mp hh
    exact (paired (h.valid r q) (g.valid r q) v₀).mpr
      ⟨h.cohere r p q v₀ c z.1,g.cohere r p q v₀ c z.2⟩

theorem inverse (h : Works E i j F M D₀ C) :
    Works E i j F M D₀ (.deny C) := by
  refine ⟨h.model,?_,?_⟩
  · intro Y L m ρ r p
    exact (h.valid r p).flip (h.model.site.pull r)
  · intro Y L m ρ σ v r p q v₀ c hh
    let s := h.model.pull r
    refine s.site.dismiss (h.valid r q).typed v₀ ?_
    intro Z K n b t b₀ e h'
    let jh := (c.symm s p q v₀).push s q p v₀ t b₀ e
    rw [shiftVal] at h'
    refine (s.site.pull t).refute ((h.valid r p).typed.pull t) (v₀.pull t) (hh.pull t) b₀ e ?_
    rw [shiftVal]
    exact h.cohere (r.comp t) (q.pull t) (p.pull t) b₀ jh h'

theorem existsOf (h : Works E i j F M D₀ A) (a : Fin k) :
    Works E i j F M D₀ (.seek a A) := by
  refine ⟨h.model,?_,?_⟩
  · intro Y L m ρ r p
    exact ((h.pull r).scope p).belowAt (p a)
  · intro Y L m ρ σ v r p q v₀ c
    let s := h.model.pull r
    let g := h.pull r
    refine (g.scope p).exchange (H:=openAt i j (F ∘ m) (M.to m) (D₀ ∘ m) A σ) (g.scope q) (p a) (q a) v₀ (c a) ?_
    intro Z K n u x t u₀ e x₀
    rw [shiftOpen,shiftOpen,entry,entry]
    exact g.cohere t ((p.pull t).more x₀) ((q.pull t).more x₀) u₀
      ((c.push s p q v₀ t u₀ e).more ((s.pull t).self x₀ u₀))

end Works

theorem semantics (s : Sense E i j F M D₀) (A : Code k) : Works E i j F M D₀ A := by
  induction A with
  | mem a b => exact Works.atom s a b
  | deny _ h => exact h.inverse
  | meet _ _ h g => exact h.conj g
  | seek y _ h => exact h.existsOf y

end Bounded
end VTree

end IIR.Mahlo

end
