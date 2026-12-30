import IIR.Universes.Part12

set_option autoImplicit false

section
/-! 把逐个真实支撑的义务写回对象 Π。新位置的真值只要求承担自当前点
    以后真正激活的义务，并不要求所有守卫在发问点已经判定。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

variable {H G' H' : Grid X}

def requireRow (i : Nat) (M : Room X) (G H : Grid X) : Grid X :=
  fun q a => arrowTo i M (fun x => G x a) (fun x => H x a) q

def pledge (i : Nat) (M : Room X) (A : Obj X) (G H : Grid X) :=
  gather A (requireRow i M G H)

def Duties (E : Base X) (M : Room X) (A : Obj X) (G H : Grid X) (w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (A ∘ m) →
    Has L (right (G ∘ m) a) v → Has L (right (H ∘ m) a) v

namespace Site
variable (s : Site E i R₀) (p : Batch E R₀ l i A G) (q : Batch E R₀ l i A H)
include s p q

theorem obligations : Batch E R₀ l i A (requireRow i R₀ G H) :=
  ⟨p.size,fun r a₀ => (s.pull r).arrow (p.item r a₀) (q.item r a₀)⟩

theorem pledges (k₀ : l ≤ i) : Fixed E R₀ i (pledge i R₀ A G H) :=
  ((s.obligations p q).valid s).levelAt (Nat.max_eq_right k₀)

theorem duty (w₀ : Here E R₀ w) :
    Has E (pledge i R₀ A G H) w ↔ Duties E R₀ A G H w := by
  let k := s.obligations p q
  constructor
  · intro h Y L m v a r v₀ u₀ a₀ b₀
    let h₀ := (k.valid s).move r (w₀.pull r) v₀ u₀ (h.pull r)
    exact (s.pull r).arrive (p.item r a₀) (q.item r a₀) v₀ ((k.pull r).apply v₀ h₀ a₀) b₀
  · intro h
    refine k.bring w₀ ?_
    intro Y L m a r a₀
    refine (s.pull r).produce (p.item r a₀) (q.item r a₀) (w₀.pull r) ?_
    intro Z K n v u₀ v₀ e₀
    exact h (r.comp u₀) v₀ e₀ (a₀.pull u₀)
end Site

theorem Reserved.pledgeAt (g : Reserved E i j R₀ R₁ π) (p : Moves E R₀ R₁ π l i j A G G')
    (q : Moves E R₀ R₁ π l i j A H H') (k₀ : l ≤ i) :
    Kept E R₀ R₁ π i j (pledge i R₀ A G H) (pledge j R₁ A G' H') :=
  g.every ⟨p.size,fun r u₀ => (g.pull r).imply (p.link r u₀) (q.link r u₀)⟩ k₀

end Place

end IIR.Mahlo

end

section
/-! 两个旧名的同名判据可写成两条原指标的全称蕴涵。
    翻译后仍只索取原指标，但结论是关于两个完整新名的外延同名。 -/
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

def admitted (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) : Grid X :=
  fun q a => member i j F M D (below i F x (hold a)) y q

def admittedAbove (i j : Nat) (F O : Obj X) (N : Room X)
    (D : Grid X) (e x y : Obj X) : Grid X :=
  fun q a => member (i+1) j O N D (act e (below i F x (hold a))) (act e y) q

def respects (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  pledge j M (Ix i F x) (lantern i F D x) (admitted i j F M D x y)

def respectsAbove (i j : Nat) (F O : Obj X) (N : Room X) (D : Grid X) (φ e x y : Obj X) :=
  pledge j N (Ix i F x) (exposed i F D φ x) (admittedAbove i j F O N D e x y)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem admissions (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E M i j (Ix i F x) (admitted i j F M D₀ x y) :=
  ⟨size s.syntaxTy x₀,fun r a₀ =>
    (s.pull r).memberAt ((s.pull r).sub (x₀.pull r) a₀) (y₀.pull r)⟩

theorem respectAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (respects i j F M D₀ x y) :=
  s.site.pledges (s.lights x₀) (s.admissions x₀ y₀) s.width

theorem byTerms (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (both j (respects i j F M D₀ x y) (respects i j F M D₀ y x)) w ↔
      Has E (similar i j F M D₀ x y) w :=
  (paired (s.respectAt x₀ y₀) (s.respectAt y₀ x₀) w₀).trans
    ((and_congr (s.site.duty (s.lights x₀) (s.admissions x₀ y₀) w₀)
      (s.site.duty (s.lights y₀) (s.admissions y₀ x₀) w₀)).trans (s.meaning x₀ y₀ w₀).symm)
end Sense

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem liftedRows (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E N i j (Ix i F x) (admittedAbove i j F O N D₁ e x y) :=
  ⟨size q.source.syntaxTy x₀,fun r a₀ =>
    (q.target.pull r).memberAt ((q.pull r).map ((q.source.pull r).sub (x₀.pull r) a₀))
      ((q.map y₀).pull r)⟩

theorem liftedAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E N j (respectsAbove i j F O N D₁ φ e x y) :=
  q.target.site.pledges (q.tracks x₀).second (q.liftedRows x₀ y₀)
    (Nat.le_trans (Nat.le_succ _) q.target.width)

theorem carried (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w)
    (h : Has E (similar (i+1) j O N D₁ (act e x) (act e y)) w) :
    Has E (respectsAbove i j F O N D₁ φ e x y) w := by
  let t' := q.target
  refine (t'.site.duty (q.tracks x₀).second (q.liftedRows x₀ y₀) w₀).mpr ?_
  intro Y L m v a r v₀ e₀ a₀ h₀
  let k := q.pull r
  let u := k.map (k.source.sub (x₀.pull r) a₀)
  exact ((t'.extension (q.map x₀) (q.map y₀) w₀).mp h r v₀ e₀ u).mp
    (k.send (x₀.pull r) v₀ a₀ h₀)

theorem spreadOne (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z₀ : TermAt E z (Name (i+1) O)) (w₀ : Here E N w)
    (h : Has E (respectsAbove i j F O N D₁ φ e x y) w)
    (k : Has E (member (i+1) j O N D₁ z (act e x)) w) :
    Has E (member (i+1) j O N D₁ z (act e y)) w := by
  let t' := q.target
  let p : Duties E N (Ix i F x) (exposed i F D₁ φ x) (admittedAbove i j F O N D₁ e x y) w :=
    (t'.site.duty (q.tracks x₀).second (q.liftedRows x₀ y₀) w₀).mp h
  refine q.viaOld x₀ z₀ w₀ (t'.memberAt z₀ (q.map y₀)) k ?_
  intro Y L m v a r v₀ e₀ a₀ h₀ z'
  let q' := q.pull r
  let c := q'.map (q'.source.sub (x₀.pull r) a₀)
  let u := z₀.pull r
  exact q'.target.changeMember c u ((q.map y₀).pull r) v₀
    (q'.target.sym u c v₀ z') (p r v₀ e₀ a₀ h₀)

theorem full (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E N w) :
    Has E (both j (respectsAbove i j F O N D₁ φ e x y)
      (respectsAbove i j F O N D₁ φ e y x)) w ↔
      Has E (similar (i+1) j O N D₁ (act e x) (act e y)) w := by
  let p := q.liftedAt x₀ y₀
  let u := q.liftedAt y₀ x₀
  let s := q.target
  refine (paired p u w₀).trans ⟨?_, fun h =>
    ⟨q.carried x₀ y₀ w₀ h,q.carried y₀ x₀ w₀ (s.sym (q.map x₀) (q.map y₀) w₀ h)⟩⟩
  intro h
  refine (s.extension (q.map x₀) (q.map y₀) w₀).mpr ?_
  intro Y L m v z r v₀ e₀ z₀
  let t' := q.pull r
  let a₀ := x₀.pull r
  let b₀ := y₀.pull r
  exact ⟨t'.spreadOne a₀ b₀ z₀ v₀ (p.move r (w₀.pull r) v₀ e₀ (h.1.pull r)),
    t'.spreadOne b₀ a₀ z₀ v₀ (u.move r (w₀.pull r) v₀ e₀ (h.2.pull r))⟩

end Shift
end VTree

end IIR.Mahlo

end

section
/-! 原指标上逐枝都保留同名时，原节点完整保留同名。
    两个全称均只用旧册已经登记的小宽度。 -/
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

def AtPairs (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Row X) (e x y : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b : Obj Y⦄,
    Arrow L E m → TermAt L a (Ix i F x ∘ m) → TermAt L b (Ix i F y ∘ m) →
    Synced L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m)
      (e ∘ m) (below i (F ∘ m) (x ∘ m) a) (below i (F ∘ m) (y ∘ m) b)

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

theorem exchangePairs (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    AtPairs E i l j F O M N D₀ D₁ π e y x := by
  intro Y L m a b r a₀ b₀
  let u := q.source.pull r
  exact (q.pull r).interchange (u.sub (x₀.pull r) b₀) (u.sub (y₀.pull r) a₀) (h r b₀ a₀)

variable (k : Reserved E l j M N π)
include k

theorem absorb (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Moves E M N π i l j (Ix i F x) (admitted i l F M D₀ x y) (admittedAbove i j F O N D₁ e x y) := by
  refine ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a r a₀
  let u := q.source.pull r
  exact (q.pull r).migrate (k.pull r) (u.sub (x₀.pull r) a₀) (y₀.pull r)
    fun t' b₀ => h (r.comp t') (a₀.pull t') b₀

theorem oneSide (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Kept E M N π l j (respects i l F M D₀ x y) (respectsAbove i j F O N D₁ φ e x y) :=
  k.pledgeAt (q.tracks x₀) (q.absorb k x₀ y₀ h) q.source.width

theorem assemble (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : AtPairs E i l j F O M N D₀ D₁ π e x y) :
    Synced E i l j F O M N D₀ D₁ π e x y := by
  let p := q.oneSide k x₀ y₀ h
  let u := q.oneSide k y₀ x₀ (q.exchangePairs x₀ y₀ h)
  exact q.view.revise (q.view.combine p u)
    (q.source.similarAt x₀ y₀) (q.target.similarAt (q.map x₀) (q.map y₀))
    (fun r w₀ => (q.source.pull r).byTerms (x₀.pull r) (y₀.pull r) w₀)
    (fun r w₀ => (q.pull r).full (x₀.pull r) (y₀.pull r) w₀)

end Shift
end VTree

end IIR.Mahlo

end

section
/-! 将“任意以后语境、任意新位置下双向保真”表达成对象 Π 项。
    活动的旧真值取沿投影的新稳定包，双向的变换都可使用假设开放项。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def sameReading (j : Nat) (N : Room X) (π P Q : Row X) : Row X :=
  fun x w =>
    let p := reading N π P x w
    let q := Q x w
    (times j j (p ⟶ q) (q ⟶ p)).ty

def testReading (j : Nat) (N : Room X) (π P Q : Row X) :=
  prod N.pt (Registry.column (sameReading j N π P Q))

namespace Reserved
variable (g : Reserved E i j R₀ R₁ π) (p : Fixed E R₀ i P) (q : Fixed E R₁ j Q)
include g p q

theorem senseAt : Fits E R₁ j (sameReading j R₁ π P Q) := by
  intro Y L m w r w₀
  let t₀ := (g.atom p).after.typed r w₀
  let u₀ := q.typed r w₀
  let a₀ := (funSpace t₀ u₀).level (Nat.max_self _)
  let b₀ := (funSpace u₀ t₀).level (Nat.max_self _)
  exact (timesForm a₀ b₀).level (Nat.max_self _)

theorem readable : Form E (testReading j R₁ π P Q) j :=
  (makePi g.target.points (Registry.inside g.target (g.senseAt p q))).level (Nat.max_self _)

theorem translation : Able E (testReading j R₁ π P Q) ↔ Kept E R₀ R₁ π i j P Q := by
  let b₀ := (g.atom p).after.typed
  constructor
  · intro h
    refine ⟨p,q,?_⟩
    intro Y L m w r w₀
    let s := g.target.pull r
    let t' := Able.atPoint s.points (Registry.inside s ((g.senseAt p q).pull r)) (h.pull r) w₀
    let u₀ := b₀ r w₀
    let v₀ := q.typed r w₀
    let t := Able.split ((funSpace u₀ v₀).level (Nat.max_self _))
      ((funSpace v₀ u₀).level (Nat.max_self _)) t'
    exact ⟨t.1.arg u₀ v₀,t.2.arg v₀ u₀⟩
  · intro h
    let w := g.target.points
    let p₀ := b₀ w.drop w.var
    let q₀ := q.typed w.drop w.var
    refine Able.all w (Registry.inside g.target (g.senseAt p q))
      (Able.paired ((funSpace p₀ q₀).level (Nat.max_self _))
        ((funSpace q₀ p₀).level (Nat.max_self _)) ?_ ?_)
    · exact assumeAt p₀ q₀ fun r => (h.agrees (w.drop.comp r) (w.var.pull r)).mp
    · exact assumeAt q₀ p₀ fun r => (h.agrees (w.drop.comp r) (w.var.pull r)).mpr

end Reserved
end Place

end IIR.Mahlo

end

section
/-! 名字递归可用的动机必须能表成实际对象族。此处允许动机依赖两个名字，
    把第二个量词放在 W 消去的动机里面，第一棵树的子证可任意重选配对项。 -/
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

variable {G : Grid X}

def premises (G : Grid X) (x : Obj X) := Place.right G x
def allNames (i : Nat) (F : Obj X) (G : Grid X) : Predicate X :=
  fun q x => pi (Name i F q) (G q x)

structure Holds (E : Base X) (i d : Nat) (F : Obj X) (G : Grid X) : Prop where
  code : Form E F (i+1)
  typed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Form L (onName (premises (G ∘ m) x) y) d

namespace Holds
variable (b₀ : Holds E i d F G)
include b₀

theorem pull (r : Arrow L E m) : Holds L i d (F ∘ m) (G ∘ m) :=
  ⟨b₀.code.wk r,fun r' => b₀.typed (r.comp r')⟩

theorem rowFor (x₀ : TermAt E x (Name i F)) : Valid E i d F (premises G x) := by
  intro Y L m y r y₀
  exact b₀.typed r (x₀.pull r) y₀

theorem asPredicate : Valid E i (max (i+1) d) F (allNames i F G) := by
  intro Y L m y r y₀
  let p := b₀.pull r
  exact makePi (names p.code) ((p.rowFor y₀).atGeneric p.code)

theorem one (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : Able E (onName (allNames i F G) x)) : Able E (onName (premises G x) y) :=
  Able.atPoint (names b₀.code) ((b₀.rowFor x₀).atGeneric b₀.code) h y₀

theorem descend (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y},
      Arrow L E m → TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {a b : Obj Z}, Arrow K L n →
        TermAt K a (Ix i (F ∘ m) x ∘ n) → TermAt K b (Ix i (F ∘ m) y ∘ n) →
        Able K (onName (premises (G ∘ m ∘ n) (below i (F ∘ m ∘ n) (x ∘ n) a))
          (below i (F ∘ m ∘ n) (y ∘ n) b))) →
      Able L (onName (premises (G ∘ m) x) y)) :
    Able E (onName (premises G x) y) := by
  refine b₀.one x₀ y₀ (descendants b₀.code b₀.asPredicate x₀ ?_)
  intro Y L m x r x₁ ih
  let p := b₀.pull r
  let a₀ := names p.code
  let r₀ := a₀.drop
  let h₀ := r.comp r₀
  refine Able.all a₀ ((p.rowFor x₁).atGeneric p.code) (h h₀ (x₁.pull r₀) a₀.var ?_)
  intro Z K n a b r₁ a₁ b₁
  let g₀ := r₀.comp r₁
  let p' := b₀.pull (r.comp g₀)
  let f₀ := names p'.code
  let x' := x₁.pull g₀
  let y' := a₀.var.pull r₁
  exact p'.one (use (size p'.code x') f₀ (children p'.code x') a₁)
    (use (size p'.code y') f₀ (children p'.code y') b₁) (ih g₀ a₁)

end Holds
end VTree

end IIR.Mahlo

end

section
/-! 把双向读数写成实际动机，严格通过名字树的消去完成跨层。
    对象大小由原指标、旧位置与新位置的层给出。 -/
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

def readRecursors (j : Nat) (M N : Room X) (π : Row X) (e u v : Obj X) : Grid X :=
  fun q x y => testReading j N π (readPair M (act u (hold x)) (hold y))
    (readPair N (act v (act e (hold x))) (act e (hold y))) q

theorem localTest {P Q P' Q' : Row X} (j : Nat) (N : Room X) (π : Row X)
    (q : X) (h : P q = P' q) (k : Q q = Q' q) :
    testReading j N π P Q q = testReading j N π P' Q' q := by
  simp only [testReading,prod,Registry.column,sameReading,reading,closedAt,Place.no,Place.raw,h,k]

theorem pointwise (j : Nat) (M N : Room X) (π : Row X) (e u v x y : Obj X) :
    onName (premises (readRecursors j M N π e u v) x) y =
      testReading j N π (readPair M (act u x) y)
        (readPair N (act v (act e x)) (act e y)) := by
  funext q
  unfold onName atW premises Place.right readRecursors
  exact localTest j N π q rfl rfl

theorem iterAlong (i l : Nat) (A B V : Obj X) (H : Grove.Handler X) (m : Y → X) :
    Grove.iterate i l A B V H ∘ m =
      Grove.iterate i l (A ∘ m) (B ∘ m) (V ∘ m) (H ∘ m) := rfl

theorem simAlong (i l : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    simStep i l F M D ∘ m = simStep i l (F ∘ m) (M.to m) (D ∘ m) := rfl

theorem computeAlong (i l : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    compute i l F M D ∘ m = compute i l (F ∘ m) (M.to m) (D ∘ m) := by
  unfold compute
  rw [iterAlong,simAlong]
  rfl

def mirror (i l j : Nat) (F O : Obj X) (M N : Room X) (D₀ D₁ : Grid X)
    (π : Row X) (e : Obj X) :=
  readRecursors j M N π e (compute i l F M D₀) (compute (i+1) j O N D₁)

theorem mirrorAlong (i l j : Nat) (F O : Obj X) (M N : Room X) (D₀ D₁ : Grid X)
    (π : Row X) (e : Obj X) (m : Y → X) :
    mirror i l j F O M N D₀ D₁ π e ∘ m =
      mirror i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m) (D₀ ∘ m) (D₁ ∘ m) (π ∘ m) (e ∘ m) := by
  unfold mirror
  rw [← computeAlong i l F M D₀ m,← computeAlong (i+1) j O N D₁ m]
  rfl

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

variable (k : Reserved E l j M N π)
include k

theorem reflective : Holds E i j F (mirror i l j F O M N D₀ D₁ π e) := by
  refine ⟨q.source.syntaxTy,?_⟩
  intro Y L m x y r x₀ y₀
  let p := q.pull r
  rw [mirrorAlong]
  unfold mirror
  rw [pointwise]
  exact (k.pull r).readable (p.source.similarAt x₀ y₀)
    (p.target.similarAt (p.map x₀) (p.map y₀))

theorem statement (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Able E (onName (premises (mirror i l j F O M N D₀ D₁ π e) x) y) ↔
      Synced E i l j F O M N D₀ D₁ π e x y :=
  by
    unfold mirror
    rw [pointwise]
    exact k.translation (q.source.similarAt x₀ y₀) (q.target.similarAt (q.map x₀) (q.map y₀))

theorem equality (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Synced E i l j F O M N D₀ D₁ π e x y := by
  refine (q.statement k x₀ y₀).mp ((q.reflective k).descend x₀ y₀ ?_)
  intro Y L m x y r x₁ y₁ h
  let p := q.pull r
  let c := k.pull r
  rw [mirrorAlong]
  refine (p.statement c x₁ y₁).mpr (p.assemble c x₁ y₁ ?_)
  intro Z K n a b u a₁ b₁
  let d' := p.pull u
  let a' := d'.source.sub (x₁.pull u) a₁
  let b' := d'.source.sub (y₁.pull u) b₁
  apply (d'.statement (c.pull u) a' b').mp
  let r₀ := h u a₁ b₁
  rw [mirrorAlong] at r₀
  exact r₀

theorem membership (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    ContainsImage E i l j F O M N D₀ D₁ π e x y := by
  refine q.migrate k x₀ y₀ ?_
  intro Y L m b r b₀
  let c := q.pull r
  exact c.equality (k.pull r) (x₀.pull r) (c.source.sub (y₀.pull r) b₀)

end Shift
end VTree

end IIR.Mahlo

end

section
/-! 真守卫同时引进旧域的全部名字。每个成员局部来自一棵旧树，
    成员的成员仍属于此域。此处尚不用登记保留。 -/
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

def residence (i : Nat) (F O t e : Obj X) :=
  plainFamily (i+1) O t (Name i F) e

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
include q

variable (p : Lit E O N D₁ t)
include p

theorem occupants :
    Shows E (i+1) j O N D₁ (Name i F) (unrestricted j) e (residence i F O t e) :=
  q.target.entire p q.source.namesTy q.names

theorem enter (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w) :
    Has E (member (i+1) j O N D₁ (act e x) (residence i F O t e)) w :=
  q.target.atAll p q.source.namesTy q.names w₀ x₀

theorem caseAt (x₀ : TermAt E x (Name (i+1) O)) (w₀ : Here E N w)
    (a₀ : Fixed E N d R₀) (h : Has E (member (i+1) j O N D₁ x (residence i F O t e)) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y},
      Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      TermAt L y (Name i (F ∘ m)) →
      Has L (similar (i+1) j (O ∘ m) (N.to m) (D₁ ∘ m) (x ∘ m) (act (e ∘ m) y)) v →
      Has L (R₀ ∘ m) v) :
    Has E R₀ w :=
  (q.occupants p).casesAt q.target x₀ w₀ a₀ h fun r v₀ t₀ y₀ _ => k r v₀ t₀ y₀

theorem belowImage (y₀ : TermAt E y (Name i F)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w) (h : Has E (member (i+1) j O N D₁ z (act e y)) w) :
    Has E (member (i+1) j O N D₁ z (residence i F O t e)) w := by
  let u₀ := (q.occupants p).code
  refine q.viaOld y₀ z₀ w₀ (q.target.memberAt z₀ u₀) h ?_
  intro Y L m v a r v₀ _ a₀ _ e₀
  let t' := q.pull r
  let c := t'.source.sub (y₀.pull r) a₀
  let m' := t'.map c
  let z' := z₀.pull r
  exact t'.target.changeMember m' z' (u₀.pull r) v₀
    (t'.target.sym z' m' v₀ e₀) (t'.enter (p.pull r) c v₀)

theorem transitive (y₀ : TermAt E y (Name (i+1) O)) (z₀ : TermAt E z (Name (i+1) O))
    (w₀ : Here E N w) (h : Has E (member (i+1) j O N D₁ y (residence i F O t e)) w)
    (h₀ : Has E (member (i+1) j O N D₁ z y) w) :
    Has E (member (i+1) j O N D₁ z (residence i F O t e)) w := by
  let k := q.target.memberAt z₀ (q.occupants p).code
  refine q.caseAt p y₀ w₀ k h ?_
  intro Y L m v x r v₀ l₀ x₀ j₀
  let a' := (q.target.memberAt z₀ y₀).move r (w₀.pull r) v₀ l₀ (h₀.pull r)
  let t' := q.pull r
  let z' := z₀.pull r
  exact t'.belowImage (p.pull r) x₀ z' v₀
    (t'.target.changeSet z' (y₀.pull r) (t'.map x₀) v₀ j₀ a')

end Shift
end VTree

end IIR.Mahlo

end

section
/-! 名单只在对象内部用小指标取值。按一个小参数合并实际名单，
    每个新语境下的原项都能在合并后的名单中找到判断相等的项。 -/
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

def item (i : Nat) (A p x : Obj X) := act (guardAt i A p) x
abbrev Ready (E : Base X) (i : Nat) (A p : Obj X) := TermAt E p (label i A)

theorem itemAt (h : Form E A (i+1)) (u₀ : Ready E i A p)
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

theorem Includes.stay (h : Form E A (i+1)) (u₀ : Ready E i A p) :
    Includes E i A p p := by
  intro Y L m a r a₀
  exact ⟨a,a₀,(itemAt (h.wk r) (u₀.pull r) a₀).same⟩

theorem tagged (h : Form E A (i+1)) (k : Form E I i)
    (u₀ : TermAt E f (line I A)) (a₀ : TermAt E a I) :
    EqAt E (item i A (tag i A I f) a) (act f a) A :=
  arrowEq k h (tagGuard h k u₀) a₀ a₀.same

variable {d₀ : Family X}
def indices (i : Nat) (A : Obj X) (d₀ : Family X) : Family X :=
  classOf i (next A) d₀
def listed (i : Nat) (A : Obj X) (d₀ : Family X) : Obj ((X × Term) × Term) :=
  item i (again A) (next d₀) Prod.snd
def domain (i : Nat) (A I : Obj X) (d₀ : Family X) :=
  sumOf i I (abs (indices i A d₀))
def enumerator (i : Nat) (A I : Obj X) (d₀ : Family X) :=
  Grove.flatten i I (indices i A d₀) (listed i A d₀)
def merge (i : Nat) (A I : Obj X) (d₀ : Family X) :=
  tag i A (domain i A I d₀) (enumerator i A I d₀)

variable (h : Form E A (i+1)) (k : Form E I i) (u₀ : Ready k.bind i (next A) d₀)
include h k u₀

theorem shape :
    Grove.Pairing E i (domain i A I d₀) I (indices i A d₀) := by
  let v₀ := arity (h.wk k.drop) u₀
  let b₀ := (sumForm k (chooseType k v₀)).level (Nat.max_self _)
  exact ⟨b₀,k,v₀,b₀.same⟩

theorem listing :
    TermAt (shape h k u₀).tail.bind (listed i A d₀) (again A) := by
  let t := (shape h k u₀).tail
  exact itemAt (h.wk (k.drop.comp t.drop)) (u₀.pull t.drop) t.var

theorem enumeration : TermAt E (enumerator i A I d₀) (line (domain i A I d₀) A) :=
  (shape h k u₀).flatAt h (listing h k u₀)

theorem merged : Ready E i A (merge i A I d₀) :=
  tagAt h (shape h k u₀).total (enumeration h k u₀)

theorem partOf (r : Arrow L E m) {a : Obj Y} (a₀ : TermAt L a (I ∘ m)) :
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

end IIR.Mahlo

end
