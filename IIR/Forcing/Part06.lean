import IIR.Forcing.Part05

set_option autoImplicit false

section
/-! 无穷公理用到的分枝域，真实对象中空分枝及一分枝的 W。
    给出零和逐实参后继的原判断。 -/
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

namespace Infinite

def arityOf (i : Nat) : Obj X :=
  spread 0 i (hold Write.bool) (either i (hold (unit i)) (void i))

def num (i : Nat) : Obj X := treeOf i (flag i) (arityOf i)
def zero (i : Nat) : Obj X :=
  Grove.sup i (flag i) (arityOf i) (key i false) (trivialize i i (num i))
def succ (i : Nat) (a : Obj X) :=
  Grove.sup i (flag i) (arityOf i) (key i true) (simple a)

theorem labels (E : Base X) (i : Nat) : Grove.FamilyOf E i (flag i) (arityOf i) :=
  ⟨flagType E i,spreadAt (bit E) (univ E i)
    (IIR.Mahlo.branchType (one E i) (voidType E i))⟩

theorem keyBeta (E : Base X) (i : Nat) (r : Bool) :
    Same E (act (arityOf i) (key i r)) (if r then hold (unit i) else void i) i := by
  let k := univ E i
  let b := bit E
  let u := one E i
  let o := voidType E i
  let c := IIR.Mahlo.branchType u o
  let a := sideAt E r
  let p := Registry.plus (j:=i) b a
  let t := spreadBeta b k c p
  let e := arrowEq b k c.same (project b u p) (Registry.retract b a)
  exact (t.thenEq e).thenEq (chooseSide u o r)

theorem numType (E : Base X) (i : Nat) : Form E (num i) i := (labels E i).tree

theorem zeroType (E : Base X) (i : Nat) : TermAt E (zero i) (num i) := by
  let k := numType E i
  let v := voidType E i
  have e : Same E (act (arityOf i) (key i false)) (void i) i := keyBeta E i false
  exact (labels E i).cons (keyType E i false) ((trivializeAt i k).conv (funEq v e.rev k.same))

theorem nextType (h : TermAt E a (num i)) :
    TermAt E (simple a) (Grove.branch i (flag i) (arityOf i) (key i true)) := by
  let p := (labels E i).field (keyType E i true)
  exact funLam p (numType E i) (h.pull p.drop)

theorem succType (h : TermAt E a (num i)) : TermAt E (succ i a) (num i) :=
  (labels E i).cons (keyType E i true) (nextType h)

end Infinite
end VTree

end IIR.Mahlo

end

section
/-! 以一阶 W 的原消去将有限单枝树送到名字中。实际后继的一个真成员
    是前者，对所有代换与全部实参都成立。 -/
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

namespace Infinite

def step (i : Nat) (F t : Obj X) : Grove.Handler X :=
  fun q a _ z => plainFamily i F t (act (arityOf i) (hold a)) (hold z) q
def terms (i : Nat) (F t : Obj X) :=
  Grove.iterate i (i+1) (flag i) (arityOf i) (Name i F) (step i F t)
def eachName (i : Nat) (F t a : Obj X) := act (terms i F t) a
def forever (i : Nat) (F t : Obj X) := plainFamily i F t (num i) (terms i F t)

variable (s : Sense E i j F M D₀) (p : Lit E F M D₀ t)
include s p

theorem action : Grove.Step E i (flag i) (arityOf i) (Name i F) (step i F t) := by
  intro Y L m a b v r h _ k
  exact ((s.pull r).entire (p.pull r) ((labels L i).field h) k).code
theorem termsAt : TermAt E (terms i F t) (line (num i) (Name i F)) :=
  (labels E i).iterates s.namesTy (action s p)
theorem numberAt (q : TermAt E a (num i)) : TermAt E (eachName i F t a) (Name i F) :=
  use (numType E i) s.namesTy (termsAt s p) q
theorem full : Shows E i j F M D₀ (num i) (unrestricted j) (terms i F t) (forever i F t) :=
  s.entire p (numType E i) (termsAt s p)
omit s p in
theorem asFamily (i : Nat) (F t a b z : Obj X) :
    Grove.applied (step i F t) a b z = plainFamily i F t (act (arityOf i) a) z := rfl

theorem termSucc (q : TermAt E a (num i)) :
    EqAt E (eachName i F t (succ i a))
      (plainFamily i F t (act (arityOf i) (key i true)) (Grove.moves (terms i F t) (simple a)))
      (Name i F) := by
  rw [← asFamily i F t (key i true) (simple a)]
  exact (labels E i).iteratesBeta s.namesTy (action s p) (keyType E i true) (nextType q)

theorem successor (q : TermAt E a (num i)) (w₀ : Here E M w) :
    Has E (member i j F M D₀ (eachName i F t a) (eachName i F t (succ i a))) w := by
  let k := keyType E i true
  let h := (labels E i).field k
  let u : TermAt E (hold (star i)) (act (arityOf i) (key i true)) :=
    (Script.sole E i).conv (keyBeta E i true).rev
  let f := termsAt s p
  let r := compose h (numType E i) s.namesTy f (nextType q)
  let e := composeBeta h (numType E i) s.namesTy f (nextType q) u
  let a₀ := use h (numType E i) (nextType q) u
  let q₀ := Script.beta h ((numType E i).wk h.drop) (q.pull h.drop) u
  let d := e.thenEq (arrowEq (numType E i) s.namesTy f.same a₀ q₀)
  let h₀ := numberAt s p q
  let part := s.each p h r w₀ u h₀ d
  let e₀ := termSucc s p q
  let i₀ := (s.entire p h r).code
  let i₁ := numberAt s p (succType q)
  exact s.changeSet h₀ i₀ i₁ w₀ (s.conform i₀ i₁ w₀ e₀.rev) part

end Infinite
end VTree

end IIR.Mahlo

end

section
/-! 真正的无穷对象在任意基点进入旧名域，直接得到原 infAx 及其有界本体。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem infiniteMatrix (i : Fin k) : SetLogic.Matrix (SetLogic.infinite i) :=
  .both (.some (.every .pos)) (.every (.some .pos))

end VTree.Tower

end IIR.Mahlo

end

section
/-! 将传递有元域本身作为解释域。相邻的对象取所有实际成员，见证可以随基底改变。
    域内已经成立的公理随同一高度的后继保持。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

namespace Segment
variable {T : SetLogic.AxSet}

structure Point (T : SetLogic.AxSet) where
  fieldAt : World
  domain : fieldAt.D
  trans : Hereditary fieldAt domain
  existsAt : fieldAt.D
  hasElement : inside fieldAt existsAt domain
  here : ∀ ⦃C⦄, T C → ∀ ρ : fieldAt.args 0, Real fieldAt domain ρ C

namespace Point
variable (p : Point T)

abbrev ObjAt := {x : p.fieldAt.D // inside p.fieldAt x p.domain}
abbrev EnvAt (k : Nat) := Fin k → p.ObjAt

def nextAt (a : Step flat p.fieldAt v) : Point T where
  fieldAt := v
  domain := send a p.domain
  trans := Hereditary.sendOn p.trans a
  existsAt := send a p.existsAt
  hasElement := persist a p.hasElement
  here := by
    intro C q ρ
    have e : ρ = move a (k:=0) Fin.elim0 := funext fun t => Fin.elim0 t
    rw [e]
    exact progress a (p.here q Fin.elim0)

structure Map (q : Point T) where
  arrow : Step flat p.fieldAt q.fieldAt
  equal : send arrow p.domain = q.domain

def go (a : Step flat p.fieldAt v) : p.Map (p.nextAt a) := ⟨a,rfl⟩
def hereMap : p.Map p := ⟨.stay _,rfl⟩
variable {p} {q r : Point T}
def Map.thenMap (a : p.Map q) (b : q.Map r) : p.Map r :=
  ⟨.comp a.arrow b.arrow,(congrArg (send b.arrow) a.equal).trans b.equal⟩
def Map.take (a : p.Map q) (x : p.ObjAt) : q.ObjAt :=
  ⟨send a.arrow x.val,by rw [← a.equal]; exact persist a.arrow x.property⟩
end Point

abbrev tiny (T : SetLogic.AxSet) : Frame where
  World := Point T
  D := Point.ObjAt
  Map := Point.Map
  stay := Point.hereMap _
  comp := Point.Map.thenMap
  send := Point.Map.take
  here _ := rfl
  path _ _ _ := rfl
  stop := fun p => p.fieldAt.endAt
  keep := fun {_ _} a => pass a.arrow
  seed p := ⟨p.existsAt,p.hasElement⟩

variable {p q r : Point T}

def forget (ρ : p.EnvAt k) : p.fieldAt.args k := fun t => (ρ t).val
theorem forgetCons (ρ : p.EnvAt k) (x : p.ObjAt) :
    forget (p:=p) (cons x ρ) = cons x.val (forget ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

def truthAt (A : F k) : (tiny T).Truth k where
  atW := fun {p} ρ => Real p.fieldAt p.domain (forget (p:=p) ρ) A
  push := by
    intro p q a ρ h
    have t : Real q.fieldAt (send a.arrow p.domain) (move a.arrow (forget (p:=p) ρ)) A := progress a.arrow h
    rw [a.equal] at t
    exact t
  stable := by
    intro p ρ h
    refine stableReal p.fieldAt p.domain _ A ?_
    intro v a k
    apply h (p.go a)
    intro q b t
    apply k b.arrow
    have e : send b.arrow (send a p.domain) = q.domain := b.equal
    erw [e]
    exact t

def model (T : SetLogic.AxSet) : Diagram (tiny T) where
  mem := truthAt (.mem 0 1)
  ad := truthAt (.ad 0)

end Segment
end VTree.Tower

end IIR.Mahlo

end

section
/-! 限域解释逐构造子等价于在传递名字上加界的原式解释。
    关键是待证的全称，要能测试任意条同层后继中的新成员。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

namespace Segment
variable {T : SetLogic.AxSet}

variable {p q r : Point T}

def Correct (T : SetLogic.AxSet) (A : F k) :=
  ∀ (p : Point T) (ρ : p.EnvAt k), (model T).Holds (w:=p) ρ A ↔
    Real p.fieldAt p.domain (forget ρ) A

theorem Correct.negate (h : Correct T A) : Correct T (neg A) := by
  intro p ρ
  unfold Diagram.Holds
  rw [Diagram.opposite,realNeg]
  constructor
  · intro e v a z
    apply e (p.go a)
    exact (h (p.nextAt a) (fun t => (p.go a).take (ρ t))).mpr z
  · intro f q a y
    apply f a.arrow
    rw [a.equal]
    exact (h q (fun t => a.take (ρ t))).mp y

theorem Correct.pair (h : Correct T A) (g : Correct T B) : Correct T (.and A B) :=
  fun p ρ => and_congr (h p ρ) (g p ρ)

theorem Correct.union (h : Correct T A) (g : Correct T B) : Correct T (.or A B) := by
  have t := (h.negate.pair g.negate).negate
  simp only [neg,Bounded.involution] at t
  exact t

theorem Correct.all {C : F (k+1)} (h : Correct T C) : Correct T (.all C) := by
  intro p ρ
  rw [realAll]
  constructor
  · intro e v a x z
    let q := p.nextAt a
    let y : q.ObjAt := ⟨x,z⟩
    have r := h q (cons y (fun t => (p.go a).take (ρ t)))
    rw [forgetCons] at r
    exact r.mp (e (p.go a) y)
  · intro g q a x
    have r := h q (cons x (fun t => a.take (ρ t)))
    rw [forgetCons] at r
    apply r.mpr
    have z : inside q.fieldAt x.val (send a.arrow p.domain) := by rw [a.equal]; exact x.property
    have y := g a.arrow x.val z
    rw [a.equal] at y
    exact y

theorem correct (T : SetLogic.AxSet) (A : F k) : Correct T A := by
  induction A with
  | mem | ad => exact fun _ _ => Iff.rfl
  | nmem i j => exact Correct.negate (T:=T) (A:=.mem i j) (fun _ _ => Iff.rfl)
  | nad i => exact Correct.negate (T:=T) (A:=.ad i) (fun _ _ => Iff.rfl)
  | and _ _ h g => exact h.pair g
  | or _ _ h g => exact h.union g
  | all _ h => exact h.all
  | ex A h =>
    have u := h.negate.all.negate
    rw [neg,Bounded.involution] at u
    exact u

theorem honors (T : SetLogic.AxSet) : (model T).Honors T := by
  intro C g p ρ
  exact (correct T C p ρ).mpr (p.here g _)

end Segment
end VTree.Tower

end IIR.Mahlo

end

section
/-! 对任一旧位置给空约束的后继。任一实际后继也可用同样的空约束上提，
    并反映终止。后续的反向读回只在这样选定的开始点主张。 -/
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
open Place.Registry (quoted)
def free (i : Nat) : Obj X := quoted (unrestricted i)
def firstSeat (i : Nat) (M : Room X) (A w : Obj X) := seat i M A w (free i)

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem unlocked : Stamp E i M A (free i) := s.encode (allInput M i s.objects)

theorem firstAt (w₀ : Here E M w) : Desk E i M A (firstSeat i M A w) :=
  s.atSeat w₀ s.unlocked

theorem going (w₀ : Here E M w) : Way E M w (old i M A (firstSeat i M A w)) := by
  let f := s.former w₀ s.unlocked
  exact (s.site.stay (Arrow.refl E) w₀).byEq
    (s.site.sameAt (s.site.paths w₀) (s.first (s.firstAt w₀)) w₀ f).rev

theorem freeStop (w₀ : Here E M w)
    (h : Halt E (room i M A) (firstSeat i M A w)) : Halt E M w := by
  let b := allInput M i s.objects
  obtain ⟨p,p₀,k⟩ := s.receipt w₀ s.unlocked h
  refine s.site.against (s.question s.unlocked p₀).typed w₀ k
    ((bitsAt (s.page s.unlocked) p₀).bring w₀ ?_)
  intro Y L m a r a₀
  exact ((s.pull r).encodeAt (b.pull r) (itemAt (s.objects.wk r) (p₀.pull r) a₀)
    (w₀.pull r)).mpr (yesAt L i _)

end Shelf
end Menu
end VTree

end IIR.Mahlo

end

section
/-! 母域内的原二段式对真实旧名的一次提问，取得一张实际旧名作为答复集。
    集中有合格答案仍取相对存在。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Ledger

def ask (B : F (k+2)) : F k := .all (.ex B)

end Ledger
end VTree.Tower

end IIR.Mahlo

end

section
/-! 标准 IIR 内的同时小闭包。输出允许随上下文变化的大类型，可用同一载体承载多种解码。 -/
namespace IIR

namespace Hull
open Write Script
open Mahlo (level hold line answers trivialMap flag flagType key keyType along only)

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

def wire (i : Nat) (o : Term) : Params := ⟨level i,unit 0,o⟩
def sig (i : Nat) (O : Obj X) : Obj X := fun z => (wire i (O z)).sig
def box (i : Nat) (O S : Obj X) : Obj X := fun z => (wire i (O z)).family (S z)
def output (i : Nat) (O S : Obj X) : Obj X := fun z => (wire i (O z)).out (S z)
def payload (i : Nat) (O W D S : Obj X) : Obj X :=
  fun z => (wire i (O z)).E (W z) (D z) (S z)
def read (i : Nat) (O W D S : Obj X) : Obj X :=
  fun z => (wire i (O z)).F (W z) (D z) (S z)
def endSig (i : Nat) (O u : Obj X) : Obj X := fun z => (wire i (O z)).stop (star 0) (u z)

abbrev Sig (E : Base X) (i : Nat) (O S : Obj X) := TermAt E S (sig i O)
abbrev Marked (E : Base X) (i : Nat) (O W D : Obj X) :=
  Decoder E (level i) (hold (unit 0)) O W D

theorem core (o : Form E O (i+1)) : Scheme E (level i) (hold (unit 0)) O :=
  Scheme.basic i o
theorem typed (o : Form E O (i+1)) : Form E (sig i O) (i+1) :=
  (core o).sig.level (Nat.max_self _)
theorem marked (o : Form E O (i+1)) (s : Sig E i O S) :
    Marked E i O (box i O S) (output i O S) :=
  (core o).decoder s

/-- 一条构造分支的真实载荷及其结果等式。 -/
def Yields (E : Base X) (i : Nat) (O W D S u : Obj X) : Prop :=
  ∃ x, TermAt E x (payload i O W D S) ∧ EqAt E (act (read i O W D S) x) u O

/-- 取到小载体中的元及其判断解码，不使用关于大类型的内部相等反射。 -/
def Has (E : Base X) (O W D u : Obj X) : Prop :=
  ∃ t, TermAt E t W ∧ EqAt E (act D t) u O

theorem grant (o : Form E O (i+1)) (s : Sig E i O S)
    (q : Yields E i O (box i O S) (output i O S) S u) :
    Has E O (box i O S) (output i O S) u := by
  obtain ⟨_,k,e⟩ := q
  exact ⟨_,(core o).intro s (Script.sole E 0) k,
    ((core o).outLaw s (Script.sole E 0) k).thenEq e⟩

theorem stop (o : Form E O (i+1)) (h : TermAt E u O) : Sig E i O (endSig i O u) :=
  (core o).stop (Script.sole E 0) h

section
variable (p : Marked E i O W D)
include p

theorem shape (s : Sig E i O S) : Form E (payload i O W D S) i :=
  p.payload s (Script.sole E 0)
theorem value (s : Sig E i O S) :
    TermAt E (read i O W D S) (line (payload i O W D S) O) :=
  p.foldValue s
theorem point (t₀ : TermAt E t W) : TermAt E (act D t) O :=
  use (p.fiber (Script.sole E 0)) (show Form E O (i+1) from p.outputs)
    (p.inspect (Script.sole E 0)) t₀

theorem leaf (h : TermAt E u O) : Yields E i O W D (endSig i O u) u := by
  let j := Script.sole E 0
  let k := (Script.sole E i).conv (p.endEq j h j).rev
  exact ⟨_,k,p.extract.atStop p j j h k⟩

theorem recast (s : Sig E i O S) (r : Sig E i O R) (e : EqAt E S R (sig i O))
    (q : Yields E i O W D R u) : Yields E i O W D S u := by
  obtain ⟨_,k,z⟩ := q
  have o : Form E O (i+1) := p.outputs
  let h := typed o
  let d := p.pull h.drop
  have a : Sig h.bind i (O ∘ Prod.fst) Prod.snd := h.var
  let b := shape d a
  let c := sameFill h b s r e
  let l := sameBody h (funSpace b (o.wk h.drop)) (value d a) s r e
  let t := k.conv c.rev
  exact ⟨_,t,(arrowEq (shape p s) o l t t.same).thenEq z⟩
end

end Hull

end IIR

end

section
/-! 小闭包的普通量化与依解码而变的整族量化。两者允许同一后缀中继续读出后续参数。 -/
namespace IIR

namespace Hull
open Write Script
open Mahlo (level hold line answers trivialMap flag flagType key keyType along only)

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

def add (i : Nat) (O A S : Obj X) : Obj X :=
  fun q => (wire i (O q)).arg (A q) (S q)
def ask (i : Nat) (O A S : Obj X) : Obj X :=
  fun q => (wire i (O q)).recField (A q) (lam fun _ => star 0) (S q)
def branch (i : Nat) (O W D S : Obj X) : Obj X :=
  fun q => lam fun a => (wire i (O q)).F (W q) (D q) (S q ⬝ a)

theorem argument (o : Form E O (i+1)) (h : Form E A i) (s : TermAt E S (line A (sig i O))) :
    Sig E i O (add i O A S) :=
  (core o).arg h s
theorem recursive (o : Form E O (i+1)) (h : Form E A i)
    (s : TermAt E S (line (line A O) (sig i O))) : Sig E i O (ask i O A S) :=
  (core o).recField h (trivialMap h) s

section
variable (p : Marked E i O W D)
include p

theorem resume (h : Form E A j) (s : TermAt E S (line A (sig i O))) (t₀ : TermAt E t A)
    (e : EqAt E t a A) (k₀ : TermAt E x (payload i O W D (act S t)))
    (q : EqAt E (act (read i O W D (act S t)) x) u O)
    (b₀ : EqAt E x b (payload i O W D (act S t))) :
    EqAt E (act (act (branch i O W D S) a) b) u O := by
  have o : Form E O (i+1) := p.outputs
  let d := p.pull h.drop
  have z : Sig h.bind i (O ∘ Prod.fst) (act (S ∘ Prod.fst) Prod.snd) :=
    use (h.wk h.drop) ((typed o).wk h.drop) (s.pull h.drop) h.var
  let m := funSpace (shape d z) (o.wk h.drop)
  let l := applyEq h m (lambda h m (value d z)).same t₀ e
  let k := arrowEq (shape p (use h (typed o) s t₀)) o l k₀ b₀
  exact k.rev.thenEq ((p.extract.after p (Script.sole E 0) h s t₀ k₀).thenEq q)

theorem sendAt (h : Form E A i) (s : TermAt E S (line A (sig i O)))
    (t₀ : TermAt E t A) (q : Yields E i O W D (act S t) u) :
    Yields E i O W D (add i O A S) u := by
  obtain ⟨_,x₀,e⟩ := q
  have o : Form E O (i+1) := p.outputs
  let d := p.pull h.drop
  let j := Script.sole E 0
  let k := use (h.wk h.drop) ((typed o).wk h.drop) (s.pull h.drop) h.var
  let r := shape d k
  let m := chooseType h r
  let c := letType h r t₀
  let v := x₀.conv c.rev
  let node := (pack h m t₀ v).conv (p.argEq h s j).rev
  let f₁ := (firstBeta h m t₀ v).rev
  let f₂ := ((secondBeta h m t₀ v).conv c).rev
  exact ⟨_,node,(p.extract.atArg p j h s node).thenEq
    (resume p h s t₀ f₁ x₀ e f₂)⟩

theorem answersEqual (h : Form E A i) (t₀ : TermAt E t (line A W)) (u₀ : EqAt E t a (line A W)) :
    EqAt E (answers D t) (answers D a) (line A O) := by
  have o : Form E O (i+1) := p.outputs
  let d := p.pull h.drop
  let j := Script.sole h.bind 0
  let e := arrowEq (h.wk h.drop) (d.fiber j) (u₀.pull h.drop) h.var h.var.same
  let w := use (h.wk h.drop) (d.fiber j) (t₀.pull h.drop) h.var
  exact lamEq h (o.wk h.drop) (arrowEq (d.fiber j) (o.wk h.drop) (d.inspect j).same w e)

theorem postAt (h : Form E A i) (s : TermAt E S (line (line A O) (sig i O)))
    (t₀ : TermAt E t (line A W)) (q : Yields E i O W D (act S (answers D t)) u) :
    Yields E i O W D (ask i O A S) u := by
  obtain ⟨_,x₀,e⟩ := q
  have o : Form E O (i+1) := p.outputs
  let j := Script.sole E 0
  let m := trivialMap h
  let l := p.fields h m
  let d := p.pull l.drop
  let w := d.values (h.wk l.drop) (m.pull l.drop) l.var
  let r := shape d (use ((p.results h m).wk l.drop) ((typed o).wk l.drop) (s.pull l.drop) w)
  let k := chooseType l r
  let c := letType l r t₀
  let v := x₀.conv c.rev
  let node := (pack l k t₀ v).conv (p.recEq h m s j).rev
  let f₁ := answersEqual p h t₀ (firstBeta l k t₀ v).rev
  let f₂ := ((secondBeta l k t₀ v).conv c).rev
  exact ⟨_,node,(p.extract.atRec p j h m s node).thenEq
    (resume p (p.results h m) s (p.values h m t₀) f₁ x₀ e f₂)⟩

end

end Hull

end IIR

end
