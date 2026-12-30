import IIR.Reflection.Part05

set_option autoImplicit false

section
/-! 每个已签收的阶段都有公共位置，可从母场原坐标出发而不损失一致性。
    母场上已提出的每一条覆盖在公共场确为覆盖。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

theorem Hall.returns (p : Hall E i a W d o r s) (w₀ : TermAt E w W)
    (h : Copy E i a a (component d id w) (graph unitRow) (index o id w)) :
    Parallel E a.room a.room (raw (enter i W d w) (exit i W d o)) unitRow := by
  have m : MapTo E a.room a.room unitRow := fun _ x => x
  let b := p.home.site
  have t : EqualMap E a.room a.room (eval (graph unitRow)) unitRow := expandGraph b b m
  have k : MapTo E a.room a.room (eval (index o id w)) :=
    fun j y => (p.view (.refl _) w₀).obeys.view.maps j (h.promote.start.maps j y)
  have u : Parallel E a.room a.room (raw (enter i W d w) (exit i W d o))
      (eval (index o id w)) := by
    constructor
    · intro Y L l x e x₀
      let v := h.promote.start.maps e x₀
      let y := w₀.pull e
      let d₀ := (p.received e y v).2
      exact Reaches.lower d₀.arrived d₀.before (p.returning e y v)
    · intro Y L l x e x₀
      let d₀ := (p.received e (w₀.pull e) (h.promote.start.maps e x₀)).2
      exact Reaches.lower d₀.before d₀.arrived d₀.enter
  have l : EqualMap E a.room a.room (eval (index o id w)) unitRow :=
    fun e y => (h.same e (h.promote.start.maps e y)).rev.thenEq (t e y)
  exact u.follow (eqPass b k m l) b
    (fun e y => p.exitView.maps e ((p.enroll w₀ h).maps e y)) k m

def receivedCases (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) : Cases X :=
  ⟨a.cases.ix,fun q k v => a.cases.hits q k (exit i W d o q v)⟩

theorem Hall.oldCases (p : Hall E i a W d o r s) :
    Registry E i (hall i W d r s) (receivedCases i a W d o) :=
  ⟨p.home.quoted.bearing,fun e h k => p.home.quoted.prices e h (p.exitView.maps e k)⟩

theorem Hall.repeats (_p : Hall E i a W d o r s) :
    Carry E (hall i W d r s) a.cases (receivedCases i a W d o) (exit i W d o) :=
  fun _ h => ⟨_,h,fun _ _ k => k⟩

theorem Office.readExit (p : Office E i a W d o) {x v : Obj Y}
    (e : Arrow L E m) (h : TermAt L x (W ∘ m)) (q : Here L (component d m x).room v) :
    EqAt L (atW (exit i W d o ∘ m) (Office.put i W d m x v))
      (act (index o m x) v) (a.room.pt ∘ m) := by
  let u := p.pairing.pull e
  let z := u.join h q
  let g := (Grove.reflChange e).more p.small h (u.left z) (u.beta₁ h q).rev
  let k := located p.read.toInOrder g (p.home.site.pull p.small.drop)
    p.over.term (.refl _) (u.right z)
  exact k.rev.thenEq (arrowEq (p.here e h).site.points (p.home.site.points.wk e)
    (p.view e h).term.same ((u.right z).conv (g.atType p.read.site.points).rev) (u.beta₂ h q))

end Survey
end Place

end IIR.Mahlo

end

section
/-! 每一当前阶段自身的真实覆盖，可以在公共场里逐项使用。
    这一步在该阶段内部取得新点，放回公共场并读回阶段终止。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

namespace Hall
variable {x j : Obj Y} (p : Hall E i a W d o r s)
include p

theorem tryCurrent (e : Arrow L E m)
    (x₀ : Here L ((hall i W d r s).to m) x)
    (k : TermAt L j (address i W d o m x).site.cases.ix)
    (accept : ∀ {Z : Type} {K : Base Z} {n : Z → Y} {v : Obj Z},
      Arrow K L n →
      Here K ((address i W d o m x).site.room.to n) v →
      Way K ((address i W d o m x).site.room.to n) ((address i W d o m x).loc ∘ n) v →
      Able K (cell ((address i W d o m x).site.cases.hits ∘ n) (j ∘ n) v) →
      let t := Office.put i W d (m ∘ n) (number i W d m x ∘ n) v
      Here K ((hall i W d r s).to (m ∘ n)) t →
      Way K ((hall i W d r s).to (m ∘ n)) (x ∘ n) t →
      Halt K ((hall i W d r s).to (m ∘ n)) t) :
    Halt L ((hall i W d r s).to m) x := by
  let b := p.seats e x₀
  let v := b.given.obeys.dst
  refine (p.stops.read e x₀).mpr (v.dense (.refl _) k b.localPt
    (v.site.dismiss (v.quoted.fits k) b.localPt ?_))
  intro Z K n y h y₀ u z
  let w := ((p.pairing.pull e).left x₀).pull h
  let t := p.received (e.comp h) w y₀
  let j₀ := b.pull h
  let step : Reaches K i (a.to (m ∘ n)) ((address i W d o m x).to n)
      (locate d o (m ∘ n) (number i W d m x ∘ n) y) :=
    ⟨_,.unit j₀.given,u⟩
  let q := accept h y₀ u z t.1
    ((p.moving.read (e.comp h) (x₀.pull h) t.1).mpr (t.2.extend j₀ step))
  exact t.2.back ((p.stops.read (e.comp h) t.1).mp q)

theorem oldDense : Founded E (hall i W d r s) (receivedCases i a W d o) := by
  intro Y L m j x e k x₀ h
  let t := p.seats e x₀
  obtain ⟨u,z,hits⟩ := t.given.obeys.passage (.refl _) k
  refine p.tryCurrent e x₀ z ?_
  intro Z K n v b v₀ _ h₀ _ y₀ l
  let a₀ := e.comp b
  let w := ((p.pairing.pull e).left x₀).pull b
  let former := p.view a₀ w
  let old := former.obeys.view.maps (.refl _) v₀
  let new := p.exitView.maps a₀ y₀
  let g := p.home.quoted.pull a₀
  let r₀ := (p.home.site.pull a₀).sameAt (g.fits (k.pull b)) old new
    (p.readExit a₀ w v₀).rev
  exact (p.site.pull a₀).refute ((p.oldCases.pull a₀).fits (k.pull b))
    (x₀.pull b) (h.pull b) y₀ l ((hits b v₀ h₀).byEq r₀)

end Hall
end Survey
end Place

end IIR.Mahlo

end

section
/-! 每一任务号都给出公共场上的一项覆盖。
    当前任何地址都可实际执行一次，利用当次截面返回原地址的停止。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

variable {R : Rate X} {y : Twin X} {q : Obj X} {J K₀ : Obj X}
def challengeAt (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) (y : Twin X) : CheckAt X := fun L m j x =>
  ∃ t, TermAt L t (W ∘ m) ∧
    Seen L i (a.to m) (component d m (onTwo y m t j)) (address i W d o m x).site
      (index o m (onTwo y m t j)) (address i W d o m x).map

def Challenges (E : Base X) (i : Nat) (a : Field X) (W I : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) (y : Twin X) (J : Obj X) :=
  Binary E i I (Office.all i W d) J (challengeAt i a W d o y)

namespace Running
variable (p : Running E i a A I R W d o y q)
include p

theorem challenges :
    ∃ J, Challenges E i a W I d o y J := by
  apply describeTwo p.indexTy p.pairing.total
  intro Y L m j x e j₀ x₀
  let h := p.small.wk e
  let k := e.comp h.drop
  let t := p.view k (p.nextStep k h.var (j₀.pull h.drop)).1
  exact Say.reply h (askSeen t (p.seats k (x₀.pull h.drop)).given) (Nat.le_refl _)

theorem nextMove {j x : Obj Y} (e : Arrow L E m)
    (x₀ : Here L ((hall i W d r s).to m) x) (j₀ : TermAt L j (I ∘ m)) :
    ∃ v, Here L ((hall i W d r s).to m) v ∧
    Reaches L i (a.to m) (address i W d o m x) (address i W d o m v) ∧
    challengeAt i a W d o y L m j v ∧
    (Able L (address i W d o m v).end → Able L (address i W d o m x).end) := by
  let z := (p.pairing.pull e).left x₀
  let b := p.seats e x₀
  obtain ⟨w,w₁,_,_,act₀,_⟩ := p.nextStep e z j₀
  let u := act₀.enlarge.back
  let h := u.start.maps (.refl _) b.localPt
  let t := p.received e w h
  let f := p.view e w
  have r₀ : Ride L i (a.to m) (address i W d o m x).site
      (component d m (onTwo y m (number i W d m x) j))
      (address i W d o m x).map (index o m (onTwo y m (number i W d m x) j))
      (eval w₁) := by
    exact ⟨b.given,f,u.down,eqPass b.given.obeys.src.site
      (fun k v => b.given.obeys.view.maps k (u.down.view.maps k v))
      f.obeys.view.maps (EqualMap.rev act₀.aligned)⟩
  exact ⟨_,t.1,t.2.extend b ⟨_,r₀,u.back.backward (.refl _) b.localPt⟩,
    ⟨_,z,_,t.2.turn⟩,fun k => u.start.finish (.refl _) b.localPt (t.2.back k)⟩

theorem dense (t : Hall E i a W d o r s) (j : Challenges E i a W I d o y J) :
    Founded E (hall i W d r s) (cases I J) := by
  intro Y L m k x e j₀ x₀ h
  obtain ⟨v,v₀,l,b,f⟩ := p.nextMove e x₀ j₀
  let g := (recorded t.site p.indexTy j.formed).pull e
  let z := (t.site.pull e).refute (g.fits j₀) x₀ h v₀
    ((t.moving.read e x₀ v₀).mpr l) ((j.read e j₀ v₀).mpr b)
  exact (t.stops.read e x₀).mpr (f ((t.stops.read e v₀).mp z))

end Running
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在小场上合并实际覆盖前，先把每项覆盖的命中函数编回原语法。
    原指标照搬，命中证只在实际输入点上换型。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {c d e : Cases X}

abbrev Refines (E : Base X) (M : Room X) (c d : Cases X) := Carry E M c d unitRow
theorem Refines.under (p : Refines E M c d) (r : Arrow L E m) :
    Refines L (M.to m) (c.to m) (d.to m) := Carry.pull p r
theorem Refines.chain (p : Refines E M c d) (q : Refines E M d e) :
    Refines E M c e := Carry.seq p q (show MapTo E M M unitRow from fun _ h => h)

structure Bank (E : Base X) (i : Nat) (M : Room X) (c : Cases X) : Prop where
  site : Site E i M
  recorded : Registry E i M c
  solve : Founded E M c

theorem Bank.pull (p : Bank E i M c) (r : Arrow L E m) :
    Bank L i (M.to m) (c.to m) :=
  ⟨p.site.pull r,p.recorded.pull r,Founded.pull p.solve r⟩

theorem Bank.order (p : Bank E i M c) : InOrder E i ⟨M,c⟩ :=
  ⟨p.site,p.recorded,p.solve⟩

def tickets (c : Cases X) : CheckAt X :=
  fun L m x y => Able L (cell (c.hits ∘ m) x y)

theorem Bank.signed (p : Bank E i M c) :
    ∃ d, Bank E i M d ∧ MarkedCases E i M d ∧ Refines E M c d := by
  let s := p.site
  let u := p.recorded.bearing
  obtain ⟨f,t⟩ := describeTwo (D:=tickets c) u s.points
    (fun r x₀ y₀ => Say.embody (p.recorded.prices r x₀ y₀))
  let g := Survey.recorded s u t.formed
  refine ⟨_,⟨s,g,?_⟩,⟨_,_,u,t.formed,rfl⟩,?_⟩
  · intro Y L m j x r h k v
    let y := s.pull r
    refine p.solve r h k (y.dismiss ((p.recorded.pull r).fits h) k ?_)
    intro Z K n z e l w h₀
    let b := r.comp e
    exact (s.pull b).refute ((g.pull b).fits (h.pull e)) (k.pull e) (v.pull e) l w
      ((t.read b (h.pull e) l).mpr h₀)
  · intro Y L m x r h
    refine ⟨_,h,?_⟩
    intro Z K n y e a₀
    exact (t.read (r.comp e) (h.pull e) a₀).mp

end Survey
end Place

end IIR.Mahlo

end

section
/-! 一次登记小族的全部覆盖。对任意给定的旧指标，
    合并的覆盖中确有一项逐点含在原条件中。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {c d e : Cases X}

open Grove
variable {u : Cases (X × Term)}
def blocks (i : Nat) (A : Obj X) (u : Cases (X × Term)) : Cases X :=
  ⟨Parcel.packed i A u.ix,
    fun q k x => u.hits (q,(sum i i A (abs u.ix) q).fst k)
      ((sum i i A (abs u.ix) q).snd k) x⟩

theorem Bank.byIndex (h : Form E A i) (s : Site E i M)
    (p : Bank h.bind i (M.to Prod.fst) u) :
    Bank E i M (blocks i A u) := by
  let k := Parcel.pairing h p.recorded.bearing
  refine ⟨s,⟨k.total,?_⟩,?_⟩
  · intro Y L m z x r z₀ x₀
    let a := k.pull r
    exact p.recorded.prices (along r h (a.left z₀)) (a.right z₀) x₀
  · intro Y L m z x r z₀ x₀
    let a := k.pull r
    exact p.solve (along r h (a.left z₀)) (a.right z₀) x₀

theorem Bank.oneIndex (h : Form E A i) (p : Bank h.bind i (M.to Prod.fst) u)
    (x₀ : TermAt E x A) :
    Refines E M (u.to fun y => (y,x y)) (blocks i A u) := by
  let k := Parcel.pairing h p.recorded.bearing
  intro Y L m j r j₀
  let z := k.pull r
  let t := x₀.pull r
  let v := z.join t j₀
  let q := (reflChange r).more h t (z.left v) (z.beta₁ t j₀).rev
  refine ⟨_,v,?_⟩
  intro Z K n w e a b
  let p₀ := p.recorded.bearing
  let a₁ := p.site.points.wk p₀.drop
  let h₀ := (q.more p₀ j₀ (z.right v) (z.beta₂ t j₀).rev)
  let k₀ := (through h₀ e).more a₁ a a a.same
  let same := k₀.atType
    (p.recorded.prices (p₀.drop.comp a₁.drop) (p₀.var.pull a₁.drop) a₁.var)
  exact b.byEq same.rev

end Survey
end Place

end IIR.Mahlo

end

section
/-! 一条覆盖的全体字段和成立证明，编成上一层的一个类型。
    这里不把全体这类覆盖作为实际分枝，只为选择少数几条提供统一表示。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {c d e : Cases X}

open Parcel Grove
variable {u : Cases Y} {D : Cases (X × Term)} {T : Obj X}

structure LedgerOf (E : Base X) (i : Nat) (M : Room X) (T : Obj X)
    (D : Cases (X × Term)) : Prop where
  form : Form E T (i+1)
  batch : Bank form.bind i (M.to Prod.fst) D
  receive : ∀ {c : Cases X}, Bank E i M c →
    ∃ x, TermAt E x T ∧
      ∀ {z : Obj X}, TermAt E z T → EqAt E x z T →
        Refines E M c (D.to fun q => (q,z q))

theorem makeBook {z : Obj Y} {l : X × Term → Y}
    (h : Bank L i (M.to m) u) (p : Block E (i+1) L m T z l)
    (load : ∀ {c : Cases X}, Bank E i M c → MarkedCases E i M c →
      ∃ n, Arrow E L n ∧ m ∘ n = id ∧ u.to n = c) :
    LedgerOf E i M T (u.to l) := by
  have v : m ∘ l = Prod.fst := funext p.tail
  have b := h.pull p.inspect
  have e : (M.to m).to l = M.to Prod.fst := congrArg M.to v
  rw [e] at b
  refine ⟨p.head,b,?_⟩
  intro c t
  obtain ⟨k,t₀,r,f⟩ := t.signed
  obtain ⟨n,y,q,rfl⟩ := load t₀ r
  have z₀ : TermAt E (z ∘ n) T := by
    have z₁ : TermAt E (z ∘ n) (T ∘ m ∘ n) := p.join.pull y
    rw [q] at z₁
    exact z₁
  refine ⟨_,z₀,?_⟩
  intro w w₀ g
  have b₀ : Change E E (m ∘ n) id := by rw [q];exact reflChange (.refl _)
  have g₀ : EqAt E (z ∘ n) w (T ∘ m ∘ n) := by rw [q];exact g
  let j₀ := p.beta y b₀ w₀ g₀
  have k₀ : Refines E ((M.to m).to (fun a => l (a,w a))) (u.to n)
      (u.to (fun a => l (a,w a))) := (renamed h.order j₀).passage
  have g₁ : (M.to m).to (fun a => l (a,w a)) = M :=
    congrArg M.to (funext (fun a => p.tail (a,w a)))
  rw [g₁] at k₀
  intro Z K o j h₀
  exact Refines.chain f k₀ h₀

theorem getBook (s : Site E i M) :
    ∃ T D, LedgerOf E i M T D := by
  let a := univ E i
  let b := (funSpace a.var (famTy (s.points.wk a.drop))).level (Nat.max_eq_right (Nat.le_succ _))
  let r := a.drop.comp b.drop
  let p := recorded (s.pull r) (a.var.pull b.drop) b.var
  obtain ⟨h,k⟩ := askCover (s.pull r) p
  let e := k.form.drop
  let q := Bank.mk (s.pull (r.comp e)) (p.pull e) ((k.read e).mp ⟨_,k.form.var⟩)
  obtain ⟨_,_,_,w⟩ := Code.join a (Code.join b (sealedAt k.form).ascend)
  refine ⟨_,_,makeBook q w ?_⟩
  intro c z l
  obtain ⟨_,_,t,u,rfl⟩ := l
  let j := along (along (.refl _) a t) b u
  obtain ⟨_,w₀⟩ := (k.read j).mpr z.solve
  exact ⟨_,along j k.form w₀,rfl,rfl⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 任取两项覆盖，用带有小层单位分量的零层布尔数选一项。
    不要求把 Bool 本身累积到任意层。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {c d e : Cases X}

open Place.Registry (pad up down retract plus)
def toggle (i : Nat) : Obj X := pad 0 i (hold Write.bool)
def optionAt (i : Nat) (b : Bool) : Obj X := up 0 i (hold Write.bool) (side b)
theorem toggles (E : Base X) (i : Nat) : Form E (toggle i) i :=
  (timesForm (bit E) (one E i)).level (Nat.zero_max i)

theorem selectCase (h : Form E A j) (x₀ : TermAt E x A) (y₀ : TermAt E y A) (i : Nat) :
    ∃ f : Family X, TermAt (toggles E i).bind f (next A) ∧
      ∀ b : Bool, EqAt E (if b then x else y) (fill f (optionAt i b)) A := by
  let p := bit E
  let q := constant p h
  let t := x₀.conv (constBeta p (trueBit _) h).rev
  let u := y₀.conv (constBeta p (falseBit _) h).rev
  let z := (byBit (q.pull p.drop) (t.pull p.drop) (u.pull p.drop) p.var).conv
    (constBeta (bit _) p.var (h.wk p.drop))
  let a := toggles E i
  let v := project (bit a.bind) (one a.bind i) a.var
  let e := along a.drop p v
  let z₀ := z.pull e
  refine ⟨_,z₀,?_⟩
  intro b
  let d := (Place.Registry.plus (j := i) p (sideAt E b))
  let n := project p (one E i) d
  let k := sameBody p (h.wk p.drop) z n (sideAt E b) (retract (j:=i) p (sideAt E b))
  apply EqAt.rev
  apply k.thenEq
  cases b
  · exact ((((bitLaw E j false).arg q).arg t).arg u).eq.conv (constBeta p (falseBit _) h)
  · exact ((((bitLaw E j true).arg q).arg t).arg u).eq.conv (constBeta p (trueBit _) h)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 两束覆盖实际合并，并保留每一束在各新处的担保。
    合并以后附带命中函数的真实对象项，可作为新小场的登记。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {c d e : Cases X}

theorem Bank.splice (p : Bank E i M c) (q : Bank E i M d) :
    ∃ k, Bank E i M k ∧ Refines E M c k ∧ Refines E M d k := by
  obtain ⟨T,D,o⟩ := getBook p.site
  obtain ⟨x,x₀,l⟩ := o.receive p
  obtain ⟨y,y₀,t⟩ := o.receive q
  obtain ⟨u,v,w⟩ := selectCase o.form x₀ y₀ i
  let a := toggles E i
  let e := along a.drop o.form v
  let k := o.batch.pull e
  let h := Bank.byIndex a p.site k
  refine ⟨_,h,?_,?_⟩
  · let b := Place.Registry.plus (j:=i) (bit E) (sideAt E true)
    let n := v.pull (along (.refl E) a b)
    intro Y L m j r j₀
    exact Refines.chain (l n (w true)) (Bank.oneIndex a k b) r j₀
  · let b := Place.Registry.plus (j:=i) (bit E) (sideAt E false)
    let n := v.pull (along (.refl E) a b)
    intro Y L m j r j₀
    exact Refines.chain (t n (w false)) (Bank.oneIndex a k b) r j₀

theorem Bank.three (p : Bank E i M c) (q : Bank E i M d) (u : Bank E i M e) :
    ∃ k, Bank E i M k ∧ MarkedCases E i M k ∧
      Refines E M c k ∧ Refines E M d k ∧ Refines E M e k := by
  obtain ⟨_,b,l,t⟩ := p.splice q
  obtain ⟨_,h,n,w⟩ := b.splice u
  obtain ⟨_,c₀,m,f⟩ := h.signed
  have v : Refines E M _ _ := Refines.chain n f
  exact ⟨_,c₀,m,Refines.chain l v,Refines.chain t v,Refines.chain w f⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 指定某一已到阶段的一个旧位置以及旧覆盖时，
    可询问是否已达该位置并且命中同一次旧覆盖。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a b c d e : Field X} {k : Obj X}

variable {p q t : Address X}

def Present (E : Base X) (i : Nat) (a : Field X) (p : Address X) (k : Obj X)
    (q : Address X) :=
  ∃ π, Ride E i a p.site q.site p.map q.map π ∧
    Way E p.site.room p.loc (atW π q.loc) ∧
    Has E (right p.site.cases.hits k) (atW π q.loc)

def present (i : Nat) (a : Field X) (p : Address X) (k : Obj X)
    (q : Address X) : Question X := fun L m =>
  Present L i (a.to m) (p.to m) (k ∘ m) (q.to m)

theorem Chosen.present (s : Chosen E i a p) (u : TermAt E k p.site.cases.ix)
    (v : Chosen E i a q) :
    Say E i (Survey.present i a p k q) := by
  have b : Fits E p.site.room i (Place.both i p.paths (right p.site.cases.hits k)) := by
    intro Y L m x r x₀
    exact (timesForm (s.localSite.passage r (s.localPt.pull r) x₀)
      (s.given.obeys.dst.quoted.prices r (u.pull r) x₀)).level (Nat.max_self _)
  refine (askHit s.given v.given b v.localPt).congr ?_
  intro Y L m e
  constructor
  · rintro ⟨π,t₀,v₀⟩
    let x := t₀.projection.view.maps (.refl _) (v.localPt.pull e)
    exact ⟨π,t₀,Able.split (s.localSite.passage e (s.localPt.pull e) x)
      (s.given.obeys.dst.quoted.prices e (u.pull e) x) v₀⟩
  · rintro ⟨π,t₀,u₀,v₀⟩
    let x := t₀.projection.view.maps (.refl _) (v.localPt.pull e)
    exact ⟨π,t₀,Able.paired (s.localSite.passage e (s.localPt.pull e) x)
      (s.given.obeys.dst.quoted.prices e (u.pull e) x) u₀ v₀⟩

theorem Present.after (s : Chosen E i a p) (u : TermAt E k p.site.cases.ix)
    (h : Present E i a p k q) (b : Birth E i a q t) : Present E i a p k t := by
  obtain ⟨π,v₀,z,g⟩ := h
  let f := v₀.projection.view
  let k₀ := b.turn.projection.view.maps (.refl _) b.arrived.localPt
  let x := s.localSite.points
  let y := b.before.localSite.points
  let e := sameBody y (x.wk y.drop) (f.maps y.drop y.var) b.before.localPt k₀ b.same.rev
  let t₀ := f.maps (.refl _) b.before.localPt
  let w := f.maps (.refl _) k₀
  exact ⟨_,v₀.compose b.turn,
    z.byEq (s.localSite.sameAt (s.localSite.paths s.localPt) t₀ w e),
    g.byEq (s.localSite.sameAt (s.given.obeys.dst.quoted.fits u) t₀ w e)⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 已到的旧点之后，任一旧覆盖都允许局部使用。
    真正执行时先把指定要求交给当前位置所在阶段，再取阶段局部应答。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

def mapStage (u : Field (X × Term)) (m : Y → X) : Field (Y × Term) :=
  u.to fun p => (m p.1,p.2)

theorem Office.pull (b : Office E i a W d o) (k : Arrow L E m) :
    Office L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) := by
  obtain ⟨w,w₀,v⟩ := b.initial
  let t := k.pair b.small
  exact ⟨b.home.pull k,b.small.wk k,⟨_,w₀.pull k,v.pull k⟩,b.read.pull t,b.over.pull t⟩

theorem Hall.pull (b : Hall E i a W d o r s) (k : Arrow L E m) :
    Hall L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) (r ∘ m) (s ∘ m) :=
  ⟨b.toOffice.pull k,⟨b.moving.formed.pull k,fun j => b.moving.read (k.comp j)⟩,
    ⟨b.stops.formed.pull k,fun j => b.stops.read (k.comp j)⟩⟩

variable {p : Address X} {k : Obj X}
theorem Hall.localize (z : Hall E i a W d o r s) (h : Chosen E i a p)
    (j : TermAt E k p.site.cases.ix) (u : Here E (hall i W d r s) v)
    (g : Reaches E i a p (address i W d o id v))
    (take : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
      Here L ((hall i W d r s).to m) w → Way L ((hall i W d r s).to m) (v ∘ m) w →
      Present L i (a.to m) (p.to m) (k ∘ m) (address i W d o m w) →
      Halt L ((hall i W d r s).to m) w) :
    Halt E (hall i W d r s) v := by
  obtain ⟨π,b,t⟩ := g
  obtain ⟨k',k'₀,f⟩ := b.projection.passage (.refl _) j
  refine z.tryCurrent (.refl _) u k'₀ ?_
  intro Y L m x e x₀ l w _ n n₀
  let b₀ := b.pull e
  let y := (z.seats (.refl _) u).localPt.pull e
  let q := b₀.projection.view
  let z₀ := q.maps (.refl _) x₀
  let path := h.localSite.chain e (h.localPt.pull e)
    (q.maps (.refl _) y) z₀ (t.pull e) (q.future (.refl _) y x₀ l)
  let r₀ := z.received e (((z.pairing.left u).pull e)) x₀
  exact take e n n₀
    (Present.after (q:=locate d o m (number i W d id v ∘ m) x) (h.pull e) (j.pull e) ⟨π ∘ m,b₀,path,f e x₀ w⟩ r₀.2)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 到达旧点和命中旧覆盖的判据都在原小层。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

variable {p : Address X} {k : Obj X}

def closedTo (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) (p : Address X) : TestAt X := fun L m x =>
  Reaches L i (a.to m) (p.to m) (address i W d o m x)
def issue (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) (p : Address X) : CheckAt X := fun L m k x =>
  Present L i (a.to m) (p.to m) k (address i W d o m x)

structure Locate (E : Base X) (i : Nat) (a : Field X)
    (W : Obj X) (d : Field (X × Term)) (o : Obj (X × Term)) (r s : Obj X)
    (p : Address X) (f g : Obj X) : Prop extends Hall E i a W d o r s where
  held : Chosen E i a p
  condition : Unary E i (Office.all i W d) f (closedTo i a W d o p)
  hit : Binary E i p.site.cases.ix (Office.all i W d) g (issue i a W d o p)

theorem Hall.find (u : Hall E i a W d o r s) (h : Chosen E i a p) :
    ∃ f g, Locate E i a W d o r s p f g := by
  let t := u.pairing.total
  obtain ⟨_,v⟩ := describe (D:=closedTo i a W d o p) t
    (fun r y => (h.pull r).ask (u.seats r y))
  obtain ⟨_,w⟩ := describeTwo (D:=issue i a W d o p)
    h.given.obeys.dst.quoted.bearing t (fun r x y => (h.pull r).present x (u.seats r y))
  exact ⟨_,_,u,h,v,w⟩

def unary (f : Obj X) : Row X := fun q x => f q ⬝ x
def spot (i : Nat) (M : Room X) (p : Address X) (f g : Obj X) : Cases X :=
  ⟨p.site.cases.ix,fun q j => mix i (right (cases p.site.cases.ix g).hits (hold j))
    (no M (unary f)) q⟩

namespace Locate
variable (t : Locate E i a W d o r s p f g)
include t
theorem accepting : Fits E (hall i W d r s) i (unary f) := by
  intro Y L m x b l
  exact mapType (t.site.points.wk b) (t.condition.formed.pull b) l
theorem registry : Registry E i (hall i W d r s) (cases p.site.cases.ix g) :=
  recorded t.site t.held.given.obeys.dst.quoted.bearing t.hit.formed

theorem marked : Registry E i (hall i W d r s) (spot i (hall i W d r s) p f g) := by
  refine ⟨t.registry.bearing,?_⟩
  intro Y L m j x e k v
  exact coprodWell (t.registry.prices e k v) (((t.site.fitsNo t.accepting) e v).level (Nat.max_self _))

theorem bank : Bank E i (hall i W d r s) (spot i (hall i W d r s) p f g) := by
  refine ⟨t.site,t.marked,?_⟩
  intro Y L m k x u j v h
  let b := t.site.pull u
  have c : Fits L ((hall i W d r s).to m) i (unary f ∘ m) := t.accepting.pull u
  have q₀ : Fits L ((hall i W d r s).to m) i (no ((hall i W d r s).to m) (unary f ∘ m)) :=
    fun _ _ _ _ j k => (b.fitsNo c j k).level (Nat.max_self _)
  obtain ⟨l,w⟩ := (parse b ((t.registry.pull u).fits j) q₀ v).mp h
  refine b.against (b.fitsNo c) v w (b.dismiss c v ?_)
  intro Z K n y e q delta reached
  let a₀ := u.comp e
  let r₀ := t.condition.read a₀ q
  refine (t.toHall.pull a₀).localize (t.held.pull a₀) (j.pull e) q
    (r₀.mp reached) ?_
  intro H D z a₁ r₁ w₁ l₁ t₁
  let h₁ := a₀.comp r₁
  let m₁ := e.comp r₁
  let s₁ := t.site.pull h₁
  let g₀ := (t.hit.read h₁ (j.pull m₁) w₁).mpr t₁
  exact s₁.refute ((t.registry.pull h₁).fits (j.pull m₁)) (v.pull m₁)
    (l.pull m₁) w₁ (t.site.chain h₁ (v.pull m₁) (q.pull r₁) w₁ (delta.pull r₁) l₁) g₀

end Locate
end Survey
end Place

end IIR.Mahlo

end
