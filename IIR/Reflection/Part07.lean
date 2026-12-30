import IIR.Reflection.Part06

set_option autoImplicit false

section
/-! 已达到指定旧点时，登记的命中可直接消去到后来的目标。
    负分支只需带来母场当处终止，正分支给实际投影和两项条件。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

variable {p : Address X} {k : Obj X} {c c' : Cases X}
def Answers (E : Base X) (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) (r s : Obj X) (p : Address X) (k : Obj X)
    (c : Cases X) (j : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x B : Obj Y}, Arrow L E m →
    Here L ((hall i W d r s).to m) x → Able L (cell (c.hits ∘ m) (j ∘ m) x) →
    Reaches L i (a.to m) (p.to m) (address i W d o m x) →
    Form L B i →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y}, Arrow K L n →
      Present K i (a.to (m ∘ n)) (p.to (m ∘ n)) (k ∘ m ∘ n) (address i W d o (m ∘ n) (x ∘ n)) →
      Able K (B ∘ n)) →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y}, Arrow K L n →
      Halt K ((hall i W d r s).to (m ∘ n)) (x ∘ n) → Able K (B ∘ n)) →
    Able L B

def AtPoint (E : Base X) (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) (r s : Obj X) (p : Address X) (c : Cases X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {k : Obj Y}, Arrow L E m →
    TermAt L k (p.site.cases.ix ∘ m) →
    ∃ j, TermAt L j (c.ix ∘ m) ∧ Answers L i (a.to m) (W ∘ m) (mapStage d m)
      (relabel o m) (r ∘ m) (s ∘ m) (p.to m) k (c.to m) j

theorem AtPoint.refine (h : AtPoint E i a W d o r s p c)
    (v : Refines E (hall i W d r s) c c') : AtPoint E i a W d o r s p c' := by
  intro Y L m k t u
  obtain ⟨j,f,g⟩ := h t u
  obtain ⟨l,b,q⟩ := v t f
  refine ⟨l,b,?_⟩
  intro Z K n x B z x₀ r₀
  exact g z x₀ (q z x₀ r₀)

theorem Locate.useAt (t : Locate E i a W d o r s p f g) :
    AtPoint E i a W d o r s p (spot i (hall i W d r s) p f g) := by
  intro Y L m j u j₀
  refine ⟨_,j₀,?_⟩
  intro Z K n v B e v₀ claim reach b pos neg
  let w := u.comp e
  let k := t.registry.prices w (j₀.pull e) v₀
  let l := (t.site.fitsNo t.accepting w v₀).level (Nat.max_self _)
  refine eitherBack k l b (assumeAt k b ?_) (assumeAt l b ?_) claim
  · intro H D z a x
    exact pos a ((t.hit.read (w.comp a) (j₀.pull (e.comp a)) (v₀.pull a)).mp x)
  · intro H D z a x
    exact neg a ((t.site.pull (w.comp a)).against
      (t.accepting.pull (w.comp a)) (v₀.pull a) x (((t.condition.read w v₀).mpr reach).pull a))

end Survey
end Place

end IIR.Mahlo

end

section
/-! 先取当前任意地址，再取该地址场内的一点。
    两次小族合并保留每个这种位置上的原覆盖在公共场中的应用。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

variable {c c' : Cases X} {p : Address X}
theorem AtPoint.pull (q : AtPoint E i a W d o r s p c) (h : Arrow L E m) :
    AtPoint L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) (r ∘ m) (s ∘ m)
      (p.to m) (c.to m) := fun e => q (h.comp e)

def Focused (E : Base X) (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) (r s : Obj X) (c : Cases X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x v : Obj Y}, Arrow L E m →
    TermAt L x (W ∘ m) → Here L (component d m x).room v →
    AtPoint L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) (r ∘ m) (s ∘ m)
      (locate d o m x v) (c.to m)

theorem Focused.refine (p : Focused E i a W d o r s c)
    (h : Refines E (hall i W d r s) c c') :
    Focused E i a W d o r s c' := by
  intro Y L m x v e t u
  exact AtPoint.refine (p e t u) (Refines.under h e)

theorem Bank.pick {c : Cases (X × Term)} {x : Obj Y}
    (h : Form E A i) (p : Bank h.bind i (M.to Prod.fst) c)
    (r₀ : Arrow L E m) (x₀ : TermAt L x (A ∘ m)) :
    Refines L (M.to m) (c.to fun v => (m v,x v)) ((blocks i A c).to m) := by
  have w := p.pull (r₀.pair h)
  intro Z K n y k
  exact Bank.oneIndex (M:=M.to m) (h.wk r₀) w x₀ k

theorem Hall.focused (p : Hall E i a W d o r s) :
    ∃ c, Bank E i (hall i W d r s) c ∧ Focused E i a W d o r s c := by
  let j := p.small
  let k := p.read.site.points
  let l := j.drop.comp k.drop
  let b := p.chosen l (j.var.pull k.drop) k.var
  obtain ⟨_,_,h⟩ := (p.pull l).find b
  let v := Bank.byIndex k (p.site.pull j.drop) h.bank
  refine ⟨_,Bank.byIndex j p.site v,?_⟩
  intro Y L m w x e w₀ x₀
  let e₁ := along e j w₀
  let e₂ := along e₁ k x₀
  intro Z K n t b₀ l₀
  exact AtPoint.refine (AtPoint.pull h.useAt e₂)
    (Refines.chain (Bank.pick (M:=(hall i W d r s).to Prod.fst) k h.bank e₁ x₀)
      (Bank.pick j v e w₀)) b₀ l₀

end Survey
end Place

end IIR.Mahlo

end

section
/-! 任意小任务族的重复调度得到一座公共小场。
    它保守扩张基础场，登记旧覆盖、每一实际任务和任意已到阶段的覆盖。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

variable {R : Rate X} {y : Twin X} {q J : Obj X} {c : Cases X}

def endOf (i : Nat) (W : Obj X) (d : Field (X × Term)) (r s : Obj X) (c : Cases X) :
    Field X := ⟨hall i W d r s,c⟩

structure Schedule (E : Base X) (i : Nat) (a : Field X)
    (A I : Obj X) (R : Rate X) (W : Obj X) (d : Field (X × Term)) (o : Obj (X × Term))
    (y : Twin X) (q r s : Obj X) (c : Cases X) (J w : Obj X) : Prop where
  work : Running E i a A I R W d o y q
  hallOf : Hall E i a W d o r s
  complete : Ground E i (endOf i W d r s c)
  start : Enlarges E i a (endOf i W d r s c) (exit i W d o) (enter i W d w)
  asks : Challenges E i a W I d o y J
  recur : Refines E (hall i W d r s) (cases I J) c
  recover : Focused E i a W d o r s c

theorem arrange (p : Running E i a A I R W d o y q) :
    ∃ r s c J w, Schedule E i a A I R W d o y q r s c J w := by
  obtain ⟨r,s,t⟩ := p.setUp
  let b := Bank.mk t.site t.oldCases t.oldDense
  obtain ⟨J,h⟩ := p.challenges
  let u := Bank.mk t.site (recorded t.site p.indexTy h.formed) (p.dense t h)
  obtain ⟨_,v,g⟩ := t.focused
  obtain ⟨c,k,l,o₀,z,f⟩ := b.three u v
  let m := hall i W d r s
  have m₀ : MapTo E m m unitRow := fun _ x => x
  have d₀ : Projection E i a (endOf i W d r s c) (exit i W d o) :=
    ⟨p.home.toInOrder,k.order,t.exitView,Carry.seq t.repeats o₀ m₀⟩
  obtain ⟨w,w₀,h₀⟩ := p.initial
  exact ⟨_,_,_,_,_,p,t,⟨k.order,t.coded,l⟩,
    ⟨d₀,t.enroll w₀ h₀,t.returns w₀ h₀⟩,h,z,Focused.refine g f⟩

theorem schedule (p : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (t : Team E i a A I R) :
    ∃ W d l y q r s c J w, Schedule E i a A I R W d l y q r s c J w := by
  obtain ⟨W,d,l,y,q,r⟩ := gather p h k t
  exact ⟨_,_,_,_,_,arrange r⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 两个可见坐标之间的一条实际小关系。每个合格坐标对都带原位置项，
    两个投影都有原来的判断计算律。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Grove
variable {R : CheckAt X} {D U L₀ : Obj X}

structure Matrix (E : Base X) (i : Nat) (A B : Obj X) (R : CheckAt X)
    (U : Obj X) (π σ : Row X) : Prop where
  shape : Form E U i
  left : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (U ∘ m) → TermAt L (atW (π ∘ m) t) (A ∘ m)
  right : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (U ∘ m) → TermAt L (atW (σ ∘ m) t) (B ∘ m)
  ok : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (U ∘ m) → R L m (atW (π ∘ m) t) (atW (σ ∘ m) t)
  lift : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → TermAt L y (B ∘ m) → R L m x y →
    ∃ t, TermAt L t (U ∘ m) ∧ EqAt L (atW (π ∘ m) t) x (A ∘ m) ∧
      EqAt L (atW (σ ∘ m) t) y (B ∘ m)

def checkRow (f : Obj X) : Twin X :=
  act (act (again f) (next Prod.snd)) Prod.snd
def checkData (i : Nat) (B f : Obj X) : Family X :=
  Parcel.packed i (next B) (checkRow f)
def firstOf (i : Nat) (A B f : Obj X) : Row X :=
  fun q x => (sum i i A (abs (checkData i B f)) q).fst x
def nextOf (i : Nat) (A B f : Obj X) : Row X :=
  fun q x => (sum i i A (abs (checkData i B f)) q).snd x
def secondOf (i : Nat) (A B f : Obj X) : Row X :=
  fun q x =>
    (sum i i (next B) (abs (checkRow f)) (q,firstOf i A B f q x)).fst (nextOf i A B f q x)

theorem rowType (h : Form E B i) (p : TermAt E f (family i B)) :
    Form h.bind (act (next f) Prod.snd) i := mapType (h.wk h.drop) (p.pull h.drop) h.var

theorem buildRow (k : Form E B i) (q : TermAt E f (family i B)) :
    Pairing E i (Parcel.packed i B (act (next f) Prod.snd)) B
      (act (next f) Prod.snd) :=
  Parcel.pairing k (rowType k q)

theorem stems (h : Form E A i) (k : Form E B i) (p : TermAt E f (line A (family i B))) :
    Pairing E i (Parcel.packed i A (checkData i B f)) A (checkData i B f) :=
  let y := k.wk h.drop
  let t := use (h.wk h.drop) (famTy y) (p.pull h.drop) h.var
  Parcel.pairing h (buildRow y t).total

theorem matrixOf (h : Form E A i) (k : Form E B i) (p : Binary E i A B f R) :
    Matrix E i A B R (Parcel.packed i A (checkData i B f)) (firstOf i A B f)
      (secondOf i A B f) := by
  let b := stems h k p.formed
  refine ⟨b.total,fun r z => (b.pull r).left z,?_,?_,?_⟩
  · intro Y L m t r z
    let a := b.pull r
    let q := use (h.wk r) (famTy (k.wk r)) (p.formed.pull r) (a.left z)
    exact (buildRow (k.wk r) q).left (a.right z)
  · intro Y L m t r z
    let a := b.pull r
    let q := use (h.wk r) (famTy (k.wk r)) (p.formed.pull r) (a.left z)
    let c := buildRow (k.wk r) q
    exact (p.read r (a.left z) (c.left (a.right z))).mp ⟨_,c.right (a.right z)⟩
  · intro Y L m x y r x₀ y₀ v
    let a := b.pull r
    let q := use (h.wk r) (famTy (k.wk r)) (p.formed.pull r) x₀
    let c := buildRow (k.wk r) q
    obtain ⟨u,u₀⟩ := (p.read r x₀ y₀).mpr v
    let j := c.join y₀ u₀
    let w := a.join x₀ j
    refine ⟨_,w,a.beta₁ x₀ j,?_⟩
    let d₀ := buildRow (k.wk h.drop) (use (h.wk h.drop) (famTy (k.wk h.drop))
      (p.formed.pull h.drop) h.var)
    let z := (reflChange r).more h x₀ (a.left w) (a.beta₁ x₀ j).rev
    let z₀ := z.more b.tail j (a.right w) (a.beta₂ x₀ j).rev
    let e := z₀.onValue (k.wk (h.drop.comp b.tail.drop))
      ((d₀.pull b.tail.drop).left b.tail.var)
    exact e.rev.thenEq (c.beta₁ y₀ u₀)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 开投影还反映终止，并允许从当前点提升投影下的每一步。
    回到目标位只需一次逐点判断 β。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Grove
variable {R : CheckAt X} {D U L₀ : Obj X}

structure OpenMap (E : Base X) (i : Nat) (M N : Room X) (π : Row X) : Prop
    extends View E i i M N π where
  reflect : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (N.to m) v → Halt L (N.to m) v → Halt L (M.to m) (atW (π ∘ m) v)
  advance : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v w : Obj Y}, Arrow L E m →
    Here L (N.to m) v → Here L (M.to m) w →
    Way L (M.to m) (atW (π ∘ m) v) w →
    ∃ u, Here L (N.to m) u ∧ Way L (N.to m) v u ∧ EqAt L (atW (π ∘ m) u) w (M.pt ∘ m)

namespace OpenMap
variable (p : OpenMap E i M N π)
include p

theorem pull (r : Arrow L E m) : OpenMap L i (M.to m) (N.to m) (π ∘ m) :=
  ⟨p.toView.pull r,fun e => p.reflect (r.comp e),fun e => p.advance (r.comp e)⟩

theorem deny (h : Fits E M i σ) (x₀ : Here E N x)
    (denial : Has E (no N (raw π σ)) x) :
    Has E (no M σ) (atW π x) := by
  have d : Fits E N i (raw π σ) :=
    fun _ _ _ _ s z => h s (p.maps s z)
  refine p.source.dismiss h (p.maps (.refl _) x₀) ?_
  intro Y L n w k w₀ t₀ z
  let p₂ := p.pull k
  obtain ⟨a,a₀,g,b⟩ := p.advance k (x₀.pull k) w₀ t₀
  let p₀ := p₂.maps (.refl _) a₀
  let z₀ := z.byEq (p₂.source.sameAt (h.pull k) w₀ p₀ b.rev)
  let l₀ := p₂.target.refute (d.pull k) (x₀.pull k)
    (denial.pull k) a₀ g z₀
  exact (p₂.reflect (.refl _) a₀ l₀).byEq
    (p₂.source.sameAt p₂.source.stops p₀ w₀ b)

end OpenMap
end Survey
end Place

end IIR.Mahlo

end

section
/-! 关系的小场采用两坐标同时前进。终止只看左坐标，
    右坐标的终止若传回左边，即得右投影。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Grove
variable {R : CheckAt X} {D U L₀ : Obj X}

def pairSteps (M N : Room X) (π σ : Row X) : CheckAt X :=
  fun L m x y => Way L (M.to m) (atW (π ∘ m) x) (atW (π ∘ m) y) ∧
    Way L (N.to m) (atW (σ ∘ m) x) (atW (σ ∘ m) y)
def leftEnds (M : Room X) (π : Row X) : TestAt X :=
  fun L m x => Halt L (M.to m) (atW (π ∘ m) x)

structure Amid (E : Base X) (i : Nat) (M N : Room X) (R : CheckAt X)
    (U : Obj X) (π σ : Row X) (f g : Obj X) : Prop where
  lsite : Site E i M
  rsite : Site E i N
  indices : Matrix E i M.pt N.pt R U π σ
  step : Binary E i U U f (pairSteps M N π σ)
  endAt : Unary E i U g (leftEnds M π)

theorem middle (s : Site E i M) (t : Site E i N)
    (k : Matrix E i M.pt N.pt R U π σ) : ∃ f g, Amid E i M N R U π σ f g := by
  have z : ∃ f, Binary E i U U f (pairSteps M N π σ) := by
    apply describeTwo k.shape k.shape
    intro Y L m x y r a b
    exact (Say.embody (s.passage r (k.left r a) (k.left r b))).pair
      (Say.embody (t.passage r (k.right r a) (k.right r b)))
  obtain ⟨_,h⟩ := z
  obtain ⟨_,q⟩ := describe (D:=leftEnds M π) k.shape
    (fun r a => Say.embody (s.bottom r (k.left r a)))
  exact ⟨_,_,s,t,k,h,q⟩

namespace Amid
variable (p : Amid E i M N R U π σ f g)
include p
theorem fields : Terrain.Fields E i U f g := ⟨p.indices.shape,p.step.formed,p.endAt.formed⟩
theorem marked : MarkedRoom E i (Terrain.build U f g) := ⟨_,_,_,p.fields,rfl⟩

theorem site : Site E i (Terrain.build U f g) := by
  refine ⟨p.fields.unpack,?_,?_,?_⟩
  · intro Y L m x r a
    exact (p.step.read r a a).mpr ⟨p.lsite.stay r (p.indices.left r a),
      p.rsite.stay r (p.indices.right r a)⟩
  · intro Y L m x y z r a b c l t
    obtain ⟨l₀,l₁⟩ := (p.step.read r a b).mp l
    obtain ⟨t₀,t₁⟩ := (p.step.read r b c).mp t
    exact (p.step.read r a c).mpr
      ⟨p.lsite.chain r (p.indices.left r a) (p.indices.left r b) (p.indices.left r c) l₀ t₀,
       p.rsite.chain r (p.indices.right r a) (p.indices.right r b) (p.indices.right r c) l₁ t₁⟩
  · intro Y L m x y r a b l end₀
    exact (p.endAt.read r b).mpr (p.lsite.pass r (p.indices.left r a)
      (p.indices.left r b) ((p.step.read r a b).mp l).1 ((p.endAt.read r a).mp end₀))

theorem omitPoint : View E i i M (Terrain.build U f g) π :=
  ⟨p.lsite,p.site,p.indices.left,fun r a b c => ((p.step.read r a b).mp c).1,
    fun r a => (p.endAt.read r a).mpr⟩

end Amid
end Survey
end Place

end IIR.Mahlo

end

section
/-! 得到一对合法坐标后，可实际进入中间场。
    只要两个坐标的前进能匹配，即获得开投影。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Grove
variable {R : CheckAt X} {D U L₀ : Obj X}

theorem stepTo (s : Site E i M) (a : Here E M x) (b : Here E M y) (c : Here E M z)
    (l : Way E M x y) (e : EqAt E z y M.pt) : Way E M x z :=
  l.byEq (s.sameAt (s.paths a) b c e.rev)

def CanLift (E : Base X) (M N : Room X) (R : CheckAt X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y z : Obj Y}, Arrow L E m →
    Here L (M.to m) x → Here L (N.to m) y → R L m x y →
    Here L (M.to m) z → Way L (M.to m) x z →
    ∃ w, Here L (N.to m) w ∧ Way L (N.to m) y w ∧ R L m z w

def AtEnd (E : Base X) (M N : Room X) (R : CheckAt X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    Here L (M.to m) x → Here L (N.to m) y → R L m x y →
    Halt L (N.to m) y → Halt L (M.to m) x

namespace Amid
variable (p : Amid E i M N R U π σ f g)
include p
theorem openAt (h : CanLift E M N R) : OpenMap E i M (Terrain.build U f g) π := by
  refine ⟨p.omitPoint,fun r x₀ => (p.endAt.read r x₀).mp,?_⟩
  intro Y L m x y e x₀ y₀ l
  let v := p.indices.left e x₀
  let t := p.indices.right e x₀
  obtain ⟨z,z₀,k,b⟩ := h e v t (p.indices.ok e x₀) y₀ l
  obtain ⟨w,w₀,r,s⟩ := p.indices.lift e y₀ z₀ b
  exact ⟨w,w₀,(p.step.read e x₀ w₀).mpr
    ⟨stepTo (p.lsite.pull e) v y₀ (p.indices.left e w₀) l r,
     stepTo (p.rsite.pull e) t z₀ (p.indices.right e w₀) k s⟩,r⟩
theorem second (h : AtEnd E M N R) : View E i i N (Terrain.build U f g) σ :=
  ⟨p.rsite,p.site,p.indices.right,fun r a b c => ((p.step.read r a b).mp c).2,
    fun r a t => (p.endAt.read r a).mpr
      (h r (p.indices.left r a) (p.indices.right r a) (p.indices.ok r a) t)⟩

end Amid
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把公共场中的一次访问指向旧场中的一个实际位置。
    两点只要求可互达，判断等式不必内化。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a b c d e : Field X} {k : Obj X}

variable {p q t : Address X}

def matchAt (i : Nat) (p : Address X) : Row X :=
  Place.both i p.paths (fun z x => p.site.room.rel z x (p.loc z))

def Linked (E : Base X) (i : Nat) (a : Field X) (p q : Address X) :=
  ∃ π, Ride E i a p.site q.site p.map q.map π ∧
    Way E p.site.room p.loc (atW π q.loc) ∧ Way E p.site.room (atW π q.loc) p.loc

def linked (i : Nat) (a : Field X) (p q : Address X) : Question X := fun L m =>
  Linked L i (a.to m) (p.to m) (q.to m)

theorem askLinked (h : Chosen E i a p) (l : Chosen E i a q) :
    Say E i (linked i a p q) := by
  let s := h.localSite
  have b : Fits E p.site.room i (matchAt i p) := by
    intro Y L m z r z₀
    exact (timesForm (s.passage r (h.localPt.pull r) z₀)
      (s.passage r z₀ (h.localPt.pull r))).level (Nat.max_self _)
  refine (askHit h.given l.given b l.localPt).congr ?_
  intro Y L m r
  let y := h.localPt.pull r
  constructor
  · rintro ⟨π,t₀,v₀⟩
    let x := t₀.projection.view.maps (.refl _) (l.localPt.pull r)
    exact ⟨π,t₀,Able.split (s.passage r y x) (s.passage r x y) v₀⟩
  · rintro ⟨π,t₀,u₀,v₀⟩
    let x := t₀.projection.view.maps (.refl _) (l.localPt.pull r)
    exact ⟨π,t₀,Able.paired (s.passage r y x) (s.passage r x y) u₀ v₀⟩

def Address.moveTo (p : Address X) (x : Obj X) : Address X := {p with loc := x}

theorem Ride.read (h : Ride E i a p.site q.site p.map q.map π) (b : Chosen E i a q) :
    Linked E i a (p.moveTo (atW π q.loc)) q :=
  let l := h.projection.src.site.stay (.refl _) (h.projection.view.maps (.refl _) b.localPt)
  ⟨_,h,l,l⟩

namespace Linked
theorem reaches (h : Linked E i a p q) : Reaches E i a p q := by
  obtain ⟨_,u,v,_⟩ := h
  exact ⟨_,u,v⟩

theorem over (s : Chosen E i a q) (o : Seen E i a b q.site f q.map) :
    ∃ y, Here E b.room y ∧ Linked E i a ⟨b,f,y⟩ q := by
  obtain ⟨π,u⟩ := o
  let t := u.projection.view.maps (.refl _) s.localPt
  let z := u.projection.src.site.stay (.refl _) t
  exact ⟨_,t,_,u,z,z⟩

theorem back (s : Chosen E i a p) (u : Chosen E i a q) (h : Linked E i a p q) :
    Way E a.room q.out p.out := by
  obtain ⟨π,k,_,b⟩ := h
  let e := s.given.obeys.view
  let z := k.projection.view.maps (.refl _) u.localPt
  exact e.source.chain (.refl _) u.out (e.maps (.refl _) z) s.out
    (k.sync.backward (.refl _) u.localPt) (e.future (.refl _) z s.localPt b)

theorem forward (s : Chosen E i a p) (u : Chosen E i a q)
    (v : Chosen E i a t) (h : Linked E i a p q) (l : Reaches E i a q t) :
    ∃ y, Here E p.site.room y ∧ Way E p.site.room p.loc y ∧
      Linked E i a (p.moveTo y) t := by
  obtain ⟨π,k,b⟩ := Reaches.next s u v h.reaches l
  exact ⟨_,k.projection.view.maps (.refl _) v.localPt,b,k.read (p:=p) v⟩

end Linked
end Survey
end Place

end IIR.Mahlo

end

section
/-! 公共场的具体后继任指一座旧场。只有实际投影对位的位置
    才取得两套坐标，并在前进后再次对位。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}
variable {c : Cases X} {e : Field X} {τ : Row X} {t U : Obj X}

structure Visit (E : Base X) (i : Nat) (a : Field X) (W : Obj X)
    (d : Field (X × Term)) (o : Obj (X × Term)) (r s : Obj X) (c : Cases X)
    (e : Field X) (τ : Row X) (t : Obj X) : Prop where
  hallOf : Hall E i a W d o r s
  held : TermAt E t W
  ground : Ground E i e
  dest : Projection E i (endOf i W d r s c) e τ
  focus : Focused E i a W d o r s c

def witnessAt (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term))
    (o : Obj (X × Term)) (τ : Row X) (t : Obj X) : CheckAt X :=
  fun L m x y => Linked L i (a.to m) (locate d o m (t ∘ m) y)
    (address i W d o m (atW (τ ∘ m) x))

namespace Visit
variable (v₀ : Visit E i a W d o r s c e τ t)
include v₀

theorem pull (h : Arrow L E m) :
    Visit L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) (r ∘ m) (s ∘ m)
      (c.to m) (e.to m) (τ ∘ m) (t ∘ m) :=
  ⟨v₀.hallOf.pull h,v₀.held.pull h,v₀.ground.pull h,
    v₀.dest.pull h,fun z => v₀.focus (h.comp z)⟩

theorem spot {x : Obj Y} (h : Arrow L E m) (x₀ : Here L (e.room.to m) x) :
    Chosen L i (a.to m) (address i W d o m (atW (τ ∘ m) x)) :=
  v₀.hallOf.seats h (v₀.dest.view.maps h x₀)

theorem rows : CanLift E e.room (component d id t).room (witnessAt i a W d o τ t) := by
  intro Y L m x y z h x₀ y₀ g z₀ k
  let b := v₀.dest.view
  let q := (v₀.hallOf.moving.read h (b.maps h x₀) (b.maps h z₀)).mp (b.future h x₀ z₀ k)
  exact Linked.forward (v₀.hallOf.chosen h (v₀.held.pull h) y₀)
    (v₀.spot h x₀) (v₀.spot h z₀) g q

theorem back : AtEnd E e.room (component d id t).room (witnessAt i a W d o τ t) := by
  intro Y L m x y h x₀ y₀ g z
  exact v₀.dest.view.finish h x₀
    ((v₀.hallOf.stops.read h (v₀.dest.view.maps h x₀)).mpr
      (Reaches.final (v₀.hallOf.chosen h (v₀.held.pull h) y₀) (v₀.spot h x₀)
        (Linked.reaches g) z))

theorem setup : ∃ U π σ f g,
    Amid E i e.room (component d id t).room (witnessAt i a W d o τ t) U π σ f g := by
  let b := v₀.ground.site
  let k := (v₀.hallOf.view (.refl _) v₀.held).obeys.dst.site
  obtain ⟨u,z⟩ := describeTwo (D:=witnessAt i a W d o τ t) b.points k.points
    (fun h x₀ y₀ => askLinked (v₀.hallOf.chosen h (v₀.held.pull h) y₀) (v₀.spot h x₀))
  exact ⟨_,_,_,middle b k (matrixOf b.points k.points z)⟩

theorem aligned (z : Amid E i e.room (component d id t).room (witnessAt i a W d o τ t)
    U π σ f g) : Parallel E a.room (Terrain.build U f g)
      (raw σ (eval (index o id t))) (raw π (raw τ (exit i W d o))) := by
  constructor
  · intro Y L m x h x₀
    exact Reaches.lower (v₀.hallOf.chosen h (v₀.held.pull h) (z.indices.right h x₀))
      (v₀.spot h (z.indices.left h x₀)) (Linked.reaches (z.indices.ok h x₀))
  · intro Y L m x h x₀
    exact Linked.back (v₀.hallOf.chosen h (v₀.held.pull h) (z.indices.right h x₀))
      (v₀.spot h (z.indices.left h x₀)) (z.indices.ok h x₀)

end Visit
end Survey
end Place

end IIR.Mahlo

end

section
/-! 按第二个坐标索取旧场上已登记的覆盖。命中转而给出一项
    真正成对的后继位置，第一坐标恰好为已选后继。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}
variable {c : Cases X} {e : Field X} {τ : Row X} {t U : Obj X}

def liftCases (c : Cases X) (σ : Row X) : Cases X :=
  ⟨c.ix,fun q k w => c.hits q k (σ q w)⟩

theorem Amid.pull {R : CheckAt X}
    (p : Amid E i M N R U π σ f g) (h : Arrow L E m) :
    Amid L i (M.to m) (N.to m) (fun K n => R K (m ∘ n)) (U ∘ m) (π ∘ m) (σ ∘ m)
      (f ∘ m) (g ∘ m) :=
  ⟨p.lsite.pull h,p.rsite.pull h,
   ⟨p.indices.shape.wk h,fun j => p.indices.left (h.comp j),
    fun j => p.indices.right (h.comp j),fun j => p.indices.ok (h.comp j),
    fun j => p.indices.lift (h.comp j)⟩,
   ⟨p.step.formed.pull h,fun j => p.step.read (h.comp j)⟩,
   ⟨p.endAt.formed.pull h,fun j => p.endAt.read (h.comp j)⟩⟩

namespace Visit
variable {k : Obj X}
variable (v₀ : Visit E i a W d o r s c e τ t)
variable (z₀ : Amid E i e.room (component d id t).room (witnessAt i a W d o τ t)
    U π σ f g)
include v₀ z₀

theorem register :
    Registry E i (Terrain.build U f g) (liftCases (component d id t).cases σ) := by
  let b := (v₀.hallOf.view (.refl _) v₀.held).obeys.dst.quoted
  exact ⟨b.bearing,fun h u v => b.prices h u (z₀.indices.right h v)⟩

theorem response (j₀ : TermAt E k (component d id t).cases.ix)
    (u₀ : Here E (Terrain.build U f g) u) (x₀ : Here E e.room x)
    (l : Way E e.room (atW π u) x)
    (h : Present E i a (locate d o id t (atW σ u)) k (address i W d o id (atW τ x))) :
    ∃ v, Here E (Terrain.build U f g) v ∧
      Way E (Terrain.build U f g) u v ∧ EqAt E (atW π v) x e.room.pt ∧
      Has E (right (component d id t).cases.hits k) (atW σ v) := by
  let a₀ := v₀.spot (.refl _) x₀
  obtain ⟨φ,h₀,w,p⟩ := h
  let b₀ := h₀.projection.view.maps (.refl _) a₀.localPt
  let linked₀ := h₀.read (p:=locate d o id t (atW σ u)) a₀
  obtain ⟨v,v₁,r₁,s₁⟩ := z₀.indices.lift (.refl _) x₀ b₀ linked₀
  let c₀ := h₀.projection.src.quoted
  let b₁ := z₀.indices.right (.refl _) v₁
  exact ⟨v,v₁,(z₀.step.read (.refl _) u₀ v₁).mpr
    ⟨stepTo z₀.lsite (z₀.indices.left (.refl _) u₀) x₀ (z₀.indices.left (.refl _) v₁) l r₁,
     stepTo z₀.rsite (z₀.indices.right (.refl _) u₀) b₀ b₁ w s₁⟩,r₁,
    p.byEq (z₀.rsite.sameAt (c₀.fits j₀) b₀ b₁ s₁.rev)⟩

theorem rejected (j₀ : TermAt E k (component d id t).cases.ix)
    (u₀ : Here E (Terrain.build U f g) u)
    (d₀ : Has E (no (Terrain.build U f g) (right (liftCases (component d id t).cases σ).hits k)) u)
    (x₀ : Here E e.room x)
    (l : Way E e.room (atW π u) x)
    (h : Present E i a (locate d o id t (atW σ u)) k (address i W d o id (atW τ x))) :
    Halt E e.room x := by
  obtain ⟨v,v₁,b,q,p⟩ := v₀.response z₀ j₀ u₀ x₀ l h
  let t₀ := z₀.site.refute ((v₀.register z₀).fits j₀) u₀ d₀ v₁ b p
  let h₀ := (z₀.endAt.read (.refl _) v₁).mp t₀
  exact h₀.byEq (z₀.lsite.sameAt z₀.lsite.stops (z₀.indices.left (.refl _) v₁) x₀ q)

end Visit
end Survey
end Place

end IIR.Mahlo

end
