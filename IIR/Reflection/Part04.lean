import IIR.Reflection.Part03

set_option autoImplicit false

section
/-! 前置一个与给定字段等层的新字段，后缀可依赖这个字段。
    完整代换的判断等价由两次前置的比较与投影计算取得。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Parcel
open Grove

def packed (i : Nat) (A : Obj X) (D : Family X) := sumOf i A (abs D)
def glue (i : Nat) (A : Obj X) (D : Family X) (s : Y → X × Term) (z : Obj Y) : Obj Y :=
  link i (A ∘ Prod.fst ∘ s) (relabel D (Prod.fst ∘ s)) (Prod.snd ∘ s) z

variable {D : Family X} {s : Y → X × Term} {z : Obj Y} {d : (X × Term) × Term → Y}

theorem pairing (h : Form E A i) (a : Form h.bind D i) :
    Pairing E i (packed i A D) A D := by
  let t := (sumForm h (chooseType h a)).level (Nat.max_self _)
  exact ⟨t,h,a,t.same⟩

theorem thin {W : Type} {J : Base W} {o : X → W} {u v : Y → X}
    (t : Change L E u v) (a : Arrow E J o) : Change L J (o ∘ u) (o ∘ v) :=
  ⟨a.comp t.fst,a.comp t.snd,fun h => a.link (t.same h)⟩

variable (h : Form E A i) (r : Arrow L h.bind s) (t : Form h.bind D i)
    (u₀ : TermAt L z (D ∘ s))
include h r t u₀

theorem pairingHere :
    TermAt L (glue i A D s z) (packed i A D ∘ Prod.fst ∘ s) :=
  ((pairing h t).pull (h.drop.comp r)).join (h.var.pull r) u₀

theorem compared {n : Y → X} {v : Obj Y} (c : Change L E (Prod.fst ∘ s) n)
    (b₀ : TermAt L v (packed i A D ∘ n))
    (e : EqAt L (glue i A D s z) v (packed i A D ∘ Prod.fst ∘ s)) :
    Change L t.bind (fun y => (s y,z y)) (fun y => unpacked i A D (n y,v y)) := by
  let p := pairing h t
  let g := c.more p.total (pairingHere h r t u₀) b₀ e
  let u := p.pull (h.drop.comp r)
  let w := h.var.pull r
  let f := (u.beta₁ w u₀)
  let j₁ := p.tail.drop.comp p.unpacking
  let m₀ := h.var.pull j₁
  let h₀ := h.wk p.total.drop
  let k := g.onValue h₀ m₀
  let l := c.more h w (m₀.pull g.snd) (f.rev.thenEq k)
  let y₀ := t.var.pull p.unpacking
  let j₂ := g.onValue (t.wk j₁) y₀
  let a₁ := c.fst
  let h₁ := m₀.pull g.fst
  let j₃ := (reflChange a₁).more h h₁ w f
  let j₄ := j₂.conv (j₃.atType t)
  exact l.more t u₀ (y₀.pull g.snd) ((u.beta₂ w u₀).rev.thenEq j₄)

omit r t u₀ in
theorem prepend (p : Block h.bind i L s D z d) :
    Block E i L (Prod.fst ∘ s) (packed i A D) (glue i A D s z) (d ∘ unpacked i A D) := by
  let u := pairing h p.head
  refine ⟨u.total,h.drop.comp p.back,pairingHere h p.back p.head p.join,
    p.inspect.comp u.unpacking,?_,?_⟩
  · intro q
    have w := congrArg Prod.fst (p.tail (unpacked i A D q))
    exact w
  · intro Z K l n w r c b e
    let a := compared h (p.back.comp r) p.head (p.join.pull r) c b e
    exact p.beta r (thin a p.head.drop) (p.head.var.pull a.snd)
      (a.onValue (p.head.wk p.head.drop) p.head.var)

end Parcel
end Place

end IIR.Mahlo

end

section
/-! 一个原小记录可通过额外的单位字段与上一层的记录一起打包。
    最终仍在原来语境比较实际参数。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Parcel
open Grove Place.Registry

variable {T : Obj X} {s : Y → X} {z : Obj Y} {d : X × Term → Y}

theorem Block.ascend (p : Block E i L s T z d) :
    Block E (i+1) L s (pad i (i+1) T) (up i (i+1) (T ∘ s) z)
      (fun q => d (q.1,down i (i+1) T q.1 q.2)) := by
  let t := (timesForm p.head (one E (i+1))).level (Nat.max_eq_right (Nat.le_succ i))
  let f := p.head.wk t.drop
  let l := project f (one t.bind (i+1)) t.var
  refine ⟨t,p.back,Place.Registry.plus (p.head.wk p.back) p.join,p.take t.drop l,
    fun q => p.tail (q.1,down i (i+1) T q.1 q.2),?_⟩
  intro Z K a n w r c b e
  let q := Place.Registry.plus (j:=i+1) (p.head.wk (p.back.comp r)) (p.join.pull r)
  let g := c.more t q b e
  have e₀ := g.onValue f l
  have e₁ := retract (j:=i+1) (p.head.wk (p.back.comp r)) (p.join.pull r)
  exact p.beta r c (l.pull g.snd) (e₁.rev.thenEq e₀)

/-- 记录的实际类型可稍后再定。字段依赖关系和解码落到的语境先固定。 -/
def Code (E : Base X) (i : Nat) (L : Base Y) (s : Y → X) :=
  ∃ T z d, Block E i L s T z d

theorem sealedAt (h : Form E A i) : Code E i h.bind Prod.fst :=
  ⟨_,_,_,final h⟩
theorem Code.join (h : Form E A i) {o : Y → X × Term}
    (p : Code h.bind i L o) : Code E i L (Prod.fst ∘ o) := by
  obtain ⟨_,_,_,k⟩ := p
  exact ⟨_,_,_,prepend h k⟩
theorem Code.ascend (p : Code E i L s) : Code E (i+1) L s := by
  obtain ⟨_,_,_,k⟩ := p
  exact ⟨_,_,_,k.ascend⟩
end Parcel
end Place

end IIR.Mahlo

end

section
/-! 后继的原始坐标按三个域字段、两项覆盖字段和投影函数展开。
    判断任意代入后的投影是否合法，只需在本层给出一项检验。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Parcel
variable {a d : Field X}

structure Template (E : Base X) (i : Nat) (d : Field X) : Prop where
  shape : MarkedRoom E i d.room
  specs : MarkedCases E i d.room d.cases

theorem Template.pull (q : Template E i d) (r : Arrow L E m) :
    Template L i (d.to m) := ⟨q.shape.pull r,q.specs.pull r⟩

theorem Template.chart (q : Template E i d) : Chart E i d.room := by
  obtain ⟨_,_,_,h,p⟩ := q.shape
  exact p.symm ▸ h.unpack

theorem Template.registry (q : Template E i d) (s : Site E i d.room) :
    Registry E i d.room d.cases := by
  obtain ⟨_,_,h,k,e⟩ := q.specs
  exact e.symm ▸ recorded s h k

def canLink (i : Nat) (a d : Field X) (f : Obj X) : Question X :=
  fun L m => Ground L i (d.to m) ∧ Link L i (a.to m) (d.to m) (f ∘ m)

theorem inspectLink (s : InOrder E i a) (q : Template E i d)
    (t : TermAt E f (line d.room.pt a.room.pt)) : Say E i (canLink i a d f) := by
  let P : Question X := fun L m => Survey.Founded L (d.room.to m) (d.cases.to m)
  have h : Say E i (Question.join (Chart.valid i d.room) P) := by
    apply Say.together q.chart.askValid (.refl)
    intro Y L m r e
    exact askCover e ((q.pull r).registry e)
  let U : Question X := fun L m => Ground L i (d.to m)
  have u : Say E i U := by
    refine h.congr ?_
    intro Y L m r
    let d := q.pull r
    exact ⟨fun g => ⟨⟨g.1,d.registry g.1,g.2⟩,d.shape,d.specs⟩,
      fun g => ⟨g.site,g.dense⟩⟩

  let V : Question X := Projection.valid i a d (eval f)
  have e : Say E i (Question.join U V) := by
    apply Say.together u (.refl)
    intro Y L m r v
    exact Projection.ask (s.pull r) v.toInOrder (byLine (s.site.pull r) v.site (t.pull r))
  refine e.congr ?_
  intro Y L m r
  exact ⟨fun b => ⟨b.1,⟨t.pull r,b.2⟩⟩,fun b => ⟨b.1,b.2.obeys⟩⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 把所有可能的后续实际坐标放在同一个合法性检验之前。
    密集性和投影的证据不用于这个原始列表的形成。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Parcel

def Heading (E : Base X) (i : Nat) (L : Base Y) (m : Y → X) :=
  ∀ {Z : Type} {K : Base Z} {n : Z → Y}, Code L i K n → Code E i K (m ∘ n)

structure Panels (E : Base X) (i : Nat) (L : Base Y) (m : Y → X) (d : Field Y) : Prop where
  shape : Template L i d
  path : Arrow L E m
  code : Heading E (i+1) L m
  exactAt : ∀ {Z : Type} {K : Base Z} {n : Z → X} {b : Field Z},
    Arrow K E n → Template K i b →
    ∃ z, Arrow K L z ∧ m ∘ z = n ∧ d.to z = b

theorem panels (E : Base X) (i : Nat) :
    ∃ (Y : Type) (L : Base Y) (m : Y → X) (d : Field Y), Panels E i L m d := by
  let t₁ := univ E i
  let t₂ := Terrain.routed t₁.var
  let t₃ := famTy (t₁.var.pull t₂.drop)
  let h : Terrain.Fields t₃.bind i (Prod.snd ∘ Prod.fst ∘ Prod.fst)
      (Prod.snd ∘ Prod.fst) Prod.snd :=
    ⟨t₁.var.pull (t₂.drop.comp t₃.drop),t₂.var.pull t₃.drop,t₃.var⟩
  let t₄ := univ t₃.bind i
  let t₅ := (funSpace t₄.var (famTy (h.domain.wk t₄.drop))).level (Nat.max_eq_right (Nat.le_succ _))

  let g := h.pull (t₄.drop.comp t₅.drop)
  let M : Room (((((X × Term) × Term) × Term) × Term) × Term) :=
    Terrain.build (fun q => q.1.1.1.1.2) (fun q => q.1.1.1.2) (fun q => q.1.1.2)
  let C := cases (fun q : (((((X × Term) × Term) × Term) × Term) × Term) => q.1.2) Prod.snd
  let m := t₁.drop.comp (t₂.drop.comp (t₃.drop.comp (t₄.drop.comp t₅.drop)))
  refine ⟨_,t₅.bind,_,⟨M,C⟩,⟨⟨⟨_,_,_,g,rfl⟩,⟨_,_,t₄.var.pull t₅.drop,t₅.var,rfl⟩⟩,m,?_,?_⟩⟩
  · intro Z K n p
    exact Code.join t₁ (Code.join t₂ (Code.join t₃ (Code.join t₄ (Code.join t₅ p))))
  · intro Z K n b r v
    obtain ⟨N,c⟩ := b
    obtain ⟨A,f,y,u,e₀⟩ := v.shape
    dsimp only at e₀
    subst N
    obtain ⟨I,F,a₀,b₀,e₁⟩ := v.specs
    dsimp only at e₁
    subst c
    let q₁ := along r t₁ u.domain
    let q₂ := along q₁ t₂ u.steps
    let q₃ := along q₂ t₃ u.stops
    let q₄ := along q₃ t₄ a₀
    exact ⟨_,along q₄ t₅ b₀,rfl,rfl⟩
end Survey
end Place

end IIR.Mahlo

end

section
/-! 一次合规检查以后得到一个真实可访问的后继小场及其投影。
    反向可将任意实际有资格的输入代入，不要求为同一输入的所有证据作选择。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Parcel
variable {a : Field X} {d : Field Y}

structure Permit (E : Base X) (i : Nat) (a : Field X)
    (L : Base Y) (m : Y → X) (d : Field Y) (v : Obj Y) : Prop where
  parent : InOrder E i a
  path : Arrow L E m
  here : Ground L i d
  projects : Link L i (a.to m) d v
  code : Code E (i+1) L m
  present : ∀ {Z : Type} {K : Base Z} {n : Z → X} {b : Field Z} {g : Obj Z},
    Arrow K E n → Ground K i b → Link K i (a.to n) b g →
    ∃ z, Arrow K L z ∧ m ∘ z = n ∧ d.to z = b ∧ v ∘ z = g

theorem fromPanels (s : InOrder E i a) (p : Panels E i L m d) :
    ∃ (Z : Type) (J : Base Z) (l : Z → X) (e : Field Z) (g : Obj Z),
      Permit E i a J l e g := by
  let t := (funSpace p.shape.chart.points (s.site.points.wk p.path)).level (Nat.max_self i)
  let r := p.path.comp t.drop
  obtain ⟨B,u⟩ := inspectLink (s.pull r) (p.shape.pull t.drop) t.var
  have c := (u.read u.form.drop).mp ⟨_,u.form.var⟩
  let e := t.drop.comp u.form.drop
  have q := Code.join t (sealedAt u.form)
  refine ⟨_,u.form.bind,_,d.to (Prod.fst ∘ Prod.fst),Prod.snd ∘ Prod.fst,
    ⟨s,p.path.comp e,c.1,c.2,p.code q.ascend,?_⟩⟩

  intro Z K n b g j v l
  obtain ⟨z,h,rfl,rfl⟩ := p.exactAt j (b:=b) ⟨v.name,v.legends⟩
  let w := along h t l.term
  obtain ⟨_,y₀⟩ := (u.read w).mpr ⟨v,l⟩
  exact ⟨_,along w u.form y₀,rfl,rfl,rfl⟩

theorem permit (s : InOrder E i a) :
    ∃ (Z : Type) (J : Base Z) (l : Z → X) (e : Field Z) (g : Obj Z),
      Permit E i a J l e g := by
  obtain ⟨_,_,_,_,p⟩ := panels E i
  exact fromPanels s p

end Survey
end Place

end IIR.Mahlo

end

section
/-! 实项同一判断的两次代入给出的覆盖和小位皆可双向使用。
    真正沿路径使用的投影是原位置上的恒等行。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Grove
variable {a : Field X} {d : Field Y} {m' : Y → X}

def unitRow : Row X := fun _ x => x

theorem through {s t : Y → X} {o : Z → Y} (h : Change L E s t) (p : Arrow K L o) :
    Change K E (s ∘ o) (t ∘ o) :=
  ⟨h.fst.comp p,h.snd.comp p,fun k => h.same (p.pt k)⟩

variable (s : InOrder E i a) (h : Change L E m m')
include h s

theorem anchors : MapTo L (a.room.to m') (a.room.to m) unitRow :=
  fun e z => TermAt.conv z ((h.atType s.site.points).pull e)

theorem atFirst {x : Obj Y} (p : Here L (a.room.to m) x) :
    Change L s.site.points.bind (fun y => (m y,x y)) (fun y => (m' y,x y)) :=
  h.more s.site.points p (p.conv (h.atType s.site.points)) p.same

theorem reword {x y : Obj Y} (p : Here L (a.room.to m) x) (q : Here L (a.room.to m) y) :
    Same L (cell (a.room.rel ∘ m) x y) (cell (a.room.rel ∘ m') x y) i := by
  let t := s.site.points
  let v := t.wk t.drop
  let l := (atFirst s h p).more v q (q.conv (h.atType t)) q.same
  exact l.atType (s.site.passage (t.drop.comp v.drop) (t.var.pull v.drop) v.var)

theorem stopAt {x : Obj Y} (p : Here L (a.room.to m) x) :
    Same L (atW (a.room.stop ∘ m) x) (atW (a.room.stop ∘ m') x) i :=
  (atFirst s h p).atType (s.site.bottom s.site.points.drop s.site.points.var)

theorem markedAt {x k : Obj Y} (p : Here L (a.room.to m) x)
    (q : TermAt L k (a.cases.ix ∘ m')) :
    Same L (cell (a.cases.hits ∘ m) k x) (cell (a.cases.hits ∘ m') k x) i := by
  let t := s.quoted.bearing
  let v := s.site.points.wk t.drop
  let b := q.conv (h.atType t).rev
  let l := (h.more t b q b.same).more v p (p.conv (h.atType s.site.points)) p.same
  exact l.atType (s.quoted.prices (t.drop.comp v.drop) (t.var.pull v.drop) v.var)

theorem rephrased : Projection L i (a.to m') (a.to m) unitRow := by
  refine ⟨s.pull h.snd,s.pull h.fst,⟨s.site.pull h.snd,s.site.pull h.fst,
    anchors s h,?_,?_⟩,?_⟩
  · intro Z K n x y r u v b
    exact b.byEq (reword s (through h r) u v)
  · intro Z K n x r u b
    exact b.byEq (stopAt s (through h r) u).rev
  · intro Z K n k r u
    refine ⟨k,u.conv ((h.atType s.quoted.bearing).pull r).rev,?_⟩
    intro T D o v t v₀ k₀
    exact k₀.byEq (markedAt s (through h (r.comp t)) v₀ (u.pull t))

theorem switched : View L i i (a.room.to m) (a.room.to m') unitRow := by
  refine ⟨s.site.pull h.fst,s.site.pull h.snd,?_,?_,?_⟩
  · intro Z K n x r p
    exact p.conv ((h.atType s.site.points).pull r).rev
  · intro Z K n x y r u v b
    let c := ((h.atType s.site.points).pull r).rev
    exact b.byEq (reword s (through h r) (u.conv c) (v.conv c)).rev
  · intro Z K n x r p b
    exact b.byEq (stopAt s (through h r) (p.conv ((h.atType s.site.points).pull r).rev))

end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一坐标的比较允许保守扩张的目的地换成实际收到的代码。
    对固定原点的投影也保留逐点的真实判断等价。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Grove
variable {a : Field X} {d : Field Y} {m' : Y → X}

variable (s : InOrder E i a) (h : Change L E m m')
include h s

theorem renamed : Projection L i (a.to m) (a.to m') unitRow := by
  refine ⟨s.pull h.fst,s.pull h.snd,switched s h,?_⟩
  intro Z K n k r u
  let t := u.conv ((h.atType s.quoted.bearing).pull r)
  refine ⟨k,t,?_⟩
  intro T D o v l v₀ k₀
  let z := r.comp l
  let v₁ := v₀.conv ((h.atType s.site.points).pull z).rev
  exact k₀.byEq (markedAt s (through h z) v₁ (t.pull l)).rev

theorem replacer : Enlarges L i (a.to m) (a.to m') unitRow unitRow :=
  ⟨renamed s h,(rephrased s h).view,
    ⟨(s.site.pull h.fst).stay,(s.site.pull h.fst).stay⟩⟩

theorem located {F : Room X} (b : Site E i F)
    (r : TermAt E f (line a.room.pt F.pt)) :
    EqualMap L (F.to m) (a.room.to m') (eval (f ∘ m)) (eval (f ∘ m')) := by
  intro Z K n w e u
  let g := (h.atType s.site.points).pull e
  let v := u.conv g.rev
  let c := h.onValue (funSpace s.site.points b.points) r
  exact arrowEq (s.site.points.wk (h.fst.comp e)) (b.points.wk (h.fst.comp e))
    (c.pull e) v v.same

end Survey
end Place

end IIR.Mahlo

end

section
/-! 所有相对同一母场的实际后继都可以编码为同一个原上一层类型。
    逐字段比较保证读回后保守，仍可按原投影计算。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Parcel Grove

variable {a : Field X} {b c : Field Y} {o z : Obj Y} {T : Obj X}

structure Copy (E : Base X) (i : Nat) (a b c : Field X) (f g : Obj X) : Prop where
  promote : Enlarges E i b c unitRow unitRow
  points : Same E b.room.pt c.room.pt i
  same : EqualMap E a.room c.room (eval f) (eval g)

theorem Copy.pull {a b c : Field X} (u : Copy E i a b c f g) (r : Arrow L E m) :
    Copy L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) :=
  ⟨u.promote.pull r,u.points.pull r,EqualMap.pull u.same r⟩

def component (d : Field (X × Term)) (m : Y → X) (x : Obj Y) : Field Y :=
  d.to (fun y => (m y,x y))
def index (l : Obj (X × Term)) (m : Y → X) (x : Obj Y) : Obj Y :=
  l ∘ fun y => (m y,x y)
structure Display (E : Base X) (i : Nat) (a : Field X)
    (T : Obj X) (d : Field (X × Term)) (l : Obj (X × Term)) : Prop where
  form : Form E T (i+1)
  read : Ground form.bind i d
  over : Link form.bind i (a.to Prod.fst) d l
  embed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {o : Obj Y},
    Arrow L E m → Ground L i b → Link L i (a.to m) b o →
    ∃ x, TermAt L x (T ∘ m) ∧
      ∀ {Z : Type} {K : Base Z} {n : Z → Y} {y : Obj Z}, Arrow K L n →
        TermAt K y (T ∘ m ∘ n) → EqAt K (x ∘ n) y (T ∘ m ∘ n) →
        Copy K i (a.to (m ∘ n)) (b.to n) (component d (m ∘ n) y)
          (o ∘ n) (index l (m ∘ n) y)

theorem makeDisplay {η : X × Term → Y} (p : Permit E i a L m b o)
    (h : Block E (i+1) L m T z η) :
    Display E i a T (b.to η) (o ∘ η) := by
  have e : m ∘ η = Prod.fst := funext h.tail
  have k := p.projects.pull h.inspect
  have kk : (a.to m).to η = a.to Prod.fst := congrArg a.to e
  rw [kk] at k
  refine ⟨h.head,p.here.pull h.inspect,k,?_⟩
  intro Z K n c w r t u
  obtain ⟨s,v,rfl,rfl,rfl⟩ := p.present r t u
  refine ⟨_,h.join.pull v,?_⟩
  intro R J l y q y₀ e₀
  let g := h.taken (v.comp q) y₀ e₀
  exact ⟨replacer p.here.toInOrder g,g.atType p.here.site.points,located p.here.toInOrder g
    (p.parent.site.pull p.path) p.projects.term⟩

theorem display (s : InOrder E i a) :
    ∃ T d l, Display E i a T d l := by
  obtain ⟨_,_,_,_,_,p⟩ := permit s
  obtain ⟨_,_,_,h⟩ := p.code
  exact ⟨_,_,_,makeDisplay p h⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 对一个后继的副本，原答复不需要预付任何新菜单。
    即使继续作任意代入或更换后续投影，也可沿同一实际函数执行原答复。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Grove
variable {a b c d t : Field X}

theorem Copy.replace (u : Copy E i a b c f g) (h : Link E i c d z) : Link E i b d z := by
  let r := h.obeys.dst.site.points
  let s := h.obeys.src.site.points
  let v := u.promote.down.src.site.points
  let p := univ E i
  let w := (reflChange (.refl E)).more p s v u.points.rev
  exact ⟨h.term.conv (w.atType (funSpace (r.wk p.drop) p.var)),u.promote.down.compose h.obeys⟩

theorem Copy.inherits (u : Copy E i a b c f g) (h : Extend E i d b x y) :
    Extend E i d c x y := by
  let r := h.back.down.src.site.points
  let s := u.promote.down.src.site.points
  let t := u.promote.down.dst.site.points
  let p := univ E i
  let w := (reflChange (.refl E)).more p s t u.points
  let k := u.promote
  refine ⟨h.out.conv (w.atType (funSpace p.var (r.wk p.drop))),
    h.enter.conv (w.atType (funSpace (r.wk p.drop) p.var)),⟨?_,⟨?_,?_,?_,?_,?_⟩,?_⟩⟩
  · exact h.link.obeys.compose k.down
  · exact k.down.dst.site
  · exact h.link.obeys.src.site
  · exact fun j a => k.start.maps j (h.back.start.maps j a)
  · exact fun j a b v => k.start.future j (h.back.start.maps j a) (h.back.start.maps j b)
      (h.back.start.future j a b v)
  · exact fun j a v => h.back.start.finish j a (k.start.finish j (h.back.start.maps j a) v)
  · exact h.back.back

theorem Copy.replay {R : Review X} (u : Copy E i a b c f g)
    (q : bought i b R π x E id) : bought i c R π x E id := by
  intro Y L m d n r t p
  exact q r t ((u.pull r).replace p)

theorem Copy.align (u : Copy E i a b c f g)
    (z : EqualMap E a.room b.room (eval f) π) :
    EqualMap E a.room c.room (eval g) π := by
  intro Y L m v r h
  exact (u.same r h).rev.thenEq (z r (u.promote.down.view.maps r h))

end Survey
end Place

end IIR.Mahlo

end

section
/-! 一次应答除保守扩张外，附上当时的实际回复和对以后任意复问的处理。
    缩小到后继代码时，保留原菜单和原回复的精确旧位置。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {b d c e : Field Y} {a : Field X}
variable {y z f₀ g₀ t x₀ : Obj Y} {R : Review Y} {B : Obj Y}

structure Act (L : Base Y) (i : Nat) (b d c : Field Y) (B : Obj Y)
    (R : Review Y) (f₀ g₀ y z t : Obj Y) : Prop where
  enlarge : Extend L i d c y z
  aligned : EqualMap L b.room c.room (eval g₀) (Place.raw (eval y) (eval f₀))
  menu : Ready L i B t
  answer : bought i c R (Place.raw (eval y) (eval f₀)) t L id

theorem Act.pull (p : Act L i b d c B R f₀ g₀ y z t) (h : Arrow K L n) :
    Act K i (b.to n) (d.to n) (c.to n) (B ∘ n) (after R n) (f₀ ∘ n) (g₀ ∘ n)
      (y ∘ n) (z ∘ n) (t ∘ n) := by
  refine ⟨p.enlarge.pull h,EqualMap.pull p.aligned h,p.menu.pull h,?_⟩
  intro T D o e k u
  exact p.answer (h.comp u)

theorem Act.copy (p : Act L i b d c B R f₀ g₀ y z t)
    (q : Copy L i b c e g₀ x₀) : Act L i b d e B R f₀ x₀ y z t :=
  ⟨q.inherits p.enlarge,q.align p.aligned,p.menu,q.replay p.answer⟩

theorem response (s : Ground L i d) (h : Link L i b d f₀)
    (w : due i b B R L id) :
    ∃ c g y z t, Ground L i c ∧ Link L i b c g ∧ Act L i b d c B R f₀ g y z t := by
  obtain ⟨c,q,y,z,e,t,m,r⟩ := w (.refl _) s h
  let u := h.obeys.compose e.link.obeys
  exact ⟨c,_,y,z,t,q,u.asLink,⟨e,expandGraph u.src.site u.dst.site u.view.maps,m,r⟩⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 一枚任意后继作先前记录、一枚实际工作号作新请求。
    在这两枚自由变量上取得的应答，可以在任意代入中重复使用。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey

abbrev Rate (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Field Y → Row Y → Obj Y → Prop

def task (R : Rate X) (m : Y → X) (j : Obj Y) : Review Y :=
  fun K n => R K (m ∘ n) (j ∘ n)

def Team (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) → due i (a.to m) (A ∘ m) (task R m j) L id

abbrev Twin (X : Type) := Obj ((X × Term) × Term)
def onTwo (f : Twin X) (m : Y → X) (x j : Obj Y) : Obj Y :=
  fun y => f ((m y,x y),j y)

variable {a : Field X} {R : Rate X} {T I : Obj X}
  {d : Field (X × Term)} {l : Obj (X × Term)} {b : Field Y} {o : Obj Y}

def Serves (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (T : Obj X) (d : Field (X × Term)) (l : Obj (X × Term))
    (s u v t : Twin X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → TermAt L j (I ∘ m) →
    let y := onTwo s m x j
    ∀ {z : Obj Y}, TermAt L z (T ∘ m) → EqAt L y z (T ∘ m) →
    Act L i (a.to m) (component d m x) (component d m z) (A ∘ m) (task R m j)
      (index l m x) (index l m z) (onTwo u m x j) (onTwo v m x j) (onTwo t m x j)

theorem serve (p : Display E i a T d l) (h : Form E I i) (q : Team E i a A I R) :
    ∃ s u v t : Twin X, TermAt (h.wk p.form.drop).bind s (again T) ∧
      Serves E i a A I R T d l s u v t := by
  let j := h.wk p.form.drop
  let r := p.form.drop.comp j.drop
  obtain ⟨b,f,y,z,t,k,l',pay⟩ := response (p.read.pull j.drop) (p.over.pull j.drop) (q r j.var)
  obtain ⟨s,t₀,g⟩ := p.embed r k l'
  refine ⟨s,y,z,t,t₀,?_⟩
  intro Y L m x j₀ e x₀ j₁ _ v z₀ eq
  let w := along (along e p.form x₀) j j₁
  exact (pay.pull w).copy (g w z₀ eq)

end Survey
end Place

end IIR.Mahlo

end
