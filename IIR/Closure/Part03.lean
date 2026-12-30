import IIR.Closure.Part02

set_option autoImplicit false

section
/-! 两阶段装配。先将三类指定覆盖写成确定的候选项。
    以后只要在该批阶段上确有 Running，就能实例化这张事先登记的共同场。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

variable {p : Family X} {b : Field (X × Term)} {h l : Obj X}

def Preserved (E : Base X) (i : Nat) (a : Field X) (T : Obj X) (b : Field (X × Term))
    (p : Family X) (W D : Obj X) (d : Field X) (V I : Obj X) (d₀ : Field (X × Term))
    (o : Family X) (s : Twin X) :=
  ∀ {A : Obj X} {R : Rate X} {q : Obj X}, Running E i d A I R V d₀ o s q →
    ∃ r k c J w, Schedule E i d A I R V d₀ o s q r k c J w ∧
      ∀ {f}, Link E i a (endOf i V d₀ r k c) f →
        Stored E i a T b p W D (endOf i V d₀ r k c) f

theorem assembled {J : Obj X}
    (v : Running E i d A I R V d₀ o s q)
    (u : Route E i d V d₀ o r₀ s₀)
    (j : Challenges E i d V I d₀ o s J)
    (p₀ : Bank E i (hall i V d₀ r₀ s₀) c₃)
    (p₁ : Focused E i d V d₀ o r₀ s₀ c₃)
    (b₀ : Enclosed E i a T b p W D (hall i V d₀ r₀ s₀)
      (receivedCases i d V d₀ o) (cases I J) c₃) :
    ∃ r k c J w, Schedule E i d A I R V d₀ o s q r k c J w ∧
      ∀ {f}, Link E i a (endOf i V d₀ r k c) f →
        Stored E i a T b p W D (endOf i V d₀ r k c) f := by
  let t := u.useHall v.toOffice
  obtain ⟨c,k,r,z,h₀,m⟩ := b₀ t.oldDense (v.dense t j) p₀.solve
  let m₀ : MapTo E (hall i V d₀ r₀ s₀) (hall i V d₀ r₀ s₀) unitRow :=
    fun _ x => x
  have u₀ : Projection E i d (endOf i V d₀ r₀ s₀ c) (exit i V d₀ o) :=
    ⟨v.home.toInOrder,k.toInOrder,t.exitView,Carry.seq t.repeats r m₀⟩
  obtain ⟨w,w₀,h'⟩ := v.initial
  exact ⟨_,_,_,_,_,⟨v,t,k,⟨u₀,t.enroll w₀ h',t.returns w₀ h'⟩,j,z,Focused.refine p₁ h₀⟩,m⟩

theorem Circuit.askJobs (c : Circuit E i d V d₀ o) (h : Form E I i)
    (y : TermAt (h.wk c.small.drop).bind s (again V)) :
    ∃ J, Challenges E i d V I d₀ o s J := by
  apply describeTwo h c.pairing.total
  intro Y L m j x e j₀ x₀
  let v := c.small.wk e
  let k := e.comp v.drop
  let b := along k c.small v.var
  let d' := along b (h.wk c.small.drop) (j₀.pull v.drop)
  let t := c.over.pull (along k c.small (y.pull d'))
  exact Say.reply v (askSeen t (c.seats k (x₀.pull v.drop)).given) (Nat.le_refl _)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 开放调度表的保留。签名只看到候选阶段和逐项投影的类型，
    真正运行时才提供判断相等、首场和当次付款。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

variable {p : Family X} {b : Field (X × Term)}

def planned (i : Nat) (a : Field X) (T : Obj X) (b : Field (X × Term)) (p : Family X)
    (D : Obj X) (d : Field X) (I : Obj X) (d₀ : Field (X × Term)) (o : Family X) :
    Postcondition X :=
  fun L m W v =>
    Preserved L i (a.to m) (T ∘ m) (b.to (changed m)) (p ∘ changed m)
      W (answers (D ∘ m) v) (d.to m) (Trails.list i (I ∘ m)) (I ∘ m)
      (d₀.to (changed m)) (o ∘ changed m) (consTrail i (I ∘ m))

theorem Code.reserve (t : Port E i O T D f) (h : Display E i a T b p)
    (a₀ : InOrder E i a) (k : Form E I i)
    (c : Circuit E i d (Trails.list i I) d₀ o) :
    Code E i O (planned i a T b p D d I d₀ o) := by
  obtain ⟨r,s,v⟩ := c.route
  obtain ⟨J,j⟩ := c.askJobs k (consTrailAt k)
  obtain ⟨u,g⟩ := v.prepare
  let l := Code.enclose t h a₀ ⟨_,_,_,v.fields,rfl⟩ v.site v.old
    (recorded v.site k j.formed) g.registry
  refine l.deduce ?_
  intro Y L m W y e _ H A R q x
  obtain ⟨g₀,g₁⟩ := g.active e x.toOffice
  let t := j.formed.pull e
  have j₀ : Challenges L i (d.to m) (Trails.list i (I ∘ m)) (I ∘ m) (mapStage d₀ m)
      (relabel o m) (consTrail i (I ∘ m)) (J ∘ m) :=
    ⟨t,fun y => j.read (e.comp y)⟩
  exact assembled x (v.pull e) j₀ g₀ g₁ (H (.refl _))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐前缀的真实回投用一项小 Π 存放，是否有效可在原小层检查。
    反读只索取本次运行中已经给出的回投。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

variable {p : Family X} {b : Field (X × Term)}

def layouts (V : Obj X) (d : Field X) (c : Field (X × Term)) :=
  prod V (line c.room.pt (next d.room.pt))
def consulted (f : Obj X) : Family X := act (next f) Prod.snd

theorem layoutsForm (k : Form E V i) (s : Ground E i d) (t : Ground k.bind i d₀) :
    Form E (layouts V d d₀) i :=
  (makePi k ((funSpace t.site.points (s.site.points.wk k.drop)).level (Nat.max_self i))).level
    (Nat.max_self _)

theorem layoutHere (k : Form E V i) (s : Ground E i d) (t : Ground k.bind i d₀)
    (f₀ : TermAt E f (layouts V d d₀)) :
    TermAt k.bind (consulted f) (line d₀.room.pt (next d.room.pt)) :=
  let h := (funSpace t.site.points (s.site.points.wk k.drop)).level (Nat.max_self i)
  applyTerm (k.wk k.drop) (h.wk (k.drop.pair k)) (f₀.pull k.drop) k.var

theorem layoutAsk (k : Form E V i) (s : Ground E i d) (t : Ground k.bind i d₀)
    (f₀ : TermAt E f (layouts V d d₀)) :
    Say E i (Question.each V (canLink i (d.to Prod.fst) d₀ (consulted f))) :=
  Say.each k (inspectLink (s.toInOrder.pull k.drop) ⟨t.name,t.legends⟩
    (layoutHere k s t f₀)) (Nat.le_refl _)

theorem Code.filled (t : Port E i O T D f) (h : Display E i a T b p)
    (a₀ : InOrder E i a) (k : Form E I i) (s₁ : Ground E i d)
    (e₀ : Ground (Trails.listAt k).bind i d₀)
    (g₀ : TermAt E g (layouts (Trails.list i I) d d₀)) :
    Code E i O (planned i a T b p D d I d₀ (consulted g)) := by
  let l := Trails.listAt k
  let z := layoutAsk l s₁ e₀ g₀
  let P : Postcondition X := planned i a T b p D d I d₀ (consulted g)
  have u : Code E i O (fun L m W v =>
      Question.each (Trails.list i I) (canLink i (d.to Prod.fst) d₀ (consulted g)) L m →
        P L m W v) := by
    apply Code.onDemand (P := P) t.big z
    intro Y L m r ψ
    let w := l.wk r
    let c := Circuit.mk (s₁.pull r) w (e₀.pull (r.pair l)) (ψ w.drop w.var).2
    exact Code.reserve (t.pull r) (h.pull r) (a₀.pull r) (k.wk r) c
  refine u.deduce ?_
  intro Y L m W y r _ v A R q b₀
  have z₀ : Question.each (Trails.list i I) (canLink i (d.to Prod.fst) d₀ (consulted g)) L m :=
    fun _ _ _ _ j x => ⟨b₀.read.pull (along j b₀.small x),b₀.view j x⟩
  exact v (.refl _) z₀ b₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在已登记的一个场和一族前缀场上编译全部实际布局。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

variable {p : Family X} {b : Field (X × Term)}

theorem Code.layouts (t : Port E i O T D f) (h : Display E i a T b p)
    (a₀ : InOrder E i a) (k : Form E I i)
    (x₀ : TermAt E x T) (y₀ : TermAt E y (line (Trails.list i I) T)) :
    Code E i O (fun L m W v => ∀ {g},
      TermAt L g (Dates.layouts (Trails.list i (I ∘ m))
        (component b m (x ∘ m)) (b.to ((changed m) ∘ interpretation (y ∘ m)))) →
      Preserved L i (a.to m) (T ∘ m) (b.to (changed m)) (p ∘ changed m) W
        (answers (D ∘ m) v) (component b m (x ∘ m)) (Trails.list i (I ∘ m)) (I ∘ m)
        (b.to ((changed m) ∘ interpretation (y ∘ m))) (consulted g) (consTrail i (I ∘ m))) := by
  let d := h.atSite (.refl E) x₀
  let z := Trails.listAt k
  let e := h.atSite z.drop (use (z.wk z.drop) (h.form.wk z.drop) (y₀.pull z.drop) z.var)
  let u := layoutsForm z d e
  let r := u.drop
  exact Code.input t.big u
    (Code.filled (t.pull r) (h.pull r) (a₀.pull r) (k.wk r) (d.pull r)
      (e.pull (r.pair z)) u.var)

def Combines (E : Base X) (i : Nat) (a : Field X) (T : Obj X) (b : Field (X × Term))
    (p : Family X) (W B D : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x v y g : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    (h : Form L v i) → Internal L i (W ∘ m) (B ∘ m) v →
    TermAt L y (line (Trails.list i v) (T ∘ m)) →
    Hull.Each (Trails.listAt h) (T ∘ m) (W ∘ m) (D ∘ m) y →
    TermAt L g (layouts (Trails.list i v)
      (component b m x) (b.to ((changed m) ∘ interpretation y))) →
    Preserved L i (a.to m) (T ∘ m) (b.to (changed m)) (p ∘ changed m) (W ∘ m) (D ∘ m)
      (component b m x) (Trails.list i v) v (b.to ((changed m) ∘ interpretation y))
      (consulted g) (consTrail i v)

theorem Code.combines (k : Port E i O (hold (U i)) B u)
    (t : Port E i O T D f) (h : Display E i a T b p)
    (a₀ : InOrder E i a) :
    Code E i O (fun L m W v =>
      Combines L i (a.to m) (T ∘ m) (b.to (changed m)) (p ∘ changed m) W
        (answers (B ∘ m) v) (answers (D ∘ m) v)) := by
  let x := t.target
  let y := k.target.wk x.drop
  have j : Form y.bind Prod.snd i := y.var
  let r := x.drop.comp y.drop
  let z := Hull.famTy (x.wk r) (Trails.listAt j)
  let l := r.comp z.drop
  let c := Code.layouts (t.pull l) (h.pull l) (a₀.pull l) (j.wk z.drop)
    (x.var.pull (y.drop.comp z.drop)) z.var
  let o := Code.prev t (Code.prev (k.pull x.drop)
    (Code.many (t.pull r) (Trails.listAt j) c))
  refine o.deduce ?_
  intro Y L m W v _ _ g₀ Z K n q q₀ w w₀ r x₀ v₀ v₁ v₂ v₃ v₄ v₅
  exact g₀ r x₀ v₀ v₁ v₂ (Trails.listAt v₁) v₃ v₄ v₅

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 四类同时生成中追加任意前缀布局。额外规则可不动已编成的各项，直接以同一对象签名并入。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

variable {F : Obj X}

structure Clock (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W B A C D F : Obj X) (R : Rate X) : Prop
    extends RegisterList E i a T d l W B A C D F R where
  joint : Combines E i a T d l W B D

theorem Clock.pull (h : Clock E i a T d₀ o W B A C D F R) (r : Arrow L E m) :
    Clock L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
      (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (D ∘ m) (F ∘ m) (rateAt R m) :=
  ⟨h.toRegisterList.pull r,fun u => h.joint (r.comp u)⟩

theorem Slots.clock (p : Slots E i O F T B A C D) (k : Display E i a T d₀ o)
    (s₀ : Ground E i a) (r : Team E i a (Name i F) (Name i F) R) :
    Code E i O (fun L m W y =>
      Clock L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W (answers (B ∘ m) y) (answers (A ∘ m) y) (answers (C ∘ m) y) (answers (D ∘ m) y)
        (F ∘ m) (rateAt R m)) := by
  obtain ⟨_,a₀⟩ := p.branch
  obtain ⟨_,l⟩ := p.whenAt
  let g := Code.combines a₀ l k s₀.toInOrder
  exact (Code.both p.output (p.roster k s₀ r) g).deduce fun _ _ h =>
    ⟨(h (.refl _)).1,(h (.refl _)).2⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 将实际年龄与实际回投同时装入小状态。沿原判断相等替换年龄时，
    以后取用回投不要求两个目的地按元语言定义相等。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Copy

theorem seq (s : Copy E i a b c f g) (t : Copy E i a c d g w) :
    Copy E i a b d f w :=
  ⟨⟨s.promote.down.compose t.promote.down,t.promote.start.compose s.promote.start,
    s.promote.back⟩,s.points.thenEq t.points,
    fun r x₀ => (s.same r (t.promote.down.view.maps r x₀)).thenEq (t.same r x₀)⟩

theorem relink (t : Enlarges E i b c unitRow unitRow)
    (e : Same E b.room.pt c.room.pt i) (u : Link E i a b f) :
    Link E i a c f := by
  let b := t.down.src.site
  let c := t.down.dst.site
  let h := univ E i
  let v := (Grove.reflChange (.refl E)).more h b.points c.points e
  exact ⟨u.term.conv (v.atType (funSpace h.var (u.obeys.src.site.points.wk h.drop))),
    u.obeys.compose t.down⟩

end Copy

theorem Display.changeAge (h : Display E i a T b₀ l₀)
    {x y : Obj Y} (r : Arrow L E m) (k : TermAt L x (T ∘ m))
    (t : TermAt L y (T ∘ m)) (e : EqAt L x y (T ∘ m)) :
    Enlarges L i (component b₀ m x) (component b₀ m y) unitRow unitRow ∧
    Same L (component b₀ m x).room.pt (component b₀ m y).room.pt i :=
  let u := (Grove.reflChange r).more h.form k t e
  ⟨replacer h.read.toInOrder u,u.atType h.read.site.points⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 在一次后继实问时，只保留先前已登记的场，另允许任意实际有效的回投。
    二者和实投影的资格共同组成一个小参数。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

structure Directory (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b : Field (X × Term)) (W D V : Obj X) (h p : Family X) : Prop where
  form : Form E V i
  dataType : Form E T (i+1)
  current : TermAt form.bind h (next T)
  filed : Hull.Has form.bind (next T) (next W) (next D) h
  link : Link form.bind i (a.to Prod.fst) (b.to fun z => (z.1,h z)) p
  embed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component b m x) f →
    ∃ z, TermAt L z (V ∘ m) ∧
      ∀ {Z : Type} {K : Base Z} {n : Z → Y} {y : Obj Z}, Arrow K L n →
        TermAt K y (V ∘ m ∘ n) → EqAt K (z ∘ n) y (V ∘ m ∘ n) →
        Copy K i (a.to (m ∘ n)) ((component b m x).to n)
          (component b (m ∘ n) (index h (m ∘ n) y)) (f ∘ n) (index p (m ∘ n) y)

structure OpenDesk (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b : Field (X × Term)) (W D : Obj X)
    (L : Base Y) (m : Y → X) (h p : Obj Y) : Prop where
  path : Arrow L E m
  dataType : Form E T (i+1)
  current : TermAt L h (T ∘ m)
  filed : Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) h
  link : Link L i (a.to m) (component b m h) p
  code : Parcel.Code E i L m
  enter : ∀ {Z : Type} {K : Base Z} {n : Z → X} {x f : Obj Z},
    Arrow K E n → TermAt K x (T ∘ n) → Hull.Has K (T ∘ n) (W ∘ n) (D ∘ n) x →
    Link K i (a.to n) (component b n x) f →
    ∃ ξ, Arrow K L ξ ∧ m ∘ ξ = n ∧
      Copy K i (a.to n) (component b n x) (component b (m ∘ ξ) (h ∘ ξ)) f (p ∘ ξ)

theorem directoryOf {x y : Obj Y} (t : OpenDesk E i a T b₀ W D L m x y) :
    ∃ V h p, Directory E i a T b₀ W D V h p := by
  obtain ⟨V,z,η,j⟩ := t.code
  have e : m ∘ η = Prod.fst := funext j.tail
  have c : TermAt j.head.bind (x ∘ η) (next T) := by
    have c₀ : TermAt j.head.bind (x ∘ η) (T ∘ (m ∘ η)) := t.current.pull j.inspect
    rw [e] at c₀
    exact c₀
  have u := t.link.pull j.inspect
  have a₀ : (a.to m).to η = a.to Prod.fst := congrArg a.to e
  have b : (component b₀ m x).to η = b₀.to fun w => (w.1,x (η w)) :=
    congrArg b₀.to (congrArg (fun k z => (k z,x (η z))) e)
  rw [a₀,b] at u
  obtain ⟨w,h₀,q⟩ := t.filed
  have r₀ : Hull.Has j.head.bind (T ∘ (m ∘ η)) (W ∘ m ∘ η) (D ∘ m ∘ η) (x ∘ η) :=
    ⟨_,h₀.pull j.inspect,q.pull j.inspect⟩
  rw [e] at r₀
  refine ⟨_,_,_,j.head,t.dataType,c,r₀,u,?_⟩
  intro Z K n y' k r y₀ g l
  obtain ⟨σ,s,rfl,h⟩ := t.enter r y₀ g l
  refine ⟨_,j.join.pull s,?_⟩
  intro Y' L' n' l' p l₀ e₀
  let δ := j.taken (s.comp p) l₀ e₀
  let u₀ := t.link.obeys.dst
  let l := fun v => η (m ((σ ∘ n') v),l' v)
  have f : m ∘ l = m ∘ σ ∘ n' := funext fun z => j.tail _
  have g : (component b₀ m x).to l =
      component b₀ (m ∘ σ ∘ n') (index (x ∘ η) (m ∘ σ ∘ n') l') :=
    congrArg b₀.to (congrArg (fun k z => (k z,x (l z))) f)
  change Copy _ _ _ _ (component b₀ (m ∘ σ ∘ n') (index (x ∘ η) (m ∘ σ ∘ n') l')) _ _
  rw [←g]
  exact (h.pull p).seq
    ⟨replacer u₀ δ,δ.atType u₀.site.points,located u₀ δ t.link.obeys.src.site t.link.term⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 依赖和只在原层加入实际回投和它的有效证。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

open Parcel

theorem smallDesk (h : Display E i d T b₀ l₀) (a₀ : InOrder E i a)
    (w : Form E W i) (d₀ : TermAt E D (line W T)) :
    ∃ (Y : Type) (L : Base Y) (m : Y → X) (x f : Obj Y),
      OpenDesk E i a T b₀ W D L m x f := by
  let x := use (w.wk w.drop) (h.form.wk w.drop) (d₀.pull w.drop) w.var
  let s := h.atSite w.drop x
  let j := (funSpace s.site.points (a₀.site.points.wk w.drop)).level (Nat.max_self i)
  let r := w.drop.comp j.drop
  let u := s.pull j.drop
  obtain ⟨B,t⟩ := inspectLink (a₀.pull r) ⟨u.name,u.legends⟩ j.var
  have c := (t.read t.form.drop).mp ⟨_,t.form.var⟩
  let e := j.drop.comp t.form.drop
  have q := Parcel.Code.join w (Parcel.Code.join j (sealedAt t.form))
  refine ⟨_,t.form.bind,_,_,_,w.drop.comp e,h.form,x.pull e,
    ⟨_,w.var.pull e,(x.pull e).same⟩,c.2,q,?_⟩
  intro Z K n y f l y₀ k g
  obtain ⟨v,v₀,c₀⟩ := k
  let p := along l w v₀
  let z₀ := x.pull p
  obtain ⟨η,δ⟩ := h.changeAge l y₀ z₀ c₀.rev
  let fg := Copy.relink η δ g
  let j₀ := along p j fg.term
  obtain ⟨_,t₀⟩ := (t.read j₀).mpr ⟨s.pull p,fg⟩
  refine ⟨_,along j₀ t.form t₀,rfl,η,δ,?_⟩
  intro Y L m y l' g'
  exact ((fg.pull l').obeys.view.maps (.refl L) g').same

theorem directory (h : Display E i d T b₀ l₀) (a₀ : InOrder E i a)
    (w : Form E W i) (d₀ : TermAt E D (line W T)) :
    ∃ V h p, Directory E i a T b₀ W D V h p := by
  obtain ⟨_,_,_,_,_,z⟩ := smallDesk h a₀ w d₀
  exact directoryOf z

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 沿原判断相等更换旧场的指向。以原答复的所有后续为依据，在每个位置用恒等开投影缴付同一名单，不要求对 Review 另加外延律。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

variable {R : Review X}

theorem OpenMap.identity (h : InOrder E i a) : OpenMap E i a.room a.room unitRow :=
  ⟨(Projection.unit h).view,fun _ _ k => k,fun _ _ u z => ⟨_,u,z,u.same⟩⟩

theorem Refund.change (r : Refund E i a A R) (s : Form E A (i+1))
    (u : Projection E i a d π) (v : Projection E i a d σ)
    (p₀ : EqualMap E a.room d.room π σ) (k : Ready E i A p)
    (h : bought i d R π p E id) : bought i d R σ p E id := by
  intro Y L m b g t h₀ l
  let w := (v.pull t).compose l.obeys
  let z := (u.pull t).compose l.obeys
  let j := k.pull t
  refine r t h₀ w j ?_
  intro Z K n x j₀ x₀ k₀
  let s₀ := t.comp j₀
  let m₀ := h₀.pull j₀
  let f₀ := l.pull j₀
  let z₀ := z.pull j₀
  let t₀ := w.pull j₀
  have e : EqualMap K (a.room.to (m ∘ n)) (b.room.to n)
      (raw (eval g) (π ∘ m) ∘ n) (raw (eval g) (σ ∘ m) ∘ n) :=
    fun j y => p₀ (s₀.comp j) (f₀.obeys.view.maps j y)
  let b₀ := eqPass t₀.src.site z₀.view.maps t₀.view.maps e
  let p₁ := j.pull j₀
  exact k₀ (.refl K) x₀ (m₀.site.stay (.refl _) x₀)
    ⟨_,_,_,_,_,m₀,OpenMap.identity m₀.toInOrder,x₀,x₀.same,z₀,b₀,p₁,
      Includes.stay (s.wk s₀) p₁,h s₀ m₀ f₀⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 在任意已登记的旧场变更实际解码后保留同一应答。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

open Grove
variable {R : Review X}

theorem Copy.incoming (k : Copy E i a c b g f)
    (p : Extend E i b d u v) : Extend E i c d u v := by
  let r := p.link.obeys.dst.site.points
  let s := k.promote.down.src.site.points
  let t := k.promote.down.dst.site.points
  let h := univ E i
  let w := (reflChange (.refl E)).more h t s k.points.rev
  let l := k.promote
  let x := l.down.view
  let z := p.back
  let y := l.start
  have m₀ : MapTo E b.room c.room (raw (eval v) (eval u)) :=
    fun r a => z.down.view.maps r (z.start.maps r (y.maps r a))
  refine ⟨p.out.conv (w.atType (funSpace (r.wk h.drop) h.var)),
    p.enter.conv (w.atType (funSpace h.var (r.wk h.drop))),
    l.down.compose p.link.obeys,p.back.start.compose l.start,⟨?_,?_⟩⟩
  · exact fun r a => x.future r (m₀ r a) (y.maps r a) (z.back.forward r (y.maps r a))
  · exact fun r a => x.future r (y.maps r a) (m₀ r a) (z.back.backward r (y.maps r a))

theorem Act.rebase (k : Copy E i a c b g f)
    (z₀ : Act E i a b d A R f x u v p)
    (h : Link E i a b f) (j : Link E i a c g)
    (s : Form E A (i+1)) (r : Refund E i a A R) :
    Act E i a c d A R g x u v p := by
  let e₀ := k.incoming z₀.enlarge
  have t : EqualMap E a.room d.room (raw (eval u) (eval f)) (raw (eval u) (eval g)) :=
    fun l a => (k.same l (z₀.enlarge.link.obeys.view.maps l a)).rev
  exact ⟨e₀,fun l a => (z₀.aligned l a).thenEq (t l a),z₀.menu,
    r.change s (h.obeys.compose z₀.enlarge.link.obeys)
      (j.obeys.compose e₀.link.obeys) t z₀.menu z₀.answer⟩

end Survey
end Place

end IIR.Mahlo

end
