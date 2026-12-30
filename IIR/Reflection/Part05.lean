import IIR.Reflection.Part04

set_option autoImplicit false

section
/-! 一次对象语法内的小闭包同时登记所有应答后的场。
    只按前次实际场的地址和本次任务号推进，不以大场全体作分枝。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey

structure Office (E : Base X) (i : Nat) (a : Field X)
    (W : Obj X) (d : Field (X × Term)) (l : Obj (X × Term)) : Prop where
  home : Ground E i a
  small : Form E W i
  initial : ∃ w, TermAt E w W ∧ Copy E i a a (component d id w) (graph unitRow) (index l id w)
  read : Ground small.bind i d
  over : Link small.bind i (a.to Prod.fst) d l

def Prescribes (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (W : Obj X) (d : Field (X × Term)) (l : Obj (X × Term)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y}, Arrow L E m →
    TermAt L x (W ∘ m) → TermAt L j (I ∘ m) →
    ∃ y u v t, TermAt L y (W ∘ m) ∧
      Act L i (a.to m) (component d m x) (component d m y) (A ∘ m) (task R m j)
        (index l m x) (index l m y) u v t

variable {a : Field X} {R : Rate X} {W I : Obj X}
  {d : Field (X × Term)} {l : Obj (X × Term)}

theorem land (s : Ground E i a) (h : Form E I i) (q : Team E i a A I R) :
    ∃ W d l, Office E i a W d l ∧ Prescribes E i a A I R W d l := by
  obtain ⟨T,b,o,p⟩ := display s.toInOrder
  obtain ⟨w,w₀,o₀⟩ := p.embed (.refl _) s (.unit s.toInOrder)
  obtain ⟨t,u,v,y,z,e⟩ := serve p h q
  obtain ⟨W,D,c⟩ := Hull.simultaneous p.form
    (.both (.done w₀) (.prev p.form (.take (h.wk p.form.drop) (.done z))))
  let a₀ := along c.small.drop p.form
    (use (c.small.wk c.small.drop) (p.form.wk c.small.drop)
      (c.display.pull c.small.drop) c.small.var)
  let ν : X × Term → X × Term := fun x => (x.1,D x.1 ⬝ x.2)
  refine ⟨W,b.to ν,o ∘ ν,⟨s,c.small,?_,p.read.pull a₀,p.over.pull a₀⟩,?_⟩
  · obtain ⟨ξ,k,t₀⟩ := c.closed (.refl _) (.left .done)
    exact ⟨ξ,k,o₀ (.refl _) (use c.small p.form c.display k) t₀.rev⟩
  · intro Y L m x j r x₀ j₀
    obtain ⟨s₁,s₂,s₃⟩ := c.closed r (.right (.prev x₀ (.take j₀ .done)))
    have typed := fun {k} (g : TermAt L k (W ∘ m)) =>
      use (c.small.wk r) (p.form.wk r) (c.display.pull r) g
    exact ⟨s₁,_,_,_,s₂,e r (typed x₀) j₀ (typed s₂) s₃.rev⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 原演算内的一张小名单，包含每次真正重问后的全部名单。
    地址不必有统一长度界。下一次仍可按当前地址和新任务号取得实际后继地址。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a : Field X} {R : Rate X} {W I : Obj X}
  {d : Field (X × Term)} {l : Obj (X × Term)} {y : Twin X} {q : Obj X}

theorem Office.here (s : Office E i a W d l) {x : Obj Y}
    (r : Arrow L E m) (p : TermAt L x (W ∘ m)) :
    Ground L i (component d m x) := s.read.pull (along r s.small p)
theorem Office.view (s : Office E i a W d l) {x : Obj Y}
    (r : Arrow L E m) (p : TermAt L x (W ∘ m)) :
    Link L i (a.to m) (component d m x) (index l m x) := s.over.pull (along r s.small p)

structure Running (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (W : Obj X) (d : Field (X × Term)) (l : Obj (X × Term)) (y : Twin X) (q : Obj X)
    : Prop extends Office E i a W d l where
  indexTy : Form E I i
  objects : Form E A (i+1)
  whole : Ready E i A q
  legal : TermAt (indexTy.wk small.drop).bind y (again W)
  nextStep : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y}, Arrow L E m →
    TermAt L x (W ∘ m) → TermAt L j (I ∘ m) →
    let z := onTwo y m x j
    TermAt L z (W ∘ m) ∧
      ∃ u v t, Act L i (a.to m) (component d m x) (component d m z) (A ∘ m)
        (task R m j) (index l m x) (index l m z) u v t ∧ Includes L i (A ∘ m) t (q ∘ m)

theorem gather (s : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (t : Team E i a A I R) :
    ∃ W d l y q, Running E i a A I R W d l y q := by
  obtain ⟨W,d,l,c,u⟩ := land s h t
  let j := h.wk c.small.drop
  let r := c.small.drop.comp j.drop
  obtain ⟨y,f,g,v,y₀,p⟩ := u r (c.small.var.pull j.drop) j.var
  let m₁ := merged (k.wk c.small.drop) j p.menu
  let m₂ := merged k c.small m₁
  refine ⟨W,d,l,y,_,⟨c,h,k,m₂,y₀,?_⟩⟩
  intro Y L m x j₀ b x₀ j₁
  let b₁ := along b c.small x₀
  let b₂ := along b₁ j j₁
  let e₁ := partOf (k.wk c.small.drop) j p.menu b₁ j₁
  let e₂ := partOf k c.small m₁ b x₀
  exact ⟨y₀.pull b₂,_,_,_,p.pull b₂,e₁.chain e₂⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 非唯一的旧阶段投影。两个阶段只要求回到母场后两点互相可达。
    这使复合与实际函数编码都可直接使用。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a b c d e : Field X} {k : Obj X}

theorem Parallel.follow (p : Parallel E M N π σ) (q : Parallel E M N σ H)
    (s : Site E i M) (x : MapTo E M N π) (y : MapTo E M N σ) (z : MapTo E M N H) :
    Parallel E M N π H :=
  ⟨fun r h => s.chain r (x r h) (y r h) (z r h) (p.forward r h) (q.forward r h),
   fun r h => s.chain r (z r h) (y r h) (x r h) (q.backward r h) (p.backward r h)⟩

theorem Parallel.aim (p : Parallel E M N π σ) (q : View E i i S M H)
    (x : MapTo E M N π) (y : MapTo E M N σ) :
    Parallel E S N (raw π H) (raw σ H) :=
  ⟨fun r h => q.future r (x r h) (y r h) (p.forward r h),
   fun r h => q.future r (y r h) (x r h) (p.backward r h)⟩

structure Ride (E : Base X) (i : Nat) (a b c : Field X)
    (f g : Obj X) (π : Row X) : Prop where
  source : Link E i a b f
  target : Link E i a c g
  projection : Projection E i b c π
  sync : Parallel E a.room c.room (raw π (eval f)) (eval g)

namespace Ride

theorem pull (p : Ride E i a b c f g π) (r : Arrow L E m) :
    Ride L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) (π ∘ m) :=
  ⟨p.source.pull r,p.target.pull r,p.projection.pull r,p.sync.pull r⟩

theorem unit (h : Link E i a b f) : Ride E i a b b f f unitRow :=
  let s := h.obeys.src.site
  ⟨h,h,.unit h.obeys.dst,⟨fun r t => s.stay r (h.obeys.view.maps r t),
    fun r t => s.stay r (h.obeys.view.maps r t)⟩⟩

theorem compose (p : Ride E i a b c f g π) (q : Ride E i a c d g k σ) :
    Ride E i a b d f k (raw σ π) := by
  let s := p.source.obeys.src.site
  let t := q.projection.view
  have h : Parallel E a.room d.room (raw (raw σ π) (eval f)) (raw σ (eval g)) :=
    ⟨fun r z => p.sync.forward r (t.maps r z),fun r z => p.sync.backward r (t.maps r z)⟩
  exact ⟨p.source,q.target,p.projection.compose q.projection,
    h.follow q.sync s (fun r z => p.source.obeys.view.maps r
      (p.projection.view.maps r (t.maps r z)))
      (fun r z => p.target.obeys.view.maps r (t.maps r z)) q.target.obeys.view.maps⟩

theorem actual (p : Ride E i a b c f g π) :
    Ride E i a b c f g (eval (graph π)) := by
  let t := p.projection
  let k := t.asLink.obeys
  let h := p.source.obeys.view
  let l := eqPass t.src.site k.view.maps t.view.maps (expandGraph t.src.site t.dst.site t.view.maps)
  exact ⟨p.source,p.target,k,(l.aim h k.view.maps t.view.maps).follow p.sync h.source
    (fun r z => h.maps r (k.view.maps r z)) (fun r z => h.maps r (t.view.maps r z))
    p.target.obeys.view.maps⟩

def test (i : Nat) (a b c : Field X) (f g : Obj X) (π : Row X) : Question X :=
  fun L m => Ride L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) (π ∘ m)

theorem ask (s : Link E i a b f) (t : Link E i a c g)
    (u : MapTo E b.room c.room π) : Say E i (test i a b c f g π) := by
  let p := s.obeys
  let q := t.obeys
  have h : MapTo E a.room c.room (raw π (eval f)) := fun r v => p.view.maps r (u r v)
  refine ((Projection.ask p.dst q.dst u).pair
    (sayParallel p.src.site q.dst.site h q.view.maps)).congr ?_
  intro Y L m r
  exact ⟨fun z => ⟨s.pull r,t.pull r,z.1,z.2⟩,fun z => ⟨z.projection,z.sync⟩⟩

end Ride

end Survey
end Place

end IIR.Mahlo

end

section
/-! 投影的存在、已到旧点、带有命中记录地已到旧点，均只需原小层。
    反方向先把给出的语义投影编成实际函数，再代入逐项判断等式。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a b c d e : Field X} {k : Obj X}

def Hit (E : Base X) (i : Nat) (a b c : Field X)
    (f g v : Obj X) (P : Row X) :=
  ∃ π, Ride E i a b c f g π ∧ Has E P (atW π v)

def hit (i : Nat) (a b c : Field X) (f g v : Obj X) (P : Row X) : Question X :=
  fun L m => Hit L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) (v ∘ m) (P ∘ m)

theorem askHit (s : Link E i a b f) (t : Link E i a c g)
    (p : Fits E b.room i π) (q : Here E c.room v) :
    Say E i (hit i a b c f g v π) := by
  let a₀ := s.obeys.dst.site
  let b₀ := t.obeys.dst.site
  let h := (funSpace b₀.points a₀.points).level (Nat.max_self _)
  let r := h.drop
  let m : MapTo h.bind (b.room.to Prod.fst) (c.room.to Prod.fst) (eval Prod.snd) := byLine (a₀.pull r) (b₀.pull r) h.var
  have z := Ride.ask (s.pull r) (t.pull r) m
  have u := z.pair (Say.embody (p r (m (.refl _) (q.pull r))))
  refine (Say.reply h u (Nat.le_refl _)).congr ?_
  intro Y L n e
  constructor
  · rintro ⟨x,_,u₀,h₀⟩
    exact ⟨eval x,u₀,h₀⟩
  · rintro ⟨φ,h₀,w⟩
    let v₀ := q.pull e
    let a₁ := a₀.pull e
    let t₀ : MapTo L (b.room.to n) (c.room.to n) φ := h₀.projection.view.maps
    let v₁ : MapTo L (b.room.to n) (c.room.to n) (eval (graph φ)) := h₀.actual.projection.view.maps
    let x : EqualMap L (b.room.to n) (c.room.to n) (eval (graph φ)) φ := expandGraph a₁ (b₀.pull e) t₀
    exact ⟨graph φ,h₀.projection.asLink.term,h₀.actual,w.byEq
      (a₁.sameAt (p.pull e) (t₀ (.refl _) v₀) (v₁ (.refl _) v₀)
        (x (.refl _) v₀).rev)⟩

def Seen (E : Base X) (i : Nat) (a b c : Field X) (f g : Obj X) :=
  ∃ π, Ride E i a b c f g π

def seen (i : Nat) (a b c : Field X) (f g : Obj X) : Question X :=
  fun L m => Seen L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m)

theorem askSeen (s : Link E i a b f) (t : Link E i a c g) :
    Say E i (seen i a b c f g) := by
  let a₀ := s.obeys.dst.site
  let b₀ := t.obeys.dst.site
  let h := (funSpace b₀.points a₀.points).level (Nat.max_self _)
  let r := h.drop
  let z := Ride.ask (s.pull r) (t.pull r) (byLine (a₀.pull r) (b₀.pull r) h.var)
  refine (Say.reply h z (Nat.le_refl _)).congr ?_
  intro Y L n e
  constructor
  · rintro ⟨x,_,u₀⟩
    exact ⟨eval x,u₀⟩
  · rintro ⟨φ,h₀⟩
    exact ⟨_,h₀.projection.asLink.term,h₀.actual⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 在自由点上给出的判据回编成一元、二元函数。
    后续各次使用不需比较函数相等。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a b c d e : Field X} {k : Obj X}

abbrev TestAt (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Prop
abbrev CheckAt (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Prop

def asks (D : TestAt X) (m : Y → X) (x : Obj Y) : Question Y :=
  fun K n => D K (m ∘ n) (x ∘ n)
def asksTwo (D : CheckAt X) (m : Y → X) (x y : Obj Y) : Question Y :=
  fun K n => D K (m ∘ n) (x ∘ n) (y ∘ n)

structure Unary (E : Base X) (i : Nat) (A f : Obj X) (D : TestAt X) : Prop where
  formed : TermAt E f (family i A)
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → (Able L (act (f ∘ m) x) ↔ D L m x)

structure Binary (E : Base X) (i : Nat) (A B f : Obj X) (D : CheckAt X) : Prop where
  formed : TermAt E f (line A (family i B))
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → TermAt L y (B ∘ m) →
      (Able L (act (act (f ∘ m) x) y) ↔ D L m x y)

theorem describe {D : TestAt X} (h : Form E A i)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (A ∘ m) → Say L i (asks D m x)) :
    ∃ f, Unary E i A f D := by
  obtain ⟨u,s⟩ := k h.drop h.var
  refine ⟨abs u,⟨chooseType h s.form,?_⟩⟩
  intro Y L m x r x₀
  let p := s.read (along r h x₀)
  let e := letType (h.wk r) (s.form.wk (r.pair h)) x₀
  exact ⟨fun t => p.mp (t.byEq e),fun t => (p.mpr t).byEq e.rev⟩

theorem describeTwo {D : CheckAt X} (h : Form E A i) (k : Form E B i)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
      TermAt L x (A ∘ m) → TermAt L y (B ∘ m) → Say L i (asksTwo D m x y)) :
    ∃ f, Binary E i A B f D := by
  let s := k.wk h.drop
  let a := h.drop.comp s.drop
  obtain ⟨t,c⟩ := p a (h.var.pull s.drop) s.var
  let v := chooseType s c.form
  refine ⟨abs (abs t),⟨funLam h (famTy k) v,?_⟩⟩
  intro Y L m x y r x₀ y₀
  let r₁ := along r h x₀
  let q := c.read (along r₁ s y₀)
  let f := beta (h.wk r) (famTy (k.wk (r.comp (h.wk r).drop)))
    (v.pull (r.pair h)) x₀
  let e := (arrowEq (k.wk r) (univ L i) f y₀ y₀.same).thenEq
    (letType (k.wk r) (c.form.wk (r₁.pair s)) y₀)
  exact ⟨fun t => q.mp (t.byEq e),fun t => (q.mpr t).byEq e.rev⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 任意当前小场中的一点，连同到母场的实际投影。
    沿不同的继续场移动，只需找出一次可用的旧阶段投影。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a b c d e : Field X} {k : Obj X}

structure Address (X : Type) where
  site : Field X
  map : Obj X
  loc : Obj X

def Address.to (p : Address X) (m : Y → X) : Address Y :=
  ⟨p.site.to m,p.map ∘ m,p.loc ∘ m⟩
def Address.out (p : Address X) : Obj X := act p.map p.loc
def Address.end (p : Address X) : Obj X := atW p.site.room.stop p.loc
def Address.paths (p : Address X) : Row X := right p.site.room.rel p.loc

structure Chosen (E : Base X) (i : Nat) (a : Field X) (p : Address X) : Prop where
  given : Link E i a p.site p.map
  localPt : Here E p.site.room p.loc

def Reaches (E : Base X) (i : Nat) (a : Field X) (p q : Address X) :=
  Hit E i a p.site q.site p.map q.map q.loc p.paths
def reach (i : Nat) (a : Field X) (p q : Address X) : Question X :=
  fun L m => Reaches L i (a.to m) (p.to m) (q.to m)

variable {p q t : Address X}
theorem Chosen.pull (s : Chosen E i a p) (r : Arrow L E m) :
    Chosen L i (a.to m) (p.to m) := ⟨s.given.pull r,s.localPt.pull r⟩
theorem Chosen.localSite (s : Chosen E i a p) : Site E i p.site.room :=
  s.given.obeys.dst.site
theorem Chosen.ask (s : Chosen E i a p) (r : Chosen E i a q) : Say E i (reach i a p q) :=
  askHit s.given r.given (s.localSite.paths s.localPt) r.localPt
theorem Chosen.out (s : Chosen E i a p) : Here E a.room p.out :=
  s.given.obeys.view.maps (.refl _) s.localPt

theorem Reaches.stay (s : Chosen E i a p) : Reaches E i a p p :=
  ⟨_,.unit s.given,s.localSite.stay (.refl _) s.localPt⟩
theorem Reaches.next (s : Chosen E i a p) (r : Chosen E i a q)
    (u : Chosen E i a t) (h : Reaches E i a p q) (l : Reaches E i a q t) :
    Reaches E i a p t := by
  obtain ⟨π,k,b⟩ := h
  obtain ⟨σ,j,c⟩ := l
  let e := k.projection.view
  let z := j.projection.view.maps (.refl _) u.localPt
  exact ⟨_,k.compose j,s.localSite.chain (.refl _) s.localPt
    (e.maps (.refl _) r.localPt) (e.maps (.refl _) z) b
      (e.future (.refl _) r.localPt z c)⟩
theorem Reaches.final (s : Chosen E i a p) (r : Chosen E i a q)
    (h : Reaches E i a p q) (l : Able E p.end) : Able E q.end := by
  obtain ⟨π,k,b⟩ := h
  let e := k.projection.view
  exact e.finish (.refl _) r.localPt
    (s.localSite.pass (.refl _) s.localPt (e.maps (.refl _) r.localPt) b l)
theorem Reaches.lower (s : Chosen E i a p) (r : Chosen E i a q)
    (h : Reaches E i a p q) : Way E a.room p.out q.out := by
  obtain ⟨π,k,b⟩ := h
  let e := s.given.obeys.view
  let z := k.projection.view.maps (.refl _) r.localPt
  exact e.source.chain (.refl _) s.out (e.maps (.refl _) z) r.out
    (e.future (.refl _) s.localPt z b) (k.sync.forward (.refl _) r.localPt)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 复合场中接收一个实际阶段的点。首坐标只判断相等时，以恒等投影
    连接两份解释。末坐标也只用原判断，故能搬运尚未稳定的逐点击中。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a b c d e : Field X} {k : Obj X}

variable {p q t : Address X}

structure Birth (E : Base X) (i : Nat) (a : Field X) (p q : Address X) : Prop where
  before : Chosen E i a p
  arrived : Chosen E i a q
  turn : Ride E i a p.site q.site p.map q.map unitRow
  reflect : View E i i q.site.room p.site.room unitRow
  same : EqAt E q.loc p.loc p.site.room.pt

theorem Birth.enter (h : Birth E i a p q) : Reaches E i a p q := by
  let s := h.before
  let z := h.turn.projection.view.maps (.refl _) h.arrived.localPt
  exact ⟨_,h.turn,(s.localSite.stay (.refl _) s.localPt).byEq
    (s.localSite.sameAt (s.localSite.paths s.localPt) s.localPt z h.same.rev)⟩

theorem Birth.back (h : Birth E i a p q) (v : Able E q.end) : Able E p.end := by
  let s := h.before
  let w := h.arrived
  let g := h.turn.projection.view.maps (.refl _) w.localPt
  let k := h.reflect.finish (.refl _) g v
  exact k.byEq (s.localSite.sameAt (l:=i) (fun _ _ _ _ e a => s.localSite.bottom e a) g s.localPt h.same)

theorem Birth.extend (h : Birth E i a p q) (r : Chosen E i a t)
    (l : Reaches E i a t p) : Reaches E i a t q :=
  Reaches.next r h.before h.arrived l h.enter

theorem Chosen.revise (s : Chosen E i a p) (r : Chosen E i a q)
    (h : Copy E i a p.site q.site p.map q.map)
    (l : EqAt E q.loc p.loc p.site.room.pt) : Birth E i a p q := by
  let k := h.promote.down
  have v : MapTo E a.room q.site.room (raw unitRow (eval p.map)) :=
    fun e z => s.given.obeys.view.maps e (k.view.maps e z)
  exact ⟨s,r,⟨s.given,r.given,k,eqPass s.given.obeys.src.site v r.given.obeys.view.maps
    h.same⟩,h.promote.start,l⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 一个公共位置是当前执行地址和该地址内的实际位置。
    把任意实际位置放进去，再读出时，两个坐标都依靠判断 β。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a b c d e : Field X} {k : Obj X}

open Grove
variable {W : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}
namespace Office
def all (i : Nat) (W : Obj X) (d : Field (X × Term)) : Obj X :=
  Parcel.packed i W d.room.pt
def number (i : Nat) (W : Obj X) (d : Field (X × Term)) (m : Y → X) (x : Obj Y) : Obj Y :=
  fst i (W ∘ m) (relabel d.room.pt m) x
def localAt (i : Nat) (W : Obj X) (d : Field (X × Term)) (m : Y → X) (x : Obj Y) : Obj Y :=
  snd i (W ∘ m) (relabel d.room.pt m) x
def locate (d : Field (X × Term)) (o : Obj (X × Term)) (m : Y → X)
    (k v : Obj Y) : Address Y :=
  ⟨component d m k,index o m k,v⟩
def address (i : Nat) (W : Obj X) (d : Field (X × Term)) (o : Obj (X × Term))
    (m : Y → X) (x : Obj Y) :=
  locate d o m (number i W d m x) (localAt i W d m x)
def put (i : Nat) (W : Obj X) (d : Field (X × Term)) (m : Y → X)
    (x v : Obj Y) : Obj Y := link i (W ∘ m) (relabel d.room.pt m) x v

variable {j n x v : Obj Y}
variable (p : Office E i a W d o)
include p
theorem pairing : Pairing E i (all i W d) W d.room.pt :=
  Parcel.pairing p.small p.read.site.points

theorem chosen (r : Arrow L E m) (h : TermAt L x (W ∘ m))
    (q : Here L (component d m x).room v) :
    Chosen L i (a.to m) (locate d o m x v) := ⟨p.view r h,q⟩

theorem seats (r : Arrow L E m) (h : TermAt L x (all i W d ∘ m)) :
    Chosen L i (a.to m) (address i W d o m x) := by
  let u := p.pairing.pull r
  exact p.chosen r (u.left h) (u.right h)

theorem received (r : Arrow L E m) (h : TermAt L x (W ∘ m))
    (q : Here L (component d m x).room v) :
    TermAt L (put i W d m x v) (all i W d ∘ m) ∧
      Birth L i (a.to m) (locate d o m x v) (address i W d o m (put i W d m x v)) := by
  let u := p.pairing.pull r
  let z := u.join h q
  let g := (reflChange r).more p.small h (u.left z) (u.beta₁ h q).rev
  let t := p.read.toInOrder
  exact ⟨z,(p.chosen r h q).revise (p.seats r z)
    ⟨replacer t g,g.atType t.site.points,located t g
      (p.home.site.pull p.small.drop) p.over.term⟩ (u.beta₂ h q)⟩

end Office
end Survey
end Place

end IIR.Mahlo

end

section
/-! 公共场的前进准则和终止准则。见到的投影不要求唯一，
    更早的已达阶段可借助复合继续使用。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

def instant (i : Nat) (W : Obj X) (d : Field (X × Term)) (o : Obj (X × Term)) :
    TestAt X := fun L m x => Able L (address i W d o m x).end
def travel (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Term)) (o : Obj (X × Term)) :
    CheckAt X := fun L m x y =>
    Reaches L i (a.to m) (address i W d o m x) (address i W d o m y)
def hall (i : Nat) (W : Obj X) (d : Field (X × Term)) (r s : Obj X) :=
  Terrain.build (Office.all i W d) r s

structure Hall (E : Base X) (i : Nat) (a : Field X)
    (W : Obj X) (d : Field (X × Term)) (o : Obj (X × Term)) (r s : Obj X)
    : Prop extends Office E i a W d o where
  moving : Binary E i (Office.all i W d) (Office.all i W d) r (travel i a W d o)
  stops : Unary E i (Office.all i W d) s (instant i W d o)

theorem Office.setUp (p : Office E i a W d o) : ∃ r s, Hall E i a W d o r s := by
  have k := p.pairing.total
  obtain ⟨r,h⟩ := describeTwo (D := travel i a W d o) k k fun e x₀ y₀ =>
    (p.seats e x₀).ask (p.seats e y₀)
  obtain ⟨s,l⟩ := describe (D := instant i W d o) k fun e x₀ =>
    Say.embody ((p.seats e x₀).localSite.bottom (.refl _) (p.seats e x₀).localPt)
  exact ⟨_,_,p,h,l⟩

namespace Hall

variable (p : Hall E i a W d o r s)
include p

theorem fields : Terrain.Fields E i (Office.all i W d) r s :=
  ⟨p.pairing.total,p.moving.formed,p.stops.formed⟩
theorem coded : MarkedRoom E i (hall i W d r s) := ⟨_,_,_,p.fields,rfl⟩
theorem site : Site E i (hall i W d r s) := by
  refine ⟨p.fields.unpack,?_,?_,?_⟩
  · intro Y L m x e h
    exact (p.moving.read e h h).mpr (.stay (p.seats e h))
  · intro Y L m x y z e h k l u v
    exact (p.moving.read e h l).mpr
      (Reaches.next (p.seats e h) (p.seats e k) (p.seats e l)
        ((p.moving.read e h k).mp u) ((p.moving.read e k l).mp v))
  · intro Y L m x y e h k l u
    exact (p.stops.read e k).mpr
      (Reaches.final (p.seats e h) (p.seats e k)
        ((p.moving.read e h k).mp l) ((p.stops.read e h).mp u))
end Hall

end Survey
end Place

end IIR.Mahlo

end

section
/-! 投影和截面在公共场上实现为逐点对象操作。
    截面返回母场的两个方向都通过初始阶段及其配对计算律。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

variable {p q : Address X}

theorem Birth.reverse (h : Birth E i a p q) (u : Projection E i q.site p.site unitRow) :
    Reaches E i a q p := by
  let t := h.turn
  have y : Ride E i a q.site p.site q.map p.map unitRow :=
    ⟨t.target,t.source,u,
      ⟨fun j l => t.sync.backward j (u.view.maps j l),fun j l => t.sync.forward j (u.view.maps j l)⟩⟩
  let x := h.before
  let z := t.projection.view.maps (.refl _) h.arrived.localPt
  let e := x.localSite.sameAt (x.localSite.paths z) z x.localPt h.same
  exact ⟨_,y,h.reflect.future (.refl _) z x.localPt ((x.localSite.stay (.refl _) z).byEq e)⟩

theorem Office.returning (p : Office E i a W d o) {v x : Obj Y}
    (e : Arrow L E m) (h : TermAt L x (W ∘ m)) (q : Here L (component d m x).room v) :
    Reaches L i (a.to m) (address i W d o m (Office.put i W d m x v)) (locate d o m x v) := by
  let u := p.pairing.pull e
  let z := u.join h q
  let g := (Grove.reflChange e).more p.small h (u.left z) (u.beta₁ h q).rev
  exact (p.received e h q).2.reverse (rephrased p.read.toInOrder g)

def exit (i : Nat) (W : Obj X) (d : Field (X × Term)) (o : Obj (X × Term)) : Row X :=
  fun q y => (address i W d o Prod.fst Prod.snd).out (q,y)

def enter (i : Nat) (W : Obj X) (d : Field (X × Term)) (w : Obj X) : Row X :=
  fun q y => Office.put i W d Prod.fst (next w) Prod.snd (q,y)

theorem Hall.exitView (p : Hall E i a W d o r s) :
    View E i i a.room (hall i W d r s) (exit i W d o) := by
  refine ⟨p.home.site,p.site,fun e x => (p.seats e x).out,?_,?_⟩
  · intro Y L m x y j x₀ y₀ v
    exact Reaches.lower (p.seats j x₀) (p.seats j y₀) ((p.moving.read j x₀ y₀).mp v)
  · intro Y L m x j x₀ v
    let t := p.seats j x₀
    exact (p.stops.read j x₀).mpr (t.given.obeys.view.finish (.refl _) t.localPt v)

theorem Hall.enroll (p : Hall E i a W d o r s) (w₀ : TermAt E w W)
    (h : Copy E i a a (component d id w) (graph unitRow) (index o id w)) :
    View E i i (hall i W d r s) a.room (enter i W d w) := by
  refine ⟨p.site,p.home.site,?_,?_,?_⟩
  · intro Y L m x j x₀
    exact (p.received j (w₀.pull j) (h.promote.start.maps j x₀)).1
  · intro Y L m x y j x₀ y₀ v
    let t := w₀.pull j
    let l := h.promote.start.maps j x₀
    let u := h.promote.start.maps j y₀
    let b := p.received j t l
    let c := p.received j t u
    exact (p.moving.read j b.1 c.1).mpr <| c.2.extend b.2.arrived <|
      Reaches.next b.2.arrived b.2.before c.2.before (p.returning j t l)
        ⟨_,.unit (p.view j t),h.promote.start.future j x₀ y₀ v⟩
  · intro Y L m x j x₀ v
    let b := p.received j (w₀.pull j) (h.promote.start.maps j x₀)
    exact h.promote.start.finish j x₀ (b.2.back ((p.stops.read j b.1).mp v))

end Survey
end Place

end IIR.Mahlo

end
