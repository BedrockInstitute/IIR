import IIR.Reflection.Part09

set_option autoImplicit false

section
/-! 对可表出的性质作对象层名字归纳。存在量词取回的是原演算中的项。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

abbrev Property (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Prop

def asks (T : Property X) : Question (X × Term) := fun L m =>
  T L (Prod.fst ∘ m) (Prod.snd ∘ m)

theorem infer {T : Property X} {l : Nat} (h : Form E F (i+1))
    (test : Say (names h).bind l (asks T)) (x₀ : TermAt E x (Name i F))
    (stepAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {a : Obj Z}, Arrow K L n →
        TermAt K a (Ix i (F ∘ m) y ∘ n) →
        T K (m ∘ n) (below i (F ∘ m ∘ n) (y ∘ n) a)) → T L m y) :
    T E id x := by
  obtain ⟨A,d⟩ := test
  let p : Predicate X := fun q t => A (q,t)
  have v : Valid E i l F p := by
    intro Y L m u r b
    exact d.form.wk (Mahlo.along r (names h) b)
  refine (d.read (Mahlo.along (Arrow.refl E) (names h) x₀)).mp (descendants h v x₀ ?_)
  intro Y L m y r y₀ ih
  refine (d.read (Mahlo.along r (names h) y₀)).mpr (stepAt r y₀ ?_)
  intro Z K n a t a₀
  let b := h.wk (r.comp t)
  let k := use (size b (y₀.pull t)) (names b) (children b (y₀.pull t)) a₀
  exact (d.read (Mahlo.along (r.comp t) (names h) k)).mp (ih t a₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 保持读数的命题在同一世界层的上一层中可表出。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def remains (i : Nat) (M N : Room X) (π P Q : Place.Row X) : Question X :=
  fun L m => Kept L (M.to m) (N.to m) (π ∘ m) i i (P ∘ m) (Q ∘ m)

def agrees (N : Room X) (π P Q : Place.Row X) : Question (X × Term) :=
  let A : Question (X × Term) := Question.yes (Registry.column (reading N π P))
  let B : Question (X × Term) := Question.yes (Registry.column Q)
  Question.join (Question.send A B) (Question.send B A)

theorem sayKept (v : View E i i M N π) (p : Fixed E M i P) (q : Fixed E N i Q) :
    Say E (i+1) (remains i M N π P Q) := by
  let a := Say.embody (Registry.inside v.target (v.result p.typed).typed)
  let b := Say.embody (Registry.inside v.target q.typed)
  have A : Say v.target.points.bind i (agrees N π P Q) := by
    let t := a.transport (Nat.max_self _)
    exact (t.arrow b).pair (b.arrow t)
  refine (Say.each v.target.points A (Nat.le_refl i)).ascend.congr ?_
  intro Y L m r
  constructor
  · intro u
    refine ⟨p.pull r,q.pull r,?_⟩
    intro Z K n w l w₀
    exact ⟨(u l w₀).1 (.refl _),(u l w₀).2 (.refl _)⟩
  · intro u Z K n w l w₀
    exact ⟨fun ⦃_ _ _⦄ e => (u.agrees (l.comp e) (w₀.pull e)).mp,
      fun ⦃_ _ _⦄ e => (u.agrees (l.comp e) (w₀.pull e)).mpr⟩

end Mahlo.VTree.Guard

end IIR

end

section
/-! 对任意小行先登记二分。原行确为覆盖时，后来的位置能取回它。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable {c : Survey.Cases X} {d : Survey.Field X}

theorem carried (c₀ : Survey.Registry E i M c)
    (t : Survey.InOrder E i d) (v₁ : View E i i M d.room π)
    (p : Survey.Carry E d.room c d.cases π) (a₀ : TermAt E a c.ix) :
    Cover E d.room (Place.raw π (Place.right c.hits a)) := by
  obtain ⟨b,b₀,z⟩ := p (Arrow.refl _) a₀
  have e : Cover E d.room (Place.right d.cases.hits b) := by
    intro Y L m w r w₀
    refine (t.site.pull r).dismiss ((t.site.fitsNo (t.quoted.fits b₀)).pull r) w₀ ?_
    intro Z K n y k u _ h
    exact t.dense (r.comp k) (b₀.pull (r.comp k)) u h
  exact Cover.map t.site (t.quoted.fits b₀) (v₁.form (c₀.fits a₀)) e z

theorem pass (v : View E i i M N π) (p : Fits E M i P) (h : Cover E M P)
    (c : Cover E N (Place.raw π (signify i M P))) :
    Cover E N (Place.raw π P) := by
  let f := (v.forked p).mp c
  intro Y L m w r w₀
  let g := v.pull r
  refine g.target.dismiss (g.target.fitsNo (g.form (p.pull r))) w₀ ?_
  intro Z K n y l y₀ _ a
  let e := r.comp l
  let t := v.pull e
  let z := t.returnNo (p.pull e) (f.pull e) y₀ a
  refine t.run (t.source.fitsNo (p.pull e)) y₀ z ?_
  intro U B f' u q u₀ _ b
  let d₀ := e.comp q
  exact v.finish d₀ u₀ ((v.source.pull d₀).against
    ((v.source.fitsNo p).pull d₀) (v.maps d₀ u₀) (h d₀ (v.maps d₀ u₀)) b)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 在所有旧位置都成立的覆盖簿。小表装任意行，逐条登记其二分。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu
abbrev Agenda (E : Base X) (i : Nat) (M : Room X) (x : Obj X) :=
  Ready E i (family i M.pt) x

def tests (i : Nat) (M : Room X) (x : Obj X) : Survey.Cases X :=
  ⟨classOf i (family i M.pt) x,fun q a =>
    signify i M (content (item i (family i M.pt) x (hold a))) q⟩

def stage (i : Nat) (M : Room X) (x : Obj X) : Survey.Field X := ⟨M,tests i M x⟩

variable (s : Site E i M)
include s
theorem typedSign (h : TermAt E f (family i M.pt)) : Fits E M i (signify i M (content f)) :=
  Fits.sign s (typed s h)

theorem denseSign (h : TermAt E f (family i M.pt)) : Cover E M (signify i M (content f)) :=
  s.coverSingle (typed s h)

theorem order (h : Agenda E i M x) : Survey.InOrder E i (stage i M x) := by
  let k := famTy s.points
  refine ⟨s,⟨arity k h,?_⟩,?_⟩
  · intro Y L m a u r a₀ u₀
    exact typedSign (s.pull r) (itemAt (k.wk r) (h.pull r) a₀) (Arrow.refl _) u₀
  · intro Y L m a u r a₀ u₀ b
    let t := s.pull r
    let l := itemAt (k.wk r) (h.pull r) a₀
    exact t.against (t.fitsNo (typedSign t l)) u₀ (denseSign t l (Arrow.refl _) u₀) b

theorem sameSign (h : TermAt E f (family i M.pt)) (l : TermAt E g (family i M.pt))
    (e : EqAt E f g (family i M.pt)) (w₀ : Here E M w) :
    Same E (atW (signify i M (content f)) w) (atW (signify i M (content g)) w) i := by
  let z := famTy s.points
  exact sameFill z (typedSign (s.pull z.drop) z.var (Arrow.refl _) (w₀.pull z.drop)) h l e

end Mahlo.VTree.Guard

end IIR

end

section
/-! 小表逐项判断相等时，任意已保留大表的投影也保留原小表。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu
variable {d : Survey.Field X}
variable (s : Site E i M) (h : Agenda E i M x) (l : Agenda E i M y)
    (e : Includes E i (family i M.pt) x y)
include s h l e

theorem limit {c : Survey.Cases X} (v : View E i i M N π) (p : Survey.Carry E N (tests i M y) c π) :
    Survey.Carry E N (tests i M x) c π := by
  intro Y L m a r a₀
  obtain ⟨b,b₀,z⟩ := e r a₀
  obtain ⟨g,g₀,t⟩ := p r b₀
  refine ⟨g,g₀,?_⟩
  intro Z K n w f w₀ u
  let j := r.comp f
  let o := s.pull j
  let k := famTy o.points
  let q := sameSign o (itemAt k (h.pull j) (a₀.pull f)) (itemAt k (l.pull j) (b₀.pull f))
    (z.pull f) (v.maps j w₀)
  exact (t f w₀ u).byEq q.rev

theorem restrictLink (v : Survey.Link E i (stage i M y) d f) :
    Survey.Link E i (stage i M x) d f :=
  ⟨v.term,order s h,v.obeys.dst,v.obeys.view,
    limit s h l e v.obeys.view v.obeys.passage⟩

end Mahlo.VTree.Guard

end IIR

end

section
/-! 小支撑可合并。用对象语境中的通用地址收集整族，无需在元论中逐项选取。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu
abbrev Ensures (E : Base X) (i : Nat) (M : Room X) (x : Obj X) (T : Survey.Report X) :=
  Survey.ever i (stage i M x) T E id

def Small (E : Base X) (i : Nat) (M : Room X) (T : Survey.Report X) : Prop :=
  ∃ x, Agenda E i M x ∧ Ensures E i M x T

variable {T U : Survey.Report X}

theorem Ensures.enlarge (s : Site E i M) (h : Agenda E i M x) (l : Agenda E i M y)
    (e : Includes E i (family i M.pt) x y) (u : Ensures E i M x T) :
    Ensures E i M y T := by
  intro Y L m d g r a b
  exact u r a (restrictLink (s.pull r) (h.pull r) (l.pull r) (e.pull r) b)

def joint (T U : Survey.Report X) : Survey.Report X :=
  fun L m d f => T L m d f ∧ U L m d f

theorem Small.both (s : Site E i M) (h : Small E i M T) (l : Small E i M U) :
    Small E i M (joint T U) := by
  obtain ⟨x,x₀,e⟩ := h
  obtain ⟨y,y₀,c⟩ := l
  obtain ⟨z,z₀,p,q⟩ := Menu.together (famTy s.points) x₀ y₀
  refine ⟨z,z₀,?_⟩
  intro Y L m d g r a b
  exact ⟨Ensures.enlarge s x₀ z₀ p e r a b, Ensures.enlarge s y₀ z₀ q c r a b⟩

def allAt (I : Obj X) (T : Survey.Report (X × Term)) : Survey.Report X :=
  fun L m d f =>
    ∀ {Z : Type} {K : Base Z} {n : Z → _} {a : Obj Z}, Arrow K L n →
      TermAt K a (I ∘ m ∘ n) → T K (fun t => (m (n t), a t)) (d.to n) (f ∘ n)

theorem Small.all {T : Survey.Report (X × Term)} (s : Site E i M) (k : Form E I i)
    (h : Small k.bind i (M.to Prod.fst) T) :
    Small E i M (allAt I T) := by
  obtain ⟨x,x₀,u⟩ := h
  let t := famTy s.points
  let c := merged t k x₀
  refine ⟨_,c,?_⟩
  intro Y L m d f r p q Z K n a l a₀
  let z := r.comp l
  let y := Mahlo.along z k a₀
  let e := partOf t k x₀ z a₀
  exact u y (p.pull l) (restrictLink (s.pull z) (x₀.pull y) (c.pull z) e (q.pull l))

end Mahlo.VTree.Guard

end IIR

end

section
/-! 把确知稠密的一条小行登记到后继投影，无须该行本身可判定。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu
variable {d : Survey.Field X}

def wants (P : Place.Row X) : Survey.Report X :=
  fun L m d f => Cover L d.room (Place.raw (Survey.eval f) (P ∘ m))

theorem getOne (s : Site E i M) (h : Agenda E i M x) (p : Fits E M i P)
    (c : Cover E M P) (a₀ : TermAt E a (classOf i (family i M.pt) x))
    (e : EqAt E (item i (family i M.pt) x a) (abs (Registry.column P)) (family i M.pt))
    (v : Survey.Link E i (stage i M x) d f) :
    Cover E d.room (Place.raw (Survey.eval f) P) := by
  let u := v.obeys.view
  let y := order s h
  let z := carried y.quoted v.obeys.dst u v.obeys.passage a₀
  let t := itemAt (famTy s.points) h a₀
  have same : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
      Here L (M.to m) w →
      Same L (atW (content (item i (family i M.pt) x a) ∘ m) w) (atW (P ∘ m) w) i := by
    intro Y L m w r w₀
    let b := s.pull r
    exact (arrowEq b.points (univ L i) (e.pull r) w₀ w₀.same).thenEq
      (letType b.points (Registry.inside b (p.pull r)) w₀)
  have r₀ : Cover E M (content (item i (family i M.pt) x a)) :=
    Cover.map s p (typed s t) c (fun r w₀ b => b.byEq (same r w₀).rev)
  exact Cover.map u.target (u.form (typed s t)) (u.form p) (pass u (typed s t) r₀ z)
    (fun r w₀ b => b.byEq (same r (u.maps r w₀)))

theorem Small.one (s : Site E i M) (p : Fits E M i P) (c : Cover E M P) :
    Small E i M (wants P) := by
  let l := famTy s.points
  let t := chooseType s.points (Registry.inside s p)
  let k := Script.one E i
  let u := ignoreAt k l t
  let z := tagAt l k u
  let a := Script.sole E i
  let a₀ := a.conv (tagBeta l k u).rev
  let e := (tagged l k u a).thenEq (Script.beta k (l.wk k.drop) (t.pull k.drop) a)
  refine ⟨_,z,?_⟩
  intro Y L m d f r _ g
  exact getOne (s.pull r) (z.pull r) (p.pull r) (Everywhere.pull c r) (a₀.pull r) (e.pull r) g

end Mahlo.VTree.Guard

end IIR

end

section
/-! 关于所有实投影的存在小支撑命题在原演算中可表出。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def meaning (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) :=
  formula i (family i M.pt) N (forwards N π (words M)) x

theorem meaningMove (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) (m : Y → X) :
    meaning i M N π x ∘ m = meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m) :=
  move i _ _ _ x m

def track (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) : Survey.Report X :=
  fun L m d f =>
    Kept L (N.to m) d.room (Survey.eval f) i i
      (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m))
      (meaning i (M.to m) d.room (Place.raw (Survey.eval f) (π ∘ m)) (x ∘ m))

def supported (i : Nat) (M N : Room X) (π : Place.Row X) : Property X :=
  fun L m x => Small L i (N.to m) (track i (M.to m) (N.to m) (π ∘ m) x)

variable (v : View E i i M N π) (x₀ : TermAt E x (localNames i M))
include v x₀

theorem tryAt {u : Obj X} :
    Survey.Tries E i (stage i N u) (track i M N π x) := by
  intro Y L m d f r _ z
  let g := v.pull r
  let b := z.obeys.view
  let q := sayKept b (fixed (along g) (x₀.pull r)) (fixed (along (g.compose b)) (x₀.pull r))
  refine q.congr ?_
  intro Z K n l
  unfold remains
  rw [move,move]
  exact Iff.rfl

theorem giveTable :
    Say E (i+1) (fun L m => Small L i (N.to m)
      (track i (M.to m) (N.to m) (π ∘ m) (x ∘ m))) := by
  let k := (tags (famTy v.target.points)).total
  have p := Survey.allLinks (order (v.target.pull k.drop) k.var)
    (tryAt (v.pull k.drop) (x₀.pull k.drop))
  exact Say.reply k p (Nat.le_refl _)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 分开登记节点的整族检验和各原子的旧读数。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable {R : Room X} {σ : Place.Row X}

def demanded (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) :=
  ballot i i N (Ix i (family i M.pt) x)
    (checked i (family i M.pt) N (forwards N π (words M)) x)

theorem demandMove (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) (m : Y → X) :
    demanded i M N π x ∘ m = demanded i (M.to m) (N.to m) (π ∘ m) (x ∘ m) := by
  unfold demanded
  let A := family i M.pt
  let G := forwards N π (words M)
  change ballot i i (N.to m) (Ix i A x ∘ m) (checked i A N G x ∘ m) = _
  rw [checkedMove]
  rfl

def rawEntry (i : Nat) (M : Room X) (π : Place.Row X) (x a : Obj X) :=
  Place.raw π (Place.right (lantern i (family i M.pt) (words M) x) a)

theorem lightAt (N : Room X) (π : Place.Row X) (D : Grid X) (f a : Obj X) :
    Place.right (hi (forwards N π D) f) a =
      reading N π (Place.right (hi D f) a) := by
  funext q t
  simp only [Place.right,hi,forwards,reading,closedAt,Place.no,Place.raw,hold]

theorem lanternAt (i : Nat) (F : Obj X) (N : Room X) (π : Place.Row X) (D : Grid X) (x a : Obj X) :
    Place.right (lantern i F (forwards N π D) x) a =
      reading N π (Place.right (lantern i F D x) a) :=
  lightAt N π D (gate i F x) a

variable (u : View E i i M N π) (x₀ : TermAt E x (localNames i M))
include u x₀

theorem requestAt :
    Small E i N (wants (demanded i M N π x)) := by
  let p := issued (along u) x₀
  have k := p.poll u.target
  rw [Nat.max_self] at k
  exact Small.one u.target k (u.target.coverList p)

theorem rawAt (a₀ : TermAt E a (Ix i (family i M.pt) x)) :
    Fits E N i (rawEntry i M π x a) :=
  u.form (((localWords u.source).lights x₀).part a₀).typed

theorem reuse (v : View E i i N R σ) (a₀ : TermAt E a (Ix i (family i M.pt) x))
    (c : Cover E R (Place.raw σ (signify i N (rawEntry i M π x a)))) :
    Kept E N R σ i i
      (Place.right (lantern i (family i M.pt) (forwards N π (words M)) x) a)
      (Place.right (lantern i (family i M.pt)
        (forwards R (Place.raw σ π) (words M)) x) a) := by
  rw [lanternAt, lanternAt]
  exact composeReading u v (((localWords u.source).lights x₀).part a₀)
    ((v.forked (rawAt u x₀ a₀)).mp c)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 一次合并子式、原子和全族的三种支撑。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def bud (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) : Survey.Report (X × Term) :=
  track i (M.to Prod.fst) (N.to Prod.fst) (π ∘ Prod.fst)
    (below i (family i (next M.pt)) (next x) Prod.snd)

def leaf (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) : Survey.Report (X × Term) :=
  wants (signify i (N.to Prod.fst) (rawEntry i (M.to Prod.fst) (π ∘ Prod.fst) (next x) Prod.snd))

def requests (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) : Survey.Report X :=
  let A := Ix i (family i M.pt) x
  joint (wants (demanded i M N π x)) (joint (allAt A (leaf i M N π x)) (allAt A (bud i M N π x)))

variable (u : View E i i M N π) (x₀ : TermAt E x (localNames i M))
include u x₀

theorem compileLeaves :
    Small E i N (allAt (Ix i (family i M.pt) x) (leaf i M N π x)) := by
  let k := size (famTy u.source.points) x₀
  let t := u.target.pull k.drop
  let h := rawAt (u.pull k.drop) (x₀.pull k.drop) k.var
  exact Small.all u.target k (Small.one t (Fits.sign t h) (t.coverSingle h))

theorem compileAll
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
      TermAt L a (Ix i (family i M.pt) x ∘ m) →
      Small L i (N.to m) (track i (M.to m) (N.to m) (π ∘ m)
        (below i (family i (M.to m).pt) (x ∘ m) a))) :
    Small E i N (requests i M N π x) := by
  let k := size (famTy u.source.points) x₀
  exact Small.both u.target (requestAt u x₀) (Small.both u.target (compileLeaves u x₀)
    (Small.all u.target k (h k.drop k.var)))

end Mahlo.VTree.Guard

end IIR

end

section
/-! 三项要求分别给出问题、守卫和子式的逐点保持。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
theorem hiMove (G : Grid X) (f : Obj X) (m : Y → X) :
    hi G f ∘ m = hi (G ∘ m) (f ∘ m) := rfl

variable {d : Survey.Field Y} (u : View E i i M N π) (x₀ : TermAt E x (localNames i M))
    (r : Arrow L E m) {h : Obj Y} (v : View L i i (N.to m) d.room (Survey.eval h))
    (c : requests i M N π x L m d h)
include u x₀ r v c

theorem readyAtoms :
    Moves L (N.to m) d.room (Survey.eval h) i i i (Ix i (family i M.pt) x ∘ m)
      (lantern i (family i (M.to m).pt) (forwards (N.to m) (π ∘ m) (words (M.to m))) (x ∘ m))
      (lantern i (family i (M.to m).pt) (forwards d.room (Place.raw (Survey.eval h) (π ∘ m))
        (words (M.to m))) (x ∘ m)) := by
  refine ⟨(size (famTy u.source.points) x₀).wk r,?_⟩
  intro Z K n a l a₀
  let e := r.comp l
  exact reuse (u.pull e) (x₀.pull e) (v.pull l) a₀ (c.2.1 l a₀)

omit v in
theorem readyChildren :
    Moves L (N.to m) d.room (Survey.eval h) i i i (Ix i (family i M.pt) x ∘ m)
      (hi (values i (family i (M.to m).pt) (N.to m)
        (forwards (N.to m) (π ∘ m) (words (M.to m)))) (child i (family i M.pt) x ∘ m))
      (hi (values i (family i (M.to m).pt) d.room (forwards d.room
        (Place.raw (Survey.eval h) (π ∘ m)) (words (M.to m)))) (child i (family i M.pt) x ∘ m)) := by
  refine ⟨(size (famTy u.source.points) x₀).wk r,?_⟩
  intro Z K n a l a₀
  rw [hiMove,hiMove,valueMove,valueMove]
  exact c.2.2 l a₀

theorem finishAt : track i M N π x L m d h := by
  have e := c.1
  change Cover L d.room (Place.raw (Survey.eval h) (demanded i M N π x ∘ m)) at e
  rw [demandMove] at e
  exact connect (along (u.pull r)) (along ((u.pull r).compose v)) v (x₀.pull r)
    (readyAtoms u x₀ r v c) (readyChildren u x₀ r c) e

end Mahlo.VTree.Guard

end IIR

end

section
/-! 每个局部有良基构造的公式都有一张保持其解释的小表。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
theorem support (u : View E i i M N π) (x₀ : TermAt E x (localNames i M)) :
    Small E i N (track i M N π x) := by
  let l := famTy u.source.points
  refine infer (T := supported i M N π) l (giveTable (u.pull (names l).drop) (names l).var) x₀ ?_
  intro Y L m y r y₀ b
  obtain ⟨_,h,e⟩ := compileAll (u.pull r) y₀ b
  refine ⟨_,h,?_⟩
  intro Z K n d f t g v
  exact finishAt (u.pull r) y₀ t v.obeys.view (e t g v)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 投影给出的旧位置互达时，原子在两种读法下等价。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
variable {σ : Place.Row X} {R : Room X}

theorem parallelRow (u : View E i i M N π) (v : View E i i M N σ)
    (p : Survey.Parallel E M N π σ) (h : Fixed E M i P) :
    Equivalent E N (reading N π P) (reading N σ P) := by
  intro Y L m w r w₀
  refine (u.target.pull r).exchangeBoth ((u.form h.typed).pull r)
    ((v.form h.typed).pull r) w₀ ?_
  intro Z K n a s a₀
  let b := r.comp s
  let a₁ := u.maps b a₀
  let a₂ := v.maps b a₀
  exact ⟨h.move b a₁ a₂ (p.forward b a₀),h.move b a₂ a₁ (p.backward b a₀)⟩

theorem directKept (s : Site E i M) (l : Fixed E M i P) (r : Fixed E M i Q)
    (h : Equivalent E M P Q) : Kept E M M (direct X) i i P Q :=
  ⟨l,r,fun u a₀ => ((l.pull u).reflectAt (s.pull u) a₀).trans (h u a₀)⟩

theorem directEq (s : Site E i M) (t : Kept E M M (direct X) i i P Q) :
    Equivalent E M P Q :=
  fun ⦃_ _ _ _⦄ u a₀ => ((t.before.pull u).reflectAt (s.pull u) a₀).symm.trans (t.agrees u a₀)

theorem parallelLight (u : View E i i M N π) (v : View E i i M N σ)
    (p : Survey.Parallel E M N π σ) (h : Fixed E M i P) :
    Kept E N N (direct X) i i (reading N π P) (reading N σ P) :=
  directKept u.target ((u.result h.typed).levelAt (Nat.max_self _))
    ((v.result h.typed).levelAt (Nat.max_self _)) (parallelRow u v p h)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 把跨两条路径的读数比较写成名字归纳可用的命题。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
variable {σ : Place.Row X} (u : View E i i M N π) (v : View E i i M N σ)
    (p : Survey.Parallel E M N π σ) (x₀ : TermAt E x (localNames i M))

structure Twin (E : Base X) (i : Nat) (M N : Room X) (π σ : Place.Row X) (x : Obj X) : Prop where
  holds : Kept E N N (direct X) i i (meaning i M N π x) (meaning i M N σ x)

def comparing (i : Nat) (M N : Room X) (π σ : Place.Row X) : Property X := fun L m y =>
  Twin L i (M.to m) (N.to m) (π ∘ m) (σ ∘ m) y

include u v x₀
theorem comparison :
    Say E (i+1) (fun L m => comparing i M N π σ L m (x ∘ m)) := by
  refine (sayKept (View.idAt u.target) (fixed (along u) x₀) (fixed (along v) x₀)).congr ?_
  intro Y L m r
  unfold remains
  rw [move,move]
  exact ⟨fun h => ⟨h⟩,fun h => h.holds⟩

include p in
theorem twinLights :
    Moves E N N (direct _) i i i (Ix i (family i M.pt) x)
      (lantern i (family i M.pt) (forwards N π (words M)) x)
      (lantern i (family i M.pt) (forwards N σ (words M)) x) := by
  refine ⟨size (famTy u.source.points) x₀,?_⟩
  intro Y L m a r a₀
  let g := u.pull r
  have h := ((localWords g.source).lights (x₀.pull r)).part a₀
  have k := parallelLight g (v.pull r) (p.pull r) h
  rw [← lanternAt,← lanternAt] at k
  exact k

end Mahlo.VTree.Guard

end IIR

end
