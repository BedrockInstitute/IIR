import IIR.Reflection.Part01

set_option autoImplicit false

section
/-! 旧域中的原蕴涵、有限个实际位置的逐项请求。全称使用同一最终换基，
    从原判断取得的实际证据可以在该换基之后重新使用。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Question

def nextOne (A : Obj X) (V : Row X) : Question X :=
  each A (yes (fun y => V y.1 y.2))
def eachPair (A B : Obj X) (V : Grid X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {x y : Obj Z}, Arrow K L n →
    TermAt K x (A ∘ m ∘ n) → TermAt K y (B ∘ m ∘ n) →
      Able K (cell (V ∘ m ∘ n) x y)
abbrev Cube (X : Type) := X → Term → Term → Term → Term
def cube (V : Cube X) (x y z : Obj X) : Obj X := fun q => V q (x q) (y q) (z q)
def eachTriple (A B C : Obj X) (V : Cube X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {x y z : Obj Z}, Arrow K L n →
    TermAt K x (A ∘ m ∘ n) → TermAt K y (B ∘ m ∘ n) → TermAt K z (C ∘ m ∘ n) →
      Able K (cube (V ∘ m ∘ n) x y z)
end Question

namespace Say
open Question

theorem pairAt (a : Form E A i) (b : Form E B i)
    (k : ∀ {Z : Type} {K : Base Z} {n : Z → X} {x y : Obj Z}, Arrow K E n →
      TermAt K x (A ∘ n) → TermAt K y (B ∘ n) → Form K (cell (G ∘ n) x y) i) :
    Say E i (eachPair A B G) := by
  let a₁ := b.wk a.drop
  have k₀ := k (a.drop.comp a₁.drop) (a.var.pull a₁.drop) a₁.var
  have r₀ := each a₁ (embody k₀) (Nat.le_refl _)
  have r₁ := each a r₀ (Nat.le_refl _)
  refine r₁.congr ?_
  intro Y L m r
  constructor
  · intro h Z K n x y t x₀ y₀
    exact h t x₀ (.refl _) y₀
  · intro h Z K n x t x₀ T D o y s y₀
    exact h (t.comp s) (x₀.pull s) y₀

theorem tripleAt {F : Cube X} (a : Form E A i) (b : Form E B i) (c : Form E C i)
    (k : ∀ {Z : Type} {K : Base Z} {n : Z → X} {x y z : Obj Z}, Arrow K E n →
      TermAt K x (A ∘ n) → TermAt K y (B ∘ n) → TermAt K z (C ∘ n) →
      Form K (cube (F ∘ n) x y z) i) :
    Say E i (eachTriple A B C F) := by
  let a₁ := b.wk a.drop
  let a₂ := c.wk (a.drop.comp a₁.drop)
  have k₀ := k ((a.drop.comp a₁.drop).comp a₂.drop) (a.var.pull (a₁.drop.comp a₂.drop))
    (a₁.var.pull a₂.drop) a₂.var
  have r₀ := each a₂ (embody k₀) (Nat.le_refl _)
  have r₁ := each a₁ r₀ (Nat.le_refl _)
  have r₂ := each a r₁ (Nat.le_refl _)
  refine r₂.congr ?_
  intro Y L m r
  constructor
  · intro h Z K n x y z t x₀ y₀ z₀
    exact h t x₀ (.refl _) y₀ (.refl _) z₀
  · intro h Z K n x t x₀ T D o y s y₀ R U u z e z₀
    exact h ((t.comp s).comp e) (x₀.pull (s.comp e)) (y₀.pull e) z₀
end Say

namespace Question

theorem sayArrow (a : Form E A i) (b : Form E B j) :
    Able E (line A B) ↔ ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Able L (A ∘ m) → Able L (B ∘ m) :=
  ((States.yes a).send (States.yes b)).now

theorem sayTwo (a : Form E A i) (b : Form E B j) (c : Form E C l) :
    Able E (line A (line B C)) ↔ ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Able L (A ∘ m) → Able L (B ∘ m) → Able L (C ∘ m) := by
  rw [sayArrow a (funSpace b c)]
  constructor
  · intro h Y L m r x y
    exact (h r x).arg (b.wk r) (c.wk r) y
  · intro h Y L m r x
    apply (sayArrow (b.wk r) (c.wk r)).mpr
    intro Z K n s y
    exact h (r.comp s) (x.pull s) y

end Question
end Place

end IIR.Mahlo

end

section
/-! 位置、前进和停止都是对象参数。在给定这三个原字段后，
    要求它们构成小场只是一条小问题，实际换基后的可居性与原 Site 双向相推。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Chart
open Question

def triangle (M : Room X) : Cube X :=
  fun r a b c => M.rel r a b ⟶ M.rel r b c ⟶ M.rel r a c
def preserve (M : Room X) : Grid X :=
  fun r a b => M.rel r a b ⟶ M.stop r a ⟶ M.stop r b
def unitQ (M : Room X) : Question X := nextOne M.pt (fun r a => M.rel r a a)
def triangleQ (M : Room X) : Question X := eachTriple M.pt M.pt M.pt (triangle M)
def preserveQ (M : Room X) : Question X := eachPair M.pt M.pt (preserve M)
def valid (i : Nat) (M : Room X) : Question X := fun L m => Site L i (M.to m)

variable (c : Chart E i M)
include c

theorem askUnit : Say E i (unitQ M) :=
  Say.each c.points (Say.embody (c.passage c.points.drop c.points.var c.points.var)) (.refl)

theorem askTriangle : Say E i (triangleQ M) := by
  apply Say.tripleAt c.points c.points c.points
  intro Y L m x y z r a b d
  exact (funSpace (c.passage r a b)
    (funSpace (c.passage r b d) (c.passage r a d))).level (by simp)

theorem askPreserve : Say E i (preserveQ M) := by
  apply Say.pairAt c.points c.points
  intro Y L m x y r a b
  exact (funSpace (c.passage r a b)
    (funSpace (c.bottom r a) (c.bottom r b))).level (by simp)

theorem askValid : Say E i (valid i M) := by
  refine (c.askUnit.pair (c.askTriangle.pair c.askPreserve)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨u,t,f⟩
    refine ⟨c.pull r,?_,?_,?_⟩
    · intro Z K n x s a
      exact u s a
    · intro Z K n x y z s a b d k h
      let v := r.comp s
      exact ((sayTwo (c.passage v a b) (c.passage v b d) (c.passage v a d)).mp
        (t s a b d)) (.refl _) k h
    · intro Z K n x y s a b k h
      let v := r.comp s
      exact ((sayTwo (c.passage v a b) (c.bottom v a) (c.bottom v b)).mp
        (f s a b)) (.refl _) k h
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro Z K n x s a
      exact h.stay s a
    · intro Z K n x y z s a b d
      let v := r.comp s
      apply (sayTwo (c.passage v a b) (c.passage v b d) (c.passage v a d)).mpr
      intro T F o e
      exact h.chain (s.comp e) (a.pull e) (b.pull e) (d.pull e)
    · intro Z K n x y s a b
      let v := r.comp s
      apply (sayTwo (c.passage v a b) (c.bottom v a) (c.bottom v b)).mpr
      intro T F o e
      exact h.pass (s.comp e) (a.pull e) (b.pull e)

end Chart
end Place

end IIR.Mahlo

end

section
/-! 后件的形成可使用已经得到的前件。对象索引上可以实际取一次新变量，
    然后将这一处得到的码用于所有后续代入。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Say

theorem under (p : Say E i P)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → P L m →
      Say L j (Q.alongMap m)) :
    Say E (max i j) (P.send Q) := by
  obtain ⟨a,h⟩ := p
  let t := h.form
  obtain ⟨b,g⟩ := k t.drop ((h.read t.drop).mp ⟨_,t.var⟩)
  have v := all t (j:=j) (V:=Q.alongMap Prod.fst) ⟨b,g⟩
  refine v.congr ?_
  intro Y L m r
  constructor
  · intro u Z K n s h₀
    obtain ⟨_,f⟩ := (h.read (r.comp s)).mpr h₀
    exact u s f
  · intro u Z K n z s f
    exact u s ((h.read (r.comp s)).mp ⟨_,f⟩)

theorem beside (p : Say E i P)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → P L m →
      Say L j (Q.alongMap m)) :
    Say E (max i j) (P.join Q) := by
  obtain ⟨a,h⟩ := p
  let t := h.form
  obtain ⟨b,g⟩ := k t.drop ((h.read t.drop).mp ⟨_,t.var⟩)
  have v := existsAt t (j:=j) (V:=Q.alongMap Prod.fst) ⟨b,g⟩
  refine v.congr ?_
  intro Y L m r
  constructor
  · rintro ⟨_,u,w⟩
    exact ⟨(h.read r).mp ⟨_,u⟩,w⟩
  · rintro ⟨u,w⟩
    obtain ⟨_,f⟩ := (h.read r).mpr u
    exact ⟨_,f,w⟩

theorem assuming (p : Say E i P) (d : i ≤ j)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → P L m →
      Say L j (Q.alongMap m)) :
    Say E j (P.send Q) := (p.under k).transport (Nat.max_eq_right d)

theorem together (p : Say E i P) (d : i ≤ j)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → P L m →
      Say L j (Q.alongMap m)) :
    Say E j (P.join Q) := (p.beside k).transport (Nat.max_eq_right d)

variable {V : Question (X × Term)}

end Say
end Place

end IIR.Mahlo

end

section
/-! 把小场本身作可变输入与输出。三个原字段按顺序给出，
    最后一束证据保证解码后是真正的小场。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Terrain

def build (A f g : Obj X) : Room X :=
  ⟨A,fun q x y => f q ⬝ x ⬝ y,fun q x => g q ⬝ x⟩

structure Fields (E : Base X) (i : Nat) (A f g : Obj X) : Prop where
  domain : Form E A i
  steps : TermAt E f (line A (family i A))
  stops : TermAt E g (family i A)

namespace Fields

theorem pull (q : Fields E i A f g) (r : Arrow L E m) :
    Fields L i (A ∘ m) (f ∘ m) (g ∘ m) :=
  ⟨q.domain.wk r,q.steps.pull r,q.stops.pull r⟩

theorem unpack (q : Fields E i A f g) : Chart E i (build A f g) := by
  refine ⟨q.domain,?_,?_⟩
  · intro Y L m x y r a b
    let p := q.pull r
    exact mapType p.domain (use p.domain (famTy p.domain) p.steps a) b
  · intro Y L m x r a
    let p := q.pull r
    exact mapType p.domain p.stops a
end Fields

def route (i : Nat) (A : Obj X) := line A (family i A)
theorem routed (a : Form E A i) : Form E (route i A) (i+1) :=
  (funSpace a (famTy a)).level (Nat.max_eq_right (Nat.le_succ _))

abbrev Test (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Obj Y → Prop

def closeAt (R : Test X) (m : Y → X) (A f g : Obj Y) : Question Y :=
  fun K n => R K (m ∘ n) (A ∘ n) (f ∘ n) (g ∘ n)

def lastSlot (R : Test X) : Question (((X × Term) × Term) × Term) :=
  fun L m => R L (fun t => (m t).1.1.1) (fun t => (m t).1.1.2)
    (fun t => (m t).1.2) (fun t => (m t).2)

def perField (i : Nat) (R : Test X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {A f g : Obj Z},
    Arrow K L n → Fields K i A f g → R K (m ∘ n) A f g

def withField (i : Nat) (R : Test X) : Question X := fun L m =>
  ∃ A f g, Fields L i A f g ∧ R L m A f g

variable {R : Test X}

def Check (E : Base X) (i j : Nat) (R : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {A f g : Obj Y},
    Arrow L E m → Fields L i A f g → Say L j (closeAt R m A f g)

theorem perFieldAt (k : Check E i (i+1) R) :
    Say E (i+1) (perField i R) := by
  let c := univ E i
  let d := routed c.var
  let e := famTy (c.var.pull d.drop)
  have q : Say e.bind (i+1) (lastSlot R) := k ((c.drop.comp d.drop).comp e.drop)
    ⟨(c.var.pull d.drop).pull e.drop,d.var.pull e.drop,e.var⟩
  have u := Say.each c (Say.each d (Say.each e q (.refl)) (.refl)) (.refl)
  refine u.congr ?_
  intro Y L m r
  constructor
  · intro h Z K n A f g s a
    exact h s a.domain (.refl _) a.steps (.refl _) a.stops
  · intro h Z K n A s a T D l f t b V U j g o c₀
    exact h ((s.comp t).comp o) ⟨a.pull (t.comp o),b.pull o,c₀⟩

theorem withFieldAt (k : Check E i (i+1) R) :
    Say E (i+1) (withField i R) := by
  let c := univ E i
  let d := routed c.var
  let e := famTy (c.var.pull d.drop)
  have q : Say e.bind (i+1) (lastSlot R) := k ((c.drop.comp d.drop).comp e.drop)
    ⟨(c.var.pull d.drop).pull e.drop,d.var.pull e.drop,e.var⟩
  have u := Say.reply c (Say.reply d (Say.reply e q (.refl)) (.refl)) (.refl)
  refine u.congr ?_
  intro Y L m r
  constructor
  · rintro ⟨A,a,f,b,g,c₀,k₀⟩
    exact ⟨A,f,g,⟨a,b,c₀⟩,k₀⟩
  · rintro ⟨A,f,g,a,k₀⟩
    exact ⟨A,a.domain,f,a.steps,g,a.stops,k₀⟩
end Terrain
end Place

end IIR.Mahlo

end

section
/-! 从有原始坐标的场到对场量化的对象语句。
    场的全称面向所有后续换基，存在给出全部三个坐标和当前已校验的前件。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Terrain

abbrev Probe (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Room Y → Prop

def ready (F : Probe X) (m : Y → X) (S : Room Y) : Question Y :=
  fun K n => F K (m ∘ n) (S.to n)

def every (i : Nat) (F : Probe X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {A f g : Obj Z},
    Arrow K L n → Fields K i A f g → Site K i (build A f g) →
      F K (m ∘ n) (build A f g)

def pick (i : Nat) (F : Probe X) : Question X := fun L m =>
  ∃ A f g, Fields L i A f g ∧ Site L i (build A f g) ∧ F L m (build A f g)

def guarded (i : Nat) (F : Probe X) : Test X := fun L m A f g =>
  (Question.send (Chart.valid i (build A f g)) (ready F m (build A f g))) L id

def certified (i : Nat) (F : Probe X) : Test X :=
  fun L m A f g => Site L i (build A f g) ∧ F L m (build A f g)

variable {F : Probe X}
def Tests (E : Base X) (i : Nat) (F : Probe X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {A f g : Obj Y}, Arrow L E m →
    Fields L i A f g → Site L i (build A f g) → Say L (i+1) (ready F m (build A f g))

theorem everyAt (t : Tests E i F) : Say E (i+1) (every i F) := by
  have p : Check E i (i+1) (guarded i F) := by
    intro Y L m A f g r h
    apply Say.assuming (Q:=ready F m (build A f g)) h.unpack.askValid (Nat.le_succ i)
    intro Z K n s c
    exact t (r.comp s) (h.pull s) c
  refine (perFieldAt p).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n A f g s a c
    exact h s a (.refl _) c
  · intro h Z K n A f g s a T D l e c
    exact h (s.comp e) (a.pull e) c

theorem pickAt (t : Tests E i F) : Say E (i+1) (pick i F) := by
  have p : Check E i (i+1) (certified i F) := by
    intro Y L m A f g r h
    apply Say.together (Q:=ready F m (build A f g)) h.unpack.askValid (Nat.le_succ i)
    intro Z K n s c
    exact t (r.comp s) (h.pull s) c
  exact withFieldAt p

end Terrain
end Place

end IIR.Mahlo

end

section
/-! 从一个小场到另一个小场的实际投影也可由原判断询问。
    标注在语义映射旁的对象行使新位上的旧位成为实际项。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Question

def eval (u : Obj X) : Row X := fun q x => u q ⬝ x

def tracks (M N : Room X) (π : Row X) : Question X :=
  eachPair N.pt N.pt fun q x y => N.rel q x y ⟶ M.rel q (π q x) (π q y)
def ends (M N : Room X) (π : Row X) : Question X :=
  nextOne N.pt fun q x => M.stop q (π q x) ⟶ N.stop q x
def validView (i : Nat) (M N : Room X) (π : Row X) : Question X :=
  fun L m => View L i i (M.to m) (N.to m) (π ∘ m)
def MapTo (E : Base X) (M N : Room X) (π : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y},
    Arrow L E m → Here L (N.to m) u → Here L (M.to m) (atW (π ∘ m) u)

theorem MapTo.pull (p : MapTo E M N π) (r : Arrow L E m) :
    MapTo L (M.to m) (N.to m) (π ∘ m) := fun e h => p (r.comp e) h

variable (s : Site E i M) (t : Site E i N)
include s t

theorem byLine (h : TermAt E f (line N.pt M.pt)) : MapTo E M N (eval f) :=
  fun e a => use (t.points.wk e) (s.points.wk e) (h.pull e) a

variable (p : MapTo E M N π)
include p

theorem askTracks : Say E i (tracks M N π) := by
  apply Say.pairAt t.points t.points
  intro Y L m x y e h k
  exact (funSpace (t.passage e h k) (s.passage e (p e h) (p e k))).level (Nat.max_self _)

theorem askEnds : Say E i (ends M N π) := by
  let a := t.points
  let b := (funSpace (s.bottom a.drop (p a.drop a.var)) (t.bottom a.drop a.var)).level
    (Nat.max_self _)
  exact Say.each a (Say.embody b) (.refl)

theorem askView : Say E i (validView i M N π) := by
  refine ((askTracks s t p).pair (askEnds s t p)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨a,b⟩
    refine ⟨s.pull r,t.pull r,p.pull r,?_,?_⟩
    · intro Z K n x y d x₀ y₀ k
      let e := r.comp d
      exact (a d x₀ y₀).arg (t.passage e x₀ y₀) (s.passage e (p e x₀) (p e y₀)) k
    · intro Z K n x d x₀ k
      let e := r.comp d
      exact (b d x₀).arg (s.bottom e (p e x₀)) (t.bottom e x₀) k
  · intro h
    constructor
    · intro Z K n x y d x₀ y₀
      let e := r.comp d
      apply (sayArrow (t.passage e x₀ y₀) (s.passage e (p e x₀) (p e y₀))).mpr
      intro T D a j
      exact h.future (d.comp j) (x₀.pull j) (y₀.pull j)
    · intro Z K n x d x₀
      let e := r.comp d
      apply (sayArrow (s.bottom e (p e x₀)) (t.bottom e x₀)).mpr
      intro T D a j
      exact h.finish (d.comp j) (x₀.pull j)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 额外的一族覆盖。一条覆盖只要求在有反例位置的情况下，
    能把所有未来命中这种覆盖者的终止送回原位。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Question

structure Cases (X : Type) where
  ix : Obj X
  hits : Grid X

def Cases.to (C : Cases X) (m : Y → X) : Cases Y := ⟨C.ix ∘ m,C.hits ∘ m⟩
def cases (A f : Obj X) : Cases X := ⟨A,fun q a x => f q ⬝ a ⬝ x⟩
variable {c d : Cases X}

structure Registry (E : Base X) (i : Nat) (M : Room X) (c : Cases X) : Prop where
  bearing : Form E c.ix i
  prices : ∀ {Y : Type} {L : Base Y} {m : Y → X} {k x : Obj Y},
    Arrow L E m → TermAt L k (c.ix ∘ m) → Here L (M.to m) x →
    Form L (cell (c.hits ∘ m) k x) i

def Founded (E : Base X) (M : Room X) (c : Cases X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {k x : Obj Y},
    Arrow L E m → TermAt L k (c.ix ∘ m) → Here L (M.to m) x →
    Has L (no (M.to m) (right (c.hits ∘ m) k)) x → Halt L (M.to m) x

theorem Registry.pull (e : Registry E i M c) (r : Arrow L E m) :
    Registry L i (M.to m) (c.to m) :=
  ⟨e.bearing.wk r,fun f => e.prices (r.comp f)⟩

theorem Registry.fits (e : Registry E i M c) (u₀ : TermAt E u c.ix) :
    Fits E M i (right c.hits u) := by
  intro Y L m x r x₀
  exact e.prices r (u₀.pull r) x₀

theorem Founded.pull (e : Founded E M c) (r : Arrow L E m) :
    Founded L (M.to m) (c.to m) := fun f => e (r.comp f)

theorem recorded (s : Site E i M) (h : Form E A i)
    (u₀ : TermAt E f (line A (family i M.pt))) : Registry E i M (cases A f) := by
  refine ⟨h,?_⟩
  intro Y L m k x r a b
  exact mapType (s.points.wk r) (use (h.wk r) (famTy (s.points.wk r)) (u₀.pull r) a) b

def demand (M : Room X) (c : Cases X) : Grid X :=
  fun q k x => no M (fun v => c.hits v k) q x ⟶ M.stop q x

def law (M : Room X) (c : Cases X) : Question X := fun L m => Founded L (M.to m) (c.to m)

theorem askCover (s : Site E i M) (e : Registry E i M c) : Say E i (law M c) := by
  have p : Say E i (eachPair c.ix M.pt (demand M c)) := by
    apply Say.pairAt e.bearing s.points
    intro Y L m k x r k₀ x₀
    let t := (s.pull r).fitsNo ((e.pull r).fits k₀)
    exact (funSpace (t.use x₀) (s.bottom r x₀)).level (by simp)
  refine p.congr ?_
  intro Y L m r
  constructor
  · intro h Z K n k x a k₀ x₀
    let b := r.comp a
    let t := (s.pull b).fitsNo ((e.pull b).fits k₀)
    exact (h a k₀ x₀).arg (t.use x₀) (s.bottom b x₀)
  · intro h Z K n k x a k₀ x₀
    let b := r.comp a
    let t := (s.pull b).fitsNo ((e.pull b).fits k₀)
    apply (sayArrow (t.use x₀) (s.bottom b x₀)).mpr
    intro T D u j
    exact h (a.comp j) (k₀.pull j) (x₀.pull j)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 对每条旧覆盖索取一条新覆盖。实际下放时可以由新指标和新位置
    取回原命中，严格区分新指标的选择和以后所有位置的核验。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Question

variable {c d : Cases X}

def Hand (E : Base X) (N : Room X) (c d : Cases X) (π : Row X) (x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (N.to m) v → Able L (cell (d.hits ∘ m) (y ∘ m) v) →
      Able L (cell (c.hits ∘ m) (x ∘ m) (atW (π ∘ m) v))

def Carry (E : Base X) (N : Room X) (c d : Cases X) (π : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (c.ix ∘ m) →
    ∃ y, TermAt L y (d.ix ∘ m) ∧ Hand L (N.to m) (c.to m) (d.to m) (π ∘ m) x y

def handover (N : Room X) (c d : Cases X) (π : Row X) (x y : Obj X) : Question X :=
  fun L m => Hand L (N.to m) (c.to m) (d.to m) (π ∘ m) (x ∘ m) (y ∘ m)

def carried (N : Room X) (c d : Cases X) (π : Row X) : Question X :=
  fun L m => Carry L (N.to m) (c.to m) (d.to m) (π ∘ m)

theorem Carry.pull (q : Carry E N c d π) (r : Arrow L E m) :
    Carry L (N.to m) (c.to m) (d.to m) (π ∘ m) := fun e => q (r.comp e)

theorem Carry.identity : Carry E N c c (fun _ a => a) :=
  fun _ h => ⟨_,h,fun _ _ k => k⟩

theorem Carry.seq {b : Cases X} (p : Carry E N c d π) (q : Carry E S d b σ)
    (f : MapTo E N S σ) : Carry E S c b (raw σ π) := by
  intro Y L m x r h
  obtain ⟨y,k,v⟩ := p r h
  obtain ⟨z,j,w⟩ := q r k
  refine ⟨z,j,?_⟩
  intro Z K n u e e₀ a
  exact v e (f (r.comp e) e₀) (w e e₀ a)

theorem askHand (t : Site E i N) (c₀ : Registry E i M c)
    (d₀ : Registry E i N d) (p : MapTo E M N π)
    (x₀ : TermAt E x c.ix) (y₀ : TermAt E y d.ix) :
    Say E i (handover N c d π x y) := by
  let k := t.points
  let u := d₀.prices k.drop (y₀.pull k.drop) k.var
  let v := c₀.prices k.drop (x₀.pull k.drop) (p k.drop k.var)
  let h := Say.each k (Say.embody ((funSpace u v).level (Nat.max_self _))) (.refl)
  refine h.congr ?_
  intro Y L m r
  constructor
  · intro g Z K n w e w₀
    let a := r.comp e
    exact (g e w₀).arg (d₀.prices a (y₀.pull a) w₀)
      (c₀.prices a (x₀.pull a) (p a w₀))
  · intro g Z K n w e w₀
    let a := r.comp e
    apply (sayArrow (d₀.prices a (y₀.pull a) w₀)
      (c₀.prices a (x₀.pull a) (p a w₀))).mpr
    intro T D o j
    exact g (e.comp j) (w₀.pull j)

theorem askCarry (t : Site E i N) (c₀ : Registry E i M c)
    (d₀ : Registry E i N d) (p : MapTo E M N π) :
    Say E i (carried N c d π) := by
  let u := c₀.bearing
  let v := d₀.bearing.wk u.drop
  let e := u.drop.comp v.drop
  let h := askHand (t.pull e) (c₀.pull e) (d₀.pull e) (p.pull e)
    (u.var.pull v.drop) v.var
  exact Say.each u (Say.reply v h (.refl)) (.refl)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 小场及其已付的覆盖。投影登记所有旧覆盖，截面只保位置和终止。
    截面再投影只要求前后位置双向可达，不要求函数等价。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey

structure Field (X : Type) where
  room : Room X
  cases : Cases X

def Field.to (a : Field X) (m : Y → X) : Field Y :=
  ⟨a.room.to m,a.cases.to m⟩

variable {a d e : Field X}

structure InOrder (E : Base X) (i : Nat) (a : Field X) : Prop where
  site : Site E i a.room
  quoted : Registry E i a.room a.cases
  dense : Founded E a.room a.cases

theorem InOrder.pull (s : InOrder E i a) (r : Arrow L E m) : InOrder L i (a.to m) :=
  ⟨s.site.pull r,s.quoted.pull r,Founded.pull s.dense r⟩

structure Projection (E : Base X) (i : Nat) (a d : Field X) (π : Row X) : Prop where
  src : InOrder E i a
  dst : InOrder E i d
  view : View E i i a.room d.room π
  passage : Carry E d.room a.cases d.cases π

namespace Projection
theorem pull (p : Projection E i a d π) (r : Arrow L E m) :
    Projection L i (a.to m) (d.to m) (π ∘ m) :=
  ⟨p.src.pull r,p.dst.pull r,p.view.pull r,Carry.pull p.passage r⟩

theorem unit (s : InOrder E i a) : Projection E i a a (fun _ x => x) :=
  ⟨s,s,⟨s.site,s.site,fun _ h => h,fun _ _ _ h => h,fun _ _ h => h⟩,Carry.identity⟩

theorem compose (p : Projection E i a d π) (q : Projection E i d e σ) :
    Projection E i a e (raw σ π) :=
  ⟨p.src,q.dst,⟨p.src.site,q.dst.site,fun r a => p.view.maps r (q.view.maps r a),
    fun r a b h => p.view.future r (q.view.maps r a) (q.view.maps r b)
      (q.view.future r a b h),
    fun r a h => q.view.finish r a (p.view.finish r (q.view.maps r a) h)⟩,
    Carry.seq p.passage q.passage q.view.maps⟩

def valid (i : Nat) (a d : Field X) (π : Row X) : Question X :=
  fun L m => Projection L i (a.to m) (d.to m) (π ∘ m)

theorem ask (s : InOrder E i a) (t : InOrder E i d) (p : MapTo E a.room d.room π) :
    Say E i (valid i a d π) := by
  refine ((askView s.site t.site p).pair (askCarry t.site s.quoted t.quoted p)).congr ?_
  intro Y L m r
  exact ⟨fun q => ⟨s.pull r,t.pull r,q.1,q.2⟩,fun q => ⟨q.view,q.passage⟩⟩
end Projection

def Subsequent (E : Base X) (M N : Room X) (π σ : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
   Here L (N.to m) x → Way L (M.to m) (atW (π ∘ m) x) (atW (σ ∘ m) x)

structure Parallel (E : Base X) (M N : Room X) (π σ : Row X) : Prop where
  forward : Subsequent E M N π σ
  backward : Subsequent E M N σ π

theorem Parallel.pull (p : Parallel E M N π σ) (r : Arrow L E m) :
    Parallel L (M.to m) (N.to m) (π ∘ m) (σ ∘ m) :=
  ⟨fun t => p.forward (r.comp t),fun t => p.backward (r.comp t)⟩

theorem saySubsequent (s : Site E i M) (t : Site E i N)
    (p : MapTo E M N π) (q : MapTo E M N σ) :
    Say E i (fun L m => Subsequent L (M.to m) (N.to m) (π ∘ m) (σ ∘ m)) := by
  let b := t.points
  let l := s.passage b.drop (p b.drop b.var) (q b.drop b.var)
  exact Say.each b (Say.embody l) (Nat.le_refl _)

theorem sayParallel (s : Site E i M) (t : Site E i N)
    (p : MapTo E M N π) (q : MapTo E M N σ) :
    Say E i (fun L m => Parallel L (M.to m) (N.to m) (π ∘ m) (σ ∘ m)) := by
  refine ((saySubsequent s t p q).pair (saySubsequent s t q p)).congr ?_
  intro Y L m r
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.forward,h.backward⟩⟩

structure Enlarges (E : Base X) (i : Nat) (a d : Field X) (π σ : Row X) : Prop where
  down : Projection E i a d π
  start : View E i i d.room a.room σ
  back : Parallel E a.room a.room (raw σ π) (fun _ x => x)

namespace Enlarges
theorem pull (p : Enlarges E i a d π σ) (r : Arrow L E m) :
    Enlarges L i (a.to m) (d.to m) (π ∘ m) (σ ∘ m) :=
  ⟨p.down.pull r,p.start.pull r,p.back.pull r⟩

theorem refl (s : InOrder E i a) : Enlarges E i a a (fun _ x => x) (fun _ x => x) :=
  ⟨.unit s,(Projection.unit s).view,⟨s.site.stay,s.site.stay⟩⟩

theorem ask (s : InOrder E i a) (t : InOrder E i d)
    (p : MapTo E a.room d.room π) (q : MapTo E d.room a.room σ) :
    Say E i (fun L m => Enlarges L i (a.to m) (d.to m) (π ∘ m) (σ ∘ m)) := by
  have c : MapTo E a.room a.room (raw σ π) := fun r h => p r (q r h)
  have r₀ : MapTo E a.room a.room (fun _ x => x) := fun _ h => h
  have g := sayParallel s.site s.site c r₀
  refine ((Projection.ask s t p).pair ((askView t.site s.site q).pair g)).congr ?_
  intro Y L m r
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.down,h.start,h.back⟩⟩
end Enlarges
end Survey
end Place

end IIR.Mahlo

end
