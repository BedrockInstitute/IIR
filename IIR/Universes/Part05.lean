import IIR.Universes.Part04

set_option autoImplicit false

section
/-! 开放动机 P 和 W 通常的归纳步。位置族与归纳结论可处不同层。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

def expect (B a b P : Obj X) := expected (act B a) P b
def goal (i : Nat) (A B P a b : Obj X) := act P (sup i A B a b)
def instanceAt (i : Nat) (A B P a b : Obj X) :=
  line (expect B a b P) (goal i A B P a b)
def onBranch (i : Nat) (A B P a : Obj X) :=
  prod (branch i A B a) (instanceAt i (next A) (next B) (next P) (next a) Prod.snd)
def rule (i : Nat) (A B P : Obj X) :=
  prod A (onBranch i (next A) (next B) (next P) Prod.snd)

structure Study (E : Base X) (i l : Nat) (A B P : Obj X) : Prop
    extends FamilyOf E i A B where
  motive : TermAt E P (family l (treeOf i A B))

namespace Study
variable (c₀ : Study E i l A B P)
include c₀
local notation "Tree" => treeOf i A B
local notation "Aux" => decoding i A B

theorem pull {m : Y → X} (r : Arrow L E m) :
    Study L i l (A ∘ m) (B ∘ m) (P ∘ m) :=
  ⟨c₀.toFamilyOf.pull r,c₀.motive.pull r⟩

theorem fold : Induction E (stub i).r (hold (unit 0)) (hold (unit 0))
    (roots i A B) P l :=
  (plain E i).byMotive c₀.fixed c₀.motive
theorem panel : Principal E i l Tree Aux P := c₀.fold.toMotive

theorem inst (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    Form E (instanceAt i A B P a b) (max i l) := by
  let h := expectedType c₀.panel (c₀.field n) v₀
  let k₀ := mapType c₀.tree c₀.motive (c₀.cons n v₀)
  exact (funSpace h k₀).level (by simp)

theorem localType (n : TermAt E a A) :
    Form E (onBranch i A B P a) (max i l) := by
  let h := c₀.domain n
  let q := (c₀.pull h.drop).inst (n.pull h.drop) h.var
  exact (makePi h q).level (Nat.max_eq_right (Nat.le_max_left ..))

theorem method (w : TermAt E f (rule i A B P))
    (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    TermAt E (app₂ f a b) (instanceAt i A B P a b) := by
  let h := c₀.base
  let g₀ := applyTerm h ((c₀.pull h.drop).localType h.var) w n
  let d₀ := c₀.domain n
  let q := (c₀.pull d₀.drop).inst (n.pull d₀.drop) d₀.var
  exact applyTerm d₀ q g₀ v₀

theorem invoke (w : TermAt E f (rule i A B P))
    (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a))
    (t₀ : TermAt E x (expect B a b P)) :
    TermAt E (app₃ f a b x) (goal i A B P a b) :=
  use (expectedType c₀.panel (c₀.field n) v₀)
    (mapType c₀.tree c₀.motive (c₀.cons n v₀)) (c₀.method w n v₀) t₀
end Study
end Grove

end IIR.Mahlo

end

section
/-! 一般 W 步法接收原始 IH，先取联立分枝函数，再作用原步法。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

def trace (i l : Nat) (A B P x : Obj X) :=
  requirement i l (treeOf i A B) (decoding i A B) P (roots i A B) x
def evalAt (i l : Nat) (A B P g x : Obj X) :=
  call i l (treeOf i A B) (decoding i A B) P g (roots i A B) x
def projected (i l : Nat) (A B P a b t : Obj X) :=
  projectAtField i l (treeOf i A B) (decoding i A B) P (act B a) (cover i A B a b) t
def adapt (i l : Nat) (A B P f a b : Obj X) :=
  abs (app₃ (next f) (next a) (next b)
    (projected i l (next A) (next B) (next P) (next a) (next b) Prod.snd))
def process (i l : Nat) (A B P x : Obj X) :=
  line (trace i l A B P x) (act P (roll i A B x))

namespace Study
variable (c₀ : Study E i l A B P)
include c₀
local notation "Tree" => treeOf i A B

theorem traceType (s : TermAt E x (cargo i A B)) :
    Form E (trace i l A B P x) (max i l) := needed c₀.panel c₀.fixed s
theorem localProcess (s : TermAt E x (cargo i A B)) :
    Form E (process i l A B P x) (max i l) :=
  c₀.fold.methodType (Script.sole _ _) s

section
variable (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a))
include n v₀
theorem projectTrace (z₀ : TermAt E x (trace i l A B P (make i A B a b))) :
    TermAt E (projected i l A B P a b x) (expect B a b P) :=
  prompt c₀.panel (c₀.field n) v₀ (z₀.conv (firstTrace c₀.panel c₀.base c₀.fibers n v₀))

theorem adaptWell (w : TermAt E f (rule i A B P)) :
    TermAt E (adapt i l A B P f a b) (process i l A B P (make i A B a b)) := by
  let h := c₀.traceType (c₀.packed n v₀)
  let r := h.drop
  let q := c₀.pull r
  let z₀ := q.projectTrace (n.pull r) (v₀.pull r) h.var
  let y₀ := q.invoke (w.pull r) (n.pull r) (v₀.pull r) z₀
  exact funLam h (mapType c₀.tree c₀.motive (c₀.cons n v₀)) y₀

theorem openStep (w : TermAt E f (rule i A B P)) (y₀ : TermAt E g (sectionOf Tree P)) :
    EqAt E (act (adapt i l A B P f a b) (evalAt i l A B P g (make i A B a b)))
      (app₃ f a b (moves g b)) (goal i A B P a b) := by
  let z₀ := c₀.packed n v₀
  let h := c₀.traceType z₀
  let r := h.drop
  let q := c₀.pull r
  let u₀ := q.projectTrace (n.pull r) (v₀.pull r) h.var
  let t₀ := q.invoke (w.pull r) (n.pull r) (v₀.pull r) u₀
  let k₀ := used c₀.panel y₀ c₀.fixed z₀
  let d₀ := mapType c₀.tree c₀.motive (c₀.cons n v₀)
  let c := beta h (d₀.wk r) t₀ k₀
  let f₀ := k₀.conv (firstTrace c₀.panel c₀.base c₀.fibers n v₀)
  let e₀ := response c₀.panel (c₀.field n) v₀ y₀ f₀
    (moveFirst c₀.panel c₀.base c₀.fibers n v₀ y₀)
  let a₀ := expectedType c₀.panel (c₀.field n) v₀
  exact c.thenEq (arrowEq a₀ d₀ (c₀.method w n v₀).same (c₀.projectTrace n v₀ k₀) e₀)
end
end Study
end Grove

end IIR.Mahlo

end

section
/-! W 的依赖消去及开放 β。索引层 i 与目标层 l 均可任取外部自然数。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

def need (i l : Nat) (A B P : Obj X) :=
  process i l (next A) (next B) (next P) Prod.snd
def adapted (i l : Nat) (A B P f : Obj X) :=
  adapt i l (again A) (again B) (again P) (again f) (next Prod.snd) Prod.snd
def worker (i l : Nat) (A B P f : Obj X) :=
  abs (reduced i A B (adapted i l A B P f))
def induct (i l : Nat) (A B P f : Obj X) :=
  byInduction (stub i).r l (hold (unit 0)) (hold (unit 0)) (roots i A B) P
    (worker i l A B P f)

namespace Study
variable (c₀ : Study E i l A B P)
include c₀
local notation "Tree" => treeOf i A B

theorem needType : Form c₀.incoming.bind (need i l A B P) (max i l) :=
  (c₀.pull c₀.incoming.drop).localProcess c₀.incoming.var

variable (w : TermAt E f (rule i A B P))
include w

theorem prepared :
    TermAt c₀.second.bind (adapted i l A B P f)
      (need i l A B P ∘ arranged i A B) := by
  let h := c₀.second.drop
  let r := c₀.base.drop.comp h
  exact (c₀.pull r).adaptWell (c₀.base.var.pull h) c₀.second.var (w.pull r)
theorem workerType :
    TermAt E (worker i l A B P f) (prod (cargo i A B) (need i l A B P)) :=
  lambda c₀.incoming c₀.needType (c₀.extract c₀.needType (c₀.prepared w))
theorem elim : TermAt E (induct i l A B P f) (sectionOf Tree P) :=
  c₀.fold.eliminate (c₀.workerType w)
theorem apply (v₀ : TermAt E x Tree) :
    TermAt E (act (induct i l A B P f) x) (act P x) :=
  c₀.panel.get (c₀.elim w) (Script.sole _ _) v₀

theorem compute (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    EqAt E (act (induct i l A B P f) (sup i A B a b))
      (app₃ f a b (moves (induct i l A B P f) b)) (act P (sup i A B a b)) := by
  let x₀ := c₀.packed n v₀
  let r := c₀.elim w
  let z₀ := used c₀.panel r c₀.fixed x₀
  let a₀ := c₀.fold.compute (c₀.workerType w) (Script.sole _ _) x₀
  let t₀ := c₀.reducing c₀.needType (c₀.prepared w) n v₀
  let o := mapType c₀.tree c₀.motive (c₀.cons n v₀)
  let h := arrowEq (c₀.traceType x₀) o t₀ z₀ z₀.same
  exact (a₀.thenEq h).thenEq (c₀.openStep n v₀ w r)
end Study
end Grove

end IIR.Mahlo

end

section
/-! 对任一小的带终止前序，在原 Deriv 推导里读出逐位置的蕴涵与相对否定。
    固定的对象表达式可在任意显式代入后使用。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

abbrev Row (X : Type) := X → Term → Term
abbrev Grid (X : Type) := X → Term → Term → Term

def atW (P : Row X) (w : Obj X) : Obj X := fun q => P q (w q)
def right (G : Grid X) (w : Obj X) : Row X := fun q => G q (w q)
def cell (G : Grid X) (u v : Obj X) : Obj X := atW (right G u) v
structure Room (X : Type) where
  pt : Obj X
  rel : Grid X
  stop : Row X

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}

def Room.to (S : Room X) (m : Y → X) : Room Y :=
  ⟨S.pt ∘ m,S.rel ∘ m,S.stop ∘ m⟩

abbrev Here (E : Base X) (S : Room X) (w : Obj X) := TermAt E w S.pt
abbrev Has (E : Base X) (P : Row X) (w : Obj X) := Able E (atW P w)
abbrev Way (E : Base X) (S : Room X) (x y : Obj X) := Has E (right S.rel x) y
abbrev Halt (E : Base X) (S : Room X) (x : Obj X) := Has E S.stop x
structure Chart (E : Base X) (i : Nat) (S : Room X) : Prop where
  points : Form E S.pt i
  passage : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Here L (S.to m) v → Form L (cell (S.rel ∘ m) u v) i
  bottom : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Form L (atW (S.stop ∘ m) u) i

structure Site (E : Base X) (i : Nat) (S : Room X) : Prop extends Chart E i S where
  stay : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Way L (S.to m) u u
  chain : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v w : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Here L (S.to m) v → Here L (S.to m) w →
    Way L (S.to m) u v → Way L (S.to m) v w → Way L (S.to m) u w
  pass : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Here L (S.to m) v →
    Way L (S.to m) u v → Halt L (S.to m) u → Halt L (S.to m) v

theorem Chart.pull (s : Chart E i R₀) (r : Arrow L E m) : Chart L i (R₀.to m) :=
  ⟨s.points.wk r,fun a₀ => s.passage (r.comp a₀),fun a₀ => s.bottom (r.comp a₀)⟩
theorem Site.pull (s : Site E i R₀) (r : Arrow L E m) : Site L i (R₀.to m) :=
  ⟨s.toChart.pull r,fun a₀ => s.stay (r.comp a₀),fun a₀ => s.chain (r.comp a₀),
    fun a₀ => s.pass (r.comp a₀)⟩

def Fits (E : Base X) (S : Room X) (j : Nat) (P : Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w : Obj Y⦄, Arrow L E m →
  Here L (S.to m) w → Form L (atW (P ∘ m) w) j

theorem Fits.pull (f₀ : Fits E R₀ j P) (r : Arrow L E m) :
    Fits L (R₀.to m) j (P ∘ m) :=
  fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ a₀ => f₀ (r.comp a₀)

theorem Fits.use (f₀ : Fits E R₀ j P) (p : Here E R₀ w) : Form E (atW P w) j :=
  f₀ (Arrow.refl E) p

def no (S : Room X) (P : Row X) : Row X :=
  fun q w => pi (S.pt q) fun v => S.rel q w v ⟶ P q v ⟶ S.stop q v

def localAt (S : Room X) (P : Row X) (w : Obj X) : Family X :=
  line (cell (S.rel ∘ Prod.fst) (next w) Prod.snd)
    (line (atW (P ∘ Prod.fst) Prod.snd) (atW (S.stop ∘ Prod.fst) Prod.snd))

theorem Chart.inner (s : Chart E i R₀) (h : Fits E R₀ j P)
    (p : Here E R₀ w) (v₀ : Here E R₀ v) :
    Form E (line (cell R₀.rel w v) (line (atW P v) (atW R₀.stop v))) (max i j) :=
  (funSpace (s.passage (Arrow.refl E) p v₀)
    (funSpace (h.use v₀) (s.bottom (Arrow.refl E) v₀))).level (by omega)

theorem Chart.atNext (s : Chart E i R₀) (h : Fits E R₀ j P)
    (p : Here E R₀ w) :
    Form s.points.bind (localAt R₀ P w) (max i j) :=
  (s.pull s.points.drop).inner (h.pull s.points.drop) (p.pull s.points.drop) s.points.var

theorem Chart.fitsNo (s : Chart E i R₀) (h : Fits E R₀ j P) :
    Fits E R₀ (max i j) (no R₀ P) := by
  intro Y L m v r p
  let g := s.pull r
  exact (makePi g.points (g.atNext (h.pull r) p)).level (by omega)

theorem Chart.refute (s : Chart E i R₀) (h : Fits E R₀ j P)
    (p : Here E R₀ w) (a₀ : Has E (no R₀ P) w)
    (v₀ : Here E R₀ v) (u₀ : Way E R₀ w v) (b₀ : Has E P v) : Halt E R₀ v := by
  let b₁ := s.bottom (Arrow.refl E) v₀
  let l₀ := h.use v₀
  let t₀ := Able.atPoint s.points (s.atNext h p) a₀ v₀
  exact (Able.arg t₀ (s.passage (Arrow.refl E) p v₀) (funSpace l₀ b₁) u₀).arg l₀ b₁ b₀
end Place

end IIR.Mahlo

end

section
/-! 把任意后续语境、任意未来位置上的停机证据抽成对象的相对否定项。
    同一观察点上的双重否定也可按其实际成立的时刻使用。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}

theorem assumeAt (h : Form E A i) (q : Form E B j)
    (v₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Able L (A ∘ m) → Able L (B ∘ m)) : Able E (line A B) :=
  Able.abstract h q (v₀ h.drop ⟨_,h.var⟩)

theorem Chart.dismiss (s : Chart E i R₀) (h : Fits E R₀ j P) (p : Here E R₀ w)
    (a₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v →
      Has L (P ∘ m) v → Halt L (R₀.to m) v) :
    Has E (no R₀ P) w := by
  let q := s.points
  let e := s.passage q.drop (p.pull q.drop) q.var
  let a := h q.drop q.var
  let b := s.bottom q.drop q.var
  refine Able.all q (s.atNext h p) (assumeAt e (funSpace a b) ?_)
  intro Y L m r n
  refine assumeAt (a.wk r) (b.wk r) ?_
  intro Z K e' u v
  exact a₀ (q.drop.comp (r.comp u)) (q.var.pull (r.comp u)) (n.pull u) v

theorem Site.against (s : Site E i R₀) (h : Fits E R₀ j P) (p : Here E R₀ w)
    (a₀ : Has E (no R₀ P) w) (q : Has E P w) : Halt E R₀ w :=
  s.refute h p a₀ p (s.stay (Arrow.refl E) p) q

def Travels (E : Base X) (S : Room X) (P : Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v w : Obj Y⦄,
    Arrow L E m → Here L (S.to m) v → Here L (S.to m) w →
    Way L (S.to m) v w → Has L (P ∘ m) v → Has L (P ∘ m) w

theorem Travels.pull (h : Travels E R₀ P) (r : Arrow L E m) :
    Travels L (R₀.to m) (P ∘ m) := fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ a₀ => h (r.comp a₀)

theorem Site.goNo (s : Site E i R₀) (h : Fits E R₀ j P) :
    Travels E R₀ (no R₀ P) := by
  intro Y L m v w r p q l a
  refine (s.pull r).dismiss (h.pull r) q ?_
  intro Z K n u b₀ q₀ e₀ z₀
  exact (s.pull (r.comp b₀)).refute (h.pull (r.comp b₀)) (p.pull b₀)
    (a.pull b₀) q₀ (s.chain (r.comp b₀) (p.pull b₀) (q.pull b₀) q₀ (l.pull b₀) e₀) z₀

def closedAt (S : Room X) (P : Row X) := no S (no S P)

theorem Site.positive (s : Site E i R₀) (h : Fits E R₀ j P)
    (l₀ : Travels E R₀ P) (p : Here E R₀ w) (q : Has E P w) :
    Has E (closedAt R₀ P) w :=
  s.dismiss (s.fitsNo h) p fun r g t a₀ =>
    (s.pull r).against (h.pull r) g a₀ (l₀ r (p.pull r) g t (q.pull r))

structure Fixed (E : Base X) (S : Room X) (i : Nat) (P : Row X) : Prop where
  typed : Fits E S i P
  move : Travels E S P
  back : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (S.to m) w → Has L (closedAt S P ∘ m) w → Has L (P ∘ m) w

theorem Fixed.pull (h : Fixed E R₀ j P) (r : Arrow L E m) :
    Fixed L (R₀.to m) j (P ∘ m) :=
  ⟨h.typed.pull r,h.move.pull r,fun a₀ => h.back (r.comp a₀)⟩

theorem Site.negative (s : Site E i R₀) (h : Fits E R₀ j P) (z₀ : Travels E R₀ P) :
    Fixed E R₀ (max i j) (no R₀ P) := by
  refine ⟨s.fitsNo h,s.goNo h,?_⟩
  intro Y L m w r p a
  refine (s.pull r).dismiss (h.pull r) p ?_
  intro Z K n v e v₀ z c
  let u₀ := r.comp e
  let g := s.pull u₀
  exact g.refute ((s.fitsNo (s.fitsNo h)).pull u₀) (p.pull e) (a.pull e) v₀ z
    (g.positive (h.pull u₀) (z₀.pull u₀) v₀ c)

theorem Site.stable (s : Site E i R₀) (h : Fits E R₀ j P) :
    Fixed E R₀ (max i j) (closedAt R₀ P) := by
  have t := s.negative (s.fitsNo h) (s.goNo h)
  rw [← Nat.max_assoc, Nat.max_self] at t
  exact t

end Place

end IIR.Mahlo

end

section
/-! 稳定断言对同层合取和有界或无界的实际全称封闭。
    对量词体的实证在代入后任意新取得的指标上仍可读出。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}

theorem Fixed.extract (p : Fixed E R₀ j P) (w₀ : Here E R₀ w)
    (k₀ : Has E (closedAt R₀ P) w) : Has E P w := p.back (Arrow.refl E) w₀ k₀

theorem Site.obtainAt (s : Site E i R₀) (p : Fixed E R₀ j P) (w₀ : Here E R₀ w)
    (q : Fits E R₀ l Q) (k₀ : Has E (closedAt R₀ Q) w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v →
      Has L (Q ∘ m) v → Has L (P ∘ m) v) : Has E P w := by
  refine p.extract w₀ (s.dismiss (s.fitsNo p.typed) w₀ ?_)
  intro Y L m v r v₀ a n₀
  refine (s.pull r).against (s.fitsNo q |>.pull r) v₀
    (s.goNo (s.fitsNo q) r (w₀.pull r) v₀ a (k₀.pull r)) ?_
  refine (s.pull r).dismiss (q.pull r) v₀ ?_
  intro Z K n t' e t₀ b₀ f'
  let l₀ := r.comp e
  exact (s.pull l₀).refute (p.typed.pull l₀) (v₀.pull e) (n₀.pull e) t₀ b₀
    (h l₀ t₀ (s.chain l₀ (w₀.pull l₀) (v₀.pull e) t₀ (a.pull e) b₀) f')

def both (j : Nat) (P Q : Row X) : Row X :=
  fun r w => (times j j (P r w) (Q r w)).ty

theorem paired (p : Fixed E R₀ j P) (q : Fixed E R₀ j Q) (e : Here E R₀ w) :
    Has E (both j P Q) w ↔ Has E P w ∧ Has E Q w :=
  ⟨Able.split (p.typed.use e) (q.typed.use e),
    fun h => Able.paired (p.typed.use e) (q.typed.use e) h.1 h.2⟩

theorem Site.meetAt (s : Site E i R₀) (p : Fixed E R₀ j P) (q : Fixed E R₀ j Q) :
    Fixed E R₀ j (both j P Q) := by
  have f : Fits E R₀ j (both j P Q) := by
    intro Y L m w r p₀
    exact (timesForm (p.typed r p₀) (q.typed r p₀)).level (Nat.max_self _)
  refine ⟨f,?_,?_⟩
  · intro Y L m u v r a₀ b₀ n₀ h
    let k₀ := (paired (p.pull r) (q.pull r) a₀).mp h
    exact (paired (p.pull r) (q.pull r) b₀).mpr ⟨p.move r a₀ b₀ n₀ k₀.1,q.move r a₀ b₀ n₀ k₀.2⟩
  · intro Y L m w r e k₀
    refine (paired (p.pull r) (q.pull r) e).mpr ⟨?_,?_⟩
    · exact (s.pull r).obtainAt (p.pull r) e (f.pull r) k₀ fun u₀ z _ h =>
        ((paired (p.pull (r.comp u₀)) (q.pull (r.comp u₀)) z).mp h).1
    · exact (s.pull r).obtainAt (q.pull r) e (f.pull r) k₀ fun u₀ z _ h =>
        ((paired (p.pull (r.comp u₀)) (q.pull (r.comp u₀)) z).mp h).2
end Place

end IIR.Mahlo

end

section
/-! 同一谓词族在任意真正的对象指标上成立，等价于原 Π 项可给出。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}

structure Batch (E : Base X) (S : Room X) (l j : Nat) (A : Obj X) (G : Grid X) : Prop where
  size : Form E A l
  item : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    TermAt L u (A ∘ m) → Fixed L (S.to m) j (right (G ∘ m) u)

theorem Batch.pull (p : Batch E R₀ l j A G) (r : Arrow L E m) :
    Batch L (R₀.to m) l j (A ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,fun e => p.item (r.comp e)⟩

def gather (A : Obj X) (G : Grid X) : Row X :=
  fun r w => pi (A r) fun t => G r t w
def bodyAt (G : Grid X) (w : Obj X) : Family X :=
  cell (G ∘ Prod.fst) Prod.snd (next w)

namespace Batch
variable (p : Batch E R₀ l j A G)
include p

theorem part (a₀ : TermAt E a A) : Fixed E R₀ j (right G a) :=
  p.item (Arrow.refl E) a₀

theorem inside (v₀ : Here E R₀ w) : Form p.size.bind (bodyAt G w) j :=
  (p.item p.size.drop p.size.var).typed.use (v₀.pull p.size.drop)

theorem fits : Fits E R₀ (max l j) (gather A G) := by
  intro Y L m w e q
  let r := p.pull e
  exact makePi r.size (r.inside q)

theorem apply (v₀ : Here E R₀ w) (h : Has E (gather A G) w) (u₀ : TermAt E u A) :
    Has E (right G u) w :=
  Able.atPoint p.size (p.inside v₀) h u₀

theorem bring (v₀ : Here E R₀ w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
      TermAt L a (A ∘ m) → Has L (right (G ∘ m) a) (w ∘ m)) :
    Has E (gather A G) w :=
  Able.all p.size (p.inside v₀) (h p.size.drop p.size.var)

theorem valid (s : Site E i R₀) : Fixed E R₀ (max l j) (gather A G) := by
  refine ⟨p.fits,?_,?_⟩
  · intro Y L m u v e u₀ v₀ z h
    refine (p.pull e).bring v₀ ?_
    intro Z K n a f₀ a₀
    let c := e.comp f₀
    exact (p.item c a₀).move (Arrow.refl _) (u₀.pull f₀) (v₀.pull f₀) (z.pull f₀)
      ((p.pull c).apply (u₀.pull f₀) (h.pull f₀) a₀)
  · intro Y L m w e v₀ h
    refine (p.pull e).bring v₀ ?_
    intro Z K n a f₀ a₀
    let c := e.comp f₀
    exact (s.pull c).obtainAt (p.item c a₀) (v₀.pull f₀) (p.fits.pull c)
      (h.pull f₀) fun r t' _ b₀ => (p.pull (c.comp r)).apply t' b₀ (a₀.pull r)

end Batch
end Place

end IIR.Mahlo

end

section
/-! 投影只保持前进与终止。原谓词在新位置按双重否定解释。
    无需覆盖即可从旧断言进入，或在新断言成立的局部用旧证继续。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

structure View (E : Base X) (i j : Nat) (M N : Room X) (π : Row X) : Prop where
  source : Site E i M
  target : Site E j N
  maps : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (N.to m) u → Here L (M.to m) (atW (π ∘ m) u)
  future : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y}, Arrow L E m →
    Here L (N.to m) u → Here L (N.to m) v → Way L (N.to m) u v →
    Way L (M.to m) (atW (π ∘ m) u) (atW (π ∘ m) v)
  finish : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (N.to m) u → Halt L (M.to m) (atW (π ∘ m) u) → Halt L (N.to m) u

def raw (π P : Row X) : Row X := fun q v => P q (π q v)
def reading (N : Room X) (π P : Row X) := closedAt N (raw π P)

namespace View
variable (g : View E i j R₀ R₁ π)
include g

theorem pull (r : Arrow L E m) :
    View L i j (R₀.to m) (R₁.to m) (π ∘ m) :=
  ⟨g.source.pull r,g.target.pull r,fun e' => g.maps (r.comp e'),
      fun e' => g.future (r.comp e'),fun e' => g.finish (r.comp e')⟩

theorem old (p : Here E R₁ w) : Here E R₀ (atW π w) := g.maps (Arrow.refl _) p

theorem form (p : Fits E R₀ l P) : Fits E R₁ l (raw π P) := by
  intro Y L m w r t'
  exact p r (g.maps r t')

theorem positive (p : Fixed E R₀ l P) : Travels E R₁ (raw π P) := by
  intro Y L m u v r a b z
  exact p.move r (g.maps r a) (g.maps r b) (g.future r a b z)

theorem result (p : Fits E R₀ l P) :
    Fixed E R₁ (max j l) (reading R₁ π P) :=
  g.target.stable (g.form p)

theorem inject (p : Fixed E R₀ l P) (w₀ : Here E R₁ w) (h : Has E P (atW π w)) :
    Has E (reading R₁ π P) w :=
  g.target.positive (g.form p.typed) (g.positive p) w₀ h

theorem run (p : Fits E R₀ l P) (w₀ : Here E R₁ w) (h : Has E (reading R₁ π P) w)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₁.to m) v → Way L (R₁.to m) (w ∘ m) v →
      Has L (P ∘ m) (atW (π ∘ m) v) → Halt L (R₁.to m) v) : Halt E R₁ w :=
  g.target.against (g.target.fitsNo (g.form p)) w₀ h
    (g.target.dismiss (g.form p) w₀ fun r q n' z => f₀ r q n' z)

theorem access (p : Fits E R₀ l P) (w₀ : Here E R₁ w)
    (h : Has E (reading R₁ π P) w) (q : Fixed E R₁ d Q)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₁.to m) v → Way L (R₁.to m) (w ∘ m) v →
      Has L (P ∘ m) (atW (π ∘ m) v) → Has L (Q ∘ m) v) : Has E Q w :=
  g.target.obtainAt q w₀ (g.form p) h fun r z n' v₀ => f₀ r z n' v₀

end View
end Place

end IIR.Mahlo

end

section
/-! 单式覆盖的两支由旧端正证与旧端相对否定构成。
    续证类型本身是对象语法中的 Π 型。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def oppose (N : Room X) (π P : Row X) : Row X := no N (raw π P)

def splitType (M N : Room X) (π P : Row X) : Row X :=
  fun q w => oppose N π P q w ⟶ oppose N π (no M P) q w ⟶ N.stop q w

def Everywhere (E : Base X) (N : Room X) (P : Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w : Obj Y⦄,
    Arrow L E m → Here L (N.to m) w → Has L (P ∘ m) w

theorem Everywhere.pull (h : Everywhere E R₁ Q) (r : Arrow L E m) :
    Everywhere L (R₁.to m) (Q ∘ m) := by
  intro Z K n w u₀
  exact h (r.comp u₀)

def Fork (E : Base X) (M N : Room X) (π P : Row X) :=
  Everywhere E N (splitType M N π P)

theorem Fork.pull (h : Fork E R₀ R₁ π P) (r : Arrow L E m) :
    Fork L (R₀.to m) (R₁.to m) (π ∘ m) (P ∘ m) :=
  Everywhere.pull h r

def direct (X : Type) : Row X := fun _ w => w
theorem View.idAt (s : Site E i R₀) : View E i i R₀ R₀ (direct X) :=
  ⟨s,s,fun _ h => h,fun _ _ _ h => h,fun _ _ h => h⟩

theorem Site.single (s : Site E i R₀) (p : Fits E R₀ l P) :
    Fork E R₀ R₀ (direct X) P := by
  intro Y L m w r v₀
  let g := s.pull r
  let q := p.pull r
  let l₀ := (g.fitsNo q).use v₀
  let h := (g.fitsNo (g.fitsNo q)).use v₀
  let z := g.bottom (Arrow.refl _) v₀
  refine assumeAt l₀ (funSpace h z) ?_
  intro Z K n e' d₀
  refine assumeAt (h.wk e') (z.wk e') ?_
  intro _ _ _ d' v'
  let a' := e'.comp d'
  exact (g.pull a').against ((g.fitsNo q).pull a') (v₀.pull a') v' (d₀.pull d')

namespace View
variable (g : View E i j R₀ R₁ π)
include g

/-- 从新侧的否定恢复旧否定的读数。 -/
theorem returnNo (p : Fits E R₀ l P) (h : Fork E R₀ R₁ π P)
    (w₀ : Here E R₁ w) (b₀ : Has E (oppose R₁ π P) w) :
    Has E (reading R₁ π (no R₀ P)) w := by
  let e₀ := g.form p
  let e₁ := g.form (g.source.fitsNo p)
  refine g.target.dismiss (g.target.fitsNo e₁) w₀ ?_
  intro Y L m v r u₀ l₀ c₀
  let a' := g.target.fitsNo e₀ r u₀
  let b' := g.target.fitsNo e₁ r u₀
  let z := g.target.bottom r u₀
  have t' := g.target.goNo e₀ r (w₀.pull r) u₀ l₀ (b₀.pull r)
  exact (Able.arg (h r u₀) a' (funSpace b' z) t').arg b' z c₀

theorem pushNo (p : Fixed E R₀ l P)
    (w₀ : Here E R₁ w) (b₀ : Has E (reading R₁ π (no R₀ P)) w) :
    Has E (oppose R₁ π P) w := by
  refine g.access (g.source.fitsNo p.typed) w₀ b₀
    (g.target.negative (g.form p.typed) (g.positive p)) ?_
  · intro Y L m u r u₀ _ n₀
    refine (g.target.pull r).dismiss ((g.form p.typed).pull r) u₀ ?_
    intro Z K n v f₀ v₀ t' h
    let j' := r.comp f₀
    exact g.finish j' v₀
      ((g.source.pull j').refute (p.typed.pull j') (g.maps j' (u₀.pull f₀)) (n₀.pull f₀)
        (g.maps j' v₀) (g.future j' (u₀.pull f₀) v₀ t') h)

end View
end Place

end IIR.Mahlo

end
