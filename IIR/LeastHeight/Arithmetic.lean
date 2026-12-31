module

public import IIR.LeastHeight.Truth

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4000
set_option maxHeartbeats 760000

namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.StableTest (Class Scene)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]

section
variable {w : Point} {k : Nat} {ρ : w.args k} {x : w.D}
open SetLogic (F cons)

section
/-! The same syntax gives an actual code in both worlds. Only the logic and the site
change. -/
variable {P Q : frame.Truth k} {a b : Obj w.X}
namespace Common

def recast (w : Point) {M : Room w.X} {D : Grid w.X}
    (h : Logic w.base w.i w.C w.T w.s M D) {t} (u : Here w.base M t) : Point :=
  ⟨w.X,w.base,w.i,w.bound,w.C,w.T,w.s,M,D,h,t,u,w.seed⟩

def Shared (P : frame.Truth k) :=
  ∀ (w : Point) (ρ : w.args k), ∃ a : Obj w.X, ∀ {M : Room w.X} {D : Grid w.X}
    (h : Logic w.base w.i w.C w.T w.s M D) {t} (u : Here w.base M t),
    Encodes P (recast w h u) ρ a

theorem mem (i j : Fin k) : Shared (localDiagram.val (.mem i j)) := by
  intro w ρ
  refine ⟨member w.i w.C w.T w.s (ρ i).val (ρ j).val,?_⟩
  intro M D h t u
  exact ⟨memberAt h.syntaxAt (ρ i).property (ρ j).property,fun _ _ => Iff.rfl⟩

omit [WithTrees] [WithComputation] in
theorem both (p : Shared P) (q : Shared Q) : Shared (P.meet Q) := by
  intro w ρ
  obtain ⟨a,l⟩ := p w ρ
  obtain ⟨b,r⟩ := q w ρ
  refine ⟨w.s.meet a b,?_⟩
  intro M D h t u
  let l' := l h u
  let r' := r h u
  refine ⟨h.syntaxAt.meet (.refl _) l'.code r'.code,?_⟩
  intro Y L m v j g
  exact (h.meet j (l'.code.pull j) (r'.code.pull j) g).trans
    (and_congr (l'.reads j g) (r'.reads j g))

omit [WithTrees] [WithComputation] in
theorem deny (p : Shared P) : Shared P.deny := by
  intro w ρ
  obtain ⟨a,l⟩ := p w ρ
  refine ⟨w.s.deny a,?_⟩
  intro M D h t u
  let l' := l h u
  refine ⟨h.syntaxAt.deny (.refl _) l'.code,?_⟩
  intro Y L m v j g
  exact (h.deny j (l'.code.pull j) g).trans ((l'.pull j g).flip)

omit [WithTrees] [WithComputation] in
theorem either (p : Shared P) (q : Shared Q) : Shared (P.join Q) :=
  deny (both (deny p) (deny q))

end Common

end

section
/-! Use the same code for a free child. Both worlds retain its actual coordinates. -/
variable {A : F (k+1)} {B : F k}
namespace Common

theorem every (p : SetLogic.Pure A) (q : Shared (localDiagram.val A)) (i : Fin k) :
    Shared (localDiagram.val (SetLogic.ball i A)) := by
  intro w ρ
  let z : Shared (localDiagram.val (SetLogic.imp (.mem 0 i.succ) A)) :=
    by
      rw [SetLogic.imp,Diagram.val,Diagram.opposite]
      exact either (deny (mem (k:=k+1) 0 i.succ)) q
  obtain ⟨c,d⟩ := z (fresh w (ρ i)) (lineEnv w (ρ i) ρ)
  refine ⟨across w (ρ i) c,?_⟩
  intro M D h t u
  let v := recast w h u
  let r := (indicesAt v (ρ i)).drop
  have g : Living (localDiagram.val (SetLogic.imp (.mem 0 i.succ) A)) v (ρ i) ρ c :=
    d (h.pull r) (u.pull r)
  refine ⟨g.test.code,?_⟩
  intro Y L m t' r' v'
  exact (Living.verify (Living.pull g r' v')).trans
    (narrow p _ (fun j => v.past r' v' (ρ j)) i)

theorem existsAt (p : SetLogic.Matrix A) (q : Shared (localDiagram.val A)) (i : Fin k) :
    Shared (localDiagram.val (SetLogic.bex i A)) := by
  have d : Shared (localDiagram.val (SetLogic.neg A)) := by
    rw [Diagram.opposite]
    exact deny q
  have t := deny (every p.dual.pure d i)
  rw [← Diagram.opposite] at t
  simpa only [SetLogic.ball,SetLogic.bex,SetLogic.neg,SetLogic.neg_neg] using t

theorem matrix (p : SetLogic.Matrix B) : Shared (localDiagram.val B) := by
  induction p with
  | @pos n i j => exact mem i j
  | @negated n i j => exact deny (mem i j)
  | both _ _ l r => exact both l r
  | either _ _ l r => exact either l r
  | every h c => exact every h.pure c _
  | some h c => exact existsAt h c _

end Common

end

end

section
/-! With the list register empty, matrices of the original world and arbitrary
relativized pure formulas are preserved in both directions. -/
variable {w : Point} {k : Nat}
open SetLogic (F cons)
variable {A : F k}
namespace Common
variable (t₀ : Roster.Equipped w.base w.i w.C w.T)

abbrev next := Roster.point w.view t₀ w.seed.property w.here

include t₀
theorem same (p : SetLogic.Matrix A) (ρ : w.args k) :
    At w ρ A ↔ At (next t₀) ρ A := by
  obtain ⟨a,c⟩ := matrix p w ρ
  have l : Encodes (localDiagram.val A) w ρ a := c w.view w.here
  have r : Encodes (localDiagram.val A) (next t₀) ρ a :=
    c (Roster.logic w.view t₀) (Roster.startAt w.view w.here)
  let f := w.view.fixed (.refl _) l.code
  exact l.here.symm.trans ((Roster.onBlank w.view t₀ w.here f).symm.trans r.here)

theorem localIff (p : SetLogic.Pure A) (z : w.D) (ρ : w.args k) :
    StableTest.Rise.Local localDiagram (w:=w) z ρ A ↔
      StableTest.Rise.Local localDiagram (w:=next t₀) z ρ A :=
  same t₀ ((p.rename Fin.succ).within 0) (cons z ρ)

end Common

end

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}

section
/-! The old coordinates, child names, guards and equality are already represented in
the target world. Use only two-way matching of the given entries. -/
structure Pattern (X : Type) where
  A : Obj X
  coords : Mahlo.Place.Row X
  glow : Mahlo.Place.Matrix X
  branch : Grid X
  link : Mahlo.Place.Matrix X

namespace Pattern
variable (r : Pattern X)
def to (m : Y → X) : Pattern Y :=
  ⟨r.A ∘ m, r.coords ∘ m, r.glow ∘ m, r.branch ∘ m, r.link ∘ m⟩
def size (x : Obj X) := atW r.coords x
def light (x : Obj X) := slice r.glow x
def kids (x : Obj X) : Family X := fun p => r.branch p.1 (x p.1) p.2
def cell (x y : Obj X) := Mahlo.Place.right (slice r.link x) y
def matrix (x y : Obj X) : Mahlo.Place.Matrix X :=
  fun q a b => r.link q (r.branch q (x q) a) (r.branch q (y q) b)
def window (j : Nat) (M : Room X) (x y : Obj X) :=
  compareAt j M (r.size x) (r.size y) (r.light x) (r.light y) (r.matrix x y)
end Pattern

structure Charted (E : Base X) (i j : Nat) (M : Room X) (r : Pattern X) : Prop where
  names : Form E r.A j
  site : Site E j M
  below : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x a : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → TermAt L a ((r.to m).size x) →
    TermAt L (fill ((r.to m).kids x) a) (r.A ∘ m)
  stable : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → TermAt L y (r.A ∘ m) → Fixed L (M.to m) j ((r.to m).cell x y)
  panel : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → TermAt L y (r.A ∘ m) →
    Table L (M.to m) i j ((r.to m).size x) ((r.to m).size y)
      ((r.to m).light x) ((r.to m).light y) ((r.to m).matrix x y)
  unfold : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → TermAt L y (r.A ∘ m) → Here L (M.to m) w →
    (Has L ((r.to m).cell x y) w ↔ Has L ((r.to m).window j (M.to m) x y) w)

theorem Charted.pull {r : Pattern X} (h : Charted E i j M r) (t : Arrow L E m) :
    Charted L i j (M.to m) (r.to m) :=
  ⟨h.names.wk t,h.site.pull t,fun u => h.below (t.comp u),fun u => h.stable (t.comp u),
    fun u => h.panel (t.comp u),fun u => h.unfold (t.comp u)⟩

end

section
/-! When the displayed new name agrees with the actual image by an internal identity,
transport the comparison back along that identity. -/
variable {r t₁ : Pattern X} {e : Obj X}

namespace Charted
variable (h : Charted E i j M r)
include h

theorem change (w₀ : Here E M w) (p : EqAt E x a r.A) (q : EqAt E y b r.A) :
    Has E (r.cell x y) w ↔ Has E (r.cell a b) w := by
  let v := h.names
  let t := w₀.pull v.drop
  let s := (h.stable v.drop v.var (q.first.pull v.drop)).typed.use t
  let u := (h.stable v.drop (p.second.pull v.drop) v.var).typed.use t
  let l := sameFill v s p.first p.second p
  let o := sameFill v u q.first q.second q
  exact ⟨fun z => z.byEq (l.thenEq o), fun z => z.byEq (l.thenEq o).rev⟩

theorem shift [Annotated.Layered.Fits j] (x₀ : TermAt E x r.A) (a₀ : TermAt E a r.A)
    (y₀ : TermAt E y r.A) (b₀ : TermAt E b r.A) (w₀ : Here E M w)
    (p : Able E (equate j r.A x a)) (q : Able E (equate j r.A y b)) :
    Has E (r.cell x y) w ↔ Has E (r.cell a b) w := by
  let v := h.names
  let t := w₀.pull v.drop
  let s := (h.stable v.drop v.var (y₀.pull v.drop)).typed.use t
  let u := (h.stable v.drop (a₀.pull v.drop) v.var).typed.use t
  exact (Mahlo.ObjectTrees.bothPaths v s x₀ a₀ p).trans (Mahlo.ObjectTrees.bothPaths v u y₀ b₀ q)
end Charted

def planted (r t₁ : Pattern X) (e x : Obj X) := call r.A t₁.A e x
def shoots (r t₁ : Pattern X) (e x : Obj X) := splice r.A t₁.A e (r.kids x)

structure Correspond (E : Base X) (i k j : Nat) (M : Room X) (r t₁ : Pattern X) (e : Obj X)
    : Prop where
  src : Charted E i j M r
  dst : Charted E k j M t₁
  map : TermAt E e (line r.A t₁.A)
  showAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (r.A ∘ m) → ∃ u, TermAt L u (t₁.A ∘ m) ∧
    Able L (equate j (t₁.A ∘ m) u (planted (r.to m) (t₁.to m) (e ∘ m) x)) ∧
    Orbit L (M.to m) ((r.to m).size x) ((t₁.to m).size u) (t₁.A ∘ m)
      ((r.to m).light x) ((t₁.to m).light u) (shoots (r.to m) (t₁.to m) (e ∘ m) x) ((t₁.to m).kids u)

namespace Correspond
variable (p : Correspond E i k j M r t₁ e)
include p

theorem pull (z : Arrow L E m) :
    Correspond L i k j (M.to m) (r.to m) (t₁.to m) (e ∘ m) :=
  ⟨p.src.pull z,p.dst.pull z,p.map.pull z,fun u => p.showAt (z.comp u)⟩

theorem put (x₀ : TermAt E x r.A) : TermAt E (planted r t₁ e x) t₁.A :=
  use p.src.names p.dst.names p.map x₀

end Correspond

end

section
variable {r t₁ : Pattern X} {e : Obj X} [Annotated.Layered.Fits j]

/-! Apply the induction hypothesis only to actual old children on the left. The right
argument is unrestricted. -/
namespace Correspond
variable (p : Correspond E i k j M r t₁ e)
include p

theorem localStep (x₀ : TermAt E x r.A) (y₀ : TermAt E y r.A) (w₀ : Here E M w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b v : Obj Y}, Arrow L E m →
      TermAt L a (r.size x ∘ m) → TermAt L b (r.A ∘ m) → Here L (M.to m) v →
      (Has L ((r.to m).cell (fill (rebase (r.kids x) m) a) b) v ↔
       Has L ((t₁.to m).cell (fill (rebase (shoots r t₁ e x) m) a)
         (planted (r.to m) (t₁.to m) (e ∘ m) b)) v)) :
    Has E (r.cell x y) w ↔ Has E (t₁.cell (planted r t₁ e x) (planted r t₁ e y)) w := by
  let id₀ : Arrow E E id := .refl _
  obtain ⟨u,u₀,b,t⟩ := p.showAt id₀ x₀
  obtain ⟨v,v₀,c,z⟩ := p.showAt id₀ y₀
  let i₀ := p.src.panel id₀ x₀ y₀
  let i₁ := p.dst.panel id₀ u₀ v₀
  have q : Paired E M (r.size x) (r.size y) (t₁.size u) (t₁.size v) t₁.A
      (shoots r t₁ e x) (t₁.kids u) (shoots r t₁ e y) (t₁.kids v)
      (r.matrix x y) (t₁.matrix u v) := by
    intro Y L m d a f a' f' m₀ d₀ a₀ f₀ _ _ g l
    let z₀ := p.src.below m₀ (y₀.pull m₀) f₀
    exact (h m₀ a₀ z₀ d₀).trans ((p.dst.pull m₀).change d₀ g l)
  exact (p.src.unfold id₀ x₀ y₀ w₀).trans ((q.both i₀ i₁ t z w₀).trans
    ((p.dst.unfold id₀ u₀ v₀ w₀).symm.trans
      (p.dst.shift u₀ (p.put x₀) v₀ (p.put y₀) w₀ b c)))

end Correspond

section
/-! Form in the original calculus the comparison in both directions at all future
sites. -/
def OnKids (E : Base X) (M : Room X) (r : Pattern X) (x : Obj X) (H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄, Arrow L E m →
    Here L (M.to m) w → TermAt L a (r.size x ∘ m) →
    Has L (Mahlo.Place.right (H ∘ m) (fill (rebase (r.kids x) m) a)) w

def Opened (E : Base X) (M : Room X) (j : Nat) (r : Pattern X) : Prop :=
  ∀ {H : Grid X} {x w : Obj X}, Mahlo.Place.Batch E M j j r.A H →
    TermAt E x r.A → Here E M w →
    (∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (r.A ∘ m) → Here L (M.to m) v →
      OnKids L (M.to m) (r.to m) y (H ∘ m) → Has L (Mahlo.Place.right (H ∘ m) y) v) →
    Has E (Mahlo.Place.right H x) w

def bi (j : Nat) (M : Room X) (u v : Mahlo.Place.Row X) :=
  both j (arrowTo j M u v) (arrowTo j M v u)

variable {α β : Mahlo.Place.Row X} (s₀ : Site E j M) (a₀ : Fixed E M j α) (b₀ : Fixed E M j β)
include s₀ a₀ b₀

theorem biAt : Fixed E M j (bi j M α β) :=
  s₀.meetAt (s₀.arrow a₀ b₀) (s₀.arrow b₀ a₀)

theorem biUse (w₀ : Here E M w) (h : Has E (bi j M α β) w) :
    Has E α w ↔ Has E β w :=
  let z := (paired (s₀.arrow a₀ b₀) (s₀.arrow b₀ a₀) w₀).mp h
  ⟨s₀.arrive a₀ b₀ w₀ z.1,s₀.arrive b₀ a₀ w₀ z.2⟩

theorem biGive (w₀ : Here E M w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (M.to m) v → (Has L (α ∘ m) v ↔ Has L (β ∘ m) v)) :
    Has E (bi j M α β) w :=
  (paired (s₀.arrow a₀ b₀) (s₀.arrow b₀ a₀) w₀).mpr
    ⟨s₀.produce a₀ b₀ w₀ (fun u g _ => (h u g).mp),
      s₀.produce b₀ a₀ w₀ (fun u g _ => (h u g).mpr)⟩

end

/-! Induct on the left name, treating equality at every actual right argument and all
successor sites at once. -/
namespace Correspond
variable (p : Correspond E i k j M r t₁ e)
include p

def comparing (j : Nat) (M : Room X) (r t : Pattern X) (e x : Obj X) : Grid X :=
  fun q y => bi j M (r.cell x (fun _ => y)) (t.cell (planted r t e x) (planted r t e (fun _ => y))) q
def motive (j : Nat) (M : Room X) (r t : Pattern X) (e : Obj X) : Grid X :=
  fun q x => gather r.A (comparing j M r t e (fun _ => x)) q

theorem pairsAt (x₀ : TermAt E x r.A) :
    Mahlo.Place.Batch E M j j r.A (comparing j M r t₁ e x) := by
  refine ⟨p.src.names,?_⟩
  intro Y L m y u y₀
  let z := p.pull u
  exact biAt z.src.site (p.src.stable u (x₀.pull u) y₀)
    (p.dst.stable u (z.put (x₀.pull u)) (z.put y₀))

theorem motiveAt : Mahlo.Place.Batch E M j j r.A (motive j M r t₁ e) :=
  ⟨p.src.names,fun u x₀ => (((p.pull u).pairsAt x₀).valid (p.src.site.pull u)).levelAt (Nat.max_self j)⟩

theorem unpack (x₀ : TermAt E x r.A) (w₀ : Here E M w)
    (h : Has E (Mahlo.Place.right (motive j M r t₁ e) x) w) (y₀ : TermAt E y r.A) :
    Has E (r.cell x y) w ↔ Has E (t₁.cell (planted r t₁ e x) (planted r t₁ e y)) w :=
  biUse p.src.site (p.src.stable (.refl _) x₀ y₀)
    (p.dst.stable (.refl _) (p.put x₀) (p.put y₀)) w₀ ((p.pairsAt x₀).apply w₀ h y₀)

theorem prove (x₀ : TermAt E x r.A) (w₀ : Here E M w)
    (h : OnKids E M r x (motive j M r t₁ e)) :
    Has E (Mahlo.Place.right (motive j M r t₁ e) x) w := by
  refine (p.pairsAt x₀).bring w₀ ?_
  intro Y L m y u y₀
  let q := p.pull u
  refine biGive q.src.site (p.src.stable u (x₀.pull u) y₀)
    (p.dst.stable u (q.put (x₀.pull u)) (q.put y₀)) (w₀.pull u) ?_
  intro Z K n v t v₀
  let d := u.comp t
  refine (p.pull d).localStep (x₀.pull d) (y₀.pull t) v₀ ?_
  intro W N o a b w' k a₀ b₀ w₁
  let l := d.comp k
  exact (p.pull l).unpack (p.src.below l (x₀.pull l) a₀) w₁ (h l w₁ a₀) b₀

theorem comparison (o : Opened E M j r) (x₀ : TermAt E x r.A)
    (y₀ : TermAt E y r.A) (w₀ : Here E M w) :
    Has E (r.cell x y) w ↔ Has E (t₁.cell (planted r t₁ e x) (planted r t₁ e y)) w :=
  p.unpack x₀ w₀ (o p.motiveAt x₀ w₀ fun u => (p.pull u).prove) y₀

end Correspond

section
/-! Use a common membership judgement for the old and new domains. Its elimination
target must be stable. -/
namespace Pattern
def checks (r : Pattern X) (x y : Obj X) : Grid X :=
  fun q b => r.link q (x q) (r.branch q (y q) b)
def member (r : Pattern X) (M : Room X) (j : Nat) (x y : Obj X) :=
  someAt M (r.size y) (guardPair j (r.light y) (r.checks x y))
end Pattern

namespace Charted
variable (h : Charted E i j M r) (x₀ : TermAt E x r.A) (y₀ : TermAt E y r.A)
include h x₀ y₀

omit [Annotated.Layered.Fits j] in
theorem tests :
    Mahlo.Place.Batch E M i j (r.size y) (r.checks x y) :=
  ⟨(h.panel (.refl _) x₀ y₀).rightSide.size,
    fun t b₀ => h.stable t (x₀.pull t) (h.below t (y₀.pull t) b₀)⟩

theorem proposals :
    Mahlo.Place.Batch E M i j (r.size y) (guardPair j (r.light y) (r.checks x y)) :=
  (h.panel (.refl _) x₀ y₀).rightSide.guarded h.site (h.tests x₀ y₀)

theorem memberAt : Fixed E M j (r.member M j x y) :=
  ((h.proposals x₀ y₀).anyRow h.site).levelAt
    (by have := (h.panel (.refl _) x₀ y₀).width; omega)

theorem propose (w₀ : Here E M w) (a₀ : TermAt E a (r.size y))
    (u : Has E (Mahlo.Place.right (r.light y) a) w)
    (s : Has E (r.cell x (fill (r.kids y) a)) w) :
    Has E (r.member M j x y) w :=
  (h.proposals x₀ y₀).witness h.site w₀ a₀
    ((paired ((h.panel (.refl _) x₀ y₀).rightSide.part a₀) ((h.tests x₀ y₀).part a₀) w₀).mpr ⟨u,s⟩)

theorem deliver {α : Mahlo.Place.Row X} (w₀ : Here E M w) (q : Fixed E M d α)
    (s : Has E (r.member M j x y) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (r.size y ∘ m) →
      Has L (Mahlo.Place.right (r.light y ∘ m) a) v →
      Has L ((r.to m).cell (x ∘ m) (fill (rebase (r.kids y) m) a)) v → Has L (α ∘ m) v) :
    Has E α w := by
  refine (h.proposals x₀ y₀).obtainSome h.site q w₀ s ?_
  intro Y L m v a t v₀ c a₀ u
  let g := (paired ((h.panel (.refl _) x₀ y₀).rightSide.item t a₀)
    ((h.tests x₀ y₀).item t a₀) v₀).mp u
  exact k t v₀ c a₀ g.1 g.2

theorem holdRight (a₀ : TermAt E a r.A) (w₀ : Here E M w)
    (p : Able E (equate j r.A y a)) :
    Has E (r.member M j x y) w ↔ Has E (r.member M j x a) w :=
  let u := h.names
  Mahlo.ObjectTrees.bothPaths u
    (((h.pull u.drop).memberAt (x₀.pull u.drop) u.var).typed.use (w₀.pull u.drop)) y₀ a₀ p

end Charted

end

section
/-! Transport one old membership assertion to the new domain of names using
representations of the actual guards and coverage of the subtrees. -/
def ActiveOn (E : Base X) (M : Room X) (j : Nat) (r : Pattern X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄, Arrow L E m → Opened L (M.to m) j (r.to m)

namespace Correspond
variable (p : Correspond E i k j M r t₁ e)
include p

theorem member (o : ActiveOn E M j r) (x₀ : TermAt E x r.A)
    (y₀ : TermAt E y r.A) (w₀ : Here E M w) :
    Has E (r.member M j x y) w ↔ Has E (t₁.member M j (planted r t₁ e x) (planted r t₁ e y)) w := by
  obtain ⟨u,u₀,z,l⟩ := p.showAt (.refl _) y₀
  let g := p.put x₀
  refine Iff.trans ?_ (p.dst.holdRight g u₀ (p.put y₀) w₀ z)
  constructor
  · intro a
    refine p.src.deliver x₀ y₀ w₀ (p.dst.memberAt g u₀) a ?_
    intro Y L m v b t v₀ _ b₀ d h
    obtain ⟨c,c₀,f,q⟩ := l.send t v₀ b₀ d
    let m₀ := p.src.below t (y₀.pull t) b₀
    let k₀ := ((p.pull t).comparison (o t) (x₀.pull t) m₀ v₀).mp h
    let i₀ := ((p.dst.pull t).change v₀ (g.pull t).same q).mp k₀
    exact (p.dst.pull t).propose (g.pull t) (u₀.pull t) v₀ c₀ f i₀
  · intro a
    refine p.dst.deliver g u₀ w₀ (p.src.memberAt x₀ y₀) a ?_
    intro Y L m v b t v₀ _ b₀ d h
    obtain ⟨c,c₀,f,q⟩ := l.back t v₀ b₀ d
    let m₀ := p.src.below t (y₀.pull t) c₀
    let k₀ := ((p.dst.pull t).change v₀ (g.pull t).same q).mp h
    let i₀ := ((p.pull t).comparison (o t) (x₀.pull t) m₀ v₀).mpr k₀
    exact (p.src.pull t).propose (x₀.pull t) (y₀.pull t) v₀ c₀ f i₀

end Correspond

end

end

end Annotated.Layered.Ground.Width.SameLevel
