module

public import IIR.Sites.Admissibility

@[expose] public section

set_option autoImplicit false

section
/-! Construct the infinite object in the old name domain at any base point and derive
both infAx and its bounded matrix. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

omit [Recipes] [Book] [WithTrees] in
theorem infiniteMatrix (i : Fin k) : SetLogic.Matrix (SetLogic.infinite i) :=
  .both (.some (.every .pos)) (.every (.some .pos))

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Interpret over an inhabited transitive domain. At each successor take all its
current members as objects, allowing the witnesses to change with the base. Axioms
already valid in the domain persist at successors of the same height. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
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

end Annotated.Layered.Mahlo

/-! Compare the interpretation in the restricted domain with the original formula
bounded by the transitive name, constructor by constructor. The universal clause must
test new members at arbitrary successors of the same level. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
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

end Annotated.Layered.Mahlo

end

/-! Give each old position a successor with no additional condition. Lift each
subsequent position in the same way, reflecting stopping. The reverse interpretation
below is asserted only at starting points chosen this way. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script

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
def free (i : Nat) (M : Room X) (A : Obj X) : Obj X := quoted i M A (unrestricted i)
def firstSeat (i : Nat) (M : Room X) (A w : Obj X) := seat i M A w (free i M A)

namespace Shelf
variable (s : Shelf E i M A)
include s

omit [Recipes] [WithTrees] in
theorem unlocked [Layered.Fits i] : Stamp E i M A (free i M A) := s.encode (allInput M i s.objects)

omit [Recipes] [WithTrees] in
theorem firstAt [Deep i] (w₀ : Here E M w) : Desk E i M A (firstSeat i M A w) :=
  s.atSeat w₀ s.unlocked

omit [Recipes] [WithTrees] in
theorem going [Deep i] (w₀ : Here E M w) : Way E M w (old i M A (firstSeat i M A w)) := by
  let f := s.former w₀ s.unlocked
  exact (s.site.stay (GeneralIIR.Tight.Section.Arrow.refl E) w₀).byEq
    (s.site.sameAt (s.site.paths w₀) (s.first (s.firstAt w₀)) w₀ f).rev

omit [Recipes] [WithTrees] in
theorem freeStop [Deep i] (w₀ : Here E M w)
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

end Annotated.Layered.Mahlo

/-! For an old input name, obtain an old name for a set of replies to the original
two-block assertion in the ambient domain. Existence of a suitable reply in that set
is still relative. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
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

end Annotated.Layered.Mahlo

/-! Use the original two-block reflection formula with its finite environment,
parameter order and boundedness conditions. For the first reflection the subdomain
comes from the small closure while the ambient domain still consists of old names. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

namespace Ledger

def localAsk (L : SetLogic.Fragment) (B : F (k+2)) : F (k+1) :=
  .and (SetLogic.inside 0 L) (SetLogic.parameters (n := k) Fin.succ 0 (limit (ask B)))

def body (L : SetLogic.Fragment) (B : F (k+2)) : F k :=
  imp (ask B) (.ex (localAsk L B))
def principle (L : SetLogic.Fragment) (B : F (k+2)) := SetLogic.close (body L B)

end Ledger
end VTree.Tower

end Annotated.Layered.Mahlo

/-! An object type represents a question that can be asked again after any change of
base. Universal quantification allows extension of the context before an argument is
supplied. Existential quantification yields a term in the current context. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

abbrev Question (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Prop

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}

namespace Question
def yes (A : Obj X) : Question X := fun L m => Able L (A ∘ m)
def alongMap (P : Question X) (m : Y → X) : Question Y := fun K n => P K (m ∘ n)
def join (P Q : Question X) : Question X := fun L m => P L m ∧ Q L m
def send (P Q : Question X) : Question X := fun L m =>
  ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n → P K (m ∘ n) → Q K (m ∘ n)
def each (A : Obj X) (T : Question (X × Word)) : Question X := fun L m =>
  ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃z : Obj Z⦄, Arrow K L n →
    TermAt K z (A ∘ m ∘ n) → T K (fun y => (m (n y),z y))
def one (A : Obj X) (T : Question (X × Word)) : Question X := fun L m =>
  ∃ z, TermAt L z (A ∘ m) ∧ T L (fun y => (m y,z y))
end Question

structure States (E : Base X) (i : Nat) (A : Obj X) (P : Question X) : Prop where
  form : Form E A i
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
    (Able L (A ∘ m) ↔ P L m)

def Say (E : Base X) (i : Nat) (P : Question X) := ∃ A, States E i A P

namespace States
variable {d : Family X} {V : Question (X × Word)}

omit [Recipes] [WithTrees] in
theorem pull (a : States E i A P) (r : Arrow L E m) :
    States L i (A ∘ m) (P.alongMap m) :=
  ⟨a.form.wk r,fun s => a.read (r.comp s)⟩

omit [Recipes] [WithTrees] in
theorem now (a : States E i A P) : Able E A ↔ P E id := a.read (.refl _)

omit [Recipes] [WithTrees] in
theorem yes (h : Form E A i) : States E i A (Question.yes A) := ⟨h,fun _ => .rfl⟩

omit [Recipes] [WithTrees] in
theorem join [Layered.Fits i] (a : States E i A P) (b : States E i B Q) :
    States E i (meet i A B) (P.join Q) := by
  refine ⟨(timesForm a.form b.form).level (Nat.max_self _),?_⟩
  intro Y L m r
  have p := a.form.wk r
  have q := b.form.wk r
  exact (Iff.intro (Able.split p q) (fun x => Able.paired p q x.1 x.2)).trans
    (and_congr (a.read r) (b.read r))

omit [Recipes] [WithTrees] in
theorem send (a : States E i A P) (b : States E j B Q) :
    States E (max i j) (line A B) (P.send Q) := by
  refine ⟨funSpace a.form b.form,?_⟩
  intro Y L m r
  constructor
  · intro g Z K n s x
    let e := r.comp s
    exact (b.read e).mp ((g.pull s).arg (a.form.wk e) (b.form.wk e) ((a.read e).mpr x))
  · intro g
    let t := a.form.wk r
    let e := r.comp t.drop
    exact Able.abstract t (b.form.wk r)
      ((b.read e).mpr (g t.drop ((a.read e).mp ⟨_,t.var⟩)))

omit [Recipes] [WithTrees] in
theorem each (h : Form E A i) (v : States h.bind j d V) :
    States E (max i j) (prod A d) (Question.each A V) := by
  refine ⟨makePi h v.form,?_⟩
  intro Y L m r
  constructor
  · intro g Z K n z s t
    let e := r.comp s
    let k := h.wk e
    exact (v.read (along e h t)).mp
      (Able.atPoint k (v.form.wk (along (e.comp k.drop) h k.var)) (g.pull s) t)
  · intro g
    let t := h.wk r
    have e := along (r.comp t.drop) h t.var
    exact Able.all t (v.form.wk e) ((v.read e).mpr (g t.drop t.var))

def pair (i j : Nat) (A : Obj X) (d : Family X) : Obj X :=
  fun x => (sum i j A (funOf A (hold (U j)) d) x).ty

omit [Recipes] [WithTrees] in
theorem one [Layered.Fits i] [Layered.Fits j] (h : Form E A i) (v : States h.bind j d V) :
    States E (max i j) (pair i j A d) (Question.one A V) := by
  refine ⟨sumForm h (chooseType h v.form),?_⟩
  intro Y L m r
  have t := h.wk r
  have e := along (r.comp t.drop) h t.var
  have t₁ := v.form.wk e
  have t₂ := chooseType t t₁
  constructor
  · rintro ⟨_,g⟩
    have b := proj₁ t t₂ g
    exact ⟨_,b,(v.read (along r h b)).mp ⟨_,(proj₂ t t₂ g).conv (letType t t₁ b)⟩⟩
  · rintro ⟨_,b,f⟩
    obtain ⟨_,g⟩ := (v.read (along r h b)).mpr f
    exact ⟨_,pack t t₂ b (g.conv (letType t t₁ b).rev)⟩
end States

namespace Say
variable {V : Question (X × Word)}

omit [Recipes] [WithTrees] in
theorem embody (h : Form E A i) : Say E i (Question.yes A) := ⟨_,.yes h⟩

omit [Recipes] [WithTrees] in
theorem congr (h : Say E i P)
    (g : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → (P L m ↔ Q L m)) :
    Say E i Q := by
  obtain ⟨x,k⟩ := h
  exact ⟨x,k.form,fun r => (k.read r).trans (g r)⟩

omit [Recipes] [WithTrees] in
theorem pair [Layered.Fits i] (p : Say E i P) (q : Say E i Q) : Say E i (P.join Q) := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact ⟨_,.join a b⟩

omit [Recipes] [WithTrees] in
theorem send (p : Say E i P) (q : Say E j Q) : Say E (max i j) (P.send Q) := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact ⟨_,.send a b⟩

omit [Recipes] [WithTrees] in
theorem all (h : Form E A i) (v : Say h.bind j V) : Say E (max i j) (Question.each A V) :=
  v.elim fun _ p => ⟨_,.each h p⟩

omit [Recipes] [WithTrees] in
theorem existsAt [Layered.Fits j] [Layered.Fits i] (h : Form E A i) (v : Say h.bind j V) : Say E (max i j) (Question.one A V) :=
  v.elim fun _ p => ⟨_,.one h p⟩

omit [Recipes] [WithTrees] in
theorem transport (a : Say E i P) (h : i = j) : Say E j P := h ▸ a

omit [Recipes] [WithTrees] in
theorem each (h : Form E A i) (v : Say h.bind j V) (g : i ≤ j) :
    Say E j (Question.each A V) := (all h v).transport (Nat.max_eq_right g)

omit [Recipes] [WithTrees] in
theorem reply [Layered.Fits j] [Layered.Fits i] (h : Form E A i) (v : Say h.bind j V) (g : i ≤ j) :
    Say E j (Question.one A V) := (existsAt h v).transport (Nat.max_eq_right g)

omit [Recipes] [WithTrees] in
theorem arrow (a : Say E i P) (b : Say E i Q) :
    Say E i (P.send Q) := (a.send b).transport (Nat.max_self _)

end Say
end Place

end Annotated.Layered.Mahlo

/-! Interpret implication and finitely many pointwise requests in the old domain. The
universal uses a common final change of base, after which the evidence from the
original judgement remains available. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace Question

def nextOne (A : Obj X) (V : Place.Row X) : Question X :=
  each A (yes (fun y => V y.1 y.2))
def eachPair (A B : Obj X) (V : Grid X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {x y : Obj Z}, Arrow K L n →
    TermAt K x (A ∘ m ∘ n) → TermAt K y (B ∘ m ∘ n) →
      Able K (cell (V ∘ m ∘ n) x y)
abbrev Cube (X : Type) := X → Word → Word → Word → Word
def cube (V : Cube X) (x y z : Obj X) : Obj X := fun q => V q (x q) (y q) (z q)
def eachTriple (A B C : Obj X) (V : Cube X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {x y z : Obj Z}, Arrow K L n →
    TermAt K x (A ∘ m ∘ n) → TermAt K y (B ∘ m ∘ n) → TermAt K z (C ∘ m ∘ n) →
      Able K (cube (V ∘ m ∘ n) x y z)
end Question

namespace Say
open Question

omit [Recipes] [WithTrees] in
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

omit [Recipes] [WithTrees] in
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

omit [Recipes] [WithTrees] in
theorem sayArrow (a : Form E A i) (b : Form E B j) :
    Able E (line A B) ↔ ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Able L (A ∘ m) → Able L (B ∘ m) :=
  ((States.yes a).send (States.yes b)).now

omit [Recipes] [WithTrees] in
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

end Annotated.Layered.Mahlo

/-! Points, advance and stopping are object parameters. Once given, the assertion that
they form a small field is itself a small question. Inhabitation after each change of
base is equivalent to Site. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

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

omit [Recipes] [WithTrees] in
theorem askUnit : Say E i (unitQ M) :=
  Say.each c.points (Say.embody (c.passage c.points.drop c.points.var c.points.var)) (.refl)

omit [Recipes] [WithTrees] in
theorem askTriangle : Say E i (triangleQ M) := by
  apply Say.tripleAt c.points c.points c.points
  intro Y L m x y z r a b d
  exact (funSpace (c.passage r a b)
    (funSpace (c.passage r b d) (c.passage r a d))).level (by simp)

omit [Recipes] [WithTrees] in
theorem askPreserve : Say E i (preserveQ M) := by
  apply Say.pairAt c.points c.points
  intro Y L m x y r a b
  exact (funSpace (c.passage r a b)
    (funSpace (c.bottom r a) (c.bottom r b))).level (by simp)

omit [Recipes] [WithTrees] in
theorem askValid [Layered.Fits i] : Say E i (valid i M) := by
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

end Annotated.Layered.Mahlo

/-! Formation of the conclusion may use evidence for the premise. Introduce a fresh
variable for the object index once and use the resulting code under all later
substitutions. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace Say

omit [Recipes] [WithTrees] in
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

omit [Recipes] [WithTrees] in
theorem beside [Layered.Fits j] [Layered.Fits i] (p : Say E i P)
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

omit [Recipes] [WithTrees] in
theorem assuming (p : Say E i P) (d : i ≤ j)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → P L m →
      Say L j (Q.alongMap m)) :
    Say E j (P.send Q) := (p.under k).transport (Nat.max_eq_right d)

omit [Recipes] [WithTrees] in
theorem together [Layered.Fits j] [Layered.Fits i] (p : Say E i P) (d : i ≤ j)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → P L m →
      Say L j (Q.alongMap m)) :
    Say E j (P.join Q) := (p.beside k).transport (Nat.max_eq_right d)

variable {V : Question (X × Word)}

end Say
end Place

end Annotated.Layered.Mahlo
