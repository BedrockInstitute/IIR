module

public import IIR.LeastHeight.Trees

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}
variable [Recipes]

def checkedProof (i : Nat) (C T : Obj X) (H : Grid X) (D : Row X) : Test X :=
  ⟨fun L m a => Valid L i (Tree i (C ∘ m) (T ∘ m)) (H ∘ m) (D ∘ m) a⟩

def proved (i : Nat) (C T : Obj X) (H : Grid X) (D : Row X) : Test X :=
  ⟨fun L m a => ∃ w,
    TermAt L w (Tree i (C ∘ m) (T ∘ m)) ∧ (checkedProof i C T H D).run L m w ∧
    Coin L i (T ∘ m) (dataAt i (C ∘ m) (T ∘ m) w) a⟩

namespace Model
variable (h : Model E i C T s H D)
include h

theorem realCheck [Fits i] :
    Test.Real E i (Tree i C T) (checkedProof i C T H D) :=
  fun r t => (h.graph.pull r).sayValid t

variable [WithTrees] [WithComputation] [Low i]
variable (c : Form E C i) (d : Form E T i)
include c d

theorem real : Test.Real E i T (proved i C T H D) := by
  intro Y L m a r p
  let e := h.pull r
  let w := e.graph.domain
  let c₁ := c.wk (r.comp w.drop)
  let d₁ := d.wk (r.comp w.drop)
  let k := (e.realCheck w.drop w.var).pair
    (sayCoin d₁ (payload c₁ d₁ w.var) (p.pull w.drop))
  exact Say.reply w k (Nat.le_refl _)

theorem reached (x₀ : TermAt E x (Tree i C T)) (u₀ : TermAt E u (pos i C T x)) :
    Able E (Mahlo.Place.cell H x (sub i C T x u)) :=
  (h.down (.refl E) x₀ (child c d x₀ u₀)).mpr
    ⟨_,u₀,Coin.refl h.graph.domain (child c d x₀ u₀)⟩

theorem premiseProof (x₀ : TermAt E x (Tree i C T))
    (v : Valid E i (Tree i C T) H D x) :
    Test.Below E T (branches i C T x) (proved i C T H D) := by
  intro Y L m t r t₀ k
  obtain ⟨u,u₀,e⟩ := k
  let z := h.pull r
  let c₁ := c.wk r
  let d₁ := d.wk r
  let p := x₀.pull r
  let a := child c₁ d₁ p u₀
  exact ⟨_,a,z.graph.follow p a (v.pull r) (z.reached c₁ d₁ p u₀),e⟩
end Model
end Growth

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}
namespace Model
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable (h : Model E i C T s H D)
  (c : Form E C i) (d : Form E T i)
include h c d

/-- From one valid proof at every slot in an open position, assemble
a node all of whose children validate. No choice over closed terms. -/
theorem children (v : TermAt E I (Marks i C)) (t₀ : TermAt E t T)
    {q : Family X} (u : TermAt (slotsAt c v).bind q (Tree i C T ∘ Prod.fst))
    (a : (checkedProof i C T H D).run (slotsAt c v).bind Prod.fst q) :
    let f := funOf (Slots i C I) (Tree i C T) q
    let w := node i C T I t f
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (Tree i C T ∘ m) → Able L (Mahlo.Place.cell (H ∘ m) (w ∘ m) x) →
      Valid L i (Tree i C T ∘ m) (H ∘ m) (D ∘ m) x := by
  intro f w Y L m x r x₀ e
  let b := slotsAt c v
  let g := h.graph.domain
  let f₀ := funLam b g u
  let w₀ := formNode c d v t₀ f₀
  obtain ⟨p,p₀,b₀⟩ := (h.down r (w₀.pull r) x₀).mp e
  let c₁ := c.wk r
  let d₁ := d.wk r
  let v₁ := v.pull r
  let t₁ := t₀.pull r
  let p₁ := p₀.conv ((posEq c d v t₀ f₀).pull r)
  let g₁ := g.wk r
  let e₁ := (subEq c₁ d₁ v₁ t₁ (f₀.pull r) p₁).thenEq
    (beta (b.wk r) (g₁.wk (b.wk r).drop) (u.pull (r.pair b)) p₁)
  let j₁ := insertOver r b p₁
  have s := Test.Real.further ((h.pull b.drop).realCheck) u a j₁
  have i₁ := (Coin.ofEq g₁ e₁.second e₁.rev).trans b₀ g₁ e₁.second e₁.first x₀
  exact (h.graph.pull r).roll e₁.second x₀ i₁ s
end Model
end Growth

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}
namespace Model
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable (h : Model E i C T s H D)
  (c : Form E C i) (d : Form E T i)
include h c d
theorem fitInput (p : Positive E i T s)
    (v : TermAt E I (Marks i C)) (t₀ : TermAt E t T)
    {q k : Family X} (u : TermAt (slotsAt c v).bind q (Tree i C T ∘ Prod.fst))
    (k₀ : TermAt (slotsAt c v).bind k (T ∘ Prod.fst))
    (a : Coin (slotsAt c v).bind i (T ∘ Prod.fst)
      (dataAt i (C ∘ Prod.fst) (T ∘ Prod.fst) q) k)
    (z : (s.act id (Range i T (Slots i C I) k)).here E t) :
    let f := funOf (Slots i C I) (Tree i C T) q
    Able E (atW D (node i C T I t f)) := by
  intro f
  let w := node i C T I t f
  let b := slotsAt c v
  let g := trees c d
  let f₀ := funLam b g u
  let w₀ := formNode c d v t₀ f₀
  let e := dataEq c d v t₀ f₀
  let F := Range i T (Slots i C I) k
  let G := branches i C T w
  have p₀ : Test.Real E i T F := covered d b k₀
  have p₁ : Test.Real E i T G := realBranches c d w₀
  have z₀ := Test.Real.transport (p.real (.refl E) p₀) d t₀ e.first (Coin.ofEq d t₀ e.rev) z
  refine (h.fits (.refl E) w₀).mpr
    (p.mono (.refl E) p₀ p₁ ?_ (.refl E) e.first z₀)
  intro Y L m y r y₀ w₁
  obtain ⟨l,l₀,e₀⟩ := w₁
  let c₁ := c.wk r
  let d₁ := d.wk r
  let g₁ := g.wk r
  let q₁ := (subEq c₁ d₁ (v.pull r) (t₀.pull r) (f₀.pull r) l₀).thenEq
    (beta (b.wk r) (g₁.wk (b.wk r).drop) (u.pull (r.pair b)) l₀)
  let d₂ := payload (c₁.wk g₁.drop) (d₁.wk g₁.drop) g₁.var
  let e₁ := sameBody g₁ (d₁.wk g₁.drop) d₂ q₁.first q₁.second q₁
  let r₁ := insertOver r b l₀
  let q₂ := k₀.pull r₁
  have j₀ := (Coin.ofEq d₁ e₁.first e₁).trans (a.pull r₁) d₁ e₁.first e₁.second q₂
  exact ⟨_,l₀.conv ((posEq c d v t₀ f₀).rev.pull r),j₀.trans e₀ d₁ e₁.first q₂ y₀⟩
end Model
end Growth

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}
namespace Model
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable (h : Model E i C T s H D)
  (c : Form E C i) (d : Form E T i)
include h c d

theorem assemble (p : Positive E i T s) (v : TermAt E I (Marks i C))
    (t₀ : TermAt E t T) {k : Family X}
    (k₀ : TermAt (slotsAt c v).bind k (T ∘ Prod.fst))
    (u : (proved i C T H D).run (slotsAt c v).bind Prod.fst k)
    (z : (s.act id (Range i T (Slots i C I) k)).here E t) :
    (proved i C T H D).here E t := by
  obtain ⟨q,q₀,b₀,e⟩ := u
  let r := funLam (slotsAt c v) (trees c d) q₀
  let w := formNode c d v t₀ r
  exact ⟨_,w,h.graph.close w (h.fitInput c d p v t₀ q₀ k₀ e z) (h.children c d v t₀ q₀ b₀),
    Coin.ofEq d (payload c d w) (dataEq c d v t₀ r)⟩

theorem unroll (p : Positive E i T s)
    (t₀ : TermAt E t T) (v : (proved i C T H D).here E t) :
    (s.act id (proved i C T H D)).here E t := by
  obtain ⟨w,w₀,a,e⟩ := v
  have g : Test.Real E i T (proved i C T H D) := h.real c d
  let u := payload c d w₀
  have x := (h.fits (.refl E) w₀).mp (h.graph.origin w₀ a)
  have r := p.mono (.refl E) (realBranches c d w₀) g (h.premiseProof c d w₀ a) (.refl E) u x
  exact Test.Real.transport (p.real (.refl E) g) d u t₀ e r
end Model
end Growth

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}
def motive [Recipes] (i : Nat) (C T : Obj X) (H : Grid X) (D : Row X) (G : Test X) :
    Test X :=
  ⟨fun L m x => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n →
    (checkedProof i C T H D).run K (m ∘ n) (x ∘ n) →
    G.run K (m ∘ n) (dataAt i (C ∘ m) (T ∘ m) x ∘ n)⟩

def ProgressiveFor (E : Base X) (T : Obj X) (s : Rule X) (F G : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → F.run L m x →
    (s.act m ((F.join G).to m)).here L x → G.run L m x

namespace Model
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable (h : Model E i C T s H D)
  (c : Form E C i) (d : Form E T i)
include h c d

theorem representedMotive (g : Test.Real E i T P₀) :
    Test.Real E i (Tree i C T) (motive i C T H D P₀) := by
  intro Y L m x r x₀
  exact (h.realCheck r x₀).arrow (g r (payload (c.wk r) (d.wk r) x₀))

theorem reduce (p : Positive E i T s)
    (g : Test.Real E i T P₀)
    (step : ProgressiveFor E T s (proved i C T H D) P₀)
    (x₀ : TermAt E x (Tree i C T))
    (below : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
      TermAt L u (pos i C T x ∘ m) →
      (motive i C T H D P₀).run L m (sub i (C ∘ m) (T ∘ m) (x ∘ m) u))
    (a : Valid E i (Tree i C T) H D x) : P₀.here E (dataAt i C T x) := by
  let y := payload c d x₀
  have e := (h.fits (.refl E) x₀).mp (h.graph.origin x₀ a)
  refine step (.refl E) y ⟨_,x₀,a,Coin.refl d y⟩
    (p.mono (.refl E) (realBranches c d x₀) (Test.Real.join (h.real c d) g) ?_ (.refl E) y e)
  intro Y L m t r t₀ k
  refine ⟨h.premiseProof c d x₀ a r t₀ k,?_⟩
  obtain ⟨u,u₀,v⟩ := k
  let c₁ := c.wk r
  let d₁ := d.wk r
  let z := x₀.pull r
  let b := child c₁ d₁ z u₀
  have j₁ := (h.pull r).reached c₁ d₁ z u₀
  have j₂ := (h.graph.pull r).follow z b (a.pull r) j₁
  exact Test.Real.transport (g.pull r) d₁ (payload c₁ d₁ b) t₀ v (below r u₀ (.refl _) j₂)
end Model
end Growth

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}
namespace Model
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable (h : Model E i C T s H D)
  (c : Form E C i) (d : Form E T i)
include h c d

theorem eliminate (p : Positive E i T s)
    (g : Test.Real E i T P₀)
    (step : ProgressiveFor E T s (proved i C T H D) P₀)
    (t₀ : TermAt E t T) (a : (proved i C T H D).here E t) : P₀.here E t := by
  obtain ⟨x,x₀,z,v⟩ := a
  let b := payload c d x₀
  let u := Test.Real.display (h.representedMotive c d g) (trees c d)
  refine g.transport d b t₀ v (Plant.induction c d u x₀ ?_ (.refl E) z)
  intro Y L m y r y₀ below Z K n e f
  let q := r.comp e
  refine (h.pull q).reduce (c.wk q) (d.wk q) (p.pull q) (g.pull q)
    (fun k => step (q.comp k)) (y₀.pull e) ?_ f
  intro W J w a v a₀
  exact below (e.comp v) a₀

end Model
end Growth

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Width
variable {C T I J R f g h u v r w q : Obj X} {p₀ q₀ : Family X}
namespace Pool
def sel (i : Nat) (C I J b : Obj X) := constCase i (Marks i C) I J b
def slice (i : Nat) (C I J b : Obj X) := Slots i C (sel i C I J b)
def draws (i : Nat) (C I J T : Obj X) :=
  line (slice i (C ∘ Prod.fst) (I ∘ Prod.fst) (J ∘ Prod.fst) Prod.snd) (T ∘ Prod.fst)
def choose (i : Nat) (C I J T f g b : Obj X) := Tall.pigeon i (draws i C I J T) f g b
def take (i : Nat) (C I J T f g b x : Obj X) :=
  call (slice i C I J b) T (choose i C I J T f g b) x
variable [WithComputation] [Low i]
  (c : Form E C i) (a₀ : TermAt E I (Marks i C)) (b₀ : TermAt E J (Marks i C))
include c a₀ b₀

theorem selects (p : Bit E b) : TermAt E (sel i C I J b) (Marks i C) :=
  constCaseAt (marksAt c) a₀ b₀ p

theorem size (p : Bit E b) : Form E (slice i C I J b) i :=
  slotsAt c (selects c a₀ b₀ p)

theorem sizeEq (k : Bool) (p : EqAt E b (yesNo k) (K Write.bool)) :
    Same E (slice i C I J b) (Slots i C (if k then I else J)) i :=
  SameLevel.slotEq c (constCaseEq (marksAt c) a₀ b₀ k p)

variable (d : Form E T i)
include d

theorem drawsAt : Form (bit E).bind (draws i C I J T) i :=
  let e := bit E
  let h := size (c.wk e.drop) (a₀.pull e.drop) (b₀.pull e.drop) e.var
  (funSpace h (d.wk e.drop)).level (Nat.max_self _)

theorem castAt (k : Bool) (r : TermAt E h (line (Slots i C (if k then I else J)) T)) :
    TermAt E h (fill (draws i C I J T) (yesNo k)) :=
  let e := sizeEq c a₀ b₀ k (bitYN E k).same
  r.conv (funEq e.first e d.same).rev

variable (f₀ : TermAt E f (line (Slots i C I) T)) (g₀ : TermAt E g (line (Slots i C J) T))
include f₀ g₀

theorem chooseAt (p : Bit E b) : TermAt E (choose i C I J T f g b) (line (slice i C I J b) T) :=
  Tall.pigeonAt (drawsAt c a₀ b₀ d) (castAt c a₀ b₀ d true f₀)
    (castAt c a₀ b₀ d false g₀) p

theorem applyAt (p : Bit E b) (l : TermAt E x (slice i C I J b)) :
    TermAt E (take i C I J T f g b x) T :=
  use (size c a₀ b₀ p) d (chooseAt c a₀ b₀ d f₀ g₀ p) l

theorem readEq (k : Bool) (p : EqAt E b (yesNo k) (K Write.bool)) :
    EqAt E (choose i C I J T f g b) (if k then f else g) (line (slice i C I J b) T) := by
  let e := drawsAt c a₀ b₀ d
  let y := castAt c a₀ b₀ d true f₀
  let n := castAt c a₀ b₀ d false g₀
  cases k
  · exact Tall.pickRight e y n p
  · exact Tall.pickLeft e y n p

theorem takeEq (k : Bool) (p : EqAt E b (yesNo k) (K Write.bool))
    (l : TermAt E x (Slots i C (if k then I else J))) :
    EqAt E (take i C I J T f g b x)
      (call (Slots i C (if k then I else J)) T (if k then f else g) x) T :=
  let v := sizeEq c a₀ b₀ k p
  arrowAlong v d.same (readEq c a₀ b₀ d f₀ g₀ k p) (l.conv v.rev).same
end Pool

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Width
variable {C T I J R f g h u v r w q : Obj X} {p₀ q₀ : Family X}
namespace Pool
variable [WithComputation] [Low i]
  (c : Form E C i) (a₀ : TermAt E I (Marks i C)) (b₀ : TermAt E J (Marks i C))
include c a₀ b₀
variable (d : Form E T i)
  (f₀ : TermAt E f (line (Slots i C I) T)) (g₀ : TermAt E g (line (Slots i C J) T))
include d f₀ g₀

variable {F : Test X}

def Filled (E : Base X) (i : Nat) (C I T f : Obj X) (F : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (Slots i (C ∘ m) (I ∘ m)) →
    F.run L m (call (Slots i (C ∘ m) (I ∘ m)) (T ∘ m) (f ∘ m) x)

variable (s : Test.Real E i T F)
  (leftFilled : Filled E i C I T f F) (rightFilled : Filled E i C J T g F)
include s leftFilled rightFilled

theorem atSide (k : Bool) {x : Obj Y} (z : Arrow L E m)
    (u : TermAt L x (slice i (C ∘ m) (I ∘ m) (J ∘ m) (yesNo k))) :
    F.run L m (take i (C ∘ m) (I ∘ m) (J ∘ m) (T ∘ m) (f ∘ m) (g ∘ m) (yesNo k) x) := by
  let c₁ := c.wk z
  let h := a₀.pull z
  let h' := b₀.pull z
  let w := (bitYN L k).same
  let v := u.conv (sizeEq c₁ h h' k w)
  let e := takeEq c₁ h h' (d.wk z) (f₀.pull z) (g₀.pull z) k w v
  refine Test.Real.transport (s.pull z) (d.wk z) e.second e.first
    (Coin.ofEq (d.wk z) e.second e.rev) ?_
  cases k
  · exact rightFilled z v
  · exact leftFilled z v

theorem takeWith (t₀ : Bit E t) (u : TermAt E x (slice i C I J t)) :
    F.here E (take i C I J T f g t x) := by
  let e := bit E
  let v := size (c.wk e.drop) (a₀.pull e.drop) (b₀.pull e.drop) e.var
  let j₀ := e.drop.comp v.drop
  let z := applyAt (c.wk j₀) (a₀.pull j₀) (b₀.pull j₀) (d.wk j₀)
    (f₀.pull j₀) (g₀.pull j₀) (e.var.pull v.drop) v.var
  obtain ⟨M,p⟩ := Say.each v (s j₀ z) (Nat.le_refl _)
  have onBit (k : Bool) : Able E (fill M (yesNo k)) := by
    apply (p.read (insertOver (.refl E) e (bitYN E k))).mpr
    intro Y L m q z q₀
    exact atSide c a₀ b₀ d f₀ g₀ s leftFilled rightFilled k z q₀
  obtain ⟨_,y₀⟩ := onBit true
  obtain ⟨_,n₀⟩ := onBit false
  exact (p.read (insertOver (.refl E) e t₀)).mp ⟨_,Tall.pigeonAt p.form y₀ n₀ t₀⟩ (.refl E) u
end Pool

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

/-! Ordinary pairs at two displayed levels. -/
namespace Couple
def pairType (i j : Nat) (A B : Obj X) := Tall.carrier i j A (B ∘ Prod.fst)
def left (i j : Nat) (A B t : Obj X) := Tall.fst i j A (B ∘ Prod.fst) t
def right (i j : Nat) (A B t : Obj X) := Tall.snd i j A (B ∘ Prod.fst) t
def pair (i j : Nat) (A B x y : Obj X) := Tall.pair i j A (B ∘ Prod.fst) x y

variable (h : Form E A i) (k : Form E B j)
include h k

theorem format : Tall.Cell E i j A (B ∘ Prod.fst) := ⟨h,k.wk h.drop⟩

variable [Fits i] [Fits j]
theorem form : Form E (pairType i j A B) (max i j) := (format h k).form

theorem inside (p : TermAt E t (pairType i j A B)) : TermAt E (left i j A B t) A :=
  (format h k).before p
theorem outside (p : TermAt E t (pairType i j A B)) : TermAt E (right i j A B t) B :=
  (format h k).after p
theorem pack (p : TermAt E x A) (q : TermAt E y B) : TermAt E (pair i j A B x y) (pairType i j A B) :=
  (format h k).packAt p q

theorem first (p : TermAt E x A) (q : TermAt E y B) :
    EqAt E (left i j A B (pair i j A B x y)) x A :=
  (format h k).beforeEq p q (pack h k p q).same
theorem last (p : TermAt E x A) (q : TermAt E y B) :
    EqAt E (right i j A B (pair i j A B x y)) y B :=
  (format h k).afterEq p q (pack h k p q).same

theorem leftEq (e : EqAt E x y (pairType i j A B)) :
    EqAt E (left i j A B x) (left i j A B y) A :=
  let d := form h k
  sameBody d (h.wk d.drop) (inside (h.wk d.drop) (k.wk d.drop) d.var) e.first e.second e

theorem rightEq (e : EqAt E x y (pairType i j A B)) :
    EqAt E (right i j A B x) (right i j A B y) B :=
  let d := form h k
  sameBody d (k.wk d.drop) (outside (h.wk d.drop) (k.wk d.drop) d.var) e.first e.second e
end Couple

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt Split)
variable {C T I J R f g u v w q : Obj X} {p₀ q₀ : Family X}
variable {F G : Test X} {s : Rule X}
structure BaseWidth (E : Base X) (i : Nat) (C : Obj X) [WithComputation] [Low i] : Prop where
  carrier : Form E C i
  signals : ∃ (R : Obj X) (p q : Family X) (r₀ : TermAt E R (Marks i C)),
    Split (slotsAt carrier r₀) (bit E) p q

variable [WithComputation] [Low i]

theorem BaseWidth.pull (h : BaseWidth E i C) (r : Arrow L E m) : BaseWidth L i (C ∘ m) := by
  obtain ⟨R,p,q,k,t⟩ := h.signals
  exact ⟨h.carrier.wk r,_,_,_,k.pull r,t.pull r⟩

/-- Every represented family of premises has an introduction rule.
The induction rule is strong, recording both proof and hypothesis. -/
def imageOf (i : Nat) (C I T f : Obj X) :=
  Range i T (Slots i C I) (call (Slots i C I ∘ Prod.fst) (T ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd)

structure Hull (E : Base X) (i : Nat) (C T : Obj X) (s : Rule X) (F : Test X) : Prop where
  real : Test.Real E i T F
  supply : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f x : Obj Y}, Arrow L E m →
    TermAt L I (Marks i (C ∘ m)) → TermAt L f (line (Slots i (C ∘ m) I) (T ∘ m)) →
    TermAt L x (T ∘ m) → Pool.Filled L i (C ∘ m) I (T ∘ m) f (F.to m) →
    (s.act m (imageOf i (C ∘ m) I (T ∘ m) f)).here L x → F.run L m x
  reduce : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → F.run L m x → (s.act m (F.to m)).here L x
  induction : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y} {G : Test Y}, Arrow L E m →
    Test.Real L i (T ∘ m) G →
    Growth.ProgressiveFor L (T ∘ m) (s.to m) (F.to m) G → TermAt L x (T ∘ m) →
    F.run L m x → G.here L x

omit [WithComputation] [Low i] in
theorem Hull.pull (h : Hull E i C T s F) (r : Arrow L E m) :
    Hull L i (C ∘ m) (T ∘ m) (s.to m) (F.to m) :=
  ⟨Test.Real.pull h.real r,fun e => h.supply (r.comp e),fun e => h.reduce (r.comp e),
    fun e => h.induction (r.comp e)⟩

theorem saturate [Recipes] [WithTrees] (c : Form E C i) (d : Form E T i)
    (p : Positive E i T s) : ∃ F, Hull E i C T s F := by
  obtain ⟨H,D,h⟩ := Growth.display c d p
  refine ⟨_,h.real c d,?_,?_,?_⟩
  · intro Y L m I f x r v k t₀ b z
    let c₁ := c.wk r
    let d₁ := d.wk r
    let a := slotsAt c₁ v
    exact (h.pull r).assemble c₁ d₁ (p.pull r) v t₀
      (use (a.wk a.drop) (d₁.wk a.drop) (k.pull a.drop) a.var) (b a.drop a.var) z
  · intro Y L m x r v a
    exact (h.pull r).unroll (c.wk r) (d.wk r) (p.pull r) v a
  · intro Y L m x G r u z v a
    exact (h.pull r).eliminate (c.wk r) (d.wk r) (p.pull r) u z v a

end Annotated.Layered.Ground.Tableau
