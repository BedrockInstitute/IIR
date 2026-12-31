module

public import IIR.TreeComparison.Readback

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000
namespace Annotated.Layered.Unified.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C : Widths X} {T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

/-! The induction hypothesis works at any subsequently supplied world.
All of these worlds are quantified over inside a single object motive. -/
section

open Annotated.Layered.Mahlo.Place.Registry (inside)
variable [Kit]

def everywhere (M : Room X) (H : Grid X) : Pred X :=
  fun q y => pi (M.pt q) (H q y)
def Earlier (E : Base X) (i : Nat) (C : Widths X) (T : Obj X) (M : Room X) (x : Obj X)
    (H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄, Arrow L E m →
    Here L (M.to m) w → TermAt L a (items i C T x ∘ m) →
    Has L (Mahlo.Place.right (H ∘ m) (child i (C ∘ m) (T ∘ m) (x ∘ m) a)) w

theorem Earlier.pull (p : Earlier E i C T M x H) (r : Arrow L E m) :
    Earlier L i (C ∘ m) (T ∘ m) (M.to m) (x ∘ m) (H ∘ m) :=
  fun ⦃_ _ _ _ _⦄ e => p (r.comp e)

variable [Supported i] [Layered.Fits i]
theorem openMotive [Output j] (h : Logic E i C T s M D)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
      TermAt L y (Tree i (C ∘ m) (T ∘ m)) →
      Mahlo.Place.Fits L (M.to m) j (Mahlo.Place.right (H ∘ m) y))
    (x₀ : TermAt E x (Tree i C T)) (w₀ : Here E M w)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (Tree i (C ∘ m) (T ∘ m)) → Here L (M.to m) v →
      Earlier L i (C ∘ m) (T ∘ m) (M.to m) y (H ∘ m) →
      Has L (Mahlo.Place.right (H ∘ m) y) v) : Has E (Mahlo.Place.right H x) w := by
  have r₀ : Motive E i (max i j) C T (everywhere M H) := by
    intro Y L m y r y₀
    let v₀ := h.site.pull r
    exact makePi v₀.points (inside v₀ (p r y₀))
  let c := h.syntaxAt
  refine Able.atPoint h.site.points (inside h.site (p (.refl _) x₀))
    (induction c.content c.syntaxTy r₀ x₀ ?_) w₀
  intro Y L m y r y₀ ih
  let q := h.site.pull r
  let a₀ := q.points
  let e := r.comp a₀.drop
  refine Able.all a₀ (inside q (p r y₀)) (step e (y₀.pull a₀.drop) a₀.var ?_)
  intro Z N n v a b₀ z₀ u₀
  let f := e.comp b₀
  let k := a₀.drop.comp b₀
  let t₀ := childAt (c.content.wk f) (c.syntaxTy.wk f) (y₀.pull k) u₀
  exact Able.atPoint (h.site.points.wk f) (inside (h.site.pull f) (p f t₀)) (ih k u₀) z₀

end

/-! Reflexivity and the stable introduction / elimination rules for membership. -/
section
variable {Q : Mahlo.Place.Row X} {d r u : Obj X} {l : Nat}

variable [Kit]
def lit (i : Nat) (C : Widths X) (T : Obj X) (D : Grid X) (x a : Obj X) :=
  Mahlo.Place.right D (gate i C T x a)
def diagonal (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) : Grid X :=
  fun q a => similar i C T s D (K a) (K a) q

variable [Supported i]
variable [Layered.Fits i] (h : Logic E i C T s M D)
include h

variable (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T))
include p
theorem diagonalAt (w₀ : Here E M w) (e : Earlier E i C T M x (diagonal i C T s D)) :
    Has E (similar i C T s D x x) w := by
  let t := table h p p
  refine (matchesAt h p p w₀).mpr ((t.bothWays w₀).mpr ⟨t.write w₀ ?_,t.switch.write w₀ ?_⟩)
  · intro Y L m v a r v₀ _ a₀ b
    exact (t.pull r).chooseAt v₀ a₀ a₀ b (e r v₀ a₀)
  · intro Y L m v a r v₀ _ a₀ b
    exact (t.switch.pull r).chooseAt v₀ a₀ a₀ b (e r v₀ a₀)

theorem reflexive (w₀ : Here E M w) : Has E (similar i C T s D x x) w :=
  openMotive (j:=i) (H:=diagonal i C T s D) h
    (fun r y₀ => (similarAt (h.pull r) y₀ y₀).typed) p w₀
    (fun r y₀ v₀ e => diagonalAt (h.pull r) y₀ v₀ e)

include q

theorem put (w₀ : Here E M w) (a₀ : TermAt E a (items i C T y))
    (g₀ : Has E (lit i C T D y a) w)
    (e : Has E (similar i C T s D x (child i C T y a)) w) :
    Has E (belongs i C T s D x y) w := by
  let g := (lightsAt h q).batch
  let n := (neighborsAt h p q).batch
  exact (contains h p q w₀).mpr ((g.guarded h.site n).witness h.site w₀ a₀
    ((paired (g.part a₀) (n.part a₀) w₀).mpr ⟨g₀,e⟩))

theorem useAt (w₀ : Here E M w) (z : Fixed E M l Q)
    (u : Has E (belongs i C T s D x y) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (items i C T y ∘ m) →
      Has L (lit i (C ∘ m) (T ∘ m) (D ∘ m) (y ∘ m) a) v →
      Has L (similar i (C ∘ m) (T ∘ m) (s.to m) (D ∘ m) (x ∘ m)
        (child i (C ∘ m) (T ∘ m) (y ∘ m) a)) v → Has L (Q ∘ m) v) :
    Has E Q w := by
  let g := (lightsAt h q).batch
  let n := (neighborsAt h p q).batch
  refine (g.guarded h.site n).obtainSome h.site z w₀ ((contains h p q w₀).mp u) ?_
  intro Y L m v a r v₀ f a₀ w
  let t := (paired (g.item r a₀) (n.item r a₀) v₀).mp w
  exact k r v₀ f a₀ t.1 t.2

omit q in
theorem registered (w₀ : Here E M w) (a₀ : TermAt E a (items i C T x))
    (g₀ : Has E (lit i C T D x a) w) :
    Has E (belongs i C T s D (child i C T x a) x) w :=
  let c := childAt h.syntaxAt.content h.syntaxAt.syntaxTy p a₀
  put h c p w₀ a₀ g₀ (reflexive h c w₀)

end

/-! The induction motive covers two arbitrary right names. Its height
does not depend on how many applications will be made at children. -/
section

variable [Kit]

def triangle (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) (x y z w : Obj X) :=
  line (atW (similar i C T s D x y) w)
    (line (atW (similar i C T s D x z) w) (atW (similar i C T s D y z) w))
def wedge (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) (x y w : Obj X) :=
  prod (Tree i C T) (triangle i (C ∘ Prod.fst) (T ∘ Prod.fst) (s.to Prod.fst)
    (D ∘ Prod.fst) (x ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd (w ∘ Prod.fst))
def allTwo (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) (x w : Obj X) :=
  prod (Tree i C T) (wedge i (C ∘ Prod.fst) (T ∘ Prod.fst) (s.to Prod.fst)
    (D ∘ Prod.fst) (x ∘ Prod.fst) Prod.snd (w ∘ Prod.fst))
def triangles (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (D : Grid X) : Grid X :=
  fun q x w => allTwo i C T s D (K x) (K w) q

variable [Supported i]
variable [Layered.Fits i] (h : Logic E i C T s M D)
include h
variable (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) (u : TermAt E z (Tree i C T))
include p q

include u in
theorem triangleAt (w₀ : Here E M w) :
    Form E (triangle i C T s D x y z w) i :=
  (funSpace ((similarAt h p q).typed.use w₀)
    (funSpace ((similarAt h p u).typed.use w₀)
      ((similarAt h q u).typed.use w₀))).level (by omega)

theorem wedgeAt (w₀ : Here E M w) : Form E (wedge i C T s D x y w) i := by
  let k := treeAt h.syntaxAt.content h.syntaxAt.syntaxTy
  let r := k.drop
  exact (makePi k (triangleAt (h.pull r) (p.pull r) (q.pull r) k.var
    (w₀.pull r))).level (Nat.max_self _)

omit q in
theorem trianglesAt (w₀ : Here E M w) :
    Form E (atW (Mahlo.Place.right (triangles i C T s D) x) w) i := by
  let k := treeAt h.syntaxAt.content h.syntaxAt.syntaxTy
  let r := k.drop
  exact (makePi k (wedgeAt (h.pull r) (p.pull r) k.var (w₀.pull r))).level (Nat.max_self _)

include u in
theorem useTriangle (w₀ : Here E M w)
    (a : Has E (Mahlo.Place.right (triangles i C T s D) x) w)
    (b : Has E (similar i C T s D x y) w) (c : Has E (similar i C T s D x z) w) :
    Has E (similar i C T s D y z) w := by
  let k := treeAt h.syntaxAt.content h.syntaxAt.syntaxTy
  let r := k.drop
  let t := h.pull r
  let f := p.pull r
  let w' := w₀.pull r
  let m := Able.atPoint k (wedgeAt t f k.var w') a q
  let l := Able.atPoint k (triangleAt t f (q.pull r) k.var w') m u
  let e := (similarAt h p u).typed.use w₀
  let g := (similarAt h q u).typed.use w₀
  exact (Able.arg l ((similarAt h p q).typed.use w₀) (funSpace e g) b).arg e g c

end

/-! A witness in the common tree is used twice, at possibly different
worlds. The induction hypothesis can be read in either order. -/
section

variable [Kit] [Supported i]
variable [Layered.Fits i] (h : Logic E i C T s M D)
include h
variable (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) (u : TermAt E z (Tree i C T))
include p q
include u

theorem middleStep {Q : Mahlo.Place.Row X} (w₀ : Here E M w)
    (e : Earlier E i C T M x (triangles i C T s D))
    (a₁ : Has E (similar i C T s D x y) w) (a₂ : Has E (similar i C T s D x z) w)
    (b₀ : TermAt E b (items i C T y)) (g₀ : Has E (lit i C T D y b) w)
    (goal : Fixed E M i Q) (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v c : Obj Y},
      Arrow L E m → Here L (M.to m) v → TermAt L c (items i C T z ∘ m) →
      Has L (lit i (C ∘ m) (T ∘ m) (D ∘ m) (z ∘ m) c) v →
      Has L (similar i (C ∘ m) (T ∘ m) (s.to m) (D ∘ m)
        (child i C T y b ∘ m) (child i (C ∘ m) (T ∘ m) (z ∘ m) c)) v →
      Has L (similar i (C ∘ m) (T ∘ m) (s.to m) (D ∘ m)
        (child i (C ∘ m) (T ∘ m) (z ∘ m) c) (child i C T y b ∘ m)) v →
      Has L (Q ∘ m) v) : Has E Q w := by
  let t := table h p q
  let l := ((t.bothWays w₀).mp ((matchesAt h p q w₀).mp a₁)).2
  let f := childAt h.syntaxAt.content h.syntaxAt.syntaxTy q b₀
  refine t.switch.proceed goal w₀ l b₀ g₀ ?_
  intro Y L m v a r v₀ d a₀ l₀ j
  let h' := h.pull r
  let p' := p.pull r
  let u' := u.pull r
  let g := childAt h'.syntaxAt.content h'.syntaxAt.syntaxTy p' a₀
  let b := (similarAt h p u).move r (w₀.pull r) v₀ d (a₂.pull r)
  let t' := table h' p' u'
  let o := ((t'.bothWays v₀).mp ((matchesAt h' p' u' v₀).mp b)).1
  refine t'.proceed (goal.pull r) v₀ o a₀ l₀ ?_
  intro Z N n w c r' w' d' c₀ l₁ j'
  let z' := r.comp r'
  let hh := h.pull z'
  let b' := childAt hh.syntaxAt.content hh.syntaxAt.syntaxTy (u.pull z') c₀
  let j₁ := (similarAt h' g (f.pull r)).move r' (v₀.pull r') w' d' (j.pull r')
  let a' := e z' w' (a₀.pull r')
  let f' := f.pull z'
  let b₁ := useTriangle hh (g.pull r') f' b' w' a' j₁ j'
  let b₂ := useTriangle hh (g.pull r') b' f' w' a' j' j₁
  exact k z' w' c₀ l₁ b₁ b₂

end

/-! Reflexivity plus the common-left rule yields symmetry and transitivity.
No use of the symmetry statement appears in the induction step. -/
section

variable [Kit] [Supported i]
variable [Layered.Fits i] (h : Logic E i C T s M D)
include h
variable (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) (u : TermAt E z (Tree i C T))
include p q
include u

theorem fromMiddle (w₀ : Here E M w)
    (e : Earlier E i C T M x (triangles i C T s D))
    (a₁ : Has E (similar i C T s D x y) w) (a₂ : Has E (similar i C T s D x z) w) :
    Has E (similar i C T s D y z) w := by
  let t := table h q u
  let l := similarAt h p q
  let j := similarAt h p u
  refine (matchesAt h q u w₀).mpr ((t.bothWays w₀).mpr ⟨t.write w₀ ?_,t.switch.write w₀ ?_⟩)
  · intro Y L m v b r v₀ path b₀ gate
    let k := t.pull r
    refine middleStep (h.pull r) (p.pull r) (q.pull r) (u.pull r) v₀ (e.pull r)
      (l.move r (w₀.pull r) v₀ path (a₁.pull r)) (j.move r (w₀.pull r) v₀ path (a₂.pull r))
      b₀ gate (k.any b₀) ?_
    intro Z N n w c g w₁ c₀ g₀ s₁ _
    exact (k.pull g).chooseAt w₁ (b₀.pull g) c₀ g₀ s₁
  · intro Y L m v b r v₀ path b₀ gate
    let k := t.switch.pull r
    refine middleStep (h.pull r) (p.pull r) (u.pull r) (q.pull r) v₀ (e.pull r)
      (j.move r (w₀.pull r) v₀ path (a₂.pull r)) (l.move r (w₀.pull r) v₀ path (a₁.pull r))
      b₀ gate (k.any b₀) ?_
    intro Z N n w c g w₁ c₀ g₀ _ s₁
    exact (k.pull g).chooseAt w₁ (b₀.pull g) c₀ g₀ s₁

theorem checkLinks (w₀ : Here E M w) (e : Earlier E i C T M x (triangles i C T s D)) :
    Able E (triangle i C T s D x y z w) := by
  let c := (similarAt h p q).typed.use w₀
  let d := (similarAt h p u).typed.use w₀
  let a := (similarAt h q u).typed.use w₀
  refine assumeAt c (funSpace d a) ?_
  intro Y L m r b
  refine assumeAt (d.wk r) (a.wk r) ?_
  intro Z N n l f
  let g := r.comp l
  exact fromMiddle (h.pull g) (p.pull g) (q.pull g) (u.pull g)
    (w₀.pull g) (e.pull g) (b.pull l) f

omit u in
theorem checkWedge (w₀ : Here E M w) (e : Earlier E i C T M x (triangles i C T s D)) :
    Able E (wedge i C T s D x y w) := by
  let k := treeAt h.syntaxAt.content h.syntaxAt.syntaxTy
  let r := k.drop
  exact Able.all k (triangleAt (h.pull r) (p.pull r) (q.pull r) k.var (w₀.pull r))
    (checkLinks (h.pull r) (p.pull r) (q.pull r) k.var (w₀.pull r) (e.pull r))

omit q u in
theorem checkAll (w₀ : Here E M w) (e : Earlier E i C T M x (triangles i C T s D)) :
    Has E (Mahlo.Place.right (triangles i C T s D) x) w := by
  let k := treeAt h.syntaxAt.content h.syntaxAt.syntaxTy
  let r := k.drop
  exact Able.all k (wedgeAt (h.pull r) (p.pull r) k.var (w₀.pull r))
    (checkWedge (h.pull r) (p.pull r) k.var (w₀.pull r) (e.pull r))

theorem middle (w₀ : Here E M w)
    (a₁ : Has E (similar i C T s D x y) w) (a₂ : Has E (similar i C T s D x z) w) :
    Has E (similar i C T s D y z) w := by
  refine useTriangle h p q u w₀
    (openMotive (j:=i) (H:=triangles i C T s D) h ?_ p w₀ ?_) a₁ a₂
  · intro Y L m a r a₀ Z N n v e v₀
    exact trianglesAt (h.pull (r.comp e)) (a₀.pull e) v₀
  · intro Y L m a v r a₀ v₀ e
    exact checkAll (h.pull r) a₀ v₀ e

omit u in
theorem symmetric (w₀ : Here E M w)
    (a₁ : Has E (similar i C T s D x y) w) : Has E (similar i C T s D y x) w :=
  middle h p q p w₀ a₁ (reflexive h p w₀)

theorem transitive (w₀ : Here E M w)
    (a₁ : Has E (similar i C T s D x y) w) (a₂ : Has E (similar i C T s D y z) w) :
    Has E (similar i C T s D x z) w :=
  middle h q p u w₀ (symmetric h p q w₀ a₁) a₂

end

/-! It suffices to test the literal children, with their guards,
after every actual context change and every later world. -/
section

variable [Kit] [Supported i]

def SubsetAt (E : Base X) (i : Nat) (C : Widths X) (T : Obj X) (s : Ops X) (M : Room X)
    (D : Grid X) (x y w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (items i C T x ∘ m) →
    Has L (lit i (C ∘ m) (T ∘ m) (D ∘ m) (x ∘ m) a) v →
    Has L (belongs i (C ∘ m) (T ∘ m) (s.to m) (D ∘ m)
      (child i (C ∘ m) (T ∘ m) (x ∘ m) a) (y ∘ m)) v

variable [Layered.Fits i] (h : Logic E i C T s M D)
include h
variable (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T)) (u : TermAt E z (Tree i C T))
include p q

theorem included (w₀ : Here E M w) (e : Has E (similar i C T s D x y) w) :
    SubsetAt E i C T s M D x y w := by
  intro Y L m v a r v₀ path a₀ g
  let l := h.pull r
  let f := p.pull r
  let u := q.pull r
  let c := childAt l.syntaxAt.content l.syntaxAt.syntaxTy f a₀
  let k := (similarAt h p q).move r (w₀.pull r) v₀ path (e.pull r)
  let t := table l f u
  let m' := ((t.bothWays v₀).mp ((matchesAt l f u v₀).mp k)).1
  exact (contains l c u v₀).mpr (t.read v₀ m' a₀ g)

theorem extent (w₀ : Here E M w) (e : SubsetAt E i C T s M D x y w)
    (f : SubsetAt E i C T s M D y x w) : Has E (similar i C T s D x y) w := by
  let t := table h p q
  refine (matchesAt h p q w₀).mpr ((t.bothWays w₀).mpr ⟨t.write w₀ ?_,t.switch.write w₀ ?_⟩)
  · intro Y L m v a r v₀ path a₀ g
    let l := h.pull r
    let c := childAt l.syntaxAt.content l.syntaxAt.syntaxTy (p.pull r) a₀
    exact (contains l c (q.pull r) v₀).mp (e r v₀ path a₀ g)
  · intro Y L m v a r v₀ path a₀ g
    let l := h.pull r
    let c := childAt l.syntaxAt.content l.syntaxAt.syntaxTy (q.pull r) a₀
    let k := t.switch.pull r
    refine useAt l c (p.pull r) v₀ (k.any a₀) (f r v₀ path a₀ g) ?_
    intro Z N n w b j w₁ _ b₀ g₁ s₁
    let u := h.pull (r.comp j)
    let d := childAt u.syntaxAt.content u.syntaxAt.syntaxTy (p.pull (r.comp j)) b₀
    exact (k.pull j).chooseAt w₁ (a₀.pull j) b₀ g₁ (symmetric u (c.pull j) d w₁ s₁)

theorem extensionality (w₀ : Here E M w) :
    Has E (similar i C T s D x y) w ↔
    SubsetAt E i C T s M D x y w ∧ SubsetAt E i C T s M D y x w :=
  ⟨fun e => ⟨included h p q w₀ e,included h q p w₀ (symmetric h p q w₀ e)⟩,
   fun e => extent h p q w₀ e.1 e.2⟩

include u

theorem changeMember (w₀ : Here E M w)
    (e : Has E (similar i C T s D x y) w) (k : Has E (belongs i C T s D x z) w) :
    Has E (belongs i C T s D y z) w := by
  refine useAt h p u w₀ (belongsAt h q u) k ?_
  intro Y L m v b r v₀ l₀ b₀ g₀ h₀
  let a := h.pull r
  let c := childAt a.syntaxAt.content a.syntaxAt.syntaxTy (u.pull r) b₀
  let f := (similarAt h p q).move r (w₀.pull r) v₀ l₀ (e.pull r)
  exact put a (q.pull r) (u.pull r) v₀ b₀ g₀
    (middle a (p.pull r) (q.pull r) c v₀ f h₀)

theorem changeSet (w₀ : Here E M w)
    (e : Has E (similar i C T s D y z) w) (k : Has E (belongs i C T s D x y) w) :
    Has E (belongs i C T s D x z) w := by
  refine useAt h p q w₀ (belongsAt h p u) k ?_
  intro Y L m v b r v₀ l₀ b₀ g₀ h₀
  let a := h.pull r
  let c := childAt a.syntaxAt.content a.syntaxAt.syntaxTy (q.pull r) b₀
  let f := included h q u w₀ e r v₀ l₀ b₀ g₀
  exact changeMember a c (p.pull r) (u.pull r) v₀ (symmetric a (p.pull r) c v₀ h₀) f

end

end Annotated.Layered.Unified.Width.SameLevel
