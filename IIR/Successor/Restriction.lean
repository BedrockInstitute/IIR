module

public import IIR.Successor.Adequacy

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth

section
/-! The first and the successor bases both reserve one Boolean bit. -/
variable [Book] [Recipes] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Annotated.Layered.Script.Arithmetic hiding K

theorem bitsOfCore (w : Point) {A B a b : Obj w.X}
    (l : Form w.base A (w.i+1)) (r : Form w.base B (w.i+1))
    (p : TermAt w.base a A) (q : TermAt w.base b B)
    (e : w.C = Width.Rise.core w.i A B) : Bits w := by
  let t := Width.Rise.toBit l r p q
  obtain ⟨P,Q,d⟩ : ∃ P Q, Split (bin w.view.syntaxAt.content) (bit w.base) P Q := by
    have u : ∀ {Z : Obj w.X} (z : Form w.base Z (w.i+1)),
        Z = Width.Rise.core w.i A B → ∃ P Q, Split (bin z) (bit w.base) P Q := by
      intro Z z eq
      subst Z
      exact ⟨_,_,t⟩
    exact u w.view.syntaxAt.content e
  exact bitsOfBin w d

end

section
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

section
open SetLogic (F cons)

section
/-! A matrix admits a guard code even after an arbitrary substitution
at the chosen point. Codes can be chosen separately in each context. -/
variable {P Q : frame.Truth k} {a b : Obj w.X}

structure Encodes (P : frame.Truth k) (w : Point) (ρ : w.args k) (a : Obj w.X) : Prop where
  code : TermAt w.base a w.T
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
    Has L (Mahlo.Place.right (w.deck ∘ m) (a ∘ m)) t ↔
      P.atW (w:=w.after r u) (fun j => w.past r u (ρ j))

def Readable (P : frame.Truth k) := ∀ (w : Point) (ρ : w.args k), ∃ a, Encodes P w ρ a

theorem Readable.mem (i j : Fin k) : Readable (localDiagram.val (.mem i j)) := by
  intro w ρ
  exact ⟨_,memberAt w.view.syntaxAt (ρ i).property (ρ j).property,fun _ _ => Iff.rfl⟩

omit [WithTrees] [WithComputation] in
theorem Encodes.here (p : Encodes P w ρ a) :
    w.sees (Mahlo.Place.right w.deck a) ↔ P.atW (w:=w) ρ :=
  p.reads (.refl _) w.here

omit [WithTrees] [WithComputation] in
theorem Encodes.pull (p : Encodes P w ρ a)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) :
    Encodes P (w.after r u) (fun j => w.past r u (ρ j)) (a ∘ m) :=
  ⟨p.code.pull r,fun l => p.reads (r.comp l)⟩

omit [WithTrees] [WithComputation] in
theorem Readable.both (p : Readable P) (q : Readable Q) : Readable (P.meet Q) := by
  intro w ρ
  obtain ⟨a,l⟩ := p w ρ
  obtain ⟨b,r⟩ := q w ρ
  refine ⟨_,w.view.syntaxAt.meet (.refl _) l.code r.code,?_⟩
  intro Y L m t v u
  exact (w.view.meet v (l.code.pull v) (r.code.pull v) u).trans
    (and_congr (l.reads v u) (r.reads v u))

omit [WithTrees] [WithComputation] in
theorem Encodes.flip (p : Encodes P w ρ a) :
    w.sees (Mahlo.Place.no w.room (Mahlo.Place.right w.deck a)) ↔ P.deny.atW (w:=w) ρ := by
  let f := w.view.fixed (.refl _) p.code
  constructor
  · intro g v l
    refine single l (fun v h => P.atW (w:=v) (fun j => h (ρ j)) → v.endAt) ?_
    intro Y L m t r u e b
    exact (w.site.pull r).refute (f.typed.pull r) (w.here.pull r) (g.pull r) u e
      ((p.reads r u).mpr b)
  · intro g
    refine w.site.dismiss f.typed w.here ?_
    intro Y L m t r u l b
    exact g (.along w r u l) ((p.reads r u).mp b)

omit [WithTrees] [WithComputation] in
theorem Readable.deny (p : Readable P) : Readable P.deny := by
  intro w ρ
  obtain ⟨a,l⟩ := p w ρ
  refine ⟨_,w.view.syntaxAt.deny (.refl _) l.code,?_⟩
  intro Y L m t v u
  exact (w.view.deny v (l.code.pull v) u).trans ((l.pull v u).flip)

omit [WithTrees] [WithComputation] in
theorem Readable.either (p : Readable P) (q : Readable Q) : Readable (P.join Q) :=
  (p.deny.both q.deny).deny

end

section
variable {P : frame.Truth (k+1)} {R : Family w.X}

section
/-! Install a code at the open child. At a new position pull that code
back along the map which still retains the child coordinate. -/
def lineEnv (w : Point) (x : w.D) (ρ : w.args k) :=
  cons (item w x) (move (line w x) ρ)

abbrev Living (P : frame.Truth (k+1)) (w : Point) (x : w.D) (ρ : w.args k) (R : Family w.X) :=
  Encodes P (fresh w x) (lineEnv w x ρ) R

theorem Living.pull (h : Living P w x ρ R)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) :
    Living P (w.after r u) (w.past r u x) (fun i => w.past r u (ρ i)) (Arithmetic.rebase R m) := by
  let i := indicesAt w x
  let d := r.pair i
  let j := indicesAt (w.after r u) (w.past r u x)
  let p := Encodes.pull h d (u.pull j.drop)
  have e : (fun l => (fresh w x).past d (u.pull j.drop) (lineEnv w x ρ l)) =
      lineEnv (w.after r u) (w.past r u x) (fun i => w.past r u (ρ i)) := by
    funext l
    cases l using Fin.cases <;> rfl
  rw [e] at p
  exact p

def checking (w : Point) (R : Family w.X) : Grid w.X :=
  fun q b => w.deck q (R (q,b))

theorem Living.row (h : Living P w x ρ R) :
    Rows w.base w.i w.T w.room w.deck (indices w x) (Function.curry R) (checking w R) := by
  refine ⟨indicesAt w x,?_⟩
  intro Y L m a r a₀
  exact Express.atom (w.view.pull r) (h.code.pull (insertOver r (indicesAt w x) a₀))

def across (w : Point) (x : w.D) (R : Family w.X) :=
  universal w.i w.C w.T w.s (dom w.i w.C w.T x.val) (Function.curry R)

theorem Living.test (h : Living P w x ρ R) :
    Express w.base w.i w.T w.room w.deck (across w x R)
      (gather (indices w x) (checking w R)) :=
  allRead w.view (domAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy x.property) h.row

theorem Living.verify (h : Living P w x ρ R) :
    w.sees (Mahlo.Place.right w.deck (across w x R)) ↔
      P.atW (w:=fresh w x) (lineEnv w x ρ) := by
  let i := indicesAt w x
  let k := h.row.batch
  refine h.test.here w.here |>.trans (Iff.trans ?_ (Encodes.here h))
  exact ⟨fun g => (k.pull i.drop).apply (w.here.pull i.drop) (g.pull i.drop) i.var,
    fun g => Mahlo.Able.all k.size (k.inside w.here) g⟩

end

section
/-! Read a bounded quantifier on the generic child. Membership at the
open child already includes every possible matching representative. -/
variable {A : F (k+1)}

omit [Book] [Recipes] [WithTrees] [WithComputation] in
theorem atSlot {M : Frame} {d : Diagram M} {v : M.World} {env : M.Env k v}
    (e : StableTest.Rise.Extends d v) (p : SetLogic.Pure A) (i : Fin k)
    (s : StableTest.Rise.Slot d (env i)) :
    d.Holds (cons s.item (M.move s.line env)) (SetLogic.imp (.mem 0 i.succ) A) ↔
      d.Holds env (SetLogic.ball i A) := by
  constructor
  · intro b
    have j : s.Children A env := by
      intro t f g
      have c : d.Holds (M.move f (cons s.item (M.move s.line env))) (SetLogic.imp (.mem 0 i.succ) A) :=
        Diagram.stronger (d:=d) (A:=SetLogic.imp (.mem 0 i.succ) A)
          (ρ:=cons s.item (M.move s.line env)) f (fun {u} => @b u)
      rw [Frame.insert] at c
      apply Diagram.applyAt (d:=d) (ρ:=cons (M.send f s.item) (M.move f (M.move s.line env)))
        (A:=.mem 0 i.succ) (B:=A) (fun {u} => @c u)
      exact (Diagram.lookup _ _ _).mpr (s.hits f g)
    apply Diagram.bounded (d:=d) (ρ:=env) (x:=i) (B:=A)
    intro t f y h
    exact s.below p e j f y h
  · intro b
    exact b s.line s.item

theorem narrow (p : SetLogic.Pure A) (w : Point) (ρ : w.args k) (i : Fin k) :
    (localDiagram.val (SetLogic.imp (.mem 0 i.succ) A)).atW (w:=fresh w (ρ i))
        (lineEnv w (ρ i) ρ) ↔
    (localDiagram.val (SetLogic.ball i A)).atW (w:=w) ρ :=
  atSlot (M:=frame) (d:=localDiagram) (v:=w) (env:=ρ) (extended w) p i (slot w (ρ i))

theorem Readable.every (p : SetLogic.Pure A) (q : Readable (localDiagram.val A))
    (i : Fin k) : Readable (localDiagram.val (SetLogic.ball i A)) := by
  intro w ρ
  let z : Readable (localDiagram.val (SetLogic.imp (.mem 0 i.succ) A)) :=
    by
      rw [SetLogic.imp,Diagram.val,Diagram.opposite]
      exact (Readable.mem (k:=k+1) 0 i.succ).deny.either q
  obtain ⟨c,d⟩ := z (fresh w (ρ i)) (lineEnv w (ρ i) ρ)
  have h : Living (localDiagram.val (SetLogic.imp (.mem 0 i.succ) A)) w (ρ i) ρ c := d
  refine ⟨_,h.test.code,?_⟩
  intro Y L m t r v
  exact (Living.verify (Living.pull h r v)).trans (narrow p _ (fun j => w.past r v (ρ j)) i)

theorem Readable.existsAt (p : SetLogic.Matrix A) (q : Readable (localDiagram.val A))
    (i : Fin k) : Readable (localDiagram.val (SetLogic.bex i A)) := by
  have d : Readable (localDiagram.val (SetLogic.neg A)) := by
    rw [Diagram.opposite]
    exact q.deny
  have t := (d.every p.dual.pure i).deny
  rw [← Diagram.opposite] at t
  simpa only [SetLogic.ball, SetLogic.bex, SetLogic.neg, SetLogic.neg_neg] using t

theorem matrix {A : F k} (p : SetLogic.Matrix A) : Readable (localDiagram.val A) := by
  induction p with
  | @pos n i j => exact Readable.mem i j
  | @negated n i j => exact (Readable.mem i j).deny
  | both _ _ l r => exact l.both r
  | either _ _ l r => exact l.either r
  | every h c => exact c.every h.pure _
  | some h c => exact c.existsAt h _

end

section
/-! Instantiate a matrix at the branch in hand. The result can be
read at any member equivalent to that branch. -/
open StableTest.Rise (Seen Same Equal)

def twig (w : Point) (x : w.D) {a : Obj w.X} (a₀ : TermAt w.base a (indices w x)) : w.D :=
  ⟨_,childAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy x.property a₀⟩

theorem Living.now (h : Living P w x ρ R) {a : Obj w.X} (a₀ : TermAt w.base a (indices w x)) :
    w.sees (Mahlo.Place.right w.deck (fill R a)) ↔
      P.atW (w:=w) (cons (twig w x a₀) ρ) := by
  let k := a₀.insert (indicesAt w x)
  let f := (fresh w x).past k w.here
  have e : (fun j => f (lineEnv w x ρ j)) = cons (twig w x a₀) ρ := by
    funext j
    cases j using Fin.cases <;> rfl
  have r := h.reads k w.here
  rw [e] at r
  exact r

theorem respond {A : F (k+1)} (w : Point) (ρ : w.args k) {x y : w.D}
    (p : SetLogic.Pure A) (e : related w x y) :
    Seen (M:=frame) (w:=w) (k:=k) localDiagram A ρ x ↔ Seen (M:=frame) (w:=w) (k:=k) localDiagram A ρ y := by
  have d : Same (M:=frame) (w:=w) localDiagram ρ ρ := fun _ => Equal.refl _ _
  exact (d.prepend ((extent w x y).mp e)).invariant (extended w) p

theorem Living.matched {A : F (k+1)}
    (h : Living (localDiagram.val A) w x ρ R) (p : SetLogic.Pure A)
    {a : Obj w.X} (a₀ : TermAt w.base a (indices w x))
    (e : related w y (twig w x a₀)) :
    w.sees (Mahlo.Place.right w.deck (fill R a)) ↔ Seen (M:=frame) (w:=w) (k:=k) localDiagram A ρ y :=
  (Living.now h a₀).trans (respond w ρ p e).symm

end

section
/-! Preserve the branch addresses, and conjoin the test with the
original guard. Both are read at the child, before changing representatives. -/
open Annotated.Layered.Mahlo (line)

def checked (w : Point) (x : w.D) (R : Family w.X) : Family w.X :=
  (w.s.to Prod.fst).meet
    (gate w.i (w.C ∘ Prod.fst) (w.T ∘ Prod.fst) (x.val ∘ Prod.fst) Prod.snd) R

def tester (w : Point) (x : w.D) (R : Family w.X) :=
  funOf (indices w x) w.T (checked w x R)

def chosen (w : Point) (x : w.D) (R : Family w.X) :=
  issue w.i w.C w.T (dom w.i w.C w.T x.val) (tester w x R) (down w.i w.C w.T x.val)

variable (h : Living P w x ρ R)
include h
theorem Living.checkedAt :
    TermAt (indicesAt w x).bind (checked w x R) (w.T ∘ Prod.fst) :=
  let v := indicesAt w x
  let d := w.view.syntaxAt.pull v.drop
  w.view.syntaxAt.meet v.drop (gateAt d.content d.syntaxTy (x.property.pull v.drop) v.var) h.code

theorem Living.testerAt :
    TermAt w.base (tester w x R) (Rules w.i w.C w.T (dom w.i w.C w.T x.val)) :=
  funLam (indicesAt w x) w.view.syntaxAt.syntaxTy h.checkedAt

theorem Living.chosenAt : TermAt w.base (chosen w x R) w.names :=
  let u := w.view.syntaxAt
  issueAt u.content u.syntaxTy (domAt u.content u.syntaxTy x.property)
    h.testerAt (downAt u.content u.syntaxTy x.property)

def Living.selectedName : w.D := ⟨chosen w x R,h.chosenAt⟩

theorem Living.indicesEq :
    Same w.base (indices w h.selectedName) (indices w x) (w.i+1) :=
  let u := w.view.syntaxAt
  itemsEq u.content u.syntaxTy (domAt u.content u.syntaxTy x.property)
    h.testerAt (downAt u.content u.syntaxTy x.property)

theorem Living.guarded {a : Obj w.X} (a₀ : TermAt w.base a (indices w x)) :
    w.sees (lit w.i w.C w.T w.deck (chosen w x R) a) ↔
      w.sees (lit w.i w.C w.T w.deck x.val a) ∧
      w.sees (Mahlo.Place.right w.deck (fill R a)) := by
  let b := w.view.syntaxAt
  let v := indicesAt w x
  let j := domAt b.content b.syntaxTy x.property
  let d := gateEq b.content b.syntaxTy j h.testerAt (downAt b.content b.syntaxTy x.property) a₀
  let e := beta v (b.syntaxTy.wk v.drop) h.checkedAt a₀
  exact (guardEq w.view (d.thenEq e) w.here).trans
    (w.view.meet (.refl _) (gateAt b.content b.syntaxTy x.property a₀)
      (h.code.pull (a₀.insert v)) w.here)

theorem Living.preserved {a : Obj w.X} (a₀ : TermAt w.base a (indices w x)) (y : w.D) :
    w.sees (similar w.i w.C w.T w.s w.deck y.val (child w.i w.C w.T (chosen w x R) a)) ↔
      related w y (twig w x a₀) :=
  let b := w.view.syntaxAt
  let j := domAt b.content b.syntaxTy x.property
  similarEq w.view (childEq b.content b.syntaxTy j h.testerAt
    (downAt b.content b.syntaxTy x.property) a₀) y.property w.here

end

end

section
open StableTest.Rise (Seen)
variable {A : F (k+1)} {R : Family w.X}

section
/-! Check separation in both directions at the time the representative
is obtained. The witness may be produced strictly later. -/
theorem Encodes.atMember {a : Obj w.X} (h : Encodes (localDiagram.val A) w (cons y ρ) a)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) :
    Has L (Mahlo.Place.right (w.deck ∘ m) (a ∘ m)) t ↔
    Seen (M:=frame) (w:=w.after r u) (k:=k) localDiagram A (fun j => w.past r u (ρ j)) (w.past r u y) := by
  have e : (fun j => w.past r u (cons y ρ j)) =
      cons (w.past r u y) (fun j => w.past r u (ρ j)) := by
    funext j
    cases j using Fin.cases <;> rfl
  have f := h.reads r u
  rw [e] at f
  exact f

theorem Living.exact (h : Living (localDiagram.val A) w x ρ R) (p : SetLogic.Matrix A) (y : w.D) :
    inside w y h.selectedName ↔
      inside w y x ∧ Seen (M:=frame) (w:=w) (k:=k) localDiagram A ρ y := by
  obtain ⟨a,d⟩ := matrix p w (cons y ρ)
  let s := w.view.fixed (.refl _) d.code
  let l := belongsAt w.view y.property x.property
  let o := w.site.meetAt l s
  constructor
  · intro e
    suffices z : w.sees (Mahlo.Place.both (w.i+1)
        (belongs w.i w.C w.T w.s w.deck y.val x.val) (Mahlo.Place.right w.deck a)) by
      obtain ⟨j,k⟩ := (paired l s w.here).mp z
      exact ⟨j,d.here.mp k⟩
    refine useAt w.view y.property h.chosenAt w.here o e ?_
    intro Y L m t b r v _ b₀ g n
    let u := w.after r v
    let j := Living.pull h r v
    let y' := w.past r v y
    let z := b₀.conv j.indicesEq
    let a₀ := (j.guarded z).mp g
    let e₀ := (j.preserved z y').mp n
    refine (paired (l.pull r) (s.pull r) v).mpr ⟨?_,?_⟩
    · exact put u.view y'.property (x.property.pull r) v z a₀.1 e₀
    · exact (d.atMember r v).mpr ((j.matched p.pure z e₀).mp a₀.2)
  · rintro ⟨e,h₁⟩
    refine useAt w.view y.property x.property w.here (belongsAt w.view y.property h.chosenAt) e ?_
    intro Y L m t b r v f b₀ g n
    let u := w.after r v
    let j := Living.pull h r v
    let y' := w.past r v y
    let a₀ := s.move r (w.here.pull r) v f ((d.here.mpr h₁).pull r)
    let l₀ := (d.atMember r v).mp a₀
    let m₀ := (j.matched (y:=y') p.pure b₀ n).mpr l₀
    exact put u.view y'.property j.chosenAt v (b₀.conv j.indicesEq.rev)
      ((j.guarded b₀).mpr ⟨g,m₀⟩) ((j.preserved b₀ y').mpr n)

end

section
/-! The same selected name works at all later points. -/
theorem filter (w : Point) (p : SetLogic.Matrix A) : StableTest.Rise.Filter localDiagram w A := by
  intro v _f ρ x
  obtain ⟨R,c⟩ := matrix p (fresh v x) (lineEnv v x ρ)
  have h : Living (localDiagram.val A) v x ρ R := c
  refine ⟨h.selectedName,?_⟩
  intro t g
  refine single g (fun t f => ∀ y : t.D, inside t y (f h.selectedName) ↔
    inside t y (f x) ∧ Seen (M:=frame) (w:=t) (k:=k) localDiagram A (fun j => f (ρ j)) y) ?_
  intro Y L m a r u _ y
  exact (Living.pull h r u).exact p y

theorem separate (w : Point) (p : SetLogic.Matrix A) :
    StableTest.Present localDiagram w (SetLogic.close (SetLogic.separate A)) :=
  (filter w p).fulfills

end

end

end

section
/-! Supply all non-collection jobs at once. Infinity is inherited
through Passage.finish from the recorded old domain. -/
open SetLogic (F)
open StableTest (Sheet Marks)
open StableTest.Rise (Jobs Payments)
variable {L : Sheet SetLogic.KP}

def Bills (w : Point) (L : Sheet SetLogic.KP) :=
  ∀ {n} (A : F (n+2)), SetLogic.Matrix A → StableTest.Marks L (SetLogic.close (SetLogic.collect A)) →
    Payments localDiagram w A

theorem jobs (b : Bits w) (h : Bills w L) : Jobs (scene w) L where
  pair := b.pairs
  union := unions w
  found := fun A _ _ => branches w A
  sub := fun _ p _ => filter w p
  pay := h

end

section
/-! Keep the prospective answer open. No bound is chosen when the
matrix is compiled. -/
open SetLogic (F cons)
open StableTest.Rise (Reply)
variable {C : F (k+2)} {R : Family w.X}

theorem tree (w : Point) : Form w.base w.names (w.i+1) :=
  treeAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy

structure Payload (w : Point) (C : F (k+2)) (ρ : w.args k) (x : w.D) (R : Family w.X) : Prop where
  code : TermAt (tree w).bind R (w.T ∘ Prod.fst)
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t) (z : (w.after r u).D),
    Has L (Mahlo.Place.right (w.deck ∘ m) (plug R m z.val)) t ↔
      Reply (M:=frame) (w:=w.after r u) (k:=k) localDiagram C
        (fun j => w.past r u (ρ j)) (w.past r u x) z

theorem payload (w : Point) (p : SetLogic.Matrix C) (ρ : w.args k) (x : w.D) :
    ∃ R, Payload w C ρ x R := by
  let k₀ := tree w
  let d := k₀.drop
  let q := w.here.pull d
  let y := w.after d q
  let a : y.D := ⟨_,k₀.var⟩
  let f := w.past d q
  let σ := cons a (cons (f x) (fun j => f (ρ j)))
  obtain ⟨R,h⟩ := matrix p y σ
  refine ⟨R,h.code,?_⟩
  intro Y L m t r u z
  let g := insertOver r k₀ z.property
  let b := h.reads g u
  have e : (fun j => y.past g u (σ j)) =
      cons z (cons (w.past r u x) (fun j => w.past r u (ρ j))) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [e] at b
  exact b

end

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain
