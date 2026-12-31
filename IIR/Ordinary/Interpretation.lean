module

public import IIR.Ordinary.OldParameters

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free

section
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}
variable {c : Table X} {P₁ Q₁ : Place.Row X}

theorem Agrees.congr (a : Agrees E i d c P Q)
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (d.room.to m) v → (Has L (P₁ ∘ m) v ↔ Has L (P ∘ m) v))
    (w : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L ((c.room i d).to m) v → (Has L (Q₁ ∘ m) v ↔ Has L (Q ∘ m) v)) :
    Agrees E i d c P₁ Q₁ := by
  intro Y L m x r x₀
  refine (w r x₀).trans ((a r x₀).trans ?_)
  constructor
  · rintro ⟨_,b,z⟩
    exact ⟨_,b,fun t v₀ e y => (u (r.comp t) v₀).mpr (z t v₀ e y)⟩
  · rintro ⟨_,b,z⟩
    exact ⟨_,b,fun t v₀ e y => (u (r.comp t) v₀).mp (z t v₀ e y)⟩

theorem atom [Deep i] (h : Built E i d c) (u : Registered E i d P)
    (b : Kept E d.room (c.room i d) (d.anchor i) i i P Q)
    (t : Testable E d (Place.no d.room P)) : Agrees E i d c P Q := by
  intro Y L m v r v₀
  refine (b.agrees r v₀).symm.trans ⟨?_,(h.pull r).leave (b.before.pull r) v₀ (u.pull r)⟩
  exact (h.pull r).arrive (b.before.pull r) v₀ (fun g => t (r.comp g))

end

section
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r f g J : Obj X}
variable {d : Data X} {p q z : Point X}

def Data.prices (d : Data X) (i : Nat) (g : Cases X) : Cases X :=
  ⟨g.ix, fun r j w => g.hits r j (d.anchor i r w)⟩

def Priced (E : Base X) (i : Nat) (d : Data X) (g : Cases X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (g.ix ∘ m) → Registered L i (d.to m) (Place.right (g.hits ∘ m) x)

variable {c : Table X} {j : Cases X} [Deep i] (h : Built E i d c)
  (o : InOrder E i ⟨d.room,j⟩) (a : Priced E i d j)
include h o a

theorem Built.bank : Bank E i (c.room i d) (d.prices i j) := by
  have z : Place.AddressClosure.Registry E i (c.room i d) (d.prices i j) :=
    ⟨o.quoted.bearing,fun r u x => o.quoted.prices r u (h.view.maps r x)⟩
  refine ⟨h.site,z,?_⟩
  intro Y L m t x r t₀ x₀ y
  let l := h.pull r
  have g := l.refuted ((o.quoted.pull r).fits t₀) (a r t₀) x₀ y
  obtain ⟨b,b₀,e⟩ := g
  refine (l.halt x₀).mpr ⟨b,b₀,?_⟩
  intro Z K n v f v₀ u w
  exact o.dense (r.comp f) (t₀.pull f) v₀ (e f v₀ u w)

theorem Built.extension (l : Initial E d t f) :
    ∃ e, Ground E i ⟨c.room i d,e⟩ ∧
      Enlarges E i ⟨d.room,j⟩ ⟨c.room i d,e⟩ (d.anchor i) (d.begin i t f) := by
  obtain ⟨b,v,w,p⟩ := (h.bank o a).signed
  refine ⟨b,⟨v.order,h.marked,w⟩,⟨o,v.order,h.view,?_⟩,h.starting l,
    Initial.parallel h.source l⟩
  intro Y L m x r x₀
  obtain ⟨y,y₀,k⟩ := p r x₀
  exact ⟨_,y₀,fun f v₀ z => k f v₀ z⟩

end

end Annotated.Layered.Mahlo.VTree.Inner

end

section
set_option maxHeartbeats 520000
set_option maxRecDepth 3200
namespace Annotated.Layered.Mahlo.ObjectTrees.Free.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Tableau
open Canopy (Recipes WithTrees)
open Place (side sideAt chooseSide)
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
    {m : Y → X} {i j l : Nat} {V W L A B a b u v f g t x y z P Q : Obj X}
open Place (Room Grid Site View Here cell atW)
open Place.AddressClosure (Cases Registry)
open Place.Registry (pad)
open VTree (localNames)
variable [Recipes]
variable {M N : Room X} {π : Place.Row X} {c : Cases X}

def litAt (i : Nat) (M N : Room X) (π : Place.Row X) (J R j x : Obj X) :=
  atW (VTree.Guard.meaning i M N π (Script.call J (localNames i M) R j)) x

structure Inventory (E : Base X) (i : Nat) (V A : Obj X) (M D : Room X)
    (π : Place.Row X) (c : Cases X) (J R S B : Obj X) : Prop where
  h : FamilyOf E i V A
  closed : Closed E i V A
  lower : Shows E i V A (void i)
  single : Shows E i V A (hold (unit i))
  two : Shows E i V A (pad 0 i (hold Write.bool))
  natural : Shows E i V A (pad 0 i (hold Counting.ℕᵢ))
  marks : Shows E i V A S
  letters : Shows E i V A J
  sites : Shows E i V A D.pt
  rules : Shows E i V A c.ix
  branchAt : ∀ {Y : Type} {F : Base Y} {m : Y → X} {s : Obj Y},
    Arrow F E m → TermAt F s (S ∘ m) →
      Shows F i (V ∘ m) (A ∘ m) (see i (S ∘ m) (B ∘ m) s)
  travelAt : ∀ {Y : Type} {F : Base Y} {m : Y → X} {x y : Obj Y},
    Arrow F E m → Here F (D.to m) x → Here F (D.to m) y →
      Shows F i (V ∘ m) (A ∘ m) (cell (D.rel ∘ m) x y)
  hitAt : ∀ {Y : Type} {F : Base Y} {m : Y → X} {e x : Obj Y},
    Arrow F E m → TermAt F e (c.ix ∘ m) → Here F (D.to m) x →
      Shows F i (V ∘ m) (A ∘ m) (cell (c.hits ∘ m) e x)
  lightAt : ∀ {Y : Type} {F : Base Y} {m : Y → X} {j x : Obj Y},
    Arrow F E m → TermAt F j (J ∘ m) → Here F (D.to m) x →
      Shows F i (V ∘ m) (A ∘ m) (litAt i (M.to m) (D.to m) (π ∘ m) (J ∘ m) (R ∘ m) j x)

variable {D : Room X} {J R S : Obj X}

namespace Inventory
variable (u₀ : Inventory E i V A M D π c J R S B)
include u₀

theorem pull (r : Arrow F E m) :
    Inventory F i (V ∘ m) (A ∘ m) (M.to m) (D.to m) (π ∘ m) (c.to m)
      (J ∘ m) (R ∘ m) (S ∘ m) (B ∘ m) :=
  ⟨u₀.h.pull r,u₀.closed.pull r,u₀.lower.pull r,u₀.single.pull r,u₀.two.pull r,
    u₀.natural.pull r,u₀.marks.pull r,u₀.letters.pull r,u₀.sites.pull r,u₀.rules.pull r,
    fun a => u₀.branchAt (r.comp a),fun a => u₀.travelAt (r.comp a),
    fun a => u₀.hitAt (r.comp a),fun a => u₀.lightAt (r.comp a)⟩

theorem branch {s : Obj X} (s₀ : TermAt E s S) : Shows E i V A (see i S B s) :=
  u₀.branchAt (.refl E) s₀

theorem travel (x₀ : Here E D x) (y₀ : Here E D y) : Shows E i V A (cell D.rel x y) :=
  u₀.travelAt (.refl E) x₀ y₀

theorem hit (e₀ : TermAt E a c.ix) (x₀ : Here E D x) : Shows E i V A (cell c.hits a x) :=
  u₀.hitAt (.refl E) e₀ x₀

theorem lit (j₀ : TermAt E a J) (x₀ : Here E D x) : Shows E i V A (litAt i M D π J R a x) :=
  u₀.lightAt (.refl E) j₀ x₀

end Inventory

end Annotated.Layered.Mahlo.ObjectTrees.Free.Width

end

set_option maxRecDepth 3600
set_option maxHeartbeats 600000

namespace Annotated.Layered.Mahlo.VTree.Press
open Annotated.Write hiding U
open Annotated.Layered.Script Place Guard
open Canopy (Recipes WithTrees)
open ObjectTrees (FamilyOf)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y u v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}

section
/-! Small formula trees have a single constructor. A node with letter a and children
φ(t) denotes ¬(a ∧ ∀ t, φ(t)). -/
def head (i : Nat) (V J : Obj X) := Couple.pairType i i V J
def tagged (i : Nat) (V J v a : Obj X) := Couple.pair i i V J v a
def pick (i : Nat) (V J x : Obj X) := Couple.left i i V J x
def letter (i : Nat) (V J x : Obj X) := Couple.right i i V J x
def spanAt (i : Nat) (V A J x : Obj X) := see i V A (pick i V J x)
def span (i : Nat) (V A J : Obj X) :=
  funOf (head i V J) (hold (U i)) (spanAt i (next V) (next A) (next J) Prod.snd)
def small (i : Nat) (V A J : Obj X) := treeOf i (head i V J) (span i V A J)
def toll (i : Nat) (V A J x : Obj X) := see i (head i V J) (span i V A J) x
def draw (i : Nat) (V A J x f : Obj X) := sup i (head i V J) (span i V A J) x f
def issue (i : Nat) (V A J v a f : Obj X) := draw i V A J (tagged i V J v a) f

variable [Deep i] (h : FamilyOf E i V A) (j : Form E J i)
include h j

theorem headAt : Form E (head i V J) i := (Couple.form h.base j).level (Nat.max_self i)

theorem spanForm (x₀ : TermAt E x (head i V J)) : Form E (spanAt i V A J x) i :=
  h.field (Couple.inside h.base j x₀)

theorem plan : FamilyOf E i (head i V J) (span i V A J) :=
  let d := headAt h j
  ⟨d,chooseType d (spanForm (h.pull d.drop) (j.wk d.drop) d.var)⟩

theorem smallAt [WithW] : Form E (small i V A J) i := (plan h j).tree

theorem tollEq (x₀ : TermAt E x (head i V J)) :
    Same E (toll i V A J x) (spanAt i V A J x) i :=
  let d := headAt h j
  letType d (spanForm (h.pull d.drop) (j.wk d.drop) d.var) x₀

theorem tagAt (v₀ : TermAt E v V) (a₀ : TermAt E a J) :
    TermAt E (tagged i V J v a) (head i V J) := Couple.pack h.base j v₀ a₀

theorem rootWidth (v₀ : TermAt E v V) (a₀ : TermAt E a J) :
    Same E (toll i V A J (tagged i V J v a)) (see i V A v) i :=
  (tollEq h j (tagAt h j v₀ a₀)).thenEq
    (imageSame h.base h.fibers (Couple.inside h.base j (tagAt h j v₀ a₀))
      (Couple.first h.base j v₀ a₀))

variable [WithW]
theorem childAt (v₀ : TermAt E v V) (a₀ : TermAt E a J)
    (f₀ : TermAt E f (line (see i V A v) (small i V A J))) :
    TermAt E f (line (toll i V A J (tagged i V J v a)) (small i V A J)) :=
  f₀.conv (funEq (h.field v₀) (rootWidth h j v₀ a₀).rev (smallAt h j).same)

theorem issueAt (v₀ : TermAt E v V) (a₀ : TermAt E a J)
    (f₀ : TermAt E f (line (see i V A v) (small i V A J))) :
    TermAt E (issue i V A J v a f) (small i V A J) :=
  (plan h j).cons (tagAt h j v₀ a₀) (childAt h j v₀ a₀ f₀)

end

section
/-! Iteration on ordinary W-types implements large elimination here. It returns a
guard of the original field directly, without an external choice. -/
variable [Recipes]

def shell (i : Nat) (M : Room X) (x I g : Obj X) :=
  Outer.opposite i M (Outer.meetName i M x (Outer.everyName i M I g))

def render (i : Nat) (M : Room X) (V A J B : Obj X) : Handler X := fun q a _ g =>
  shell i M (explain i M J B (letter i V J (hold a)))
    (toll i V A J (hold a)) (hold g) q

def expand (i : Nat) (M : Room X) (V A J B : Obj X) :=
  Annotated.Layered.Zero.iterate i (i+1) (head i V J) (span i V A J) (localNames i M) (render i M V A J B)

def renderList (i : Nat) (M : Room X) (T R I f : Obj X) :=
  chain I T (localNames i M) R f

omit [Book] in
theorem shellMove (i : Nat) (M : Room X) (x I f : Obj X) (m : Y → X) :
    shell i M x I f ∘ m = shell i (M.to m) (x ∘ m) (I ∘ m) (f ∘ m) := by
  unfold shell Outer.opposite
  rw [negateMove,Outer.meetMove,Outer.everyMove]
  rfl

omit [Book] in
theorem renderMove (i : Nat) (M : Room X) (V A J B : Obj X) (m : Y → X) :
    render i M V A J B ∘ m =
      render i (M.to m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) := by
  funext q a b t
  exact congrFun (shellMove i M (explain i M J B (letter i V J (hold a)))
    (toll i V A J (hold a)) (hold t) m) q

omit [Book] in
theorem rendered (i : Nat) (M : Room X) (V A J B x f g : Obj X) :
    applied (render i M V A J B) x f g =
      shell i M (explain i M J B (letter i V J x)) (toll i V A J x) g := by
  funext q
  let m : Unit → X := fun _ => q
  let r := congrFun (shellMove i M (explain i M J B (letter i V J (hold (x q))))
    (toll i V A J (hold (x q))) (hold (g q)) m) ()
  let t := congrFun (shellMove i M (explain i M J B (letter i V J x)) (toll i V A J x) g m) ()
  exact r.trans t.symm

variable [WithTrees] [Deep i]
theorem shellAt (e : View E i i M N π) (x₀ : TermAt E x (localNames i M))
    (l : Form E I i) (g₀ : TermAt E g (line I (localNames i M))) :
    TermAt E (shell i M x I g) (localNames i M) :=
  (Outer.oppositeOn e (Outer.meetAt e x₀ (Outer.everyTyped e l g₀))).code

variable (h : FamilyOf E i V A) (j : Form E J i)
    (e : View E i i M N π) (k : TermAt E B (line J (localNames i M)))
include h j e k

theorem renderAt :
    ObjectTrees.Step E i (head i V J) (span i V A J) (localNames i M) (render i M V A J B) := by
  intro Y L m a b g r a₀ _ g₀
  rw [renderMove,rendered]
  let u := h.pull r
  let q := j.wk r
  let l := e.pull r
  exact shellAt l (use q (localWords l.source).namesTy (k.pull r)
    (Couple.outside u.base q a₀)) ((plan u q).field a₀) g₀

variable [WithW] [Annotated.Layered.Zero.Up i]

theorem expandAt : TermAt E (expand i M V A J B) (line (small i V A J) (localNames i M)) :=
  Annotated.Layered.Zero.iterates (plan h j) (localWords e.source).namesTy (renderAt h j e k)

theorem drawEq (x₀ : TermAt E x (head i V J))
    (f₀ : TermAt E f (line (toll i V A J x) (small i V A J))) :
    let T := small i V A J
    let R := expand i M V A J B
    EqAt E (explain i M T R (draw i V A J x f))
      (shell i M (explain i M J B (letter i V J x)) (toll i V A J x)
        (renderList i M T R (toll i V A J x) f)) (localNames i M) :=
  changedRight
    (Annotated.Layered.Zero.iteratesBeta (plan h j) (localWords e.source).namesTy (renderAt h j e k) x₀ f₀)
    (rendered i M V A J B x f _)

end

section
/-! In the large recursion step, combine label projection with judgemental conversion
of the domain, retaining the given child function. -/
variable [Recipes]

omit [Book] in
theorem expandMove (i : Nat) (M : Room X) (V A J B : Obj X) (m : Y → X) :
    expand i M V A J B ∘ m =
    expand i (M.to m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) := by
  unfold expand
  rw [← renderMove]
  rfl

variable [WithTrees] [Deep i]
theorem shellChange (e : View E i i M N π)
    (t : Form E T i) (k : TermAt E R (line T (localNames i M)))
    (q : EqAt E a b (localNames i M)) (d : Same E I J i)
    (f₀ : TermAt E f (line I T)) :
    EqAt E (shell i M a I (renderList i M T R I f))
      (shell i M b J (renderList i M T R J f)) (localNames i M) := by
  let z := (localWords e.source).namesTy
  let p := (ObjectTrees.reflChange (.refl E)).more z q.first q.second q
  let r := p.more (univ z.bind i) d.first d.second d
  let w := z.drop.comp (univ z.bind i).drop
  have l : Form (univ z.bind i).bind Prod.snd i := (univ z.bind i).var
  let c := funSpace l (t.wk w)
  let u := r.more c f₀ (f₀.conv (funEq d.first d t.same)) f₀.same
  let b := w.comp c.drop
  let g := chainAt (l.wk c.drop) (t.wk b) (z.wk b) (k.pull b) c.var
  let v := u.onValue (z.wk b) (shellAt (e.pull b)
    (z.var.pull ((univ z.bind i).drop.comp c.drop)) (l.wk c.drop) g)
  rw [shellMove,shellMove] at v
  exact v

variable (h : FamilyOf E i V A) (j : Form E J i)
    (e : View E i i M N π) (k : TermAt E B (line J (localNames i M)))
include h j e k
variable [WithW] [Annotated.Layered.Zero.Up i]

theorem issueEq (v₀ : TermAt E v V) (a₀ : TermAt E a J)
    (f₀ : TermAt E f (line (see i V A v) (small i V A J))) :
    let T := small i V A J
    let R := expand i M V A J B
    EqAt E (explain i M T R (issue i V A J v a f))
      (shell i M (explain i M J B a) (see i V A v)
        (renderList i M T R (see i V A v) f)) (localNames i M) := by
  let n := childAt h j v₀ a₀ f₀
  let l := Couple.last h.base j v₀ a₀
  let u := arrowEq j (localWords e.source).namesTy k.same l.first l
  exact (drawEq h j e k (tagAt h j v₀ a₀) n).thenEq
    (shellChange e (smallAt h j) (expandAt h j e k) u (rootWidth h j v₀ a₀) n)

end

section
variable [Recipes] [WithTrees] [Deep i]

section
/-! Expand a family of small formulas pointwise and interpret the universal in the
original field. The two operations commute with substitution of open arguments. -/
variable (e : View E i i M N π) (t : Form E T i)
    (r : TermAt E R (line T (localNames i M)))
    (a₀ : Form E I i) (f₀ : TermAt E f (line I T))
include e t r a₀ f₀

theorem whole :
    Guard.Range E i (family i M.pt) N (forwards N π (words i M))
      I (renderList i M T R I f) (hi (series i M N π T R) I T f) := by
  let k := (localWords e.source).namesTy
  refine ⟨a₀,chainAt a₀ t k r f₀,?_⟩
  intro Y L m x u x₀
  rw [hiMove,seriesMove]
  let d := e.pull u
  let c := chainBeta (a₀.wk u) (t.wk u) (k.wk u) (r.pull u) (f₀.pull u) x₀
  exact (original d c.second).recode (Guard.along d) c.first c

theorem aggregate :
    Represents E i (family i M.pt) N (forwards N π (words i M))
      (Outer.everyName i M I (renderList i M T R I f))
      (gather I (hi (series i M N π T R) I T f)) :=
  (whole e t r a₀ f₀).all (Guard.along e) (litAlong e)

theorem shellRead (x₀ : TermAt E x (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words i M))
      (shell i M x I (renderList i M T R I f))
      (Place.no N (both i (meaning i M N π x)
        (gather I (hi (series i M N π T R) I T f)))) :=
  ((original e x₀).and (Guard.along e) (litAlong e) (aggregate e t r a₀ f₀)).not (Guard.along e) (litAlong e)

end

section
/-! At each node the large interpretation denies the conjunction of the old letter and
the small universal assertion. -/
variable (h : FamilyOf E i V A) (j : Form E J i)
    (e : View E i i M N π) (k : TermAt E B (line J (localNames i M)))
include h j e k
variable [WithW] [Annotated.Layered.Zero.Up i]

theorem clause (v₀ : TermAt E v V) (a₀ : TermAt E a J)
    (f₀ : TermAt E f (line (see i V A v) (small i V A J))) :
    let T := small i V A J
    let R := expand i M V A J B
    Means E i M N π T R (issue i V A J v a f)
      (Place.no N (both i (den i M N π J B a)
        (gather (see i V A v) (hi (series i M N π T R) (see i V A v) T f)))) :=
  let y := issueEq h j e k v₀ a₀ f₀
  let l := use j (localWords e.source).namesTy k a₀
  (shellRead e (smallAt h j) (expandAt h j e k) (h.field v₀) f₀ l).recode
    (Guard.along e) y.first y

theorem rawClause (x₀ : TermAt E x (head i V J))
    (f₀ : TermAt E f (line (toll i V A J x) (small i V A J))) :
    let T := small i V A J
    let R := expand i M V A J B
    let D := toll i V A J x
    Means E i M N π T R (draw i V A J x f)
      (Place.no N (both i (den i M N π J B (letter i V J x))
        (gather D (hi (series i M N π T R) D T f)))) :=
  let y := drawEq h j e k x₀ f₀
  let l := use j (localWords e.source).namesTy k (Couple.outside h.base j x₀)
  (shellRead e (smallAt h j) (expandAt h j e k) ((plan h j).field x₀) f₀ l).recode
    (Guard.along e) y.first y

end

end

end Annotated.Layered.Mahlo.VTree.Press

namespace Annotated.Layered.Mahlo.VTree.Orchard
open Annotated.Write hiding U
open Annotated.Layered.Script Place Menu
open Annotated.Layered.Tableau (Test Coin)
open Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I A p q t u v x y z a b : Obj X}

section
/-! The list index lies in Uᵢ and its values may lie in Uᵢ₊₁. An object-level path
records an occurrence of the original value. -/
def Seed (E : Base X) (i : Nat) (A p x : Obj X) : Prop :=
  ∃ a, TermAt E a (classOf i A p) ∧ Coin E (i+1) A x (item i A p a)

theorem Seed.pull (h : Seed E i A p x) (r : Arrow L E m) :
    Seed L i (A ∘ m) (p ∘ m) (x ∘ m) :=
  h.elim fun _ u => ⟨_,u.1.pull r,u.2.pull r⟩

variable [Deep i]
theorem seedForm (h : Form E A (i+1)) (p₀ : Ready E i A p)
    (x₀ : TermAt E x A) :
    Say E (i+1) (fun L m => Seed L i (A ∘ m) (p ∘ m) (x ∘ m)) := by
  let s := arity h p₀
  have g := itemAt (h.wk s.drop) (p₀.pull s.drop) s.var
  exact Say.reply s (Say.embody (idForm (h.wk s.drop) (x₀.pull s.drop) g)) (Nat.le_succ i)

theorem Seed.enlarge (u : Seed E i A p x) (h : Form E A (i+1)) (x₀ : TermAt E x A)
    (e : Includes E i A p q) : Seed E i A q x := by
  obtain ⟨a,a₀,t⟩ := u
  obtain ⟨b,b₀,r⟩ := e (.refl E) a₀
  exact ⟨b,b₀,t.trans (.ofEq h r.first r) h x₀ r.first r.second⟩

end

section
/-! Test all entries of a small list together, quantifying over arbitrary open changes
of base. -/
variable {H : Test X} [Deep i]

def Each (E : Base X) (i : Nat) (A p : Obj X) (H : Test X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a : Obj Y⦄,
    Arrow L E m → TermAt L a (classOf i A p ∘ m) →
      H.run L m (item i (A ∘ m) (p ∘ m) a)

omit [Deep i] in
theorem Each.pull (u : Each E i A p H) (r : Arrow L E m) :
    Each L i (A ∘ m) (p ∘ m) (H.to m) := by
  intro Z K n a e
  exact u (r.comp e)

theorem eachForm (h : Form E A (i+1)) (p₀ : Ready E i A p)
    (d : Test.Real E (i+1) A H) :
    Say E (i+1) (fun L m => Each L i (A ∘ m) (p ∘ m) (H.to m)) := by
  let z := arity h p₀
  exact Say.each z (d z.drop (itemAt (h.wk z.drop) (p₀.pull z.drop) z.var)) (Nat.le_succ i)

theorem Each.part (u : Each E i A p H) (h : Form E A (i+1))
    (d : Test.Real E (i+1) A H) (b : Includes E i A q p) : Each E i A q H := by
  intro Y L m a r a₀
  obtain ⟨y,y₀,e⟩ := b r a₀
  let w := h.wk r
  exact Test.Real.transport (Test.Real.pull d r) w e.second e.first (.ofEq w e.second e.rev) (u r y₀)

end

end Annotated.Layered.Mahlo.VTree.Orchard
