module

public import IIR.Ordinary.Widths

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 520000
set_option maxRecDepth 3200
namespace Annotated.Layered.Mahlo.ObjectTrees.Free.Menu
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Tableau
open Canopy (Recipes WithTrees)
open Place (side sideAt chooseSide)
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
    {m : Y → X} {i j l : Nat} {V W L A B a b u v f g t x y z P Q : Obj X}
open Place (Question Say)
variable {p q r s c e : Obj X} {d : Family X}

section
def rows (i : Nat) (V A W : Obj X) := line (see i (next V) (next A) Prod.snd) (next W)
def list (i : Nat) (V A W : Obj X) := Place.Parcel.packed i V (rows i V A W)
def tag (i : Nat) (V A W e f : Obj X) := link i V (rows i V A W) e f
def code (i : Nat) (V A W p : Obj X) := ObjectTrees.fst i V (rows i V A W) p
def read (i : Nat) (V A W p : Obj X) := ObjectTrees.snd i V (rows i V A W) p
def dom (i : Nat) (V A W p : Obj X) := see i V A (code i V A W p)
def item (i : Nat) (V A W p x : Obj X) := Script.call (dom i V A W p) W (read i V A W p) x

def Includes (E : Base X) (i : Nat) (V A W p q : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃x : Obj Y⦄,
    Arrow F E m → TermAt F x (dom i V A W p ∘ m) →
    ∃ y, TermAt F y (dom i V A W q ∘ m) ∧
      Coin F i (W ∘ m) (item i (V ∘ m) (A ∘ m) (W ∘ m) (p ∘ m) x)
        (item i (V ∘ m) (A ∘ m) (W ∘ m) (q ∘ m) y)

theorem Includes.pull (a : Includes E i V A W p q) (r : Arrow F E m) :
    Includes F i (V ∘ m) (A ∘ m) (W ∘ m) (p ∘ m) (q ∘ m) := by
  intro Z G n x t
  exact a (r.comp t)

variable [Deep i] (h : FamilyOf E i V A) (k : Form E W i)
include h k

theorem packet : Pairing E i (list i V A W) V (rows i V A W) :=
  Place.Parcel.pairing h.base ((funSpace ((h.pull h.base.drop).field h.base.var)
    (k.wk h.base.drop)).level (Nat.max_self i))

theorem listAt : Form E (list i V A W) i := (packet h k).total

theorem codeAt (p₀ : TermAt E p (list i V A W)) : TermAt E (code i V A W p) V :=
  (packet h k).left p₀

theorem domAt (p₀ : TermAt E p (list i V A W)) : Form E (dom i V A W p) i :=
  h.field (codeAt h k p₀)

theorem readAt (p₀ : TermAt E p (list i V A W)) :
    TermAt E (read i V A W p) (line (dom i V A W p) W) :=
  (packet h k).right p₀

theorem itemAt (p₀ : TermAt E p (list i V A W)) (x₀ : TermAt E x (dom i V A W p)) :
    TermAt E (item i V A W p x) W :=
  use (domAt h k p₀) k (readAt h k p₀) x₀

end

section
variable [Deep i] (h : FamilyOf E i V A) (k : Form E W i)
include h k
variable (e₀ : TermAt E e V) (f₀ : TermAt E f (line (see i V A e) W))
include e₀ f₀

theorem tagAt : TermAt E (tag i V A W e f) (list i V A W) :=
  (packet h k).join e₀ f₀

theorem tagCode : EqAt E (code i V A W (tag i V A W e f)) e V :=
  (packet h k).beta₁ e₀ f₀

theorem tagDom : Same E (dom i V A W (tag i V A W e f)) (see i V A e) i :=
  imageSame h.base h.fibers (codeAt h k (tagAt h k e₀ f₀)) (tagCode h k e₀ f₀)

theorem tagRead : EqAt E (read i V A W (tag i V A W e f)) f (line (see i V A e) W) :=
  (packet h k).beta₂ e₀ f₀

theorem tagged (x₀ : TermAt E x (see i V A e)) :
    EqAt E (item i V A W (tag i V A W e f) x) (Script.call (see i V A e) W f x) W :=
  (arrowAlong (tagDom h k e₀ f₀).rev k.same (tagRead h k e₀ f₀).rev x₀.same).rev

omit e₀ f₀ in
theorem empty (v : Width.Shows E i V A (void i)) :
    ∃ p, TermAt E p (list i V A W) ∧ Same E (dom i V A W p) (void i) i := by
  obtain ⟨c,j,t⟩ := v
  let g := (VTree.trivializeAt i k).conv (funEq (voidType E i) t.rev k.same)
  exact ⟨_,tagAt h k j g,(tagDom h k j g).thenEq t⟩

omit e₀ f₀ in
theorem singleton (v : Width.Shows E i V A (hold (unit i))) (x₀ : TermAt E x W) :
    ∃ p, TermAt E p (list i V A W) ∧ ∃ y, TermAt E y (dom i V A W p) ∧
      EqAt E (item i V A W p y) x W := by
  obtain ⟨c,j,t⟩ := v
  let d := h.field j
  let g := funLam d k (x₀.pull d.drop)
  let y := (Script.sole E i).conv t.rev
  exact ⟨_,tagAt h k j g,_,y.conv (tagDom h k j g).rev,
    (tagged h k j g y).thenEq (beta d (k.wk d.drop) (x₀.pull d.drop) y)⟩

end

section
variable [Deep i] (h : FamilyOf E i V A) (k : Form E W i)
  (p₀ : TermAt E p (list i V A W)) (q₀ : TermAt E q (list i V A W))
include h k p₀ q₀

theorem Includes.consume {P : Question (X × Word)} (e : Includes E i V A W p q)
    (s : Say k.bind j P)
    (v : ∀ {y : Obj X}, TermAt E y (dom i V A W q) →
      P E (fun a => (a,item i V A W q y a)))
    {x : Obj X} (x₀ : TermAt E x (dom i V A W p)) [Layered.Fits j] :
    P E (fun a => (a,item i V A W p x a)) := by
  obtain ⟨y,y₀,c⟩ := e (.refl _) x₀
  let u := itemAt h k p₀ x₀
  let w := itemAt h k q₀ y₀
  exact (c.rev k u w).subst k w u s (v y₀)

theorem Includes.chain (r₀ : TermAt E r (list i V A W))
    (e : Includes E i V A W p q) (g : Includes E i V A W q r) :
    Includes E i V A W p r := by
  intro Y F m x a x₀
  obtain ⟨y,y₀,c⟩ := e a x₀
  obtain ⟨z,z₀,b⟩ := g a y₀
  let hh := h.pull a
  let kk := k.wk a
  exact ⟨z,z₀,c.trans b kk (itemAt hh kk (p₀.pull a) x₀) (itemAt hh kk (q₀.pull a) y₀)
    (itemAt hh kk (r₀.pull a) z₀)⟩

omit q₀ in
theorem Includes.alongEq (d₀ : EqAt E p q (list i V A W)) : Includes E i V A W p q := by
  intro Y F m x a x₀
  let hh := h.pull a
  let kk := k.wk a
  let w := listAt hh kk
  let uu := hh.pull w.drop
  let vv := kk.wk w.drop
  let b := p₀.pull a
  let l := d₀.pull a
  let j := sameFill w (domAt uu vv w.var) b l.second l
  let g := sameBody w (funSpace (domAt uu vv w.var) vv) (readAt uu vv w.var) b l.second l
  exact ⟨x,x₀.conv j,Coin.ofEq kk (itemAt hh kk b x₀) (arrowAlong j kk.same g x₀.same)⟩

end

section
variable {T : Obj X}

def Holds (E : Base X) (i : Nat) (V A W T f p : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃x : Obj Y⦄,
    Arrow F E m → TermAt F x (T ∘ m) →
    ∃ y, TermAt F y (dom i V A W p ∘ m) ∧
      Coin F i (W ∘ m) (Script.call (T ∘ m) (W ∘ m) (f ∘ m) x)
        (item i (V ∘ m) (A ∘ m) (W ∘ m) (p ∘ m) y)

variable [Deep i] (h : FamilyOf E i V A) (k : Form E W i)
include h k

theorem host (d₀ : Form E T i) (v : Width.Covers E i V A T)
    (f₀ : TermAt E f (line T W)) :
    ∃ p, TermAt E p (list i V A W) ∧ Holds E i V A W T f p := by
  obtain ⟨e,e₀,t,t₀,onTo⟩ := v
  let w := h.field e₀
  let r := chainAt w d₀ k f₀ t₀
  refine ⟨_,tagAt h k e₀ r,?_⟩
  intro Y F m x b x₀
  obtain ⟨y,y₀,c⟩ := onTo b x₀
  let hh := h.pull b
  let kk := k.wk b
  let dd := d₀.wk b
  let v₀ := r.pull b
  let u := use (w.wk b) dd (t₀.pull b) y₀
  let a := Width.mapped dd kk (f₀.pull b) u x₀ c
  let z := (tagged hh kk (e₀.pull b) v₀ y₀).thenEq
    (chainBeta (w.wk b) dd kk (f₀.pull b) (t₀.pull b) y₀)
  let j := use dd kk (f₀.pull b) x₀
  exact ⟨y,y₀.conv (tagDom hh kk (e₀.pull b) v₀).rev,
    (a.rev kk z.second j).trans (Coin.ofEq kk z.second z.rev) kk j z.second z.first⟩

end

section
variable {J : Obj X}

def labels (i : Nat) (V A W : Obj X) (P : Family X) :=
  dom i (next V) (next A) (next W) P
def domain (i : Nat) (V A W J : Obj X) (P : Family X) :=
  Place.Parcel.packed i J (labels i V A W P)
def listed (i : Nat) (V A W : Obj X) (P : Family X) :=
  item i (again V) (again A) (again W) (next P) Prod.snd

variable [Deep i] (h : FamilyOf E i V A) (k : Form E W i)
  {P₀ : Family X}
  (j₀ : Form E J i) (ps : TermAt j₀.bind P₀ (next (list i V A W)))
include h k j₀ ps

theorem pairs : Pairing E i (domain i V A W J P₀) J (labels i V A W P₀) :=
  Place.Parcel.pairing j₀ (domAt (h.pull j₀.drop) (k.wk j₀.drop) ps)

theorem listing :
    TermAt (pairs h k j₀ ps).tail.bind (listed i V A W P₀) (again W) :=
  let r := (pairs h k j₀ ps).tail
  let v := j₀.drop.comp r.drop
  itemAt (h.pull v) (k.wk v) (ps.pull r.drop) r.var

omit j₀ ps in
theorem merge (c : Width.Closed E i V A) (j₀ : Form E J i)
    (z : Width.Shows E i V A J) (ps : TermAt j₀.bind P₀ (next (list i V A W))) :
    ∃ q, TermAt E q (list i V A W) ∧
      Includes j₀.bind i (next V) (next A) (next W) P₀ (next q) := by
  let s := pairs h k j₀ ps
  let l := listing h k j₀ ps
  let v := c.use j₀ z (codeAt (h.pull j₀.drop) (k.wk j₀.drop) ps)
  obtain ⟨q,q₀,u⟩ := host h k s.total v (s.flatAt k l)
  refine ⟨q,q₀,?_⟩
  intro Y F m y r y₀
  let t := j₀.drop.comp r
  let x₀ := j₀.var.pull r
  let j := s.pull t
  let d₀ := l.pull ((t.pair s.first).pair s.tail)
  let eq := j.flatBeta (k.wk t) d₀ x₀ y₀
  obtain ⟨a,a₀,l'⟩ := u t (j.join x₀ y₀)
  let e := k.wk t
  exact ⟨a,a₀,(Coin.ofEq e eq.second eq.rev).trans l' e eq.second eq.first
    (itemAt (h.pull t) e (q₀.pull t) a₀)⟩

end

section
open Place.Registry (pad up down plus retract)
open Annotated.Layered.Script.Arithmetic (branchAt branchSame branchLeft branchRight)
variable [Deep i] (h : FamilyOf E i V A) (k : Form E W i)
include h k

theorem both (c : Width.Closed E i V A) (w : Width.Shows E i V A (pad 0 i (hold Write.bool)))
    (p₀ : TermAt E p (list i V A W)) (q₀ : TermAt E q (list i V A W)) :
    ∃ s, TermAt E s (list i V A W) ∧ Includes E i V A W p s ∧ Includes E i V A W q s := by
  let u := bit E
  let z := (timesForm u (one E i)).level (Nat.zero_max i)
  let x := plus (j := i) u (trueBit E)
  let y := plus (j := i) u (falseBit E)
  let b := listAt h k
  let t := Arithmetic.branchAt (b.wk z.drop) (p₀.pull z.drop) (q₀.pull z.drop)
    (project (bit z.bind) (one z.bind i) z.var)
  obtain ⟨s,s₀,v⟩ := merge h k c z w t
  let xx := v.pull (x.insert z)
  let yy := v.pull (y.insert z)
  let e := (branchSame b p₀ q₀ (retract (j := i) u (trueBit E))).thenEq (branchLeft b p₀ q₀)
  let d := (branchSame b p₀ q₀ (retract (j := i) u (falseBit E))).thenEq (branchRight b p₀ q₀)
  exact ⟨s,s₀,Includes.chain h k p₀ e.first s₀ (Includes.alongEq h k p₀ e.rev) xx,
    Includes.chain h k q₀ d.first s₀ (Includes.alongEq h k q₀ d.rev) yy⟩

end

end Annotated.Layered.Mahlo.ObjectTrees.Free.Menu

end

section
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

section
/-! Expand the small guard operations directly into local guards of the original
field. The same computation laws must hold for every change of base and every
projection from it. -/
structure Ops (X : Type) where
  yes : Obj X
  no : Obj X
  opposite : Place.Row X
  meet : Grid X
  all : Grid X

def Ops.to (s : Ops X) (m : Y → X) : Ops Y :=
  ⟨s.yes ∘ m,s.no ∘ m,s.opposite ∘ m,s.meet ∘ m,s.all ∘ m⟩

def Ops.flip (s : Ops X) (x : Obj X) := atW s.opposite x
def Ops.pair (s : Ops X) (x y : Obj X) := cell s.meet x y
def Ops.plus (s : Ops X) (x y : Obj X) := s.flip (s.pair (s.flip x) (s.flip y))
def Ops.every (s : Ops X) (v f : Obj X) := cell s.all v f

variable [Recipes] {s : Ops X}

def explain (i : Nat) (M : Room X) (T R x : Obj X) :=
  call T (localNames i M) R x
def den (i : Nat) (M N : Room X) (π : Place.Row X) (T R x : Obj X) :=
  meaning i M N π (explain i M T R x)
def series (i : Nat) (M N : Room X) (π : Place.Row X) (T R : Obj X) : Grid X :=
  hi (values i (family i M.pt) N (forwards N π (words i M))) T (localNames i M) R
abbrev Means (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X) (T R x : Obj X)
    (P : Place.Row X) :=
  Represents E i (family i M.pt) N (forwards N π (words i M)) (explain i M T R x) P

structure Syntax (E : Base X) (i : Nat) (M : Room X) (V A T R : Obj X) (s : Ops X) : Prop where
  widths : FamilyOf E i V A
  small : Form E T i
  decoder : TermAt E R (line T (localNames i M))
  yesAt : TermAt E s.yes T
  noAt : TermAt E s.no T
  flipAt : ∀ {x}, TermAt E x T → TermAt E (s.flip x) T
  pairAt : ∀ {x y}, TermAt E x T → TermAt E y T → TermAt E (s.pair x y) T
  everyAt : ∀ {v f}, TermAt E v V → TermAt E f (line (see i V A v) T) → TermAt E (s.every v f) T

structure Logic (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (V A T R : Obj X) (s : Ops X) : Prop extends Syntax E i M V A T R s where
  view : View E i i M N π
  on : ∀ {w}, Here E N w → Has E (den i M N π T R s.yes) w
  off : ∀ {w}, Here E N w → Has E (den i M N π T R s.no) w → Halt E N w
  negative : ∀ {x}, TermAt E x T →
    Means E i M N π T R (s.flip x) (Place.no N (den i M N π T R x))
  together : ∀ {x y}, TermAt E x T → TermAt E y T →
    Means E i M N π T R (s.pair x y) (both i (den i M N π T R x) (den i M N π T R y))
  complete : ∀ {v f}, TermAt E v V → TermAt E f (line (see i V A v) T) →
    Means E i M N π T R (s.every v f)
      (gather (see i V A v) (hi (series i M N π T R) (see i V A v) T f))

def Program (E : Base X) (i : Nat) (M : Room X) (V A T R : Obj X) (s : Ops X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y}, Arrow L E m →
    View L i i (M.to m) N π →
    Logic L i (M.to m) N π (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m) (s.to m)

theorem Program.pull (c : Program E i M V A T R s) (r : Arrow L E m) :
    Program L i (M.to m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m) (s.to m) :=
  fun t => c (r.comp t)

theorem Program.localAt (c : Program E i M V A T R s) (g : View E i i M N π) :
    Logic E i M N π V A T R s := c (.refl E) g

theorem Syntax.plusAt (c : Syntax E i M V A T R s) (x₀ : TermAt E x T) (y₀ : TermAt E y T) :
    TermAt E (s.plus x y) T := c.flipAt (c.pairAt (c.flipAt x₀) (c.flipAt y₀))

end

section
variable [Recipes] [WithTrees] [Deep i] {s : Ops X}
variable {P Q : Place.Row X} {I : Obj X}

/-! Substitute previously represented rows into the readings of conjunction and
negation to obtain arbitrary binary disjunctions. -/
namespace Logic
variable (c : Logic E i M N π V A T R s)
include c

theorem value (x₀ : TermAt E x T) : TermAt E (explain i M T R x) (localNames i M) :=
  use c.small (localWords c.view.source).namesTy c.decoder x₀

theorem evaluated (x₀ : TermAt E x T) : Means E i M N π T R x (den i M N π T R x) :=
  original c.view (c.value x₀)

theorem deny (x₀ : TermAt E x T) (r : Means E i M N π T R x P) :
    Means E i M N π T R (s.flip x) (Place.no N P) := by
  let t := c.negative x₀
  let k := c.view.target
  refine ⟨t.code,r.row.flip k,?_⟩
  intro Y L m v e v₀
  refine (t.reads e v₀).trans ?_
  exact (k.pull e).exchange ((c.evaluated x₀).row.typed.pull e)
    (r.row.typed.pull e) v₀ fun j w₀ => r.reads (e.comp j) w₀

theorem combine (x₀ : TermAt E x T) (y₀ : TermAt E y T) (r : Means E i M N π T R x P)
    (d : Means E i M N π T R y Q) :
    Means E i M N π T R (s.pair x y) (both i P Q) := by
  let t := c.together x₀ y₀
  refine ⟨t.code,c.view.target.meetAt r.row d.row,?_⟩
  intro Y L m v e v₀
  refine (t.reads e v₀).trans ?_
  exact (paired ((c.evaluated x₀).row.pull e) ((c.evaluated y₀).row.pull e) v₀).trans
    ((and_congr (r.reads e v₀) (d.reads e v₀)).trans (paired (r.row.pull e) (d.row.pull e) v₀).symm)

theorem either (x₀ : TermAt E x T) (y₀ : TermAt E y T) :
    Means E i M N π T R (s.plus x y) (optionRow i N (den i M N π T R x) (den i M N π T R y)) :=
  c.deny (c.pairAt (c.flipAt x₀) (c.flipAt y₀))
    (c.combine (c.flipAt x₀) (c.flipAt y₀) (c.negative x₀) (c.negative y₀))

end Logic

section
/-! Interpret families of codes as stable rows evaluated at arbitrary open arguments. -/
omit [Book] [WithTrees] [Deep i] in
theorem denMove (i : Nat) (M N : Room X) (π : Place.Row X) (T R x : Obj X) (m : Y → X) :
    den i M N π T R x ∘ m =
      den i (M.to m) (N.to m) (π ∘ m) (T ∘ m) (R ∘ m) (x ∘ m) :=
  meaningMove i _ _ π _ m

omit [Book] [WithTrees] [Deep i] in
theorem seriesMove (i : Nat) (M N : Room X) (π : Place.Row X) (T R : Obj X) (m : Y → X) :
    series i M N π T R ∘ m =
      series i (M.to m) (N.to m) (π ∘ m) (T ∘ m) (R ∘ m) := by
  unfold series
  rw [hiMove,valueMove]
  rfl

theorem batch (u : View E i i M N π) (t₀ : Form E T i)
    (r₀ : TermAt E R (line T (localNames i M))) :
    Batch E N i i T (series i M N π T R) :=
  (read u).guards t₀ r₀

omit [WithTrees] [Deep i] [Recipes] in
theorem over {d : Grid X} (u : Batch E N i i T d) (a : Form E I i)
    (f₀ : TermAt E f (line I T)) : Batch E N i i I (hi d I T f) :=
  ⟨a,fun r x₀ => u.item r (use (a.wk r) (u.size.wk r) (f₀.pull r) x₀)⟩

theorem Logic.rows (c : Logic E i M N π V A T R s) : Batch E N i i T (series i M N π T R) :=
  batch c.view c.small c.decoder

theorem Logic.subs (c : Logic E i M N π V A T R s)
    (a₀ : Form E I i) (f₀ : TermAt E f (line I T)) :
    Batch E N i i I (hi (series i M N π T R) I T f) := over c.rows a₀ f₀

end

end

end Annotated.Layered.Mahlo.VTree.Press

end

/-! Use one fixed site. Truth values are decoded from a small type;
the type of branches does not have to contain any universe. -/
set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a b f g J : Obj X}

structure Data (X : Type) where
  room : Room X
  V : Obj X
  A : Obj X
  W : Obj X
  T : Obj X
  val : Grid X

def Data.to (d : Data X) (m : Y → X) : Data Y :=
  ⟨d.room.to m, d.V ∘ m, d.A ∘ m, d.W ∘ m, d.T ∘ m, d.val ∘ m⟩

structure Point (X : Type) where
  base : Obj X
  test : Obj X
  ask : Obj X

def Point.to (p : Point X) (m : Y → X) : Point Y :=
  ⟨p.base ∘ m, p.test ∘ m, p.ask ∘ m⟩

variable {d : Data X} {p q z : Point X}

def Data.truth (d : Data X) (t : Obj X) := Place.right d.val t
def Data.query (d : Data X) (f w : Obj X) := call d.W d.T f w

def Data.lists (d : Data X) (i : Nat) := ObjectTrees.Free.Menu.list i d.V d.A d.W
def Data.slots (d : Data X) (i : Nat) (l : Obj X) := ObjectTrees.Free.Menu.dom i d.V d.A d.W l
def Data.atSlot (d : Data X) (i : Nat) (l x : Obj X) :=
  ObjectTrees.Free.Menu.item i d.V d.A d.W l x

structure SiteData (E : Base X) (i : Nat) (d : Data X) : Prop where
  site : Site E i d.room
  rows : Batch E d.room i i d.T d.val
  widths : FamilyOf E i d.V d.A
  options : Form E d.W i
  closed : Width.Closed E i d.V d.A
  two : Width.Shows E i d.V d.A (Place.Registry.pad 0 i (hold Write.bool))
  one : Width.Shows E i d.V d.A (hold (unit i))
  none : Width.Shows E i d.V d.A (void i)

theorem SiteData.pull (s : SiteData E i d) (h : Arrow L E m) : SiteData L i (d.to m) :=
  ⟨s.site.pull h,s.rows.pull h,s.widths.pull h,s.options.wk h,s.closed.pull h,
    s.two.pull h,s.one.pull h,s.none.pull h⟩

structure Valid (E : Base X) (d : Data X) (p : Point X) : Prop where
  here : Here E d.room p.base
  test : TermAt E p.test d.T
  ask : TermAt E p.ask (line d.W d.T)

theorem Valid.pull (k : Valid E d p) (h : Arrow L E m) : Valid L (d.to m) (p.to m) :=
  ⟨k.here.pull h,k.test.pull h,k.ask.pull h⟩

theorem SiteData.ask (s : SiteData E i d) (p₀ : Valid E d p) (x₀ : TermAt E x d.W) :
    TermAt E (d.query p.ask x) d.T :=
  use s.options s.rows.size p₀.ask x₀

theorem SiteData.askAt (s : SiteData E i d) (p₀ : Valid E d p) (x₀ : TermAt E x d.W) :
    Fixed E d.room i (d.truth (d.query p.ask x)) := s.rows.part (s.ask p₀ x₀)

theorem SiteData.listAt [Deep i] (s : SiteData E i d) : Form E (d.lists i) i :=
  ObjectTrees.Free.Menu.listAt s.widths s.options

end Annotated.Layered.Mahlo.VTree.Inner
