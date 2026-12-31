module

public import IIR.Ordinary.Worlds

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3600
set_option maxHeartbeats 600000

namespace Annotated.Layered.Mahlo.VTree.Orchard
open Annotated.Write hiding U
open Annotated.Layered.Script Place Menu
open Annotated.Layered.Tableau (Test Coin)
open Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I A p q t u v x y z a b : Obj X}
variable [Recipes] [WithTrees] [Deep i]

section
/-! Record a generic index and judgemental equations for each original edge and its
guard. -/
variable (h : Form E F (i+1)) (p₀ : Ready E i (Name i F) p)
include h p₀

theorem sampleAt : TermAt (packet h p₀).tail.bind (sample i F p) (again F) := by
  let g := packet h p₀
  let t := g.first.drop.comp g.tail.drop
  let z : Ready g.tail.bind i (Name i (again F)) (again p) := p₀.pull t
  exact attend (h.wk t) z (g.first.var.pull g.tail.drop) g.tail.var

theorem lampsAt : TermAt E (lamps i F p) (line (edges i F p) F) :=
  (packet h p₀).flatAt h (sampleAt h p₀)

theorem lampsBeta (a₀ : TermAt E a (roster i F p))
    (b₀ : TermAt E b (Ix i F (owner i F p a))) :
    ∃ z, TermAt E z (edges i F p) ∧
      EqAt E (call (edges i F p) F (lamps i F p) z) (light i F p a b) F :=
  let g := packet h p₀
  ⟨_,g.join a₀ b₀,g.flatBeta h (sampleAt h p₀) a₀ b₀⟩

end

section
open Guard AddressClosure
variable {M N : Room X} {π σ : Place.Row X} {d : Field X} {f : Obj X}

section
/-! Register an old guard as a single letter. Later readings project the supplied
arguments individually, with no assumption that every name in the domain qualifies. -/
def Signs (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (I f : Obj X) (c : Cases X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {e : Field Y} {σ : Place.Row Y}
    {z : Obj Y}, Arrow L E m → Ground L i e → View L i i (N.to m) e.room σ →
    Carry L e.room (c.to m) e.cases σ → TermAt L z (I ∘ m) →
    let g := call (I ∘ m) (localNames i (M.to m)) (f ∘ m) z
    Kept L (N.to m) e.room σ i i
      (meaning i (M.to m) (N.to m) (π ∘ m) g)
      (meaning i (M.to m) e.room (Place.raw σ (π ∘ m)) g)

theorem register (u : View E i i M N π) (a : Form E I i)
    (f₀ : TermAt E f (line I (localNames i M))) :
    ∃ c : Cases X, Registry E i N c ∧ Founded E N c ∧ Signs E i M N π I f c := by
  let w := u.pull a.drop
  let g := use (a.wk a.drop) (localWords w.source).namesTy (f₀.pull a.drop) a.var
  obtain ⟨z,t,h⟩ := Small.all u.target a (support w g)
  let j := order u.target t
  refine ⟨tests i N z,j.quoted,j.dense,?_⟩
  intro Y L m e σ x r b v k x₀
  let p : Projection L i ((stage i N z).to m) e σ := ⟨j.pull r,b.toInOrder,v,k⟩
  let y := use (a.wk r) (localWords (u.pull r).source).namesTy (f₀.pull r) x₀
  exact Guard.uncode (u.pull r) p y (h r b p.asLink (.refl L) x₀)

end

section
/-! Change only the covers on the field. Keep its points, advances, stopping condition
and return map. -/
def ReservedAt (E : Base X) (i : Nat) (M : Room X) (π : Place.Row X)
    (I f : Obj X) (d : Field X) : Prop := Signs E i M d.room π I f d.cases

theorem enrich (g : Ground E i d) (u : View E i i M d.room π)
    (a : Form E I i) (f₀ : TermAt E f (line I (localNames i M))) :
    ∃ b, Ground E i ⟨d.room,b⟩ ∧ Enlarges E i d ⟨d.room,b⟩ unitRow unitRow ∧
      ReservedAt E i M π I f ⟨d.room,b⟩ := by
  obtain ⟨c,k,t,y⟩ := register u a f₀
  let l : Bank E i d.room d.cases := ⟨g.site,g.quoted,g.dense⟩
  let b : Bank E i d.room c := ⟨g.site,k,t⟩
  obtain ⟨p,w,v,h⟩ := l.splice b
  obtain ⟨j,q,m,r⟩ := w.signed
  let e : Field X := ⟨d.room,j⟩
  have z : Ground E i e := ⟨q.order,g.name,m⟩
  let n := Enlarges.refl g.toInOrder
  refine ⟨j,z,⟨⟨g.toInOrder,z.toInOrder,n.down.view,v.chain r⟩,n.start,n.back⟩,?_⟩
  intro Y L m₀ a σ x s p₀ v₀ w₀ x₀
  exact y s p₀ v₀ (Carry.seq (Carry.pull (h.chain r) s) w₀ v₀.maps) x₀

end

section
/-! Register the full list of descendants of the parameter to be covered and all its
edges on the same field, retaining the original points. -/
structure Stock (E : Base X) (i : Nat) (M : Room X) (π : Place.Row X)
    (d : Field X) (x p : Obj X) : Prop where
  menu : Ready E i (Name i (localNames i M)) p
  origin : Seed E i (Name i (localNames i M)) p x
  closed : Closed E i (localNames i M) p
  table : ReservedAt E i M π (edges i (localNames i M) p) (lamps i (localNames i M) p) d

theorem stock (g : Ground E i d) (u : View E i i M d.room π)
    (x₀ : TermAt E x (Name i (localNames i M))) :
    ∃ b p, Ground E i ⟨d.room,b⟩ ∧ Enlarges E i d ⟨d.room,b⟩ unitRow unitRow ∧
      Stock E i M π ⟨d.room,b⟩ x p := by
  let h := (localWords u.source).namesTy
  obtain ⟨p,p₀,s,c⟩ := directory h x₀
  obtain ⟨b,t,r,k⟩ := enrich g u (packet h p₀).total (lampsAt h p₀)
  exact ⟨b,p,t,r,p₀,s,c,k⟩

omit [WithTrees]
  [Deep i] in
theorem Stock.read (a₀ : Stock E i M π d x p) {e : Field Y} {σ : Place.Row Y}
    {z w : Obj Y} (r : Arrow L E m) (h : Ground L i e)
    (v : Projection L i (d.to m) e σ) (c : TermAt L z (edges i (localNames i M) p ∘ m))
    (w₀ : Here L e.room w) :
    let g := call (edges i (localNames i M) p ∘ m) (localNames i (M.to m))
      (lamps i (localNames i M) p ∘ m) z
    Has L (reading e.room σ (meaning i (M.to m) (d.room.to m) (π ∘ m) g)) w ↔
    Has L (meaning i (M.to m) e.room (Place.raw σ (π ∘ m)) g) w :=
  (a₀.table r h v.view v.passage c).here w₀

end

end

end Annotated.Layered.Mahlo.VTree.Orchard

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
/-! Specify only an empty width, a two-element width and a constantly true letter.
Each operation uses one node of the object syntax, possibly followed by negation. -/
open Place.Registry (pad forget up)

structure Settings (X : Type) where
  sun : Obj X
  zero : Obj X
  two : Obj X

def Settings.to (d : Settings X) (m : Y → X) : Settings Y :=
  ⟨d.sun ∘ m,d.zero ∘ m,d.two ∘ m⟩

def halves (i : Nat) := @pad X 0 i (hold Write.bool)
def sidePick (i : Nat) (T x y : Obj X) :=
  funOf (halves i) T (Menu.pick i (next T) (next x) (next y)
    (forget 0 i (hold Write.bool) Prod.snd))

structure Setup (E : Base X) (i : Nat) (V A J : Obj X) (d : Settings X) : Prop where
  widths : FamilyOf E i V A
  alphabet : Form E J i
  sun : TermAt E d.sun J
  zero : TermAt E d.zero V
  two : TermAt E d.two V
  closed : Same E (see i V A d.zero) (void i) i
  divided : Same E (see i V A d.two) (halves i) i

def stage (i : Nat) (V A J : Obj X) (d : Settings X) (v f : Obj X) :=
  issue i V A J v d.sun f
def neg (i : Nat) (V A J : Obj X) (d : Settings X) (x : Obj X) :=
  stage i V A J d d.two (sidePick i (small i V A J) x x)
def con (i : Nat) (V A J : Obj X) (d : Settings X) (x y : Obj X) :=
  neg i V A J d (stage i V A J d d.two (sidePick i (small i V A J) x y))
def each (i : Nat) (V A J : Obj X) (d : Settings X) (v f : Obj X) :=
  neg i V A J d (stage i V A J d v f)
def leaf (i : Nat) (V A J : Obj X) (d : Settings X) (x : Obj X) :=
  issue i V A J d.zero x (trivialize i i (small i V A J))
def atom (i : Nat) (V A J : Obj X) (d : Settings X) (x : Obj X) :=
  neg i V A J d (leaf i V A J d x)

def operations (i : Nat) (V A J : Obj X) (d : Settings X) : Ops X :=
  ⟨atom i V A J d d.sun,leaf i V A J d d.sun,fun q x => neg i V A J d (hold x) q,
    fun q x y => con i V A J d (hold x) (hold y) q,
    fun q v f => each i V A J d (hold v) (hold f) q⟩

variable {d : Settings X} {H : Grid X} {P Q : Place.Row X}

theorem Setup.pull (p : Setup E i V A J d) (r : Arrow L E m) :
    Setup L i (V ∘ m) (A ∘ m) (J ∘ m) (d.to m) :=
  ⟨p.widths.pull r,p.alphabet.wk r,p.sun.pull r,p.zero.pull r,p.two.pull r,
    p.closed.pull r,p.divided.pull r⟩

omit [Book] in
theorem operationsMove (i : Nat) (V A J : Obj X) (d : Settings X) (m : Y → X) :
    (operations i V A J d).to m = operations i (V ∘ m) (A ∘ m) (J ∘ m) (d.to m) := by cases i <;> rfl

end

section
variable {d : Settings X} {H : Grid X} {P Q : Place.Row X}

section
/-! Judgemental conversion of the two-element width leaves the selected object term
unchanged. -/
open Place.Registry (pad up forget)
variable [Deep i] (p : Form E T i) (x₀ : TermAt E x T) (y₀ : TermAt E y T)
include p x₀ y₀

omit p x₀ y₀ in
theorem halvesAt (E : Base X) (i : Nat) [Layered.Fits i] : Form E (halves i) i :=
  (timesForm (bit E) (one E i)).level (Nat.zero_max i)

theorem sidePickAt : TermAt E (sidePick i T x y) (line (halves i) T) :=
  let z := halvesAt E i
  funLam z p (Menu.pickAt (p.wk z.drop) (x₀.pull z.drop) (y₀.pull z.drop)
    (project (bit _) (one _ i) z.var))

theorem sidePickBeta (a₀ : TermAt E a (halves i)) :
    EqAt E (call (halves i) T (sidePick i T x y) a)
      (Menu.pick i T x y (forget 0 i (hold Write.bool) a)) T :=
  let z := halvesAt E i
  Script.beta z (p.wk z.drop) (Menu.pickAt (p.wk z.drop) (x₀.pull z.drop) (y₀.pull z.drop)
    (project (bit _) (one _ i) z.var)) a₀

variable (l : Same E I (halves i) i)
include l
theorem halvesChoice : TermAt E (sidePick i T x y) (line I T) :=
  (sidePickAt p x₀ y₀).conv (funEq (halvesAt E i) l.rev p.same)

theorem halvesBeta (a₀ : TermAt E a I) :
    EqAt E (call I T (sidePick i T x y) a)
      (Menu.pick i T x y (forget 0 i (hold Write.bool) a)) T :=
  (arrowAlong l p.same (halvesChoice p x₀ y₀ l).same a₀.same).thenEq
    (sidePickBeta p x₀ y₀ (a₀.conv l))

theorem halvesSelect (b : Bool) :
    EqAt E (call I T (sidePick i T x y) (up 0 i (hold Write.bool) (side b)))
      (if b then x else y) T :=
  (halvesBeta p x₀ y₀ l ((Registry.plus (j:=i) (bit E) (sideAt E b)).conv l.rev)).thenEq
    (Menu.pickBeta p x₀ y₀ b)

end

section
/-! Elimination on a generic Boolean variable gives both directions of the universal
interpretation for the two-element code. -/
variable [Deep i]

omit [Deep i] in
theorem follow (h : Batch E N i i T H) (q : EqAt E x y T) (w₀ : Here E N w) :
    Has E (Place.right H x) w → Has E (Place.right H y) w :=
  fun t => t.byEq (sameFill h.size (h.inside w₀) q.first q.second q)

theorem byBit (h : Batch E N i i T H) (x₀ : TermAt E x T) (y₀ : TermAt E y T)
    (w₀ : Here E N w) (t : Has E (Place.right H x) w) (r : Has E (Place.right H y) w)
    (b₀ : TermAt E b (hold Write.bool)) :
    Has E (Place.right H (Menu.pick i T x y b)) w := by
  let l := bit E
  let p := Menu.pickAt (h.size.wk l.drop) (x₀.pull l.drop) (y₀.pull l.drop) l.var
  let q := (h.item l.drop p).typed.use (w₀.pull l.drop)
  refine bySides q ?_ b₀
  intro a
  refine follow h (Orchard.pickSide h.size x₀ y₀ a).rev w₀ ?_
  cases a
  · exact r
  · exact t

theorem pickRead (h : Batch E N i i T H) (x₀ : TermAt E x T) (y₀ : TermAt E y T)
    (s : Same E I (halves i) i) (w₀ : Here E N w) :
    Has E (gather I (hi H I T (sidePick i T x y))) w ↔
      Has E (Place.right H x) w ∧ Has E (Place.right H y) w := by
  let d := over h s.first (halvesChoice h.size x₀ y₀ s)
  constructor
  · intro a₁
    have q : ∀ b : Bool, Has E (Place.right H (if b then x else y)) w := by
      intro b
      refine follow h (halvesSelect h.size x₀ y₀ s b) w₀ ?_
      exact d.apply w₀ a₁ ((Registry.plus (j:=i) (bit E) (sideAt E b)).conv s.rev)
    exact ⟨q true,q false⟩
  · rintro ⟨u,v⟩
    refine d.bring w₀ ?_
    intro Y L m a r a₀
    let z := halvesBeta (h.size.wk r) (x₀.pull r) (y₀.pull r) (s.pull r) a₀
    refine follow (N:=N.to m) (H:=H ∘ m) (x:=Menu.pick i (T ∘ m) (x ∘ m) (y ∘ m) (Registry.forget 0 i (hold Write.bool) a)) (h.pull r) z.rev (w₀.pull r) ?_
    exact byBit (h.pull r) (x₀.pull r) (y₀.pull r) (w₀.pull r) (u.pull r) (v.pull r)
      (project (bit _) (one _ i) (a₀.conv (s.pull r)))

end

section
/-! The same bound on the syntax accommodates small trees over the specified width and
over the two-element width. -/
omit [Book] in
theorem negMove (i : Nat) (V A J : Obj X) (d : Settings X) (x : Obj X) (m : Y → X) :
    neg i V A J d x ∘ m =
      neg i (V ∘ m) (A ∘ m) (J ∘ m) (d.to m) (x ∘ m) := rfl

omit [Book] in
theorem negOp (i : Nat) (V A J : Obj X) (d : Settings X) (x : Obj X) :
    (operations i V A J d).flip x = neg i V A J d x := by
  funext q
  let m : Unit → X := fun _ => q
  let a := congrFun (negMove i V A J d (hold (x q)) m) ()
  let b := congrFun (negMove i V A J d x m) ()
  exact a.trans b.symm

omit [Book] in
theorem conMove (i : Nat) (V A J : Obj X) (d : Settings X) (x y : Obj X) (m : Y → X) :
    con i V A J d x y ∘ m =
      con i (V ∘ m) (A ∘ m) (J ∘ m) (d.to m) (x ∘ m) (y ∘ m) := rfl

omit [Book] in
theorem conOp (i : Nat) (V A J : Obj X) (d : Settings X) (x y : Obj X) :
    (operations i V A J d).pair x y = con i V A J d x y := by
  funext q
  let m : Unit → X := fun _ => q
  let a := congrFun (conMove i V A J d (hold (x q)) (hold (y q)) m) ()
  let b := congrFun (conMove i V A J d x y m) ()
  exact a.trans b.symm

omit [Book] in
theorem eachMove (i : Nat) (V A J : Obj X) (d : Settings X) (x y : Obj X) (m : Y → X) :
    each i V A J d x y ∘ m =
      each i (V ∘ m) (A ∘ m) (J ∘ m) (d.to m) (x ∘ m) (y ∘ m) := rfl

omit [Book] in
theorem eachOp (i : Nat) (V A J : Obj X) (d : Settings X) (x y : Obj X) :
    (operations i V A J d).every x y = each i V A J d x y := by
  funext q
  let m : Unit → X := fun _ => q
  let a := congrFun (eachMove i V A J d (hold (x q)) (hold (y q)) m) ()
  let b := congrFun (eachMove i V A J d x y m) ()
  exact a.trans b.symm

namespace Setup
variable [Deep i] [WithW] (p : Setup E i V A J d)
include p

theorem form : Form E (small i V A J) i := smallAt p.widths p.alphabet

theorem stepAt (v₀ : TermAt E v V) (f₀ : TermAt E f (line (see i V A v) (small i V A J))) :
    TermAt E (stage i V A J d v f) (small i V A J) :=
  issueAt p.widths p.alphabet v₀ p.sun f₀

theorem chooseAt (x₀ : TermAt E x (small i V A J)) (y₀ : TermAt E y (small i V A J)) :
    TermAt E (sidePick i (small i V A J) x y) (line (see i V A d.two) (small i V A J)) :=
  halvesChoice p.form x₀ y₀ p.divided

theorem flipAt (x₀ : TermAt E x (small i V A J)) :
    TermAt E (neg i V A J d x) (small i V A J) :=
  p.stepAt p.two (p.chooseAt x₀ x₀)

theorem pairAt (x₀ : TermAt E x (small i V A J)) (y₀ : TermAt E y (small i V A J)) :
    TermAt E (con i V A J d x y) (small i V A J) :=
  p.flipAt (p.stepAt p.two (p.chooseAt x₀ y₀))

theorem everyAt (v₀ : TermAt E v V) (f₀ : TermAt E f (line (see i V A v) (small i V A J))) :
    TermAt E (each i V A J d v f) (small i V A J) :=
  p.flipAt (p.stepAt v₀ f₀)

theorem barrenAt :
    TermAt E (trivialize i i (small i V A J)) (line (see i V A d.zero) (small i V A J)) :=
  (trivializeAt i p.form).conv (funEq (voidType E i) p.closed.rev p.form.same)

theorem leafAt (x₀ : TermAt E x J) :
    TermAt E (leaf i V A J d x) (small i V A J) :=
  issueAt p.widths p.alphabet p.zero x₀ p.barrenAt

theorem atomAt (x₀ : TermAt E x J) :
    TermAt E (atom i V A J d x) (small i V A J) :=
  p.flipAt (p.leafAt x₀)

theorem syntaxAt [Recipes] [WithTrees] [Annotated.Layered.Zero.Up i]
    (e : View E i i M N π) (k : TermAt E B (line J (localNames i M))) :
    Syntax E i M V A (small i V A J) (expand i M V A J B) (operations i V A J d) := by
  refine ⟨p.widths,p.form,expandAt p.widths p.alphabet e k,p.atomAt p.sun,p.leafAt p.sun,?_,?_,?_⟩
  · intro x u
    rw [negOp]
    exact p.flipAt u
  · intro x y a b
    rw [conOp]
    exact p.pairAt a b
  · intro x y a b
    rw [eachOp]
    exact p.everyAt a b

end Setup

end

section
/-! Remove the constantly true conjunct under negation and eliminate double negation. -/
variable [Recipes] [WithTrees] [Deep i]
variable {F : Obj X} {D : Grid X}
variable (s : Site E i N)

omit [WithTrees]
  [Deep i] in
theorem replace (u : Represents E i F N D x P) (q : Fixed E N i Q) (h : Equivalent E N P Q) :
    Represents E i F N D x Q :=
  ⟨u.code,q,fun ⦃_ _ _ _⦄ e w₀ => (u.reads e w₀).trans (h e w₀)⟩

include s
omit [WithTrees]
  [Deep i] in
theorem convertNot (u : Represents E i F N D x (Place.no N P))
    (p : Fixed E N i P) (q : Fixed E N i Q) (h : Equivalent E N P Q) :
    Represents E i F N D x (Place.no N Q) := by
  refine replace u (q.flip s) ?_
  intro Y L m v r v₀
  exact (s.pull r).exchange (p.typed.pull r) (q.typed.pull r) v₀ fun t w₀ => h (r.comp t) w₀

omit [WithTrees]
  [Deep i] in
theorem again (u : Represents E i F N D x (Place.no N P))
    (p : Fixed E N i P) (q : Fixed E N i Q) (h : Equivalent E N P (Place.no N Q)) :
    Represents E i F N D x Q := by
  refine replace (convertNot s u p (q.flip s) h) q ?_
  intro Y L m v r v₀
  exact (q.pull r).reflectAt (s.pull r) v₀

omit [WithTrees] in
theorem removeLeft (u : Represents E i F N D x (Place.no N (both i P Q)))
    (p : Fixed E N i P) (q : Fixed E N i Q) (h : Everywhere E N P) :
    Represents E i F N D x (Place.no N Q) := by
  refine replace u (q.flip s) ?_
  intro Y L m v r v₀
  exact Guard.onLeft (s.pull r) (p.pull r) (q.pull r) (by intro _ _ _ _ t; exact h (r.comp t)) v₀

omit [WithTrees] in
theorem removeRight (u : Represents E i F N D x (Place.no N (both i P Q)))
    (p : Fixed E N i P) (q : Fixed E N i Q) (h : Everywhere E N Q) :
    Represents E i F N D x (Place.no N P) := by
  refine replace u (p.flip s) ?_
  intro Y L m v r v₀
  exact Guard.onRight (s.pull r) (p.pull r) (q.pull r) (by intro _ _ _ _ t; exact h (r.comp t)) v₀

end

section
/-! Fix a constantly true letter for the given projection. Both that letter and the
universal over an empty family of subformulas hold everywhere. -/
variable [Recipes]

structure Active (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (V A J B : Obj X) (d : Settings X) : Prop extends Setup E i V A J d where
  view : View E i i M N π
  old : TermAt E B (line J (localNames i M))
  shines : Everywhere E N (den i M N π J B d.sun)

abbrev tracks (i : Nat) (M N : Room X) (π : Place.Row X) (V A J B : Obj X) :=
  series i M N π (small i V A J) (expand i M V A J B)
abbrev lit (i : Nat) (M N : Room X) (π : Place.Row X) (V A J B x : Obj X) :=
  den i M N π (small i V A J) (expand i M V A J B) x
abbrev Gives (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (V A J B x : Obj X) (P : Place.Row X) :=
  Means E i M N π (small i V A J) (expand i M V A J B) x P

namespace Active
variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i]
variable (p : Active E i M N π V A J B d)
include p

omit [Annotated.Layered.Zero.Up i] [WithW] [Deep i] [WithTrees] in
theorem pull (r : Arrow L E m) :
    Active L i (M.to m) (N.to m) (π ∘ m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) (d.to m) := by
  refine ⟨p.toSetup.pull r,p.view.pull r,p.old.pull r,?_⟩
  rw [show (d.to m).sun = d.sun ∘ m from rfl,← denMove]
  intro _ _ _ _ t
  exact p.shines (r.comp t)

theorem asSyntax :
    Syntax E i M V A (small i V A J) (expand i M V A J B) (operations i V A J d) :=
  p.toSetup.syntaxAt p.view p.old

theorem list : Batch E N i i (small i V A J) (tracks i M N π V A J B) :=
  batch p.view p.form p.asSyntax.decoder

theorem eval (x₀ : TermAt E x (small i V A J)) : Fixed E N i (lit i M N π V A J B x) :=
  p.list.part x₀

omit [WithW]
  [Annotated.Layered.Zero.Up i] in
theorem orig (x₀ : TermAt E x J) : Fixed E N i (den i M N π J B x) :=
  (batch p.view p.alphabet p.old).part x₀

theorem stageRead (v₀ : TermAt E v V)
    (f₀ : TermAt E f (line (see i V A v) (small i V A J))) :
    Gives E i M N π V A J B (stage i V A J d v f)
      (Place.no N (gather (see i V A v)
        (hi (tracks i M N π V A J B) (see i V A v) (small i V A J) f))) :=
  removeLeft p.view.target (clause p.widths p.alphabet p.view p.old v₀ p.sun f₀)
    (p.orig p.sun) (((over p.list (p.widths.field v₀) f₀).valid p.view.target).levelAt
      (Nat.max_self _)) p.shines

end Active

end

end

end Annotated.Layered.Mahlo.VTree.Press
