module

public import IIR.Ordinary.Atoms
public import IIR.Ordinary.RelativeTruth

@[expose] public section

set_option autoImplicit false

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

/-! The two-way selector from ScreenPreMahloSifterCombine with small domains and a target one level higher. -/
namespace Duplex
open Place
variable {I J : Obj X}

def select (i : Nat) (I J W f g : Obj X) :=
  funOf (coproduct i I J) W (chooseBy i (next I) (next J) (next W) (next f) (next g) Prod.snd)

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W (i+1))
  (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include a₀ b₀ w₀ p₀ q₀
theorem selected [Deep i] :
    TermAt E (select i I J W f g) (line (coproduct i I J) W) := by
  let d := coprodWell a₀ b₀
  let r := d.drop
  exact funLam d w₀ (selectAt (a₀.wk r) (b₀.wk r) (w₀.wk r)
    (p₀.pull r) (q₀.pull r) d.var)

theorem outputs [Deep i] (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    ∃ y, TermAt E y (coproduct i I J) ∧
      EqAt E (Script.call (coproduct i I J) W (select i I J W f g) y) (Script.call (if r then I else J) W (if r then f else g) x) W := by
  let d := coprodWell a₀ b₀
  let k := d.drop
  let h := inject a₀ b₀ r x₀
  let v := selectAt (a₀.wk k) (b₀.wk k) (w₀.wk k) (p₀.pull k) (q₀.pull k) d.var
  exact ⟨_,h,(Script.beta d (w₀.wk k) v h).thenEq (selectBeta a₀ b₀ w₀ p₀ q₀ r x₀)⟩

end Duplex

section
open Place (Question Say)
variable {C D R S T I J e r s : Obj X} {d p q : Family X}

section
/-- The displayed fibres of one actual family remain available after the
enlargement, possibly as fibres with different indices. -/
def Keeps (E : Base X) (i : Nat) (V A C D : Obj X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {e : Obj Y},
    Arrow F E m → TermAt F e (C ∘ m) →
      Shows F i (V ∘ m) (A ∘ m) (see i (C ∘ m) (D ∘ m) e)

theorem Keeps.thenKeep (s : Keeps E i V A C D) (u : Keeps E i C D R S) :
    Keeps E i V A R S := by
  intro Y F m e k e₀
  obtain ⟨c,c₀,t⟩ := u k e₀
  exact (s k c₀).ofEq t

def Prepared (E : Base X) (i : Nat) (P : Obj X → Obj X → Prop) : Prop :=
  ∃ L A, FamilyOf E i L A ∧ ∀ {V B}, FamilyOf E i V B → Keeps E i V B L A → P V B

variable {U₁ U₂ : Obj X → Obj X → Prop}

theorem Prepared.change (p : Prepared E i U₁)
    (q : ∀ {V B}, U₁ V B → U₂ V B) : Prepared E i U₂ := by
  obtain ⟨_,_,h,t⟩ := p
  exact ⟨_,_,h,fun k s => q (t k s)⟩

variable [Deep i]

theorem Prepared.combine (p : Prepared E i U₁) (q : Prepared E i U₂) :
    Prepared E i (fun V B => U₁ V B ∧ U₂ V B) := by
  obtain ⟨L,A,h,w⟩ := p
  obtain ⟨J,R,k,v⟩ := q
  let s := Duplex.selected h.base k.base (univ E i) h.fibers k.fibers
  let l := coprodWell h.base k.base
  refine ⟨_,_,⟨l,s⟩,?_⟩
  intro V B j t
  constructor
  · refine w j (t.thenKeep ?_)
    intro Y F m e r e₀
    exact Duplex.outputs (h.base.wk r) (k.base.wk r) (univ F i)
      (h.fibers.pull r) (k.fibers.pull r) true e₀
  · refine v j (t.thenKeep ?_)
    intro Y F m e r e₀
    exact Duplex.outputs (h.base.wk r) (k.base.wk r) (univ F i)
      (h.fibers.pull r) (k.fibers.pull r) false e₀

theorem prepare (h : Form E B i) :
    Prepared E i (fun V A => Shows E i V A B) := by
  let t := one E i
  refine ⟨_,_,⟨t,constant t h⟩,?_⟩
  intro V A _ k
  exact (k (.refl E) (Script.sole E i)).ofEq (constBeta t (Script.sole E i) h)

end

section
variable [Deep i]

theorem Closed.merge (s : Closed E i V A) (h : FamilyOf E i V A) (u₀ : TermAt E u V)
    (f₀ : TermAt E f (line (see i V A u) V)) :
    Retraction E i V A (together i V A (see i V A u) f) :=
  let k := h.field u₀
  let w := s (.refl E) k (Shows.atIndex h u₀)
  (Wide.collect h k w f₀).pairOfMaps h (togetherAt h k f₀)

variable [Recipes] [WithTrees] [WithW] [Annotated.Layered.Zero.Up i]

theorem Prepared.install {P : Obj X → Obj X → Prop} (p : Prepared E i P) :
    ∃ V A, FamilyOf E i V A ∧ Closed E i V A ∧ P V A := by
  obtain ⟨L,A,h,v⟩ := p
  refine ⟨_,_,values h,complete h,v (values h) ?_⟩
  intro Y F m x r x₀
  rw [codesAlong,decodesAlong]
  exact ⟨_,atomAt (h.pull r) x₀, atomEq (h.pull r) x₀⟩

end

section
def KeepsPair (E : Base X) (i : Nat) (V A I J : Obj X) (D : Family (X × Word)) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {x y : Obj Y},
    Arrow F E m → TermAt F x (I ∘ m) → TermAt F y (J ∘ m) →
      Shows F i (V ∘ m) (A ∘ m) (D ∘ fun q => ((m q,x q),y q))

theorem preparePair [Deep i] {b : Family (X × Word)} (h : Form E I i) (g : Form E J i)
    (v : Form (g.wk h.drop).bind b i) :
    Prepared E i (fun V A => KeepsPair E i V A I J b) := by
  let p := Place.Parcel.pairing h (g.wk h.drop)
  let w := p.flatAt (univ E i) v
  refine ⟨_,_,⟨p.total,w⟩,?_⟩
  intro V A _ k Y F m x y r x₀ y₀
  let j := p.pull r
  let d := v.pull ((r.pair p.first).pair p.tail)
  exact (k r (j.join x₀ y₀)).ofEq (j.flatBeta (univ F i) d x₀ y₀)

end

end

section
open Place (Room Grid Site View Here cell atW)
open Place.AddressClosure (Cases Registry)
open Place.Registry (pad)
open VTree (localNames)

section
variable {M N : Room X} {π : Place.Row X} {c : Cases X}
variable {D : Room X} {S J R : Obj X}
variable [Deep i]

def Carries (E : Base X) (i : Nat) (V A : Obj X) (D : Room X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {x y : Obj Y},
    Arrow F E m → Here F (D.to m) x → Here F (D.to m) y →
      Shows F i (V ∘ m) (A ∘ m) (cell (D.rel ∘ m) x y)

def Enters (E : Base X) (i : Nat) (V A : Obj X) (D : Room X) (c : Cases X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {e x : Obj Y},
    Arrow F E m → TermAt F e (c.ix ∘ m) → Here F (D.to m) x →
      Shows F i (V ∘ m) (A ∘ m) (cell (c.hits ∘ m) e x)

theorem prepareTravel (s : Site E i D) :
    Prepared E i (fun V A => Carries E i V A D) :=
  let a := s.points
  let b := a.wk a.drop
  let d := s.passage (a.drop.comp b.drop) (a.var.pull b.drop) b.var
  (preparePair a a d).change (by intro V A w Y F m x y r x₀ y₀; exact w r x₀ y₀)

theorem prepareHit (s : Site E i D) (z : Registry E i D c) :
    Prepared E i (fun V A => Enters E i V A D c) :=
  let a := z.bearing
  let b := s.points.wk a.drop
  let d := z.prices (a.drop.comp b.drop) (a.var.pull b.drop) b.var
  (preparePair a s.points d).change (by intro V A w Y F m x y r x₀ y₀; exact w r x₀ y₀)

end

section
variable [Recipes]
variable {M N : Room X} {π : Place.Row X} {c : Cases X}
variable {D : Room X} {S J R : Obj X}
variable [Deep i]

section
def Lights (E : Base X) (i : Nat) (V A : Obj X) (M D : Room X) (π : Place.Row X)
    (J R : Obj X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {j x : Obj Y},
    Arrow F E m → TermAt F j (J ∘ m) → Here F (D.to m) x →
      Shows F i (V ∘ m) (A ∘ m) (litAt i (M.to m) (D.to m) (π ∘ m) (J ∘ m) (R ∘ m) j x)

omit [Book] [Deep i] in
theorem litMove (i : Nat) (M D : Room X) (π : Place.Row X)
    (J R x y : Obj X) (m : Y → X) :
    litAt i M D π J R x y ∘ m =
      litAt i (M.to m) (D.to m) (π ∘ m) (J ∘ m) (R ∘ m) (x ∘ m) (y ∘ m) := by
  change atW (VTree.Guard.meaning i M D π (Script.call J (localNames i M) R x) ∘ m) (y ∘ m) = _
  rw [VTree.Guard.meaningMove]
  rfl

theorem prepareLit [WithTrees] (h : Form E J i)
    (k : TermAt E R (line J (localNames i M))) (u : View E i i M D π) :
    Prepared E i (fun V A => Lights E i V A M D π J R) := by
  let b := u.target.points.wk h.drop
  let r := h.drop.comp b.drop
  let q := u.pull r
  let y := use (h.wk r) (VTree.localWords q.source).namesTy (k.pull r) (h.var.pull b.drop)
  let a := VTree.Guard.fixed (VTree.Guard.along q) y
  let n : (X × Word) × Word → X := fun z => z.1.1
  let U := litAt i (M.to n) (D.to n) (π ∘ n) (J ∘ n) (R ∘ n) (Prod.snd ∘ Prod.fst) Prod.snd
  have d : Form b.bind U i := a.typed (.refl _) b.var
  refine (preparePair h u.target.points d).change ?_
  intro V A w Y F m j x t j₀ x₀
  have z := w t j₀ x₀
  unfold U at z
  rw [litMove] at z
  exact z

end

section
variable [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]

/-- One actual small family represents the input widths and the domains of
all transport, coverage and guard tests.  The supplied view already certifies
the target site. -/
theorem supply (z : Registry E i D c) (h : Form E J i)
    (k : TermAt E R (line J (localNames i M))) (u : View E i i M D π)
    (g : Form E S i) (a : TermAt E B (family i S)) :
    ∃ V A, Inventory E i V A M D π c J R S B := by
  let s := u.target
  have t : Form E (pad 0 i (hold Write.bool)) i :=
    (timesForm (bit E) (one E i)).level (Nat.zero_max i)
  have n : Form E (pad 0 i (hold Counting.ℕᵢ)) i :=
    (timesForm (actualNumber E) (one E i)).level (Nat.zero_max i)
  have w : Prepared E i (fun V A => Keeps E i V A S B) :=
    ⟨S,B,⟨g,a⟩,fun _ r => r⟩
  let l := ((prepare (voidType E i)).combine (prepare (one E i))).combine
    ((prepare t).combine (prepare n))
  let p := ((prepare g).combine (prepare h)).combine
    ((prepare s.points).combine (prepare z.bearing))
  let q := (w.combine (prepareTravel s)).combine ((prepareHit s z).combine (prepareLit h k u))
  obtain ⟨V,A,d,r,⟨⟨⟨d₀,d₁⟩,d₂,d₃⟩,⟨d₄,d₅⟩,d₆,d₇⟩,⟨d₈,d₉⟩,d₁₀,d₁₁⟩ :=
    ((l.combine p).combine q).install
  exact ⟨V,A,d,r,d₀,d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,d₉,d₁₀,d₁₁⟩

end

end

end

end Annotated.Layered.Mahlo.ObjectTrees.Free.Width

end

section
set_option maxRecDepth 3600
set_option maxHeartbeats 600000
namespace Annotated.Layered.Mahlo.VTree.Press
open Annotated.Write hiding U
open Annotated.Layered.Script Place Guard
open Canopy (Recipes WithTrees)
open ObjectTrees (FamilyOf)

section
/-! Equip each list of descendants with a small family of widths covering the original
branches, guards and cover tests. -/
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y u v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}
variable {p q t : Obj X} {d : Settings X}
open Orchard (roster owner light)
open AddressClosure
open ObjectTrees.Free.Width (Inventory)
variable [Recipes]
variable {Z₀ : Field X} {c : Cases X}

def rows (i : Nat) (M : Room X) (p : Obj X) :=
  let F := localNames i M
  funOf (roster i F p) (hold (U i)) (Orchard.lanes i F p)

structure Library (E : Base X) (i : Nat) (M : Room X) (p V A J B : Obj X) (d : Settings X) : Prop where
  names : Menu.Ready E i (Name i (localNames i M)) p
  after : Orchard.Closed E i (localNames i M) p
  letters : Alphabet E i M p J B d.sun
  setup : Setup E i V A J d
  sees : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (roster i (localNames i M) p ∘ m) →
    ObjectTrees.Free.Width.Shows L i (V ∘ m) (A ∘ m)
      (Ix i (localNames i (M.to m)) (owner i (localNames i (M.to m)) (p ∘ m) x))

abbrev Range (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X) (c : Cases X)
    (p V A J B : Obj X) :=
  Inventory E i V A M N π c J B (roster i (localNames i M) p) (rows i M p)

variable [Deep i] [WithTrees]
theorem stocked (h : Site E i M) (p₀ : Menu.Ready E i (Name i (localNames i M)) p)
    (c₀ : Orchard.Closed E i (localNames i M) p)
    (j : Alphabet E i M p J B a)
    (r : Range E i M N π c p V A J B) :
    ∃ d, Library E i M p V A J B d := by
  obtain ⟨u,u₀,e⟩ := r.lower
  obtain ⟨v,v₀,f⟩ := r.two
  refine ⟨⟨a,u,v⟩,p₀,c₀,j,⟨r.h,j.alphabet,j.sun,u₀,v₀,e,f⟩,?_⟩
  intro Y L m x s x₀
  let g := (localWords h).namesTy
  let q := Orchard.packet g p₀
  obtain ⟨z,z₀,t⟩ := r.branchAt s x₀
  let l := letType (q.first.wk s) (q.tail.wk (s.pair q.first)) x₀
  exact ⟨z,z₀,t.thenEq l⟩

variable [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]
theorem start (g : Ground E i Z₀) (u : View E i i M Z₀.room π)
    (x₀ : TermAt E x (Name i (localNames i M))) :
    ∃ c p V A J B d, Ground E i ⟨Z₀.room,c⟩ ∧
      Enlarges E i Z₀ ⟨Z₀.room,c⟩ unitRow unitRow ∧
      Orchard.ReservedAt E i M π J B ⟨Z₀.room,c⟩ ∧
      Range E i M Z₀.room π c p V A J B ∧ Library E i M p V A J B d ∧
      Orchard.Seed E i (Name i (localNames i M)) p x := by
  let h := (localWords u.source).namesTy
  obtain ⟨p,p₀,s,q⟩ := Orchard.directory h x₀
  obtain ⟨J,B,a,j⟩ := letters u.source p₀
  obtain ⟨b,t,r,k⟩ := Orchard.enrich g u j.alphabet j.old
  let l := Orchard.packet h p₀
  obtain ⟨V,A,z⟩ := ObjectTrees.Free.Width.supply t.quoted j.alphabet j.old u l.first (chooseType l.first l.tail)
  obtain ⟨d,m⟩ := stocked u.source p₀ q j z
  exact ⟨b,p,V,A,J,B,d,t,r,k,z,m,s⟩

end

section
/-! A small guard tree represents the letter at the chosen position of the old domain
under all changes of base and projections. -/
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}
variable {p q t : Obj X} {d : Settings X}
open Orchard (roster owner light)
open AddressClosure
open ObjectTrees.Free.Width (Inventory)
variable [Recipes]
variable {Z₀ : Field X} {c : Cases X}
variable (u : Library E i M p V A J B d)
include u

theorem Library.pull (r : Arrow L E m) :
    Library L i (M.to m) (p ∘ m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) (d.to m) := by
  refine ⟨u.names.pull r,?_,u.letters.pull r,u.setup.pull r,?_⟩
  · have k := u.after.pull r
    rw [Orchard.reachesTo,Orchard.moveName] at k
    exact k
  · intro Z K n x t x₀
    exact u.sees (x:=x) (r.comp t) x₀

variable [WithTrees] [Deep i] [BottomRoom]
theorem Library.active (e : View E i i M N π) : Active E i M N π V A J B d :=
  Press.active u.setup u.letters.old u.letters.blue (.refl E) e

variable [WithW] [Annotated.Layered.Zero.Up i]

theorem Library.program :
    Program E i M V A (small i V A J) (expand i M V A J B) (operations i V A J d) :=
  Press.program u.setup u.letters.old u.letters.blue

omit [WithTrees] [BottomRoom] [Annotated.Layered.Zero.Up i] in
theorem Library.image (a₀ : TermAt E a J) :
    TermAt E (atom i V A J d a) (small i V A J) := u.setup.atomAt a₀

theorem Library.holds (e : View E i i M N π) (a₀ : TermAt E a J) :
    Gives E i M N π V A J B (atom i V A J d a) (den i M N π J B a) :=
  (u.active e).atomRead a₀

theorem Library.cover (a₀ : TermAt E a J) :
    ∃ t, TermAt E t (small i V A J) ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y},
       Arrow L E m → View L i i (M.to m) N π →
       Means L i (M.to m) N π (small i V A J ∘ m) (expand i M V A J B ∘ m) (t ∘ m)
         (den i (M.to m) N π (J ∘ m) (B ∘ m) (a ∘ m)) := by
  refine ⟨_,u.image a₀,?_⟩
  intro Y L m N π r e
  rw [expandMove,atomMove]
  exact (u.pull r).holds e (a₀.pull r)

end

end Annotated.Layered.Mahlo.VTree.Press

end

set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}
open Canopy (Recipes WithTrees)
open Annotated.Layered.Tableau
variable [Recipes] {V A W T R B S F : Obj X} {M N : Room X} {π : Place.Row X}
  {j : Cases X} {o : Press.Ops X} {c : Table X}
variable {U₀ : Obj X} {δ : Press.Settings X}

abbrev court (i : Nat) (M N : Room X) (π : Place.Row X) (W V A J B : Obj X) : Data X :=
  arena i M N π V A W (Press.small i V A J) (Press.expand i M V A J B)

omit [Book] in
theorem courtMove (i : Nat) (M N : Room X) (π : Place.Row X) (W V A J B : Obj X) (m : Y → X) :
    (court i M N π W V A J B).to m =
      court i (M.to m) (N.to m) (π ∘ m) (W ∘ m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) := by
  unfold court
  rw [arenaMove, Press.expandMove]
  rfl

structure Company (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (W U₀ V A J B : Obj X) (δ : Press.Settings X) (c : Table X) : Prop where
  library : Press.Library E i M U₀ V A J B δ
  view : View E i i M N π
  built : Built E i (court i M N π W V A J B) c
  sound : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (J ∘ m) →
    let d := (court i M N π W V A J B).to m
    Agrees L i d (c.to m)
      (Place.right (Press.series i M N π J B ∘ m) x)
      (Place.right (Press.series i M (c.room i (court i M N π W V A J B))
        (Place.raw ((court i M N π W V A J B).anchor i) π) J B ∘ m) x)

end Annotated.Layered.Mahlo.VTree.Inner
