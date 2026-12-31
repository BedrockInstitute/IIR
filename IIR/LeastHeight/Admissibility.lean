module

public import IIR.LeastHeight.Progress
public import IIR.LeastHeight.Successors

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 760000
set_option maxRecDepth 4000
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {i j : Nat} {A C T a b c e f I x y z w : Obj X}
variable {M N : Room X} {G D : Grid X} {s : Ops X}
open Annotated.Layered.Script.Arithmetic hiding K
variable {B u v t : Obj X} {α β γ : Mahlo.Place.Row X}
variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}
variable [Low i] {p : Sheet E M i}
variable {d k l : Nat} {U₀ : Window E i d A C M N p H}
variable {R R' : Mahlo.Place.Matrix X}
open SetLogic (F Pure cons)
open IIR.Beth (Frame Diagram)
variable {σ : Fin k → Obj X}

section
structure Vocabulary (U₀ : Window E i d A C M N p H) (R R' : Mahlo.Place.Matrix X) : Prop where
  all : Spans E i C A i
  mem : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y},
    (r : Arrow L E m) → TermAt L x (A ∘ m) → TermAt L y (A ∘ m) →
    Read (U₀.pull r) 4 (atPair (R ∘ m) x y) (atPair (R' ∘ m) x y)

theorem Vocabulary.pull (v : Vocabulary U₀ R R') (r : Arrow L E m) :
    Vocabulary (U₀.pull r) (R ∘ m) (R' ∘ m) := ⟨v.all.pull r,fun e => v.mem (r.comp e)⟩

theorem Vocabulary.read (v : Vocabulary U₀ R R') (q : Branch k)
    (a : ∀ j, TermAt E (σ j) A) (l : q.length ≤ d) :
    Read U₀ q.length (Branch.value i A M R q σ) (Branch.value i A N R' q σ) := by
  induction q generalizing X with
  | atom x y => exact v.mem (.refl _) (a x) (a y)
  | anti q ih =>
    change q.length + 1 ≤ d at l
    exact (ih v a (by omega)).negate l
  | pair q e ih jh =>
    change max q.length e.length + 1 ≤ d at l
    exact ((ih v a (by omega)).lift (Nat.le_max_left _ _)).andAt
      ((jh v a (by omega)).lift (Nat.le_max_right _ _)) l
  | each q ih =>
    change q.length + 1 ≤ d at l
    let u := U₀.chain.names
    let r := u.drop
    refine Read.allNames (P := Branch.family i A M R q σ) (Q := Branch.family i A N R' q σ)
      v.all ?_ l
    let ρ := fun j => σ j ∘ @Prod.fst X Word
    have e : ∀ j, TermAt u.bind (cons Prod.snd ρ j) (A ∘ Prod.fst) := by
      intro j
      cases j using Fin.cases with
      | zero => exact u.var
      | succ k => exact (a k).pull r
    change Read _ _ (Atom (Branch.family i (A ∘ Prod.fst) (M.to Prod.fst) (R ∘ Prod.fst) q ρ) Prod.snd)
      (Atom (Branch.family i (A ∘ Prod.fst) (N.to Prod.fst) (R' ∘ Prod.fst) q ρ) Prod.snd)
    rw [Branch.insert,Branch.insert]
    exact ih (v.pull r) e (by omega)

end

section
/-! One external depth bound covers the list, infinity, and the current instance. -/
def limit : List (F 0) → Nat
  | [] => 9
  | B :: L => max (Branch.code B).length (limit L)

omit [Book] in
theorem enough {C : F 0} {L : List (F 0)} (e : C ∈ L) : (Branch.code C).length ≤ limit L := by
  induction e with
  | head => exact Nat.le_max_left _ _
  | tail _ _ h => exact Nat.le_trans h (Nat.le_max_right _ _)

def cost (L : List (F 0)) (B : F k) := max (limit (SetLogic.infAx :: L)) (Branch.code B).length

omit [Book] in
theorem nine (L : List (F 0)) (B : F k) : 9 ≤ cost L B := by
  have base : 9 ≤ limit L := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons _ _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)
  exact Nat.le_trans (Nat.le_trans base (Nat.le_max_right _ _)) (Nat.le_max_left _ _)

omit [Book] in
theorem listed {L : List (F 0)} (B : F k) {C : F 0} (e : C ∈ SetLogic.infAx :: L) :
    (Branch.code C).length ≤ cost L B := Nat.le_trans (enough e) (Nat.le_max_left _ _)

theorem install (o : Offer E i C M) (s₀ : Site E i M) (u : Form E A i)
    (q : Sheet E M i) (d : Nat) :
    ∃ (a : Sheet E M i) (b : Extension E i C M a.A a.G)
      (g : Window E i d A C M b.room a (Extension.images (p:=a) b)), g.chain.row 0 = q := by
  obtain ⟨w,e⟩ := Series.beginAt q s₀ u
  let t := w.row d
  obtain ⟨b⟩ := o (Sheet.letters s₀ t)
  let a := Sheet.ready s₀ t
  exact ⟨a,b,⟨w,Extension.payment (p:=a) b,Sheet.readyIncludes s₀ t⟩,e⟩

structure Start (U₀ : Window E i d A C M N p H) (w v : Obj X) : Prop where
  old : Here E M w
  new : Here E N v
  keep : ∀ {a}, TermAt E a p.A → Has E (p.atCode a) w → Has E (Atom H a) v

theorem Start.carry (a : Start U₀ w v) (h : Vocabulary U₀ R R')
    (q : Branch k) (l : q.length ≤ d) (e : ∀ j, TermAt E (σ j) A) :
    Has E (Branch.value i A M R q σ) w → Has E (Branch.value i A N R' q σ) v :=
  (h.read q e l).quoted.atInput a.old a.new a.keep

end

end Annotated.Layered.Ground.Width.SameLevel.Citation

end

section
set_option maxRecDepth 4000
set_option maxHeartbeats 760000

namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.StableTest (Class Scene)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place

section
/-! Transport a successor table at the same index without requiring the current level
to be effective. -/
open Annotated.Write hiding U
open Annotated.Layered.Script
open SetLogic (F)
open Citation
variable [Book] [Recipes] [WithTrees] [WithComputation]

theorem Renew.equalHeight (p : Point) (u : Roster.Equipped p.base p.i p.C p.T)
    (o : Citation.Offer p.base p.i (Next.carrier p.i p.C p.T) p.room)
    {L : List (F 0)} (l : PureRows L) (c : StableTest.Rise.Current (scene p) L)
    {k : Nat} {B : F k} (t : SetLogic.Matrix B) (e : p.args k) (r : (scene p).sees e B) :
    ∃ v : Point, v.i = p.i ∧ Nonempty (Renew.Letter v) ∧ Roster.Equipped v.base v.i v.C v.T ∧
    StableTest.Rise.Current (scene v) L ∧
    (∃ e' : v.args k, (scene v).sees e' B) ∧ (v.endAt → p.endAt) := by
  let g := p.view.syntaxAt
  obtain ⟨i,i₀⟩ := Roster.Equipped.inhabit g.content u.parts
  let y : Citation.Sheet p.base p.room p.i :=
    ⟨p.T,p.deck,⟨g.syntaxTy,fun r => p.view.fixed r⟩,⟨_,g.light⟩⟩
  obtain ⟨q,b,U₀,h⟩ := Citation.install o p.site (treeAt g.content g.syntaxTy) y (cost L B)
  have e₀ : (U₀.chain.row 0).Contains y := by rw [h]; exact Citation.Sheet.self _
  obtain ⟨f,d⟩ := Loaded.issue (U₀ := U₀) e₀
  obtain ⟨z,w₀,endAt,keep⟩ := b.entry.start p.here
  let v : Point := ⟨p.X,p.base,p.i,p.bound,p.C,p.T,p.s,b.room,_,
    reinstate U₀.ticket p.view d.issued p.seed.property,z,w₀,p.seed⟩
  obtain ⟨j,j₀,hj⟩ := Extension.register (p:=q) b d.issued
  have q₀ : Vocabulary U₀ (incidence p) (incidence v) := by
    refine ⟨Next.whole g.content g.syntaxTy i₀,?_⟩
    intro Y K m x y a t₀ s₀
    exact ((d.pull a).read (memberAt (g.pull a) t₀ s₀)).lift (Nat.zero_le _)
  let a : Start U₀ p.term z := ⟨p.here,w₀,keep⟩
  refine ⟨v,rfl,⟨⟨⟨i,i₀⟩,b.T,b.ops,b.deck,j,b.logic,j₀,hj⟩⟩,
    u,?_,⟨e,?_⟩,endAt⟩
  · intro C hC
    let m := l.withInfinity C hC
    have y := (pureAt p Fin.elim0 m).mp (c C hC)
    have j := a.carry (σ := values p Fin.elim0) q₀ (Branch.code C)
      (Citation.listed B hC) (fun j => Fin.elim0 j) y
    exact (pureAt v Fin.elim0 m).mpr j
  · have y := (pureAt p e t.pure).mp r
    have j := a.carry (σ := values p e) q₀ (Branch.code B)
      (Nat.le_max_right _ _) (fun j => (e j).property) y
    exact (pureAt v e t.pure).mpr j

end

section
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}
open StableTest.Rise (Current Jobs Passage Local)
open Annotated.Layered.Mahlo.VTree
open SetLogic (F Pure)
variable {A : F k} {L : List (F 0)} {p : Scene}

section
/-! Both base widths recorded in the table admit a Boolean width with a section, so
the original search rule registers them. -/
open Annotated.Layered.Ground.Tableau (BaseWidth)
open Width.Rise (core coreAt toBit)

omit [Recipes] [WithTrees] in
theorem baseFor {X : Type} {E : Base X} {i : Nat} [Low i] {A B x y : Obj X}
    (p : Form E A i) (q : Form E B i)
    (r : TermAt E x A) (s : TermAt E y B) : BaseWidth E i (core i A B) := by
  let k := coreAt p q
  exact ⟨k,_,_,_,alwaysAt k,(extract k).chain (toBit p q r s)⟩

theorem baseNext (p : Point) (d : Ready p) :
    BaseWidth p.base p.i (Next.carrier p.i p.C p.T) := by
  let z := p.view.syntaxAt
  obtain ⟨_,q⟩ := Roster.Equipped.inhabit z.content d.parts
  exact baseFor (treeAt z.content z.syntaxTy) (bin z.content) p.seed.property q

end

section
/-! Transport the relativized formula to the site for lists, checking at the same time
the pure formulas in the seven-axiom table. -/
open StableTest.Rise (ListOf rates)

theorem rosterMove : Moving := by
  intro w e n B b z ρ
  exact (Common.localIff (w:=w) e b z ρ).mp

omit [Book] [Recipes] [WithTrees] [WithComputation] in
theorem ratesPure : PureRows rates := by
  intro C h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact x.property.pure

end

end

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! Each step along the tail keeps index i. A provider at this level already supplies
the operation required by the letter. -/
namespace Annotated.Layered.Ground.HeightTransfer
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Script
open IIR.Beth
open SetLogic (F Pure)
open StableTest.Rise (Current rates)
variable [Book] [Recipes] [WithTrees]
open Annotated.Layered.StableTest (Class Scene)
open Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.StableTest.Rise (Names Passage Road)
variable [WithComputation]
variable {i n k : Nat} {L : List (F 0)} {B : F k} {A : F 1}

theorem more (i : Nat) (l : PureRows L) :
    StableTest.Rise.Step (Station i) (Station i) L := by
  intro p a c J n B b e x h
  obtain ⟨v,id,d,rfl⟩ := a
  obtain ⟨q,j,⟨f⟩,t,c',⟨g,o⟩,m⟩ := Renew.equalHeight v d
    (Tableau.provide (baseNext v d)) l c b e x
  exact m (f.atHeight rosterMove t (j.trans id) l b.pure c' g o
    (show owe i (Width.SameLevel.NextDomain.scene v) L B e J from h))

end Annotated.Layered.Ground.HeightTransfer

end

namespace Annotated.Layered.Ground.Primer

local instance account : Book := ledger 0 0
attribute [local instance] Canopy.smallTrees Canopy.fromOrdinaryW

theorem origin (q : SetLogic.PR 2) : Numerical.Source q :=
  entry q (HeightTransfer.more 0 Width.SameLevel.NextDomain.ratesPure)

end Annotated.Layered.Ground.Primer

namespace Annotated.Layered.Ground.Numerical
open Write Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width Annotated.Layered.Ground.Width.SameLevel
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [Recipes]

section
variable [WithComputation] {w v u : World} {k : Nat}

def restrict (P : NextDomain.frame.Pred k) : frame.Pred k :=
  fun {w} ρ => P (w:=World.point w) ρ

theorem dual (P : NextDomain.frame.Pred k) (ρ : w.args k) :
    frame.Not (restrict P) (w:=w) ρ ↔
    NextDomain.frame.Not P (w:=w.point) ρ := by
  constructor
  · intro h v a
    refine NextDomain.single (w:=w.point) a (fun v f => P (w:=v) (f ∘ ρ) → v.endAt) ?_
    intro Y L m t r z e
    exact h (Step.along w r z e)
  · intro h v a
    exact h (Step.lift a)

def transfer (P : NextDomain.frame.Truth k) : frame.Truth k where
  atW := restrict P.atW
  push := fun {_ _} a {_} => P.push (Step.lift a)
  stable := by
    intro w ρ h
    apply P.stable
    apply (dual (w:=w) (NextDomain.frame.Not P.atW) ρ).mp
    intro v a g
    exact h a ((dual (w:=v) _ _).mpr g)

theorem deny (P : NextDomain.frame.Truth k) :
    (transfer P).deny = transfer P.deny := by
  apply Frame.Truth.equal
  intro w ρ
  exact dual P.atW (w:=w) ρ

theorem all (P : NextDomain.frame.Truth (k+1)) :
    (transfer P).each = transfer P.each := by
  apply Frame.Truth.equal
  intro w ρ
  let y : World := w
  constructor
  · intro h v a
    refine NextDomain.single (w:=y.point) a
      (fun v f => ∀ x, P.atW (w:=v) (SetLogic.cons x (f ∘ ρ))) ?_
    intro Y L m t r z e
    exact h (Step.along y r z e)
  · intro h v a
    exact h (Step.lift a)

theorem both (P Q : NextDomain.frame.Truth k) :
    (transfer P).meet (transfer Q) = transfer (P.meet Q) := by
  apply Frame.Truth.equal
  intro _ _
  rfl

theorem atomic {l : Nat} (P : NextDomain.frame.Truth l) (f : SetLogic.Ren l k) :
    (transfer P).subst f = transfer (P.subst f) := by
  apply Frame.Truth.equal
  intro _ _
  rfl

variable [WithTrees]
def diagram : Diagram frame := ⟨transfer NextDomain.membership,transfer NextDomain.blank⟩

theorem carried (A : SetLogic.F k) :
    diagram.val A = transfer (NextDomain.localDiagram.val A) := by
  induction A with
  | mem | ad => exact atomic _ _
  | nmem | nad => exact (congrArg Frame.Truth.deny (atomic _ _)).trans (deny _)
  | and _ _ h j => simp only [Diagram.val,h,j,both]
  | or _ _ h j => simp only [Diagram.val,Frame.Truth.join,h,j,deny,both]
  | all _ h => simp only [Diagram.val,h,all]
  | ex _ h => simp only [Diagram.val,Frame.Truth.someAt,h,deny,all]

abbrev At (w : World) (ρ : w.args k) (A : SetLogic.F k) := diagram.Holds (w:=w) ρ A
theorem move (w : World) (ρ : w.args k) (A : SetLogic.F k) :
    At w ρ A ↔ NextDomain.At w.point ρ A := by
  unfold At Diagram.Holds
  rw [carried]
  rfl

end

section
variable [WithComputation] [WithTrees] {w v u : World} {k : Nat} {x y z : w.D}

abbrev inside (w : World) (x y : w.D) := NextDomain.inside w.point x y
abbrev same (w : World) (x y : w.D) := NextDomain.related w.point x y
abbrev Change (w : World) (x y : w.D) :=
  @GeneralIIR.Subgraph.Open.Change frame w diagram x y

def law : EqualityLaw diagram where
  rel := fun {w} => same w
  self := fun {_} => NextDomain.relatedRefl
  push := fun {_ _} a {_ _} => NextDomain.relay (Step.lift a)
  mem := fun {_ _ _ _ _} => NextDomain.resize
  ad := fun {_ _ _} _ => Iff.rfl

theorem revise (e : same w x y) : Change w x y := by
  intro n ρ A
  apply (law.formula A (w:=w) (ρ:=SetLogic.cons x ρ) (σ:=SetLogic.cons y ρ) ?_).mp
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ i => exact law.self (ρ i)

theorem equal (p : Change w x y) : same w x y := by
  refine (NextDomain.extent w.point x y).mpr ?_
  let ρ : w.args 1 := fun _ => x
  have t : At w (SetLogic.cons x ρ) (SetLogic.eqv 1 0) :=
    GeneralIIR.Subgraph.Open.diagonal (d:=diagram) (w:=w) rfl
  have g := (move w _ _).mp (p ρ _ t)
  exact (@StableTest.Rise.boundedEqual NextDomain.frame w.point 2 NextDomain.localDiagram (SetLogic.cons y ρ) 1 0).mp g

theorem direct (a : Tableau.Coin w.base 0 w.names x.val y.val) : same w x y := by
  let t := treeAt w.c₀ w.t₀
  let f := similarAt (w.view.pull t.drop) (x.property.pull t.drop) t.var
  exact a.lift t x.property y.property (f.typed.use (w.here.pull t.drop))
    (NextDomain.relatedRefl x)

theorem fromEq (a : EqAt w.base x.val y.val w.names) : same w x y :=
  direct (Tableau.Coin.ofEq (treeAt w.c₀ w.t₀) x.property a)

theorem relay {q : SetLogic.PR 2} (h : SmallTrial.Stage NextDomain.localDiagram w.point q) :
    SmallTrial.Stage diagram w q := by
  intro J n p v a ρ t
  exact h J n p (Step.lift a) ρ ((move v ρ _).mp t)

end

end Annotated.Layered.Ground.Numerical
