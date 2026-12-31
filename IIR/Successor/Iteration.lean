module

public import IIR.Successor.Interpretation

@[expose] public section

set_option autoImplicit false

section
/-! One external depth bound covers the list, infinity, and the current instance. -/
set_option maxHeartbeats 440000
set_option maxRecDepth 3800
namespace Annotated.Layered.StableTest.Width.SameLevel.Citation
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
variable [Deep i] {p : Sheet E M i}
variable {d k l : Nat} {U₀ : Window E i d A C M N p H}
variable {R R' : Mahlo.Place.Matrix X}
open SetLogic (F Pure cons)
open IIR.Beth (Frame Diagram)
variable {σ : Fin k → Obj X}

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

theorem install [BottomRoom] (o : Offer E i C M) (s₀ : Site E (i+1) M) (u : Form E A (i+1))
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

end Annotated.Layered.StableTest.Width.SameLevel.Citation

end

section
set_option maxRecDepth 3600

section
set_option maxHeartbeats 720000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script

section
open Annotated.Layered.Mahlo.VTree
open SetLogic (F)
open Citation
variable [Book] [Recipes] [WithTrees] [WithComputation] [BottomRoom]

theorem Ahead.migrate (p : ReflectionStep.Point) [Charged p.i] (u : ∃ a, TermAt p.base a p.F)
    (o : Citation.Offer p.base p.i (Initial.carrier p.i p.F) p.room)
    {L : List (F 0)} (l : PureRows L) (c : StableTest.Rise.Current (ReflectionStep.scene p) L)
    {k : Nat} {B : F k} (t : SetLogic.Matrix B) (e : p.args k) (r : (ReflectionStep.scene p).sees e B) :
    ∃ v : ReflectionStep.Point, Charged v.i ∧ Nonempty (Ahead.Letter v) ∧
    StableTest.Rise.Current (ReflectionStep.scene v) L ∧
    (∃ e' : v.args k, (ReflectionStep.scene v).sees e' B) ∧ (v.endAt → p.endAt) := by
  obtain ⟨a,a₀⟩ := u
  obtain ⟨q,b,U₀,h⟩ := Citation.install o p.site p.view.core.namesTy
    (SummitData.bothPages p.view a₀ p.seed.property) (cost L B)
  obtain ⟨D,f,s,g,g'⟩ := SummitData.transfer p.view a₀ p.seed.property h
  obtain ⟨z,w₀,endAt,keep⟩ := b.entry.start p.here
  let v : ReflectionStep.Point :=
    ⟨p.X,p.base,p.i,p.bound,p.F,b.room,D,s.reopened (nine L B),z,w₀,p.seed⟩
  obtain ⟨j,j₀,hj⟩ := Extension.register (p:=q) b g
  have q₀ : Vocabulary U₀ (ReflectionStep.incidence p) (ReflectionStep.incidence v) :=
    ⟨Initial.whole p.view.core.syntaxTy,fun d x y => (s.pull d).membership x y
      (Nat.le_trans (by decide : 4 ≤ 9) (nine L B))⟩
  let a : Start U₀ p.term z := ⟨p.here,w₀,keep⟩
  refine ⟨v,inferInstanceAs (Charged p.i),⟨⟨b.T,b.ops,b.deck,j,b.logic,j₀,?_⟩⟩,
    ?_,⟨e,?_⟩,endAt⟩
  · rw [← g'] at hj
    exact hj
  · intro C hC
    let m := l.withInfinity C hC
    have y := (ReflectionStep.pureAt p Fin.elim0 m).mp (c C hC)
    have j := a.carry (σ := ReflectionStep.values p Fin.elim0) q₀ (Branch.code C)
      (Citation.listed B hC) (fun j => Fin.elim0 j) y
    exact (ReflectionStep.pureAt v Fin.elim0 m).mpr j
  · have y := (ReflectionStep.pureAt p e t.pure).mp r
    have j := a.carry (σ := ReflectionStep.values p e) q₀ (Branch.code B)
      (Nat.le_max_right _ _) (fun j => (e j).property) y
    exact (ReflectionStep.pureAt v e t.pure).mpr j

end

section
open SetLogic (F)
open Citation
variable [Book] [Recipes] [WithTrees] [WithComputation] [BottomRoom]

theorem Renew.migrate (p : Point) [Charged p.i] (u : Roster.Equipped p.base p.i p.C p.T)
    (o : Citation.Offer p.base p.i (Next.carrier p.i p.C p.T) p.room)
    {L : List (F 0)} (l : PureRows L) (c : StableTest.Rise.Current (scene p) L)
    {k : Nat} {B : F k} (t : SetLogic.Matrix B) (e : p.args k) (r : (scene p).sees e B) :
    ∃ v : Point, Charged v.i ∧ Nonempty (Renew.Letter v) ∧ Roster.Equipped v.base v.i v.C v.T ∧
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
  refine ⟨v,inferInstanceAs (Charged p.i),⟨⟨⟨i,i₀⟩,b.T,b.ops,b.deck,j,b.logic,j₀,hj⟩⟩,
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

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

section
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]

section
variable {w : Point} {k : Nat} {ρ : w.args k} {x : w.D}
open SetLogic (F cons)

section
/-! Use the same syntax to produce a single code for two fields. Only the logic and
the positions of interpretation vary. -/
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
/-! Use one code for a free child variable. Both fields retain the child's actual
coordinate. -/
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
/-! At the empty list registration the original matrix and every relativised pure
formula are preserved in both directions. -/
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

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

end

set_option maxRecDepth 2600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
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
open StableTest.Rise (ListOf rates)
open IIR.RecursiveMahlo (fixedPart)

section
/-! Use the original infinity sentence, KPM table and Seven table. Neither kind of
position requires a new infinite set at the target. -/
theorem rosterMove : Moving := by
  intro w e n B b z ρ
  exact (Common.localIff (w:=w) e b z ρ).mp

omit [Book] [Recipes] [WithTrees] [WithComputation] in
theorem fixedPure : PureRows (ListOf fixedPart) := by
  intro C h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact x.property.pure

omit [Book] [Recipes] [WithTrees] [WithComputation] in
theorem ratesPure : PureRows rates := by
  intro C h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact x.property.pure

end

section
/-! Use a KPM table on the first step and only the seven KP sentences on later steps.
Connect the relativised interpretations at the parameters currently given. -/
abbrev FixedList := ListOf fixedPart

def Startable : Prop :=
  ∀ (p : ReflectionStep.Point) [Charged p.i], (∃ a, TermAt p.base a p.F) →
  Citation.Offer p.base p.i (Initial.carrier p.i p.F) p.room →
  StableTest.Rise.Current (ReflectionStep.scene p) FixedList →
  ∀ {k : Nat} {B : F k}, SetLogic.Matrix B → ∀ e : p.args k, (ReflectionStep.scene p).sees e B →
  ∃ v : ReflectionStep.Point, Charged v.i ∧ Nonempty (Ahead.Letter v) ∧
    StableTest.Rise.Current (ReflectionStep.scene v) FixedList ∧
    (∃ e' : v.args k, (ReflectionStep.scene v).sees e' B) ∧ (v.endAt → p.endAt)

def Repeatable : Prop :=
  ∀ (p : Point) [Charged p.i], Ready p →
  Citation.Offer p.base p.i (Next.carrier p.i p.C p.T) p.room →
  StableTest.Rise.Current (scene p) rates →
  ∀ {k : Nat} {B : F k}, SetLogic.Matrix B → ∀ e : p.args k, (scene p).sees e B →
  ∃ v : Point, Charged v.i ∧ Nonempty (Renew.Letter v) ∧ Ready v ∧
    StableTest.Rise.Current (scene v) rates ∧
    (∃ e' : v.args k, (scene v).sees e' B) ∧ (v.endAt → p.endAt)

variable [Charged 0]

theorem originStep (r : Offering) (s : Startable) :
    StableTest.Rise.Step ReflectionStep.Source Full FixedList := by
  intro p k c J n B b e x h
  obtain ⟨X,E,M,u,d,t,G,a,y,w₀,rfl⟩ := k
  let v := ReflectionStep.point u a w₀
  letI : Charged v.i := (inferInstance : Charged 0)
  obtain ⟨q,l,⟨f⟩,z,⟨g,o⟩,i⟩ := s v ⟨_,(ReflectionStep.pointLit u a w₀).typed⟩
    (r (baseInitial v)) c b e x
  exact i (f.obtainAt rosterMove l fixedPure b.pure z g o
    (show due (ReflectionStep.scene v) FixedList B e J from h))

omit [Charged 0] in
theorem tailStep (r : Offering) (s : Repeatable) :
    StableTest.Rise.Step Full Full rates := by
  intro p k c J n B b e x h
  obtain ⟨v,l,d,rfl⟩ := k
  letI : Charged v.i := l
  obtain ⟨q,m,⟨f⟩,a,z,⟨g,o⟩,i⟩ := s v d (r (baseNext v d)) c b e x
  exact i (f.obtainAt rosterMove a m ratesPure b.pure z g o
    (show due (scene v) rates B e J from h))

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain
