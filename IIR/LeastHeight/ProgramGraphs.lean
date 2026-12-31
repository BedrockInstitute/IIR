module

public import IIR.LeastHeight.Infinity
import all IIR.Upper.Accessibility
import all IIR.Upper.AccessibleSets
import all IIR.Upper.NumeralInduction

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.SmallHistory.Chart
open Write Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Width
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {C a b t : Obj X} {P S : Family X} {k j : Nat}
variable {A z v x y : Obj X} {U : Script.Row X} {ρ σ : Arithmetic.Vector X j}

def source (A z v : Obj X) (U : Script.Row X) (C : Obj X) (P : Family X) (p : SetLogic.PR j) : Family X :=
  record (A ∘ Prod.fst) (z ∘ Prod.fst) (v ∘ Prod.fst) (warp U Prod.fst) p
    (args (C ∘ Prod.fst) (rebase P Prod.fst) j Prod.snd)
def graph (A z v : Obj X) (U : Script.Row X) (C : Obj X) (P : Family X) (p : SetLogic.PR j) :=
  funOf (total 0 C) A (source A z v U C P p)

omit [Book] [WithComputation] in
theorem valueEq (t : Obj X) (p : SetLogic.PR j) :
    fill (source A z v U C P p) t = record A z v U p (args C P j t) := by
  change source A z v U C P p ∘ (fun x => (x,t x)) = _
  unfold source
  rw [recordMove,argsMove]
  rfl

omit [Book] [WithComputation] in
theorem graphMove (m : Y → X) (p : SetLogic.PR j) :
    graph A z v U C P p ∘ m = graph (A ∘ m) (z ∘ m) (v ∘ m) (warp U m)
      (C ∘ m) (rebase P m) p := by
  funext y
  let q (t : Term) := congrFun (valueEq (A:=A) (z:=z) (v:=v) (U:=U) (C:=C) (P:=P) (K t) p) (m y)
  let g (t : Term) := congrFun (valueEq (A:=A ∘ m) (z:=z ∘ m) (v:=v ∘ m)
    (U:=warp U m) (C:=C ∘ m) (P:=rebase P m) (K t) p) y
  have z₀ : ∀ t, source A z v U C P p (m y,t) =
      source (A ∘ m) (z ∘ m) (v ∘ m) (warp U m) (C ∘ m) (rebase P m) p (y,t) := by
    intro t
    refine (q t).trans (Eq.trans ?_ (g t).symm)
    exact congrFun (show record A z v U p (args C P j (K t)) ∘ m =
      record (A ∘ m) (z ∘ m) (v ∘ m) (warp U m) p (args (C ∘ m) (rebase P m) j (K t)) from by
        rw [recordMove,argsMove]; rfl) y
  exact congrArg (fn (total 0 C (m y)) (A (m y))) (funext z₀)

variable (h : Form E A 0) (u : TermAt E z A) (r : TermAt E v (joiner A)) (c : Woven h U)
variable (c₀ : Form E C 0) (s : Split (bin c₀) (nat E) P S)
include h u r c c₀ s

theorem sourceAt (p : SetLogic.PR j) :
    TermAt (Ground.Width.full c₀).bind (source A z v U C P p) (A ∘ Prod.fst) :=
  let b := Ground.Width.full c₀
  recordAt (h.wk b.drop) (u.pull b.drop) (r.pull b.drop) (c.pull b.drop) p
    (argsAt (c₀.wk b.drop) (s.pull b.drop) j b.var)

theorem graphAt (p : SetLogic.PR j) :
    TermAt E (graph A z v U C P p) (Mahlo.line (total 0 C) A) :=
  funLam (Ground.Width.full c₀) h (sourceAt h u r c c₀ s p)

theorem graphBeta (p : SetLogic.PR j) (a₀ : TermAt E a (total 0 C)) :
    EqAt E (call (total 0 C) A (graph A z v U C P p) a)
      (record A z v U p (args C P j a)) A := by
  rw [← valueEq]
  exact beta (Ground.Width.full c₀) (h.wk (Ground.Width.full c₀).drop) (sourceAt h u r c c₀ s p) a₀

theorem covers (p : SetLogic.PR j) (d : Defined E ρ) :
    ∃ t, TermAt E t (total 0 C) ∧
      EqAt E (call (total 0 C) A (graph A z v U C P p) t) (record A z v U p ρ) A := by
  obtain ⟨_,b,e⟩ := allInputs c₀ s d
  exact ⟨_,b,(graphBeta h u r c c₀ s p b).thenEq (recordEq h u r c p e)⟩

end Annotated.Layered.SmallHistory.Chart

namespace Annotated.Layered.Ground.Numerical
open Write Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width Annotated.Layered.Ground.Width.SameLevel
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [Recipes]
open Annotated.Layered.Mahlo (line)
variable [WithComputation] [WithTrees] {w v u : World}

section
open SetLogic (PR cons F eqv)
open GeneralIIR.Subgraph.Open (Engine Pairs Image Catalogue)
open _root_.Annotated.Layered.SmallHistory.Chart (Woven warp pack)
open _root_.Annotated.Layered.StableTest.Width (constCaseAt constCaseEq constCase)
variable {j k : Nat} {x y z : w.D}

section
def toss {X : Type} (A u v : Obj X) : Obj X :=
  funOf (K Write.bool) A
    (constCase 0 (A ∘ Prod.fst) (u ∘ Prod.fst) (v ∘ Prod.fst) Prod.snd)

omit [WithTrees] [Recipes] [WithComputation] in
section
variable {X : Type} {E : Base X} {A b c : Obj X}
  (h : Form E A 0) (b₀ : TermAt E b A) (c₀ : TermAt E c A)
include h b₀ c₀

theorem tossAt : TermAt E (toss A b c) (line (K Write.bool) A) :=
  let d := bit E
  funLam d h (constCaseAt (h.wk d.drop) (b₀.pull d.drop) (c₀.pull d.drop) d.var)

theorem tossEq (p : Bool) :
    EqAt E (call (K Write.bool) A (toss A b c) (side p)) (if p then b else c) A := by
  let d := bit E
  let q := constCaseAt (h.wk d.drop) (b₀.pull d.drop) (c₀.pull d.drop) d.var
  refine (beta d (h.wk d.drop) q (sideAt E p)).thenEq ?_
  exact constCaseEq h b₀ c₀ p (sideAt E p).same
end

def two (x y : w.D) : w.D :=
  draw w (bit w.base) w.choose (w.lit _) (tossAt w.tree x.property y.property)

theorem twoLater (a : Step w v) : send a (two x y) = two (send a x) (send a y) := by
  cases a
  rfl

theorem eitherOne (x y : w.D) (p : Bool) : inside w (if p then x else y) (two x y) := by
  refine add w (bit w.base) w.choose (w.lit _) (tossAt w.tree x.property y.property)
    (sideAt w.base p) (w.view.light (.refl _) w.here) ?_
  have h := tossEq w.tree x.property y.property p
  cases p <;> exact h

def loom (w : World) : Script.Row w.X :=
  let l : (w.X × Term) × Term → w.X := Prod.fst ∘ Prod.fst
  picture (w.C ∘ l) (w.T ∘ l) (K Write.bool)
    (toss (w.names ∘ l) (Prod.snd ∘ Prod.fst) Prod.snd)
    (rebase w.BitProjection l) (rebase w.light l)

theorem woven (w : World) : Woven w.tree (loom w) := by
  let d := w.tree.wk w.tree.drop
  let r := w.tree.drop.comp d.drop
  exact pictureAt (w.c₀.wk r) (w.t₀.wk r) (bit _) (w.choose.pull r)
    ((w.lit (bit w.base)).pull (r.pair (bit w.base)))
    (tossAt (w.tree.wk r) (w.tree.var.pull d.drop) d.var)

theorem loomAt (x y : w.D) :
    Script.useAt (loom w) x.val y.val = (two x y).val := rfl

end

section
def fixedChoice (z x y : w.D) (b : Obj w.X) : Obj w.X :=
  atW (similar 0 w.C w.T w.s w.deck z.val
    (call (K Write.bool) w.names (toss w.names x.val y.val) b)) w.term

theorem fixedChoiceAt (z x y : w.D) {b : Obj w.X} (i : Bit w.base b) :
    Form w.base (fixedChoice z x y b) 0 :=
  (similarAt w.view z.property (use (bit w.base) w.tree (tossAt w.tree x.property y.property) i)).typed.use w.here

theorem bitChoices {b : Obj w.X} (i : Bit w.base b)
    (p : Mahlo.Able w.base (fixedChoice z x y b))
    (h : ∀ {v} (a : Step w v) (j : Bool), same v (send a z) (send a (if j then x else y)) →
      v.endAt) : w.endAt := by
  let d := bit w.base
  let r := Step.wk w d.drop
  let V : Family w.X :=
    line (fixedChoice (send r z) (send r x) (send r y) Prod.snd)
      (atW w.room.stop w.term ∘ Prod.fst)
  let st := stopType w
  have q : Form d.bind V 0 :=
    funSpace (fixedChoiceAt (send r z) (send r x) (send r y) d.var) (st.wk d.drop)
  have c (j : Bool) : Mahlo.Able w.base (fill V (side j)) := by
    let k := fixedChoiceAt z x y (sideAt _ j)
    apply Mahlo.Able.abstract k st
    let a := Step.wk w k.drop
    let g := tossEq w.tree x.property y.property j
    let t : w.D := ⟨_,g.first⟩
    have m : same w t (if j then x else y) := by
      apply fromEq
      have b : (if j then x else y).val = (if j then x.val else y.val) := by cases j <;> rfl
      rw [b]
      exact g
    exact h a j (chain (x:=send a z) (y:=send a t) ⟨_,k.var⟩ (renew a m))
  exact (bySides q c i).arg (fixedChoiceAt z x y i) st p

theorem pairs {t : w.D} (p : inside w t (two x y))
    (k : ∀ {v} (a : Step w v), same v (send a t) (send a x) → v.endAt)
    (l : ∀ {v} (a : Step w v), same v (send a t) (send a y) → v.endAt) : w.endAt := by
  refine unpack w (bit w.base) w.choose (w.lit _) (tossAt w.tree x.property y.property) p ?_
  intro Y L m v a r v₀ e b _ u f s
  let d := Step.along w r v₀ e
  let j := w.after r v₀
  have q : Mahlo.Able j.base (fixedChoice (send d t) (send d x) (send d y) a) := by
    change Mahlo.Able j.base
      (atW (similar 0 j.C j.T j.s j.deck (send d t).val u.val) j.term) at s
    rw [f] at s
    exact s
  refine bitChoices (w:=j) (z:=send d t) (x:=send d x) (y:=send d y) b q ?_
  intro u c i n
  cases i
  · apply l (d.comp c)
    rw [later,later]
    exact n
  · apply k (d.comp c)
    rw [later,later]
    exact n

end

section
theorem unordered {e : w.args k} {d f t : Fin k} (p : e t = two (e d) (e f)) :
    At w e (SetLogic.PR.Arith.Unordered d f t) := by
  refine ⟨?_,?_,?_⟩
  · apply mem.mpr
    rw [p]
    exact eitherOne _ _ true
  · apply mem.mpr
    rw [p]
    exact eitherOne _ _ false
  apply bounded (C:=.or (eqv 0 d.succ) (eqv 0 f.succ))
  intro v a x h
  rw [p,twoLater] at h
  apply focus
  intro u c l
  have q := extend c h
  rw [twoLater] at q
  refine pairs q ?_ ?_
  · intro V g m
    apply l g
    apply first
    exact equality.mpr m
  · intro V g m
    apply l g
    apply second
    exact equality.mpr m

def paired : Pairs diagram where
  two := fun {_} x y => two x y
  forms := by
    intro w n e a b p h
    exact unordered (w:=w) (e:=e) (d:=a) (f:=b) (t:=p) h

def pile (r : Fin j → w.D) (z : w.D) : w.D :=
  @Pairs.pack frame diagram w paired j r z

theorem packed (r : Fin j → w.D) (z : w.D) :
    (pile r z).val =
      SmallHistory.Chart.pack (loom w) (fun i => (r i).val) z.val := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    let s := fun i : Fin j => r i.succ
    change (two (two (r 0) (r 0)) (two (r 0) (pile s z))).val =
      SmallHistory.Chart.double (loom w) (r 0).val
        (SmallHistory.Chart.pack (loom w) (fun i => (s i).val) z.val)
    rw [← ih s z]
    rfl

end

section
open SmallHistory.Chart (argsAt graphAt graphBeta covers record)
variable (p : PR k)

section
def label (p : PR k) (xs : Inputs w k) : w.D :=
  pile (fun i => num (xs i)) (num (evaluate p xs))

theorem labelAt (xs : Inputs w k) :
    (label p xs).val = record w.names w.dark.val w.joiner (loom w) p (raw xs) :=
  packed (fun i => num (xs i)) (num (evaluate p xs))

def graph (w : World) (p : PR k) :=
  SmallHistory.Chart.graph w.names w.dark.val w.joiner (loom w) w.C w.P p

theorem code (w : World) :
    TermAt w.base (graph w p) (line (total 0 w.C) w.names) :=
  graphAt w.tree w.dark.property w.joins (woven w) w.c₀ w.nums p

theorem graphPull {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) :
    graph w p ∘ m = graph (w.after r u) p :=
  SmallHistory.Chart.graphMove (A:=w.names) (z:=w.dark.val) (v:=w.joiner) (U:=loom w)
    (C:=w.C) (P:=w.P) m p

def book (w : World) (p : PR k) : w.D :=
  made w (alwaysAt w.c₀) (labelsAt w.c₀ w.t₀ (nat _) w.spread (w.lit _)) (code p w)

theorem bookLater (a : Step w v) : send a (book w p) = book v p := by
  cases a with
  | @along Y L m t r u e =>
    let f := labels w.C w.T w.NumProjection w.light
    apply Subtype.ext
    change issue 0 (w.C ∘ m) (w.T ∘ m) (always 0 (w.C ∘ m)) (f ∘ m)
      (graph w p ∘ m) = _
    rw [graphPull (w:=w) p r u]
    rfl

theorem write (xs : Inputs w k) : inside w (label p xs) (book w p) := by
  obtain ⟨a,j,b⟩ := covers w.tree w.dark.property w.joins (woven w) w.c₀ w.nums p (allAt xs)
  rw [← labelAt p xs] at b
  let g := labelsEq w.c₀ w.t₀ (nat _) w.spread (w.lit _) j
  exact enter (x:=label p xs) (alwaysAt w.c₀)
    (labelsAt w.c₀ w.t₀ (nat _) w.spread (w.lit _)) (code p w) j
    ((guardEq w.view g w.here).mpr (w.view.light (.refl _) w.here)) b

end

section
theorem reveal (h : inside w x (book w p))
    (f : ∀ {v} (a : Step w v) (y : Inputs v k),
      same v (label p y) (send a x) → v.endAt) : w.endAt := by
  refine casesOf (x:=x) (alwaysAt w.c₀)
    (labelsAt w.c₀ w.t₀ (nat _) w.spread (w.lit _)) (code p w) h ?_
  intro Y L m t a r u e j _ y z l
  let v := w.after r u
  let d := Step.along w r u e
  let b := argsAt v.c₀ v.nums k (t:=a) j
  let xs : Inputs v k := fun i => ⟨_,b i⟩
  have g : EqAt v.base y.val (label p xs).val v.names := by
    rw [labelAt,z,graphPull (w:=w) p r u,namePull (w:=w) r u]
    exact graphBeta v.tree v.dark.property v.joins (woven v) v.c₀ v.nums p j
  exact f d xs (flip (chain l (fromEq (w:=v) (x:=y) (y:=label p xs) g)))

theorem image (w : World) : @Image frame diagram w k engine paired p (book w p) where
  add := by
    intro v a x
    change World at v
    change Step w v at a
    change inside v (label p x) (send a (book w p))
    rw [bookLater]
    exact write p x
  expose := by
    intro v a t h g
    change World at v
    change Step w v at a
    change World.D v at t
    change inside v t (send a (book w p)) at h
    rw [bookLater] at h
    exact reveal p h (fun b y q => g b y (revise q))

theorem catalogue (w : World) : Catalogue engine paired w :=
  fun p => ⟨book w p,image p w⟩

end

end

end

section
variable {q : SetLogic.PR 2}

theorem Source.ready (h : Source q) : SmallTrial.Ready q := by
  obtain ⟨w,F,x,t,s⟩ := h
  let f : Track w := ⟨F,t.valid⟩
  let i : w.Index := ⟨x,t.point⟩
  refine ⟨frame,diagram,w,engine,paired,f.name,i,f.atoms t.step,catalogue w,?_,relay (w:=w) s⟩
  intro p
  exact t.read (f.read (n:=i) p)

theorem Source.answer (h : Source q) (p : SetLogic.Provable UniverseLevels.Bottom.theory (SetLogic.PR.WF q)) :
    Obtained 0 0 q := by
  obtain ⟨_,_,_,_,_,_,x,a,c,f,g⟩ := h.ready
  exact g.answer a c x f p

end

end Annotated.Layered.Ground.Numerical

/-! Numerical forcing needs only one earlier admissible cut. The recursion
in the proof of recognition uses the current cut's definable induction. -/
recheck_declarations [
  IIR.Table.Series => GeneralIIR.Joint.Prime,
  IIR.Table.Series.checks => GeneralIIR.Joint.Adapt.checks,
  IIR.Table.Series.basic => GeneralIIR.Joint.Adapt.basic,
  IIR.Table.closedCarrier => GeneralIIR.Joint.Core.closedCarrier,
  IIR.Table.jointly => GeneralIIR.Joint.Core.jointly
] [
  IIR.Counting.root_step => UniverseLevels.Bottom.root_step,
  IIR.Counting.full_recognition => UniverseLevels.Bottom.recognition,
  IIR.Counting.pay_done => UniverseLevels.Bottom.pay_done,
  IIR.Counting.node_next => UniverseLevels.Bottom.node_next,
  IIR.Counting.node_zero => UniverseLevels.Bottom.node_zero,
  IIR.Counting.as_node => UniverseLevels.Bottom.node
]

namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {b k : Nat} {q : PR 2}

namespace Bottom
open GeneralIIR GeneralIIR.LevelSemantics GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open MahloDomains Stratification.Finite IIR.RecursiveMahlo

open IIR.Counting
noncomputable section
variable {f : Frame M w} {T : Terms M w} {n : Nat}
variable {m : Machine (Digits M w)} {p : Rules (Digits M w)}

structure Numbered (m : Machine (Digits M w)) (p : Rules (Digits M w))
    (n : Nat) (T : Terms M w) : Prop where
  prime : Prime m p n T
  present (d : Nat) (e : Digits M w) : Has m T (numberCode m d e)

theorem checks {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
    {p : Rules (Digits M w)} {T : Terms M w} {n : Nat}
    (s : Numbered m p n T) : Table.Checks m p n T := s.prime.checks

variable (s : Numbered (machine f) (rules (machine f)) n T)
include s

theorem hasNumber (d : Nat) (e : Digits M w) :
    Has (machine f) T (numberCode (machine f) d e) := s.present d e

theorem relation (d : Nat) (e : Digits M w) :
    Q (machine f) T (numberCode (machine f) d e) = Same (Num f) := by
  have u := s.present d e
  rw [key_eq] at u ⊢
  rw [Core.readCarrier s.prime u]
  funext x y
  apply propext
  refine ⟨fun p => (recognition s.prime d e).2.2 _ _ _ p,?_⟩
  rintro ⟨i,h,k⟩
  exact node s.prime d e i x y h k

end
end Bottom
end UniverseLevels

recheck_declarations [
  IIR.Table.Series => UniverseLevels.Bottom.Numbered,
  IIR.Table.Series.checks => UniverseLevels.Bottom.checks,
  IIR.Counting.has_number => UniverseLevels.Bottom.hasNumber,
  IIR.Counting.number_relation => UniverseLevels.Bottom.relation
] [
  IIR.Counting.edge_form => UniverseLevels.Bottom.edgeForm,
  IIR.Counting.number_form => UniverseLevels.Bottom.numberForm,
  IIR.Counting.earlier_form => UniverseLevels.Bottom.earlierForm,
  IIR.Counting.earlier_read => UniverseLevels.Bottom.earlierRead,
  IIR.Access.fits => UniverseLevels.Bottom.fits
]
