module

public import IIR.Interpretation.Substructures

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.NamesModel.Subgraph
open Annotated.Write Annotated.Layered.Script Annotated.Layered.Script.Arithmetic.Path Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Script.Arithmetic hiding K
open SetLogic (PR F cons ball bex subeq eqv tran Ren)
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open Annotated.Layered.Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt moveAt)
open SetLogic.PR.Arith (count counts roots skip front block v₁ v₂ up₂ At Together Tuple Empty Next rest)
open GeneralIIR.Subgraph
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] [WithComputation] {q : PR 2} {w v u : Endpoint.Place} {l j k : Nat}
variable {e : Args names l w} {r s t : Element w} {d f m n : Fin l} {A B : F l}

section
open GeneralIIR.Subgraph.Open (Change Engine Pairs Catalogue Image label)

section
/-! Arithmetic in the interpretation by names. The only inputs here are decomposition
of natural numbers and substitution. Existence of the graph is treated separately. -/
theorem revise (h : Equals q w r s) : Change (basis q) r s := by
  intro k ρ P a
  exact substitute h ρ P a

def paired (q : PR 2) : Pairs (basis q) where
  two := fun x y => Annotated.Layered.NamesModel.two x y
  forms := by intro w l e a b p h; exact unorderedAt h

theorem passNum (a : Go q w v) (n : Index w) :
    writeAt a (number n) = number (shift a n) :=
  Subtype.ext (encMoves n.val a.subst)

theorem passRun (p : PR j) (a : Go q w v) (x : Inputs w j) :
    writeAt a (number (evaluate p x)) = number (evaluate p (send a x)) := by
  have z : shift a (evaluate p x) = evaluate p (send a x) := Subtype.ext rfl
  exact (passNum a _).trans (congrArg number z)

def machine (q : PR 2) : Engine (basis q) where
  N := Index
  num := number
  omega := Annotated.Layered.NamesModel.omega
  omegaMove := by intros; rfl
  inside := includes q
  nature := by intro l w e u h; exact natSet h
  zero := zero
  next := next
  empty := by intro l w e u h; exact emptyAt h
  follows := by intro l w i e u v h a; exact nextAt i h a
  run := evaluate
  c0 := by intros; rfl
  c1 := by intros; rfl
  pick := by intros; rfl
  comp := by intros; rfl
  split := by
    intro w u j a x p g z s
    apply casesIn q (shift a (x 0))
    · intro v b path
      let f := link a b
      let y := send f x
      let t : Inputs v j := fun i => y i.succ
      apply z b t (fun i => passNum f _)
      · change Change (basis q) _ (writeAt f (number (x 0)))
        rw [passNum f]
        exact revise (sym (numberEq (m := y 0) (n := zero v) path))
      · change Change (basis q) _ (writeAt f (number (evaluate (.prec p g) x)))
        rw [passRun _ f]
        exact revise (sym (trans (topArg (.prec p g) y (zero v) path) (evalBase p g t)))
    · intro v b i path
      let f := link a b
      let y := send f x
      let t : Inputs v j := fun i => y i.succ
      apply s b t (fun i => passNum f _) i
      · change Change (basis q) _ (writeAt f (number (x 0)))
        rw [passNum f]
        exact revise (sym (numberEq (m := y 0) (n := next i) path))
      · change Change (basis q) _ (writeAt f (number (evaluate (.prec p g) x)))
        rw [passRun _ f]
        exact revise (sym (trans (topArg (.prec p g) y (next i) path) (evalStep p g t i)))

end

section
/-! Use the whole image table of the counting program. Membership requires an actual
preimage at a successor site. -/
theorem pairNest (q : PR 2) (x : ListAt w j) (y : Element w) :
    (paired q).pack x y = nest x y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ordered (x 0) ((paired q).pack (fun i => x i.succ) y) =
      ordered (x 0) (nest (fun i => x i.succ) y)
    rw [ih]

theorem label_record (q : PR 2) (p : PR j) (x : Inputs w j) :
    label (machine q) (paired q) p x = record p x :=
  pairNest q (numbers x) (number (evaluate p x))

theorem actualImage (q : PR 2) (p : PR j) (w : Endpoint.Place) :
    Image (machine q) (paired q) p (graph p w) := by
  constructor
  · intro v a x
    change In q v (label (machine q) (paired q) p x) (writeAt a (graph p w))
    rw [label_record (w := v) q p x,graphMoves]
    exact present q p x
  · intro v a t h k
    change In q v t (writeAt a (graph p w)) at h
    rw [graphMoves] at h
    apply Annotated.Layered.NamesModel.recover p h
    intro u b x eq
    apply k b x
    rw [label_record (w := u) q p x]
    exact revise (sym eq)

theorem catalogue (q : PR 2) (w : Endpoint.Place) : Catalogue (machine q) (paired q) w :=
  fun p => ⟨_,actualImage q p w⟩

end

end

section
/-! Retain the original counterexample set and binary edges. An edge needs only a path
evaluating to zero and insertion of the resulting tuple. -/
variable {b c : Fin l}

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees]
  [WithComputation] in
theorem inPair (y x : Index w) :
    raw (PR.args y x) = (fun u => PR.args (y.val u) (x.val u)) := by
  unfold PR.args
  rw [rawCons, rawCons]
  funext u
  apply congrArg (cons (y.val u))
  apply congrArg (cons (x.val u))
  funext i
  exact Fin.elim0 i

theorem verifies (q : PR 2) (y x : Index w) (t : Have w.base (holds q y.val x.val)) :
    Equals q w (number (evaluate q (PR.args y x))) (number (zero w)) := by
  apply numberEq
  change IsEqual w.base (programAt q (raw (PR.args y x))) _
  rw [inPair]
  exact t

theorem showing (q : PR 2) (o : e m = omega w) (g : Open.Image (machine q) (paired q) q (e d)) (k : e b = test q w) :
    Endpoint.Test (basis q) (digits q) e m d b := by
  constructor
  · rw [o]
    exact standard q w
  · intro v a t h
    rw [o]
    rw [k] at h
    exact (selection q w).subset (standard q w) a t h
  · intro v a x
    rw [k]
    exact (selection q w).sign (ordinals q) a x
  · intro v a x y t
    let ρ := cons (number y) (cons (number x) (moveAt a e))
    have hr : Open.Change (basis q) ((machine q).num ((machine q).run q (PR.args y x)))
        ((machine q).num ((machine q).zero v)) := revise (verifies q y x t)
    have hr' : HoldsAt q v ρ (PR.Arith.Holds (up₂ m) (up₂ d) 0 v₁) := by
      apply Open.reads (K := machine q) (P := paired q) q y x _ _ rfl rfl hr
      · change writeAt a (e m) = _
        rw [o]
        rfl
      · exact g.move a
    intro u z h
    exact hr' z h

end

end Annotated.Layered.NamesModel.Subgraph

namespace GeneralIIR.Subgraph
open SetLogic SetLogic.PR SetLogic.PR.Arith

section
/-! All numbers range over the model. Recursion uses set induction on a bounded comparison of two actual sets. -/
variable {D : Type} {M : Model D} {w : D} {k l n : Nat}
variable {f : Frame M w} {a : Algebra (Digits M w)} {ρ : Fin n → D} {u : Fin n}

def Inside (f : Frame M w) (a : Algebra (Digits M w)) (q : PR k) (g : D) : Prop :=
  ∀ x y, f.At g x y → a.run q x = y

theorem oneStep (hw : ρ u = w) {q : PR k} {G : Table q n} (r : Sat M ρ (row q u G))
    {x : Fin k → Digits M w} {y : Digits M w} (h : f.At (ρ (G 0)) x y) :
    Evidence f ρ q G x y := by
  unfold row at r
  obtain h₀ := (sat_ball _ _ _ _).mp r (f.pack x y) h
  rw [satRows f (ρ := cons (f.pack x y) ρ) (u := u.succ) hw] at h₀
  obtain ⟨x',h₁⟩ := h₀
  rw [sat_bex, push_skip, cons_succ, hw, someDigits f] at h₁
  obtain ⟨y',a',p⟩ := h₁
  simp only [satTuple f, cons_succ, push_skip, cons_zero, push_front] at a'
  obtain ⟨rfl,rfl⟩ := f.pack_unique (x := x) (u := x') (y := y) (v := y') a'
  refine (satStep f q G x y ?_ ?_ ?_ rfl).mp p
  · exact (push_skip ..).trans hw
  · intro i
    exact push_skip ..
  · intro i
    exact push_front ..

theorem recursive {z : PR k} {s : PR (k+2)}
    (ha : f.Correct a) (hw : ρ u = w) (G : Table (.prec z s) n)
    (r : Sat M ρ (row (.prec z s) u G))
    (base : Inside f a z (ρ (G v₁)))
    (next : Inside f a s (ρ (rest (count z+1) (fun i => G i.succ) 0))) :
    Inside f a (.prec z s) (ρ (G 0)) := by
  obtain ⟨target,can⟩ := ha.graphs (.prec z s)
  have all (tail : Fin k → Digits M w) :
      ∀ i y, f.At (ρ (G 0)) (cons i tail) y → f.At target (cons i tail) y := by
    apply graph_induction f
    intro i ih y h
    apply (can _ _).mpr
    rcases oneStep hw r h with ⟨zero,b⟩|⟨j,v,m,p,t⟩
    · have eq : i = a.zero := Subtype.ext (equalZero f.ext zero ha.first)
      rw [eq, a.base]
      exact base _ _ b
    · have eq : i = a.succ j := Subtype.ext (equalNext f.ext m (ha.next j))
      have prev := (can _ _).mp (ih j m.1 v p)
      rw [eq,a.step,prev]
      exact next _ _ t
  intro x y h
  rw [← uncons x] at h ⊢
  exact (can _ _).mp (all _ _ _ h)

theorem subsidiary (gs : Fin l → PR k)
    (ih : ∀ i G, Sat M ρ (lines (gs i) u G) → Inside f a (gs i) (ρ (G 0)))
    (r : Ren (counts gs) n) (h : Sat M ρ (siblings gs (fun i => lines (gs i) u) u r)) :
    ∀ i, Inside f a (gs i) (ρ (roots gs r i)) := by
  induction l with
  | zero => exact fun i => Fin.elim0 i
  | succ l rec =>
    intro i
    cases i using Fin.cases with
    | zero => exact ih 0 (first (count (gs 0)+1) r) h.1
    | succ i =>
      exact rec (fun j => gs j.succ) (fun j => ih j.succ)
        (rest (count (gs 0)+1) r) h.2 i

theorem contained (ha : f.Correct a) (hw : ρ u = w) (q : PR k) (G : Table q n)
    (h : Sat M ρ (lines q u G)) : Inside f a q (ρ (G 0)) := by
  induction q with
  | null =>
    intro x y b
    rw [a.null]
    exact Subtype.ext (equalZero f.ext ha.first (oneStep (G := G) hw h b))
  | next =>
    intro x y b
    rw [a.next]
    exact Subtype.ext (equalNext f.ext (ha.next _) (oneStep (G := G) hw h b))
  | var i =>
    intro x y b
    rw [a.var]
    exact Subtype.ext (Eq.symm (oneStep (G := G) hw h b))
  | comp p gs hp hs =>
    let r : Ren (count (.comp p gs)) n := fun i => G i.succ
    have outer := hp (first (count p+1) r) h.2.1
    have children := subsidiary gs hs (rest (count p+1) r) h.2.2
    intro x y b
    obtain ⟨z,e,t⟩ := oneStep (G := G) hw h.1 b
    have c : (fun i => a.run (gs i) x) = z := funext fun i => children i _ _ (e i)
    rw [a.comp,c]
    exact outer _ _ t
  | prec z s hz hs =>
    exact recursive ha hw G h.1 (hz _ h.2.1) (hs _ h.2.2)

end

section
/-! Keep the original TI, graph positions and binary program. Only the
hypothesis about the entries of the program tables changes. -/
variable {D : Type} {M : Model D} {w : D}
  {q : PR 2} {f : Frame M w} {a : Algebra (Digits M w)}

theorem pureGoal (q : PR 2) : Pure (Goal q) :=
  .closed (.imp (matrix q).pure (.each mTI.pure))

theorem restrictTest {n : Nat} {ρ : Fin n → D} {u g : Fin n}
    (ha : f.Correct a) (hw : ρ u = w) (r : Inside f a q (ρ g))
    (p : SetInduction M w (a.rel q)) : Sat M ρ (SetTI u g) := by
  rw [SetTI,Sat]
  intro X
  simp only [TI,Progress,sat_imp,sat_ball,sat_subeq,Sat,cons_zero,cons_succ,hw,allDigits f]
  intro sub h
  apply p X sub
  intro x ih
  apply h x
  intro y e
  have v := (holdsAt f ha (ρ := cons y.val (cons x.val (cons X ρ)))
    (g := up₂ g.succ) (i := up₂ u.succ) hw
    (x := 0) (y := v₁) (u := y) (v := x) rfl rfl).mp e
  exact ih y (r _ _ v)

theorem transfer (k : KPRules M) (e : Extensional M) (p : TrueIn M (PR.WF q)) :
    TrueIn M (Goal q) := by
  rw [Goal,sat_close]
  intro ρ
  rw [sat_imp]
  intro test
  let f : Frame M (ρ 0) := ⟨k,e,(satNatSet e _ _).mp test.1⟩
  exact restrictTest f.correct rfl (contained f.correct rfl q Fin.succ test.2)
    (use_wf f.correct p)

theorem kp (q : PR 2) : Provable KP (imp (PR.WF q) (Goal q)) := by
  apply completeKP (.imp (pure_wf q) (pureGoal q))
  intro D M e k
  exact (sat_imp _ _ _ _).mpr (transfer k e)

theorem detach {T : AxSet} {A B : F 0}
    (h : Provable T (imp A B)) (p : Provable T A) : Provable T B := by
  apply Deriv.cut (imp A B)
  · exact .sub (by simp) h
  · change Deriv T (.and (neg (neg A)) (neg B) :: [B])
    rw [neg_neg]
    apply Deriv.and
    · exact .sub (by simp) p
    · exact .sub (by intro x hx; simp at hx ⊢; exact hx.symm) (.init B)

theorem convert {T : AxSet} (base : ∀ ⦃A⦄, KP A → T A) (p : Provable T (PR.WF q)) :
    Provable T (Goal q) := by
  refine detach ?_ p
  apply (kp q).replace
  exact fun _ t => ax_theorem (base t)

end

end GeneralIIR.Subgraph

namespace Annotated.Layered.StableTest
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)

section
/-! Recover the subgraph test at each budget. The remaining assumption transfers the
interpretation of one bounded query. -/
open Annotated.Layered.Script Annotated.Layered.Script.Arithmetic Annotated.Layered.NamesModel
open Annotated.Layered.Endpoint (start Args)
open IIR.Beth IIR.Beth.Diagram IIR.Beth.Frame
open SetLogic (PR cons)
open SetLogic.PR.Arith (count v₁ SetTI TI)
open GeneralIIR.Subgraph (Test Goal)
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation] {T : SetLogic.AxSet} {q : PR 2}

abbrev Answers (q : PR 2) := Have single (Script.K (Counting.allPoints q))

def Trial (q : PR 2) : Prop :=
  ∀ ρ : Args names (count q + 2) start, HoldsAt q start ρ (Test q) →
    HoldsAt q start (cons (test q start) ρ) (TI (Fin.succ 0) (Fin.succ v₁) 0)

theorem fromTrial (h : Trial q) : Answers q := by
  obtain ⟨ρ,o,g,a⟩ := GeneralIIR.Subgraph.Open.installed (Subgraph.catalogue q start) q
  let t := Subgraph.showing (w := start) (e := cons (test q start) ρ)
    (m := Fin.succ 0) (d := Fin.succ v₁) (b := 0) q o g rfl
  have r : HoldsAt q start ρ (Test q) := a (Endpoint.here q start)
  exact Endpoint.read (t.recover (h ρ r))

omit [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation] in
theorem one {M : Frame} {m : M.World} {g : Diagram M}
    (p : SetLogic.Provable T (Goal q)) (model : g.Honors T)
    (f : Fin (count q + 2) → M.D m) (x : M.D m) (u : g.Holds f (Test q)) :
    g.Holds (cons x f) (TI (Fin.succ 0) (Fin.succ v₁) 0) := by
  have s : g.Holds (w := m) f (SetLogic.imp (Test q) (SetTI 0 v₁)) :=
    openAll (d := g) (w := m) (A := SetLogic.imp (Test q) (SetTI 0 v₁))
      (transfer (w := m) (d := g) (C := Goal q) model p Fin.elim0) f
  have t : g.Holds (w := m) f (SetTI 0 v₁) :=
    Diagram.applyAt (d := g) (w := m) (ρ := f) (A := Test q) (B := SetTI 0 v₁) s u
  intro v
  exact Diagram.allAt (d := g) (w := m) (ρ := f) (B := TI (Fin.succ 0) (Fin.succ v₁) 0) t x

def Local (q : PR 2) (T : SetLogic.AxSet) : Prop :=
  ∀ ρ : Args names (count q+2) start, HoldsAt q start ρ (Test q) →
    ∃ (M : Frame) (m : M.World) (g : Diagram M) (f : Fin (count q+2) → M.D m) (x : M.D m),
      g.Honors T ∧ g.Holds f (Test q) ∧
        (g.Holds (cons x f) (TI (Fin.succ 0) (Fin.succ v₁) 0) →
          HoldsAt q start (cons (test q start) ρ) (TI (Fin.succ 0) (Fin.succ v₁) 0))

theorem byTest (t : Local q T) (p : SetLogic.Provable T (Goal q)) : Answers q := by
  apply fromTrial
  intro ρ h
  obtain ⟨_,_,_,f,x,a,b,c⟩ := t ρ h
  exact c (one p a f x b)

theorem lower (base : ∀ ⦃A⦄, SetLogic.KP A → T A) (t : Local q T)
    (p : SetLogic.Provable T (PR.WF q)) : Answers q :=
  byTest t (GeneralIIR.Subgraph.convert base p)

end

section
/-! Connect each record of the bounds to the accessibility goal for the identical
code. The caller supplies the two initial operations and the name at the higher level. -/
open SetLogic (PR)
open Stratification.FiniteBounds (joint)
variable {k b : Nat} {q : PR 2} {T : SetLogic.AxSet}

def Passage (k b : Nat) (q : PR 2) (T : SetLogic.AxSet) : Prop :=
  let B := ledger k b
  ∃ (s : Wide.Syntax) (a : @Wide.Rules B s)
    (z : Vacant.Syntax) (u : @Vacant.Rules B z)
    (r : Recipes) (t : @WithTrees B r), @Local B s a z u r t (@calculateDefault B) q T

theorem extract (t : Passage k b q T) (p : SetLogic.Provable T (GeneralIIR.Subgraph.Goal q)) :
    Obtained k b q := by
  obtain ⟨s,a,z,u,r,h,g⟩ := t
  exact @byTest (ledger k b) s a z u r h (@calculateDefault (ledger k b)) T q g p

theorem account (base : ∀ ⦃A⦄, SetLogic.KP A → T A) (t : Passage k b q T)
    (p : SetLogic.Provable T (PR.WF q)) : joint (k+2) b q :=
  result (extract t (GeneralIIR.Subgraph.convert base p))

end

end Annotated.Layered.StableTest

/-! At the initial site compare the path semantics with the local set interpretation
within one level. Both interpretations still quantify over future sites. -/
namespace Annotated.Layered.NamesModel
open Annotated.Write Annotated.Layered.Script Annotated.Layered.Script.Arithmetic.Path Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Script.Arithmetic hiding K
open SetLogic (PR)
open IIR.Beth IIR.Beth.Frame
open Annotated.Layered.Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable [Book] [Recipes] [WithTrees] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}
open SetLogic (F cons)
open VTree.Tower (World Step localDiagram At)

abbrev ground (q : PR 2) (w : Endpoint.Place) : World :=
  ⟨w.X,w.base,0,inferInstance,room q,site q w.base,w.term,w.num,⟨_,Vacant.nilAt (letters w.base)⟩⟩

def Graded {q : PR 2} (p : (Endpoint.frame q names).Truth l) (t : (Tower.frame Tower.flat).Truth l) :=
  ∀ (w : Endpoint.Place) (e : Args names l w), p.atW (w := w) e ↔ t.atW (w := ground q w) e

variable {p p' : (Endpoint.frame q names).Truth l}
variable {t t' : (Tower.frame Tower.flat).Truth l}

theorem Graded.and (r : Graded p t) (s : Graded p' t') :
    Graded (p.meet p') (t.meet t') :=
  fun w e => and_congr (r w e) (s w e)

theorem Graded.deny (r : Graded p t) : Graded p.deny t.deny := by
  intro w e
  constructor
  · intro h v a
    apply Tower.single (w := ground q w) (v := v) a
      (fun v f => t.atW (w := v) (f ∘ e) → v.endAt)
    intro Y L m y b i u z
    let x : Endpoint.Place := ⟨Y,L,y,i⟩
    let c : Go q w x := ⟨m,b,u⟩
    exact h c ((r x (Endpoint.moveAt c e)).mpr z)
  · intro h v a y
    let t₁ : Step Tower.flat (ground q w) (ground q v) :=
      .along (ground q w) a.weakening v.num a.along
    exact h t₁ ((r v (Endpoint.moveAt a e)).mp y)

theorem Graded.each {p : (Endpoint.frame q names).Truth (l+1)}
    {t : (Tower.frame Tower.flat).Truth (l+1)} (r : Graded p t) : Graded p.each t.each := by
  intro w e
  constructor
  · intro h v a
    apply Tower.single (w := ground q w) (v := v) a
      (fun v f => ∀ x : v.D, t.atW (w := v) (cons x (f ∘ e)))
    intro Y L m y b i u z
    let x : Endpoint.Place := ⟨Y,L,y,i⟩
    let c : Go q w x := ⟨m,b,u⟩
    exact (r x (cons z (Endpoint.moveAt c e))).mp (h c z)
  · intro h v a y
    let t₁ : Step Tower.flat (ground q w) (ground q v) :=
      .along (ground q w) a.weakening v.num a.along
    exact (r v (cons y (Endpoint.moveAt a e))).mpr (h t₁ y)

theorem localAt (q : PR 2) (A : F l) :
    Graded ((basis q).val A) (localDiagram.val A) := by
  induction A with
  | mem | ad => exact fun _ _ => Iff.rfl
  | nmem x y =>
    exact Graded.deny (p := (basis q).val (.mem x y))
      (t := localDiagram.val (.mem x y)) (fun _ _ => Iff.rfl)
  | nad x =>
    exact Graded.deny (p := (basis q).val (.ad x))
      (t := localDiagram.val (.ad x)) (fun _ _ => Iff.rfl)
  | and _ _ h g => exact h.and g
  | or _ _ h g => exact (h.deny.and g.deny).deny
  | all _ h => exact h.each
  | ex _ h => exact h.deny.each.deny

end Annotated.Layered.NamesModel

/-! For each binary program, request a change of domain only for one bounded
counterexample with parameters at level zero. -/
namespace Annotated.Layered.StableTest
open Annotated.Layered.Mahlo.VTree Annotated.Layered.Mahlo.VTree.Tower
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open SetLogic (PR F AxSet Matrix cons neg ren)
open SetLogic.PR.Arith (TI v₁ count mTI)
open GeneralIIR.Subgraph (Test Goal matrix)
open IIR.Beth
variable [Book] [Recipes] [WithTrees]
variable {q : PR 2} {w v : Tower.World} {k : Nat} {T : AxSet}

def clash (q : PR 2) : F (count q + 3) :=
  .and (ren Fin.succ (Test q)) (neg (TI (Fin.succ 0) (Fin.succ v₁) 0))

omit [Book] [Recipes] [WithTrees] in
theorem bounded (q : PR 2) : Matrix (clash q) :=
  .both ((matrix q).rename _) mTI.dual

def Moves (q : PR 2) (T : AxSet) : Prop :=
  ∀ (v : Tower.World), v.height = 0 → ∀ η : v.args (count q + 3), At v η (clash q) →
    ∃ (s : Segment.Point T) (e : s.fieldAt.args (count q + 3)),
      (s.fieldAt.endAt → v.endAt) ∧ Within s.fieldAt s.domain e ∧ At s.fieldAt e (clash q)

theorem flatHeight (a : Step Tower.flat w v) : v.height = w.height :=
  Tower.single a (fun v _ => v.height = w.height) (fun _ _ _ => rfl)

omit [Book] [Recipes] [WithTrees] in
theorem uncons {X : Type} (f : Fin (k+1) → X) : cons (f 0) (f ∘ Fin.succ) = f := by
  funext i
  cases i using Fin.cases <;> rfl

theorem pointed (s : Segment.Point T) (e : s.fieldAt.args k)
    (h : Within s.fieldAt s.domain e) (b : F k) (m : Matrix b) :
    (Segment.model T).Holds (w := s) (fun i => ⟨e i,h i⟩) b ↔ At s.fieldAt e b :=
  (Segment.correct T b s (fun i => ⟨e i,h i⟩)).trans (matrixAbsolute m s.trans h)

theorem settled (p : SetLogic.Provable T (Goal q)) (s : Segment.Point T)
    (e : s.fieldAt.args (count q+3)) (h : Within s.fieldAt s.domain e)
    (x : At s.fieldAt e (clash q)) : s.fieldAt.endAt := by
  obtain ⟨t,n⟩ := (atBoth _ _ _ _).mp x
  let f : s.EnvAt (count q+2) := fun i => ⟨_,h i.succ⟩
  let a : s.ObjAt := ⟨_,h 0⟩
  have l : (Segment.model T).Holds (w:=s) f (Test q) :=
    (pointed s (e ∘ Fin.succ) (fun i => h i.succ) _ (matrix q)).mpr
      ((atRename _ _ _ _).mp t)
  have y : (Segment.model T).Holds (w:=s) (cons a f) (TI (Fin.succ 0) (Fin.succ v₁) 0) := one p (Segment.honors T) f a l
  have z : cons a f = (fun i => (⟨e i,h i⟩ : s.ObjAt)) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [z] at y
  have v : At s.fieldAt e (TI (Fin.succ 0) (Fin.succ v₁) 0) :=
    (pointed s e h (TI (Fin.succ 0) (Fin.succ v₁) 0) mTI).mp y
  exact (atNeg _ _ _).mp n (.stay _) v

end Annotated.Layered.StableTest
