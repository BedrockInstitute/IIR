module

public import IIR.LeastHeight.Truth

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 750000
set_option maxRecDepth 3600
namespace Annotated.Layered.Ground.Primer
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo (Able line)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width
open Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Ground.Width.SameLevel.Citation
open GeneralIIR.Tight.Section (Arrow)
open SetLogic (PR)
open Annotated.Counting (ℕᵢ)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {J : Base Z}
  {m : Y → X} {n : Z → Y} {q : PR 2} {A B C I T f g a b x y z w v : Obj X}
  {G H D : Grid X} {M N : Room X} {P S F : Family X} {s : Ops X}

section
open NextDomain
open StableTest.Rise (Current rates Jobs extra)
variable [Recipes] [WithTrees]

def Initial (u : Point) : Prop :=
  Station 0 (scene u) ∧ Jobs (scene u) extra

theorem ready (h : Logic E 0 C T s M D) (t : Roster.Equipped E 0 C T)
    (l : TermAt E a (Tree 0 C T)) (k : TermAt E v (Roster.Seat 0 C T M)) :
    Initial (Roster.sceneAt h t l k) :=
  ⟨⟨Roster.sceneAt h t l k,rfl,t,rfl⟩,
    assigned extra (Roster.bits h t l k) (Roster.anticipated h t l k)⟩

theorem allReady (h : Logic E 0 C T s M D) (t : Roster.Equipped E 0 C T)
    (l : TermAt E a (Tree 0 C T)) (k : TermAt E v (Roster.Seat 0 C T M))
    {w : Point} (e : Step (Roster.sceneAt h t l k) w) : Initial w := by
  refine NextDomain.single e (fun u _ => Initial u) ?_
  intro Y L m g r u _
  exact ready (h.pull r) (t.pull r) (l.pull r) (v:=g) u

def NextStage : Prop := StableTest.Rise.Step (Station 0) (Station 0) rates

theorem stageAt (z : NextStage) (h : Logic E 0 C T s M D) (t : Roster.Equipped E 0 C T)
    (l : TermAt E a (Tree 0 C T)) (k : TermAt E v (Roster.Seat 0 C T M)) (q : PR 2) :
    SmallTrial.Stage localDiagram (Roster.sceneAt h t l k) q := by
  intro J n m w y η u
  obtain ⟨p,c⟩ := allReady h t l k y
  have j : StableTest.Present localDiagram w SetLogic.infAx := presented (d:=localDiagram) (q:=q) (η:=η) u
  have r := (c.make (extended w) j).proper
  have k₀ := StableTest.Rise.Step.pass z z p r J n
  exact StableTest.Rise.direct (StableTest.bounded q) UniverseLevels.Bottom.valid StableTest.Rise.Names.ordinary
    (J:=J) (n:=n) m (scene w) k₀ η u

end

section
open Roster
variable [Recipes] [WithTrees]

theorem pointwise (h : Logic E 0 C T s M D) (u : Equipped E 0 C T)
    (t : TermAt E a T) (i : TermAt E I (Marks 0 C)) (g : TermAt E f (line (Slots 0 C I) T))
    (e : Coincide E M (Atom D a) (gather (Slots 0 C I) (hi D (Slots 0 C I) T f)))
    (k : TermAt E v (Seat 0 C T M)) :
    Has E (Atom (roll 0 C T M D) a) v ↔
    Has E (gather (Slots 0 C I) (hi (roll 0 C T M D) (Slots 0 C I) T f)) v := by
  let l := slotsAt h.syntaxAt.content i
  let b := Roster.oldRows h l g
  let p := h.fixed (.refl _) t
  let j := carriesAll h l g u (own h.syntaxAt.content i) (by decide) k
  exact (Roster.replace h p (gatherFixed h b (by decide)) e k).trans j

theorem rolled (h : Logic E 0 C T s M D) (u : Equipped E 0 C T) :
    Relay E C T M (station 0 C T M D) D (roll 0 C T M D) := by
  intro Y L m a I f r t i g e Z J n v o k
  let d := h.pull (r.comp o)
  have y := pointwise d (u.pull (r.comp o)) (t.pull o) (i.pull o) (g.pull o)
    (fun r₁ z => e (o.comp r₁) z) (v:=v) k
  exact y

theorem rolls (h : Logic E 0 C T s M D) (u : Equipped E 0 C T)
    (a : TermAt (nat E).bind F (T ∘ Prod.fst)) (p : Repeats E q C M (read D F)) :
    Repeats E q C (station 0 C T M D) (read (roll 0 C T M D) F) :=
  push ⟨h.syntaxAt.syntaxTy, fun r => h.fixed r⟩
    ⟨h.syntaxAt.syntaxTy, fun r => register h u r⟩ (rolled h u) a p

end

end Annotated.Layered.Ground.Primer

end

namespace Annotated.Layered.Ground.Numerical
open Write Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width Annotated.Layered.Ground.Width.SameLevel
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [Recipes]

/- Arithmetic sits in an actual ground tree.  Retractions are carried
   along an arrow.  A constant choice on every possible point of the
   ambient hierarchy is unnecessary. -/
variable [WithComputation]

structure World where
  X : Type
  base : Base X
  C : Obj X
  T : Obj X
  s : Ops X
  room : Room X
  deck : Grid X
  view : Logic base 0 C T s room deck
  term : Obj X
  here : Here base room term
  seed : {x : Obj X // TermAt base x (Tree 0 C T)}
  P : Family X
  S : Family X
  nums : Split (bin view.syntaxAt.content) (nat base) P S
  Q : Family X
  R : Family X
  bits : Split (bin view.syntaxAt.content) (bit base) Q R

namespace World
variable (w : World)
def point : NextDomain.Point :=
  ⟨w.X,w.base,0,inferInstance,w.C,w.T,w.s,w.room,w.deck,w.view,w.term,w.here,w.seed⟩

abbrev D := w.point.D
abbrev endAt := w.point.endAt
abbrev site := w.view.site
abbrev names := Tree 0 w.C w.T
abbrev args (n : Nat) := Fin n → w.D
abbrev sees (P : Mahlo.Place.Row w.X) := Has w.base P w.term
abbrev c₀ := w.view.syntaxAt.content
abbrev t₀ := w.view.syntaxAt.syntaxTy

def after {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) : World :=
  ⟨Y,L,w.C ∘ m,w.T ∘ m,w.s.to m,w.room.to m,w.deck ∘ m,w.view.pull r,t,u,
   ⟨_,w.seed.property.pull r⟩,rebase w.P m,rebase w.S m,w.nums.pull r,
   rebase w.Q m,rebase w.R m,w.bits.pull r⟩

def past {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) (x : w.D) :
    (w.after r u).D := ⟨x.val ∘ m,x.property.pull r⟩
end World

inductive Step : World → World → Type 1 where
  | along (w : World) {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
      (l : Way L (w.room.to m) (w.term ∘ m) t) : Step w (w.after r u)

variable {w v u : World}
def Step.lift : {w v : World} → Step w v → NextDomain.Step w.point v.point
  | _, _, .along w r u l => .along w.point r u l

def Step.stay (w : World) : Step w w :=
  .along w (.refl _) w.here (w.site.stay (.refl _) w.here)

def Step.comp {w v u : World} (a : Step w v) (b : Step v u) : Step w u := by
  cases a with
  | along r t e =>
    cases b with
    | along d z l =>
      exact .along w (r.comp d) z
        (w.site.chain (r.comp d) (w.here.pull (r.comp d)) (t.pull d) z (e.pull d) l)

abbrev send (a : Step w v) (x : w.D) : v.D := NextDomain.send a.lift x

def frame : Frame where
  World := World
  D := World.D
  Map := Step
  stay := Step.stay _
  comp := Step.comp
  send := send
  here _ := rfl
  path a b _ := by cases a; cases b; rfl
  stop := World.endAt
  keep a := NextDomain.pass a.lift
  seed := World.seed

end Annotated.Layered.Ground.Numerical

namespace Annotated.Layered.SmallTrial
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (PR F cons neg ren)
open SetLogic.PR.Arith (TI v₁ count up₂ Progress)
open GeneralIIR.Subgraph (Test Goal)
open GeneralIIR.Subgraph.Open (Engine Image Change Pairs Catalogue actualEdge installed)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
variable {q : PR 2} {K : Engine d} {P : Pairs d} {y : M.D w} {l : Nat}

section
/- Unary stage predicate at the named naturals. The progress premise
   examines later names, including ones wholly absent at the source. -/
def Edge (K : Engine d) (q : PR 2) (x y : K.N w) :=
  Change d (K.num (K.run q (PR.args y x))) (K.num (K.zero w))

structure Atoms (K : Engine d) (q : PR 2) (y : M.D w) : Prop where
  part : ∀ {v} (a : M.Map w v) (t : M.D v), d.Has t (M.send a y) → d.Has t (K.omega v)
  cover : ∀ {v} (_a : M.Map w v) (t : M.D v), d.Has t (K.omega v) →
    (∀ {u} (b : M.Map v u) (x : K.N u), Change d (M.send b t) (K.num x) →
      Change d (K.num x) (M.send b t) → M.stop u) → M.stop v
  step : ∀ {v} (a : M.Map w v) (x : K.N v),
    (∀ {u} (b : M.Map v u) (z r : K.N u), M.send b (K.num x) = K.num z →
      Edge K q z r → d.Has (K.num r) (M.send (M.comp a b) y)) →
    d.Has (K.num x) (M.send a y)

abbrev Indices (q : PR 2) := count q + 3
abbrev Env (M : Frame) (q : PR 2) (w : M.World) := M.Env (Indices q) w
abbrev numbers (q : PR 2) : Fin (Indices q) := Fin.succ 0
abbrev table (q : PR 2) : Fin (Indices q) := Fin.succ v₁

def key (q : PR 2) : F (Indices q + 2) :=
  PR.Arith.Holds (up₂ (numbers q)) (up₂ (table q)) 0 v₁

def prior (q : PR 2) : F (Indices q + 1) :=
  SetLogic.ball (numbers q).succ (SetLogic.imp (key q) (.mem 0 (up₂ 0)))

structure Data (K : Engine d) (P : Pairs d) (q : PR 2) (e : Env M q w) : Prop where
  atoms : Atoms K q (e 0)
  nat : e (numbers q) = K.omega w
  graph : Image K P q (e (table q))

variable {e : Env M q w}
theorem Data.below (s : Data K P q e) : d.Holds e (SetLogic.subeq 0 (numbers q)) := by
  refine bounded (d := d) (ρ := e) (x := 0) (B := .mem 0 (numbers q).succ) ?_
  intro v a t h
  apply (lookup (d := d) (cons t (M.move a e)) 0 (numbers q).succ).mpr
  rw [SetLogic.cons_zero, SetLogic.cons_succ, Frame.move, s.nat, K.omegaMove]
  exact s.atoms.part a t h

theorem Data.before (s : Data K P q e) (a : M.Map w v) (x z : K.N v)
    (h : d.Holds (cons (K.num x) (M.move a e)) (prior q)) (p : Edge K q x z) :
    d.Has (K.num z) (M.send a (e 0)) := by
  let ρ := cons (K.num x) (M.move a e)
  apply (lookup (d := d) (cons (K.num z) ρ) 0 (up₂ 0)).mp
  have m : ρ (numbers q).succ = K.omega v :=
    (congrArg (M.send a) s.nat).trans (K.omegaMove a)
  have u : d.Holds (cons (K.num z) ρ) (key q) :=
    actualEdge q v a x z p s.nat s.graph
  exact applyAt (d := d) (A := key q) (ρ := cons (K.num z) ρ) (B := .mem 0 (up₂ 0))
    (Diagram.read (d := d) (ρ := ρ) (x := (numbers q).succ)
      (B := SetLogic.imp (key q) (.mem 0 (up₂ 0))) h (K.num z) (m.symm ▸ K.inside z)) u

end

section
variable {e : Env M q w}

theorem Data.atNumber (s : Data K P q e) (a : M.Map w v) (x : K.N v)
    (h : d.Holds (cons (K.num x) (M.move a e)) (prior q)) :
    d.Has (K.num x) (M.send a (e 0)) := by
  refine s.atoms.step a x ?_
  intro u b z r c k
  have t : d.Holds (M.move b (cons (K.num x) (M.move a e))) (prior q) := stronger (d := d) (ρ := cons (K.num x) (M.move a e)) (A := prior q) b h
  rw [Frame.insert, ← Frame.past, c] at t
  exact s.before (M.comp a b) z r t k

theorem Data.atAny (s : Data K P q e) (a : M.Map w v) (t : M.D v)
    (m : d.Has t (K.omega v))
    (h : d.Holds (cons t (M.move a e)) (prior q)) :
    d.Holds (cons t (M.move a e)) (.mem 0 (Fin.succ 0)) := by
  apply (d.val (.mem 0 (Fin.succ 0))).stable
  intro u b n
  let g := M.comp a b
  have m' : d.Has (M.send b t) (K.omega u) := (K.omegaMove b) ▸ ship b m
  refine s.atoms.cover g _ m' ?_
  intro r c x toX fromX
  apply n c
  have p : d.Holds (M.move (M.comp b c) (cons t (M.move a e))) (prior q) := stronger (d := d) (ρ := cons t (M.move a e)) (A := prior q) (M.comp b c) h
  rw [Frame.insert, M.path, ← Frame.past] at p
  let k := M.comp a (M.comp b c)
  have pc : d.Holds (cons (K.num x) (M.move k e)) (prior q) := toX (M.move k e) (prior q) p
  have q₀ : d.Holds (cons (K.num x) (M.move k e)) (.mem 0 (Fin.succ 0)) := (lookup (d := d) (cons (K.num x) (M.move k e)) 0 (Fin.succ 0)).mpr
    (s.atNumber k x pc)
  have r₀ : d.Holds (cons (M.send c (M.send b t)) (M.move k e)) (.mem 0 (Fin.succ 0)) := fromX (M.move k e) (.mem 0 (Fin.succ 0)) q₀
  rw [← Frame.past, Frame.insert, M.path, ← Frame.past]
  exact r₀

theorem Data.progress (s : Data K P q e) :
    d.Holds e (Progress (numbers q) (table q) 0) := by
  refine bounded (d := d) (ρ := e) (x := numbers q)
    (B := SetLogic.imp (prior q) (.mem 0 (Fin.succ 0))) ?_
  intro v a t m
  rw [s.nat, K.omegaMove] at m
  apply Diagram.imply
  intro u b h
  rw [Frame.insert, ← Frame.past] at h ⊢
  have m' := ship (d := d) b m
  rw [K.omegaMove] at m'
  exact s.atAny (M.comp a b) _ m' h

theorem Data.recover (s : Data K P q e)
    (h : d.Holds e (TI (numbers q) (table q) 0)) (x : K.N w) :
    d.Has (K.num x) (e 0) := by
  let a : F (Indices q) := SetLogic.ball (numbers q) (.mem 0 (Fin.succ 0))
  have step : d.Holds e (SetLogic.imp (Progress (numbers q) (table q) 0) a) :=
    applyAt (d := d) (ρ := e) (A := SetLogic.subeq 0 (numbers q)) (B := SetLogic.imp (Progress (numbers q) (table q) 0) a) h s.below
  have result : d.Holds e a := applyAt (d := d) (ρ := e)
    (A := Progress (numbers q) (table q) 0) (B := a) step s.progress
  exact (lookup (d := d) (cons (K.num x) e) 0 (Fin.succ 0)).mp
    (Diagram.read (d := d) (ρ := e) (x := numbers q) (B := .mem 0 (Fin.succ 0)) result
      (K.num x) (s.nat.symm ▸ K.inside x))

end

section
/- The only top-level call to the accepting model is the bounded clash.
   Numbers, names, membership and stopping in this statement are at
   one and the same base point. -/
theorem Trial.allNumbers (h : Trial d w q y)
    (a : Atoms K q y) (c : Catalogue K P w) (x : K.N w) : d.Has (K.num x) y := by
  obtain ⟨ρ,o,g,t⟩ := installed c q
  have z : d.Holds ρ (Test q) := by
    have v : d.Holds (M.move M.stay ρ) (Test q) := t M.stay
    rwa [Frame.still] at v
  let r : Data K P q (cons y ρ) := ⟨a,o,g⟩
  exact r.recover (h ρ z) x

theorem Trial.obtainAt (h : Trial d w q y)
    (a : Atoms K q y) (c : Catalogue K P w) (x : K.N w)
    (read : d.Has (K.num x) y → Obtained 0 0 q) : Obtained 0 0 q :=
  read (h.allNumbers a c x)

theorem Stage.answer (h : Stage d w q)
    (a : Atoms K q y) (c : Catalogue K P w) (x : K.N w)
    (read : d.Has (K.num x) y → Obtained 0 0 q)
    (p : SetLogic.Provable UniverseLevels.Bottom.theory (PR.WF q)) : Obtained 0 0 q :=
  (h.trial p y).obtainAt a c x read

def Ready (q : PR 2) : Prop :=
  ∃ (M : Frame) (d : Diagram M) (w : M.World) (K : Engine d) (P : Pairs d)
    (y : M.D w) (x : K.N w), Atoms K q y ∧ Catalogue K P w ∧
      (d.Has (K.num x) y → Obtained 0 0 q) ∧ Stage d w q

theorem Ready.result (h : Ready q)
    (p : SetLogic.Provable UniverseLevels.Bottom.theory (PR.WF q)) : Stratification.FiniteBounds.joint 2 0 q := by
  obtain ⟨_,_,_,_,_,_,x,a,c,f,g⟩ := h
  exact Annotated.Layered.result (g.answer a c x f p)

end

end Annotated.Layered.SmallTrial

namespace Annotated.Layered.Ground.Numerical
open Write Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width Annotated.Layered.Ground.Width.SameLevel
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [Recipes]
variable [WithComputation]

/- The predecessor premise only uses ordinary substitutions over the
current term. Movement to an arbitrary site is paid for once outside. -/
def Progress (w : World) (q : SetLogic.PR 2) (F : Family w.X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {v x : Obj Y},
    Arrow L w.base m → Here L (w.room.to m) v → Way L (w.room.to m) (w.term ∘ m) v →
    Num L x →
    (∀ {Z : Type} {J : Base Z} {n : Z → Y} {y : Obj Z}, Arrow J L n →
      Num J y → Have J (holds q y (x ∘ n)) →
      Has J (Mahlo.Place.right (w.deck ∘ (m ∘ n)) (plug F (m ∘ n) y)) (v ∘ n)) →
    Has L (Mahlo.Place.right (w.deck ∘ m) (plug F m x)) v

structure Test (w : World) (q : SetLogic.PR 2) (F : Family w.X) (x : Obj w.X) : Prop where
  valid : TermAt (nat w.base).bind F (w.T ∘ Prod.fst)
  step : Progress w q F
  point : Num w.base x
  read : w.sees (Mahlo.Place.right w.deck (fill F x)) → Obtained 0 0 q

def Source [WithTrees] (q : SetLogic.PR 2) : Prop :=
  ∃ (w : World) (F : Family w.X) (x : Obj w.X), Test w q F x ∧ SmallTrial.Stage NextDomain.localDiagram w.point q

end Annotated.Layered.Ground.Numerical

set_option maxHeartbeats 750000
set_option maxRecDepth 3600
namespace Annotated.Layered.Ground.Primer
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo (Able line)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width
open Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Ground.Width.SameLevel.Citation
open GeneralIIR.Tight.Section (Arrow)
open SetLogic (PR)
open Annotated.Counting (ℕᵢ)

section
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {J : Base Z}
  {m : Y → X} {n : Z → Y} {q : PR 2} {A B C I T f g a b x y z w v : Obj X}
  {G H D : Grid X} {M N : Room X} {P S F : Family X} {s : Ops X}
open Numerical
variable [Recipes]

theorem progression (w : World) {R : Family w.X} (a : TermAt (nat w.base).bind R (w.T ∘ Prod.fst))
    (e : Repeats w.base q w.C w.room (read w.deck R)) : Progress w q R := by
  intro Y L m v x r k _ t j
  obtain ⟨I,f,_,p,b⟩ := e r t
  let h : Batch w.base w.room 0 0 w.T w.deck := ⟨w.t₀,fun r => w.view.fixed r⟩
  let g := onArguments ((numbers h a).pull r) p.shape p.value
  apply (coincideHere b k).mpr
  apply g.bring k
  intro Z J n c l d
  exact j l (use (p.shape.wk l) (nat _) (p.value.pull l) d) (p.edge l d)

open Roster
variable [WithTrees] {Q R : Family X}

theorem assemble (z : NextStage) (h : Logic E 0 C T s M D) (t : Equipped E 0 C T)
    (w₀ : Here E M w) (a : TermAt (nat E).bind F (T ∘ Prod.fst))
    (e : Repeats E q C M (read D F))
    (a₀ : Split (bin h.syntaxAt.content) (nat E) P S)
    (b₀ : Split (bin h.syntaxAt.content) (bit E) Q R)
    (x₀ : Num E x) (g : Has E (Atom D (fill F x)) w → Obtained 0 0 q) :
    Source q := by
  obtain ⟨y,l⟩ := t.seed
  let b : World := ⟨X,E,C,T,s,station 0 C T M D,roll 0 C T M D,logic h t,
    Roster.start 0 C T s M w,startAt h w₀,⟨y,l⟩,P,S,a₀,Q,R,b₀⟩
  refine ⟨b,F,x,⟨a,progression b a (rolls h t a e),x₀,?_⟩,stageAt z h t l (startAt h w₀) q⟩
  exact fun u => g ((onBlank h t w₀ (h.fixed (.refl E) (specialize (nat E) a x₀))).mp u)

end

section
section
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {J : Base Z}
  {m : Y → X} {n : Z → Y} {q : PR 2} {A B C I T f g a b x y z w v : Obj X}
  {G H D : Grid X} {M N : Room X} {P S F : Family X} {s : Ops X}

open Numerical
open Width.Rise (core coreAt toA toBit)

variable [Recipes] [WithTrees]

theorem admission (z : NextStage) (x₀ : Num E x) (q : PR 2)
    (r : Halt E (SmallPath.room q) x → Obtained 0 0 q) :
    Source q := by
  let k := nat E
  let c := coreAt k k
  let u := toA k k x₀
  let v := toBit k k x₀ x₀
  let b : Tableau.BaseWidth E 0 (core 0 (K ℕᵢ) (K ℕᵢ)) :=
    ⟨c,_,_,_,alwaysAt c,(extract c).chain v⟩
  obtain ⟨M,T,s,D,w,F,h,w₀,a,e,g⟩ := first x₀ q b u
  exact assemble z h (Roster.Equipped.viaCore k k h.syntaxAt.syntaxTy x₀ x₀) w₀ a e u v x₀
    (fun p => r (g p))

end

section
local instance book : Book := ledger 0 0
attribute [local instance] Canopy.smallTrees Canopy.fromOrdinaryW

theorem entry (q : PR 2) (z : NextStage) : Numerical.Source q :=
  admission z (nat single).var q (SmallPath.startAt q)

end

end

end Annotated.Layered.Ground.Primer
