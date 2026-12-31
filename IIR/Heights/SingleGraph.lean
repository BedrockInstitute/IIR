module

public import IIR.Heights.Record

@[expose] public section

set_option autoImplicit false

/-!
# A single formula of arity four suffices

The operation is partial. For every parameter it is single-valued. It is
total just when the corresponding universal test has answers. Only in
the latter case do we ask for a lower ordinal closed under its values.
-/
namespace MahloDomains.Graphs
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy Stages
variable {D : Type} {M : Model D} {w p ξ η ν X α a : D} {n : Nat}

abbrev test := Triple.universal.delta
abbrev mat : Matrix test := Triple.universal.bounded

def Collect (M : Model D) (p ξ η z : D) :=
  ∃ w, M.mem w z ∧ Origin.Omega M w ∧
    ∃ t, M.mem t z ∧ Ticket test M w p ξ η t

def onTicket {v0 v1 v2 v3 v4 : Val n}
    (i0 : Formula.Index v0) (i1 : Formula.Index v1) (i2 : Formula.Index v2)
    (i3 : Formula.Index v3) (i4 : Formula.Index v4) :
    Defines .bounded (n := n) (fun D M ρ =>
      Ticket test M (v4 D M ρ) (v3 D M ρ) (v2 D M ρ) (v1 D M ρ) (v0 D M ρ)) :=
  at5 (P := fun _ M t y x p w => Ticket test M w p x y t) (dTicket mat) i0 i1 i2 i3 i4

def dCollect : Defines .bounded (n := 4)
    (fun _ M ρ => Collect M (ρ 3) (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Collect
  repeat' first | apply onOmega | apply onTicket | formula_step

def generator : F 4 := dCollect.form

theorem matrix : Matrix generator := dCollect.valid

def Total (M : Model D) (p : D) :=
  ∀ x, Origin.Ordinal M x → ∃ y, relation generator M (one p) x y

def TestAll (M : Model D) (w α a : D) (i : Nat) :=
  ∀ p, Total (onDomain M a) p →
    ∃ β, M.mem β α ∧ Degrees M w i β ∧ Below generator M a β (one p)

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem definition : relation generator M (one p) ξ η ↔ Selection test M w p ξ η := by
  rw [←ticket_iff k e]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨v,_,q,t,_,g⟩ :=
      (dCollect.spec M e (cons z (cons η (cons ξ (one p))))).mp h
    obtain rfl := Origin.omega_unique k e o q
    exact ⟨t,g⟩
  rintro ⟨t,h⟩
  obtain ⟨z,m,n⟩ := k.pair w t
  exact ⟨z,(dCollect.spec M e (cons z (cons η (cons ξ (one p))))).mpr
    ⟨w,m,o,t,n,h⟩⟩

omit o in
theorem partialMap (v : relation generator M (one p) ξ η)
    (u : relation generator M (one p) ξ ν) : η = ν := by
  obtain ⟨w,h⟩ := Origin.exists_omega k e
  exact unique k e ((definition k e h).mp v) ((definition k e h).mp u)

theorem total_iff (c : Covered M w) : Total M p ↔ Move.ForAll test M (one p) := by
  constructor
  · intro m x
    obtain ⟨ξ,X,⟨h,r⟩,s⟩ := c x
    obtain ⟨η,t⟩ := m ξ h
    obtain ⟨_,_,B,Y,l,_,_,q⟩ := ((definition k e o).mp t).1
    obtain rfl := deterministic k e _ _ B X l r
    obtain ⟨y,_,b⟩ := q x s
    exact ⟨y,b⟩
  intro t x l
  obtain ⟨y,q⟩ := cost k e o c mat t l
  exact ⟨y,(definition k e o).mpr q⟩

omit o in
theorem toMap (h : Total M p) : Map generator M (one p) := by
  obtain ⟨w,g⟩ := Origin.exists_omega k e
  intro x m
  obtain ⟨y,u⟩ := h x m
  exact ⟨y,((definition k e g).mp u).1.1,u,fun _ _ r => partialMap k e r u⟩

end MahloDomains.Graphs

/-!
# One fixed formula versus all ordinal functions

Everywhere below we quantify over all parameter values, including
nonstandard ones. The graph formula is independent of the requested
depth of the reflecting target. There is no enumeration of functions.
-/
namespace MahloDomains.Graphs
open SetLogic Seven.Graph Seven.Recode Stratification.Hierarchy Stages
variable {D : Type} {M : Model D} {w p d α a : D}

def Test (M : Model D) :=
  ∀ p, Total M p → ∃ d, Marked M d ∧ Closed generator M (one p) d

theorem weaken (k : KPRules M) (e : Extensional M) (v : Fixed M) : Test M :=
  fun p t => v generator matrix (one p) (toMap k e t)

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem specialize (v : Closed generator M (one p) d) :
    Closed (dTicket mat).form M (args p w) d := by
  intro x h ox y oy a
  exact v x h ox y oy ((definition k e o).mpr ((graph k e mat).mp a))

theorem fullTest (c : Covered M w) : Test M ↔ Full M := by
  constructor
  · intro h
    apply Unary.all k e
    intro p t
    obtain ⟨d,m,v⟩ := h p ((total_iff k e o c).mpr t)
    exact ⟨d,m,closedTest k e o c mat t m (specialize k e o v)⟩
  intro h
  exact weaken k e (forward k e h)

theorem markedTest (p : Stages.Level M w α a) :
    Test (onDomain M a) ↔ Reflects M w α a := by
  obtain ⟨v,l,c⟩ := fromMarked k e (marked k e o p)
  rw [reflectMarked k e o p]
  exact fullTest ((kp_rules _).mp p.2.2) (ext_domain e p.2.1) l c

theorem cutTest (p : Stages.Level M w α a) (i : Nat) :
    TestAll M w α a i ↔ Reflects M w α a := by
  constructor
  · intro t
    apply (markedTest k e o p).mp
    intro u h
    obtain ⟨β,j,g,v⟩ := t u h
    obtain ⟨b,q⟩ := g.base
    have l := (q.1.less k e p.1).mp j
    let b' : {z // M.mem z a} := ⟨b,l⟩
    exact ⟨b',(marked_iff e p.2.1 b').mpr (marked k e o q),
      (closed_iff k e o p (b := b') q _).mpr v⟩
  intro t u h
  exact enoughCuts k e o i p t generator matrix (one u)
    (toMap ((kp_rules _).mp p.2.2) (ext_domain e p.2.1) h)

theorem allFunctions (p : Stages.Level M w α a) (i j : Nat) :
    TestAll M w α a i ↔ Cuts M w α a j :=
  (cutTest k e o p i).trans ⟨enoughCuts k e o j p,back k e o j p⟩

theorem single (i : Nat) :
    Recursive M w α ↔ ∃ a, Stages.Level M w α a ∧ TestAll M w α a i :=
  exists_congr fun _ => and_congr_right fun p => (cutTest k e o p i).symm

end MahloDomains.Graphs

/-!
# A closed sentence testing one ordinal graph

All quantifiers of this sentence will be scoped to a given domain. The
graph may be partial. The consequent asks only for value closure.
-/
namespace MahloDomains.Graphs
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy Stages
variable {D : Type} {M : Model D} {w a α : D} {n : Nat}

def onCollect {p x y t : Val n} (i : Formula.Index p) (j : Formula.Index x)
    (l : Formula.Index y) (h : Formula.Index t) :
    Defines .unbounded (n := n) (fun D M ρ =>
      Collect M (p D M ρ) (x D M ρ) (y D M ρ) (t D M ρ)) :=
  at4 (P := fun _ M t y x p => Collect M p x y t) dCollect.weaken h l j i

def TotalAt (M : Model D) (p : D) :=
  ∀ x, Origin.Ordinal M x → ∃ y t, Collect M p x y t

def Seal (M : Model D) (p d : D) :=
  ∀ x, M.mem x d → Origin.Ordinal M x →
    ∀ y, Origin.Ordinal M y → ∀ t, Collect M p x y t → M.mem y d

def dTotal : Defines .unbounded (n := 1) (fun _ M ρ => TotalAt M (ρ 0)) := by
  unfold TotalAt
  repeat' first | apply Origin.atOrdinal | apply onCollect | formula_step

def dSeal : Defines .unbounded (n := 2) (fun _ M ρ => Seal M (ρ 1) (ρ 0)) := by
  unfold Seal
  repeat' first | apply Origin.atOrdinal | apply onCollect | formula_step

def dRule : Defines .unbounded (n := 0)
    (fun _ M _ => ∀ p, TotalAt M p → ∃ d, Marked M d ∧ Seal M p d) := by
  apply Defines.all
  apply Defines.implies dTotal
  apply Defines.ex
  apply Defines.conj
  · apply Defines.weaken
    apply onMarked
    formula_step
  exact dSeal

def law : F 0 := dRule.form

theorem readLaw (e : Extensional M) : TrueIn M law ↔ Test M := by
  apply (dRule.spec M e Fin.elim0).trans
  have fact (p x y : D) : relation generator M (one p) x y ↔ ∃ t, Collect M p x y t :=
    exists_congr fun t => dCollect.spec M e (cons t (cons y (cons x (one p))))
  have totalAt (p : D) : TotalAt M p ↔ Total M p :=
    forall_congr' fun x => forall_congr' fun _ => exists_congr fun y => (fact p x y).symm
  refine forall_congr' fun p => imp_congr (totalAt p) (exists_congr fun d =>
    and_congr_right fun _ => ?_)
  constructor
  · intro q x s r y z l
    obtain ⟨t,u⟩ := (fact _ _ _).mp l
    exact q x s r y z t u
  exact fun q x s r y z t u => q x s r y z ((fact _ _ _).mpr ⟨t,u⟩)

def requirement : F 1 := .and dMarked.form (restrict 0 (embed law))

theorem matrixRequirement : Matrix requirement :=
  .both dMarked.valid (Pure.within (Pure.rename dRule.valid _) _)

theorem readRequirement (e : Extensional M) (a : D) :
    Sat M (one a) requirement ↔ Marked M a ∧ Test (onDomain M a) := by
  rw [requirement,Sat,dMarked.spec M e,sat_restrict,scoped_embed,←true_domain]
  exact and_congr_right fun m => readLaw (ext_domain e m.1.trans)

theorem onLevel (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    (p : Stages.Level M w α a) : Sat M (one a) requirement ↔ Recursive M w α := by
  rw [readRequirement e,markedTest k e o p,and_iff_right (marked k e o p)]
  constructor
  · exact fun h => ⟨a,p,h⟩
  rintro ⟨b,r,t⟩
  obtain rfl := deterministic k e _ _ _ _ p.1.2 r.1.2
  exact t

end MahloDomains.Graphs

/-!
# Iterating the fixed graph test at specified ordinal heights

One witness in the canonical class fixes the target of each replacement.
The closure test itself does not ask for parameters or witnesses in the
smaller domain. The argument for recovering them uses only totality.
-/
namespace MahloDomains.Graphs
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy Stages IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w a α : D} {n : Nat}

def sequence : Nat → F 1
  | 0 => requirement
  | n+1 => .and requirement (bex 0 (ren (fun _ => 0) (sequence n)))

def demandGraph (i : Nat) := F.ex (sequence i)

theorem matrixSequence (i : Nat) : Matrix (sequence i) := by
  induction i with
  | zero => exact matrixRequirement
  | succ n ih => exact .both matrixRequirement (.some (ih.rename _))

theorem markedRoot (e : Extensional M) (s : Sat M (one a) (sequence n)) :
    Marked M a := by
  apply ((readRequirement e a).mp _).1
  cases n with
  | zero => exact s
  | succ _ => exact s.1

theorem readSequence (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    (p : Stages.Level M w α a) :
    Sat M (one a) (sequence n) ↔ chain M (Recursive M w) n α := by
  induction n generalizing a α with
  | zero => exact onLevel k e o p
  | succ i ih =>
    rw [sequence,Sat,onLevel k e o p,sat_bex,chain]
    have l (b : D) : Sat M (cons b (one a)) (ren (fun _ => 0) (sequence i)) ↔
        Sat M (one b) (sequence i) := by
      rw [sat_ren]
      have u : cons b (one a) ∘ (fun _ : Fin 1 => 0) = one b :=
        funext fun j => Fin.cases rfl (fun r => Fin.elim0 r) j
      rw [u]
    apply and_congr_right'
    constructor
    · rintro ⟨b,t,q⟩
      have h := (l b).mp q
      obtain ⟨β,c,g⟩ := (inner k e o p).mpr ⟨t,markedRoot e h⟩
      exact ⟨β,c,(ih g).mp h⟩
    rintro ⟨β,c,g⟩
    obtain ⟨b,t,_⟩ := fromIndices k e o g
    exact ⟨b,(t.1.less k e p.1).mp c,(l b).mpr ((ih t).mpr g)⟩

theorem readDemand (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w) :
    TrueIn M (demandGraph n) ↔ ∃ α, chain M (Recursive M w) n α := by
  constructor
  · rintro ⟨a,t⟩
    have v := markedRoot (n := n) (a := a) e t
    obtain ⟨α,u⟩ := existsHeight k e v.1.trans
    exact ⟨α,(readSequence k e o (levelOfMarked k e o v u)).mp t⟩
  rintro ⟨α,s⟩
  obtain ⟨a,p,_⟩ := fromIndices k e o s
  exact ⟨a,(readSequence k e o p).mpr s⟩

theorem series (k : KPRules M) (e : Extensional M) (i : Nat) :
    TrueIn M (demandGraph i) ↔ TrueIn M (demand i Fstar) := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  rw [readDemand k e o,←ordinalMeaning k e o,members k e i]

end MahloDomains.Graphs

/-!
# Keeping the last ordinal fixed in any model

The equivalence is derivable already over the three-sentence base. The
common ordinal can be nonstandard. The two witnessing sets need not agree.
-/
namespace MahloDomains.Graphs
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy Stages IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w a α : D} {n : Nat}

def chosen (i : Nat) : F 2 :=
  .and (ren (cons 1 (cons 0 Fin.elim0)) dHeight.form)
    (ren (fun _ => 0) (sequence i))

def request (i : Nat) := F.ex (chosen i)

theorem boundedChosen (i : Nat) : Matrix (chosen i) :=
  .both ((show Matrix dHeight.form from dHeight.valid).rename _) ((matrixSequence i).rename _)

theorem readChosen (e : Extensional M) :
    Sat M (cons a (one α)) (chosen n) ↔ Height M a α ∧ Sat M (one a) (sequence n) := by
  rw [chosen,Sat,sat_ren,dHeight.spec M e,sat_ren]
  have u : cons a (one α) ∘ (fun _ : Fin 1 => 0) = one a :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [u]
  rfl

theorem readRequest (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w) :
    Sat M (one α) (request n) ↔ chain M (Recursive M w) n α := by
  constructor
  · rintro ⟨a,p⟩
    obtain ⟨h,v⟩ := (readChosen (n := n) (a := a) (α := α) e).mp p
    exact (readSequence k e o (levelOfMarked k e o (markedRoot e v) h)).mp v
  intro t
  obtain ⟨a,p,_⟩ := fromIndices k e o t
  exact ⟨a,(readChosen e).mpr ⟨levelHeight k e o p,(readSequence k e o p).mpr t⟩⟩

theorem interchange (i : Nat) :
    Provable KP (close (imp (request i) (domains i))) ∧
    Provable KP (close (imp (domains i) (request i))) := by
  have eq : ∀ {D : Type} {M : Model D}, KPRules M → Extensional M → ∀ α,
      Sat M (one α) (request i) ↔ Sat M (one α) (domains i) := by
    intro D M k e α
    obtain ⟨w,o⟩ := Origin.exists_omega k e
    rw [readRequest k e o,←readRoot k e o,atIndex k e α i]
  have a : Pure (request i) := .some (boundedChosen i).pure
  have b : Pure (domains i) := .some (matrixMembers i).pure
  constructor
  · apply completeKP (a.imp b).closed
    intro D M e k
    rw [sat_close]
    intro ρ
    rw [←Slice.one_eq ρ,sat_imp]
    exact (eq k e _).mp
  · apply completeKP (b.imp a).closed
    intro D M e k
    rw [sat_close]
    intro ρ
    rw [←Slice.one_eq ρ,sat_imp]
    exact (eq k e _).mpr

theorem overThree (i : Nat) :
    Provable Three.Theory (close (imp (request i) (domains i))) ∧
    Provable Three.Theory (close (imp (domains i) (request i))) :=
  ⟨Three.localize (boundedChosen i) (.some (.mat (matrixMembers i))) (interchange i).1,
   Three.localize (matrixMembers i) (.some (.mat (boundedChosen i))) (interchange i).2⟩

theorem fixed (k : Models M Three.Theory) (α : D) (i : Nat) :
    Sat M (one α) (request i) ↔ Sat M (one α) (domains i) := by
  letI : Nonempty D := ⟨α⟩
  exact ⟨(sat_imp ..).mp ((sat_close ..).mp (sound k (overThree i).1) (one α)),
    (sat_imp ..).mp ((sat_close ..).mp (sound k (overThree i).2) (one α))⟩

end MahloDomains.Graphs

/-!
# A graph-based axiomatization of the original external union

One and the same bounded relation checks the partial function at each
level of every demand. KP stays fixed when passing to this presentation.
Substituting the three-sentence base preserves every arithmetic theorem.
-/
namespace MahloDomains.Graphs
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {i n : Nat} {Γ : Seq n}

theorem inside (i : Nat) :
    Provable KP (imp (demand i Fstar) (demandGraph i)) ∧
    Provable KP (imp (demandGraph i) (demand i Fstar)) := by
  have q : Pure (demandGraph i) := .some (matrixSequence i).pure
  constructor
  · apply completeKP ((pure_demand ..).imp q)
    intro D M e k
    exact (sat_imp ..).mpr (series k e i).mpr
  · apply completeKP (q.imp (pure_demand ..))
    intro D M e k
    exact (sat_imp ..).mpr (series k e i).mp

theorem exchange (i : Nat) :
    Provable Three.Theory (imp (demand i Fstar) (demandGraph i)) ∧
    Provable Three.Theory (imp (demandGraph i) (demand i Fstar)) :=
  ⟨Three.localize (n := 0) (Three.matrix Fstar i) (.some (.mat (matrixSequence i))) (inside i).1,
   Three.localize (n := 0) (matrixSequence i) (.some (.mat (Three.matrix Fstar i))) (inside i).2⟩

def row (i : Nat) := Increment.theory (demandGraph i)
def family : AxSet := fun c => ∃ i, row i c

inductive Four (i : Nat) : AxSet where
  | base {c : F 0} : Three.Theory c → Four i c
  | ask : Four i (demandGraph i)

def reduced : AxSet := fun c => ∃ i, Four i c

theorem rowModel (i : Nat) : Models M (row i) ↔ Models M (stage i) := by
  constructor
  · intro t
    have k : Models M KP := fun _ c => t (.base c)
    letI := ((kp_rules _).mp k).nonempty
    exact (exactStage i).mpr ⟨k,(exactHeight k i).mp
      ((sat_imp ..).mp (sound k (inside i).2) (t .step))⟩
  intro t c r
  cases r with
  | base a => exact t (.base a)
  | step =>
    have k : Models M KP := fun _ c => t (.base c)
    letI := ((kp_rules _).mp k).nonempty
    exact (sat_imp ..).mp (sound k (inside i).1) (t (.levels Fstar))

theorem model : Models M family ↔ Models M external :=
  ⟨fun t _ ⟨j,r⟩ => (rowModel j).mp (fun _ h => t ⟨j,h⟩) r,
    fun t _ ⟨j,r⟩ => (rowModel j).mpr (fun _ h => t ⟨j,h⟩) r⟩

theorem fourModel (i : Nat) : Models M (Four i) ↔ Models M (Three.Four i) := by
  constructor
  · intro t c r
    cases r with
    | base a => exact t (.base a)
    | demand =>
      obtain ⟨a,p⟩ := t .ask
      letI : Nonempty D := ⟨a⟩
      exact (sat_imp ..).mp (sound (fun _ b => t (.base b)) (exchange i).2) ⟨a,p⟩
  intro t c r
  cases r with
  | base a => exact t (.base a)
  | ask =>
    obtain ⟨a,p⟩ := t .demand
    letI : Nonempty D := ⟨a⟩
    exact (sat_imp ..).mp (sound (fun _ b => t (.base b)) (exchange i).1) ⟨a,p⟩

theorem proof : SetLogic.Deriv (row i) Γ ↔ SetLogic.Deriv (stage i) Γ :=
  ⟨fun d => d.replace fun _ a => complete fun _ t => (rowModel i).mpr t a,
   fun d => d.replace fun _ a => complete fun _ t => (rowModel i).mp t a⟩

theorem union : SetLogic.Deriv family Γ ↔ SetLogic.Deriv external Γ :=
  ⟨fun d => d.replace fun _ a => complete fun _ t => model.mpr t a,
   fun d => d.replace fun _ a => complete fun _ t => model.mp t a⟩

theorem thin : SetLogic.Deriv reduced Γ ↔ SetLogic.Deriv Three.all Γ :=
  ⟨fun p => p.replace fun _ ⟨j,a⟩ =>
      complete fun _ t => (fourModel j).mpr (fun _ h => t ⟨j,h⟩) a,
   fun p => p.replace fun _ ⟨j,a⟩ =>
      complete fun _ t => (fourModel j).mp (fun _ h => t ⟨j,h⟩) a⟩

theorem arithmetic (c : Numbers.Formula 0) :
    Provable reduced (Numbers.sentence c) ↔ Provable external (Numbers.sentence c) :=
  thin.trans (Arithmetic.four c)

theorem value : o reduced = o external :=
  le_antisymm (Increment.relation fun q => (thin.trans (Three.fixedCodes q)).mp)
    (Increment.relation fun q => (thin.trans (Three.fixedCodes q)).mpr)

end MahloDomains.Graphs
