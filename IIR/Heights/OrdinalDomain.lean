module

public import IIR.Calibration.Arithmetic
public import IIR.Heights.Heights

@[expose] public section

set_option autoImplicit false

/-!
# One register for the whole ordinal chain

Every step is checked by bounded tests in the given register.  Recursion
on a standard natural number fixes the length of the formula. A witness
for any lower ordinal belongs to the same register by its first clause.
-/
namespace MahloDomains.Stages
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w R a α : D} {n : Nat}

def Point (M : Model D) (R α a : D) :=
  Origin.Ordinal M α ∧ row M.mem R α a ∧ supports M a Fstar

def Line (M : Model D) (R : D) : Nat → D → D → Prop
  | 0, α, a => Point M R α a
  | i+1, α, a => Point M R α a ∧ ∃ β, M.mem β α ∧ ∃ b, M.mem b a ∧ Line M R i β b

def dStar : Defines .bounded (n := 1) (fun _ M ρ => supports M (ρ 0) Fstar) :=
  ⟨insidePart 0 Fstar,IIR.RecursiveMahlo.bounded 0 Fstar,fun _ _ ρ => read_part 0 ρ Fstar⟩

def onStar {a : Val n} (i : Formula.Index a) :
    Defines .bounded (n := n) (fun D M ρ => supports M (a D M ρ) Fstar) :=
  at1 (P := fun _ M b => supports M b Fstar) dStar i

def dPoint : Defines .bounded (n := 3) (fun _ M ρ => Point M (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Point
  repeat' first | apply Origin.atOrdinal | apply dRow | apply onStar | formula_step

def onPoint {R α a : Val n} (i : Formula.Index R) (j : Formula.Index α) (l : Formula.Index a) :
    Defines .bounded (n := n) (fun D M ρ => Point M (R D M ρ) (α D M ρ) (a D M ρ)) :=
  at3 (P := fun _ => Point) dPoint i j l

def liftLine {i : Nat} (d : Defines .bounded (n := 3)
    (fun _ M ρ => Line M (ρ 0) i (ρ 1) (ρ 2))) {R α a : Val n}
    (p : Formula.Index R) (q : Formula.Index α) (g : Formula.Index a) :
    Defines .bounded (n := n) (fun D M ρ => Line M (R D M ρ) i (α D M ρ) (a D M ρ)) :=
  at3 (P := fun _ M u => Line M u i) d p q g

def dLine : (i : Nat) → Defines .bounded (n := 3)
    (fun _ M ρ => Line M (ρ 0) i (ρ 1) (ρ 2))
  | 0 => dPoint
  | i+1 => by
    have d := dLine i
    simp only [Line]
    repeat' first | apply onPoint | apply liftLine d | formula_step

theorem Line.root (g : Line M R n α a) : Point M R α a := by
  cases n with
  | zero => exact g
  | succ _ => exact g.1

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
  (r : Register M w R)
include k e o r

theorem fromPoint (p : Point M R α a) : Recursive M w α := by
  have i := (atModel ((kp_rules _).mpr k)).mp p.2.2
  have g : Level M w α a := ⟨⟨p.1,R,r,p.2.1⟩,i.1,fun _ v => i.2 (.base v)⟩
  exact ⟨a,g,(reflectOrdinary k e o g).mpr i⟩

theorem toPoint (m : row M.mem R α a) (g : Recursive M w α) : Point M R α a := by
  obtain ⟨b,t,v⟩ := g
  obtain rfl := deterministic k e w _ a b ⟨R,r,m⟩ t.1.2
  exact ⟨t.1.1,m,((reflectOrdinary k e o t).mp v).supports⟩

theorem readLine (m : row M.mem R α a) :
    Line M R n α a ↔ chain M (Recursive M w) n α := by
  induction n generalizing α a with
  | zero => exact ⟨fromPoint k e o r,toPoint k e o r m⟩
  | succ i ih =>
    constructor
    · rintro ⟨p,β,v,b,_,g⟩
      exact ⟨fromPoint k e o r p,β,v,(ih g.root.2.1).mp g⟩
    · rintro ⟨p,β,v,g⟩
      obtain ⟨b,l,q,_⟩ := (Rows.elim r e m).1 _ v
      exact ⟨toPoint k e o r m p,β,v,b,l,(ih q).mpr g⟩

end MahloDomains.Stages

/-!
# A single existential sentence over a bounded ordinal-chain test

The container carries the register, omega, the largest ordinal and its
output. The same register supports all earlier ordinals used by the
certificate. All matrix checks, including child edges, are bounded.
-/
namespace MahloDomains.Stages
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w R a α : D} {n : Nat}

def Block (M : Model D) (n : Nat) (U : D) :=
  ∃ w, M.mem w U ∧ Origin.Omega M w ∧
    ∃ R, M.mem R U ∧ Register M w R ∧
      ∃ α, M.mem α U ∧ ∃ a, M.mem a U ∧ Line M R n α a

def dBlock (i : Nat) : Defines .bounded (n := 1) (fun _ M ρ => Block M i (ρ 0)) := by
  unfold Block
  repeat' first | apply onOmega | apply onRegister | apply liftLine (dLine i) | formula_step

def statement (n : Nat) := F.ex (dBlock n).form

theorem pure (n : Nat) : Pure (statement n) := .some (dBlock n).valid.isPure

theorem container (k : KPRules M) (w R α a : D) :
    ∃ U, M.mem w U ∧ M.mem R U ∧ M.mem α U ∧ M.mem a U := by
  let s := Horn.modelStock k
  let xs := [w,R,α,a]
  exact ⟨s.finite xs,s.member (xs := xs) (.head _),
    s.member (xs := xs) (.tail _ (.head _)),s.member (xs := xs) (.tail _ (.tail _ (.head _))),
    s.member (xs := xs) (.tail _ (.tail _ (.tail _ (.head _))))⟩

theorem ordinalMeaning (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w) :
    TrueIn M (statement n) ↔ ∃ α, chain M (Recursive M w) n α := by
  constructor
  · rintro ⟨U,g⟩
    obtain ⟨v,_,t,R,_,r,α,_,a,_,f⟩ := ((dBlock n).spec M e (one U)).mp g
    obtain rfl := Origin.omega_unique k e o t
    exact ⟨α,(readLine k e o r f.root.2.1).mp f⟩
  · rintro ⟨α,g⟩
    obtain ⟨a,R,r,p⟩ := Stratification.Hierarchy.stages k e w α
    obtain ⟨U,u,v,b,l⟩ := container k w R α a
    exact ⟨U,((dBlock n).spec M e (one U)).mpr
      ⟨w,u,o,R,v,r,α,b,a,l,(readLine k e o r p).mpr g⟩⟩

theorem members (k : KPRules M) (e : Extensional M) (i : Nat) :
    TrueIn M (statement i) ↔ TrueIn M (demand i Fstar) := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  rw [ordinalMeaning k e o,chains k e o,read_demand]
  exact exists_congr fun _ => (atChain ((kp_rules _).mpr k) i).symm

theorem insideKP (i : Nat) :
    Provable KP (imp (demand i Fstar) (statement i)) ∧
    Provable KP (imp (statement i) (demand i Fstar)) := by
  constructor
  · apply completeKP ((pure_demand ..).imp (pure _))
    intro D M e k
    exact (sat_imp ..).mpr (members k e i).mpr
  · apply completeKP ((pure _).imp (pure_demand ..))
    intro D M e k
    exact (sat_imp ..).mpr (members k e i).mp

theorem sameModel (k : Models M KP) (i : Nat) :
    TrueIn M (statement i) ↔ TrueIn M (demand i Fstar) := by
  letI := ((kp_rules _).mp k).nonempty
  exact ⟨(sat_imp ..).mp (sound k (insideKP i).2),(sat_imp ..).mp (sound k (insideKP i).1)⟩

end MahloDomains.Stages

/-!
# Preserving a specified ordinal parameter

The two existential tests, with the same free ordinal argument, are
interderivable in KP.  Projection need not preserve the original domain:
the reverse search can return its least admissible part of the same height.
-/
namespace MahloDomains.Stages
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w h α : D} {n : Nat}

def Root (M : Model D) (n : Nat) (α U : D) :=
  ∃ w, M.mem w U ∧ Origin.Omega M w ∧
    ∃ R, M.mem R U ∧ Register M w R ∧ ∃ a, M.mem a U ∧ Line M R n α a

def dRoot (i : Nat) : Defines .bounded (n := 2) (fun _ M ρ => Root M i (ρ 1) (ρ 0)) := by
  unfold Root
  repeat' first | apply onOmega | apply onRegister | apply liftLine (dLine i) | formula_step

def points (n : Nat) := F.ex (dRoot n).form

def membersAt (i : Nat) : F 2 :=
  .and (ren (cons 1 (cons 0 Fin.elim0)) dHeight.form)
    (ren (fun _ => 0) (many Fstar i))

def domains (i : Nat) := F.ex (membersAt i)

theorem matrixMembers (i : Nat) : Matrix (membersAt i) := by
  have b : Matrix (many Fstar i) := by
    induction i with
    | zero => exact IIR.RecursiveMahlo.bounded _ _
    | succ _ ih => exact .both (IIR.RecursiveMahlo.bounded _ _) (.some (ih.rename _))
  exact .both ((show Matrix dHeight.form from dHeight.valid).rename _) (b.rename _)

theorem readRoot (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w) :
    Sat M (one α) (points n) ↔ chain M (Recursive M w) n α := by
  constructor
  · rintro ⟨U,g⟩
    obtain ⟨v,_,t,R,_,r,a,_,f⟩ := ((dRoot n).spec M e (cons U (one α))).mp g
    obtain rfl := Origin.omega_unique k e o t
    exact (readLine k e o r f.root.2.1).mp f
  intro g
  obtain ⟨a,R,r,p⟩ := Stratification.Hierarchy.stages k e w α
  obtain ⟨U,u,v,_,l⟩ := container k w R α a
  exact ⟨U,((dRoot n).spec M e (cons U (one α))).mpr
    ⟨w,u,o,R,v,r,a,l,(readLine k e o r p).mpr g⟩⟩

theorem readDomains (k : KPRules M) (e : Extensional M) :
    Sat M (one α) (domains n) ↔ ∃ h, Height M h α ∧ chain M (mahlo M) n h := by
  apply exists_congr
  intro d
  rw [membersAt,Sat,sat_ren,dHeight.spec M e,sat_ren]
  have u : cons d (one α) ∘ (fun _ : Fin 1 => 0) = one d :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [u,read_many,atChain ((kp_rules _).mpr k)]
  rfl

theorem atIndex (k : KPRules M) (e : Extensional M) (α : D) (n : Nat) :
    Sat M (one α) (points n) ↔ Sat M (one α) (domains n) := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  rw [readRoot k e o,readDomains k e]
  constructor
  · intro s
    obtain ⟨a,t,u⟩ := fromIndices k e o s
    exact ⟨a,levelHeight k e o t,u.members⟩
  rintro ⟨d,f,s⟩
  obtain ⟨β,r⟩ := fromMembers k e o s
  have g : Height M d β := by cases n <;> exact r.1
  exact Height.unique e g f ▸ r.indices

theorem equivalence (i : Nat) :
    Provable KP (close (imp (points i) (domains i))) ∧
    Provable KP (close (imp (domains i) (points i))) := by
  have a : Pure (points i) := .some (dRoot i).valid.isPure
  have b : Pure (domains i) := .some (matrixMembers i).pure
  constructor
  · apply completeKP (a.imp b).closed
    intro D M e k
    rw [sat_close]
    intro ρ
    rw [←Slice.one_eq ρ,sat_imp]
    exact (atIndex k e _ i).mp
  · apply completeKP (b.imp a).closed
    intro D M e k
    rw [sat_close]
    intro ρ
    rw [←Slice.one_eq ρ,sat_imp]
    exact (atIndex k e _ i).mpr

end MahloDomains.Stages

section
/-!
# The ordinal reading in the three-sentence theory

An implication out of an existential matrix descends from KP, provided its
conclusion belongs to the upward fragment. Only the existential witness
and the original parameters need to fit together in an admissible cover.
-/
namespace MahloDomains.Three
open SetLogic IIR.RecursiveMahlo
variable {n : Nat} {A : F (n+1)} {B : F n}

theorem localize (a : Matrix A) (b : Up B)
    (d : Provable KP (close (imp (.ex A) B))) :
    Provable Theory (close (imp (.ex A) B)) := by
  apply complete
  intro N k
  rw [sat_close]
  intro ρ
  rw [sat_imp]
  rintro ⟨x,u⟩
  obtain ⟨h,i,r,v⟩ := gather k x ρ
  have l := (Floor.admits (floor k)).mp i
  letI := ((kp_rules _).mp l.2).nonempty
  have s := (sat_close ..).mp (sound l.2 d) (Slice.down v)
  have t : Sat (onDomain N h) (Slice.down v) (.ex A) := by
    apply (sat_domain ..).mpr
    exact ⟨x,r,(a.absolute l.1 (v.extend r)).mpr u⟩
  exact b.lift l.1 v ((sat_domain ..).mp ((sat_imp ..).mp s t))

end MahloDomains.Three
namespace MahloDomains.Stages
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {i n : Nat} {Γ : Seq n} {C : F 0}

theorem atThree (i : Nat) :
    Provable Three.Theory (close (imp (points i) (domains i))) ∧
    Provable Three.Theory (close (imp (domains i) (points i))) :=
  ⟨Three.localize (dRoot i).valid (.some (.mat (matrixMembers i))) (equivalence i).1,
   Three.localize (matrixMembers i) (.some (.mat (dRoot i).valid)) (equivalence i).2⟩

theorem fixedOrdinal (k : Models M Three.Theory) (α : D) (i : Nat) :
    Sat M (one α) (points i) ↔ Sat M (one α) (domains i) := by
  letI : Nonempty D := ⟨α⟩
  exact ⟨(sat_imp ..).mp ((sat_close ..).mp (sound k (atThree i).1) (one α)),
    (sat_imp ..).mp ((sat_close ..).mp (sound k (atThree i).2) (one α))⟩

theorem swap (i : Nat) :
    Provable Three.Theory (imp (demand i Fstar) (statement i)) ∧
    Provable Three.Theory (imp (statement i) (demand i Fstar)) :=
  ⟨Three.localize (n := 0) (Three.matrix Fstar i) (.some (.mat (dBlock i).valid)) (insideKP i).1,
    Three.localize (n := 0) (dBlock i).valid (.some (.mat (Three.matrix Fstar i))) (insideKP i).2⟩

inductive Four (i : Nat) : AxSet where
  | base {c : F 0} : Three.Theory c → Four i c
  | ordinal : Four i (statement i)

theorem clauses (i : Nat) :
    Four i C ↔ C ∈ [ext,Three.regular,Three.together,statement i] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro c
    cases c with
    | base x => cases x <;> simp
    | ordinal => simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact .base .extensional
    · exact .base .foundation
    · exact .base .joint
    · exact .ordinal

theorem sameFour (i : Nat) : Models M (Four i) ↔ Models M (Three.Four i) := by
  constructor
  · intro t C v
    cases v with
    | base a => exact t (.base a)
    | demand =>
      obtain ⟨U,m⟩ := t .ordinal
      letI : Nonempty D := ⟨U⟩
      exact (sat_imp ..).mp (sound (fun _ p => t (.base p)) (swap i).2) ⟨U,m⟩
  intro t C v
  cases v with
  | base a => exact t (.base a)
  | ordinal =>
    obtain ⟨a,p⟩ := t .demand
    letI : Nonempty D := ⟨a⟩
    exact (sat_imp ..).mp (sound (fun _ r => t (.base r)) (swap i).1) ⟨a,p⟩

theorem deriveFour (i : Nat) : SetLogic.Deriv (Four i) Γ ↔ SetLogic.Deriv (Three.Four i) Γ :=
  ⟨fun p => p.replace fun _ v => complete fun _ t => (sameFour i).mpr t v,
   fun p => p.replace fun _ v => complete fun _ t => (sameFour i).mp t v⟩

end MahloDomains.Stages

end

/-!
# Ordinal registers as an axiomatization of the external union

The fourth sentence can be replaced separately at each length. Only
standard lengths are used in the outer union. A single nonstandard
length or a set of all the witnesses is never required.
-/
namespace MahloDomains.Stages
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {Γ : Seq n} {w : D}

def row (i : Nat) := Increment.theory (statement i)
def family : AxSet := fun c => ∃ i, row i c
def reduced : AxSet := fun c => ∃ i, Four i c

theorem rowEquiv (i : Nat) : Models M (row i) ↔ Models M (stage i) := by
  constructor
  · intro t
    have k : Models M KP := fun _ c => t (.base c)
    exact (exactStage i).mpr ⟨k,(exactHeight k i).mp ((sameModel k i).mp (t .step))⟩
  intro t c r
  cases r with
  | base a => exact t (.base a)
  | step => exact (sameModel (fun _ a => t (.base a)) i).mpr (t (.levels Fstar))

theorem familyEquiv : Models M family ↔ Models M external :=
  ⟨fun t _ ⟨i,r⟩ => (rowEquiv i).mp (fun _ h => t ⟨i,h⟩) r,
    fun t _ ⟨i,r⟩ => (rowEquiv i).mpr (fun _ h => t ⟨i,h⟩) r⟩

theorem extMeaning (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w) :
    Models M family ↔ ∀ i, ∃ α, chain M (Recursive M w) i α := by
  constructor
  · intro t i
    exact (ordinalMeaning k e o).mp (t ⟨i,.step⟩)
  rintro t _ ⟨i,s⟩
  cases s with
  | base a => exact (kp_rules _).mpr k a
  | step => exact (ordinalMeaning k e o).mpr (t i)

theorem rowProof (i : Nat) : SetLogic.Deriv (row i) Γ ↔ SetLogic.Deriv (stage i) Γ :=
  ⟨fun p => p.replace fun _ a => complete fun _ t => (rowEquiv i).mpr t a,
   fun p => p.replace fun _ a => complete fun _ t => (rowEquiv i).mp t a⟩

theorem sameProof : SetLogic.Deriv family Γ ↔ SetLogic.Deriv external Γ :=
  ⟨fun p => p.replace fun _ a => complete fun _ t => familyEquiv.mpr t a,
   fun p => p.replace fun _ a => complete fun _ t => familyEquiv.mp t a⟩

theorem short : SetLogic.Deriv reduced Γ ↔ SetLogic.Deriv Three.all Γ :=
  ⟨fun p => p.replace fun _ ⟨i,a⟩ =>
      complete fun _ t => (sameFour i).mpr (fun _ h => t ⟨i,h⟩) a,
   fun p => p.replace fun _ ⟨i,a⟩ =>
      complete fun _ t => (sameFour i).mp (fun _ h => t ⟨i,h⟩) a⟩

theorem sameCode (q : PR 2) :
    Provable reduced (PR.WF q) ↔ Provable external (PR.WF q) :=
  short.trans (Three.fixedCodes q)

theorem sameSearch (q : PR 2) :
    Provable reduced (PR.«Π₂» q) ↔ Provable external (PR.«Π₂» q) :=
  short.trans (Three.fixedSearch q)

theorem arithmetic (c : Numbers.Formula 0) :
    Provable reduced (Numbers.sentence c) ↔ Provable external (Numbers.sentence c) :=
  short.trans (Arithmetic.four c)

theorem value : o reduced = o external :=
  le_antisymm (Increment.relation fun q => (sameCode q).mp)
    (Increment.relation fun q => (sameCode q).mpr)

end MahloDomains.Stages
