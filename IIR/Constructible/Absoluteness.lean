module

public import IIR.Calibration.NoMahloMember
public import IIR.Heights.InitialSegments

@[expose] public section

set_option autoImplicit false

/-!
# Preservation of the ambient limit and Mahlo principles

For the Mahlo step the ambient request carries a *generator*, not just
the parameter. At each input, it asks for answers on an entire level
with certificates that the answers belong to the class. The lower target
contains the generator and its own answer certificates.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w z : D} {A : F 3}
variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e

theorem limitPreserved (t : Models M KPl) : Models (world M) KPl := by
  apply (limit (extensional k e)).mpr
  refine ⟨models k e,fun x => ?_⟩
  obtain ⟨u,g,a,b,s,m⟩ := x.property
  obtain ⟨d,r,h⟩ := ((limit e).mp t).2 a
  obtain ⟨c,v,f⟩ := image k e g h
  let c' : Entry M := ⟨c,madeStage k e g v.stage⟩
  have h' := (absolute k e dMarked (one c')).mpr f
  exact ⟨c',(v.stage.below k e s r).1 _ m,h'.admissibleProof (rules k e) (extensional k e)⟩

include o

theorem request (f : Matrix A)
    (u : ∀ x, Made M x → ∃ y, Made M y ∧ Evaluate A M y x z) (i : D) :
    ∃ U, Request A M w z i U := by
  obtain ⟨b,R,p⟩ := stages k e w i
  have t (x : D) (m : M.mem x b) : ∃ W, Answer A M w z x W := by
    obtain ⟨_,h,r⟩ := u x ⟨w,o,i,b,⟨R,p⟩,m⟩
    exact record k e o h r
  obtain ⟨S,l⟩ := (dAnswer f).col k e (cons z (one w)) b t
  let s := Horn.modelStock k
  let xs := [b,R,S]
  exact ⟨s.finite xs,b,s.member (xs := xs) (.head _),
    R,s.member (xs := xs) (.tail _ (.head _)),p,
    S,s.member (xs := xs) (.tail _ (.tail _ (.head _))),l⟩

theorem descendRequest (h : reflects M) (f : Matrix A) (p : Made M z)
    (u : ∀ x, Made M x → ∃ y, Made M y ∧ Evaluate A M y x z) :
    ∃ b, Marked M b ∧ M.mem z b ∧ Opened A M b z := by
  obtain ⟨c,g,s,l⟩ := level k e o p
  let ρ := cons w (cons z (one c))
  let q := dRequest f
  have a : Move.ForAll q.form M ρ := by
    intro i
    obtain ⟨U,m⟩ := request k e o f u i
    exact ⟨U,(q.spec M e _).mpr m⟩
  obtain ⟨d,r,h',t⟩ := h q.form q.valid ρ a
  obtain ⟨b,v,j⟩ := image k e o r
  refine ⟨b,j,(v.stage.below k e s (h' 2)).1 _ l,v.respond ?_⟩
  intro x m
  let x' : {x // M.mem x d} := ⟨x,m⟩
  obtain ⟨U,y⟩ := t x'
  exact ⟨U.val,U.property,
    (Seven.Recode.absolute q e r.1 (cons U (cons x' (Slice.down h')))).mp
      ((q.spec _ (ext_domain e r.1) _).mp y)⟩

omit o in
theorem unary (h : reflects M) : Unary (world M) := by
  obtain ⟨v,g⟩ := Origin.exists_omega k e
  intro p u
  have f := Triple.universal.bounded
  have a (x y : Entry M) : Evaluate Triple.universal.delta (world M) y x p ↔
      Evaluate Triple.universal.delta M y.val x.val p.val :=
    absolute k e (dEvaluate f) (cons y (cons x (one p)))
  have b (x : D) (m : Made M x) :
      ∃ y, Made M y ∧ Evaluate Triple.universal.delta M y x p.val := by
    obtain ⟨y,w⟩ := u ⟨x,m⟩
    exact ⟨y.val,y.property,(a ⟨x,m⟩ y).mp w⟩
  obtain ⟨d,l,r,t⟩ := descendRequest k e g h f p.property b
  let d' : Entry M := ⟨d,madeMarked k e g l⟩
  have j := (absolute k e dMarked (one d')).mpr l
  refine ⟨d',j,r,(opened_iff f (extensional k e) j.1.trans (z := p) r).mpr ?_⟩
  intro x m
  obtain ⟨y,y',s⟩ := t x.val m
  let z : Entry M := ⟨y,closed k e d'.property y'⟩
  exact ⟨z,y',(a x z).mpr s⟩

omit o in
theorem mahloPreserved (m : Models M KPM) : Models (world M) KPM :=
  Full.ordinary (rules k e) (extensional k e)
    ((unary k e ((IIR.RecursiveMahlo.models e).mp m).2).all (rules k e) (extensional k e))

end MahloDomains.Kernel

/-!
# Arithmetic and well-foundedness are absolute for inner structures

Arithmetic needs only KP and all the old ordinals. To lift well-foundedness
we use one pair of nested admissible members. Their marked images are
available inside every inner structure. The original rank argument then
works even when the enclosing model has additional sets of numbers.
-/
namespace MahloDomains.Kernel
open SetLogic PR PR.Arith Stratification.Hierarchy IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {X : D → Prop} {d a : D} {n : Nat} {C : SetLogic.F n}

def PairOf (M : Model D) := ∃ d a, admissible M d ∧ admissible M a ∧ M.mem a d

theorem universal (s : Section.closed M X) (p : Section.Universal C)
    (ρ : Fin n → Subtype X) (h : Sat M (Subtype.val ∘ ρ) C) :
    Sat (Section.model M X) ρ C := by
  induction p with
  | matrix b => exact (Section.same s b ρ).mpr h
  | either _ _ ih jh => exact Or.imp (ih ρ) (jh ρ) h
  | both _ _ ih jh => exact ⟨ih ρ h.1,jh ρ h.2⟩
  | each _ ih =>
    intro x
    apply ih (cons x ρ)
    rw [Horn.cons_map]
    exact h x.val

theorem restrictSentence (s : Section.closed M X) {A : SetLogic.F 0} (p : Section.Universal A)
    (h : TrueIn M A) : TrueIn (Section.model M X) A := by
  apply universal s p Fin.elim0
  rw [show Subtype.val ∘ (Fin.elim0 : Fin 0 → Subtype X) = (Fin.elim0 : Fin 0 → D)
      from funext fun i => Fin.elim0 i]
  exact h

variable (k : KPRules M) (e : Extensional M) (t : Inner M X)
include k e t

theorem markedPair (m : PairOf M) :
    ∃ d a, X d ∧ admissible M d ∧ admissible M a ∧ M.mem a d := by
  obtain ⟨d,a,p,q,l⟩ := m
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨u,v,_⟩ := image k e o p
  obtain ⟨b,c,_⟩ := image k e o q
  exact ⟨u,b,(least e k).2 X t u (madeStage k e o v.stage),
    v.admissibleOut,c.admissibleOut,(v.stage.below k e c.stage l).2.1⟩

theorem wf (m : PairOf M) (q : PR 2) :
    TrueIn (Section.model M X) (WF q) ↔ TrueIn M (WF q) := by
  obtain ⟨d,a,v,p,r,h⟩ := markedPair k e t m
  exact ⟨fun g => Bare.pairUp k e p r h (Bare.via (Section.graph q) t.1 v p g),
    restrictSentence t.1 (Section.graph q)⟩

theorem search (h : admissible M d) (q : PR 2) :
    TrueIn (Section.model M X) («Π₂» q) ↔ TrueIn M («Π₂» q) := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨b,c,_⟩ := image k e o h
  have l := (least e k).2 X t b (madeStage k e o c.stage)
  exact ⟨fun g => Bare.searchUp k e c.admissibleOut
    (Bare.via (Section.search q) t.1 l c.admissibleOut g),
    restrictSentence t.1 (Section.search q)⟩

theorem arithmetic (c : Numbers.Formula 0) :
    TrueIn (Section.model M X) (Numbers.sentence c) ↔ TrueIn M (Numbers.sentence c) := by
  have r := Arithmetic.subext t.1 e
  have l : Arithmetic.Ready M := Arithmetic.full k e
  have i : Arithmetic.Ready (Section.model M X) := Arithmetic.full t.2.1 r
  rw [Numbers.sentence,sat_close,sat_close]
  constructor
  · intro u ρ
    rw [sat_imp]
    intro a
    have f := (satNatSet e _ _).mp a
    have h : Origin.Ordinal M (ρ 0) :=
      ⟨fun _ g _ v => f.trans g v,fun x m _ g _ v => f.hereditary x m g v⟩
    exact Arithmetic.up t.1 l i r c ((sat_close ..).mpr u) ρ (t.2.2 _ h) a
  intro u ρ
  rw [sat_imp]
  intro a
  have m := (Section.same t.1 mNatSet ρ).mp a
  apply (Arithmetic.formula t.1 l i r c ρ 0 Fin.elim0 a (fun z => Fin.elim0 z)).mp
  exact (sat_imp ..).mp (u _) m

end MahloDomains.Kernel

/-!
# Relativization to the least class and conservation

The interpreting map is relativization to a fixed pure unary formula.
Conservation is deduced by proving that the particular sentence is
absolute for that class.
-/
namespace MahloDomains.Kernel
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {T : AxSet} {A : F 0}

inductive Augment (T : AxSet) : AxSet where
  | base {A : F 0} : T A → Augment T A
  | ax : Augment T Kernel.complete

structure Stable (T : AxSet) : Prop where
  extAx : T ext
  pure : ∀ ⦃A⦄, T A → Pure A
  kp : ∀ {D : Type} {M : Model D}, Models M T → KPRules M
  keep : ∀ {D : Type} {M : Model D}, Extensional M → Models M T → Models (world M) T

def Pairable (T : AxSet) : Prop :=
  ∀ {D : Type} {M : Model D}, Extensional M → Models M T → PairOf M

def Absolute (T : AxSet) (A : F 0) : Prop :=
  ∀ {D : Type} {M : Model D}, Extensional M → Models M T →
    (TrueIn (world M) A ↔ TrueIn M A)

def relativize (A : F 0) : F 0 := Section.translate dMade.form A

theorem truth (e : Extensional M) (A : F 0) :
    TrueIn M (relativize A) ↔ TrueIn (world M) A := by
  have h := Section.transfer (spec e) (Fin.elim0 : Fin 0 → Entry M) A
  rw [show Subtype.val ∘ (Fin.elim0 : Fin 0 → Entry M) = (Fin.elim0 : Fin 0 → D)
      from funext fun i => Fin.elim0 i] at h
  exact h

theorem pureRelativize (a : Pure A) : Pure (relativize A) :=
  Section.isPure dMade.valid a

namespace Stable
variable (s : Stable T)
include s

theorem interpret (a : Pure A) (p : Provable (Augment T) A) : Provable T (relativize A) := by
  apply complete_extensional s.extAx s.pure (pureRelativize a)
  intro D M e h
  have k := s.kp h
  letI := (rules k e).nonempty
  apply (truth e A).mpr
  refine sound ?_ p
  intro C v
  cases v with
  | base g => exact s.keep e h g
  | ax => exact inside k e

theorem internal (a : Pure A) (l : Absolute T A) :
    Provable T (imp (relativize A) A) ∧ Provable T (imp A (relativize A)) := by
  constructor
  · apply complete_extensional s.extAx s.pure ((pureRelativize a).imp a)
    intro D M e t
    exact (sat_imp ..).mpr ((truth e A).trans (l e t)).mp
  apply complete_extensional s.extAx s.pure (a.imp (pureRelativize a))
  intro D M e t
  exact (sat_imp ..).mpr ((truth e A).trans (l e t)).mpr

theorem conserve (a : Pure A) (l : Absolute T A) :
    Provable (Augment T) A ↔ Provable T A := by
  constructor
  · intro d
    apply complete_extensional s.extAx s.pure a
    intro D M e t
    letI := (s.kp t).nonempty
    exact (l e t).mp ((truth e A).mp (sound t (s.interpret a d)))
  exact fun d => d.replace fun _ h => ax_theorem (.base h)

theorem graphs (b : Pairable T) (q : PR 2) : Absolute T (PR.WF q) :=
  fun e h => wf (s.kp h) e (least e (s.kp h)).1 (b e h) q

theorem codes (b : Pairable T) (q : PR 2) :
    Provable (Augment T) (PR.WF q) ↔ Provable T (PR.WF q) :=
  s.conserve (PR.pure_wf q) (s.graphs b q)

theorem numbers (c : Numbers.Formula 0) :
    Provable (Augment T) (Numbers.sentence c) ↔ Provable T (Numbers.sentence c) :=
  s.conserve (Numbers.pure_sentence c)
    fun e h => arithmetic (s.kp h) e (least e (s.kp h)).1 c

theorem value (b : Pairable T) : o (Augment T) = o T :=
  le_antisymm (Increment.relation fun q => (s.codes b q).mp)
    (Increment.relation fun q => (s.codes b q).mpr)

end Stable
end MahloDomains.Kernel

/-!
# The constructibility axiom over each level and over the union

The two admissible members used to lift well-foundedness are automatic
over a limit base and in the presence of even one Mahlo member.
-/
namespace MahloDomains.Kernel
open SetLogic SetLogic.Ordinal Stratification.Hierarchy IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {T : AxSet} {i n : Nat}

theorem basic : Stable KP :=
  ⟨.extAx,fun _ h => h.pure,fun h => (kp_rules _).mp h,
    fun e h => models ((kp_rules _).mp h) e⟩

theorem coverBase : Stable KPl :=
  ⟨.base .extAx,fun _ h => h.pure,fun h => basic.kp (fun _ a => h (.base a)),
    fun e h => limitPreserved (basic.kp (fun _ a => h (.base a))) e h⟩

theorem mahloBase : Stable KPM :=
  ⟨.base .extAx,fun _ h => h.pure,fun h => basic.kp (fun _ a => h (.base a)),
    fun e h => mahloPreserved (basic.kp (fun _ a => h (.base a))) e h⟩

theorem twoInLimit : Pairable KPl := by
  intro D M e h
  have c := ((limit e).mp h).2
  obtain ⟨x⟩ := (coverBase.kp h).nonempty
  obtain ⟨a,_,r⟩ := c x
  obtain ⟨b,l,s⟩ := c a
  exact ⟨b,a,s,r,l⟩

theorem limitOfMahlo (h : Models M KPM) : Models M KPl := by
  letI := (mahloBase.kp h).nonempty
  exact fun _ a => sound h (weaker a)

theorem twoInMahlo : Pairable KPM :=
  fun e h => twoInLimit e (limitOfMahlo h)

theorem twoInStage (i : Nat) : Pairable (stage i) := by
  intro D M e h
  have k := basic.kp (M := M) (fun _ r => h (.base r))
  obtain ⟨w,r⟩ := Origin.exists_omega k e
  obtain ⟨α,g⟩ := (stageCriterion k e r).mp h
  obtain ⟨a,l,v⟩ := Stages.firstMark g
  have f := (Stages.reflectOrdinary k e r l).mp v
  obtain ⟨x⟩ := (basic.kp l.2.2).nonempty
  obtain ⟨b,_,t⟩ := ((limit (ext_domain e l.2.1)).mp (limitOfMahlo f.2)).2 x
  exact ⟨a,b.val,l.2,admissibleUp k e l.2.1 t,b.property⟩

theorem stableStage (i : Nat) : Stable (stage i) := by
  refine ⟨.base .extAx,?_,fun h => basic.kp (fun _ a => h (.base a)),?_⟩
  · intro A f
    cases f with
    | base u => exact u.pure
    | levels => exact pure_demand ..
  intro D M e h
  exact (retained (basic.kp (fun _ a => h (.base a))) e i).mpr h

theorem stableExternal : Stable external :=
  ⟨⟨0,.base .extAx⟩,fun _ ⟨i,h⟩ => (stableStage i).pure h,
    fun h => (stableStage 0).kp (fun _ a => h ⟨0,a⟩),
    fun e h => (retainedAll ((stableStage 0).kp (fun _ a => h ⟨0,a⟩)) e).mpr h⟩

theorem twoInExternal : Pairable external :=
  fun e h => twoInStage 0 e (fun _ a => h ⟨0,a⟩)

theorem asStage (s : Stable T) (h : Models M (add T n)) (hi : n = i+1) : Models M (stage i) := by
  intro C f
  cases f with
  | base u => exact (kp_rules M).mpr (s.kp (fun _ a => h (.base a))) u
  | levels L => exact h (.layers hi L)

theorem Stable.added (s : Stable T) (n : Nat) : Stable (add T n) := by
  refine ⟨.base s.extAx,add.pure (fun _ h => s.pure h) n,
    fun h => s.kp (fun _ a => h (.base a)),?_⟩
  intro D M e h C f
  cases f with
  | base u => exact s.keep e (fun _ a => h (.base a)) u
  | @layers i hi L => exact (stableStage i).keep e (asStage s h hi) (.levels L)

theorem Stable.united (s : Stable T) : Stable (union T) := by
  refine ⟨⟨0,.base s.extAx⟩,fun _ ⟨i,h⟩ => (s.added i).pure h,
    fun h => s.kp (fun _ a => h ⟨0,.base a⟩),?_⟩
  rintro D M e h C ⟨i,f⟩
  exact (s.added i).keep e (fun _ a => h ⟨i,a⟩) f

theorem Stable.atSucc (s : Stable T) (i : Nat) : Pairable (add T (i+1)) :=
  fun e h => twoInStage i e (asStage s h rfl)

theorem Pairable.added (p : Pairable T) (i : Nat) : Pairable (add T i) :=
  fun e h => p e (fun _ a => h (.base a))

theorem Stable.pairUnion (s : Stable T) : Pairable (union T) :=
  fun e h => s.atSucc 0 e (fun _ a => h ⟨1,a⟩)

theorem pointwise (q : PR 2) :
    Provable (Augment external) (PR.WF q) ↔ Provable external (PR.WF q) :=
  stableExternal.codes twoInExternal q

theorem values (i : Nat) :
    o (Augment (stage i)) = o (stage i) ∧
    o (Augment (add KPl i)) = o (add KPl i) ∧
    o (Augment (add KPM i)) = o (add KPM i) ∧
    o (Augment external) = o external :=
  ⟨(stableStage i).value (twoInStage i),
   (coverBase.added i).value (twoInLimit.added i),
   (mahloBase.added i).value (twoInMahlo.added i),
   stableExternal.value twoInExternal⟩

end MahloDomains.Kernel

/-!
# A set recursion with local certificates

The input at i is the union of the outputs at members of i. A local
certificate witnesses the transition from input to output. The operation
need not preserve inclusion, and its certificates need not be unique.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

structure Processor where
  relates : {D : Type} → Model D → D → D → D → D → D → Prop
  bounded : Defines .bounded (n := 5)
    (fun _ N ρ => relates N (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4))

namespace Processor
variable (F : Processor)

def check {a b c d g : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (k : Formula.Index c) (l : Formula.Index d) (s : Formula.Index g) :
    Defines .bounded (n := n) (fun D N ρ =>
      F.relates N (a D N ρ) (b D N ρ) (c D N ρ) (d D N ρ) (g D N ρ)) :=
  at5 (P := fun _ => F.relates) F.bounded i j k l s

def Gives (M : Model D) (p q A B : D) := ∃ W, F.relates M p q A B W

structure Law (M : Model D) (p q : D) : Prop where
  total : ∀ A, ∃ B, F.Gives M p q A B
  unique : ∀ {A B C}, F.Gives M p q A B → F.Gives M p q A C → B = C

def Source (M : Model D) (R U i A : D) :=
  (∀ j, M.mem j i → ∃ B, M.mem B U ∧ row M.mem R j B ∧ sub M.mem B A) ∧
  ∀ z, M.mem z A → ∃ j, M.mem j i ∧ ∃ B, M.mem B U ∧ row M.mem R j B ∧ M.mem z B

def Record (M : Model D) (p q R U : D) :=
  ∀ t, M.mem t R → ∃ i, M.mem i U ∧ ∃ B, M.mem B U ∧ ordered M.mem t i B ∧
    ∃ A, M.mem A U ∧ Source M R U i A ∧ ∃ W, M.mem W U ∧ F.relates M p q A B W

def Ready (M : Model D) (p q i Z : D) :=
  ∃ R, M.mem R Z ∧ ∃ U, M.mem U Z ∧ F.Record M p q R U ∧
    ∃ B, M.mem B U ∧ row M.mem R i B

def Output (M : Model D) (p q i B : D) :=
  ∃ R U, F.Record M p q R U ∧ row M.mem R i B

def Input (M : Model D) (p q i A : D) :=
  ∃ R U, F.Record M p q R U ∧ Source M R U i A

def dSource : Defines .bounded (n := 4)
    (fun _ M ρ => Source M (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Source sub
  repeat' first | apply dRow | formula_step

def onSource {a b c d : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (k : Formula.Index c) (l : Formula.Index d) : Defines .bounded (n := n)
    (fun D N ρ => Source N (a D N ρ) (b D N ρ) (c D N ρ) (d D N ρ)) :=
  at4 (P := fun _ => Source) dSource i j k l

def dRecord : Defines .bounded (n := 4) (fun _ M ρ => F.Record M (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Record
  repeat' first | apply dOrdered | apply onSource | apply F.check | formula_step

def onRecord {a b c d : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (k : Formula.Index c) (l : Formula.Index d) : Defines .bounded (n := n)
    (fun D N ρ => F.Record N (a D N ρ) (b D N ρ) (c D N ρ) (d D N ρ)) :=
  at4 (P := fun _ => F.Record) F.dRecord i j k l

def dReady : Defines .bounded (n := 4)
    (fun _ M ρ => F.Ready M (ρ 2) (ρ 3) (ρ 1) (ρ 0)) := by
  unfold Ready
  repeat' first | apply F.onRecord | apply dRow | formula_step

def dTotal : Defines .unbounded (n := 3) (fun _ M ρ => ∃ Z, F.Ready M (ρ 1) (ρ 2) (ρ 0) Z) := by
  apply Defines.ex
  exact F.dReady.weaken

def dInput : Defines .unbounded (n := 4)
    (fun _ M ρ => F.Input M (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Input
  apply Defines.ex
  apply Defines.ex
  apply Defines.weaken
  repeat' first | apply F.onRecord | apply onSource | formula_step

def dOutput : Defines .unbounded (n := 4)
    (fun _ M ρ => F.Output M (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Output
  apply Defines.ex
  apply Defines.ex
  apply Defines.weaken
  repeat' first | apply F.onRecord | apply dRow | formula_step

def onInput {a b c d : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (k : Formula.Index c) (l : Formula.Index d) : Defines .unbounded (n := n)
    (fun D N ρ => F.Input N (a D N ρ) (b D N ρ) (c D N ρ) (d D N ρ)) :=
  at4 (P := fun _ => F.Input) F.dInput i j k l

def onOutput {a b c d : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (k : Formula.Index c) (l : Formula.Index d) : Defines .unbounded (n := n)
    (fun D N ρ => F.Output N (a D N ρ) (b D N ρ) (c D N ρ) (d D N ρ)) :=
  at4 (P := fun _ => F.Output) F.dOutput i j k l

def dDeterminate : Defines .unbounded (n := 3)
    (fun _ M ρ => ∀ A B, F.Output M (ρ 1) (ρ 2) (ρ 0) A →
      F.Output M (ρ 1) (ρ 2) (ρ 0) B → A = B) := by
  repeat' first | apply F.onOutput | formula_step

end Processor
end MahloDomains.Godel
