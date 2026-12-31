module

public import IIR.Height.Closure
public import IIR.Height.Ordinals
public import IIR.Height.Projection

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000

section
/-! Replace the single reflection formula in the old table, keeping the seven axioms
and Infinity in place. -/
set_option maxHeartbeats 500000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (PureRows fixedPure ratesPure FixedList)
open IIR.Beth IIR.FiniteTarget
open SetLogic (F Pure Matrix)
open StableTest.Rise (rates Current Names)
variable {A H : F 0} {L : List (F 0)} {p : Scene} {k i n : Nat} {B : F k}

abbrev universal := SetLogic.Triple.universal.rule :: rates

theorem requestAt : Names universal base :=
  Names.ordinary.plus _

theorem beginPure (a : Pure A) (h : PureRows L) : PureRows (A :: L) := by
  intro C c
  cases List.mem_cons.mp c with
  | inl p => exact p.symm ▸ a
  | inr p => exact h _ p

theorem ordinaryPure : PureRows OrdinaryList := beginPure (IIR.Thin.pureAx 1) ratesPure

theorem universalPure : PureRows universal :=
  beginPure (SetLogic.Triple.universal.pure_rule) ratesPure

theorem add (h : Present p.graph p.pos A) (s : Current p L) :
    Current p (A :: L) := by
  intro C e
  cases List.mem_cons.mp e with
  | inl g => exact g.symm ▸ s _ (.head _)
  | inr g =>
    rcases List.mem_cons.mp g with rfl|g
    · exact h
    · exact s _ (.tail _ g)

theorem ordinary (g : Current p (H :: L)) : Current p L := by
  intro C e
  rcases List.mem_cons.mp e with rfl|e
  · exact g _ (.head _)
  · exact g _ (.tail _ (.tail _ e))

end Annotated.Layered.StableTest.HeightTransfer

end

section
/-! At an effective level, use the original reflection rule to construct a recursively
Mahlo domain. -/
set_option maxHeartbeats 130000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (PureRows fixedPure ratesPure FixedList)
open IIR.Beth IIR.FiniteTarget
open SetLogic (F Pure Matrix)
open StableTest.Rise (rates Current Names)
variable {A H : F 0} {L : List (F 0)} {p : Scene} {k i n : Nat} {B : F k}
open IIR.RecursiveMahlo (instanceOf test)
open Tower (World)
variable [Book] [Recipes] [WithTrees]

omit [Book]
  [Recipes]
  [WithTrees] in
theorem testedAt {a : SetLogic.Basis} {t : SetLogic.Fragment}
    (u : Current p (Rise.ListOf (test a t))) : Current p (Rise.ListOf t) := by
  apply ordinary (H:=(instanceOf a).val)
  unfold Rise.ListOf IIR.RecursiveMahlo.test at *
  rw [List.map_cons,List.map_map] at u
  exact u

variable [WithComputation] [Charged 0]

omit [WithComputation]
  [Charged 0] in
omit [Book]
  [Recipes]
  [WithTrees] in
theorem converted {a : SetLogic.Basis} (e : a.table = SetLogic.Seven.table)
    (t : Current p (Rise.ListOf (test a SetLogic.Seven.table))) (s : Rise.Reflects p.graph p.pos) :
    Current p (a.rule :: rates) :=
  add (narrow a e s) (testedAt (a:=a) (t:=SetLogic.Seven.table) t)

theorem reflectAt [Charged i] : Port i universal := by
  intro u e k B b ρ h
  subst i
  obtain ⟨d,c,G,z,v,t,f,η,x⟩ := ReflectionStep.enter u b ρ h
  let q := ReflectionStep.point u.site z t
  refine ⟨q,rfl,⟨_,(ReflectionStep.pointLit u.site z t).typed⟩,f,?_,η,x⟩
  exact converted (p:=ReflectionStep.scene q) (a:=SetLogic.Triple.universal) rfl (ReflectionStep.today u.site z t)
    (ReflectionStep.reflects u.site z t)

end Annotated.Layered.StableTest.HeightTransfer

end

section
set_option maxHeartbeats 500000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (PureRows fixedPure ratesPure FixedList)
open IIR.Beth IIR.FiniteTarget
open SetLogic (F Pure Matrix)
open StableTest.Rise (rates Current Names)
variable {A H : F 0} {L : List (F 0)} {p : Scene} {k i n : Nat} {B : F k}

section
/-! A local obligation at an ordinary level passes to the same final level or to an
ordinary world one level up. -/
variable [Book] [Recipes] [WithTrees]
variable {Q : Class} {R : F 1}
open Rise (Road Root)

variable [WithComputation] [Charged 0]

theorem bill [Charged i] [Deep (i+1)] : Roll (Store i) (Store (i+1)) base :=
  reflectAt.lift universalPure requestAt

omit [Book]
  [Recipes]
  [WithTrees]
  [WithComputation]
  [Charged 0] in
theorem ordinaryAt : Names OrdinaryList UniverseLevels.inaccessibleTest :=
  Names.ordinary.plus _

end

section
/-! At the first ordinary level, the mark carried from the preceding level witnesses
the existence of a domain containing the old one. -/
open Rise (Road Root columnList)
variable {Q : Class} {R : F 1}

theorem markedIn {x : p.D} (r : p.read x R) : Present p.graph p.pos (.ex R) :=
  Frame.Truth.pack _ x r

theorem row (i : Nat) : PureRows (columnList i) :=
  beginPure (UniverseLevels.pureMahlo i) ordinaryPure

variable [Book] [Recipes] [WithTrees]

theorem pivot (h : Host (i+1))
    (r : Roll (Root (Anchor (i+1)) (columnList (i+1))) Q (UniverseLevels.column (i+1) 0))
    (b : Matrix B) (t : EndAt Q B (UniverseLevels.column (i+1) 0)) :
    EndAt (Store (i+1)) B (layers i) := by
  intro p q x z ρ f
  obtain ⟨w,j,rfl⟩ := q
  obtain ⟨v,g,a,m,c,e,y⟩ := h w j (marked b (matrix i)) (SetLogic.cons x ρ)
    ((marking (p:=scene w) _).mpr ⟨z,f⟩)
  obtain ⟨l,u⟩ := (marking (p:=ReflectionStep.scene v) _).mp y
  have d : Current (ReflectionStep.scene v) (columnList (i+1)) :=
    add (A:=.ex (layers i)) (markedIn (p:=ReflectionStep.scene v) l) c
  exact m (r.opening b t _ ⟨⟨v,g,a,rfl⟩,d⟩ _ u)

end

section
variable [Book] [Recipes] [WithTrees]
variable {Q : Class} {R : F 1}
open Rise (Road Root)

section
/-! Recover the recursively Mahlo marks along the prefix. Position i uses the
reflection at i once and the two universes at the next position. -/
section
variable [WithComputation] [Charged 0]

theorem unwind (b : Matrix B) (h : UpTo i) (r : Deep (i+1))
    (t : EndAt (Store (i+1)) B (layers i)) : Dismiss B := by
  induction i with
  | zero =>
    letI : Deep (0+1) := r
    exact groundAxis (bill.opening b t)
  | succ i ih =>
    letI : Deep (i+1+1) := r
    letI : Deep (i+1) := (h _ (Nat.le_refl _)).2
    letI : Charged (i+1) := (h _ (Nat.le_refl _)).1
    exact ih (fun j g => h j (Nat.le_succ_of_le g)) (h _ (Nat.le_refl _)).2 (bill.back b (matrix i) t)

end

def Strip (b n : Nat) : Prop :=
  ∀ j ≤ n, Deep (b+j) ∧ Host (b+j)

theorem initialExt (w : ReflectionStep.Point) :
    Present (ReflectionStep.scene w).graph (ReflectionStep.scene w).pos SetLogic.ext := by
  have e : Rise.Extends ReflectionStep.localDiagram w := by
    intro v _ x y z eq g
    apply (ReflectionStep.resize _ (ReflectionStep.relatedRefl z)).mp g
    exact (ReflectionStep.extent v x y).mpr fun {_} a x => ⟨eq.1 a x, eq.2 a x⟩
  change Present ReflectionStep.localDiagram w SetLogic.ext
  exact @Rise.Extends.fulfills _ _ _ e

theorem atFloor (h : Host 0) : Port 0 (Rise.columnList 0) := by
  intro u a k B b e t
  obtain ⟨v,g,r,l,c,q⟩ := h u a b e t
  exact ⟨v,g,r,l,add (initialExt v) c,q⟩

/-- The ordinary suffix starts at index c. If c is positive, the
incoming domain carries the final Mahlo mark of the paid prefix. At
zero we can already discharge the initial test. -/
def PrefixGoal (c : Nat) (B : F k) : Prop :=
  match c with
  | 0 => Dismiss B
  | i+1 => EndAt (Store (i+1)) B (layers i)

theorem descendStrip [BottomRoom] {c : Nat} (b : Matrix B) (q : Strip c n)
    (r : Roll (Root (Anchor (c+n)) (if n = 0 then Rise.columnList c else OrdinaryList))
      Q (if n = 0 then UniverseLevels.column c 0 else UniverseLevels.inaccessibleTest))
    (t : EndAt Q B (UniverseLevels.column c n)) : PrefixGoal c B := by
  induction n generalizing Q with
  | zero =>
    have h : Host c := (q 0 (Nat.le_refl _)).2
    cases c with
    | zero => exact groundAxis (((atFloor h).transfer r).opening b t)
    | succ i => exact pivot h r b t
  | succ n ih =>
    obtain ⟨l,f⟩ := q _ (Nat.le_refl _)
    have a : EndAt (Store (c+n+1)) B (UniverseLevels.column c n) :=
      (Port.transfer (L:=OrdinaryList) f (show Roll _ _ UniverseLevels.inaccessibleTest from r)).back
        b (UniverseLevels.boundedColumn _ _) t
    apply ih (fun j g => q j (Nat.le_succ_of_le g)) _ a
    cases n with
    | zero => exact advanceTo _ (row _) (Names.column _)
    | succ n => exact advanceTo _ ordinaryPure ordinaryAt

theorem descent [Charged 0] (b : Matrix B) (q : Strip (i+1) n)
    (r : Roll (Root (Anchor (i+1+n)) (if n = 0 then Rise.columnList (i+1) else OrdinaryList))
      Q (if n = 0 then UniverseLevels.column (i+1) 0 else UniverseLevels.inaccessibleTest))
    (t : EndAt Q B (UniverseLevels.column (i+1) n)) : EndAt (Store (i+1)) B (layers i) :=
  descendStrip b q r t

end

section
/-! A nonempty C₁ suffix with any externally finite admissible tail extends an
arbitrary prefix. The crossing and interval results use a nonempty prefix of effective
levels. -/
/-- Only the final discharge depends on whether the prefix is empty. -/
theorem stripStage [WithComputation] [BottomRoom] {c : Nat}
    (b : Matrix B) (q : Strip c n) (release : PrefixGoal c B → Dismiss B) :
    Stage B (UniverseLevels.column c n) := by
  intro J m z
  apply release
  apply descendStrip b q _ (Road.verify b (UniverseLevels.boundedColumn _ _) z)
  cases n with
  | zero => exact move _ (row _) (Names.column _) J m
  | succ n => exact move _ ordinaryPure ordinaryAt J m

variable [WithComputation] [Charged 0]

theorem crossing (b : Matrix B) (u : UpTo i) (q : Strip (i+1) n) :
    Stage B (UniverseLevels.column (i+1) n) :=
  stripStage b q (unwind b u (q 0 (Nat.zero_le _)).1)

theorem interval (b : Matrix B) {k₀ : Nat} (u : UpTo i) (t : i < k₀)
    (g : ∀ j, i < j → j ≤ k₀ → Deep j ∧ Host j) :
    Stage B (UniverseLevels.Mixed.base k₀ (i+1)) := by
  unfold UniverseLevels.Mixed.base
  rw [ite_eq_right (show ¬ k₀ < i+1 by omega)]
  apply crossing b u
  intro j e
  exact g _ (by omega) (by omega)

end

end

end Annotated.Layered.StableTest.HeightTransfer

end

end

section
set_option maxRecDepth 2900
set_option maxHeartbeats 540000
namespace Annotated.Layered.StableTest.HeightTransfer
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (Offering Repeatable Startable)
open Stratification.FiniteBounds (joint limited)
open SetLogic (PR Provable)
open MahloDomains.Tails (Theory tower)
variable {q : PR 2} {k b : Nat}
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds UniverseLevels.Mixed
open UniverseLevels (separator)
variable {h j : Nat}

section
/-! When either bound has slack, invoke Host separately at just the external levels
left ordinary in this argument. -/
def Spaces (k b : Nat) :=
  letI := ledger k b
  ∃ r : Recipes, ∃ t : @WithTrees (ledger k b) r,
    ∀ j, b ≤ j → j ≤ k → @Host (ledger k b) r t j

/-- Only positions strictly below b need a payment. -/
theorem settlePrefix [Book] [Recipes] [WithTrees] [WithComputation]
    {n : Nat} {B : F n} (f : Matrix B) (r : Deep b)
    (p : ∀ j < b, Charged j ∧ Deep j) : PrefixGoal b B → Dismiss B := by
  cases b with
  | zero => exact id
  | succ i =>
    letI : Charged 0 := (p 0 (Nat.succ_pos i)).1
    exact unwind f (fun j e => p j (Nat.lt_succ_of_le e)) r

/-- An ordinary suffix can follow any prefix, including the empty one.
The only separate case in the proof is the incoming obligation at b. -/
theorem receiveWith (room : 0 < b ∨ 0 < k) (a : Spaces k b) (l : b ≤ k) :
    Transport k b (base k b) := by
  letI := ledger k b
  letI : BottomRoom := BottomRoom.ledgerRoom room
  obtain ⟨r,t,m⟩ := a
  letI : Recipes := r
  letI : WithTrees := t
  have d (j : Nat) (e : j ≤ k) : Deep j := ⟨Nat.add_le_add_right e 2⟩
  have strip : Strip b (k-b) := by
    intro j p
    exact ⟨d _ (by omega),m _ (by omega) (by omega)⟩
  refine ⟨r,t,?_⟩
  intro n B f
  unfold base
  rw [ite_eq_right (Nat.not_lt_of_ge l)]
  exact stripStage f strip
    (settlePrefix f (d b l) (fun j e => ⟨⟨e⟩,d j (by omega)⟩))

theorem receive (x : 0 < b) (a : Spaces k b) (l : b ≤ k) :
    Transport k b (base k b) :=
  receiveWith (.inl x) a l

theorem sameAtWith (room : 0 < b ∨ 0 < k) (a : Spaces k b) :
    joint (k+2) b q ↔ Provable (theory k b) (PR.WF q) := by
  rcases Nat.lt_or_ge k b with t|t
  · rw [atFull t]
    exact (saturated t q).2.1
  · exact ((receiveWith room a t).landing q).exact room

theorem sameAt (x : 0 < b) (a : Spaces k b) :
    joint (k+2) b q ↔ Provable (theory k b) (PR.WF q) :=
  sameAtWith (.inl x) a

theorem transparent (x : 0 < b) (a : Spaces k b) :
    boundedIIR (k+2) b q ↔ joint (k+2) b q :=
  ⟨fun e => (sameAt x a).mpr (freeBase e),allowExtra⟩

end

section
/-! A derivation history bounds the number of effective levels. For closed provability
one can put them in a prefix without prescribing their distribution beforehand. -/
open Annotated.Layered.Nova.Upper
open scoped Annotated.Layered.Nova.Paid

def EachHost :=
  ∀ [Book] [Recipes] [WithTrees] [WithComputation] [Charged 0]
    (i : Nat) [Deep i], 0 < i → Host i

theorem roomFor (r : EachHost) (j : Nat) (x : 0 < b) : Spaces j b := by
  letI := ledger j b
  letI : Charged 0 := ⟨x⟩
  refine ⟨topRecipes,available,?_⟩
  intro i t u
  letI : Deep i := ⟨Nat.add_le_add_right u 2⟩
  exact @r _ topRecipes available _ _ i _ (Nat.lt_of_lt_of_le x t)

theorem normalize (x : 0 < b) (a : Spaces k b)
    (f : Provable (theory k b) (PR.WF q)) : front (k+2) (marks k b) q := by
  rcases Nat.lt_or_ge k b with t|t
  · rw [atFull t] at f
    have h := (arrives (ready k)).landing q
    rw [← atFull (Nat.lt_succ_self k)] at f
    rw [marks,Nat.min_eq_right (show k+1 ≤ b from t)]
    exact Annotated.Layered.finish (h.real (.inl (Nat.succ_pos k)) f)
  · rw [marks,Nat.min_eq_left (Nat.le_succ_of_le t)]
    exact Annotated.Layered.finish (((receive x a t).landing q).real (.inl x) f)

theorem frontAt (x : 0 < b) (a : Spaces k b) :
    boundedIIR (k+2) b q ↔ front (k+2) (marks k b) q :=
  ⟨fun e => normalize x a (freeBase e),fun e =>
    allowExtra (e.joint.relax (Nat.le_refl _) (Nat.min_le_left b (k+1)))⟩

end

section
/-! For b positive, the remaining Host instances run from b through k. Neither bound
needs a spare level. -/
theorem allFour (x : 0 < b) (a : Spaces k b) (q : PR 2) :
    (front (k+2) (marks k b) q ↔ Provable (theory k b) (PR.WF q)) ∧
    (joint (k+2) b q ↔ Provable (theory k b) (PR.WF q)) ∧
    (boundedIIR (k+2) b q ↔ Provable (theory k b) (PR.WF q)) :=
  ⟨⟨fun p => freeBase ((frontAt x a).mpr p),normalize x a⟩,sameAt x a,
    (transparent x a).trans (sameAt x a)⟩

theorem materialize (x : 0 < b) (a : Spaces k b) :
    measured (front (k+2) (marks k b)) = o (theory k b) ∧
    measured (joint (k+2) b) = o (theory k b) ∧
    measured (boundedIIR (k+2) b) = o (theory k b) := by
  have p := allFour x a
  exact ⟨congrArg measured (funext (fun q => propext (p q).1)),
    congrArg measured (funext (fun q => propext (p q).2.1)),
    congrArg measured (funext (fun q => propext (p q).2.2))⟩

theorem positive (r : EachHost) (x : 0 < b) (k : Nat) (q : PR 2) :
    joint (k+2) b q ↔ Provable (theory k b) (PR.WF q) :=
  sameAt x (roomFor r k x)

end

end Annotated.Layered.StableTest.HeightTransfer

end

set_option maxRecDepth 4500
set_option maxHeartbeats 560000
namespace UniverseLevels.Spectrum
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds
open Annotated.Layered.StableTest.HeightTransfer
open UniverseLevels.Mixed
variable {k b j c n : Nat} {q : PR 2}

section
/-- The reference sequence also determines the exact *unbounded height*
resource count. A proof can only use one finite initial segment. -/
theorem unbounded (b : Nat) (q : PR 2) :
    Provable (External b) (PR.WF q) ↔ ∃ n, Provable (theory (b+n) b) (PR.WF q) := by
  constructor
  · intro p
    obtain ⟨n,g⟩ := UniverseLevels.compact p
    refine ⟨n,?_⟩
    rw [asTail]
    exact below g
  · rintro ⟨n,g⟩
    rw [asTail] at g
    exact includeFinite (high g)

theorem singleHeight (b : Nat) (q : PR 2) :
    budget b q ↔ ∃ n, joint (b+n+2) b q := by
  refine ⟨fun p => ?_,?_⟩
  · obtain ⟨n,r⟩ := Resources.forgetHeight.mp p
    exact ⟨n,r.relax (by omega) (Nat.le_refl _)⟩
  · rintro ⟨n,r⟩
    exact r.project.2

end

section
/-- An initial test for each nonempty allowance. At saturation this
is the boundary between two different numbers of Mahlo domains.
Else it is the boundary between two lengths of ordinary tail. -/
def key (k b : Nat) : PR 2 :=
  if k < b then Scale.mesh 0 (k+1) else UniverseLevels.test b (k-b)

def reaches (k b j c : Nat) :=
  marks k b < marks j c ∨ marks k b = marks j c ∧ k ≤ j

theorem keyTest (k b j c : Nat) :
    Provable (theory j c) (PR.WF (key k b)) ↔ reaches k b j c := by
  unfold key reaches
  split
  · rw [entry]
    unfold marks
    omega
  · rw [testAccepted]
    unfold marks
    omega

theorem climbs (t : reaches k b j c) (p : joint (k+2) b q) (u : 0 < c)
    (s : Spaces j c) : joint (j+2) c q := by
  rcases t with h|⟨h,l⟩
  · exact (sameAt u s).mpr (higher (forward (freeBase (allowExtra p))) h)
  by_cases e : b ≤ c
  · exact p.relax (by omega) e
  unfold marks at h
  have t := (ExactHeight.saturated k b (by omega) q).mp p
  exact ((ExactHeight.saturated k c (by omega) q).mpr t).relax
    (by omega) (Nat.le_refl _)

end

section
theorem linear (k b : Nat) : Line.Strict (key k b).holds := by
  unfold key
  split <;> exact Scale.law _

theorem reflexive (k b : Nat) : reaches k b k b :=
  Or.inr ⟨rfl,Nat.le_refl _⟩

theorem sound (k b : Nat) : WellFounded (key k b).holds := by
  have h := forward ((keyTest k b k b).mpr (reflexive k b))
  obtain ⟨n,t⟩ := UniverseLevels.compact h
  exact trusted (marks k b) n _ ⟨linear k b,t⟩

theorem noEarlier {h : Nat} (p : joint h c (key k b)) :
    2 ≤ h ∧ reaches k b (h-2) c := by
  have l := GeneralIIR.Measure.minimum p.project.1
  refine ⟨l,(keyTest ..).mp (freeBase (allowExtra ?_))⟩
  rwa [Nat.sub_add_cancel l]

end

end UniverseLevels.Spectrum
