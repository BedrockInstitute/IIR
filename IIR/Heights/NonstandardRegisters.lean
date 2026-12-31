module

public import IIR.Heights.Reflection
public import IIR.Heights.UniformDomain
public import IIR.Marked.NonstandardIndices

@[expose] public section

set_option autoImplicit false

/-! One actual register can represent the entire external initial list
in a nonstandard model. The number of rows sought externally is not a
quantifier over the number domain of the model. -/
namespace MahloDomains.MatrixBounds.Range
open SetLogic PR IIR RecursiveMahlo MahloDomains Stratification.Hierarchy
variable {D : Type} {M : Model D} {w d : D} {a b : Nat → D}

theorem witness (e : Extensional M) (g : Window M d) (i : Nat) :
    ∃ U, M.mem U d ∧ Stages.Block M i U := by
  have s : TrueIn (onDomain M d) (Stages.statement i) :=
    Stages.familyEquiv.mpr g.2 ⟨i,.step⟩
  obtain ⟨u,h⟩ := s
  have v := (Stages.dBlock i).spec (onDomain M d) (ext_domain e g.1.1) (one u)
  exact ⟨u.val,u.property,(Seven.Recode.absolute (Stages.dBlock i) e g.1.1 (one u)).mp (v.mp h)⟩

theorem shared (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    (p : Stages.Starting M w a b) (g : Window M d) (n : Nat) :
    M.mem (a n) d ∧ M.mem (b n) d := by
  obtain ⟨_,h,v,_,s,R,_,r,β,j,z,m,q⟩ := witness e g n
  obtain rfl := Origin.omega_unique k e o s
  have idx : Stages.Index M w β z := ⟨q.root.1,R,r,q.root.2.1⟩
  have t := g.1.1
  have c := (Stages.readLine k e o r q.root.2.1).mp q
  rcases (p n).1.compare k e c with l|l
  · exact ⟨t (t h j) l,t (t h m) (((p n).2.1.1.less k e idx).mp l)⟩
  · subst β
    obtain rfl := deterministic k e w _ _ _ (p n).2.1.1.2 idx.2
    exact ⟨t h j,t h m⟩

def Common (M : Model D) (w : D) (a b : Nat → D) (R : D) :=
  Register M w R ∧ ∀ j, Stages.Line M R j (a j) (b j)

theorem common (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    (p : Stages.Starting M w a b) (g : Window M d) :
    ∃ R, Common M w a b R := by
  obtain ⟨z,R,r,q⟩ := Stratification.Hierarchy.stages k e w d
  refine ⟨R,r,fun n => ?_⟩
  obtain ⟨v,_,x,_⟩ := (Seven.Recode.Rows.elim r e q).1 _ (shared k e o p g n).1
  obtain rfl := deterministic k e w _ v (b n) ⟨R,r,x⟩ (p n).2.1.1.2
  exact (Stages.readLine k e o r x).mpr (p n).1.1

end MahloDomains.MatrixBounds.Range

/-! The same witnesses are genuinely available inside the members in
the counterexample. Here "the same" includes both the ordinal indices
and the outputs, and not just isomorphic copies of the same order. -/
namespace MahloDomains.MatrixBounds.Range
open SetLogic PR IIR RecursiveMahlo MahloDomains Stratification.Hierarchy
open Seven.Recode
variable {D : Type} {M : Model D} {w d c : D} {a b : Nat → D}

theorem bookInside (f : Frame M w) (p : Stages.Starting M w a b)
    (g : Window M d) (h : M.mem c d) (l : Window M c) :
    ∃ R, M.mem R d ∧ Common M w a b R := by
  have o := (Origin.natural_iff f.kp f.ext).mp f.nat
  have t := g.1.1
  have k := ((domain_iff f.kp f.ext).mpr g.1).kp f.kp f.ext
  have e := ext_domain f.ext t
  obtain ⟨m,_⟩ := Numeric.holdsDigits f t k
  let ω := (⟨w,m⟩ : {x // M.mem x d})
  let c' := (⟨c,h⟩ : {x // M.mem x d})
  obtain ⟨z,R,r,q⟩ := Stratification.Hierarchy.stages k e ω c'
  have r' : Register M w R.val := (absolute dRegister f.ext t (two ω R)).mp r
  have q' : row M.mem R.val c z.val :=
    (absolute (dRow (.var 0) (.var 1) (.var 2)) f.ext t (cons R (cons c' (one z)))).mp q
  refine ⟨R.val,R.property,r',fun n => ?_⟩
  obtain ⟨v,_,x,_⟩ := (Rows.elim r' f.ext q').1 _ (shared f.kp f.ext o p l n).1
  obtain rfl := deterministic f.kp f.ext w _ v (b n) ⟨R.val,r',x⟩ (p n).2.1.1.2
  exact (Stages.readLine f.kp f.ext o r' x).mpr (p n).1.1

/-- Verify all presentations at the actual ordinal, for each external
target degree i. The common graph does not vary with i or n. -/
def EntryAt (M : Model D) (w : D) (a b : Nat → D) (n : Nat) :=
  (Godel.Layer M w (a n) (b n) ∧ mahlo M (b n)) ∧
  Godel.DS.Recursive M w (a n) ∧ Godel.DS.Strong M w (a n) ∧
  Block.Second M w (a n) ∧ Block.Raised M w (a n) ∧
  ∀ i, OrdinalCode.Point M w i (a n) ∧ ∀ β,
    (M.mem β (a n) ∧ OrdinalCode.Point M w i β) ↔ ∃ j, j < n ∧ a j = β

theorem allVersions (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    (p : Stages.Starting M w a b) (n : Nat) : EntryAt M w a b n := by
  have l := (Godel.lists k e o).mpr p
  have s : Godel.Mahlo M w (a n) := by
    rw [Godel.mahloPredicate k e o]
    exact Stages.firstMark (p n).1.1
  have d := (Godel.DS.recursive k e o).mpr s
  refine ⟨(l n).2,d,(Godel.DS.strong k e o).mpr d,?_,?_,fun i => ?_⟩
  · rwa [Block.second k e o]
  · rwa [Block.raised k e o,Block.second k e o]
  refine ⟨(OrdinalCode.ordinalVersion k e o i).mp s,fun β => ?_⟩
  rw [← OrdinalCode.ordinalVersion k e o i]
  exact l.exact k e o n β

end MahloDomains.MatrixBounds.Range

/-! Countercheck for the external length quantifier. All standard rows
are present in the cuts. The demand for every *internal* digit still
fails, for the original membership relation and for each cut. -/
namespace MahloDomains.MatrixBounds.Range
open SetLogic PR IIR RecursiveMahlo MahloDomains Stratification.Hierarchy
variable {D : Type} {M : Model D} {w d : D} {a b : Nat → D}

theorem externalOf (f : Frame M w) (h : Models M FiniteTarget.bundle) :
    Models M external := by
  letI := f.kp.nonempty
  rintro _ ⟨n,v⟩
  exact sound (fun _ r => h ⟨n,r⟩) (build v)

theorem bundleOf (f : Frame M w) (h : Models M external) :
    Models M FiniteTarget.bundle := by
  letI := f.kp.nonempty
  rintro _ ⟨n,v⟩
  exact sound (fun _ r => h ⟨n,r⟩) (expose v)

/-- A specific full sentence and a fixed graph test are both false. -/
def Fails (M : Model D) (w : D) :=
  ¬ TrueIn M (WF FiniteTarget.mega) ∧ ¬ TrueIn M Heights.sentence ∧
  ∃ (f : Frame M w) (i : Digits M w), FiniteTarget.Ends f i

theorem omission (f : Frame M w) (h : Models M external) (q : PR 2)
    (p : Provable Heights.theory (WF q)) (b : ¬ TrueIn M (WF q)) :
    ¬ TrueIn M Heights.sentence := by
  have v := bundleOf f h
  have l : ¬ TrueIn M Heights.sentence := by
    intro pay
    apply b
    letI := f.kp.nonempty
    refine sound ?_ p
    intro C q
    cases q with
    | base m => exact v ⟨0,.base m⟩
    | step => exact pay
  exact l

theorem missing (f : Frame M w) (h : Models M external)
    (b : ¬ TrueIn M (WF FiniteTarget.mega)) : Fails M w := by
  have l := omission f h FiniteTarget.mega FiniteTarget.paid.2 b
  exact ⟨b,l,f,FiniteTarget.last f (bundleOf f h) l⟩

theorem issue (f : Frame M w) (g : Window M d) (q : PR 2)
    (t : ¬ TrueIn M (WF q)) : ¬ TrueIn (onDomain M d) (WF q) :=
  fun h => t (upward (q := q) f.kp f.ext g.1 h)

theorem innerFails (f : Frame M w) (g : Window M d)
    (t : ¬ TrueIn M (WF FiniteTarget.mega)) :
    ∃ m : M.mem w d, Fails (onDomain M d) ⟨w,m⟩ := by
  obtain ⟨m,f'⟩ := Numeric.holdsDigits f g.1.1 ((domain_iff f.kp f.ext).mpr g.1 |>.kp f.kp f.ext)
  exact ⟨m,missing f' g.2 (issue f g FiniteTarget.mega t)⟩

/-- One transitive cut carries one register R for the common exterior
list. No claim that the exterior list is an internal function. -/
def Audit (M : Model D) (w : D) (a b : Nat → D) (d : D) (n : Nat) :=
  Window M d ∧ (∃ m : M.mem w d, Fails (onDomain M d) ⟨w,m⟩) ∧
  (∀ j, M.mem (a j) d ∧ M.mem (b j) d) ∧
  (∃ R, M.mem R d ∧ Common M w a b R) ∧
  ∀ j, Climb M d j ↔ j ≤ n

theorem separate :
    ∃ (D : Type) (M : Model D) (w : D) (a b d : Nat → D),
      Models M external ∧ Fails M w ∧
      Stages.Starting M w a b ∧ (∀ j, EntryAt M w a b j) ∧
      ∀ n, M.mem (d (n+1)) (d n) ∧ Audit M w a b (d n) n := by
  obtain ⟨D,M,w,f,u,t,i,last⟩ := FiniteTarget.modelWithFailure
  have v := externalOf f u
  have o := (Origin.natural_iff f.kp f.ext).mp f.nat
  obtain ⟨a,b,p⟩ := (Stages.firstList f.kp f.ext o).mp v
  have live := (last.1 i).mpr ((f.follows i).1)
  obtain ⟨_,z,_,S,_,c,r⟩ := live
  obtain ⟨d,q,_,l,k⟩ := descent f last.2 c r
  have h := height f q (l.symm ▸ last) (fun n => (k n).2.2.1) d
    (fun n => rowSlot (i := q n) f c (k n).2.2.2) (fun n => (k n).1.2)
  refine ⟨D,M,w,a,b,d,v,missing f v t,p,allVersions f.kp f.ext o p,fun n => ?_⟩
  obtain ⟨g,m⟩ := (k n).1
  exact ⟨m,g,innerFails f g t,shared f.kp f.ext o p g,bookInside f p g m (k (n+1)).1.1,h n⟩

end MahloDomains.MatrixBounds.Range
