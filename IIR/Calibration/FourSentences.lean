module

public import IIR.Calibration.Foundation

@[expose] public section

set_option autoImplicit false

/-!
# Three sentences in the outer model

Regularity is one instance of set induction for the complement of
an arbitrary set.  The cover sentence puts two objects together in
a transitive member carrying the seven tests and an infinite member.
-/
namespace MahloDomains.Three
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {x d : D} {n : Nat} {C : F 0}

def regular : F 0 := close (found (n := 1) (.nmem 0 1))
def together : F 0 :=
  .all (.all (.ex (.and (.mem 1 0) (.and (.mem 2 0) (inside 0 Seven.table)))))

inductive Theory : AxSet where
  | extensional : Theory ext
  | foundation : Theory regular
  | joint : Theory together

theorem pure (h : Theory C) : SetLogic.Pure C := by
  cases h with
  | extensional => exact KP.pure .extAx
  | foundation => exact KP.pure (.ind (n := 1) (.nmem 0 1) .negative)
  | joint => exact .each (.each (.some (.both .pos (.both .pos (matrix_inside ..).pure))))

theorem read : TrueIn M together ↔
    ∀ x y, ∃ d, M.mem y d ∧ M.mem x d ∧ Interior M d Seven.table := by
  simp only [together,TrueIn,Sat,sat_inside]
  rfl

theorem regularity : TrueIn M regular ↔
    ∀ a, (∃ x, M.mem x a) → ∃ x, M.mem x a ∧ ∀ y, M.mem y x → ¬M.mem y a := by
  rw [regular,true_ind]
  constructor
  · intro k a h
    obtain ⟨x,hx⟩ := h
    apply Classical.byContradiction
    intro fail
    exact k (one a) (fun u g m => fail ⟨u,m,g⟩) x hx
  · intro f ρ q x hx
    obtain ⟨y,hy,min⟩ := f (ρ 0) ⟨x,hx⟩
    exact q y min hy

theorem cover (k : Models M Theory) (x y : D) :
    ∃ h, Interior M h Seven.table ∧ M.mem x h ∧ M.mem y h := by
  obtain ⟨h,yh,xh,i⟩ := read.mp (k .joint) x y
  exact ⟨h,i,xh,yh⟩

theorem gather (k : Models M Theory) (x : D) (ρ : Fin n → D) :
    ∃ h, Interior M h Seven.table ∧ M.mem x h ∧ Members M h ρ := by
  induction n with
  | zero =>
    obtain ⟨d,i,m,_⟩ := cover k x x
    exact ⟨d,i,m,fun j => Fin.elim0 j⟩
  | succ _ ih =>
    obtain ⟨v,i,m,h⟩ := ih (ρ ∘ Fin.succ)
    obtain ⟨d,j,r,s⟩ := cover k v (ρ 0)
    refine ⟨d,j,j.trans r m,?_⟩
    intro a
    cases a using Fin.cases with
    | zero => exact s
    | succ a => exact j.trans r (h a)

/-- Only regularity and transitivity are needed to find an empty member. -/
theorem rules (k : Models M Theory) (g : Interior M d Seven.table) :
    Seven.LocalRules (onDomain M d) := by
  obtain ⟨x,r,s⟩ := regularity.mp (k .foundation) d g.inhabited
  exact (Seven.domain_valid g).local_rules
    (Seven.domain_subst ((true_ext M).mp (k .extensional)) g.trans)
    ⟨⟨x,r⟩,fun y u => s y.val u y.property⟩ (Seven.domain_inf g)

theorem separate (k : Models M Theory) (e : Extensional M)
    {A : F (n+1)} (a : Matrix A) (ρ : Fin n → D) :
    CanSeparate M (fun x => Sat M (cons x ρ) A) := by
  intro x
  obtain ⟨h,g,i,m⟩ := gather k x ρ
  obtain ⟨b,hb⟩ := (rules k g).can_separate (ext_domain e g.trans) a (Slice.down m) ⟨x,i⟩
  have eq (y : D) (l : M.mem y h) :
      M.mem y b.val ↔ M.mem y x ∧ Sat M (cons y ρ) A := by
    have c := hb ⟨y,l⟩
    dsimp only at c
    rw [sat_domain,Horn.cons_map] at c
    exact c.trans (and_congr_right' (a.absolute g.trans (m.extend l)))
  refine ⟨b,fun y => ?_⟩
  exact ⟨fun l => (eq y (g.trans b.property l)).mp l,
    fun l => (eq y (g.trans i l.1)).mpr l⟩

theorem inductionRule (k : Models M Theory) (e : Extensional M)
    {A : F (n+1)} (a : Matrix A) (ρ : Fin n → D) :
    SetInd M (fun x => Sat M (cons x ρ) A) := by
  intro step x
  apply Classical.byContradiction
  intro bad
  obtain ⟨h,g,i,_⟩ := cover k x x
  obtain ⟨b,m⟩ := separate k e a.dual ρ h
  have range (y : D) : M.mem y b ↔ M.mem y h ∧ ¬ Sat M (cons y ρ) A := by
    exact (m y).trans (and_congr_right' (sat_neg ..))
  obtain ⟨y,hy,w⟩ := regularity.mp (k .foundation) b ⟨x,(range x).mpr ⟨i,bad⟩⟩
  obtain ⟨l,f⟩ := (range y).mp hy
  refine f (step y fun z hz => Classical.byContradiction ?_)
  exact fun j => w z hz ((range z).mpr ⟨g.trans l hz,j⟩)

/-- Thus all weak-floor derivations apply, even in models with repeated
representatives. -/
theorem floorProof (c : Floor.Theory C) : Provable Theory C := by
  apply complete_extensional .extensional (fun _ => pure) (Floor.valid c)
  intro D M e k
  cases c with
  | extensional => exact k .extensional
  | induction A a => exact (true_ind ..).mpr (inductionRule k e a)

theorem floor (k : Models M Theory) [Nonempty D] : Models M Floor.Theory :=
  fun _ a => sound k (floorProof a)

end MahloDomains.Three

/-!
# Recording a failed test by a single parameter

A failure of a bounded matrix or of an existential block over a bounded
matrix persists into every transitive member containing the parameters.
A failed universal step adds one parameter.  No set of all failures is used.
-/
namespace MahloDomains.Three
open SetLogic PR.Arith IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {ρ : Fin n → D} {A : F n}

/-- The upward fragment allows existential and bounded blocks, and
unions and intersections of already upward formulas. -/
inductive Up : {n : Nat} → F n → Prop where
  | mat {n : Nat} {A : F n} : Matrix A → Up A
  | both {n : Nat} {A B : F n} : Up A → Up B → Up (.and A B)
  | either {n : Nat} {A B : F n} : Up A → Up B → Up (.or A B)
  | some {n : Nat} {A : F (n+1)} : Up A → Up (.ex A)
  | every {n : Nat} {i : Fin n} {A : F (n+1)} : Up A → Up (ball i A)

theorem Up.lift {d : D} (p : Up A) (t : Transitive M d)
    (m : Members M d ρ) (a : Scoped M d ρ A) : Sat M ρ A := by
  induction p with
  | mat b => exact (b.absolute t m).mp a
  | both _ _ ih jh => exact ⟨ih m a.1,jh m a.2⟩
  | either _ _ ih jh => exact Or.imp (ih m) (jh m) a
  | some _ ih =>
    obtain ⟨y,hy,f⟩ := a
    exact ⟨y,ih (m.extend hy) f⟩
  | @every n i A _ ih =>
    rw [scoped_ball] at a
    rw [sat_ball]
    intro y hy
    have h := t (m i) hy
    exact ih (m.extend h) (a y h hy)

/-- A universal block can be placed in front of an upward formula.
Finite positive combinations are also allowed. -/
inductive Test : {n : Nat} → F n → Prop where
  | up {n : Nat} {A : F n} : Up A → Test A
  | both {n : Nat} {A B : F n} : Test A → Test B → Test (.and A B)
  | either {n : Nat} {A B : F n} : Test A → Test B → Test (.or A B)
  | each {n : Nat} {A : F (n+1)} : Test A → Test (.all A)

theorem Test.closed (l : Test A) : Test (close A) := by
  induction n with
  | zero => exact l
  | succ n ih => exact ih (.each l)

theorem Test.graph (q : PR 2) : Test (PR.WF q) :=
  .closed (.either (.up (.mat (PR.matrix_good q).dual)) (.each (.up (.mat mTI))))

theorem Test.search (q : PR 2) : Test (PR.«Π₂» q) :=
  .closed (.up (.mat (.either (PR.matrix_good q).dual (.every (.some mHolds)))))

theorem Test.fail (g : Test A) [Nonempty D] (k : Models M Theory) (a : ¬ Sat M ρ A) :
    ∃ z, ∀ d, Transitive M d → M.mem z d → Members M d ρ → ¬Scoped M d ρ A := by
  induction g with
  | up b =>
    obtain ⟨x⟩ := ‹Nonempty D›
    exact ⟨x,fun _ t _ m h => a (b.lift t m h)⟩
  | @both n A B _ _ ih jh =>
    by_cases s : Sat M ρ A
    · obtain ⟨z,p⟩ := jh (fun h => a ⟨s,h⟩)
      exact ⟨z,fun d t b m h => p d t b m h.2⟩
    obtain ⟨z,p⟩ := ih s
    exact ⟨z,fun d t b m h => p d t b m h.1⟩
  | either _ _ ih jh =>
    obtain ⟨x,p⟩ := ih (fun h => a (.inl h))
    obtain ⟨y,q⟩ := jh (fun h => a (.inr h))
    obtain ⟨z,_,s,u⟩ := cover k x y
    exact ⟨z,fun d t b m h => Or.elim h (p d t (t b s) m) (q d t (t b u) m)⟩
  | each _ ih =>
    rw [Sat,Classical.not_forall] at a
    obtain ⟨x,r⟩ := a
    obtain ⟨y,p⟩ := ih r
    obtain ⟨z,_,s,u⟩ := cover k x y
    exact ⟨z,fun d t b m h => p d t (t b u) (m.extend (t b s)) (h x (t b s))⟩

theorem Test.lift {C : F 0} [Nonempty D] (p : Test C) (k : Models M Theory)
    (u : ∀ z, ∃ h, admissible M h ∧ M.mem z h ∧ TrueIn (onDomain M h) C) :
    TrueIn M C := by
  apply Classical.byContradiction
  intro f
  obtain ⟨z,g⟩ := p.fail k f
  obtain ⟨h,i,m,r⟩ := u z
  exact g h i.1 m (fun i => Fin.elim0 i) ((true_domain M h C).mp r)

end MahloDomains.Three

/-!
# A four-sentence theory at each external height

The first three sentences are independent of the height.  The fourth is one
existential demand for a chain with the eight fixed entries at every node.
Every counterexample to a test and the entire chain meet in a common member.
-/
namespace MahloDomains.Three
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {i : Nat} {C : F 0} {B : AxSet}

inductive Four (i : Nat) : AxSet where
  | base {c : F 0} : Theory c → Four i c
  | demand : Four i (IIR.RecursiveMahlo.demand i Fstar)

def all : AxSet := fun c => ∃ i, Four i c

theorem clauses (i : Nat) : Four i C ↔ C ∈ [ext,regular,together,demand i Fstar] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro c
    cases c with
    | base x => cases x <;> simp
    | demand => simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact .base .extensional
    · exact .base .foundation
    · exact .base .joint
    · exact .demand

theorem matrix (L : Part) (i : Nat) : Matrix (many L i) := by
  induction i with
  | zero => exact bounded _ _
  | succ _ ih => exact .both (bounded _ _) (.some (ih.rename _))

theorem internal {h d : D} (t : Transitive M h) (m : M.mem d h) (L : Part)
    (g : Sat M (one d) (many L i)) : TrueIn (onDomain M h) (demand i L) := by
  refine ⟨⟨d,m⟩,?_⟩
  change Sat (onDomain M h) (one ⟨d,m⟩) (many L i)
  rw [sat_domain]
  have f : Subtype.val ∘ one (⟨d,m⟩ : {z // M.mem z h}) = one d := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  rw [f]
  exact ((matrix L i).absolute t (fun j => by
    cases j using Fin.cases with
    | zero => exact m
    | succ j => exact Fin.elim0 j)).mpr g

theorem master (t : Models M (Four i)) (z : D) :
    ∃ h, admissible M h ∧ M.mem z h ∧ Models (onDomain M h) (stage i) := by
  have k : Models M Theory := fun _ b => t (.base b)
  letI : Nonempty D := ⟨z⟩
  obtain ⟨d,g⟩ := (read_demand ..).mp (t .demand)
  obtain ⟨h,a,m,r⟩ := cover k d z
  have e := (Floor.admits (floor k)).mp a
  have q := internal a.trans m Fstar ((read_many ..).mpr g)
  exact ⟨h,e,r,(exactStage i).mpr ⟨e.2,(exactHeight e.2 i).mp q⟩⟩

theorem down (a : Test C) (p : Provable (stage i) C) : Provable (Four i) C := by
  apply complete
  intro N t
  apply a.lift (M := N) (fun _ b => t (.base b))
  intro z
  obtain ⟨h,e,m,r⟩ := master t z
  letI := ((kp_rules _).mp e.2).nonempty
  exact ⟨h,e,m,sound r p⟩

theorem stageOne (p : Provable (stage i) C) (a : Test C)
    (inc : ∀ {c : F 0}, Theory c → Provable B c) :
    Provable (add B (i+1)) C := by
  apply (down a p).replace
  intro c k
  cases k with
  | base w => exact (inc w).replace fun _ v => ax_theorem (.base v)
  | demand => exact ax_theorem (.layers rfl _)

theorem wf {q : PR 2} (p : Provable (stage i) (PR.WF q)) :
    Provable (Four i) (PR.WF q) := down (.graph q) p

theorem search {q : PR 2} (p : Provable (stage i) (PR.«Π₂» q)) :
    Provable (Four i) (PR.«Π₂» q) := down (.search q) p

end MahloDomains.Three

/-!
# Removing full KP as a lower bound on the mother

The four-sentence systems give the same external union on both WF and
the PR search sentences. More generally the mother theory only needs
to prove Ext, Regularity and the common-cover sentence; for the upward
translation its axioms must be consequences of KPM.
-/
namespace MahloDomains.Three
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n i : Nat} {C : F 0}
  {B : AxSet} {Γ : Seq n}

theorem finitePart :
    SetLogic.Deriv (Four i) Γ ↔ SetLogic.Deriv (add Theory (i+1)) Γ := by
  constructor
  · intro p
    apply p.replace
    intro c r
    cases r with
    | base a => exact ax_theorem (.base a)
    | demand => exact ax_theorem (.layers rfl _)
  intro p
  apply p.replace
  intro c r
  cases r with
  | base a => exact ax_theorem (.base a)
  | @layers j e L =>
    have l := Nat.succ.inj e
    subst j
    apply complete
    intro N m
    obtain ⟨d,g⟩ := (read_demand ..).mp (m .demand)
    have k : Models N Theory := fun _ a => m (.base a)
    exact (read_demand ..).mpr ⟨d,chain.map (fun _ r => ((Floor.atModel (floor k)).mp r).supports) g⟩

theorem limitPart :
    SetLogic.Deriv all Γ ↔ SetLogic.Deriv (union Theory) Γ := by
  constructor
  · intro p
    apply p.replace
    rintro c ⟨i,r⟩
    exact (finitePart.mp (ax_theorem r)).replace
      fun _ h => ax_theorem (show union Theory _ from ⟨i+1,h⟩)
  intro p
  apply p.replace
  rintro c ⟨i,r⟩
  cases i with
  | zero =>
    exact (atZero.mp (ax_theorem r)).replace
      fun _ h => ax_theorem (show all _ from ⟨0,.base h⟩)
  | succ i =>
    exact (finitePart.mpr (ax_theorem r)).replace
      fun _ h => ax_theorem (show all _ from ⟨i,h⟩)

theorem intoKPl : leProof Theory KPl := by
  intro c a
  cases a with
  | extensional => exact ax_theorem (.base .extAx)
  | foundation => exact ax_theorem (.base (.ind (n := 1) (.nmem 0 1) .negative))
  | joint =>
    apply complete
    intro N k
    apply read.mpr
    intro x y
    obtain ⟨z,u,v⟩ := (true_pair N).mp (k (.base .pairAx)) x y
    obtain ⟨d,m,t⟩ := (coverage ..).mp (k (.limit Seven.table)) z
    exact ⟨d,t.trans m v,t.trans m u,t⟩

theorem intoKPM : leProof Theory KPM :=
  fun a => (intoKPl a).replace fun _ b => weaker b

theorem lower (inc : leProof Theory B) (a : Test C) (p : Provable external C) :
    Provable (union B) C := by
  obtain ⟨i,r⟩ := (finite _).mp p
  exact (stageOne r a inc).replace
    fun _ h => ax_theorem (show union B _ from ⟨i+1,h⟩)

theorem codes (lo : leProof Theory B) (hi : leProof B KPM) (q : PR 2) :
    Provable (union B) (PR.WF q) ↔ Provable external (PR.WF q) :=
  ⟨fun p => (all_codes rise (fun r => ax_theorem r) q).mp (addProof hi p),
    lower lo (.graph q)⟩

theorem searches (lo : leProof Theory B) (hi : leProof B KPM) (q : PR 2) :
    Provable (union B) (PR.«Π₂» q) ↔ Provable external (PR.«Π₂» q) :=
  ⟨fun p => (same_search rise (fun r => ax_theorem r) q).mp (addProof hi p),
    lower lo (.search q)⟩

theorem ordinal (lo : leProof Theory B) (hi : leProof B KPM) :
    o (union B) = o external :=
  le_antisymm (Increment.relation fun q => (codes lo hi q).mp)
    (Increment.relation fun q => (codes lo hi q).mpr)

theorem fixedCodes (q : PR 2) : Provable all (PR.WF q) ↔ Provable external (PR.WF q) :=
  limitPart.trans (codes (fun c => ax_theorem c) intoKPM q)

theorem fixedSearch (q : PR 2) :
    Provable all (PR.«Π₂» q) ↔ Provable external (PR.«Π₂» q) :=
  limitPart.trans (searches (fun c => ax_theorem c) intoKPM q)

theorem fixedValue : o all = o external :=
  le_antisymm (Increment.relation fun q => (fixedCodes q).mp)
    (Increment.relation fun q => (fixedCodes q).mpr)

theorem sameFloor (q : PR 2) : Provable external (PR.WF q) ↔
    ∃ i : Nat, Provable (Four i) (PR.WF q) := by
  constructor
  · intro p
    obtain ⟨i,r⟩ := (finite _).mp p
    exact ⟨i,wf r⟩
  · rintro ⟨i,p⟩
    exact (fixedCodes q).mp (p.replace fun _ h => ax_theorem (show all _ from ⟨i,h⟩))

end MahloDomains.Three
