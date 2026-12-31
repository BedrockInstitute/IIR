module

public import IIR.Calibration.Arithmetic

@[expose] public section

set_option autoImplicit false

/-!
# Finite towers without a Mahlo seed

The empty number of Mahlo members is a separate case.  At each node we
only require the seven fixed KP entries. No axiom about higher reflection
occurs in this family.
-/
namespace MahloDomains.Bare
open SetLogic IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {d : D} {i j n : Nat} {Γ : Seq n} {C : F 0}

def table : Part := Seven.table.map fromKP
def row (n : Nat) := Increment.theory (demand n table)
def family : AxSet := fun c => ∃ n, row n c

theorem pure (a : family C) : SetLogic.Pure C := by
  obtain ⟨j,x⟩ := a
  exact Increment.pure (pure_demand j table) x

theorem bare (b : supports M d table) : Interior M d Seven.table :=
  ⟨b.1.1,b.1.2.1,fun x m => (true_domain ..).mp (b.2 (fromKP x) (List.mem_map_of_mem m))⟩

theorem ready (b : admissible M d) : supports M d table := by
  refine ⟨b.interior [],?_⟩
  intro a p
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
  exact b.2 x.property

theorem meaning : Models M family ↔ Models M KP ∧
    ∀ n, ∃ d, chain M (admissible M) n d := by
  constructor
  · intro m
    have k : Models M KP := fun _ b => m ⟨0,.base b⟩
    refine ⟨k,fun n => ?_⟩
    obtain ⟨x,g⟩ := (read_demand ..).mp (m ⟨n,.step⟩)
    exact ⟨x,chain.map (fun _ r => (admits k).mp (bare r)) g⟩
  · rintro ⟨k,v⟩ _ ⟨n,r⟩
    cases r with
    | base b => exact k b
    | step =>
      obtain ⟨d,g⟩ := v n
      exact (read_demand ..).mpr ⟨d,chain.map (fun _ s => ready s) g⟩

theorem shorten {A : D → Prop} (s : chain M A j d) (l : i ≤ j) :
    ∃ b, chain M A i b := by
  induction j generalizing d with
  | zero => exact ⟨d,(Nat.eq_zero_of_le_zero l).symm ▸ s⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le l with rfl | lt
    · exact ⟨d,s⟩
    · obtain ⟨_,b,_,v⟩ := s
      exact ih v (Nat.le_of_lt_succ lt)

theorem advance (l : i ≤ j) (p : SetLogic.Deriv (row i) Γ) : SetLogic.Deriv (row j) Γ := by
  apply p.replace
  intro _ b
  cases b with
  | base a => exact ax_theorem (.base a)
  | step =>
    apply complete
    intro T g
    obtain ⟨d,k⟩ := (read_demand ..).mp (g .step)
    exact (read_demand ..).mpr (shorten k l)

/-- The finite support argument follows Capped.bound, now with one
distinguished axiom per row. -/
theorem finite (p : SetLogic.Deriv family Γ) : ∃ n, SetLogic.Deriv (row n) Γ := by
  induction p with
  | init A => exact ⟨0,.init A⟩
  | ax r =>
    obtain ⟨j,a⟩ := r
    exact ⟨j,.ax a⟩
  | sub e _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.sub e a⟩
  | cut A _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.cut A (advance (Nat.le_max_left ..) a) (advance (Nat.le_max_right ..) b)⟩
  | and _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.and (advance (Nat.le_max_left ..) a) (advance (Nat.le_max_right ..) b)⟩
  | or _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.or a⟩
  | all _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.all a⟩
  | ex A x _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.ex A x a⟩
  | fresh _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.fresh a⟩

theorem extend (k : Models M Three.Theory) (n : Nat) (z : D) :
    ∃ d, chain M (admissible M) n d := by
  letI : Nonempty D := ⟨z⟩
  induction n with
  | zero =>
    obtain ⟨d,g,_,_⟩ := Three.cover k z z
    exact ⟨d,(Floor.admits (Three.floor k)).mp g⟩
  | succ n ih =>
    obtain ⟨x,v⟩ := ih
    obtain ⟨d,g,m,_⟩ := Three.cover k x x
    exact ⟨d,(Floor.admits (Three.floor k)).mp g,x,m,v⟩

theorem host (k : Models M Three.Theory) (n : Nat) (z : D) :
    ∃ h, admissible M h ∧ M.mem z h ∧ Models (onDomain M h) (row n) := by
  letI : Nonempty D := ⟨z⟩
  obtain ⟨d,s⟩ := extend k n z
  obtain ⟨h,g,v,t⟩ := Three.cover k d z
  have a := (Floor.admits (Three.floor k)).mp g
  refine ⟨h,a,t,?_⟩
  intro c b
  cases b with
  | base r => exact a.2 r
  | step =>
    exact Three.internal g.trans v table ((read_many ..).mpr (chain.map (fun _ r => ready r) s))

theorem lower (a : Three.Test C) (p : Provable family C) :
    Provable Three.Theory C := by
  obtain ⟨n,r⟩ := finite p
  apply complete
  intro N t
  apply a.lift t
  intro z
  obtain ⟨h,e,v,l⟩ := host t n z
  letI := ((kp_rules _).mp e.2).nonempty
  exact ⟨h,e,v,sound l r⟩

end MahloDomains.Bare

/-!
# Two admissible members and ascent of well-foundedness

One member interprets the premise. Its admissible member provides the
second copy of the relation required by the rank construction. This
same pair exists inside the external cut of a model of all finite rows.
-/
namespace MahloDomains.Bare
open SetLogic IIR IIR.RecursiveMahlo Stratification.Hierarchy
open PR Numeric
variable {D : Type} {M : Model D} {d a w x : D} {j n : Nat}

theorem pairUp (k : KPRules M) (e : Extensional M)
    (i : admissible M d) (j : admissible M a) (g : M.mem a d)
    {q : PR 2} (b : TrueIn (onDomain M d) (WF q)) : TrueIn M (WF q) := by
  apply (wf_arithmetic k e q).mpr
  intro w f
  obtain ⟨m,u⟩ := holdsDigits f i.1 ((kp_rules _).mp i.2)
  obtain ⟨l,v⟩ := holdsDigits f j.1 ((kp_rules _).mp j.2)
  exact FiniteTarget.ascend f i.1 m u g j.1 l v (Access.real f q)
    (Access.inside f i.1 m q u) (Access.inside f j.1 l q v)
    (transfer_set f i.1 u q b)

theorem searchUp (k : KPRules M) (e : Extensional M) (i : admissible M d)
    {q : PR 2} (b : TrueIn (onDomain M d) («Π₂» q)) : TrueIn M («Π₂» q) := by
  apply (search_arithmetic k e _).mpr
  intro w f x
  have inner := (kp_rules _).mp i.2
  obtain ⟨h,u⟩ := holdsDigits f i.1 inner
  obtain ⟨y,r⟩ := (search_arithmetic inner u.ext q).mp b _ u (down i.1 h x)
  exact ⟨forget y,(rel_down f u i.1 _ _ _).mp r⟩

theorem via {C : F 0} {X : D → Prop} (u : Section.Universal C)
    (t : Section.closed M X) (v : X d) (r : admissible M d)
    (s : TrueIn (Section.model M X) C) : TrueIn (onDomain M d) C := by
  apply (true_domain M d C).mpr
  have move := Section.descend u t v r.1 Fin.elim0 (fun i => Fin.elim0 i) s
  have eq : Subtype.val ∘ (Fin.elim0 : Fin 0 → Subtype X) = (Fin.elim0 : Fin 0 → D) :=
    funext fun i => Fin.elim0 i
  rw [eq] at move
  exact move

theorem trace (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    (p : chain M (admissible M) n d) (q : Stage M w d x) (m : Section.high M j x) :
    ∃ a, Section.high M (n+j) a := by
  induction n generalizing d x j with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨x,m⟩
  | succ n ih =>
    obtain ⟨_,b,r,p⟩ := p
    obtain ⟨a,f,z⟩ := image k e o (Section.head p)
    rw [Nat.succ_add,←Nat.add_succ]
    exact ih p f.stage (j := j+1) ⟨z,x,(q.below k e f.stage r).2.1,m⟩

theorem rich (k : KPRules M) (e : Extensional M)
    (g : ∀ n, ∃ d, chain M (admissible M) n d) :
    ∃ a d, admissible M a ∧ admissible M d ∧ M.mem a d ∧ Section.segment M d := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  have r : ∀ n, ∃ y, Section.high M n y ∧ Sat M (cons y Fin.elim0) (many table 0) := by
    intro n
    obtain ⟨h,p⟩ := g n
    obtain ⟨x,q,m⟩ := image k e o (Section.head p)
    obtain ⟨a,l⟩ := trace k e o p q.stage (j := 0) m
    exact ⟨a,l,(read_many ..).mpr (ready ((Section.marked l).admissibleProof k e))⟩
  obtain ⟨a,b,_⟩ := Section.first k e (Three.matrix table 0) Fin.elim0 r
  obtain ⟨d,s,l⟩ := Section.next k e b
  exact ⟨a,d,(Section.marked (b 0)).admissibleProof k e,
    (Section.marked (s 0)).admissibleProof k e,l,Section.enters k e s⟩

end MahloDomains.Bare

/-!
# Calibration with no recursively Mahlo member

The same three sentences now recover the union of pure KP with finite
towers of admissibles. The union quantifies over external natural numbers.
Ascent of well-foundedness uses a pair of admissibles in the cut.
-/
namespace MahloDomains.Bare
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {C : F 0}

theorem upper (p : Provable Three.Theory C) (s : Pure C)
    (g : ∀ {D : Type} {M : Model D} {a d : D}, KPRules M → Extensional M →
      Models (Section.model M (Section.segment M)) Three.Theory →
      admissible M a → admissible M d → M.mem a d → Section.segment M d →
      TrueIn (Section.model M (Section.segment M)) C → TrueIn M C) :
    Provable family C := by
  apply complete_extensional ⟨0,.base .extAx⟩ (fun _ h => pure h) s
  intro D M e m
  obtain ⟨k,v⟩ := meaning.mp m
  have kp := (kp_rules _).mp k
  obtain ⟨a,d,i,j,b,h⟩ := rich kp e v
  letI : Nonempty {x // Section.segment M x} := ⟨⟨d,h⟩⟩
  have t := Section.three k Section.down (Section.joins kp e)
  exact g kp e t i j b h (sound t p)

theorem codes (q : PR 2) :
    Provable Three.Theory (PR.WF q) ↔ Provable family (PR.WF q) := by
  refine ⟨fun p => upper p (PR.pure_wf q) ?_,lower (.graph q)⟩
  intro D M a d k e _ i j b h s
  exact pairUp k e j i b (via (Section.graph q) Section.down h j s)

theorem searches (q : PR 2) :
    Provable Three.Theory (PR.«Π₂» q) ↔ Provable family (PR.«Π₂» q) := by
  refine ⟨fun p => upper p (PR.pure_search q) ?_,lower (.search q)⟩
  intro D M a d k e _ _ j _ h s
  exact searchUp k e j (via (Section.search q) Section.down h j s)

theorem value : o Three.Theory = o family :=
  le_antisymm (Increment.relation fun q => (codes q).mp)
    (Increment.relation fun q => (codes q).mpr)

theorem weakCodes (q : PR 2) :
    Provable (Limits.Base false) (PR.WF q) ↔ Provable family (PR.WF q) :=
  (Limits.finiteProof _).trans (codes q)

theorem weakValue : o (Limits.Base false) = o family :=
  le_antisymm (Increment.relation fun q => (weakCodes q).mp)
    (Increment.relation fun q => (weakCodes q).mpr)

theorem arithmetic (c : Numbers.Formula 0) :
    Provable Three.Theory (Numbers.sentence c) ↔ Provable family (Numbers.sentence c) := by
  constructor
  · intro p
    apply upper p (Numbers.pure_sentence c)
    intro D M a d k e t _ j _ h s
    exact Arithmetic.toAmbient Section.down k e t j h c s
  intro p
  obtain ⟨n,v⟩ := finite p
  apply complete_extensional .extensional (fun _ h => Three.pure h) (Numbers.pure_sentence c)
  intro D M e m
  exact Arithmetic.toWeak m e c fun z => by
    obtain ⟨h,a,r,s⟩ := host m n z
    letI := ((kp_rules _).mp a.2).nonempty
    exact ⟨h,a,r,sound s v⟩

theorem weakArithmetic (c : Numbers.Formula 0) :
    Provable (Limits.Base false) (Numbers.sentence c) ↔ Provable family (Numbers.sentence c) :=
  (Limits.finiteProof _).trans (arithmetic c)

end MahloDomains.Bare
