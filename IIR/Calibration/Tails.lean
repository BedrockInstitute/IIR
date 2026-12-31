module

public import IIR.Calibration.InitialSegments

@[expose] public section

set_option autoImplicit false

/-!
# Finite admissible tails above a fixed number of recursively Mahlo members

Height i means i+1 recursively Mahlo members.  Height zero is exactly the
theory with one such member and arbitrarily many admissibles above it.
-/
namespace MahloDomains.Tails
open SetLogic IIR.RecursiveMahlo Stratification.Finite
variable {D : Type} {M : Model D} {n i : Nat} {d : D} {C : F 0}

/-- The two indices count membership edges inside the Mahlo part and above it,
respectively. -/
def tower (i : Nat) : Nat → F 1
  | 0 => many Fstar i
  | j+1 => .and (inside 0 Seven.table) (bex 0 (ren (fun _ => 0) (tower i j)))

def request (i n : Nat) : F 0 := .ex (tower i n)

inductive Theory (i : Nat) : AxSet where
  | base {c : F 0} : KP c → Theory i c
  | top (n : Nat) : Theory i (request i n)

theorem matrix (i n : Nat) : Matrix (tower i n) := by
  induction n with
  | zero => exact Three.matrix Fstar i
  | succ j ih => exact .both (matrix_inside ..) (.some (ih.rename _))

theorem pure (p : Theory i C) : SetLogic.Pure C := by
  cases p with
  | base b => exact b.pure
  | top n => exact .some (matrix i n).pure

def tall (M : Model D) (i n : Nat) (d : D) :=
  Tower M (chain M (mahlo M) i) (admissible M) n d

theorem entry (k : Models M KP) (i n : Nat) (d : D) :
    Sat M (one d) (tower i n) ↔ tall M i n d := by
  unfold tall
  induction n generalizing d with
  | zero => exact (read_many ..).trans (atChain k i)
  | succ j ih =>
    rw [tower,Sat,sat_inside,sat_bex,Tower]
    refine and_congr (admits k) (exists_congr fun x => and_congr_right' ?_)
    rw [sat_ren]
    have e : cons x (one d) ∘ (fun _ : Fin 1 => 0) = one x :=
      funext fun a => Fin.cases rfl (fun t => Fin.elim0 t) a
    rw [e,ih]

theorem read (k : Models M KP) (i n : Nat) :
    TrueIn M (request i n) ↔ ∃ x, tall M i n x := exists_congr (entry k i n)

theorem meaning (i : Nat) :
    Models M (Theory i) ↔ Models M KP ∧ ∀ n, ∃ d, tall M i n d := by
  constructor
  · intro m
    have k : Models M KP := fun _ a => m (.base a)
    exact ⟨k,fun n => (read k i n).mp (m (.top n))⟩
  · rintro ⟨k,h⟩ _ r
    cases r with
    | base b => exact k b
    | top n => exact (read k i n).mpr (h n)

theorem zero : Models M (Theory 0) ↔ Models M Stratification.Finite.Theory := by
  rw [meaning]
  constructor
  · rintro ⟨k,h⟩ _ r
    cases r with
    | base b => exact k b
    | top m L P =>
      obtain ⟨d,u⟩ := h m
      exact (Stratification.Finite.read ..).mpr ⟨d,
        Tower.map (fun _ a => mahlo.supports a) (fun _ a => a.interior P) u⟩
  · intro h
    have k : Models M KP := fun _ b => h (.base b)
    refine ⟨k,fun n => ?_⟩
    obtain ⟨d,u⟩ := (Stratification.Finite.read ..).mp (h (.top n Fstar Seven.table))
    exact ⟨d,Tower.map (fun _ r => (atModel k).mp r) (fun _ r => (admits k).mp r) u⟩

theorem zeroProof : Provable (Theory 0) C ↔ Provable Stratification.Finite.Theory C := by
  constructor
  · intro p
    apply complete
    intro N k
    exact sound (zero.mpr k) p
  · intro p
    apply complete
    intro N k
    exact sound (zero.mp k) p

end MahloDomains.Tails

/-!
# Finite support of a derivation and return to a joint admissible cover

An actual derivation in the union mentions only boundedly many extra
membership edges.  No witness uniform in all natural numbers is used.
-/
namespace MahloDomains.Tails
open SetLogic IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n i j l : Nat} {Γ : Seq l} {C : F 0}

inductive Cap (i n : Nat) : AxSet where
  | base {c : F 0} : KP c → Cap i n c
  | top {k : Nat} : k ≤ n → Cap i n (request i k)

theorem advance (h : j ≤ n) (p : SetLogic.Deriv (Cap i j) Γ) :
    SetLogic.Deriv (Cap i n) Γ := by
  apply p.replace
  intro _ a
  cases a with
  | base b => exact ax_theorem (.base b)
  | top u => exact ax_theorem (.top (Nat.le_trans u h))

-- Parallel to the induction in LayerUnion.bounded_use.
theorem bound (p : SetLogic.Deriv (Theory i) Γ) : ∃ n, SetLogic.Deriv (Cap i n) Γ := by
  induction p with
  | init a => exact ⟨0,.init a⟩
  | ax r =>
    cases r with
    | base a => exact ⟨0,.ax (.base a)⟩
    | top n => exact ⟨n,.ax (.top (Nat.le_refl n))⟩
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

theorem extend (t : Models M (Three.Four i)) (n : Nat) :
    ∃ d, Sat M (one d) (tower i n) := by
  have k : Models M Three.Theory := fun _ b => t (.base b)
  induction n with
  | zero => exact t .demand
  | succ n ih =>
    obtain ⟨d,r⟩ := ih
    obtain ⟨h,g,m,_⟩ := Three.cover k d d
    refine ⟨h,?_⟩
    rw [tower,Sat,sat_inside,sat_bex]
    refine ⟨g,d,m,?_⟩
    rw [sat_ren]
    have f : cons d (one h) ∘ (fun _ : Fin 1 => 0) = one d :=
      funext fun a => Fin.cases rfl (fun j => Fin.elim0 j) a
    rw [f]
    exact r

theorem host (t : Models M (Three.Four i)) (n : Nat) (z : D) :
    ∃ h, admissible M h ∧ M.mem z h ∧ Models (onDomain M h) (Cap i n) := by
  have k : Models M Three.Theory := fun _ b => t (.base b)
  letI : Nonempty D := ⟨z⟩
  obtain ⟨d,r⟩ := extend t n
  obtain ⟨h,g,m,v⟩ := Three.cover k d z
  have a := (Floor.admits (Three.floor k)).mp g
  have f : Section.closed M (fun x => M.mem x h) := fun _ _ x y => g.trans x y
  have q : tall (onDomain M h) i n ⟨d,m⟩ :=
    (entry a.2 ..).mp ((Section.sameOne f ⟨d,m⟩ (matrix ..)).mpr r)
  refine ⟨h,a,v,?_⟩
  intro c b
  cases b with
  | base s => exact a.2 s
  | top l => exact (read a.2 ..).mpr (Stratification.Finite.Tower.shorten q l)

theorem lower (a : Three.Test C) (p : Provable (Theory i) C) :
    Provable (Three.Four i) C := by
  obtain ⟨n,r⟩ := bound p
  apply complete
  intro N t
  apply a.lift (M := N) (fun _ b => t (.base b))
  intro z
  obtain ⟨h,e,v,l⟩ := host t n z
  letI := ((kp_rules _).mp e.2).nonempty
  exact ⟨h,e,v,sound l r⟩

end MahloDomains.Tails

/-!
# The inductive-set version of Infinity

Both directions use the original equality-free membership language.  In the
presence of duplicate representatives, the last disjunct defining the
successor denotes having the same members as the predecessor.
-/

namespace MahloDomains
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {c : F 0}

/-- An inductive set contains an empty set and is closed under x ↦ x ∪ {x}. -/
def inductiveSet : F 1 :=
  .and (bex 0 (ball 0 (.nmem 0 1)))
    (ball 0 (bex 1 (.and (.mem 1 0) (.and (subeq 1 0)
        (ball 0 (.or (.mem 0 2) (eqv 0 2)))))))

def infinity : F 0 := .ex inductiveSet

theorem pureInfinity : Pure infinity := by
  have h : Matrix inductiveSet := .both (.some (.every .negated))
    (.every (.some (.both .pos (.both (matrix_subeq ..)
      (.every (.either .pos (.both (matrix_subeq ..) (matrix_subeq ..))))))))
  exact .some h.pure

theorem readInfinity : TrueIn M infinity ↔ ∃ w,
    (∃ x, M.mem x w ∧ Seven.Graph.empty M.mem x) ∧
    (∀ x, M.mem x w → ∃ y, M.mem y w ∧ M.mem x y ∧ Seven.Graph.sub M.mem x y ∧
      ∀ z, M.mem z y → M.mem z x ∨ Same M z x) := by
  simp only [TrueIn,infinity,inductiveSet,Sat,sat_ball,sat_bex,sat_subeq,sat_eqv]
  refine exists_congr fun w => and_congr_left' (exists_congr fun x => and_congr_right' ?_)
  change (∀ z, M.mem z x → ¬M.mem z x) ↔ Seven.Graph.empty M.mem x
  exact ⟨fun h z m => h z m m, fun g z _ => g z⟩

theorem buildsInfinity : Provable KP infinity := by
  apply completeKP pureInfinity
  intro E N en k
  obtain ⟨w,s⟩ := Origin.has_natural k en
  refine readInfinity.mpr ⟨w,s.first,?_⟩
  intro x hx
  obtain ⟨y,hy,xy,j,h⟩ := s.closed x hx
  refine ⟨y,hy,xy,j,?_⟩
  intro z hz
  exact (h z hz).imp_right fun e => by subst z; exact fun _ => Iff.rfl

theorem forgetInfinity (h : TrueIn M infinity) : TrueIn M infAx := by
  obtain ⟨w,⟨x,hx,_⟩,g⟩ := readInfinity.mp h
  refine (true_inf M).mpr ⟨w,⟨x,hx⟩,?_⟩
  intro a ha
  obtain ⟨y,hy,ay,_⟩ := g a ha
  exact ⟨y,hy,ay⟩

/-- Change only Infinity.  In particular the original full induction schema
for pure formulas is kept. -/
inductive KPomega : AxSet where
  | common {c : F 0} : KP c → c ≠ infAx → KPomega c
  | infinity : KPomega MahloDomains.infinity

theorem sameKP : Models M KPomega ↔ Models M KP := by
  constructor
  · intro k a p
    by_cases e : a = infAx
    · subst a
      exact forgetInfinity (k .infinity)
    exact k (.common p e)
  · intro k _ p
    cases p with
    | common q _ => exact k q
    | infinity =>
      letI := ((kp_rules _).mp k).nonempty
      exact sound k buildsInfinity

theorem sameProof : Provable KPomega c ↔ Provable KP c := by
  constructor
  · intro g
    apply complete
    intro N k
    exact sound (sameKP.mpr k) g
  · intro g
    apply complete
    intro N k
    exact sound (sameKP.mp k) g

theorem sameInterior (k : Models M KP) (d : D) :
    Interior M d Seven.table ↔ Transitive M d ∧ Models (onDomain M d) KPomega :=
  (admits k).trans (and_congr_right' sameKP.symm)

end MahloDomains

/-!
# Pure limit axioms, with no outer collection

The flag controls only the induction schema.  Targets are given by
the pure membership test for admissibility; no comparability axiom or
distinguished predicate is introduced.
-/
namespace MahloDomains.Limits
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {b : Bool} {n : Nat} {a : F 0}

inductive Base (full : Bool) : AxSet where
  | extensional : Base full ext
  | induction {n : Nat} (A : F (n+1)) :
      Matrix A ∨ (full = true ∧ SetLogic.Pure A) → Base full (close (found A))
  | pairAx : Base full pair
  | union : Base full unionAx
  | infinity : Base full MahloDomains.infinity
  | separate {n : Nat} (A : F (n+1)) :
      Matrix A → Base full (close (SetLogic.separate A))
  | limit : Base full (cover Seven.table)

theorem floor (k : Models M (Base b)) : Models M Floor.Theory := by
  intro c r
  cases r with
  | extensional => exact k .extensional
  | induction A m => exact k (.induction A (.inl m))

theorem smaller (b : Bool) : leProof Three.Theory (Base b) := by
  intro c r
  cases r with
  | extensional => exact ax_theorem .extensional
  | foundation => exact ax_theorem (.induction (n := 1) (.nmem 0 1) (.inl .negated))
  | joint =>
    apply complete
    intro N k
    apply Three.read.mpr
    intro x y
    obtain ⟨z,m,r⟩ := (true_pair _).mp (k .pairAx) x y
    obtain ⟨d,j,i⟩ := (coverage ..).mp (k .limit) z
    exact ⟨d,i.trans j r,i.trans j m,i⟩

theorem larger (b : Bool) : leProof (Base b) KPl := by
  intro c r
  cases r with
  | extensional => exact ax_theorem (.base .extAx)
  | induction A m =>
    have p := m.elim (fun h => h.pure) And.right
    exact ax_theorem (.base (.ind A p))
  | pairAx => exact ax_theorem (.base .pairAx)
  | union => exact ax_theorem (.base .union)
  | infinity => exact buildsInfinity.replace (fun _ h => ax_theorem (.base h))
  | separate A m => exact ax_theorem (.base (.sep A m))
  | limit => exact ax_theorem (.limit Seven.table)

theorem below (b : Bool) : leProof (Base b) KPM :=
  fun c => (larger b c).replace (fun _ v => weaker v)

/-- The bare regularity presentation already yields all bounded-induction
limit axioms. -/
theorem back : leProof (Base false) Three.Theory := by
  intro c r
  cases r with
  | extensional => exact ax_theorem .extensional
  | induction A m =>
    exact Three.floorProof (.induction A (m.resolve_right fun h => Bool.noConfusion h.1))
  | pairAx =>
    apply complete
    intro N k
    exact (true_pair _).mpr fun x y => by
      obtain ⟨h,_,hx,hy⟩ := Three.cover k x y
      exact ⟨h,hx,hy⟩
  | union =>
    apply complete
    intro N k
    apply (true_union _).mpr
    intro x
    obtain ⟨d,i,m,_⟩ := Three.cover k x x
    exact ⟨d,fun _ r _ s => i.trans (i.trans m r) s⟩
  | separate A m =>
    apply complete_extensional .extensional (fun _ => Three.pure) (KP.pure (.sep A m))
    intro E N e k
    exact (true_sep ..).mpr (Three.separate k e m)
  | limit =>
    apply complete
    intro N k
    apply (coverage ..).mpr
    intro x
    obtain ⟨d,i,m,_⟩ := Three.cover k x x
    exact ⟨d,m,i⟩
  | infinity =>
    apply complete
    intro N k
    obtain ⟨h,g,_,_⟩ := Three.cover k 0 0
    have p := (Floor.admits (Three.floor k)).mp g
    letI := ((kp_rules _).mp p.2).nonempty
    obtain ⟨w,r⟩ := sound p.2 buildsInfinity
    refine ⟨w.val,?_⟩
    have f : Matrix inductiveSet := .both (.some (.every .negated))
      (.every (.some (.both .pos (.both (matrix_subeq ..)
        (.every (.either .pos (.both (matrix_subeq ..) (matrix_subeq ..))))))))
    change Sat (onDomain N h) (one w) inductiveSet at r
    rw [sat_domain] at r
    have s : Subtype.val ∘ one w = one w.val := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
    rw [s] at r
    exact (f.absolute g.trans (fun j => by
      cases j using Fin.cases with
      | zero => exact w.property
      | succ j => exact Fin.elim0 j)).mp r

theorem limitMeans (k : Models M (Base b)) (x : D) :
    ∃ d, M.mem x d ∧ admissible M d := by
  obtain ⟨d,t,i⟩ := (coverage ..).mp (k .limit) x
  exact ⟨d,t,(Floor.admits (floor k)).mp i⟩

theorem finiteProof (c : F 0) :
    Provable (Base false) c ↔ Provable Three.Theory c :=
  ⟨fun p => p.replace (fun _ a => back a),
    fun p => p.replace (fun _ a => smaller false a)⟩

theorem four (i : Nat) (Γ : Seq n) :
    SetLogic.Deriv (add (Base false) (i+1)) Γ ↔ SetLogic.Deriv (Three.Four i) Γ :=
  ⟨fun p => Three.finitePart.mpr (mono back p),
    fun p => mono (smaller false) (Three.finitePart.mp p)⟩

theorem wf (b : Bool) (q : PR 2) :
    Provable (union (Base b)) (PR.WF q) ↔ Provable external (PR.WF q) :=
  Three.codes (smaller b) (below b) q

theorem search (b : Bool) (q : PR 2) :
    Provable (union (Base b)) (PR.«Π₂» q) ↔ Provable external (PR.«Π₂» q) :=
  Three.searches (smaller b) (below b) q

theorem value (b : Bool) : o (union (Base b)) = o external :=
  Three.ordinal (smaller b) (below b)

end MahloDomains.Limits

/-!
# Exact fixed-height calibration by finite admissible tails

The weak mother uses three sentences.  The fourth asks for i+1 nested
recursively Mahlo members.  Precisely the same PR well-foundedness and
search sentences follow from full KP and arbitrarily long finite admissible
tails above i+1 nested recursively Mahlo members.
-/
namespace MahloDomains.Tails
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {i : Nat} {C : F 0}

theorem upper (u : Section.Universal C) (a : Ascends C) (p : Provable (Three.Four i) C)
    (s : Pure C) : Provable (Theory i) C := by
  apply complete_extensional (.base .extAx) (fun _ h => pure h) s
  intro D M e m
  obtain ⟨k,g⟩ := (meaning i).mp m
  have kp := (kp_rules _).mp k
  obtain ⟨h,b,r⟩ := Section.rich kp e (i := i) g
  have v := Section.enters kp e b
  have f := Section.four k Section.down (Section.joins kp e) v r
  letI : Nonempty {x // Section.segment M x} := ⟨⟨h,v⟩⟩
  have t : mahlo M h := Section.head (P := mahlo M) ((atChain k i).mp ((read_many ..).mp r))
  exact Section.through u a e k Section.down v t (sound f p)

theorem codes (i : Nat) (q : PR 2) :
    Provable (Three.Four i) (PR.WF q) ↔ Provable (Theory i) (PR.WF q) :=
  ⟨fun p => upper (Section.graph q) (Section.wfUp q) p (PR.pure_wf q), lower (.graph q)⟩

theorem searches (i : Nat) (q : PR 2) :
    Provable (Three.Four i) (PR.«Π₂» q) ↔ Provable (Theory i) (PR.«Π₂» q) :=
  ⟨fun p => upper (Section.search q) (search_ascends q) p (PR.pure_search q),lower (.search q)⟩

theorem value (i : Nat) : o (Three.Four i) = o (Theory i) :=
  le_antisymm (Increment.relation fun q => (codes i q).mp)
    (Increment.relation fun q => (codes i q).mpr)

theorem finiteCodes (q : PR 2) :
    Provable (Three.Four 0) (PR.WF q) ↔ Provable Stratification.Finite.Theory (PR.WF q) :=
  (codes 0 q).trans zeroProof

theorem finiteSearch (q : PR 2) :
    Provable (Three.Four 0) (PR.«Π₂» q) ↔ Provable Stratification.Finite.Theory (PR.«Π₂» q) :=
  (searches 0 q).trans zeroProof

theorem finiteValue : o (Three.Four 0) = o Stratification.Finite.Theory :=
  le_antisymm (Increment.relation fun q => (finiteCodes q).mp)
    (Increment.relation fun q => (finiteCodes q).mpr)

theorem weakCodes (i : Nat) (q : PR 2) :
    Provable (add (Limits.Base false) (i+1)) (PR.WF q) ↔ Provable (Theory i) (PR.WF q) :=
  (Limits.four i _).trans (codes i q)

theorem weakValue (i : Nat) : o (add (Limits.Base false) (i+1)) = o (Theory i) :=
  le_antisymm (Increment.relation fun q => (weakCodes i q).mp)
    (Increment.relation fun q => (weakCodes i q).mpr)

end MahloDomains.Tails
