module

public import IIR.Spectrum.Calibration

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 720000

namespace LevelTests

open SetLogic PR
variable {D : Type}

/-- A transitive member on which the inherited membership satisfies KP. -/
def admissible (M : Model D) (d : D) : Prop := Transitive M d ∧ KPRules (onDomain M d)

/-- Every parameter belongs to an admissible member of the given universe. -/
def covers (M : Model D) : Prop :=
  ∀ x, ∃ u, M.mem x u ∧ admissible M u

/-- A recursively inaccessible domain. -/
def inaccessible (M : Model D) (d : D) : Prop :=
  admissible M d ∧ covers (onDomain M d)

/-- Totality of a relation with a finite tuple of parameters. -/
def total {n : Nat} (M : Model D) (A : F (n+2)) (ρ : Fin n → D) : Prop :=
  ∀ x, ∃ y, Sat M (cons y (cons x ρ)) A

/-- Reflection of totality to an admissible member containing the parameters. -/
def reflects (M : Model D) : Prop :=
  ∀ {n : Nat} (A : F (n+2)), Matrix A → ∀ ρ, total M A ρ →
    ∃ d, admissible M d ∧ ∃ m : ∀ i, M.mem (ρ i) d,
      total (onDomain M d) A (fun i => ⟨ρ i, m i⟩)

/-- A recursively Mahlo domain. -/
def mahlo (M : Model D) (d : D) : Prop :=
  admissible M d ∧ reflects (onDomain M d)

/-- Start with a member satisfying B. Add n successive membership links,
each ending at a member satisfying P. The last member is the argument. -/
def chain (M : Model D) (B P : D → Prop) : Nat → D → Prop
  | 0, x => B x
  | n+1, x => P x ∧ ∃ y, M.mem y x ∧ chain M B P n y

/-- A chain of exactly b Mahlo domains inside d, possibly empty. -/
def below (M : Model D) (d : D) : Nat → Prop
  | 0 => True
  | b+1 => ∃ x, M.mem x d ∧ chain M (mahlo M) (mahlo M) b x

/-- At height k+2 the base contains min(b,k+1) Mahlo domains followed
by the remaining inaccessible domains. At (2,0) use one admissible alone. -/
def base (M : Model D) (k b : Nat) : D → Prop :=
  if k = 0 ∧ b = 0 then admissible M
  else if k < b then chain M (mahlo M) (mahlo M) k
  else chain M (fun x => inaccessible M x ∧ below M x b) (inaccessible M) (k-b)

/-- Append any externally finite admissible tail. At the exceptional base
the initial admissible and these tails give every positive finite length. -/
def towers (M : Model D) (k b : Nat) : Prop :=
  ∀ n, ∃ d, chain M (base M k b) (admissible M) n d

/-- A nested pair of all inputs with final entry y. -/
def tuple (p : D → D → D) : {n : Nat} → (Fin n → D) → D → D
  | 0, _, y => y
  | _+1, x, y => p (x 0) (tuple p (fun i => x i.succ) y)

/-- Every program has a graph in the model on the internal numbers w.
The pairing function is fixed by its Kuratowski graph in an extensional model. -/
def faithful (M : Model D) (w : D) (a : Algebra (Digits M w)) : Prop :=
  Seven.Graph.empty M.mem a.zero.val ∧
  (∀ i, Follows M i.val (a.succ i).val) ∧
  ∃ p : D → D → D, (∀ x y, Seven.Graph.ordered M.mem (p x y) x y) ∧
    ∀ {n : Nat} (q : PR n), ∃ g, ∀ x y,
      M.mem (tuple p (fun i => (x i).val) y.val) g ↔ a.run q x = y

/-- Induction for the zero relation of q over every subset of the internal
number domain represented by a set in the model. The model may be nonstandard. -/
def inductionTest (M : Model D) (q : PR 2) : Prop :=
  ∀ w, Natural M w → ∀ a : Algebra (Digits M w), faithful M w a →
    SetInduction M w (a.rel q)

/-- The reference test for height h and effective-level budget b. Below
height two we stipulate failure. The indices h, b and n in towers are external. -/
def reference (h b : Nat) (q : PR 2) : Prop :=
  2 ≤ h ∧ ∀ {X : Type} (M : Model X), Extensional M → KPRules M →
    towers M (h-2) b → inductionTest M q

/-- A program whose zeros form a strict well-order on the standard naturals. -/
def genuine (q : PR 2) : Prop := Line.Strict q.holds ∧ WellFounded q.holds

/-- With a least budget b and least height s at that budget, the extra
effective level may lower the height to b+2. -/
def region (b s h c : Nat) : Prop := b ≤ c ∧ (s ≤ h ∨ b < c ∧ b+2 ≤ h)

open GeneralIIR GeneralIIR.Measure

/-- Annotated declarations and laws of the General IIR presentation.
The solution uses GeneralIIR.Builder.finished.display. -/
def tables : Display := GeneralIIR.Builder.finished.display

/-- The closed type asserting accessibility of every number for the
predecessor relation q(y,x)=0. The solution uses Annotated.AccAll. -/
def target : PR 2 → Term := Annotated.AccAll

/-- One closed typing derivation witnesses both bounds. Count repeated
uses of an effective level only once. -/
abbrev accepts (h b : Nat) (q : PR 2) : Prop :=
  ∃ t, ∃ d : Tree tables (.term [] t t (target q)), (∀ i ∈ levels d, i < h) ∧
    ∃ L : List Nat, L.length ≤ b ∧ ∀ i, Uses d i → i ∈ L

section
open IIR UniverseLevels
variable {M : Model D} {d : D}

/- Identify the semantic predicates with the axioms used in the formal
development. The finite table tests are used only in a KP model. -/
private theorem adEquiv (M : Model D) (d : D) :
    admissible M d ↔ RecursiveMahlo.admissible M d :=
  and_congr_right' (kp_rules _).symm

private theorem finiteAd (k : KPRules M) :
    Interior M d Seven.table ↔ admissible M d :=
  (MahloDomains.admits ((kp_rules _).mpr k)).trans (adEquiv ..).symm

private theorem reflectsEquiv (M : Model D) :
    RecursiveMahlo.reflects M ↔ reflects M := by
  constructor
  · intro a n A b ρ t
    obtain ⟨x,h,u⟩ := a A b ρ t
    exact ⟨x,(adEquiv ..).mpr h,u⟩
  · intro a n A b ρ t
    obtain ⟨x,h,u⟩ := a A b ρ t
    exact ⟨x,(adEquiv ..).mp h,u⟩

private theorem mahloEquiv (e : Extensional M) :
    RecursiveMahlo.mahlo M d ↔ mahlo M d := by
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨r,s⟩ := (RecursiveMahlo.models (ext_domain e t)).mp m
    exact ⟨⟨t,(kp_rules _).mp r⟩,(reflectsEquiv _).mp s⟩
  · rintro ⟨⟨t,k⟩,m⟩
    exact ⟨t,(RecursiveMahlo.models (ext_domain e t)).mpr
      ⟨(kp_rules _).mpr k,(reflectsEquiv _).mpr m⟩⟩

private theorem mahloChain (e : Extensional M) (n : Nat) (d : D) :
    RecursiveMahlo.chain M (RecursiveMahlo.mahlo M) n d ↔
      chain M (mahlo M) (mahlo M) n d := by
  induction n generalizing d with
  | zero => exact mahloEquiv e
  | succ n ih =>
    rw [RecursiveMahlo.chain,chain]
    exact and_congr (mahloEquiv e) (exists_congr fun x => and_congr_right' (ih x))

private theorem inward (k : KPRules M) (e : Extensional M)
    (h : admissible M d) (n : Nat) :
    Within M d (mahloRequest n) ↔ below M d n := by
  rw [← true_domain]
  cases n with
  | zero => exact iff_true_intro ((kp_rules _).mpr h.2 KP.extAx)
  | succ n =>
    rw [mahloRequest,FiniteTarget.meaning,below]
    have r {x} (v : M.mem x d) :
        Heights.Nested (onDomain M d) n ⟨x,v⟩ ↔ chain M (mahlo M) (mahlo M) n x := by
      rw [FiniteTarget.subdomain h.1 v, ← RecursiveMahlo.nested, ← mahloChain e]
      exact ⟨RecursiveMahlo.chain.map (fun _ => (RecursiveMahlo.domain_iff k e).mp),
        RecursiveMahlo.chain.map (fun _ => (RecursiveMahlo.domain_iff k e).mpr)⟩
    exact ⟨fun ⟨⟨x,v⟩,a⟩ => ⟨x,v,(r v).mp a⟩,
      fun ⟨x,v,a⟩ => ⟨⟨x,v⟩,(r v).mpr a⟩⟩

private theorem coverage (k : KPRules M) : TrueIn M (Thin.ax 1) ↔ covers M := by
  change TrueIn M (Increment.next SetLogic.ext) ↔ _
  rw [Increment.read]
  constructor
  · intro t x
    obtain ⟨u,v,g,_⟩ := t x
    exact ⟨u,v,(finiteAd k).mp g⟩
  · intro t x
    obtain ⟨u,v,g⟩ := t x
    exact ⟨u,v,(finiteAd k).mpr g,(true_domain ..).mp ((kp_rules _).mpr g.2 KP.extAx)⟩

private theorem ordinaryEquiv (k : KPRules M) :
    UniverseLevels.Ordinary M d ↔ inaccessible M d := by
  rw [UniverseLevels.Ordinary,inaccessible,finiteAd k,← true_domain]
  exact and_congr_right fun r => coverage r.2

private theorem stackEquiv (k : KPRules M) (e : Extensional M) (b n : Nat) (x : D) :
    UniverseLevels.Stack M b n x ↔
      chain M (fun d => inaccessible M d ∧ below M d b) (inaccessible M) n x := by
  induction n generalizing x with
  | zero =>
    rw [UniverseLevels.Stack,chain,ordinaryEquiv k]
    exact and_congr_right fun r => inward k e r.1 b
  | succ n ih =>
    rw [UniverseLevels.Stack,chain]
    exact and_congr (ordinaryEquiv k) (exists_congr fun x => and_congr_right' (ih x))

private theorem baseEquiv (t : KPRules M) (e : Extensional M) (k b : Nat) (d : D) :
    Sat M (one d) (if k = 0 ∧ b = 0 then Bottom.cell else Mixed.base k b) ↔ base M k b d := by
  unfold base
  split
  · exact (Bottom.read ((kp_rules _).mpr t) _).trans (adEquiv ..).symm
  unfold Mixed.base
  split
  · exact (MahloDomains.Tails.entry ((kp_rules _).mpr t) k 0 d).trans (mahloChain e k d)
  · exact (readColumn b _ d).trans (stackEquiv t e b _ d)

private theorem layersEquiv (t : KPRules M) (e : Extensional M) (k b n : Nat) (d : D) :
    Sat M (one d) (Mixed.layers (if k = 0 ∧ b = 0 then Bottom.cell else Mixed.base k b) n) ↔
    chain M (base M k b) (admissible M) n d := by
  rw [Mixed.read ((kp_rules _).mpr t)]
  induction n generalizing d with
  | zero => exact baseEquiv t e k b d
  | succ n ih =>
    rw [Stratification.Finite.Tower,chain]
    exact and_congr (adEquiv ..).symm (exists_congr fun x => and_congr_right' (ih x))

private theorem tableTheory (k b : Nat) :
    Spectrum.reference k b =
      Mixed.Scheme (if k = 0 ∧ b = 0 then Bottom.cell else Mixed.base k b) := by
  unfold Spectrum.reference
  split <;> rfl

private theorem modelTest (e : Extensional M) (k b : Nat) :
    Models M (Spectrum.reference k b) ↔ KPRules M ∧ towers M k b := by
  rw [tableTheory]
  constructor
  · intro r
    have h : KPRules M := (kp_rules _).mp fun _ a => r (.kp a)
    exact ⟨h,fun n => (exists_congr (layersEquiv h e k b n)).mp (r (.tail n))⟩
  · rintro ⟨h,g⟩ _ v
    cases v with
    | kp a => exact (kp_rules _).mpr h a
    | tail n => exact (exists_congr (layersEquiv h e k b n)).mpr (g n)

/- The graph convention constrains exactly the numerical tuples.
Extensionality determines the internal ordered pair. -/
private theorem tupleEq {w : D} (f : PR.Frame M w) {n : Nat} (x : Fin n → D) (y : D) :
    tuple f.pair x y = f.tuple x y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tuple,PR.Frame.tuple,ih]

private theorem accurate {w : D} (f : PR.Frame M w) (a : Algebra (Digits M w)) :
    faithful M w a ↔ f.Correct a := by
  constructor
  · rintro ⟨h,t,p,z,r⟩
    have e : p = f.pair := funext fun x => funext fun y => f.pair_iff.mp (z x y)
    subst p
    refine ⟨h,t,?_⟩
    intro n q
    obtain ⟨g,u⟩ := r q
    refine ⟨g,fun x y => ?_⟩
    have c := u x y
    rwa [tupleEq] at c
  · intro u
    refine ⟨u.first,u.next,f.pair,f.paired,?_⟩
    intro n q
    obtain ⟨g,v⟩ := u.graphs q
    exact ⟨g,fun x y => by rw [tupleEq]; exact v x y⟩

/- Existence of a correct algebra in each frame prevents a vacuous
universal quantifier over algebras in the reverse implication. -/
private theorem readsWF (k : KPRules M) (e : Extensional M) (q : PR 2) :
    TrueIn M (PR.WF q) ↔ inductionTest M q := by
  refine ⟨fun h w a b r => PR.use_wf ((accurate ⟨k,e,a⟩ b).mp r) h,fun c => ?_⟩
  apply PR.wf_from_one_per_frame k e q
  intro w f
  obtain ⟨a,h⟩ := f.possible
  exact ⟨a,h,c w f.nat a ((accurate f a).mpr h)⟩

/- Completeness for pure sentences gives the reverse direction over
all extensional models, including those with nonstandard naturals. -/
private theorem semantics (k b : Nat) (q : PR 2) :
    Provable (Spectrum.reference k b) (PR.WF q) ↔
    ∀ {X : Type} (M : Model X), Extensional M → KPRules M →
      towers M k b → inductionTest M q := by
  constructor
  · intro p X M e h r
    letI := h.nonempty
    exact (readsWF h e q).mp (SetLogic.sound ((modelTest e k b).mpr ⟨h,r⟩) p)
  · intro t
    apply complete_extensional _ _ (PR.pure_wf q)
    · intro X M e p
      obtain ⟨h,r⟩ := (modelTest e k b).mp p
      exact (readsWF h e q).mpr (t M e h r)
    · rw [tableTheory]
      exact .kp .extAx
    · rw [tableTheory]
      have r : Matrix (if k = 0 ∧ b = 0 then Bottom.cell else Mixed.base k b) := by
        split
        · exact Bottom.valid
        · exact Mixed.matrix k b
      exact fun _ a => Mixed.pure r a

/- Pass to the external union of finite stages. No choice of a single
coherent sequence of domains is used. -/
private theorem fullTest (M : Model D) : Models M RecursiveMahlo.external ↔
    KPRules M ∧ ∀ n, ∃ d, chain M (mahlo M) (mahlo M) n d := by
  have one (x : D) : MahloDomains.recursiveSet M x ↔ mahlo M x := by
    unfold MahloDomains.recursiveSet mahlo admissible
    rw [kp_rules,reflectsEquiv,and_assoc]
  have many (n : Nat) (x : D) :
      RecursiveMahlo.chain M (MahloDomains.recursiveSet M) n x ↔
        chain M (mahlo M) (mahlo M) n x := by
    induction n generalizing x with
    | zero => exact one x
    | succ n ih =>
      rw [RecursiveMahlo.chain,chain]
      exact and_congr (one x) (exists_congr fun y => and_congr_right' (ih y))
  exact MahloDomains.exactUnion.trans
    (and_congr (kp_rules _) (forall_congr' fun n => exists_congr (many n)))

private theorem direct (h b : Nat) (q : PR 2) :
    Stratification.FiniteBounds.joint h b q ↔ accepts h b q := sameBudget h b q

end

/-- Exact classification for every binary PR program, including those
which give no linear order. The height and budget constrain a single proof. -/
theorem classification (h b : Nat) (q : PR 2) :
    accepts h b q ↔ reference h b q := by
  exact (UniverseLevels.Spectrum.displayed h b q).trans
    (and_congr_right' (semantics (h-2) b q))

/-- With the bounds removed, the same test uses one theory requiring
Mahlo chains of all external finite lengths. The chains may be unrelated. -/
theorem unbounded (q : PR 2) :
    (∃ t, Nonempty (Tree tables (.term [] t t (target q)))) ↔
    ∀ {X : Type} (M : Model X), Extensional M → KPRules M →
      (∀ n, ∃ d, chain M (mahlo M) (mahlo M) n d) → inductionTest M q := by
  refine ((Annotated.Wrap.translate q).symm.trans
    (UniverseLevels.Exhaustion.sameCode q)).trans ?_
  constructor
  · intro p X M e h t
    letI := h.nonempty
    exact (readsWF h e q).mp (SetLogic.sound ((fullTest M).mpr ⟨h,t⟩) p)
  · intro a
    apply complete_extensional ⟨0,.base .extAx⟩ _ (PR.pure_wf q)
    · intro X M e t
      obtain ⟨h,r⟩ := (fullTest M).mp t
      exact (readsWF h e q).mpr (a M e h r)
    · rintro A ⟨k,h⟩
      cases h with
      | base t => exact t.pure
      | levels L => exact IIR.RecursiveMahlo.pure_demand k L

/-- Among heights at least two, inclusion of the accepted programs is
the lexicographic order of effective count, truncated at height minus one,
and height. -/
theorem inclusion (k b j c : Nat) :
    (∀ q, accepts (k+2) b q → accepts (j+2) c q) ↔
      min b (k+1) < min c (j+1) ∨ min b (k+1) = min c (j+1) ∧ k ≤ j := by
  have t := (UniverseLevels.Spectrum.ranking k b j c).1
  exact (forall_congr' (fun q => imp_congr
    (direct (k+2) b q).symm (direct (j+2) c q).symm)).trans t

/-- Each accepted program has one of the following complete cost regions. -/
theorem shape (q : PR 2) (p : ∃ h b, accepts h b q) :
    ∃ b s, 2 ≤ s ∧ b+1 ≤ s ∧ ∀ h c, accepts h c q ↔ region b s h c := by
  obtain ⟨h,b,u⟩ := p
  obtain ⟨A,r,t,_⟩ := ((direct h b q).mpr u).project.1
  obtain ⟨j,s,_,a,l,f⟩ := UniverseLevels.Spectrum.classification
    (q := q) ⟨A,r,⟨t⟩⟩
  exact ⟨j,s,a,l,fun v c => (direct v c q).symm.trans (f v c)⟩

/-- Every feasible region is attained by a strict well-order. This
statement mentions only the explicit model test and ordinary PR evaluation.
In particular, one extra effective level can save any given finite height. -/
theorem separation (s b : Nat) (l : 2 ≤ s) (r : b+1 ≤ s) :
    ∃ q, genuine q ∧ ∀ h c, reference h c q ↔ region b s h c := by
  obtain ⟨a,u,z⟩ := UniverseLevels.Spectrum.witnessProperties s b l r
  refine ⟨_,⟨a,u⟩,fun h c => ?_⟩
  exact ((and_congr_right' (semantics (h-2) c _)).symm.trans
    ((UniverseLevels.Spectrum.displayed h c _).symm.trans
      (sameBudget h c _).symm)).trans (z.region h c)

end LevelTests
