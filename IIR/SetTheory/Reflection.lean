module

public import IIR.Logic.Completeness

@[expose] public section

set_option autoImplicit false

/-! Bounded matrices in transitive sets. The conclusion states that h satisfies H and
the original extra axioms. It does not yet assert satisfaction for all codes. -/
namespace SetLogic
variable {D : Type} {M : Model D} {n : Nat}

theorem reflect₃ (t : Models M T) (L : Fragment) (ρ : Fin n → D)
    {A : F (n+3)} (ha : Matrix A)
    (h : ∀ x, ∃ y, ∀ z, Sat M (cons z (cons y (cons x ρ))) A) :
    ∃ d, Interior M d L ∧ Members M d ρ ∧
      ∀ x, M.mem x d → ∃ y, M.mem y d ∧
        ∀ z, M.mem z d → Sat M (cons z (cons y (cons x ρ))) A := by
  have s := (sat_close M _).mp (t (.reflect L A ha)) ρ
  rw [reflection, sat_imp, Sat] at s
  have r := s (by simpa only [Sat] using h)
  simp only [Sat, sat_inside, sat_parameters, sat_ball, sat_bex, sat_ren, cons_up] at r
  exact r

theorem reflect₂ (t : Models M T) (L : Fragment) (ρ : Fin n → D)
    {A : F (n+2)} (ha : Matrix A)
    (h : ∀ x, ∃ y, Sat M (cons y (cons x ρ)) A) :
    ∃ d, Interior M d L ∧ Members M d ρ ∧
      ∀ x, M.mem x d → ∃ y, M.mem y d ∧ Sat M (cons y (cons x ρ)) A := by
  have s : ∀ x, ∃ y, ∀ z, Sat M (cons z (cons y (cons x ρ))) (wk A) := by
    intro x
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, fun z => (sat_wk ..).mpr hy⟩
  obtain ⟨d, hd, pp, r⟩ := reflect₃ t L ρ (ha.rename Fin.succ) s
  obtain ⟨z, hz⟩ := hd.inhabited
  refine ⟨d, hd, pp, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := r x hx
  exact ⟨y, hy, (sat_wk ..).mp (hxy z hz)⟩

abbrev one {α : Type} (p : α) := cons p (n := 0) Fin.elim0
abbrev two {α : Type} (x p : α) := cons x (one p)
abbrev three {α : Type} (y x p : α) := cons y (two x p)

theorem members_one {p d : D} (h : M.mem p d) : Members M d (one p) :=
  Members.extend (fun i => Fin.elim0 i) h

/-- Add an unused parameter z to the reflection instance to ensure z ∈ d. -/
theorem reflect₃_at (t : Models M T) (L : Fragment) (z : D)
    {A : F 3} (ha : Matrix A)
    (h : ∀ p, ∃ x, ∀ y, Sat M (three y x p) A) :
    ∃ d, M.mem z d ∧ Interior M d L ∧
      ∀ p, M.mem p d → ∃ x, M.mem x d ∧
        ∀ y, M.mem y d → Sat M (three y x p) A := by
  let r := up (up (up (Fin.succ : Ren 0 1)))
  have e (p x y : D) :
      Sat M (cons y (cons x (cons p (one z)))) (ren r A) ↔ Sat M (three y x p) A := by
    simp only [r, sat_ren, cons_up]
    have a : one z ∘ Fin.succ = (Fin.elim0 : Fin 0 → D) := funext fun i => Fin.elim0 i
    rw [a]
  have s := reflect₃ t L (one z) (ha.rename r)
  simp only [e] at s
  obtain ⟨d, hd, hz, f⟩ := s h
  exact ⟨d, hz 0, hd, f⟩

theorem reflect₂_at (t : Models M T) (L : Fragment) (z : D)
    {A : F 2} (ha : Matrix A)
    (h : ∀ p, ∃ x, Sat M (two x p) A) :
    ∃ d, M.mem z d ∧ Interior M d L ∧
      ∀ p, M.mem p d → ∃ x, M.mem x d ∧ Sat M (two x p) A := by
  obtain ⟨d, hz, hd, f⟩ := reflect₃_at t L z (ha.rename Fin.succ) (by
    intro p
    obtain ⟨x, e⟩ := h p
    exact ⟨x, fun _ => (sat_wk ..).mpr e⟩)
  refine ⟨d, hz, hd, fun p hp => ?_⟩
  obtain ⟨x, hx, e⟩ := f p hp
  exact ⟨x, hx, (sat_wk ..).mp (e z hz)⟩

namespace Basis
variable (b : Basis)
def joinWitness : F 3 := .or (neg b.delta) (wk b.localTotal)
theorem mat_join : Matrix b.joinWitness :=
  .either b.bounded.dual (b.mat_local.rename Fin.succ)

/-- First reflection. Given p satisfying P, reflect p together with its property P. -/
theorem first (t : Models M T) (p : D) (h : Sat M (one p) b.total) :
    ∃ d, Sat M (two d p) b.localTotal := by
  have f : ∀ x, ∃ y, Sat M (three y x p) b.delta := h
  obtain ⟨d, hd, hp, u⟩ := reflect₂ t b.table (one p) b.bounded f
  refine ⟨d, ?_⟩
  rw [localTotal, Sat, Sat, Sat, sat_inside, sat_restrict]
  refine ⟨hp 0, hd, ?_⟩
  rw [show two d p = cons d (one p) from rfl, scoped_wk, total, Scoped]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := u x hx
  exact ⟨y, hy, (b.bounded.absolute hd.trans ((hp.extend hx).extend hy)).mpr hxy⟩

theorem folded (t : Models M T) : ∀ p, ∃ x, ∀ y, Sat M (three y x p) b.joinWitness := by
  intro p
  by_cases h : Sat M (one p) b.total
  · obtain ⟨d, hd⟩ := b.first t p h
    refine ⟨d, fun y => ?_⟩
    rw [joinWitness, Sat]
    exact .inr ((sat_wk ..).mpr hd)
  · rw [total, Sat, Classical.not_forall] at h
    obtain ⟨x, hx⟩ := h
    refine ⟨x, fun y => ?_⟩
    rw [joinWitness, Sat, sat_neg]
    exact .inl (fun hxy => hx ⟨y, hxy⟩)

/-- Second reflection. The same x supplied by reflection either refutes P or provides
a domain satisfying the relativisation of P. -/
theorem second (t : Models M T) (z : D) : ∃ e, Sat M (two e z) b.stage := by
  obtain ⟨e, ze, he, r⟩ := reflect₃_at t b.table z b.mat_join (b.folded t)
  refine ⟨e, ?_⟩
  rw [stage, Sat, Sat, Sat, sat_inside, sat_restrict, scoped_embed]
  refine ⟨ze, he, ?_⟩
  change Within M e b.rule
  rw [Within, rule, Scoped]
  intro p hp
  rw [scoped_imp]
  intro h
  obtain ⟨x, hx, g⟩ := r p hp
  obtain ⟨y, hy, hyx⟩ := h x hx
  have a := g y hy
  rw [joinWitness, Sat, sat_neg] at a
  have coords := ((members_one hp).extend hx)
  have yx := (b.bounded.absolute he.trans (coords.extend hy)).mp hyx
  have u := (sat_wk M (two x p) y _).mp (a.resolve_left (fun no => no yx))
  exact ⟨x, hx, (b.mat_local.absolute he.trans coords).mpr u⟩

theorem models_extra (t : Models M T) : TrueIn M b.extra := b.second t

def DomainFor (M : Model D) (H : Fragment) (h : D) : Prop :=
  Interior M h H ∧ Within M h b.extra

/-- Third reflection. The set z is arbitrary and fixed in advance. H may differ from
b.table. -/
theorem third (t : Models M T) (H : Fragment) (z : D) :
    ∃ h, M.mem z h ∧ b.DomainFor M H h := by
  obtain ⟨h, zh, hh, g⟩ := reflect₂_at t H z b.mat_stage (b.second t)
  refine ⟨h, zh, hh, ?_⟩
  rw [Within, extra, Scoped]
  intro p hp
  obtain ⟨x, hx, f⟩ := g p hp
  exact ⟨x, hx, (b.mat_stage.absolute hh.trans ((members_one hp).extend hx)).mpr f⟩

theorem prove_extra : Provable T b.extra := complete fun _ t => b.models_extra t

theorem consequence (t : Models M T) : Models M (S₀ b) := by
  intro C a
  cases a with
  | base c => exact t (.base c)
  | extra => exact b.models_extra t

theorem lift_proof {C : F 0} (p : Provable (S₀ b) C) : Provable T C :=
  complete fun _ t => sound (b.consequence t) p

end Basis

end SetLogic

/-! Read the rules directly from the original axioms, with no additional separation,
collection or external well-foundedness assumption. -/
namespace SetLogic

variable {D : Type} (M : Model D) {n : Nat}

def Same (x y : D) := ∀ z, M.mem z x ↔ M.mem z y

def Extensional := ∀ x y, Same M x y → x = y
def BaseExt := ∀ x y z, Same M x y → M.mem x z → M.mem y z

def SetInd (P : D → Prop) :=
  (∀ x, (∀ y, M.mem y x → P y) → P x) → ∀ x, P x

def CanSeparate (P : D → Prop) :=
  ∀ a, ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ P x

def CanCollect (P : D → D → Prop) :=
  ∀ a, (∀ x, M.mem x a → ∃ y, P x y) →
    ∃ b, ∀ x, M.mem x a → ∃ y, M.mem y b ∧ P x y

def PairBound := ∀ x y, ∃ p, M.mem x p ∧ M.mem y p
def UnionBound := ∀ x, ∃ a, ∀ y, M.mem y x → ∀ z, M.mem z y → M.mem z a

theorem sat_eqv (ρ : Fin n → D) (x y : Fin n) :
    Sat M ρ (eqv x y) ↔ Same M (ρ x) (ρ y) := by
  simp only [eqv, Sat, sat_subeq, Same]
  grind

theorem true_ext : TrueIn M ext ↔ BaseExt M := by
  simp only [TrueIn, ext, Sat, sat_imp, sat_eqv]
  rfl

theorem true_pair : TrueIn M pair ↔ PairBound M := Iff.rfl
theorem true_union : TrueIn M unionAx ↔ UnionBound M := by
  simp only [TrueIn, unionAx, Sat, sat_ball]
  rfl

theorem true_inf : TrueIn M infAx ↔ ∃ x, Infinite M x := by
  simp only [TrueIn, infAx, Sat, sat_infinite]
  rfl

theorem true_ind (A : F (n+1)) :
    TrueIn M (close (found A)) ↔ ∀ ρ, SetInd M (fun x => Sat M (cons x ρ) A) := by
  simp only [sat_close, found, Sat, sat_imp, sat_ball, sat_ren, cons_up]
  rfl

theorem true_sep (A : F (n+1)) :
    TrueIn M (close (separate A)) ↔
    ∀ ρ, CanSeparate M (fun x => Sat M (cons x ρ) A) := by
  simp only [sat_close, separate, Sat, sat_imp, sat_ball, sat_ren, cons_up]
  apply forall_congr'
  intro ρ
  unfold CanSeparate
  apply forall_congr'
  intro a
  apply exists_congr
  intro b
  change ((∀ x, M.mem x b → M.mem x a ∧ Sat M (cons x ρ) A) ∧
    (∀ x, M.mem x a → Sat M (cons x ρ) A → M.mem x b)) ↔ _
  grind

theorem true_col (A : F (n+2)) :
    TrueIn M (close (collect A)) ↔
    ∀ ρ, CanCollect M (fun x y => Sat M (cons y (cons x ρ)) A) := by
  simp only [sat_close, collect, Sat, sat_imp, sat_ball, sat_bex, sat_ren, cons_up]
  rfl

structure KPRules : Prop where
  ext : BaseExt M
  pair : PairBound M
  union : UnionBound M
  inf : ∃ x, Infinite M x
  induction {n : Nat} (A : F (n+1)) (pure : Pure A) (ρ : Fin n → D) :
    SetInd M (fun x => Sat M (cons x ρ) A)
  sep {n : Nat} (A : F (n+1)) (mat : Matrix A) (ρ : Fin n → D) :
    CanSeparate M (fun x => Sat M (cons x ρ) A)
  col {n : Nat} (A : F (n+2)) (mat : Matrix A) (ρ : Fin n → D) :
    CanCollect M (fun x y => Sat M (cons y (cons x ρ)) A)

theorem kp_rules : Models M KP ↔ KPRules M := by
  constructor
  · intro k
    exact ⟨(true_ext M).mp (k .extAx), (true_pair M).mp (k .pairAx),
      (true_union M).mp (k .union), (true_inf M).mp (k .inf),
      fun a h => (true_ind M a).mp (k (.ind a h)),
      fun a h => (true_sep M a).mp (k (.sep a h)),
      fun a h => (true_col M a).mp (k (.col a h))⟩
  · intro k C h
    cases h with
    | extAx => exact (true_ext M).mpr k.ext
    | pairAx => exact (true_pair M).mpr k.pair
    | union => exact (true_union M).mpr k.union
    | inf => exact (true_inf M).mpr k.inf
    | ind a h => exact (true_ind M a).mpr (k.induction a h)
    | sep a h => exact (true_sep M a).mpr (k.sep a h)
    | col a h => exact (true_col M a).mpr (k.col a h)

theorem Models.kp {M : Model D} (t : Models M T) : KPRules M :=
  (kp_rules M).mp (fun _ h => t (.base h))

theorem Models.kpS {M : Model D} {b : Basis} (t : Models M (S₀ b)) : KPRules M :=
  (kp_rules M).mp (fun _ h => t (.base h))

theorem KPRules.nonempty {M : Model D} (k : KPRules M) : Nonempty D :=
  let ⟨x, _⟩ := k.inf
  ⟨x⟩

/-- Truth in the model on h agrees with relativisation in the original syntax. -/
def onDomain (h : D) : Model {x : D // M.mem x h} where
  mem x y := M.mem x.val y.val
  ad x := M.ad x.val

theorem sat_domain (h : D) (ρ : Fin n → {x // M.mem x h}) (A : F n) :
    Sat (onDomain M h) ρ A ↔ Scoped M h (Subtype.val ∘ ρ) A := by
  induction A with
  | mem | nmem | ad | nad => rfl
  | and A B ih jh => rw [Sat, Scoped, ih, jh]
  | or A B ih jh => rw [Sat, Scoped, ih, jh]
  | all A ih =>
    have e (x : {x // M.mem x h}) :
        Subtype.val ∘ cons x ρ = cons x.val (Subtype.val ∘ ρ) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [Sat, Scoped, ih, e, Subtype.forall]
  | ex A ih =>
    have e (x : {x // M.mem x h}) :
        Subtype.val ∘ cons x ρ = cons x.val (Subtype.val ∘ ρ) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [Sat, Scoped, ih, e, Subtype.exists, exists_prop]

theorem true_domain (h : D) (C : F 0) :
    TrueIn (onDomain M h) C ↔ Within M h C := by
  rw [TrueIn, sat_domain, Within]
  exact iff_of_eq (congrArg (fun σ => Scoped M h σ C) (funext (fun i => Fin.elim0 i)))

end SetLogic

/-! Take the quotient by extensional equivalence only in the pure language. There is
no congruence axiom for Ad, so the argument does not extend to arbitrary sentences. -/
namespace SetLogic
variable {D E : Type} {n : Nat}

theorem pure_image {M : Model D} {N : Model E}
    (f : D → E) (surj : ∀ y, ∃ x, f x = y) (rel : ∀ x y, N.mem (f x) (f y) ↔ M.mem x y)
    (ρ : Fin n → D) {A : F n} (a : Pure A) :
    Sat N (f ∘ ρ) A ↔ Sat M ρ A := by
  have coord {k : Nat} (σ : Fin k → D) (x : D) :
      cons (f x) (f ∘ σ) = f ∘ cons x σ := by
    funext i
    cases i using Fin.cases <;> rfl
  induction a with
  | pos => exact rel _ _
  | negative => exact not_congr (rel _ _)
  | both _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | join _ _ ih jh => exact or_congr (ih ρ) (jh ρ)
  | each _ ih =>
    rw [Sat, Sat]
    constructor
    · intro h x
      exact (ih _).mp (by rw [← coord]; exact h _)
    · intro h y
      obtain ⟨x, rfl⟩ := surj y
      rw [coord]
      exact (ih _).mpr (h x)
  | some _ ih =>
    rw [Sat, Sat]
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨x, rfl⟩ := surj y
      rw [coord] at h
      exact ⟨x, (ih _).mp h⟩
    · rintro ⟨x, h⟩
      exact ⟨f x, by rw [coord]; exact (ih _).mpr h⟩

namespace Collapse
variable (M : Model D)
def elements (x : D) (y : D) := M.mem y x
abbrev Domain := {r : D → Prop // ∃ x, elements M x = r}
def proj (x : D) : Domain M := ⟨_, x, rfl⟩
noncomputable def rep (x : Domain M) : D := x.property.choose
theorem section_eq (x : Domain M) : proj M (rep M x) = x :=
  Subtype.ext x.property.choose_spec
theorem proj_surj (x : Domain M) : ∃ a, proj M a = x := ⟨_, section_eq M x⟩
theorem same_rep (x : D) : Same M (rep M (proj M x)) x :=
  fun z => iff_of_eq (congrFun (proj M x).property.choose_spec z)

def model : Model (Domain M) where
  mem x y := y.val (rep M x)
  ad _ := False

theorem faithful (e : BaseExt M) (x y : D) :
    (model M).mem (proj M x) (proj M y) ↔ M.mem x y := by
  exact ⟨e _ _ _ (same_rep M x), e _ _ _ (fun z => (same_rep M x z).symm)⟩

theorem ext (e : BaseExt M) : Extensional (model M) := by
  intro u v h
  obtain ⟨x, rfl⟩ := proj_surj M u
  obtain ⟨y, rfl⟩ := proj_surj M v
  apply Subtype.ext
  funext z
  exact propext <| (faithful M e z x).symm.trans ((h (proj M z)).trans (faithful M e z y))

theorem reads (e : BaseExt M) {A : F 0} (a : Pure A) :
    TrueIn (model M) A ↔ TrueIn M A := by
  have r := pure_image _ (proj_surj M) (faithful M e) Fin.elim0 a
  have z : proj M ∘ (Fin.elim0 : Fin 0 → D) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [z] at r
  exact r
end Collapse

theorem Pure.parameters_ok {m : Nat} (r : Ren m n) (i : Fin n) {A : F n}
    (a : Pure A) : Pure (parameters r i A) := by
  induction m with
  | zero => exact a
  | succ m ih => exact .both .pos (ih _)

theorem T.pure {C : F 0} (c : T C) : Pure C := by
  cases c with
  | base h => exact h.pure
  | reflect L A a =>
    apply Pure.closed
    exact .imp (.each (.some (.each a.pure)))
      (.some (.both (matrix_inside _ _).pure
        (.parameters_ok _ _ (Matrix.every (.some (.every (a.rename _)))).pure)))

theorem S₀.pure {b : Basis} {C : F 0} (c : S₀ b C) : Pure C := by
  cases c with
  | base h => exact h.pure
  | extra => exact b.pure_extra

theorem complete_extensional {Ax : AxSet} (base : Ax ext)
    (pure : ∀ ⦃A⦄, Ax A → Pure A) {C : F 0} (c : Pure C)
    (h : ∀ {D : Type} (M : Model D), Extensional M → Models M Ax → TrueIn M C) :
    Provable Ax C := by
  apply complete
  intro M t
  have e := (true_ext M).mp (t base)
  apply (Collapse.reads M e c).mp
  apply h _ (Collapse.ext M e)
  exact fun _ a => (Collapse.reads M e (pure a)).mpr (t a)

theorem completeT {C : F 0} (c : Pure C)
    (h : ∀ {D : Type} (M : Model D), Extensional M → Models M T → TrueIn M C) :
    Provable T C := complete_extensional (.base .extAx) (fun _ a => a.pure) c h

theorem completeKP {C : F 0} (c : Pure C)
    (h : ∀ {D : Type} (M : Model D), Extensional M → KPRules M → TrueIn M C) :
    Provable KP C :=
  complete_extensional .extAx (fun _ a => a.pure) c fun M e k => h M e ((kp_rules M).mp k)

theorem ext_domain {M : Model D} (em : Extensional M) {d : D} (tr : Transitive M d) :
    Extensional (onDomain M d) := by
  intro x y h
  apply Subtype.ext
  apply em
  intro z
  exact ⟨fun hx => (h ⟨z, tr x.property hx⟩).mp hx,
         fun hy => (h ⟨z, tr y.property hy⟩).mpr hy⟩

end SetLogic
