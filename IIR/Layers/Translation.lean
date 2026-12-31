module

public import IIR.Layers.Conservation

@[expose] public section

set_option autoImplicit false

/-! Record the higher output level needed by a carrier. Ordinary types, signatures and
signature elimination are unrestricted. -/
namespace IIR

namespace Thin

open Expr Goal

def Allowed (F : Nat → Prop) (r : Levels) :=
  (r.j ≤ r.data ∨ r.i < r.data) ∨ F r.data

def permitted (F : Nat → Prop) : Symbol → Prop
  | .fam r | .intro r | .out r | .elim r _ => Allowed F r
  | _ => True

def permittedLaw (F : Nat → Prop) : Rule → Prop
  | .out r | .elim r _ => Allowed F r
  | _ => True

/-- Use explicit syntax as the parameter. Every derivation keeps its substitutions,
universe levels and endpoints. -/
inductive Deriv (F : Nat → Prop) : Goal → Prop where
  | empty : Deriv F (.ctx [] [])
  | extend {Γ Δ A B i} :
      Deriv F (.ctx Γ Δ) → Deriv F (.tm Γ A B (.U i)) → Deriv F (.ctx (A :: Γ) (B :: Δ))
  | symCtx {Γ Δ} : Deriv F (.ctx Γ Δ) → Deriv F (.ctx Δ Γ)
  | transCtx {Γ Δ Θ} : Deriv F (.ctx Γ Δ) → Deriv F (.ctx Δ Θ) → Deriv F (.ctx Γ Θ)
  | symSub {Γ σ τ Δ} : Deriv F (.sub Γ σ τ Δ) → Deriv F (.sub Γ τ σ Δ)
  | transSub {Γ σ τ υ Δ} :
      Deriv F (.sub Γ σ τ Δ) → Deriv F (.sub Γ τ υ Δ) → Deriv F (.sub Γ σ υ Δ)
  | sym {Γ t u A} : Deriv F (.tm Γ t u A) → Deriv F (.tm Γ u t A)
  | trans {Γ t u v A} :
      Deriv F (.tm Γ t u A) → Deriv F (.tm Γ u v A) → Deriv F (.tm Γ t v A)
  | convSub {Γ Γ' σ τ Δ Δ'} :
      Deriv F (.ctx Γ Γ') → Deriv F (.ctx Δ Δ') →
      Deriv F (.sub Γ σ τ Δ) → Deriv F (.sub Γ' σ τ Δ')
  | convCtx {Γ Δ t u A} : Deriv F (.ctx Γ Δ) → Deriv F (.tm Γ t u A) → Deriv F (.tm Δ t u A)
  | conv {Γ t u A B i} :
      Deriv F (.tm Γ t u A) → Deriv F (.tm Γ A B (.U i)) → Deriv F (.tm Γ t u B)
  | terminal {Γ} : Deriv F (.ctx Γ Γ) → Deriv F (.mor Γ .nil [])
  | unique {Γ σ} : Deriv F (.mor Γ σ []) → Deriv F (.sub Γ σ .nil [])
  | identity {Γ} : Deriv F (.ctx Γ Γ) → Deriv F (.mor Γ .id Γ)
  | comp {Γ Δ Θ σ τ ρ θ} :
      Deriv F (.sub Δ σ τ Θ) → Deriv F (.sub Γ ρ θ Δ) →
      Deriv F (.sub Γ (.comp σ ρ) (.comp τ θ) Θ)
  | leftId {Γ σ Δ} : Deriv F (.mor Γ σ Δ) → Deriv F (.sub Γ (.comp .id σ) σ Δ)
  | rightId {Γ σ Δ} : Deriv F (.mor Γ σ Δ) → Deriv F (.sub Γ (.comp σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Deriv F (.mor Θ σ Ξ) → Deriv F (.mor Δ τ Θ) → Deriv F (.mor Γ ρ Δ) →
      Deriv F (.sub Γ (.comp (.comp σ τ) ρ) (.comp σ (.comp τ ρ)) Ξ)
  | wk {Γ A i} :
      Deriv F (.ty Γ A i) → Deriv F (.mor (A :: Γ) .p Γ)
  | last {Γ A i} :
      Deriv F (.ty Γ A i) → Deriv F (.has (A :: Γ) .q A.wk)
  | snoc {Γ Δ A i σ τ t u} :
      Deriv F (.ty Δ A i) → Deriv F (.sub Γ σ τ Δ) → Deriv F (.tm Γ t u (A.sub σ)) →
      Deriv F (.sub Γ (.snoc σ t) (.snoc τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Deriv F (.ty Δ A i) → Deriv F (.mor Γ σ Δ) → Deriv F (.has Γ t (A.sub σ)) →
      Deriv F (.sub Γ (.comp .p (.snoc σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Deriv F (.ty Δ A i) → Deriv F (.mor Γ σ Δ) → Deriv F (.has Γ t (A.sub σ)) →
      Deriv F (.tm Γ (.sub .q (.snoc σ t)) t (A.sub σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Deriv F (.ty Θ A i) → Deriv F (.mor Δ σ Θ) → Deriv F (.has Δ t (A.sub σ)) →
      Deriv F (.mor Γ τ Δ) →
      Deriv F (.sub Γ (.comp (.snoc σ t) τ) (.snoc (.comp σ τ) (t.sub τ)) (A :: Θ))
  | snocId {Γ A i} :
      Deriv F (.ty Γ A i) → Deriv F (.sub (A :: Γ) (.snoc .p .q) .id (A :: Γ))
  | subst {Γ Δ t u A σ τ} :
      Deriv F (.tm Δ t u A) → Deriv F (.sub Γ σ τ Δ) →
      Deriv F (.tm Γ (t.sub σ) (u.sub τ) (A.sub σ))
  | substId {Γ t A} :
      Deriv F (.has Γ t A) → Deriv F (.tm Γ (t.sub .id) t A)
  | substComp {Γ Δ Θ σ τ t A} :
      Deriv F (.has Θ t A) → Deriv F (.mor Δ σ Θ) → Deriv F (.mor Γ τ Δ) →
      Deriv F (.tm Γ ((t.sub σ).sub τ) (t.sub (.comp σ τ)) (A.sub (.comp σ τ)))
  | univ {Γ} (i : Nat) : Deriv F (.ctx Γ Γ) → Deriv F (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Deriv F (.mor Γ σ Δ) → Deriv F (.tm Γ (.sub (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Deriv F (.tm Γ A A' (.U i)) → Deriv F (.tm (A :: Γ) B B' (.U j)) →
      Deriv F (.tm Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Deriv F (.ty Δ A i) → Deriv F (.ty (A :: Δ) B j) → Deriv F (.mor Γ σ Δ) →
      Deriv F (.tm Γ (.sub (.pi A B) σ) (.pi (A.sub σ) (B.sub σ.lift)) (.U (max i j)))
  | lam {Γ A B i j t u} :
      Deriv F (.ty Γ A i) → Deriv F (.ty (A :: Γ) B j) → Deriv F (.tm (A :: Γ) t u B) →
      Deriv F (.tm Γ (.lam t) (.lam u) (.pi A B))
  | app {Γ A B f g t u} :
      Deriv F (.tm Γ f g (.pi A B)) → Deriv F (.tm Γ t u A) →
      Deriv F (.tm Γ (.app f t) (.app g u) (B.instantiate t))
  | applyLast {Γ A B f g} :
      Deriv F (.tm Γ f g (.pi A B)) → Deriv F (.tm (A :: Γ) f.applyLast g.applyLast B)
  | beta {Γ A B i j t u} :
      Deriv F (.ty Γ A i) → Deriv F (.ty (A :: Γ) B j) → Deriv F (.has (A :: Γ) t B) →
      Deriv F (.has Γ u A) → Deriv F (.tm Γ (.app (.lam t) u) (t.instantiate u) (B.instantiate u))
  | eta {Γ A B f} : Deriv F (.has Γ f (.pi A B)) →
      Deriv F (.tm Γ (.lam f.applyLast) f (.pi A B))
  | unlam {Γ A B i j t} :
      Deriv F (.ty Γ A i) → Deriv F (.ty (A :: Γ) B j) → Deriv F (.has (A :: Γ) t B) →
      Deriv F (.tm (A :: Γ) (Expr.lam t).applyLast t B)
  | lamSub {Γ Δ A B i j t σ} :
      Deriv F (.ty Δ A i) → Deriv F (.ty (A :: Δ) B j) → Deriv F (.has (A :: Δ) t B) →
      Deriv F (.mor Γ σ Δ) →
      Deriv F (.tm Γ (.sub (.lam t) σ) (.lam (t.sub σ.lift)) (.sub (.pi A B) σ))
  | appSub {Γ Δ A B f t σ} :
      Deriv F (.has Δ f (.pi A B)) → Deriv F (.has Δ t A) → Deriv F (.mor Γ σ Δ) →
      Deriv F (.tm Γ (.sub (.app f t) σ) (.app (f.sub σ) (t.sub σ)) ((B.instantiate t).sub σ))
  | declared {Γ} (s : Symbol) : permitted F s →
      Deriv F (.ctx Γ Γ) → Deriv F (.has Γ (.const s) s.type)
  | constSub {Γ Δ σ} (s : Symbol) : permitted F s →
      Deriv F (.mor Γ σ Δ) → Deriv F (.tm Γ (.sub (.const s) σ) (.const s) s.type)
  | computation {Γ} (r : Rule) : permittedLaw F r →
      Deriv F (.ctx Γ Γ) → Deriv F (r.law.goal Γ)

end Thin

end IIR

/-! Induct over every rule of the given derivation. Invoke the designated level
condition only for carrier constants and the associated computation rules. -/
namespace IIR

namespace Thin

variable {A : Type} {F : Nat → Prop}

/-- Supply the rules for constants and equations through n. No field assumes soundness
of general judgements. -/
structure Laws (F : Nat → Prop) (V : Space A) (n : Nat) : Prop where
  levels : ∀ i, i+1 ≤ n → V.Q (V.univ (i+1)) (V.univ i) (V.univ i)
  products : ∀ i j, max i j ≤ n → V.PiForm i j
  functions : ∀ i, i ≤ n → V.PiIntro i
  symbols : ∀ s : Symbol, permitted F s → s.cut ≤ n → ∀ Γ, V.Equal Γ (.const s) (.const s) s.type
  equations : ∀ r : Rule, permittedLaw F r → r.cut ≤ n → ∀ Γ, V.trueAt (r.law.goal Γ)

def Valid (F : Nat → Prop) (g : Goal) := ∃ n, ∀ {A : Type} (V : Space A) {m : Nat},
  n ≤ m → Laws F V m → V.trueAt g

variable {g h k : Goal}

theorem Valid.one (p : Valid F g)
    (f : ∀ {A : Type} (V : Space A), V.trueAt g → V.trueAt h) : Valid F h := by
  obtain ⟨n,e⟩ := p
  exact ⟨n,fun V _ z w => f V (e V z w)⟩

theorem Valid.two (p : Valid F g) (q : Valid F h)
    (f : ∀ {A : Type} (V : Space A), V.trueAt g → V.trueAt h → V.trueAt k) : Valid F k := by
  obtain ⟨n,e⟩ := p
  obtain ⟨m,b⟩ := q
  exact ⟨max n m,fun V _ z w => f V (e V (by omega) w) (b V (by omega) w)⟩

theorem Valid.three {d} (p : Valid F g) (q : Valid F h) (r : Valid F k)
    (f : ∀ {A : Type} (V : Space A), V.trueAt g → V.trueAt h → V.trueAt k → V.trueAt d) :
    Valid F d := by
  obtain ⟨n,e⟩ := p
  obtain ⟨m,b⟩ := q
  obtain ⟨l,c⟩ := r
  exact ⟨max (max n m) l,fun V _ z w =>
    f V (e V (by omega) w) (b V (by omega) w) (c V (by omega) w)⟩

theorem Valid.four {d e} (p : Valid F g) (q : Valid F h) (r : Valid F k) (s : Valid F d)
    (f : ∀ {A : Type} (V : Space A), V.trueAt g → V.trueAt h →
      V.trueAt k → V.trueAt d → V.trueAt e) : Valid F e := by
  obtain ⟨n,x⟩ := p
  obtain ⟨m,b⟩ := q
  obtain ⟨l,c⟩ := r
  obtain ⟨u,z⟩ := s
  exact ⟨max (max n m) (max l u),fun V _ v w =>
    f V (x V (by omega) w) (b V (by omega) w) (c V (by omega) w) (z V (by omega) w)⟩

open Space

theorem Deriv.sound {g : Goal} (h : Deriv F g) : Thin.Valid F g := by
  induction h with
  | empty => exact ⟨0,fun _ _ _ _ => rfl⟩
  | extend _ _ p q => exact p.two q fun _ => Space.longer
  | symCtx _ p => exact p.one fun _ => Eq.symm
  | transCtx _ _ p q => exact p.two q fun _ => Eq.trans
  | symSub _ p => exact p.one fun _ => Space.sends_rev
  | transSub _ _ p q => exact p.two q fun _ => Space.sends_chain
  | sym _ p => exact p.one fun _ => Space.Equal.reverse
  | trans _ _ p q => exact p.two q fun _ => Space.Equal.trans
  | convSub _ _ _ p q r => exact p.three q r fun _ => Space.change_sub
  | convCtx _ _ p q => exact p.two q fun _ => Space.change_ctx
  | conv _ _ p q => exact p.two q fun _ => Space.convert
  | terminal => exact ⟨0,fun V _ _ _ => V.terminal _⟩
  | unique _ p => exact p.one fun _ => Space.unique
  | identity => exact ⟨0,fun V _ _ _ => V.id _⟩
  | comp _ _ p q => exact p.two q fun _ => Space.comp
  | leftId _ p => exact p.one fun _ => Space.leftId
  | rightId _ p => exact p.one fun _ => Space.rightId
  | assoc _ _ _ p q r => exact p.three q r fun _ => Space.assoc
  | wk => exact ⟨0,fun V _ _ _ => V.projection _ _⟩
  | last => exact ⟨0,fun V _ _ _ => V.latest _ _⟩
  | snoc _ _ _ p q r => exact p.three q r fun _ => Space.snoc
  | first _ _ _ _ q r => exact q.two r fun _ => Space.takeFirst
  | second _ _ _ _ q r => exact q.two r fun _ => Space.takeLast
  | snocComp _ _ _ _ p q r s => exact p.four q r s fun _ => Space.snocComp
  | snocId => exact ⟨0,fun V _ _ _ => V.snocId _ _⟩
  | subst _ _ p q => exact p.two q fun _ => Space.replace
  | substId _ p => exact p.one fun _ => Space.substId
  | substComp _ _ _ p q r => exact p.three q r fun _ => Space.substComp
  | app _ _ p q => exact p.two q fun _ => Space.application
  | applyLast _ p => exact p.one fun _ => Space.applyLast
  | beta _ _ _ _ p _ r s => exact p.three r s fun _ => Space.beta
  | eta _ p => exact p.one fun _ => Space.eta
  | unlam _ _ _ _ _ r => exact r.one fun _ => Space.unlam
  | appSub _ _ _ p q r => exact p.three q r fun _ => Space.appSub
  | univ i => exact ⟨i+1,fun _ _ e w => university (w.levels i e)⟩
  | univSub i _ p =>
    obtain ⟨a,p⟩ := p
    exact ⟨max a (i+1),fun V _ e w =>
      Space.univSub (w.levels i (by omega)) (p V (by omega) w)⟩
  | declared s v => exact ⟨s.cut,fun _ _ e w => w.symbols s v e _⟩
  | constSub s v _ p =>
    obtain ⟨a,p⟩ := p
    exact ⟨max a s.cut,fun V _ e w =>
      Space.constSub (w.symbols s v (by omega) _) (p V (by omega) w)⟩
  | computation r v => exact ⟨r.cut,fun _ _ e w => w.equations r v e _⟩
  | @pi _ _ _ _ _ i j _ _ p q =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    exact ⟨max a (max b (max i j)),fun V _ e w =>
      form (w.products i j (by omega))
        (p V (by omega) w) (q V (by omega) w)⟩
  | @piSub _ _ _ _ i j _ _ _ _ p q r =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    exact ⟨max a (max b (max c (max i j))),fun V _ e w =>
      Space.piSub (w.products i j (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)⟩
  | @lam _ _ _ i j _ _ _ _ _ p q r =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    exact ⟨max a (max b (max c (max i j))),fun V _ e w =>
      Space.abstract (w.products i j (by omega)) (w.functions _ (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)⟩
  | @lamSub _ _ _ _ i j _ _ _ _ _ _ p q r s =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    obtain ⟨d,s⟩ := s
    exact ⟨max a (max b (max c (max d (max i j)))),fun V _ e w =>
      Space.lamSub (Space.abstract (w.products i j (by omega)) (w.functions _ (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)) (s V (by omega) w)⟩

end Thin

end IIR

/-! In a bounded counter, row zero records a witness for the starting time. Successor
rows record response times with actual predecessors. Unions of counters preserve the
witnesses already recorded. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {u : Scope D X} {F : Operator (Digits M w)}
    {P : Predicate (Digits M w) → Predicate (Digits M w) → Prop}
    {f : Frame M w} {G H R : D} {k l : Digits M w}

def Stamp (f : Frame M w) (H : D) (k : Digits M w) (j : D) :=
  ∃ l, f.succ k = l ∧ Thin.Row f H l j

theorem stamp (f : Frame M w) (H : D) (k : Digits M w) (j : D) :
    Stamp f H k j ↔ Thin.Row f H (f.succ k) j :=
  ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

def Charge (f : Frame M w) (F : Operator (Digits M w))
    (P : Predicate (Digits M w) → Predicate (Digits M w) → Prop) (H i j : D) :=
  Thin.Hit f H f.zero fun R => Record M F R j ∧ P (Prior M R i) (Prior M R j)

def Unit (f : Frame M w) (F : Operator (Digits M w))
    (P : Predicate (Digits M w) → Predicate (Digits M w) → Prop) (b H : D)
    (k : Digits M w) (j : D) :=
  Origin.Ordinal M j ∧ ((k = f.zero ∧ j = b) ∨
    ∃ l, f.succ l = k ∧ ∃ i, M.mem i j ∧ Stamp f H l i ∧ Charge f F P H i j)

def Tape (f : Frame M w) (F : Operator (Digits M w))
    (P : Predicate (Digits M w) → Predicate (Digits M w) → Prop) (b H : D) :=
  ∀ k j, Stamp f H k j → Unit f F P b H k j

def Trace (f : Frame M w) (F : Operator (Digits M w))
    (P : Predicate (Digits M w) → Predicate (Digits M w) → Prop) (b : D)
    (k : Digits M w) (H : D) :=
  Tape f F P b H ∧ ∃ j, Stamp f H k j

variable (f) {h i₀ j₀ : X → D} {k₀ : X → Digits M w}

theorem stampE (a : u.available h) (e : u.available (fun x => (k₀ x).val))
    (q : u.available j₀) :
    Express M .bounded u (fun x => Stamp f (h x) (k₀ x) (j₀ x)) := by
  unfold Stamp
  apply Express.bex
  apply Express.and
  · exact f.succ_expr (Scope.extend_prev _ e) (Scope.extend_last _ _)
  apply Thin.row_exp f
  · exact Scope.extend_prev _ a
  · exact Scope.extend_last _ _
  · exact Scope.extend_prev _ q

variable (e : Bounded M w F) (v : Condition M w P)
include e v

theorem chargeE (a : u.available h) (g : u.available i₀) (q : u.available j₀) :
    Express M .bounded u (fun x => Charge f F P (h x) (i₀ x) (j₀ x)) := by
  unfold Charge
  apply Thin.hit_exp f a (Scope.const _ _)
  apply Express.and
  · exact recordE f.ext e (Scope.extend_last _ _) (Scope.extend_prev _ q)
  exact v (priorE f.ext (Scope.extend_last _ _) (Scope.extend_prev _ g))
    (priorE f.ext (Scope.extend_last _ _) (Scope.extend_prev _ q))

theorem unitE (b : D) (a : u.available h) (g : u.available (fun x => (k₀ x).val))
    (q : u.available j₀) :
    Express M .bounded u (fun x => Unit f F P b (h x) (k₀ x) (j₀ x)) := by
  letI := f.kp.nonempty
  unfold Unit
  apply Express.and (ordinalE f.ext q)
  apply Express.or
  · exact (f.zero_expr (v := k₀) g).and (Express.eq f.ext q (Scope.const _ _))
  apply Express.bex
  apply Express.and
  · exact f.succ_expr (Scope.extend_last _ _) (Scope.extend_prev _ g)
  apply Express.some (Scope.extend_prev _ q)
  apply Express.and
  · exact stampE f (Scope.extend_prev _ (Scope.extend_prev _ a))
      (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
  exact chargeE f e v (Scope.extend_prev _ (Scope.extend_prev _ a)) (Scope.extend_last _ _)
    (Scope.extend_prev _ (Scope.extend_prev _ q))

theorem tapeE (b : D) (a : u.available h) :
    Express M .bounded u (fun x => Tape f F P b (h x)) := by
  have z : Express M .bounded u (fun x => ∀ k, ∀ l, f.succ k = l →
      ¬ Thin.Hit f (h x) l (fun j => ¬ Unit f F P b (h x) k j)) := by
    apply Express.ball
    apply Express.ball
    apply Express.imp
    · exact f.succ_expr (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
    apply Express.not
    apply Thin.hit_exp f (Scope.extend_prev _ (Scope.extend_prev _ a)) (Scope.extend_last _ _)
    apply Express.not
    apply unitE f e v b
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ a))
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _))
    · exact Scope.extend_last _ _
  apply z.transport
  intro x
  refine ⟨?_,?_⟩
  · rintro p k j ⟨l,g,t⟩
    exact Classical.byContradiction fun n => p k l g ⟨j,t,n⟩
  rintro p k l g ⟨j,t,n⟩
  exact n (p k j ⟨l,g,t⟩)

theorem traceE (b : D) (a : u.available h) (g : u.available (fun x => (k₀ x).val)) :
    Express M .bounded u (fun x => Trace f F P b (k₀ x) (h x)) := by
  apply Express.and (tapeE f e v b a)
  have z : Express M .bounded u (fun x => ∃ l, f.succ (k₀ x) = l ∧ Thin.AtIndex f (h x) l) := by
    apply Express.bex
    apply Express.and
    · exact f.succ_expr (Scope.extend_prev _ g) (Scope.extend_last _ _)
    exact Thin.index_exp f (Scope.extend_prev _ a) (Scope.extend_last _ _)
  refine z.transport fun _ => ⟨?_,?_⟩
  · rintro ⟨l,t,j,x⟩
    exact ⟨j,l,t,x⟩
  rintro ⟨j,l,t,x⟩
  exact ⟨l,t,j,x⟩

end Slice

end
end IIR.Reduce

/-! Construct a history inside the ambient model for any internal length, even a
nonstandard one. The chosen transition need succeed only on the actual preceding
segment. No infinite external sequence or uniqueness at a given index is required. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {u : Scope D X} {F : Operator (Digits M w)}
    {P : Predicate (Digits M w) → Predicate (Digits M w) → Prop}
    {f : Frame M w} {G H R : D} {k l : Digits M w}

theorem Unit.raise (v : Unit f F P b G k j) (t : Seven.Graph.sub M.mem G H) :
    Unit f F P b H k j := by
  refine ⟨v.1,v.2.imp_right ?_⟩
  rintro ⟨l,s,i,o,⟨x,a,z⟩,S,w,p⟩
  exact ⟨l,s,i,o,⟨x,a,t _ z⟩,S,t _ w,p⟩

theorem Tape.add (v : Tape f F P b H) (z : Unit f F P b H k i) :
    ∃ G, Trace f F P b k G := by
  obtain ⟨G,p⟩ := f.plus (f.pair (f.succ k).val i) H
  have t : Seven.Graph.sub M.mem H G := fun _ y => (p _).mpr (.inl y)
  refine ⟨G,?_,i,(stamp ..).mpr ((p _).mpr (.inr rfl))⟩
  intro l j q
  rcases (p _).mp ((stamp ..).mp q) with g|g
  · exact (v l j ((stamp ..).mpr g)).raise t
  obtain ⟨a,rfl⟩ := f.inject g
  obtain rfl := f.succ_inj (Subtype.ext a)
  exact z.raise t

theorem Tape.store (v : Tape f F P b H) (R : D) :
    ∃ G, Tape f F P b G ∧ Seven.Graph.sub M.mem H G ∧ Thin.Row f G f.zero R := by
  obtain ⟨G,p⟩ := f.plus (f.pair f.zero.val R) H
  have t : Seven.Graph.sub M.mem H G := fun _ y => (p _).mpr (.inl y)
  refine ⟨G,?_,t,(p _).mpr (.inr rfl)⟩
  intro l j q
  rcases (p _).mp ((stamp ..).mp q) with g|g
  · exact (v l j ((stamp ..).mpr g)).raise t
  exact (f.succ_ne_zero l (Subtype.ext (f.inject g).1)).elim

def Later (M : Model D) {w : D} (F : Operator (Digits M w))
    (P : Predicate (Digits M w) → Predicate (Digits M w) → Prop) :=
  ∀ i, Origin.Ordinal M i → ∃ j, M.mem i j ∧ Origin.Ordinal M j ∧ P (U M F i) (U M F j)

theorem next (e : Bounded M w F) (t : Later M F P) (a : Trace f F P b k H) :
    ∃ G, Trace f F P b (f.succ k) G := by
  obtain ⟨h,i,z⟩ := a
  obtain ⟨j,u,o,p⟩ := t _ (h _ _ z).1
  obtain ⟨R,r⟩ := e.records f j o
  obtain ⟨G,v,c,w⟩ := h.store R
  have s : Stamp f G k i := (stamp ..).mpr (c _ ((stamp ..).mp z))
  rw [← r.prior f o,← (r.below o u).prior f (o.lower u)] at p
  exact v.add (i := j) ⟨o,.inr ⟨k,rfl,i,u,s,R,w,r,p⟩⟩

variable (f) (e : Bounded M w F) (v : Condition M w P) (t : Later M F P)
include e v t
theorem each (h : Origin.Ordinal M b) :
    ∀ k, ∃ G, Trace f F P b k G := by
  letI := f.kp.nonempty
  have p : Express M .unbounded (Scope.one Subtype.val)
      (fun k => ∃ G, Trace f F P b k G) := by
    apply Express.ex
    exact (traceE f e v b (k₀ := Prod.fst) (Scope.extend_last _ _)
      (Scope.extend_prev _ (Scope.only _))).pure
  apply f.induction p
  · have g : Tape f F P b f.zero.val := fun _ _ x => (f.emp _ ((stamp ..).mp x)).elim
    exact g.add (i := b) ⟨h,.inl ⟨rfl,rfl⟩⟩
  rintro k ⟨G,u⟩
  exact next e t u

def Total (f : Frame M w) (G : D) :=
  ∀ k, ∃ i, Stamp f G k i

theorem global (h : Origin.Ordinal M b) :
    ∃ H, Tape f F P b H ∧ Total f H := by
  have q : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun p => Trace f F P b p.1 p.2) :=
    traceE f e v b (k₀ := Prod.fst) (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _))
  obtain ⟨B,g⟩ := Express.collect (p := Trace f F P b) q f.kp (each f e v t h)
  have w : Express M .bounded (Scope.one Subtype.val)
      (fun x : Digits M B => Tape f F P b x.val) :=
    tapeE f e v b (Scope.only _)
  obtain ⟨A,u,c⟩ := w.sep f.kp
  obtain ⟨H,l⟩ := Thin.united f.kp A
  refine ⟨H,?_,?_⟩
  · intro k j x
    obtain ⟨G,p,r⟩ := (l _).mp ((stamp ..).mp x)
    have z := (c ⟨G,u _ p⟩).mp p
    exact (z k j ((stamp ..).mpr r)).raise fun _ m => (l _).mpr ⟨G,p,m⟩
  · intro k
    obtain ⟨G,p,r,i,j⟩ := g k
    exact ⟨i,(stamp ..).mpr ((l _).mpr ⟨G,(c ⟨G,p⟩).mpr r,(stamp ..).mp j⟩)⟩

end Slice

end
end IIR.Reduce

/-! In the union of possibly multivalued histories, take the supremum of the least
responses at each step. This uses neither unbounded separation in the model nor a
choice function. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {u : Scope D X} {F : Operator (Digits M w)}
    {P : Predicate (Digits M w) → Predicate (Digits M w) → Prop}
    {f : Frame M w} {G H R : D} {k l : Digits M w}

def Below (f : Frame M w) (H : D) (k : Digits M w) (i : D) :=
  ∀ j, Stamp f H k j → M.mem i j

def Starts (f : Frame M w) (H i : D) := ∃ k, Below f H k i

variable (f H)

theorem cut (z : Total f H) :
    ∃ c, ∀ i, M.mem i c ↔ Starts f H i := by
  obtain ⟨T,t⟩ := Thin.along_set f H
  have e : Express M .bounded (Scope.one Subtype.val)
      (fun x : Digits M T => ∃ k, ∃ l, f.succ k = l ∧
        ¬ Thin.Hit f H l (fun j => ¬ M.mem x.val j)) := by
    apply Express.bex
    apply Express.bex
    apply Express.and
    · exact f.succ_expr (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
    apply Express.not
    apply Thin.hit_exp f (Scope.const _ _) (Scope.extend_last _ _)
    apply Express.not
    exact Express.mem (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))))
      (Scope.extend_last _ _)
  obtain ⟨c,u,l⟩ := e.sep f.kp
  refine ⟨c,fun i => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨k,_,rfl,q⟩ := (l ⟨i,u _ h⟩).mp h
    exact ⟨k,fun j m => Classical.byContradiction fun n => q ⟨j,(stamp ..).mp m,n⟩⟩
  rintro ⟨k,y⟩
  obtain ⟨j,r⟩ := z k
  have m := (t i).mpr ⟨_,j,(stamp ..).mp r,y j r⟩
  refine (l ⟨i,m⟩).mpr ⟨k,_,rfl,?_⟩
  rintro ⟨a,q,n⟩
  exact n (y a ((stamp ..).mpr q))

theorem first (z : Total f H) (k) :
    ∃ i, Stamp f H k i ∧ ∀ j, M.mem j i → ¬ Stamp f H k j := by
  have b : Express M .bounded (Scope.one id) (fun j => ¬ Stamp f H k j) :=
    (stampE f (k₀ := fun _ => k) (Scope.const _ _) (Scope.const _ _) (Scope.only _)).not
  apply Classical.byContradiction
  intro v
  have all := b.induction f.kp (fun i ih p => v ⟨i,p,ih⟩)
  obtain ⟨i,m⟩ := z k
  exact all i m

variable {f H}

theorem Tape.back (t : Tape f F P b H) (s : Stamp f H (f.succ k) j) :
    ∃ i, Stamp f H k i ∧ M.mem i j ∧ P (U M F i) (U M F j) := by
  obtain ⟨o,v|⟨l,p,i,r,g,R,_,m,n⟩⟩ := t _ _ s
  · exact (f.succ_ne_zero k v.1).elim
  obtain rfl := f.succ_inj p
  rw [(m.below o r).prior f (o.lower r),m.prior f o] at n
  exact ⟨i,g,r,n⟩

variable (t : Tape f F P b H) (z : Total f H)
include t z
theorem nextCut (k) : ∃ i, Stamp f H k i ∧ Below f H (f.succ k) i := by
  obtain ⟨i,m,q⟩ := first f H z k
  refine ⟨i,m,?_⟩
  intro j a
  obtain ⟨u,p,e,_⟩ := t.back a
  rcases Origin.compare f.kp f.ext _ _ (t _ _ m).1 (t _ _ p).1 with w|rfl|w
  · exact (t _ _ a).1.1 _ e _ w
  · exact e
  · exact (q _ w p).elim

theorem foundation : Starts f H b := by
  obtain ⟨i,m,u⟩ := nextCut t z f.zero
  obtain ⟨_,h|⟨l,p,_⟩⟩ := t _ _ m
  · exact ⟨_,h.2 ▸ u⟩
  · exact (f.succ_ne_zero l p).elim

theorem sorted (v : ∀ i, M.mem i c ↔ Starts f H i) : Origin.Ordinal M c := by
  have l (i) (m : M.mem i c) : ∃ k, Below f H k i := (v i).mp m
  constructor
  · intro i p j h
    obtain ⟨k,g⟩ := l i p
    exact (v j).mpr ⟨k,fun x m => (t _ _ m).1.1 _ (g x m) _ h⟩
  intro i p
  obtain ⟨k,g⟩ := l i p
  obtain ⟨x,m⟩ := z k
  exact ((t _ _ m).1.lower (g x m)).1

theorem level (v : ∀ i, M.mem i c ↔ Starts f H i) :
    ∀ i, M.mem i c → ∃ j, M.mem j c ∧ M.mem i j ∧
      ∃ u, M.mem i u ∧ M.mem u j ∧ P (U M F u) (U M F j) := by
  intro i h
  obtain ⟨k,u⟩ := (v i).mp h
  obtain ⟨j,m,l⟩ := nextCut t z (f.succ k)
  obtain ⟨r,a,e,p⟩ := t.back m
  exact ⟨j,(v j).mpr ⟨_,l⟩,(t _ _ m).1.1 _ e _ (u _ a),r,u _ a,e,p⟩

omit t z in
theorem closure (f : Frame M w) (e : Bounded M w F) (v : Condition M w P)
    (s : Later M F P) (o : Origin.Ordinal M b) :
    ∃ c, Origin.Ordinal M c ∧ M.mem b c ∧ ∀ i, M.mem i c →
      ∃ u, M.mem i u ∧ ∃ j, M.mem u j ∧ M.mem j c ∧ P (U M F u) (U M F j) := by
  obtain ⟨H,g,a⟩ := global f e v s o
  obtain ⟨c,q⟩ := cut f H a
  refine ⟨c,sorted g a q,(q b).mpr (foundation g a),?_⟩
  intro i h
  obtain ⟨j,p,_,u,r,y,m⟩ := level g a q i h
  exact ⟨u,r,j,y,p,m⟩

end Slice

end
end IIR.Reduce

/-! Consider just the recursive fields reached at this key and the next signatures
that can actually be computed. A common support below the limit for all successful
branches recovers the full payload in use. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {F : Operator (Digits M w)}
    {P : Predicate (Digits M w) → Predicate (Digits M w) → Prop}
    {f : Frame M w} {G H R : D} {k l : Digits M w}

variable {p : Key (Digits M w)} {P₀ P₁ : Predicate (Digits M w) → Prop}
    {z x y t : Digits M w}

variable (u : Origin.Limit M c)
include u

theorem digit (r : Run M w m) (k : Digits M w) : Compact r c (fun S => S k) where
  up j i := r.later (u.1.lower j) i
  early h := by
    rcases (r.row u.1 k).mp h with p|⟨i,l,v⟩
    · obtain ⟨j,g⟩ := u.2.1
      exact ⟨j,g,.inl p⟩
    obtain ⟨j,g,t⟩ := u.2.2 i l
    exact ⟨j,g,(r.row (u.1.lower g) k).mpr (.inr ⟨i,t,v⟩)⟩

variable (g : r.rules = base m (rules m))
include g

end Slice

end
end IIR.Reduce

/-! At the height of any transitive KP domain, a carrier code appears exactly when a
strictly earlier limit segment preserves the original responses and bounds each
recursive branch reached there. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {r₁ : Run M w (machine f)}

theorem alg (g : r₁.rules = base (machine f) (rules (machine f))) :
    FiniteRules (machine f) r₁.rules := by
  rw [g]
  exact FiniteRules.base (Arithmetic.finite _)

end Slice

end
end IIR.Reduce
