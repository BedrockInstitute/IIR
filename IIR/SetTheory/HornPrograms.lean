module

public import IIR.SetTheory.FiniteTables

@[expose] public section

set_option autoImplicit false

/-! Terms of the finite rules consist of the empty set, binary nodes and local
variables. A bounds assignments and intermediate values. In any model, repeated
variables are interpreted by mutual inclusion. -/
namespace SetLogic.Horn
open Seven Seven.Expr
variable {D : Type} {m : D → D → Prop} {k n : Nat}

inductive Pat (k : Nat) where
  | var : Fin k → Pat k
  | nil : Pat k
  | join : Pat k → Pat k → Pat k
  deriving DecidableEq

abbrev Word := Pat 0

def eval (v : Fin k → Word) : Pat k → Word
  | .var i => v i
  | .nil => .nil
  | .join s t => .join (eval v s) (eval v t)

structure Clause where
  arity : Nat
  out : Pat arity
  args : List (Pat arity)

abbrev Program := List Clause

inductive Generated (P : Program) : Word → Prop where
  | byRule (r : Clause) (hr : r ∈ P) (v : Fin r.arity → Word)
      (h : ∀ u ∈ r.args, Generated P (eval v u)) :
      Generated P (eval v r.out)

def fits (m : D → D → Prop) (A : D) (v : Fin k → D) (x : D) : Pat k → Prop
  | .var i => Graph.same m x (v i)
  | .nil => Graph.empty m x
  | .join s t => Graph.someIn m A fun y => Graph.someIn m A fun z =>
      Graph.ordered m x y z ∧ fits m A v y s ∧ fits m A v z t

def pattern : {n : Nat} → Fin n → Ren k n → Fin n → Pat k → Expr n
  | _, _, v, x, .var i => same x (v i)
  | _, _, _, x, .nil => empty x
  | _, A, v, x, .join s t => ex₂ A fun y z g =>
      conj (ordered (g x) y z) (conj (pattern (g A) (g ∘ v) y s) (pattern (g A) (g ∘ v) z t))

variable (M : Model D) (ρ : Fin n → D)

@[simp] theorem cons_comp {S : Type} {n : Nat} (d : D) (σ : Fin n → D) (f : S → Fin n) :
    cons d σ ∘ (Fin.succ ∘ f) = σ ∘ f := rfl

@[simp] theorem holds_pattern (A : Fin n) (v : Ren k n) (x : Fin n) (p : Pat k) :
    Holds M ρ (pattern A v x p) ↔ fits M.mem (ρ A) (ρ ∘ v) (ρ x) p := by
  induction p generalizing n with
  | var => simp [pattern, fits]
  | nil => simp [pattern, fits]
  | join s t hs ht =>
    simp only [pattern, ex₂, ex₁, holds_some, cons_succ, holds_conj, holds_ordered,
      Function.comp_apply, cons_zero, ht, hs, fits, Graph.someIn]
    rfl

end SetLogic.Horn

/-! Bind a fixed number of existential witnesses at once, all in A. Variable
occurrences in the syntax account for repetitions. -/
namespace SetLogic.Horn
open Seven Seven.Expr
variable {D : Type} {k n : Nat}

def chooseVars : (k : Nat) → {n : Nat} → Fin n →
    ((t : Nat) → Ren n t → Ren k t → Expr t) → Expr n
  | 0, n, _, K => K n id Fin.elim0
  | k+1, _, A, K => ex₁ A fun x f =>
      chooseVars k (f A) fun t g v => K t (g ∘ f) (cons (g x) v)

def EnvIn (m : D → D → Prop) (A : D) (v : Fin k → D) := ∀ i, m (v i) A

theorem env_nil (m : D → D → Prop) (A : D) (v : Fin 0 → D) : EnvIn m A v :=
  fun i => Fin.elim0 i

theorem cons_env {m : D → D → Prop} {A d : D} {v : Fin k → D} :
    EnvIn m A (cons d v) ↔ m d A ∧ EnvIn m A v := by
  constructor
  · intro h
    exact ⟨h 0, fun i => h i.succ⟩
  · rintro ⟨hd,hv⟩ i
    cases i using Fin.cases with
    | zero => exact hd
    | succ i => exact hv i

theorem cons_map {S : Type} (f : S → D) (d : S) (v : Fin k → S) :
    f ∘ cons d v = cons (f d) (f ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem cons_eta (v : Fin (k+1) → D) : cons (v 0) (v ∘ Fin.succ) = v := by
  funext i
  cases i using Fin.cases <;> rfl

theorem exists_succ {m : D → D → Prop} {A : D} {P : (Fin (k+1) → D) → Prop} :
    (∃ d, m d A ∧ ∃ v, EnvIn m A v ∧ P (cons d v)) ↔
    ∃ v, EnvIn m A v ∧ P v := by
  constructor
  · rintro ⟨d, hd, v, hv, h⟩
    exact ⟨cons d v, cons_env.mpr ⟨hd,hv⟩, h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v 0, hv 0, v ∘ Fin.succ, fun i => hv i.succ, by rw [cons_eta]; exact h⟩

theorem holds_choose (M : Model D) (ρ : Fin n → D) (A : Fin n)
    (K : (t : Nat) → Ren n t → Ren k t → Expr t)
    (P : (Fin n → D) → (Fin k → D) → Prop)
    (rule : ∀ t (σ : Fin t → D) f v, Holds M σ (K t f v) ↔ P (σ ∘ f) (σ ∘ v)) :
    Holds M ρ (chooseVars k A K) ↔ ∃ v, EnvIn M.mem (ρ A) v ∧ P ρ v := by
  induction k generalizing n with
  | zero =>
    rw [chooseVars, rule]
    constructor
    · intro h
      exact ⟨ρ ∘ Fin.elim0, env_nil _ _ _, h⟩
    · rintro ⟨v, _, h⟩
      have hv : ρ ∘ (Fin.elim0 : Ren 0 n) = v := funext fun i => Fin.elim0 i
      rw [hv]
      exact h
  | succ k ih =>
    rw [chooseVars, ex₁, holds_some, ← exists_succ]
    apply exists_congr
    intro d
    apply and_congr_right
    intro _
    exact ih (cons d ρ) A.succ _ (fun τ v => P (τ ∘ Fin.succ) (cons (τ 0) v))
      (fun t σ f v => by rw [rule, cons_map]; rfl)

end SetLogic.Horn

/-! Compile to one bounded verification formula of KP. A contains data and constructed
terms, and R contains rows with witnesses of descent. Look up only immediate
dependencies in R and carry an actual membership fact at every step. -/

namespace SetLogic.Horn
open Seven Seven.Expr
variable {D : Type} {n k : Nat}

namespace Rel
variable (m : D → D → Prop) (A R : D)

/-- Check decomposition as the empty set or an ordered pair only for data in the
table. Arbitrary objects of D need not represent words. -/
def data : Prop := Graph.allIn m A fun x => Graph.empty m x ∨
  Graph.someIn m A fun y => Graph.someIn m A fun z => Graph.ordered m x y z

def row (x h : D) : Prop := Graph.someIn m R fun r => Graph.ordered m r x h

def demand (h : D) (v : Fin k → D) (p : Pat k) : Prop :=
  Graph.someIn m A fun y => Graph.someIn m h fun b =>
    fits m A v y p ∧ row m R y b

def useClause (x h : D) (c : Clause) : Prop :=
  ∃ v, EnvIn m A v ∧ fits m A v x c.out ∧ ∀ p ∈ c.args, demand m A R h v p

def progress (P : Program) (x h : D) : Prop := ∃ c ∈ P, useClause m A R x h c

def line (P : Program) (r : D) : Prop :=
  Graph.someIn m r fun b => Graph.someIn m b fun h => Graph.someIn m A fun x =>
    Graph.ordered m r x h ∧ progress m A R P x h

def verify (P : Program) : Prop := data m A ∧ Graph.allIn m R (line m A R P)

def hit (t : Word) : Prop :=
  Graph.someIn m R fun r => Graph.someIn m r fun b => Graph.someIn m b fun h =>
    Graph.someIn m A fun x => Graph.ordered m r x h ∧ fits m A Fin.elim0 x t

def certificate (P : Program) (t : Word) : Prop := verify m A R P ∧ hit m A R t

end Rel

namespace Form

def data (A : Fin n) : Expr n := all₁ A fun x f => disj (empty x)
  (ex₂ (f A) fun y z g => ordered (g x) y z)

def row (R x h : Fin n) : Expr n := ex₁ R fun r f => ordered r (f x) (f h)

def demand (A R h : Fin n) (v : Ren k n) (p : Pat k) : Expr n :=
  ex₁ A fun y f => ex₁ (f h) fun b g =>
    conj (pattern (g (f A)) (g ∘ f ∘ v) (g y) p) (row (g (f R)) (g y) b)

def demands (A R h : Fin n) (v : Ren k n) : List (Pat k) → Expr n
  | [] => same h h
  | p :: ps => conj (demand A R h v p) (demands A R h v ps)

def useClause (A R x h : Fin n) (c : Clause) : Expr n :=
  chooseVars c.arity A fun _ f v =>
    conj (pattern (f A) v (f x) c.out) (demands (f A) (f R) (f h) v c.args)

def progress (A R x h : Fin n) : Program → Expr n
  | [] => conj (mem h h) (nmem h h)
  | c :: P => disj (useClause A R x h c) (progress A R x h P)

def line (A R r : Fin n) (P : Program) : Expr n :=
  exUnion r fun h f => ex₁ (f A) fun x g =>
    conj (ordered (g (f r)) x (g h)) (progress (g (f A)) (g (f R)) x (g h) P)

def verify (A R : Fin n) (P : Program) : Expr n :=
  conj (data A) (all₁ R fun r f => line (f A) (f R) r P)

def hit (A R : Fin n) (t : Word) : Expr n :=
  ex₁ R fun r f => exUnion r fun h g => ex₁ (g (f A)) fun x i =>
    conj (ordered (i (g r)) x (i h)) (pattern (i (g (f A))) Fin.elim0 x t)

def certificate (A R : Fin n) (P : Program) (t : Word) : Expr n :=
  conj (verify A R P) (hit A R t)

def success (P : Program) (t : Word) : F 0 := .ex (.ex (certificate 1 0 P t).form)
theorem pure_success (P : Program) (t : Word) : Pure (success P t) :=
  .some (.some (certificate 1 0 P t).cert.pure)

end Form

end SetLogic.Horn

/-! Verify the formulas in the table one at a time. The shapes t and P are fixed
externally, while the certificate and its rows belong to an arbitrary D. -/
namespace SetLogic.Horn
open Seven Seven.Expr
variable {D : Type} {n k : Nat} (M : Model D) (ρ : Fin n → D)

@[simp] theorem holds_data (A : Fin n) :
    Holds M ρ (Form.data A) ↔ Rel.data M.mem (ρ A) := by
  simp [Form.data, all₁, ex₂, ex₁, Rel.data, Graph.allIn, Graph.someIn]
  rfl

@[simp] theorem holds_row (R x h : Fin n) :
    Holds M ρ (Form.row R x h) ↔ Rel.row M.mem (ρ R) (ρ x) (ρ h) := by
  simp [Form.row, ex₁, Rel.row, Graph.someIn]

@[simp] theorem holds_demand (A R h : Fin n) (v : Ren k n) (p : Pat k) :
    Holds M ρ (Form.demand A R h v p) ↔ Rel.demand M.mem (ρ A) (ρ R) (ρ h) (ρ ∘ v) p := by
  simp [Form.demand, ex₁, Rel.demand, Graph.someIn]
  rfl

@[simp] theorem holds_demands (A R h : Fin n) (v : Ren k n) (ps : List (Pat k)) :
    Holds M ρ (Form.demands A R h v ps) ↔
    ∀ p ∈ ps, Rel.demand M.mem (ρ A) (ρ R) (ρ h) (ρ ∘ v) p := by
  induction ps with
  | nil => simp [Form.demands, Graph.same.refl]
  | cons p ps ih => simp [Form.demands, ih]

@[simp] theorem holds_useClause (A R x h : Fin n) (c : Clause) :
    Holds M ρ (Form.useClause A R x h c) ↔ Rel.useClause M.mem (ρ A) (ρ R) (ρ x) (ρ h) c := by
  unfold Form.useClause Rel.useClause
  apply holds_choose M ρ A _
    (fun σ v => fits M.mem (σ A) v (σ x) c.out ∧
      ∀ p ∈ c.args, Rel.demand M.mem (σ A) (σ R) (σ h) v p)
  intro t σ f v
  simp

@[simp] theorem holds_progress (A R x h : Fin n) (P : Program) :
    Holds M ρ (Form.progress A R x h P) ↔ Rel.progress M.mem (ρ A) (ρ R) P (ρ x) (ρ h) := by
  unfold Rel.progress
  induction P <;> simp [Form.progress, *]

@[simp] theorem holds_line (A R r : Fin n) (P : Program) :
    Holds M ρ (Form.line A R r P) ↔ Rel.line M.mem (ρ A) (ρ R) P (ρ r) := by
  simp [Form.line, exUnion, ex₁, Rel.line, Graph.someIn]
  rfl

@[simp] theorem holds_verify (A R : Fin n) (P : Program) :
    Holds M ρ (Form.verify A R P) ↔ Rel.verify M.mem (ρ A) (ρ R) P := by
  simp [Form.verify, all₁, Rel.verify, Graph.allIn]

@[simp] theorem empty_map (σ : Fin n → D) : σ ∘ (Fin.elim0 : Ren 0 n) = Fin.elim0 :=
  funext fun i => Fin.elim0 i

@[simp] theorem holds_hit (A R : Fin n) (t : Word) :
    Holds M ρ (Form.hit A R t) ↔ Rel.hit M.mem (ρ A) (ρ R) t := by
  simp [Form.hit, exUnion, ex₁, Rel.hit, Graph.someIn]
  rfl

@[simp] theorem holds_certificate (A R : Fin n) (P : Program) (t : Word) :
    Holds M ρ (Form.certificate A R P t) ↔ Rel.certificate M.mem (ρ A) (ρ R) P t := by
  simp [Form.certificate, Rel.certificate]

theorem true_success (P : Program) (t : Word) :
    TrueIn M (Form.success P t) ↔ ∃ A R, Rel.certificate M.mem A R P t := by
  simp only [TrueIn, Form.success, Sat]
  apply exists_congr
  intro a
  apply exists_congr
  intro r
  exact holds_certificate M (cons r (cons a Fin.elim0)) 1 0 P t

end SetLogic.Horn

/-! Three tools obtained by induction on the given finite pure formula in any KP
model. Restricting substitution to pure formulas avoids an extensionality assumption
on the auxiliary predicate ad. -/
namespace SetLogic.Horn
open Seven Seven.Graph
variable {D : Type} {M : Model D} {n : Nat} {ρ σ : Fin n → D}

theorem agree_cons {m : D → D → Prop} (h : ∀ i, same m (ρ i) (σ i)) (x : D) :
    ∀ i, same m (cons x ρ i) (cons x σ i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact same.refl _ _
  | succ i => exact h i

theorem pure_congr (E : LeftSubst M.mem) {B : F n} (b : Pure B)
    (h : ∀ i, same M.mem (ρ i) (σ i)) : Sat M ρ B ↔ Sat M σ B := by
  induction b with
  | @pos _ x y => exact ((h x).left E).trans (h y).right
  | @negative _ x y => exact not_congr (((h x).left E).trans (h y).right)
  | both _ _ a c => exact and_congr (a h) (c h)
  | join _ _ a c => exact or_congr (a h) (c h)
  | each _ a => exact forall_congr' fun x => a (agree_cons h x)
  | some _ a => exact exists_congr fun x => a (agree_cons h x)

theorem kp_induction (H : Models M KP) {B : F (n+1)} (b : Pure B) (ρ : Fin n → D)
    (step : ∀ x, (∀ y, M.mem y x → Sat M (cons y ρ) B) → Sat M (cons x ρ) B) :
    ∀ x, Sat M (cons x ρ) B := by
  have h := (sat_close M _).mp (H (.ind B b)) ρ
  simp only [found, sat_imp, Sat, sat_ball, sat_ren, cons_up] at h
  exact h step

def soundAt (B : F (n+1)) : F (n+2) :=
  ball 1 (.all (imp (Seven.ordered 1 0 2).form
                  (ren (up (fun i => i.succ.succ.succ)) B)))

theorem pure_soundAt {B : F (n+1)} (b : Pure B) : Pure (soundAt B) :=
  .each (.join .negative (.each
    (.imp (Seven.ordered 1 0 2).cert.pure (b.rename _))))

theorem sat_soundAt (M : Model D) (ρ : Fin n → D) (R h : D) (B : F (n+1)) :
    Sat M (cons h (cons R ρ)) (soundAt B) ↔
    ∀ r, M.mem r R → ∀ x, Graph.ordered M.mem r x h → Sat M (cons x ρ) B := by
  simp only [soundAt, sat_ball, Sat, sat_imp, sat_ren, cons_up]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro x
  apply imp_congr
  · exact holds_ordered M (cons x (cons r (cons h (cons R ρ)))) 1 0 2
  · rfl

end SetLogic.Horn

/-! Given any A and R and a pure formula preserved by the rules, verify each row
inside the ambient model without unfolding an external tree. The certificate supplies
the membership steps used for descent. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {M : Model D} {n : Nat} {A R : D} {P : Program}

def Respects (m : D → D → Prop) (A : D) (P : Program) (Q : D → Prop) : Prop :=
  ∀ c ∈ P, ∀ v, EnvIn m A v → ∀ x, m x A → fits m A v x c.out →
    (∀ p ∈ c.args, ∃ y, m y A ∧ fits m A v y p ∧ Q y) → Q x

theorem transfer {B : F (n+1)} (H : Models M KP) (b : Pure B) (ρ : Fin n → D)
    {x y : D} (h : same M.mem x y) :
    Sat M (cons x ρ) B ↔ Sat M (cons y ρ) B := by
  apply pure_congr (model_left H) b
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ => exact same.refl _ _

theorem internal_rows (H : Models M KP) {B : F (n+1)} (b : Pure B) (ρ : Fin n → D)
    (closed : Respects M.mem A P fun x => Sat M (cons x ρ) B)
    (ok : Rel.verify M.mem A R P) :
    ∀ h r, M.mem r R → ∀ x, ordered M.mem r x h → Sat M (cons x ρ) B := by
  simp only [← sat_soundAt]
  apply kp_induction H (pure_soundAt b) (cons R ρ)
  intro h ih
  rw [sat_soundAt]
  intro r hr x ox
  obtain ⟨_, _, h', _, z, hz, oz, c, hc, v, hv, fz, step⟩ := ok.2 r hr
  obtain ⟨zx, hh⟩ := ordered_unique oz ox
  apply (transfer H b ρ zx).mp
  apply closed c hc v hv z hz fz
  intro a ha
  obtain ⟨y, hy, k, hk, fy, s, hs, oy⟩ := step a ha
  exact ⟨y, hy, fy, (sat_soundAt M ρ R k B).mp (ih k (hh.1 _ hk)) s hs y oy⟩

def Defines (M : Model D) (Q : D → Prop) : Prop :=
  ∃ n, ∃ ρ : Fin n → D, ∃ B : F (n+1), Pure B ∧ ∀ x, Sat M (cons x ρ) B ↔ Q x

theorem rows (H : Models M KP) {Q : D → Prop} (defQ : Defines M Q)
    (closed : Respects M.mem A P Q) (ok : Rel.verify M.mem A R P) :
    ∀ h r, M.mem r R → ∀ x, ordered M.mem r x h → Q x := by
  obtain ⟨n, ρ, B, b, truth⟩ := defQ
  have e : Q = fun x => Sat M (cons x ρ) B := funext fun x => propext (truth x).symm
  rw [e] at closed ⊢
  exact internal_rows H b ρ closed ok

theorem internal_result (H : Models M KP) {Q : D → Prop} (defQ : Defines M Q)
    (closed : Respects M.mem A P Q) {t : Word} (ok : Rel.certificate M.mem A R P t) :
    ∃ x, M.mem x A ∧ fits M.mem A Fin.elim0 x t ∧ Q x := by
  obtain ⟨r, hr, _, _, h, _, x, hx, ox, fx⟩ := ok.2
  exact ⟨x, hx, fx, rows H defQ closed ok.1 h r hr x ox⟩

end SetLogic.Horn

/-! Recovering an external finite proof requires external well-foundedness. Internal
induction over the rows makes no such assumption. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {m : D → D → Prop} {k : Nat} {A R : D} {P : Program}

def represents (m : D → D → Prop) (x : D) : Word → Prop
  | .var i => Fin.elim0 i
  | .nil => empty m x
  | .join u v => ∃ a b, ordered m x a b ∧ represents m a u ∧ represents m b v

theorem empty_not_pair {x y a b : D} (h : empty m x) (e : same m x y)
    (o : ordered m y a b) : False := by
  obtain ⟨p,hp,_⟩ := o
  exact h p (e.2 p hp)

theorem repr_congr (E : LeftSubst m) (u : Word) {x y : D} (h : same m x y)
    (hx : represents m x u) : represents m y u := by
  cases u with
  | var i => exact Fin.elim0 i
  | nil => exact fun a ha => hx a (h.2 _ ha)
  | join a b =>
    obtain ⟨p,q,o,hp,hq⟩ := hx
    exact ⟨p,q,ordered_congr E o h (.refl ..) (.refl ..),hp,hq⟩

theorem fit_eval (E : LeftSubst m) {v : Fin k → D} {w : Fin k → Word}
    (env : ∀ i, represents m (v i) (w i)) {p : Pat k} {x : D} (ok : fits m A v x p) :
    represents m x (eval w p) := by
  induction p generalizing x with
  | var i => exact repr_congr E (w i) (same.symm ok) (env i)
  | nil => exact ok
  | join a b ia ib =>
    obtain ⟨u,_,z,_,o,ha,hb⟩ := ok
    exact ⟨u,z,o,ia ha,ib hb⟩

theorem eval_closed (t : Word) : eval Fin.elim0 t = t := by
  induction t with
  | var i => exact Fin.elim0 i
  | nil => rfl
  | join a b ia ib => simp [eval, ia, ib]

end SetLogic.Horn
