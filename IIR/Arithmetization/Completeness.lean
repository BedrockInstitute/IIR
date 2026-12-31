module

public import IIR.Arithmetization.Diagonal

@[expose] public section

set_option autoImplicit false

/-! In every KP model a certificate for the program yields a counterexample to the
fixed sentence and conversely. Both quotation tables live in the model, so the
certificate may be nonstandard. -/
namespace SetLogic.Horn.Diag
open Raw
variable {D : Type} {M : Model D} {x W : D} {P : Program}

theorem proof_of_counter (K : KPRules M) (rx : represents M.mem x (form (body P)))
    (e : foundIn M.mem P x W) : TrueIn M (box P (sentence P)) := by
  obtain ⟨_,_,_,_,_,_,_,a,_,r,_,g,h⟩ := e
  exact (heading_iff K _ rx (quote_value (modelStock K).ext rx g)).mp ⟨a,r,h⟩

theorem counter_of_proof (K : KPRules M) (e : TrueIn M (box P (sentence P))) :
    ∃ x W, represents M.mem x (form (body P)) ∧ foundIn M.mem P x W := by
  let S := modelStock K
  let x := S.term (form (body P))
  let y := S.term (denyCode (form (body P)))
  have rx : represents M.mem x (form (body P)) := S.represented _
  have ry : represents M.mem y (denyCode (form (body P))) := S.represented _
  obtain ⟨B,T,g⟩ := quote_exists K rx ry
  obtain ⟨A,R,h⟩ := (heading_iff K (body P) rx ry (P := P)).mpr e
  exact ⟨x,S.finite [x,y,B,T,A,R],rx,S.member (by simp),y,S.member (by simp),
    B,S.member (by simp),T,S.member (by simp),A,S.member (by simp),R,S.member (by simp),g,h⟩

theorem fixed_point (K : KPRules M) (P : Program) :
    TrueIn M (sentence P) ↔ ¬ TrueIn M (box P (sentence P)) := by
  rw [sentence_iff (modelStock K).ext]
  constructor
  · intro h t
    obtain ⟨a,w,ra,f⟩ := counter_of_proof K t
    exact h a ra ⟨w,f⟩
  · rintro h a ra ⟨w,f⟩
    exact h (proof_of_counter K ra f)

end SetLogic.Horn.Diag

/-! Extend F in the metalanguage by countably many unary predicate symbols, reserving
symbol 0 for Ad. This lets us treat a collection of internal formulas as external
atoms while leaving both object languages and their axioms unchanged. -/
namespace SetLogic.Horn.Scheme

inductive F : Nat → Type where
  | mem {n : Nat} : Fin n → Fin n → F n
  | nmem {n : Nat} : Fin n → Fin n → F n
  | ad {n : Nat} : Nat → Fin n → F n
  | nad {n : Nat} : Nat → Fin n → F n
  | and {n : Nat} : F n → F n → F n
  | or {n : Nat} : F n → F n → F n
  | all {n : Nat} : F (n+1) → F n
  | ex {n : Nat} : F (n+1) → F n
  deriving DecidableEq

def neg {n : Nat} : F n → F n
  | .mem x y => .nmem x y
  | .nmem x y => .mem x y
  | .ad v x => .nad v x
  | .nad v x => .ad v x
  | .and A B => .or (neg A) (neg B)
  | .or A B => .and (neg A) (neg B)
  | .all A => .ex (neg A)
  | .ex A => .all (neg A)

variable {m n k : Nat}

def imp (A B : F n) : F n := .or (neg A) B
def ren {m n : Nat} (ρ : Ren m n) : F m → F n
  | .mem x y => .mem (ρ x) (ρ y)
  | .nmem x y => .nmem (ρ x) (ρ y)
  | .ad v x => .ad v (ρ x)
  | .nad v x => .nad v (ρ x)
  | .and A B => .and (ren ρ A) (ren ρ B)
  | .or A B => .or (ren ρ A) (ren ρ B)
  | .all A => .all (ren (up ρ) A)
  | .ex A => .ex (ren (up ρ) A)

def wk (A : F n) : F (n+1) := ren Fin.succ A
def inst (A : F (n+1)) (x : Fin n) : F n := ren (cons x id) A
def embed (C : F 0) : F n := ren Fin.elim0 C

abbrev Seq (n : Nat) := List (F n)
def lift (Γ : Seq n) : Seq (n+1) := Γ.map wk
abbrev AxSet := F 0 → Prop

inductive Deriv (Ax : AxSet) : {n : Nat} → Seq n → Prop where
  | init {n : Nat} (A : F n) : Deriv Ax [A, neg A]
  | ax {n : Nat} {C : F 0} : Ax C → Deriv Ax (n := n) [embed C]
  | sub {n : Nat} {Γ Δ : Seq n} : Γ ⊆ Δ → Deriv Ax Γ → Deriv Ax Δ
  | cut {n : Nat} (A : F n) {Γ} : Deriv Ax (A :: Γ) → Deriv Ax (neg A :: Γ) → Deriv Ax Γ
  | and {n : Nat} {A B : F n} {Γ} : Deriv Ax (A :: Γ) → Deriv Ax (B :: Γ) →
      Deriv Ax (.and A B :: Γ)
  | or {n : Nat} {A B : F n} {Γ} : Deriv Ax (A :: B :: Γ) → Deriv Ax (.or A B :: Γ)
  | all {n : Nat} {A : F (n+1)} {Γ} : Deriv Ax (A :: lift Γ) → Deriv Ax (.all A :: Γ)
  | ex {n : Nat} (A : F (n+1)) (x : Fin n) {Γ} : Deriv Ax (inst A x :: Γ) →
      Deriv Ax (.ex A :: Γ)
  | fresh {n : Nat} {Γ : Seq n} : Deriv Ax (lift Γ) → Deriv Ax Γ

def Provable (Ax : AxSet) (C : F 0) := Deriv Ax [C]
structure Model (D : Type) where
  mem : D → D → Prop
  ad : Nat → D → Prop

variable {D : Type} (M : Model D)

def Sat {n : Nat} (ρ : Fin n → D) : F n → Prop
  | .mem x y => M.mem (ρ x) (ρ y)
  | .nmem x y => ¬ M.mem (ρ x) (ρ y)
  | .ad v x => M.ad v (ρ x)
  | .nad v x => ¬ M.ad v (ρ x)
  | .and A B => Sat ρ A ∧ Sat ρ B
  | .or A B => Sat ρ A ∨ Sat ρ B
  | .all A => ∀ x, Sat (cons x ρ) A
  | .ex A => ∃ x, Sat (cons x ρ) A

def TrueIn (C : F 0) := Sat M Fin.elim0 C
def Models (Ax : AxSet) := ∀ ⦃C⦄, Ax C → TrueIn M C

variable {n m : Nat} (ρ : Fin n → D)

@[simp] theorem sat_neg (A : F n) : Sat M ρ (neg A) ↔ ¬ Sat M ρ A := by
  induction A <;> simp_all [Sat, neg, not_and] <;> grind

@[simp] theorem sat_imp (A B : F n) : Sat M ρ (imp A B) ↔ (Sat M ρ A → Sat M ρ B) := by
  simp only [imp, Sat, sat_neg]
  grind

@[simp] theorem neg_neg (A : F n) : neg (neg A) = A := by
  induction A <;> simp [neg, *]

@[simp] theorem ren_neg (f : Ren m n) (A : F m) : ren f (neg A) = neg (ren f A) := by
  induction A generalizing n <;> simp [ren, neg, *]

@[simp] theorem ren_comp (f : Ren m n) (g : Ren k m) (A : F k) :
    ren f (ren g A) = ren (f ∘ g) A := by
  induction A generalizing m n <;> simp [ren, *]

@[simp] theorem ren_id (A : F n) : ren id A = A := by
  induction A <;> simp [ren, *]

end SetLogic.Horn.Scheme

/-! The nine Henkin rules with the additional unary predicate symbols. -/
namespace SetLogic.Horn.Scheme.Henkin

structure Ground where
  arity : Nat
  env : Fin arity → Nat
  body : F arity

variable {n k : Nat} {Ax : AxSet}
abbrev point (ρ : Fin n → Nat) (A : F n) := Ground.mk n ρ A
def copy (f : Nat → Fin k) (g : Ground) := ren (f ∘ g.env) g.body

/-- A state asks for all formulas in its list to be false together. Derivability under
every substitution of names rules out such a state. -/
def Blocked (Ax : AxSet) (Γ : List Ground) :=
  ∀ {k : Nat} (f : Nat → Fin k), Deriv Ax (Γ.map (copy f))

structure State (Ax : AxSet) where
  out : List Ground
  ok : ¬ Blocked Ax out

def Proves (p : State Ax) (ρ : Fin n → Nat) (A : F n) :=
  Blocked Ax (point ρ A :: p.out)

variable {p q : State Ax} {ρ : Fin n → Nat} {A : F n}

theorem Proves.toLater (h : Proves p ρ A) (e : p.out ⊆ q.out) : Proves q ρ A :=
  fun f => .sub (List.map_subset _ (List.cons_subset_cons _ e)) (h f)

theorem Proves.negated (h : point ρ A ∈ p.out) : Proves p ρ (neg A) := by
  intro k f
  rw [List.map_cons]
  have e : copy f (point ρ (neg A)) = neg (copy f (point ρ A)) := ren_neg _ _
  rw [e]
  apply Deriv.sub _ (.init (copy f (point ρ A)))
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
  rcases ha with rfl | rfl
  · exact .inr (List.mem_map_of_mem h)
  · exact .inl rfl

theorem Proves.compatible (h : Proves p ρ A) (d : Proves p ρ (neg A)) : False := by
  apply p.ok
  intro k f
  refine Deriv.cut (copy f (point ρ A)) (h f) ?_
  simpa only [List.map_cons, copy, point, ren_neg] using d f

theorem Proves.ex (x : Nat) {B : F (n+1)} (h : Proves p (cons x ρ) B) :
    Proves p ρ (.ex B) := by
  intro k f
  simp only [List.map_cons, copy, point, ren]
  apply Deriv.ex _ (f x)
  have e : cons (f x) id ∘ up (f ∘ ρ) = f ∘ cons x ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [inst, ren_comp, e]
  exact h f

theorem Proves.and {B : F n} (h : Proves p ρ A) (j : Proves p ρ B) :
    Proves p ρ (.and A B) := fun f => .and (h f) (j f)

theorem Proves.orLeft {B : F n} (h : Proves p ρ A) : Proves p ρ (.or A B) := by
  intro k f
  apply Deriv.or
  apply Deriv.sub _ (h f)
  intro a ha
  rw [List.map_cons, List.mem_cons] at ha
  exact List.mem_cons.mpr (ha.imp_right (fun e => List.mem_cons.mpr (.inr e)))

theorem Proves.orRight {B : F n} (h : Proves p ρ B) : Proves p ρ (.or A B) := by
  intro k f
  apply Deriv.or
  exact .sub (fun _ h => List.mem_cons.mpr (.inr h)) (h f)

def ceiling (ρ : Fin n → Nat) := ((List.ofFn ρ).foldr max 0) + 1

theorem boundList {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

theorem lt_ceiling (ρ : Fin n → Nat) (i : Fin n) : ρ i < ceiling ρ :=
  Nat.lt_add_one_of_le (boundList (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem freshName (p : State Ax) (ρ : Fin n → Nat) :
    ∃ x, (∀ i, ρ i ≠ x) ∧ ∀ g ∈ p.out, ∀ i, g.env i ≠ x := by
  let xs := p.out.map fun g => ceiling g.env
  refine ⟨max (ceiling ρ) (xs.foldr max 0), fun i =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_ceiling ρ i) (Nat.le_max_left ..)), ?_⟩
  intro g hg i
  have a : ceiling g.env ≤ xs.foldr max 0 := boundList (List.mem_map_of_mem hg)
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_ceiling _ _) (Nat.le_trans a (Nat.le_max_right ..)))

theorem universal {B : F (n+1)} (x : Nat) (u : ∀ i, ρ i ≠ x)
    (v : ∀ g ∈ p.out, ∀ i, g.env i ≠ x)
    (h : Proves p (cons x ρ) B) : Proves p ρ (.all B) := by
  intro k f
  let f' : Nat → Fin (k+1) := fun i => if i = x then 0 else (f i).succ
  have e : f' ∘ cons x ρ = up (f ∘ ρ) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [f', up]
    | succ i => simp [f', up, u]
  have l : p.out.map (copy f') = lift (p.out.map (copy f)) := by
    rw [lift, List.map_map]
    apply List.map_congr_left
    intro g hg
    have r : f' ∘ g.env = Fin.succ ∘ (f ∘ g.env) := by
      funext i
      simp [f', v g hg]
    simp only [Function.comp_apply, copy, r, wk, ren_comp]
  have t := h f'
  rw [List.map_cons, l] at t
  change Deriv Ax (ren (f' ∘ cons x ρ) B :: _) at t
  rw [e] at t
  exact .all t

theorem decidePoint (p : State Ax) (ρ : Fin n → Nat) (A : F n) :
    ∃ q : State Ax, p.out ⊆ q.out ∧ (Proves q ρ A ∨ Proves q ρ (neg A)) := by
  by_cases h : Proves p ρ A
  · exact ⟨p, List.Subset.refl _, .inl h⟩
  · exact ⟨⟨point ρ A :: p.out, h⟩, (fun _ e => .tail _ e),
      .inr (Proves.negated (.head _))⟩

theorem witnessPoint (p : State Ax) (ρ : Fin n → Nat) (B : F (n+1)) :
    ∃ q : State Ax, p.out ⊆ q.out ∧
      (Proves q ρ (.all B) ∨ ∃ x, Proves q (cons x ρ) (neg B)) := by
  by_cases h : Proves p ρ (.all B)
  · exact ⟨p, List.Subset.refl _, .inl h⟩
  obtain ⟨x, u, v⟩ := freshName p ρ
  have hn : ¬ Proves p (cons x ρ) B := fun e => h (universal x u v e)
  exact ⟨⟨point (cons x ρ) B :: p.out, hn⟩, (fun _ e => .tail _ e),
    .inr ⟨x, Proves.negated (.head _)⟩⟩
end SetLogic.Horn.Scheme.Henkin

namespace SetLogic.Horn.Scheme.Henkin
open Code Code.Tree

/-! Schedule formulas by natural numbers. The formula code records the index of each
unary predicate separately. -/
variable {n : Nat}
def encodeFormula : {n : Nat} → F n → Tree
  | _, .mem i j => fork (lit 0) (fork (lit i.val) (lit j.val))
  | _, .nmem i j => fork (lit 1) (fork (lit i.val) (lit j.val))
  | _, .ad k i => fork (lit 2) (fork (lit k) (lit i.val))
  | _, .nad k i => fork (lit 3) (fork (lit k) (lit i.val))
  | _, .and A B => fork (lit 4) (fork (encodeFormula A) (encodeFormula B))
  | _, .or A B => fork (lit 5) (fork (encodeFormula A) (encodeFormula B))
  | _, .all A => fork (lit 6) (encodeFormula A)
  | _, .ex A => fork (lit 7) (encodeFormula A)

def decodeFormula (n : Nat) : Tree → Option (F n)
  | .fork (.lit 0) (.fork (.lit i) (.lit j)) => return .mem (← index n i) (← index n j)
  | .fork (.lit 1) (.fork (.lit i) (.lit j)) => return .nmem (← index n i) (← index n j)
  | .fork (.lit 2) (.fork (.lit k) (.lit i)) => return .ad k (← index n i)
  | .fork (.lit 3) (.fork (.lit k) (.lit i)) => return .nad k (← index n i)
  | .fork (.lit 4) (.fork A B) => return .and (← decodeFormula n A) (← decodeFormula n B)
  | .fork (.lit 5) (.fork A B) => return .or (← decodeFormula n A) (← decodeFormula n B)
  | .fork (.lit 6) A => return .all (← decodeFormula (n+1) A)
  | .fork (.lit 7) A => return .ex (← decodeFormula (n+1) A)
  | _ => none

@[simp] theorem read_encodeFormula (A : F n) : decodeFormula n (encodeFormula A) = some A := by
  induction A <;> simp [encodeFormula, decodeFormula, *]

inductive Task where
  | decide {n : Nat} (ρ : Fin n → Nat) (A : F n)
  | witness {n : Nat} (ρ : Fin n → Nat) (B : F (n+1))

def recordEnv : {n : Nat} → (Fin n → Nat) → Tree
  | 0, _ => lit 0
  | _+1, ρ => fork (lit (ρ 0)) (recordEnv (fun j => ρ j.succ))

def readEnv : (n : Nat) → Tree → Option (Fin n → Nat)
  | 0, _ => some Fin.elim0
  | n+1, fork (lit x) p => (readEnv n p).map (cons x)
  | _+1, _ => none

@[simp] theorem envRound {n : Nat} (ρ : Fin n → Nat) : readEnv n (recordEnv ρ) = some ρ := by
  induction n with
  | zero =>
    simp only [readEnv, Option.some.injEq]
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    simp only [recordEnv, readEnv, ih, Option.map_some, Option.some.injEq]
    funext i
    cases i using Fin.cases <;> rfl

def save : Task → Nat
  | .decide (n := n) ρ A => pack (fork (lit n) (fork (recordEnv ρ) (fork (lit 0) (encodeFormula A))))
  | .witness (n := n) ρ A => pack (fork (lit n) (fork (recordEnv ρ) (fork (lit 1) (encodeFormula A))))

def readTask : Tree → Option Task
  | fork (lit n) (fork a (fork (lit 0) b)) => return .decide (← readEnv n a) (← decodeFormula n b)
  | fork (lit n) (fork a (fork (lit 1) b)) => return .witness (← readEnv n a) (← decodeFormula (n+1) b)
  | _ => none

def agenda (i : Nat) : Task :=
  ((unpack i).bind readTask).getD (.decide Fin.elim0 (.all (.mem 0 0)))

@[simp] theorem agenda_save (t : Task) : agenda (save t) = t := by
  cases t <;> simp [save, agenda, readTask]

variable {Ax : AxSet}

def Reached (q : State Ax) : Task → Prop
  | .decide ρ A => Proves q ρ A ∨ Proves q ρ (neg A)
  | .witness ρ B => Proves q ρ (.all B) ∨ ∃ x, Proves q (cons x ρ) (neg B)

theorem reach (p : State Ax) (t : Task) :
    ∃ q : State Ax, p.out ⊆ q.out ∧ Reached q t := by
  cases t with
  | decide ρ A => exact decidePoint p ρ A
  | witness ρ B => exact witnessPoint p ρ B

noncomputable def chain (p : State Ax) : Nat → State Ax
  | 0 => p
  | i+1 => Classical.choose (reach (chain p i) (agenda i))

theorem step (p : State Ax) (i : Nat) :
    (chain p i).out ⊆ (chain p (i+1)).out ∧ Reached (chain p (i+1)) (agenda i) := by
  rw [chain]
  exact Classical.choose_spec (reach _ _)

theorem later (p : State Ax) {i j : Nat} (e : i ≤ j) :
    (chain p i).out ⊆ (chain p j).out := by
  induction e with
  | refl => exact List.Subset.refl _
  | step _ ih => exact List.Subset.trans ih (step p _).1

theorem meets (p : State Ax) (t : Task) : ∃ i, Reached (chain p i) t := by
  exact ⟨save t+1, by simpa using (step p (save t)).2⟩

end SetLogic.Horn.Scheme.Henkin

/-! Classical completeness for the specified object calculus. Validity in every
countable model suffices for derivability. -/
namespace SetLogic.Horn.Scheme
namespace Henkin
variable {n : Nat} {Ax : AxSet} (p : State Ax) (ρ : Fin n → Nat)

def Holds (A : F n) := ∃ i, Proves (chain p i) ρ A

theorem holds_neg (A : F n) : Holds p ρ (neg A) ↔ ¬ Holds p ρ A := by
  constructor
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    exact Proves.compatible (hj.toLater (later p (Nat.le_max_right i j)))
      (hi.toLater (later p (Nat.le_max_left i j)))
  · intro hn
    obtain ⟨i, h⟩ := meets p (.decide ρ A)
    rw [Reached] at h
    rcases h with h | h
    · exact (hn ⟨i, h⟩).elim
    · exact ⟨i, h⟩

theorem holds_and (A B : F n) :
    Holds p ρ (.and A B) ↔ Holds p ρ A ∧ Holds p ρ B := by
  constructor
  · intro h
    have t := (holds_neg p ρ (.and A B)).mp
    constructor
    · apply Classical.byContradiction
      intro u
      obtain ⟨i, hi⟩ := (holds_neg p ρ A).mpr u
      exact t ⟨i, hi.orLeft⟩ h
    · apply Classical.byContradiction
      intro u
      obtain ⟨i, hi⟩ := (holds_neg p ρ B).mpr u
      exact t ⟨i, hi.orRight⟩ h
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨max i j, Proves.and (hi.toLater (later p (Nat.le_max_left i j)))
      (hj.toLater (later p (Nat.le_max_right i j)))⟩

theorem holds_or (A B : F n) :
    Holds p ρ (.or A B) ↔ Holds p ρ A ∨ Holds p ρ B := by
  have t := holds_neg p ρ (.or A B)
  rw [neg, holds_and, holds_neg, holds_neg] at t
  grind

theorem holds_all (B : F (n+1)) :
    Holds p ρ (.all B) ↔ ∀ x, Holds p (cons x ρ) B := by
  constructor
  · intro h x
    apply Classical.byContradiction
    intro u
    obtain ⟨i, hi⟩ := (holds_neg p _ B).mpr u
    exact (holds_neg p ρ (.all B)).mp ⟨i, hi.ex x⟩ h
  · intro h
    obtain ⟨i, hi⟩ := meets p (.witness ρ B)
    rw [Reached] at hi
    rcases hi with a | ⟨x, h'⟩
    · exact ⟨i, a⟩
    · exact ((holds_neg p _ B).mp ⟨i, h'⟩ (h x)).elim

theorem holds_ex (B : F (n+1)) :
    Holds p ρ (.ex B) ↔ ∃ x, Holds p (cons x ρ) B := by
  have t := holds_neg p ρ (.ex B)
  rw [neg, holds_all] at t
  simp only [holds_neg] at t
  exact Classical.not_not.symm.trans <| (not_congr t.symm).trans
    (by simp)

def canonical : Model Nat where
  mem x y := ∃ i, ∀ {k : Nat} (f : Nat → Fin k),
    Deriv Ax (.mem (f x) (f y) :: (chain p i).out.map (copy f))
  ad v x := ∃ i, ∀ {k : Nat} (f : Nat → Fin k),
    Deriv Ax (.ad v (f x) :: (chain p i).out.map (copy f))

theorem truth (A : F n) :
    Sat (canonical p) ρ A ↔ Holds p ρ A := by
  induction A with
  | mem _ _ | ad _ _ => rfl
  | nmem i j =>
    change ¬ Holds p ρ (.mem i j) ↔ Holds p ρ (neg (.mem i j))
    exact (holds_neg ..).symm
  | nad v i =>
    change ¬ Holds p ρ (.ad v i) ↔ Holds p ρ (neg (.ad v i))
    exact (holds_neg ..).symm
  | and A B ih jh => rw [Sat, holds_and, ih, jh]
  | or A B ih jh => rw [Sat, holds_or, ih, jh]
  | all B ih => simp only [Sat, holds_all, ih]
  | ex B ih => simp only [Sat, holds_ex, ih]

theorem canonical_models : Models (canonical p) Ax := by
  intro C h
  rw [TrueIn, truth]
  refine ⟨0, ?_⟩
  intro k f
  have e : f ∘ (Fin.elim0 : Fin 0 → Nat) = Fin.elim0 := funext fun i => Fin.elim0 i
  simp only [List.map_cons, copy, point, e]
  apply Deriv.sub _ (Deriv.ax h)
  intro x hx
  exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hx))

theorem failed {C : F 0} (h : ¬ Provable Ax C) :
    ∃ M : Model Nat, Models M Ax ∧ ¬ TrueIn M C := by
  have g : ¬ Blocked Ax [point Fin.elim0 C] := by
    intro z
    apply h
    apply Deriv.fresh
    have e : (fun _ : Nat => (0 : Fin 1)) ∘ (Fin.elim0 : Fin 0 → Nat) = Fin.succ :=
      funext fun i => Fin.elim0 i
    simpa only [List.map_cons, List.map_nil, copy, point, e, lift, wk] using
      z (fun _ => (0 : Fin 1))
  let s : State Ax := ⟨_, g⟩
  refine ⟨canonical s, canonical_models s, ?_⟩
  rw [TrueIn, truth, ← holds_neg]
  refine ⟨0, ?_⟩
  rw [chain]
  exact Proves.negated (.head _)

end Henkin

theorem complete {Ax : AxSet} {C : F 0}
    (h : ∀ M : Model Nat, Models M Ax → TrueIn M C) : Provable Ax C := by
  apply Classical.byContradiction
  intro f
  obtain ⟨M, m, bad⟩ := Henkin.failed f
  exact bad (h M m)

end SetLogic.Horn.Scheme

/-! On formulas of the original language, interpret Ad by unary predicate 0 of the
expanded model. -/
namespace SetLogic.Horn.Scheme
variable {D : Type} {n : Nat}

def original {n : Nat} : SetLogic.F n → F n
  | .mem x y => .mem x y
  | .nmem x y => .nmem x y
  | .ad x => .ad 0 x
  | .nad x => .nad 0 x
  | .and a b => .and (original a) (original b)
  | .or a b => .or (original a) (original b)
  | .all a => .all (original a)
  | .ex a => .ex (original a)

def forget (M : Model D) : SetLogic.Model D where
  mem := M.mem
  ad := M.ad 0

theorem sat_original (M : Model D) (ρ : Fin n → D) (A : SetLogic.F n) :
    Sat M ρ (original A) ↔ SetLogic.Sat (forget M) ρ A := by
  induction A <;> simp only [original,Sat,SetLogic.Sat, *] <;> rfl

theorem true_original (M : Model D) (A : SetLogic.F 0) :
    TrueIn M (original A) ↔ SetLogic.TrueIn (forget M) A :=
  sat_original M Fin.elim0 A

def atom (i : Nat) (x : Fin n) : F n := .ad (i+1) x

def assigned (M : Model D) (i : Nat) := M.ad (i+1)

end SetLogic.Horn.Scheme
