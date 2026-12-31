module

public import IIR.Logic.Syntax

@[expose] public section

set_option autoImplicit false

/-! Adapt the two kinds of dense sets in the Henkin argument of Foundation/LK to the
nine rules of this calculus. -/
namespace SetLogic.Henkin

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
end SetLogic.Henkin

/-! Certificates contain only numbers and binary nodes. Check every variable in a
formula against its current arity. -/

namespace SetLogic.Code

inductive Tree where
  | lit : Nat → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

open Tree
variable {n : Nat}

def index (n i : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none

@[simp] theorem index_fin (x : Fin n) : index n x.val = some x := by
  simp [index, x.isLt]

def writeF : {n : Nat} → F n → Tree
  | _, .mem i j => fork (lit 0) (fork (lit i.val) (lit j.val))
  | _, .nmem i j => fork (lit 1) (fork (lit i.val) (lit j.val))
  | _, .ad i => fork (lit 2) (lit i.val)
  | _, .nad i => fork (lit 3) (lit i.val)
  | _, .and A B => fork (lit 4) (fork (writeF A) (writeF B))
  | _, .or A B => fork (lit 5) (fork (writeF A) (writeF B))
  | _, .all A => fork (lit 6) (writeF A)
  | _, .ex A => fork (lit 7) (writeF A)

def readF (n : Nat) : Tree → Option (F n)
  | .fork (.lit 0) (.fork (.lit i) (.lit j)) => return .mem (← index n i) (← index n j)
  | .fork (.lit 1) (.fork (.lit i) (.lit j)) => return .nmem (← index n i) (← index n j)
  | .fork (.lit 2) (.lit i) => return .ad (← index n i)
  | .fork (.lit 3) (.lit i) => return .nad (← index n i)
  | .fork (.lit 4) (.fork A B) => return .and (← readF n A) (← readF n B)
  | .fork (.lit 5) (.fork A B) => return .or (← readF n A) (← readF n B)
  | .fork (.lit 6) A => return .all (← readF (n+1) A)
  | .fork (.lit 7) A => return .ex (← readF (n+1) A)
  | _ => none

@[simp] theorem read_writeF (A : F n) : readF n (writeF A) = some A := by
  induction A <;> simp [writeF, readF, *]

def writeSeq : Seq n → Tree
  | [] => lit 0
  | A :: Γ => fork (writeF A) (writeSeq Γ)

def readSeq (n : Nat) : Tree → Option (Seq n)
  | .lit 0 => some []
  | .fork A Γ => return (← readF n A) :: (← readSeq n Γ)
  | _ => none

@[simp] theorem read_writeSeq (Γ : Seq n) : readSeq n (writeSeq Γ) = some Γ := by
  induction Γ <;> simp [readSeq, writeSeq, *]

def pureTest : {n : Nat} → F n → Bool
  | _, .mem .. | _, .nmem .. => true
  | _, .ad .. | _, .nad .. => false
  | _, .and A B | _, .or A B => pureTest A && pureTest B
  | _, .all A | _, .ex A => pureTest A

theorem pureTest_iff (A : F n) : pureTest A = true ↔ Pure A := by
  constructor
  · induction A with
    | mem => exact fun _ => .pos
    | nmem => exact fun _ => .negative
    | ad | nad => simp [pureTest]
    | and A B ha hb => simp [pureTest]; exact fun a b => .both (ha a) (hb b)
    | or A B ha hb => simp [pureTest]; exact fun a b => .join (ha a) (hb b)
    | all A ha => exact fun h => .each (ha h)
    | ex A ha => exact fun h => .some (ha h)
  · intro h
    induction h <;> simp [pureTest, *]

def readPure (n : Nat) (p : Tree) : Option {A : F n // Pure A} := do
  let a ← readF n p
  if h : pureTest a then some ⟨a, (pureTest_iff a).mp h⟩ else none

@[simp] theorem read_writePure (A : F n) (h : Pure A) :
    readPure n (writeF A) = some ⟨A, h⟩ := by
  simp [readPure, (pureTest_iff A).mpr h]

end SetLogic.Code

/-! Each entry must supply verifiable data for a KP axiom. A reflection fragment may
have arbitrary length. Read the fixed table directly from b. -/

namespace SetLogic.Code
open Tree
variable {n : Nat}

abbrev Mat (n : Nat) := { A : F n // Matrix A }

/-- A bounded formula code includes the variable of the preceding context that
supplies the bound. Decoding expands the quantifier using ball or bex. -/
def readMat (n : Nat) : Tree → Option (Mat n)
  | .fork (.lit 0) (.fork (.lit i) (.lit j)) => do
      let a ← index n i
      let b ← index n j
      return ⟨.mem a b, .pos⟩
  | .fork (.lit 1) (.fork (.lit i) (.lit j)) => do
      let a ← index n i
      let b ← index n j
      return ⟨.nmem a b, .negated⟩
  | .fork (.lit 2) (.fork a b) => do
      let A ← readMat n a
      let B ← readMat n b
      return ⟨.and A.val B.val, .both A.property B.property⟩
  | .fork (.lit 3) (.fork a b) => do
      let A ← readMat n a
      let B ← readMat n b
      return ⟨.or A.val B.val, .either A.property B.property⟩
  | .fork (.lit 4) (.fork (.lit i) a) => do
      let x ← index n i
      let A ← readMat (n+1) a
      return ⟨ball x A.val, .every A.property⟩
  | .fork (.lit 5) (.fork (.lit i) a) => do
      let x ← index n i
      let A ← readMat (n+1) a
      return ⟨bex x A.val, .some A.property⟩
  | _ => none

theorem mat_complete {A : F n} (h : Matrix A) : ∃ p, readMat n p = some ⟨A, h⟩ := by
  induction h with
  | @pos _ i j => exact ⟨fork (lit 0) (fork (lit i.val) (lit j.val)), by simp [readMat]⟩
  | @negated _ i j => exact ⟨fork (lit 1) (fork (lit i.val) (lit j.val)), by simp [readMat]⟩
  | both _ _ ha hb =>
    obtain ⟨a, ea⟩ := ha
    obtain ⟨b, eb⟩ := hb
    exact ⟨fork (lit 2) (fork a b), by simp [readMat, ea, eb]⟩
  | either _ _ ha hb =>
    obtain ⟨a, ea⟩ := ha
    obtain ⟨b, eb⟩ := hb
    exact ⟨fork (lit 3) (fork a b), by simp [readMat, ea, eb]⟩
  | @every _ i _ _ ha =>
    obtain ⟨a, ea⟩ := ha
    exact ⟨fork (lit 4) (fork (lit i.val) a), by simp [readMat, ea]⟩
  | @some _ i _ _ ha =>
    obtain ⟨a, ea⟩ := ha
    exact ⟨fork (lit 5) (fork (lit i.val) a), by simp [readMat, ea]⟩

abbrev Sentence (A : AxSet) := { C : F 0 // A C }

def readKP : Tree → Option (Sentence KP)
  | .lit 0 => some ⟨ext, .extAx⟩
  | .lit 1 => some ⟨pair, .pairAx⟩
  | .lit 2 => some ⟨unionAx, .union⟩
  | .lit 3 => some ⟨infAx, .inf⟩
  | .fork (.lit 4) (.fork (.lit n) p) => do
      let A ← readPure (n+1) p
      return ⟨close (found A.val), .ind A.val A.property⟩
  | .fork (.lit 5) (.fork (.lit n) p) => do
      let A ← readMat (n+1) p
      return ⟨close (separate A.val), .sep A.val A.property⟩
  | .fork (.lit 6) (.fork (.lit n) p) => do
      let A ← readMat (n+2) p
      return ⟨close (collect A.val), .col A.val A.property⟩
  | _ => none

theorem kp_complete {C : F 0} (h : KP C) : ∃ p, readKP p = some ⟨C, h⟩ := by
  cases h with
  | extAx => exact ⟨lit 0, rfl⟩
  | pairAx => exact ⟨lit 1, rfl⟩
  | union => exact ⟨lit 2, rfl⟩
  | inf => exact ⟨lit 3, rfl⟩
  | @ind n A h =>
    exact ⟨fork (lit 4) (fork (lit n) (writeF A)), by simp [readKP, read_writePure A h]⟩
  | @sep n A h =>
    obtain ⟨a, ea⟩ := mat_complete h
    exact ⟨fork (lit 5) (fork (lit n) a), by simp [readKP, ea]⟩
  | @col n A h =>
    obtain ⟨a, ea⟩ := mat_complete h
    exact ⟨fork (lit 6) (fork (lit n) a), by simp [readKP, ea]⟩

def readFragment : Tree → Option Fragment
  | .lit 0 => some []
  | .fork p ps => return (← readKP p) :: (← readFragment ps)
  | _ => none

theorem fragment_complete (L : Fragment) : ∃ p, readFragment p = some L := by
  induction L with
  | nil => exact ⟨lit 0, rfl⟩
  | cons C _ h =>
    obtain ⟨p, ep⟩ := kp_complete C.property
    obtain ⟨ps, e⟩ := h
    exact ⟨fork p ps, by simp [readFragment, ep, e]⟩

end SetLogic.Code

/-! Check all nine rules of the sequent calculus. SUB decodes the premise sequent
again and checks inclusion. FRESH lifts the entire sequent. -/
namespace SetLogic.Code
open Tree
variable {Ax : AxSet} {n : Nat}

abbrev Reader (Ax : AxSet) := Tree → Option (Sentence Ax)
def Full (r : Reader Ax) : Prop := ∀ {C : F 0} (h : Ax C), ∃ p, r p = some ⟨C, h⟩

def test {α : Type} (o : Option α) (f : α → Bool) :=
  match o with
  | none => false
  | some a => f a

@[simp] theorem test_some {α : Type} {a : α} {f : α → Bool} :
    test (some a) f = f a := rfl

theorem test_ok {α : Type} {o : Option α} {f : α → Bool}
    (h : test o f = true) : ∃ a, f a = true := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a, h⟩

def subset (Γ Δ : Seq n) := Γ.all fun x => decide (x ∈ Δ)

@[simp] theorem subset_iff {Γ Δ : Seq n} : subset Γ Δ = true ↔ Γ ⊆ Δ := by
  simp [subset]
  exact ⟨fun h _ hx => h _ hx, fun h _ hx => h hx⟩

def check (r : Reader Ax) (p : Tree) {n : Nat} (Γ : Seq n) : Bool :=
  match p, Γ with
  | .lit 0, [A, B] => decide (B = neg A)
  | .fork (.lit 1) a, [A] => test (r a) fun C => decide (A = embed C.val)
  | .fork (.lit 2) (.fork Δ d), Γ => test (readSeq n Δ) fun Θ =>
      subset Θ Γ && check r d Θ
  | .fork (.lit 3) (.fork a (.fork d e)), Γ => test (readF n a) fun A =>
      check r d (A :: Γ) && check r e (neg A :: Γ)
  | .fork (.lit 4) (.fork d e), .and A B :: Δ =>
      check r d (A :: Δ) && check r e (B :: Δ)
  | .fork (.lit 5) d, .or A B :: Δ => check r d (A :: B :: Δ)
  | .fork (.lit 6) d, .all A :: Δ => check r d (A :: lift Δ)
  | .fork (.lit 7) (.fork (.lit i) d), .ex A :: Δ =>
      test (index n i) fun x => check r d (inst A x :: Δ)
  | .fork (.lit 8) d, Γ => check r d (lift Γ)
  | _, _ => false

theorem sound (r : Reader Ax) (p : Tree) (Γ : Seq n) :
    check r p Γ = true → Deriv Ax Γ := by
  fun_induction check r p Γ <;> intro h
  · rw [of_decide_eq_true h]
    exact .init _
  · obtain ⟨C, eq⟩ := test_ok h
    rw [of_decide_eq_true eq]
    exact .ax C.property
  · rename_i ih
    obtain ⟨Θ, ok⟩ := test_ok h
    obtain ⟨sub, hp⟩ := Bool.and_eq_true_iff.mp ok
    exact .sub (subset_iff.mp sub) (ih Θ hp)
  · rename_i left right
    obtain ⟨A, ok⟩ := test_ok h
    obtain ⟨l, d⟩ := Bool.and_eq_true_iff.mp ok
    exact .cut A (left A l) (right A d)
  · rename_i left right
    obtain ⟨l, d⟩ := Bool.and_eq_true_iff.mp h
    exact .and (left l) (right d)
  · rename_i ih
    exact .or (ih h)
  · rename_i ih
    exact .all (ih h)
  · rename_i ih
    obtain ⟨x, ok⟩ := test_ok h
    exact .ex _ x (ih x ok)
  · rename_i ih
    exact .fresh (ih h)
  · contradiction

theorem complete (r : Reader Ax) (hr : Full r) {Γ : Seq n} (d : Deriv Ax Γ) :
    ∃ p, check r p Γ = true := by
  induction d with
  | init A => exact ⟨lit 0, by simp [check]⟩
  | ax h =>
    obtain ⟨p, ep⟩ := hr h
    exact ⟨fork (lit 1) p, by simp [check, ep]⟩
  | @sub n Γ Δ sub _ ih =>
    obtain ⟨p, ep⟩ := ih
    exact ⟨fork (lit 2) (fork (writeSeq Γ) p), by simp [check, ep, sub]⟩
  | cut A _ _ ihl ihr =>
    obtain ⟨p, ep⟩ := ihl
    obtain ⟨q, eq⟩ := ihr
    exact ⟨fork (lit 3) (fork (writeF A) (fork p q)), by simp [check, ep, eq]⟩
  | and _ _ ihl ihr =>
    obtain ⟨p, ep⟩ := ihl
    obtain ⟨q, eq⟩ := ihr
    exact ⟨fork (lit 4) (fork p q), by simp [check, ep, eq]⟩
  | or _ ih =>
    obtain ⟨p, ep⟩ := ih
    exact ⟨fork (lit 5) p, by simp [check, ep]⟩
  | all _ ih =>
    obtain ⟨p, ep⟩ := ih
    exact ⟨fork (lit 6) p, by simp [check, ep]⟩
  | ex _ x _ ih =>
    obtain ⟨p, ep⟩ := ih
    exact ⟨fork (lit 7) (fork (lit x.val) p), by simp [check, ep]⟩
  | fresh _ ih =>
    obtain ⟨p, ep⟩ := ih
    exact ⟨fork (lit 8) p, by simp [check, ep]⟩

end SetLogic.Code

/-! A base-four postorder string. The terminal sentinel 1 starts the empty stack.
Digit 0 pushes zero, digits 1 and 2 replace a top numeral n by 2n+1 and 2n+2
respectively, and digit 3 combines two trees. -/
namespace SetLogic.Code
open Tree

def pushNat : Nat → Nat → Nat
  | 0, s => 4*s
  | n+1, s => 4 * pushNat (n/2) s + n%2 + 1
termination_by n _ => n
decreasing_by omega

def push : Tree → Nat → Nat
  | .lit n, s => pushNat n s
  | .fork a b, s => 4 * push a (push b s) + 3

def pack (a : Tree) := push a 1

def act : Nat → List Tree → Option (List Tree)
  | 0, ts => some (lit 0 :: ts)
  | 1, .lit n :: ts => some (lit (2*n+1) :: ts)
  | 2, .lit n :: ts => some (lit (2*n+2) :: ts)
  | 3, a :: b :: ts => some (fork a b :: ts)
  | _, _ => none

def stack (k : Nat) : Option (List Tree) :=
  if k = 0 then none
  else if k = 1 then some []
  else (stack (k/4)).bind (act (k%4))
termination_by k
decreasing_by omega

def unpack (k : Nat) : Option Tree :=
  match stack k with
  | some [a] => some a
  | _ => none

theorem stack_one : stack 1 = some [] := by rw [stack]; rfl

theorem stack_pos {s : Nat} {ts} (h : stack s = some ts) : 0 < s := by
  cases s with
  | zero => simp [stack] at h
  | succ => exact Nat.succ_pos _

theorem stack_digit {s : Nat} {ts} (h : stack s = some ts) {i : Nat} (hi : i < 4) :
    stack (4*s+i) = act i ts := by
  have := stack_pos h
  rw [stack, ite_eq_right (by omega), ite_eq_right (by omega), show (4*s+i)/4 = s by omega,
    show (4*s+i)%4 = i by omega, h]
  rfl

theorem stack_pushNat (n : Nat) {s : Nat} {ts} (h : stack s = some ts) :
    stack (pushNat n s) = some (lit n :: ts) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [pushNat]; exact stack_digit h (i := 0) (by omega)
    | succ n =>
      rw [pushNat, Nat.add_assoc, stack_digit (ih (n/2) (by omega)) (by omega)]
      rcases show n%2 = 0 ∨ n%2 = 1 by omega with h₀ | h₁
      · rw [h₀]
        simp [act, show 2*(n/2)+1 = n+1 by omega]
      · rw [h₁]
        simp [act, show 2*(n/2)+2 = n+1 by omega]

theorem stack_push (a : Tree) {s : Nat} {ts} (h : stack s = some ts) :
    stack (push a s) = some (a :: ts) := by
  induction a generalizing s ts with
  | lit n => exact stack_pushNat n h
  | fork a b ha hb => rw [push, stack_digit (ha (hb h)) (by omega)]; rfl

@[simp] theorem unpack_pack (a : Tree) : unpack (pack a) = some a := by
  simp [unpack, pack, stack_push a stack_one]

def repack : List Tree → Nat
  | [] => 1
  | a :: ts => push a (repack ts)

theorem act_code (i : Nat) (ts us : List Tree) :
    act i ts = some us → repack us = 4 * repack ts + i := by
  fun_cases act i ts <;> intro h
  · cases h
    simp [repack, push, pushNat]
  · rename_i n rest
    cases h
    simp only [repack, push]
    rw [pushNat, show 2*n/2 = n by omega, show 2*n%2 = 0 by omega]
  · rename_i n rest
    cases h
    simp only [repack, push]
    rw [pushNat, show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]
  · cases h
    rfl
  · contradiction

theorem repack_stack {s : Nat} {ts : List Tree} (h : stack s = some ts) :
    repack ts = s := by
  induction s using Nat.strongRecOn generalizing ts with
  | ind s ih =>
    rw [stack] at h
    split at h
    · contradiction
    · split at h
      · cases h
        rw [repack]
        omega
      · obtain ⟨us, hu, hv⟩ := Option.bind_eq_some_iff.mp h
        rw [act_code _ _ _ hv, ih (s/4) (by omega) hu]
        omega

theorem pack_unpack {s : Nat} {a : Tree} (h : unpack s = some a) : pack a = s := by
  unfold unpack at h
  split at h
  · rename_i b hb
    cases h
    exact repack_stack hb
  · contradiction

end SetLogic.Code

namespace SetLogic.Henkin
open Code Code.Tree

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
  | .decide (n := n) ρ A => pack (fork (lit n) (fork (recordEnv ρ) (fork (lit 0) (writeF A))))
  | .witness (n := n) ρ A => pack (fork (lit n) (fork (recordEnv ρ) (fork (lit 1) (writeF A))))

def readTask : Tree → Option Task
  | fork (lit n) (fork a (fork (lit 0) b)) => return .decide (← readEnv n a) (← readF n b)
  | fork (lit n) (fork a (fork (lit 1) b)) => return .witness (← readEnv n a) (← readF (n+1) b)
  | _ => none

def agenda (i : Nat) : Task :=
  ((unpack i).bind readTask).getD (.decide Fin.elim0 pair)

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

end SetLogic.Henkin

/-! Classical completeness for the specified object calculus. Validity in every
countable model suffices for derivability. -/
namespace SetLogic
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
  ad x := ∃ i, ∀ {k : Nat} (f : Nat → Fin k),
    Deriv Ax (.ad (f x) :: (chain p i).out.map (copy f))

theorem truth (A : F n) :
    Sat (canonical p) ρ A ↔ Holds p ρ A := by
  induction A with
  | mem _ _ | ad _ => rfl
  | nmem i j =>
    change ¬ Holds p ρ (.mem i j) ↔ Holds p ρ (neg (.mem i j))
    exact (holds_neg ..).symm
  | nad i =>
    change ¬ Holds p ρ (.ad i) ↔ Holds p ρ (neg (.ad i))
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

end SetLogic
