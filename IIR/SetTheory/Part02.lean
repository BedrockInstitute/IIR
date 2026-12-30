import IIR.SetTheory.Part01

set_option autoImplicit false

section
/-! 证书只含数字和二叉结点。公式中的变元按当前元数逐个检查。 -/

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

end SetLogic.Code

end

section
/-! 四进制后序串。读到末端哨兵 1 时栈为空。0 压入零，1、2 置末位，3 合并两树。 -/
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

end SetLogic.Code

end

section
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

end

section
/-! 经典元定理。对所有可数模型成立即在指定的对象演算可推导。 -/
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

end

section
/-! 传递集内部的有界矩阵。
    结论只陈述 h 满足 H 与原附加公理，尚不把它读成全码满足。 -/
namespace SetLogic
variable {D : Type} {M : Model D} {n : Nat}

abbrev one {α : Type} (p : α) := cons p (n := 0) Fin.elim0
abbrev two {α : Type} (x p : α) := cons x (one p)
abbrev three {α : Type} (y x p : α) := cons y (two x p)

namespace Basis
variable (b : Basis)

end Basis

end SetLogic

end

section
/-! 从原公理逐条读出的规则。没有额外的分离、收集或外部良基条件。 -/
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

theorem KPRules.nonempty {M : Model D} (k : KPRules M) : Nonempty D :=
  let ⟨x, _⟩ := k.inf
  ⟨x⟩

/-- 模型 h 的真值与原语法的相对化一致。 -/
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

end
