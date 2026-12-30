import Std

set_option autoImplicit false

section
/-! 的纯集合语言及其辅助谓词。变量用反向 de Bruijn 次序。 -/
namespace SetLogic

inductive F : Nat → Type where
  | mem {n : Nat} : Fin n → Fin n → F n
  | nmem {n : Nat} : Fin n → Fin n → F n
  | ad {n : Nat} : Fin n → F n
  | nad {n : Nat} : Fin n → F n
  | and {n : Nat} : F n → F n → F n
  | or {n : Nat} : F n → F n → F n
  | all {n : Nat} : F (n+1) → F n
  | ex {n : Nat} : F (n+1) → F n
  deriving DecidableEq

def neg {n : Nat} : F n → F n
  | .mem x y => .nmem x y
  | .nmem x y => .mem x y
  | .ad x => .nad x
  | .nad x => .ad x
  | .and A B => .or (neg A) (neg B)
  | .or A B => .and (neg A) (neg B)
  | .all A => .ex (neg A)
  | .ex A => .all (neg A)

variable {m n : Nat}

def imp (A B : F n) : F n := .or (neg A) B
def ball (x : Fin n) (A : F (n+1)) : F n := .all (.or (.nmem 0 x.succ) A)
def bex (x : Fin n) (A : F (n+1)) : F n := .ex (.and (.mem 0 x.succ) A)

def subeq (x y : Fin n) : F n := ball x (.mem 0 y.succ)
def eqv (x y : Fin n) : F n := .and (subeq x y) (subeq y x)
def tran (x : Fin n) : F n := ball x (subeq 0 x.succ)
def infinite (x : Fin n) : F n :=
  .and (bex x (subeq 0 0)) (ball x (bex x.succ (.mem (Fin.succ 0) 0)))

abbrev Ren (m n : Nat) := Fin m → Fin n
def cons {α : Type} (x : α) (ρ : Fin n → α) : Fin (n+1) → α :=
  Fin.cases x ρ
@[simp] theorem cons_zero {α : Type} (x : α) (ρ : Fin n → α) :
    cons x ρ 0 = x := rfl
@[simp] theorem cons_succ {α : Type} (x : α) (ρ : Fin n → α) (i : Fin n) :
    cons x ρ i.succ = ρ i := rfl

def up (ρ : Ren m n) : Ren (m+1) (n+1) := cons 0 (fun i => (ρ i).succ)
def ren {m n : Nat} (ρ : Ren m n) : F m → F n
  | .mem x y => .mem (ρ x) (ρ y)
  | .nmem x y => .nmem (ρ x) (ρ y)
  | .ad x => .ad (ρ x)
  | .nad x => .nad (ρ x)
  | .and A B => .and (ren ρ A) (ren ρ B)
  | .or A B => .or (ren ρ A) (ren ρ B)
  | .all A => .all (ren (up ρ) A)
  | .ex A => .ex (ren (up ρ) A)

def wk (A : F n) : F (n+1) := ren Fin.succ A
def inst (A : F (n+1)) (x : Fin n) : F n := ren (cons x id) A
def close : {n : Nat} → F n → F 0
  | 0, A => A
  | _+1, A => close (.all A)
def embed (C : F 0) : F n := ren Fin.elim0 C

def restrict {n : Nat} (d : Fin n) : F n → F n
  | .mem x y => .mem x y
  | .nmem x y => .nmem x y
  | .ad x => .ad x
  | .nad x => .nad x
  | .and A B => .and (restrict d A) (restrict d B)
  | .or A B => .or (restrict d A) (restrict d B)
  | .all A => ball d (restrict d.succ A)
  | .ex A => bex d (restrict d.succ A)

inductive Pure : {n : Nat} → F n → Prop where
  | pos {n : Nat} {x y : Fin n} : Pure (.mem x y)
  | negative {n : Nat} {x y : Fin n} : Pure (.nmem x y)
  | both {n : Nat} {A B : F n} : Pure A → Pure B → Pure (.and A B)
  | join {n : Nat} {A B : F n} : Pure A → Pure B → Pure (.or A B)
  | each {n : Nat} {A : F (n+1)} : Pure A → Pure (.all A)
  | some {n : Nat} {A : F (n+1)} : Pure A → Pure (.ex A)

inductive Matrix : {n : Nat} → F n → Prop where
  | pos {n : Nat} {x y : Fin n} : Matrix (.mem x y)
  | negated {n : Nat} {x y : Fin n} : Matrix (.nmem x y)
  | both {n : Nat} {A B : F n} : Matrix A → Matrix B → Matrix (.and A B)
  | either {n : Nat} {A B : F n} : Matrix A → Matrix B → Matrix (.or A B)
  | every {n : Nat} {x : Fin n} {A} : Matrix A → Matrix (ball x A)
  | some {n : Nat} {x : Fin n} {A} : Matrix A → Matrix (bex x A)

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

end SetLogic

end

section
/-! 两套理论共同使用 的 KP。L 和 δ 是固定的句法参数。 -/
namespace SetLogic
variable {n m : Nat}

def shift₂ : Ren n (n+2) := fun i => i.succ.succ

def ext : F 0 := .all (.all (.all (imp (eqv 2 1) (imp (.mem 2 0) (.mem 1 0)))))
def found (A : F (n+1)) : F n :=
  imp (.all (imp (ball 0 (ren (up Fin.succ) A)) A)) (.all A)
def pair : F 0 := .all (.all (.ex (.and (.mem 2 0) (.mem 1 0))))
def unionAx : F 0 := .all (.ex (ball 1 (ball 0 (.mem 0 2))))
def infAx : F 0 := .ex (infinite 0)
def separate (A : F (n+1)) : F n :=
  .all (.ex (.and (ball 0 (.and (.mem 0 2) (ren (up shift₂) A)))
                   (ball 1 (imp (ren (up shift₂) A) (.mem 0 1)))))
def collect (A : F (n+2)) : F n :=
  .all (imp (ball 0 (.ex (ren (up (up Fin.succ)) A)))
            (.ex (ball 1 (bex 1 (ren (up (up shift₂)) A)))))

inductive KP : AxSet where
  | extAx : KP ext
  | ind {n : Nat} (A : F (n+1)) : Pure A → KP (close (found A))
  | pairAx : KP pair
  | union : KP unionAx
  | inf : KP infAx
  | sep {n : Nat} (A : F (n+1)) : Matrix A → KP (close (separate A))
  | col {n : Nat} (A : F (n+2)) : Matrix A → KP (close (collect A))

abbrev Fragment := List {C : F 0 // KP C}
def inside (d : Fin n) : Fragment → F n
  | [] => .and (tran d) (bex d (infinite 0))
  | C :: L => .and (restrict d (embed C.val)) (inside d L)

def parameters : {n : Nat} → Ren n m → Fin m → F m → F m
  | 0, _, _, R => R
  | _+1, ρ, d, R => .and (.mem (ρ 0) d) (parameters (fun k => ρ k.succ) d R)

structure Basis where
  table : Fragment
  delta : F 3
  bounded : Matrix delta

namespace Basis
variable (b : Basis)

/-- P(p) 的矩阵按 y, x, p 编址。 -/
def total : F 1 := .all (.ex b.delta)

/-- 参数 p 在 d 中，A(d) 成立，且 d 核验 P(p)。 -/
def localTotal : F 2 :=
  .and (.mem 1 0) (.and (inside 0 b.table) (restrict 0 (wk b.total)))

def rule : F 0 := .all (imp b.total (.ex b.localTotal))

end Basis

end SetLogic

end

section
namespace SetLogic

structure Model (D : Type) where
  mem : D → D → Prop
  ad : D → Prop

variable {D : Type} (M : Model D)

def Sat {n : Nat} (ρ : Fin n → D) : F n → Prop
  | .mem x y => M.mem (ρ x) (ρ y)
  | .nmem x y => ¬ M.mem (ρ x) (ρ y)
  | .ad x => M.ad (ρ x)
  | .nad x => ¬ M.ad (ρ x)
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

@[simp] theorem sat_ball (x : Fin n) (A : F (n+1)) :
    Sat M ρ (ball x A) ↔ ∀ z, M.mem z (ρ x) → Sat M (cons z ρ) A := by
  simp only [ball, Sat, cons_zero, cons_succ]
  grind

@[simp] theorem sat_bex (x : Fin n) (A : F (n+1)) :
    Sat M ρ (bex x A) ↔ ∃ z, M.mem z (ρ x) ∧ Sat M (cons z ρ) A := by
  simp [bex, Sat]

theorem cons_up (f : Ren m n) (z : D) :
    cons z ρ ∘ up f = cons z (ρ ∘ f) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem sat_ren (f : Ren m n) (A : F m) :
    Sat M ρ (ren f A) ↔ Sat M (ρ ∘ f) A := by
  induction A generalizing n <;> simp_all [ren, Sat, cons_up, Function.comp_apply]

@[simp] theorem sat_close (A : F n) :
    TrueIn M (close A) ↔ ∀ σ, Sat M σ A := by
  induction n with
  | zero =>
    constructor
    · intro h σ
      have e : σ = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [e]
      exact h
    · intro h
      exact h _
  | succ n ih =>
    rw [close, ih]
    simp only [Sat]
    constructor
    · intro h σ
      have e : σ = cons (σ 0) (fun i => σ i.succ) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [e]
      exact h _ _
    · intro h σ x
      exact h _
end SetLogic

end

section
/-! 只使用 的九条规则。 -/
namespace SetLogic

variable {k m n : Nat} {Ax : AxSet}

@[simp] theorem neg_neg (A : F n) : neg (neg A) = A := by
  induction A <;> simp [neg, *]

@[simp] theorem ren_neg (f : Ren m n) (A : F m) : ren f (neg A) = neg (ren f A) := by
  induction A generalizing n <;> simp [ren, neg, *]

@[simp] theorem up_comp (f : Ren m n) (g : Ren k m) :
    up f ∘ up g = up (f ∘ g) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem ren_comp (f : Ren m n) (g : Ren k m) (A : F k) :
    ren f (ren g A) = ren (f ∘ g) A := by
  induction A generalizing m n <;> simp [ren, *]

@[simp] theorem up_id : up (id : Ren n n) = id := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem ren_id (A : F n) : ren id A = A := by
  induction A <;> simp [ren, *]

@[simp] theorem ren_embed (f : Ren m n) (C : F 0) :
    ren f (embed C) = embed C := by
  rw [embed, embed, ren_comp]
  exact congrArg (fun g => ren g C) (funext fun i => Fin.elim0 i)

theorem ren_inst (f : Ren m n) (A : F (m+1)) (i : Fin m) :
    ren f (inst A i) = inst (ren (up f) A) (f i) := by
  rw [inst, inst, ren_comp, ren_comp]
  apply congrArg (fun g => ren g A)
  funext j
  cases j using Fin.cases <;> rfl

theorem ren_lift (f : Ren m n) (Γ : Seq m) :
    (lift Γ).map (ren (up f)) = lift (Γ.map (ren f)) := by
  simp only [lift, List.map_map]
  apply congrArg (fun g => Γ.map g)
  funext A
  simp only [Function.comp_apply, wk, ren_comp]
  rfl

theorem Deriv.rename {Γ : Seq m} (p : Deriv Ax Γ) (f : Ren m n) :
    Deriv Ax (Γ.map (ren f)) := by
  induction p generalizing n with
  | init A => simpa using Deriv.init (Ax := Ax) (ren f A)
  | ax h => simpa using Deriv.ax (n := n) h
  | sub h _ ih => exact .sub (List.map_subset _ h) (ih f)
  | cut A _ _ ih jh =>
    apply Deriv.cut (ren f A) (ih f)
    simpa using jh f
  | and _ _ ih jh => exact .and (ih f) (jh f)
  | or _ ih => exact .or (ih f)
  | all _ ih =>
    simp only [List.map_cons, ren]
    apply Deriv.all
    simpa only [List.map_cons, ren_lift] using ih (up f)
  | ex A i _ ih =>
    simp only [List.map_cons, ren]
    apply Deriv.ex _ (f i)
    simpa only [List.map_cons, ren_inst] using ih f
  | fresh _ ih =>
    apply Deriv.fresh
    simpa only [ren_lift] using ih (up f)

variable {D : Type} {M : Model D}

end SetLogic

end

section
/-! 有界式对改名和对偶封闭。反射中携带的每张有限表都给出有界式。 -/
namespace SetLogic

variable {m n : Nat} {A B : F n}

theorem Matrix.pure (h : Matrix A) : Pure A := by
  induction h with
  | pos => exact .pos
  | negated => exact .negative
  | both _ _ ih jh => exact .both ih jh
  | either _ _ ih jh => exact .join ih jh
  | every _ ih => exact .each (.join .negative ih)
  | some _ ih => exact .some (.both .pos ih)

theorem Matrix.dual (h : Matrix A) : Matrix (neg A) := by
  induction h with
  | pos => exact .negated
  | negated => exact .pos
  | both _ _ ih jh => exact .either ih jh
  | either _ _ ih jh => exact .both ih jh
  | every _ ih => exact .some ih
  | some _ ih => exact .every ih

theorem Matrix.rename (h : Matrix A) (r : Ren n m) : Matrix (ren r A) := by
  induction h generalizing m with
  | pos => exact .pos
  | negated => exact .negated
  | both _ _ ih jh => exact .both (ih r) (jh r)
  | either _ _ ih jh => exact .either (ih r) (jh r)
  | every _ ih => exact .every (ih (up r))
  | some _ ih => exact .some (ih (up r))

theorem Pure.dual (h : Pure A) : Pure (neg A) := by
  induction h with
  | pos => exact .negative
  | negative => exact .pos
  | both _ _ ih jh => exact .join ih jh
  | join _ _ ih jh => exact .both ih jh
  | each _ ih => exact .some ih
  | some _ ih => exact .each ih

theorem Pure.imp (h : Pure A) (j : Pure B) : Pure (imp A B) := .join h.dual j

theorem Pure.rename (h : Pure A) (r : Ren n m) : Pure (ren r A) := by
  induction h generalizing m with
  | pos => exact .pos
  | negative => exact .negative
  | both _ _ ih jh => exact .both (ih r) (jh r)
  | join _ _ ih jh => exact .join (ih r) (jh r)
  | each _ ih => exact .each (ih (up r))
  | some _ ih => exact .some (ih (up r))

theorem Pure.closed (h : Pure A) : Pure (close A) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.each h)

theorem Pure.within (h : Pure A) (d : Fin n) : Matrix (restrict d A) := by
  induction h with
  | pos => exact .pos
  | negative => exact .negated
  | both _ _ ih jh => exact .both (ih d) (jh d)
  | join _ _ ih jh => exact .either (ih d) (jh d)
  | each _ ih => exact .every (ih d.succ)
  | some _ ih => exact .some (ih d.succ)

theorem matrix_subeq (x y : Fin n) : Matrix (subeq x y) := .every .pos
theorem matrix_infinite (x : Fin n) : Matrix (infinite x) :=
  .both (.some (matrix_subeq 0 0)) (.every (.some .pos))
theorem matrix_tran (x : Fin n) : Matrix (tran x) := .every (matrix_subeq 0 x.succ)

theorem KP.pure {C : F 0} (h : KP C) : Pure C := by
  cases h with
  | extAx => exact .each (.each (.each (.imp
      (.both (matrix_subeq 2 1).pure (matrix_subeq 1 2).pure) (.imp .pos .pos))))
  | ind A a =>
    apply Pure.closed
    exact .imp (.each (.imp (.each (.join .negative (a.rename _))) a)) (.each a)
  | pairAx => exact .each (.each (.some (.both .pos .pos)))
  | union => exact .each (.some (.each (.join .negative (.each (.join .negative .pos)))))
  | inf => exact .some (matrix_infinite _).pure
  | sep A a =>
    apply Pure.closed
    exact .each (.some (.both
      (.each (.join .negative (.both .pos (a.pure.rename _))))
      (.each (.join .negative (.imp (a.pure.rename _) .pos)))))
  | col A a =>
    apply Pure.closed
    exact .each (.imp
      (.each (.join .negative (.some (a.pure.rename _))))
      (.some (.each (.join .negative (.some (.both .pos (a.pure.rename _)))))))

theorem matrix_inside (d : Fin n) (L : Fragment) : Matrix (inside d L) := by
  induction L with
  | nil => exact .both (matrix_tran d) (.some (matrix_infinite _))
  | cons C _ ih => exact .both ((C.property.pure.rename Fin.elim0).within d) ih

namespace Basis
variable (b : Basis)

theorem pure_total : Pure b.total := .each (.some b.bounded.pure)
theorem mat_local : Matrix b.localTotal :=
  .both .pos (.both (matrix_inside _ _) ((b.pure_total.rename Fin.succ).within 0))
theorem pure_rule : Pure b.rule := .each (.imp b.pure_total (.some b.mat_local.pure))

end Basis
end SetLogic

end

section
/-! 相对满足在同一关系上给每个量词加界。传递性足以给出纯有界式的绝对性。 -/
namespace SetLogic

variable {D : Type} (M : Model D) (d : D)
def Transitive := ∀ ⦃x y⦄, M.mem x d → M.mem y x → M.mem y d
def Infinite := (∃ x, M.mem x d) ∧ ∀ x, M.mem x d → ∃ y, M.mem y d ∧ M.mem x y

def Scoped {n : Nat} (ρ : Fin n → D) : F n → Prop
  | .mem x y => M.mem (ρ x) (ρ y)
  | .nmem x y => ¬ M.mem (ρ x) (ρ y)
  | .ad x => M.ad (ρ x)
  | .nad x => ¬ M.ad (ρ x)
  | .and A B => Scoped ρ A ∧ Scoped ρ B
  | .or A B => Scoped ρ A ∨ Scoped ρ B
  | .all A => ∀ x, M.mem x d → Scoped (cons x ρ) A
  | .ex A => ∃ x, M.mem x d ∧ Scoped (cons x ρ) A

def Within (C : F 0) := Scoped M d Fin.elim0 C

variable {m n : Nat} (ρ : Fin n → D)
def Members := ∀ i, M.mem (ρ i) d

theorem Members.extend {M : Model D} {d : D} {ρ : Fin n → D} {x}
    (h : Members M d ρ) (e : M.mem x d) : Members M d (cons x ρ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ i => exact h i

@[simp] theorem sat_restrict (i : Fin n) (A : F n) :
    Sat M ρ (restrict i A) ↔ Scoped M (ρ i) ρ A := by
  induction A with
  | all A ih => rw [restrict, sat_ball, Scoped]; simp only [ih, cons_succ]
  | ex A ih => rw [restrict, sat_bex, Scoped]; simp only [ih, cons_succ]
  | _ => simp_all [restrict, Scoped, Sat]

@[simp] theorem scoped_ren (f : Ren m n) (A : F m) :
    Scoped M d ρ (ren f A) ↔ Scoped M d (ρ ∘ f) A := by
  induction A generalizing n <;> simp_all [ren, Scoped, cons_up, Function.comp_apply]

@[simp] theorem scoped_embed (C : F 0) :
    Scoped M d ρ (embed C) ↔ Within M d C := by
  rw [embed, scoped_ren, Within]
  exact iff_of_eq (congrArg (fun σ => Scoped M d σ C) (funext (fun i => Fin.elim0 i)))

@[simp] theorem scoped_wk (x : D) (A : F n) :
    Scoped M d (cons x ρ) (wk A) ↔ Scoped M d ρ A := by
  rw [wk, scoped_ren]
  rfl

@[simp] theorem scoped_ball (x : Fin n) (A : F (n+1)) :
    Scoped M d ρ (ball x A) ↔
      ∀ z, M.mem z d → M.mem z (ρ x) → Scoped M d (cons z ρ) A := by
  simp only [ball, Scoped, cons_zero, cons_succ]
  grind

@[simp] theorem scoped_bex (x : Fin n) (A : F (n+1)) :
    Scoped M d ρ (bex x A) ↔
      ∃ z, M.mem z d ∧ M.mem z (ρ x) ∧ Scoped M d (cons z ρ) A := by
  simp [bex, Scoped]

theorem Matrix.absolute {M : Model D} {d : D} {ρ : Fin n → D} {A : F n} (h : Matrix A)
    (tr : Transitive M d) (e : Members M d ρ) :
    Scoped M d ρ A ↔ Sat M ρ A := by
  induction h with
  | pos | negated => rfl
  | both _ _ ih jh => rw [Scoped, Sat, ih e, jh e]
  | either _ _ ih jh => rw [Scoped, Sat, ih e, jh e]
  | @every n i A _ ih =>
    rw [scoped_ball, sat_ball]
    constructor
    · intro f z hz
      have zd := tr (e i) hz
      exact (ih (e.extend zd)).mp (f z zd hz)
    · intro f z zd hz
      exact (ih (e.extend zd)).mpr (f z hz)
  | @some n i A _ ih =>
    rw [scoped_bex, sat_bex]
    constructor
    · rintro ⟨z, zd, hz, h⟩
      exact ⟨z, hz, (ih (e.extend zd)).mp h⟩
    · rintro ⟨z, hz, h⟩
      have zd := tr (e i) hz
      exact ⟨z, zd, hz, (ih (e.extend zd)).mpr h⟩

theorem sat_subeq (i j : Fin n) :
    Sat M ρ (subeq i j) ↔ ∀ x, M.mem x (ρ i) → M.mem x (ρ j) := by
  simp [subeq, Sat]

theorem sat_tran (i : Fin n) : Sat M ρ (tran i) ↔ Transitive M (ρ i) := by
  simp only [tran, sat_ball, sat_subeq, cons_zero, cons_succ, Transitive]
  exact ⟨fun h x y hx hy => h x hx y hy, fun h x hx y hy => h hx hy⟩

theorem sat_infinite (i : Fin n) : Sat M ρ (infinite i) ↔ Infinite M (ρ i) := by
  simp [infinite, sat_subeq, Sat, Infinite]
  exact fun _ _ => Iff.rfl

def Interior (L : Fragment) : Prop :=
  Transitive M d ∧ (∃ x, M.mem x d ∧ Infinite M x) ∧ ∀ C ∈ L, Within M d C.val

theorem Interior.trans {M : Model D} {d : D} {L : Fragment}
    (h : Interior M d L) : Transitive M d := h.1

theorem Interior.inhabited {M : Model D} {d : D} {L : Fragment}
    (h : Interior M d L) : ∃ x, M.mem x d := by
  obtain ⟨x, xh, _⟩ := h.2.1
  exact ⟨x, xh⟩

theorem sat_inside (i : Fin n) (L : Fragment) :
    Sat M ρ (inside i L) ↔ Interior M (ρ i) L := by
  induction L with
  | nil => simp [inside, Sat, sat_tran, sat_infinite, Interior]
  | cons C L ih =>
    rw [inside, Sat, sat_restrict, scoped_embed, ih]
    simp only [Interior, List.forall_mem_cons]
    grind

theorem sat_parameters (r : Ren m n) (i : Fin n) (A : F n) :
    Sat M ρ (parameters r i A) ↔ Members M (ρ i) (ρ ∘ r) ∧ Sat M ρ A := by
  induction m with
  | zero =>
    rw [parameters]
    exact ⟨fun h => ⟨fun j => Fin.elim0 j, h⟩, fun h => h.2⟩
  | succ m ih =>
    rw [parameters, Sat, Sat, ih]
    constructor
    · rintro ⟨hx, h, a⟩
      refine ⟨?_, a⟩
      intro j
      cases j using Fin.cases with
      | zero => exact hx
      | succ j => exact h j
    · rintro ⟨h,a⟩
      exact ⟨h 0, fun j => h j.succ, a⟩

end SetLogic

end

section
/-! 参照 Foundation/LK 的两类稠密集，按 的九条规则证明。 -/
namespace SetLogic.Henkin

structure Ground where
  arity : Nat
  env : Fin arity → Nat
  body : F arity

variable {n k : Nat} {Ax : AxSet}
abbrev point (ρ : Fin n → Nat) (A : F n) := Ground.mk n ρ A
def copy (f : Nat → Fin k) (g : Ground) := ren (f ∘ g.env) g.body

/-- 列中的式子要求同时为假。若对任何名字替换均可推导，该列就不可用。 -/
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

end
