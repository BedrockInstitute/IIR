module

public import IIR.Results.Theorems

@[expose] public section

set_option autoImplicit false

/-!
# Unbounded search with a termination proof

The proof of eventual success has no run-time content. Only the predicate
and the current natural number enter the loop.
-/
namespace IIR.Effective

open SetLogic.Code (Tree unpack pack)
variable (p : Nat → Bool)

def failed (y x : Nat) := y = x+1 ∧ p x ≠ true

theorem terminates (h : ∃ n, p n = true) : Acc (failed p) 0 := by
  obtain ⟨k,e⟩ := h
  suffices g : ∀ m i : Nat, p (i+m) = true → Acc (failed p) i from
    g k 0 (by simpa using e)
  intro m
  induction m with
  | zero =>
    intro i b
    exact .intro i fun _ t => False.elim (t.2 b)
  | succ m ih =>
    intro i b
    apply Acc.intro
    intro j a
    exact ih j (by rwa [show j+m = i+m.succ by have := a.1; omega])

def first (x : Nat) (a : Acc (failed p) x) : {k : Nat // p k = true} :=
  if e : p x = true then ⟨x,e⟩
  else first (x+1) (a.inv ⟨rfl,e⟩)
termination_by (⟨x,a⟩ : {n // Acc (failed p) n})
decreasing_by exact ⟨rfl,e⟩

def decode (n : Nat) : Tree := (unpack n).getD (.lit 0)

@[simp] theorem named (a : Tree) : decode (pack a) = a := by
  simp [decode,SetLogic.Code.unpack_pack]

def search (test : Tree → Bool) (w : ∃ t, test t = true) : {t : Tree // test t = true} :=
  let k := first (test ∘ decode) 0 (terminates _ (by
    obtain ⟨a,h⟩ := w
    exact ⟨pack a, by simp [h]⟩))
  ⟨decode k.val,k.property⟩

end IIR.Effective

/-!
# An effective notation for arguments in an IIR derivation

These are total enumerators of finite syntax. Arbitrary input can name
an object in more than one way. An inference is admitted only after
all its premises have actually been checked.
-/
namespace IIR.Effective
open SetLogic.Code (Tree)
open SetLogic.Code.Tree

def digit : Tree → Nat
  | .lit n => n
  | .fork .. => 0

def boolean : Bool → Tree
  | false => lit 0
  | true => lit 1

def readBool (p : Tree) := digit p == 1

@[simp] theorem readBoolean (b : Bool) : readBool (boolean b) = b := by
  cases b <;> rfl

def levels (r : Levels) :=
  let tag := match r.shape with
    | .plain => 0
    | .indexed n => n+1
  fork (lit tag) (fork (lit r.i) (lit r.j))

def readLevels : Tree → Levels
  | .fork (.lit 0) (.fork I J) => ⟨.plain,digit I,digit J⟩
  | .fork (.lit (n+1)) (.fork I J) => ⟨.indexed n,digit I,digit J⟩
  | _ => ⟨.plain,0,0⟩

@[simp] theorem levelsOK (r : Levels) : readLevels (levels r) = r := by
  obtain ⟨_ | n,i,j⟩ := r <;> rfl

def writeSymbol : Symbol → Tree
  | .sigma i j => .fork (.lit 0) (.fork (lit i) (lit j))
  | .pair i j => .fork (.lit 1) (.fork (lit i) (lit j))
  | .fst i j => .fork (.lit 2) (.fork (lit i) (lit j))
  | .snd i j => .fork (.lit 3) (.fork (lit i) (lit j))
  | .unit i => .fork (.lit 4) (lit i)
  | .star i => .fork (.lit 5) (lit i)
  | .bool => .lit 6
  | .yes => .lit 7
  | .no => .lit 8
  | .cases i => .fork (.lit 9) (lit i)
  | .eq i => .fork (.lit 10) (lit i)
  | .refl i => .fork (.lit 11) (lit i)
  | .path i j => .fork (.lit 12) (.fork (lit i) (lit j))
  | .sig r => .fork (.lit 13) (levels r)
  | .stop r => .fork (.lit 14) (levels r)
  | .arg r => .fork (.lit 15) (levels r)
  | .recField r => .fork (.lit 16) (levels r)
  | .fold r l => .fork (.lit 17) (.fork (levels r) (lit l))
  | .fam r => .fork (.lit 18) (levels r)
  | .intro r => .fork (.lit 19) (levels r)
  | .out r => .fork (.lit 20) (levels r)
  | .elim r l => .fork (.lit 21) (.fork (levels r) (lit l))

def readSymbol : Tree → Symbol
  | .fork (.lit 0) (.fork i j) => .sigma (digit i) (digit j)
  | .fork (.lit 1) (.fork i j) => .pair (digit i) (digit j)
  | .fork (.lit 2) (.fork i j) => .fst (digit i) (digit j)
  | .fork (.lit 3) (.fork i j) => .snd (digit i) (digit j)
  | .fork (.lit 4) i => .unit (digit i)
  | .fork (.lit 5) i => .star (digit i)
  | .lit 6 => .bool
  | .lit 7 => .yes
  | .lit 8 => .no
  | .fork (.lit 9) i => .cases (digit i)
  | .fork (.lit 10) i => .eq (digit i)
  | .fork (.lit 11) i => .refl (digit i)
  | .fork (.lit 12) (.fork i j) => .path (digit i) (digit j)
  | .fork (.lit 13) r => .sig (readLevels r)
  | .fork (.lit 14) r => .stop (readLevels r)
  | .fork (.lit 15) r => .arg (readLevels r)
  | .fork (.lit 16) r => .recField (readLevels r)
  | .fork (.lit 17) (.fork r l) => .fold (readLevels r) (digit l)
  | .fork (.lit 18) r => .fam (readLevels r)
  | .fork (.lit 19) r => .intro (readLevels r)
  | .fork (.lit 20) r => .out (readLevels r)
  | .fork (.lit 21) (.fork r l) => .elim (readLevels r) (digit l)
  | _ => .bool

@[simp] theorem backSymbol (s : Symbol) : readSymbol (writeSymbol s) = s := by
  cases s <;> simp [writeSymbol, readSymbol, digit]

def writeRule : Rule → Tree
  | .proj₁ i j => .fork (.lit 0) (.fork (lit i) (lit j))
  | .proj₂ i j => .fork (.lit 1) (.fork (lit i) (lit j))
  | .surjective i j => .fork (.lit 2) (.fork (lit i) (lit j))
  | .singleton i => .fork (.lit 3) (lit i)
  | .boolean i b => .fork (.lit 4) (.fork (lit i) (boolean b))
  | .transport i j => .fork (.lit 5) (.fork (lit i) (lit j))
  | .stop r l => .fork (.lit 6) (.fork (levels r) (lit l))
  | .arg r l => .fork (.lit 7) (.fork (levels r) (lit l))
  | .recField r l => .fork (.lit 8) (.fork (levels r) (lit l))
  | .out r => .fork (.lit 9) (levels r)
  | .elim r l => .fork (.lit 10) (.fork (levels r) (lit l))

def readRule : Tree → Rule
  | .fork (.lit 0) (.fork i j) => .proj₁ (digit i) (digit j)
  | .fork (.lit 1) (.fork i j) => .proj₂ (digit i) (digit j)
  | .fork (.lit 2) (.fork i j) => .surjective (digit i) (digit j)
  | .fork (.lit 3) i => .singleton (digit i)
  | .fork (.lit 4) (.fork i b) => .boolean (digit i) (readBool b)
  | .fork (.lit 5) (.fork i j) => .transport (digit i) (digit j)
  | .fork (.lit 6) (.fork r l) => .stop (readLevels r) (digit l)
  | .fork (.lit 7) (.fork r l) => .arg (readLevels r) (digit l)
  | .fork (.lit 8) (.fork r l) => .recField (readLevels r) (digit l)
  | .fork (.lit 9) r => .out (readLevels r)
  | .fork (.lit 10) (.fork r l) => .elim (readLevels r) (digit l)
  | _ => .singleton 0

@[simp] theorem backRule (s : Rule) : readRule (writeRule s) = s := by
  cases s <;> simp [writeRule, readRule, digit]

mutual
  def term : Expr → Tree
    | .U i => fork (lit 0) (lit i)
    | .q => lit 1
    | .const s => fork (lit 2) (writeSymbol s)
    | .pi a b => fork (lit 3) (fork (term a) (term b))
    | .lam t => fork (lit 4) (term t)
    | .app f x => fork (lit 5) (fork (term f) (term x))
    | .sub t σ => fork (lit 6) (fork (term t) (substitution σ))
  def substitution : Sub → Tree
    | .nil => lit 0
    | .id => lit 1
    | .p => lit 2
    | .comp σ τ => fork (lit 3) (fork (substitution σ) (substitution τ))
    | .snoc σ t => fork (lit 4) (fork (substitution σ) (term t))
end

mutual
  def readTerm : Tree → Expr
    | .fork (.lit 0) (.lit i) => .U i
    | .fork (.lit 2) s => .const (readSymbol s)
    | .fork (.lit 3) (.fork a b) => .pi (readTerm a) (readTerm b)
    | .fork (.lit 4) t => .lam (readTerm t)
    | .fork (.lit 5) (.fork f x) => .app (readTerm f) (readTerm x)
    | .fork (.lit 6) (.fork t σ) => .sub (readTerm t) (readSub σ)
    | _ => .q
  def readSub : Tree → Sub
    | .lit 1 => .id
    | .lit 2 => .p
    | .fork (.lit 3) (.fork σ τ) => .comp (readSub σ) (readSub τ)
    | .fork (.lit 4) (.fork σ t) => .snoc (readSub σ) (readTerm t)
    | _ => .nil
end

mutual
  @[simp] theorem termOK (e : Expr) : readTerm (term e) = e := by
    cases e with
    | U | q => rfl
    | const s => simp only [term,readTerm,backSymbol]
    | pi a b => rw [term,readTerm,termOK a,termOK b]
    | lam t => rw [term,readTerm,termOK t]
    | app f x => rw [term,readTerm,termOK f,termOK x]
    | sub t σ => rw [term,readTerm,termOK t,substOK σ]
  @[simp] theorem substOK (σ : Sub) : readSub (substitution σ) = σ := by
    cases σ with
    | nil | id | p => rfl
    | comp σ τ => rw [substitution,readSub,substOK σ,substOK τ]
    | snoc σ t => rw [substitution,readSub,substOK σ,termOK t]
end

def context : Ctx → Tree
  | [] => lit 0
  | t :: Γ => fork (term t) (context Γ)

def readCtx : Tree → Ctx
  | .lit _ => []
  | .fork t Γ => readTerm t :: readCtx Γ

@[simp] theorem ctxOK (Γ : Ctx) : readCtx (context Γ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih => simp only [context,readCtx,termOK,ih]

def decBy {A : Type} (encode : A → Tree) (decode : Tree → A)
    (h : ∀ x, decode (encode x) = x) : DecidableEq A := fun x y =>
  if e : encode x = encode y then
    isTrue ((h x).symm.trans ((congrArg decode e).trans (h y)))
  else isFalse fun k => e (congrArg encode k)

scoped instance : DecidableEq Expr := decBy term readTerm termOK
scoped instance : DecidableEq Sub := decBy substitution readSub substOK

deriving instance DecidableEq for Goal

end IIR.Effective
