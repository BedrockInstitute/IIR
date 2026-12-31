module

public import IIR.SetTheory.Reflection

@[expose] public section

set_option autoImplicit false

/-! Constructors for bounded formulas. Each nested binder provides a fresh variable
and a renaming of the old ones. -/

namespace SetLogic.Seven

structure Expr (n : Nat) where
  form : F n
  cert : Matrix form

namespace Expr

variable {n : Nat}

def mem (x y : Fin n) : Expr n := ⟨.mem x y, .pos⟩
def nmem (x y : Fin n) : Expr n := ⟨.nmem x y, .negated⟩
def conj (A B : Expr n) : Expr n := ⟨.and A.form B.form, .both A.cert B.cert⟩
def disj (A B : Expr n) : Expr n := ⟨.or A.form B.form, .either A.cert B.cert⟩
def each (x : Fin n) (A : Expr (n+1)) : Expr n := ⟨ball x A.form, .every A.cert⟩
def some (x : Fin n) (A : Expr (n+1)) : Expr n := ⟨bex x A.form, .some A.cert⟩
def same (x y : Fin n) : Expr n :=
  ⟨eqv x y, .both (.every .pos) (.every .pos)⟩

def all₁ (x : Fin n) (K : Fin (n+1) → Ren n (n+1) → Expr (n+1)) : Expr n :=
  each x (K 0 Fin.succ)

def ex₁ (x : Fin n) (K : Fin (n+1) → Ren n (n+1) → Expr (n+1)) : Expr n :=
  some x (K 0 Fin.succ)

def ex₂ (x : Fin n) (K : Fin (n+2) → Fin (n+2) → Ren n (n+2) → Expr (n+2)) : Expr n :=
  ex₁ x fun u f => ex₁ (f x) fun v g => K (g u) v (g ∘ f)

def ex₃ (x : Fin n)
    (K : Fin (n+3) → Fin (n+3) → Fin (n+3) → Ren n (n+3) → Expr (n+3)) : Expr n :=
  ex₂ x fun u v f => ex₁ (f x) fun w g => K (g u) (g v) w (g ∘ f)

def ex₄ (x : Fin n)
    (K : Fin (n+4) → Fin (n+4) → Fin (n+4) → Fin (n+4) → Ren n (n+4) → Expr (n+4)) : Expr n :=
  ex₂ x fun u v f => ex₂ (f x) fun w z g => K (g u) (g v) w z (g ∘ f)

def exUnion (x : Fin n)
    (K : Fin (n+2) → Ren n (n+2) → Expr (n+2)) : Expr n :=
  ex₁ x fun u f => ex₁ u fun v g => K v (g ∘ f)

end Expr

open Expr
variable {n : Nat}

/-- The empty set serves as tag zero and as the initial variable index. -/
def empty (z : Fin n) : Expr n := all₁ z fun w f => nmem w (f z)
def single (z x : Fin n) : Expr n :=
  conj (mem x z) (all₁ z fun w f => same w (f x))
def exactPair (z x y : Fin n) : Expr n :=
  conj (mem x z) (conj (mem y z)
    (all₁ z fun w f => disj (same w (f x)) (same w (f y))))

/-- Express z = ⟨x,y⟩, allowing x and y to coincide. -/
def ordered (z x y : Fin n) : Expr n :=
  ex₂ z fun p q f =>
    conj (single p (f x)) (conj (exactPair q (f x) (f y)) (exactPair (f z) p q))

/-- The successor of a tag is its singleton. The caller binds the tag itself in A. -/
def tag : (k : Nat) → {n : Nat} → Fin n → Fin n → Expr n
  | 0, _, _, z => empty z
  | k+1, _, A, z => ex₁ A fun p f => conj (single (f z) p) (tag k (f A) p)

/-- Encode triples [k,i,j] and records [1,e,d] by right-associated pairing. -/
def tagged (k : Nat) (A r i j : Fin n) : Expr n :=
  ex₂ A fun t q f =>
    conj (tag k (f A) t) (conj (ordered (f r) t q) (ordered q (f i) (f j)))

def lookupRow (A r i d x : Fin n) : Expr n :=
  ex₃ A fun t q s f =>
    conj (tag 0 (f A) t) (conj (ordered (f r) t q)
      (conj (ordered q (f i) s) (ordered s (f d) (f x))))

def truthRow (A r e d : Fin n) : Expr n := tagged 1 A r e d

/-- Each of the two table queries witnesses one row. The query does not recursively
verify the whole table. -/
def lookup (A R i d x : Fin n) : Expr n :=
  ex₁ R fun r f => lookupRow (f A) r (f i) (f d) (f x)

def truth (A R e d : Fin n) : Expr n :=
  ex₁ R fun r f => truthRow (f A) r (f e) (f d)

/-- Unpack p = ⟨x,y⟩ one pair at a time, using a finite union bound for each
component. -/
def unpack (p : Fin n)
    (K : Fin (n+4) → Fin (n+4) → Ren n (n+4) → Expr (n+4)) : Expr n :=
  exUnion p fun x f => exUnion (f p) fun y g =>
    conj (ordered (g (f p)) (g x) y) (K (g x) y (g ∘ f))

end SetLogic.Seven

/-! Eight kinds of rows for the bounded truth table. The table R and the auxiliary set
A have separate bounds. -/

namespace SetLogic.Seven

open Expr
variable {n : Nat}

/-- Read the first entry, with both tag and variable index zero. -/
def here (A r : Fin n) : Expr n :=
  ex₄ A fun i d x b f =>
    conj (lookupRow (f A) (f r) i d x) (conj (empty i) (ordered d x b))

/-- Read a successor index. Recursive references use only rows of R. -/
def there (A R r : Fin n) : Expr n :=
  ex₄ A fun k i d x f => ex₂ (f A) fun y b g =>
    let w := g ∘ f
    conj (lookupRow (w A) (w r) (g k) (g d) (g x))
      (conj (single (g k) (g i))
        (conj (ordered (g d) y b) (lookup (w A) (w R) (g i) b (g x))))

/-- The other six kinds of records first check [1,e,d] and e = [k,i,j], then use the
decoded i, j and d. -/
def instruction (k : Nat) (A r : Fin n)
    (K : Fin (n+4) → Fin (n+4) → Fin (n+4) → Ren n (n+4) → Expr (n+4)) : Expr n :=
  ex₄ A fun e i j d f =>
    conj (truthRow (f A) (f r) e d) (conj (tagged k (f A) e i j) (K i j d f))

def posRow (A R r : Fin n) : Expr n :=
  instruction 0 A r fun i j d f => ex₂ (f A) fun x y g =>
    let a := g (f A)
    let b := g (f R)
    conj (lookup a b (g i) (g d) x) (conj (lookup a b (g j) (g d) y) (mem x y))

def negRow (A R r : Fin n) : Expr n :=
  instruction 1 A r fun i j d f => ex₂ (f A) fun x y g =>
    let a := g (f A)
    let b := g (f R)
    conj (lookup a b (g i) (g d) x) (conj (lookup a b (g j) (g d) y) (nmem x y))

def andRow (A R r : Fin n) : Expr n :=
  instruction 2 A r fun c e d f =>
    conj (truth (f A) (f R) c d) (truth (f A) (f R) e d)

def orRow (A R r : Fin n) : Expr n :=
  instruction 3 A r fun c e d f =>
    disj (truth (f A) (f R) c d) (truth (f A) (f R) e d)

def pushed (A R c y d : Fin n) : Expr n :=
  ex₁ A fun s f => conj (ordered s (f y) (f d)) (truth (f A) (f R) (f c) s)

/-- The universal quantifier ranges over the actual b read from the environment,
independently of the bounds A and R. -/
def allRow (A R r : Fin n) : Expr n :=
  instruction 4 A r fun i c d f => ex₁ (f A) fun b g =>
    let a := g (f A)
    let t := g (f R)
    conj (lookup a t (g i) (g d) b)
      (all₁ b fun y h => pushed (h a) (h t) (h (g c)) y (h (g d)))

def exRow (A R r : Fin n) : Expr n :=
  instruction 5 A r fun i c d f => ex₁ (f A) fun b g =>
    let a := g (f A)
    let t := g (f R)
    conj (lookup a t (g i) (g d) b)
      (ex₁ b fun y h => pushed (h a) (h t) (h (g c)) y (h (g d)))

/-- Use a fixed disjunction without requiring the record to lie on any particular
finite syntax tree. -/
def check (A R r : Fin n) : Expr n :=
  disj (here A r) (disj (there A R r)
    (disj (posRow A R r) (disj (negRow A R r)
      (disj (andRow A R r) (disj (orRow A R r)
        (disj (allRow A R r) (exRow A R r)))))))

def book (A R : Fin n) : Expr n :=
  all₁ R fun r f => check (f A) (f R) r

/-- Pack(e,x,a,Y) finds a verified table in Y witnessing the truth of e at ⟨x,a⟩. -/
def pack (e x a Y : Fin n) : Expr n :=
  ex₂ Y fun A R f => ex₁ A fun v g =>
    conj (ordered v (g (f x)) (g (f a)))
      (conj (book (g A) (g R)) (truth (g A) (g R) (g (f e)) v))

/-- U(q,x,Y) explicitly requires the witness y to belong to Y. -/
def verify (q x Y : Fin n) : Expr n :=
  unpack q fun e a f => ex₃ (f Y) fun y A R g => ex₂ A fun v w h =>
    let s := h ∘ g
    conj (ordered v (s (f x)) (s a))
      (conj (ordered w (h y) v)
        (conj (book (h A) (h R)) (truth (h A) (h R) (s e) w)))

/-- For p = ⟨0,q⟩, unpack q as ⟨e,a⟩. -/
def first (Y x p : Fin n) : Expr n :=
  unpack p fun t q f => conj (empty t) (verify q (f x) (f Y))

/-- For p = ⟨1,[e,f,a]⟩, the outer tag 1 is the singleton of the empty set. -/
def second (Y x p : Fin n) : Expr n :=
  unpack p fun t q f =>
    conj (ex₁ t fun u g => conj (empty u) (single (g t) u))
      (unpack q fun e l g => unpack l fun r a h =>
        let s := h ∘ g ∘ f
        disj (pack (h e) (s x) a (s Y)) (pack r (s x) a (s Y)))

def audit (Y x p : Fin n) : Expr n := disj (first Y x p) (second Y x p)

end SetLogic.Seven

/-! Uniform membership tests for finite fragments. -/

namespace SetLogic.Seven

open Expr

/-- Number the variables of each matrix starting with the most recently bound one. -/
def sPair : Expr 3 := disj (same 0 1) (same 0 2)
def sUnion : Expr 2 := ex₁ 1 fun u f => mem (f 0) u
def sRow : Expr 2 :=
  ex₁ 1 fun Y f => ex₂ Y fun A R g =>
    conj (book A R) (mem (g (f 0)) R)
def sPack : Expr 4 :=
  ex₁ 1 fun Y f => pack (f 2) (f 0) (f 3) Y

def C : F 3 := (audit 0 1 2).form
theorem bounded : Matrix C := (audit 0 1 2).cert

def sepEntry {n : Nat} (A : Expr (n+1)) : {φ : F 0 // KP φ} :=
  ⟨close (separate A.form), .sep A.form A.cert⟩
def colEntry : {φ : F 0 // KP φ} := ⟨close (collect C), .col C bounded⟩

def table : Fragment :=
  [⟨pair, .pairAx⟩, ⟨unionAx, .union⟩,
   sepEntry sPair, sepEntry sUnion, sepEntry sRow, sepEntry sPack, colEntry]

def basis : Basis := ⟨table, C, bounded⟩

end SetLogic.Seven

/-! Use one parametrised three-block reflection formula. Inside the smaller domain, if
a domain satisfying the six clauses still collects replies for the specified parameter
set, require replies to every input. Otherwise require replies to the parameters in
that set individually. -/
namespace SetLogic.OneMatrix
variable {D : Type} {M : Model D} {n : Nat}

abbrev six : Fragment := Seven.table.take 6

variable (b : Basis)

theorem nil (ρ : Fin n → D) : ρ ∘ (Fin.elim0 : Ren 0 n) = Fin.elim0 := funext fun i => Fin.elim0 i

end SetLogic.OneMatrix

/-! In KP, first collect actual replies on z. Apply membership induction to the
resulting domain satisfying the six clauses to find such a domain with no member of
the same kind. -/
namespace SetLogic.OneMatrix
variable {D : Type} {M : Model D} {n : Nat} (b : Basis)

def HasSix (M : Model D) := ∀ z, ∃ h, M.mem z h ∧ Interior M h six

end SetLogic.OneMatrix
