module

public import Std

@[expose] public section

/-!
# Universe levels and the cost of closed accessibility proofs

We compare derivability with induction in all extensional models of a
set theory. Both tests take the same binary primitive recursive program.
The model test includes nonstandard arguments. The last theorem gives
separating strict well-orders on the ordinary natural numbers.

The only two definition slots are syntax data, `tables` and `target`.
They supply the annotated primitive declarations and equations, and the
translation of a program into a closed type. The solution selects the
specified tables and translation. Inspect those two assignments to
identify the particular presentation. The rules, cost counts and entire
model test are fixed here. The model separation result uses neither slot.
For example it supplies a program with region (0, 4). Classification
therefore forces a proof at (4, 0) and at (2, 1), but rules one out at
(3, 0). These tests constrain the two values jointly, without claiming
their uniqueness. To check them, follow `Builder.finished` in
IIR/Constructors/OrdinaryReduction.lean and `Counting.allPoints` in
IIR/Induction/Recursion.lean.
-/

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 720000

/-! ## The calculus

The data level is the maximum of the index and field levels for an
indexed signature. An ordinary signature has no separate index. -/

namespace IIR

/-- Uniform or indexed family with given index level. -/
inductive Shape where
  | plain
  | indexed (index : Nat)
  deriving DecidableEq, Repr

/-- Level i bounds ordinary fields and recursive branching, and j is the output level.
The index type has its own independent level. -/
structure Levels where
  shape : Shape
  i : Nat
  j : Nat
  deriving DecidableEq, Repr

namespace Levels

/-- Joint bound on indices and fields. -/
def data (r : Levels) := match r.shape with
  | .plain => r.i
  | .indexed k => max r.i k

end Levels

/-- Π-types, universes and substitutions belong to the syntax itself. The remaining
operations are constants that admit partial application. -/
inductive Symbol where
  | sigma (i j : Nat)
  | pair (i j : Nat)
  | fst (i j : Nat)
  | snd (i j : Nat)
  | unit (i : Nat)
  | star (i : Nat)
  | bool
  | yes
  | no
  | cases (i : Nat)
  | eq (i : Nat)
  | refl (i : Nat)
  | path (i j : Nat)
  | sig (r : Levels)
  | stop (r : Levels)
  | arg (r : Levels)
  | recField (r : Levels)
  | fold (r : Levels) (l : Nat)
  | fam (r : Levels)
  | intro (r : Levels)
  | out (r : Levels)
  | elim (r : Levels) (l : Nat)
  deriving DecidableEq, Repr

/-- Labels for the computation equations of the primitives. -/
inductive Rule where
  | proj₁ (i j : Nat)
  | proj₂ (i j : Nat)
  | surjective (i j : Nat)
  | singleton (i : Nat)
  | boolean (i : Nat) (b : Bool)
  | transport (i j : Nat)
  | stop (r : Levels) (l : Nat)
  | arg (r : Levels) (l : Nat)
  | recField (r : Levels) (l : Nat)
  | out (r : Levels)
  | elim (r : Levels) (l : Nat)
  deriving Repr, DecidableEq

end IIR

/-! Terms retain the domain and codomain at every application and the
substitution target context and original type at each pullback. Contexts put
the newest variable first. A map can be extended by a term using snoc. -/

namespace GeneralIIR

mutual
  /-- Annotated raw terms with explicit substitution. -/
  inductive Term where
    | U (i : Nat)
    | q
    | const (s : IIR.Symbol)
    | pi (A B : Term)
    | lam (A B body : Term)
    | app (A B fn arg : Term)
    | sub (Δ : List Term) (A t : Term) (σ : Arr)

  /-- Substitutions between contexts. -/
  inductive Arr where
    | nil
    | id
    | p
    | comp (Δ : List Term) (σ τ : Arr)
    | snoc (A : Term) (σ : Arr) (t : Term)
end

/-- A list of types, newest first. -/
abbrev Context := List Term

/-- Extend a substitution under a binder. -/
def Arr.lift (Γ : Context) (A : Term) (σ : Arr) : Arr :=
  .snoc A (.comp Γ σ .p) .q

/-- Substitute t for the newest variable. -/
def Arr.atArg (A t : Term) : Arr := .snoc A .id t

/-- The universe level of a type in the source is part of its pullback. -/
def pull (Δ : Context) (i : Nat) (A : Term) (σ : Arr) : Term :=
  .sub Δ (.U i) A σ

/-- Instantiate a dependent codomain at t. -/
def inst (Γ : Context) (j : Nat) (A B t : Term) : Term :=
  pull (A :: Γ) j B (.atArg A t)

/-- Weaken f and apply it to the newest variable. -/
def applyLast (Γ : Context) (i j : Nat) (A B f : Term) : Term :=
  .app (pull Γ i A .p) (pull (A :: Γ) j B (.lift (A :: Γ) A .p))
    (.sub Γ (.pi A B) f .p) .q

/-- One closed declaration per symbol and two sides of a closed equation per rule. -/
structure Display where
  level : IIR.Symbol → Nat
  type : IIR.Symbol → Term
  lawType : IIR.Rule → Term
  lhs : IIR.Rule → Term
  rhs : IIR.Rule → Term

/-- A declaration is closed. Its type in an arbitrary context is its
pullback along the unique map to the empty context. -/
def Display.localType (d : Display) (s : IIR.Symbol) :=
  pull [] (d.level s) (d.type s) .nil

/-- Context, substitution and typing judgments. -/
inductive Cell where
  | context (Γ Δ : Context)
  | arrow (Γ : Context) (σ τ : Arr) (Δ : Context)
  | term (Γ : Context) (t u A : Term)

/-- Context formation. -/
abbrev Cell.ok (Γ : Context) := context Γ Γ
/-- Substitution typing. -/
abbrev Cell.map (Γ : Context) (σ : Arr) (Δ : Context) := arrow Γ σ σ Δ
/-- Term typing. -/
abbrev Cell.has (Γ : Context) (t A : Term) := term Γ t t A
/-- Type formation in universe i. -/
abbrev Cell.ty (Γ : Context) (A : Term) (i : Nat) := has Γ A (.U i)

/-- Finite derivation trees of context, substitution and term equality.
Reflexive instances give the formation and typing judgments. The rule
for computation checks formation and the typing of both sides. -/
inductive Tree (d : Display) : Cell → Type where
  | empty : Tree d (.ok [])
  | extend {Γ Δ A B i} :
      Tree d (.context Γ Δ) → Tree d (.term Γ A B (.U i)) →
      Tree d (.context (A :: Γ) (B :: Δ))
  | contextSymm {Γ Δ} : Tree d (.context Γ Δ) → Tree d (.context Δ Γ)
  | contextTrans {Γ Δ Θ} : Tree d (.context Γ Δ) → Tree d (.context Δ Θ) →
      Tree d (.context Γ Θ)
  | arrowSymm {Γ Δ σ τ} : Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ τ σ Δ)
  | arrowTrans {Γ Δ σ τ ρ} : Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ τ ρ Δ) →
      Tree d (.arrow Γ σ ρ Δ)
  | symm {Γ t u A} : Tree d (.term Γ t u A) → Tree d (.term Γ u t A)
  | trans {Γ t u v A} : Tree d (.term Γ t u A) → Tree d (.term Γ u v A) →
      Tree d (.term Γ t v A)
  | changeEnds {Γ Γ' Δ Δ' σ τ} :
      Tree d (.context Γ Γ') → Tree d (.context Δ Δ') →
      Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ' σ τ Δ')
  | changeBase {Γ Δ t u A} :
      Tree d (.context Γ Δ) → Tree d (.term Γ t u A) → Tree d (.term Δ t u A)
  | convert {Γ t u A B i} :
      Tree d (.term Γ t u A) → Tree d (.term Γ A B (.U i)) → Tree d (.term Γ t u B)

  | terminal {Γ} : Tree d (.ok Γ) → Tree d (.map Γ .nil [])
  | unique {Γ σ} : Tree d (.map Γ σ []) → Tree d (.arrow Γ σ .nil [])
  | identity {Γ} : Tree d (.ok Γ) → Tree d (.map Γ .id Γ)
  | comp {Γ Δ Δ' Θ σ τ ρ θ} :
      Tree d (.context Δ Δ') → Tree d (.arrow Δ σ τ Θ) → Tree d (.arrow Γ ρ θ Δ) →
      Tree d (.arrow Γ (.comp Δ σ ρ) (.comp Δ' τ θ) Θ)
  | leftId {Γ Δ σ} : Tree d (.map Γ σ Δ) →
      Tree d (.arrow Γ (.comp Δ .id σ) σ Δ)
  | rightId {Γ Δ σ} : Tree d (.map Γ σ Δ) →
      Tree d (.arrow Γ (.comp Γ σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Tree d (.map Θ σ Ξ) → Tree d (.map Δ τ Θ) → Tree d (.map Γ ρ Δ) →
      Tree d (.arrow Γ (.comp Δ (.comp Θ σ τ) ρ) (.comp Θ σ (.comp Δ τ ρ)) Ξ)
  | weaken {Γ A i} : Tree d (.ty Γ A i) → Tree d (.map (A :: Γ) .p Γ)
  | last {Γ A i} : Tree d (.ty Γ A i) →
      Tree d (.has (A :: Γ) .q (pull Γ i A .p))
  | snoc {Γ Δ A A' i σ τ t u} :
      Tree d (.term Δ A A' (.U i)) → Tree d (.arrow Γ σ τ Δ) →
      Tree d (.term Γ t u (pull Δ i A σ)) →
      Tree d (.arrow Γ (.snoc A σ t) (.snoc A' τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Tree d (.ty Δ A i) → Tree d (.map Γ σ Δ) → Tree d (.has Γ t (pull Δ i A σ)) →
      Tree d (.arrow Γ (.comp (A :: Δ) .p (.snoc A σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Tree d (.ty Δ A i) → Tree d (.map Γ σ Δ) → Tree d (.has Γ t (pull Δ i A σ)) →
      Tree d (.term Γ (.sub (A :: Δ) (pull Δ i A .p) .q (.snoc A σ t)) t (pull Δ i A σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Tree d (.ty Θ A i) → Tree d (.map Δ σ Θ) → Tree d (.has Δ t (pull Θ i A σ)) →
      Tree d (.map Γ τ Δ) →
      Tree d (.arrow Γ (.comp Δ (.snoc A σ t) τ)
        (.snoc A (.comp Δ σ τ) (.sub Δ (pull Θ i A σ) t τ)) (A :: Θ))
  | snocId {Γ A i} :
      Tree d (.ty Γ A i) → Tree d (.arrow (A :: Γ) (.snoc A .p .q) .id (A :: Γ))

  | subst {Γ Δ Δ' A A' i t u σ τ} :
      Tree d (.context Δ Δ') → Tree d (.term Δ A A' (.U i)) →
      Tree d (.term Δ t u A) → Tree d (.arrow Γ σ τ Δ) →
      Tree d (.term Γ (.sub Δ A t σ) (.sub Δ' A' u τ) (pull Δ i A σ))
  | substId {Γ A t} :
      Tree d (.has Γ t A) → Tree d (.term Γ (.sub Γ A t .id) t A)
  | substComp {Γ Δ Θ A i σ τ t} :
      Tree d (.ty Θ A i) → Tree d (.has Θ t A) → Tree d (.map Δ σ Θ) → Tree d (.map Γ τ Δ) →
      Tree d (.term Γ (.sub Δ (pull Θ i A σ) (.sub Θ A t σ) τ)
        (.sub Θ A t (.comp Δ σ τ)) (pull Θ i A (.comp Δ σ τ)))
  | univ {Γ} (i : Nat) : Tree d (.ok Γ) → Tree d (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Tree d (.map Γ σ Δ) →
      Tree d (.term Γ (.sub Δ (.U (i+1)) (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Tree d (.ty Δ A i) → Tree d (.ty (A :: Δ) B j) → Tree d (.map Γ σ Δ) →
      Tree d (.term Γ (pull Δ (max i j) (.pi A B) σ)
        (.pi (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))) (.U (max i j)))

  | lam {Γ A A' B B' i j t u} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term (A :: Γ) t u B) →
      Tree d (.term Γ (.lam A B t) (.lam A' B' u) (.pi A B))
  | app {Γ A A' B B' i j f g t u} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term Γ f g (.pi A B)) → Tree d (.term Γ t u A) →
      Tree d (.term Γ (.app A B f t) (.app A' B' g u) (inst Γ j A B t))
  | beta {Γ A B i j t u} :
      Tree d (.ty Γ A i) → Tree d (.ty (A :: Γ) B j) →
      Tree d (.has (A :: Γ) t B) → Tree d (.has Γ u A) →
      Tree d (.term Γ (.app A B (.lam A B t) u)
        (.sub (A :: Γ) B t (.atArg A u)) (inst Γ j A B u))
  | eta {Γ A B i j f} :
      Tree d (.ty Γ A i) → Tree d (.ty (A :: Γ) B j) → Tree d (.has Γ f (.pi A B)) →
      Tree d (.term Γ (.lam A B (applyLast Γ i j A B f)) f (.pi A B))
  | lamSub {Γ Δ A B i j t σ} :
      Tree d (.ty Δ A i) → Tree d (.ty (A :: Δ) B j) → Tree d (.has (A :: Δ) t B) →
      Tree d (.map Γ σ Δ) →
      Tree d (.term Γ (.sub Δ (.pi A B) (.lam A B t) σ)
        (.lam (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))
          (.sub (A :: Δ) B t (.lift Γ A σ))) (pull Δ (max i j) (.pi A B) σ))

  | constant {Γ} (s : IIR.Symbol) : Tree d (.ok Γ) → Tree d (.ty [] (d.type s) (d.level s)) →
      Tree d (.has Γ (.const s) (d.localType s))
  | constSub {Γ Δ σ} (s : IIR.Symbol) :
      Tree d (.ok Γ) → Tree d (.map Γ σ Δ) → Tree d (.ty [] (d.type s) (d.level s)) →
      Tree d (.term Γ (.sub Δ (d.localType s) (.const s) σ) (.const s) (d.localType s))
  | compute {i} (r : IIR.Rule) :
      Tree d (.ty [] (d.lawType r) i) →
      Tree d (.has [] (d.lhs r) (d.lawType r)) →
      Tree d (.has [] (d.rhs r) (d.lawType r)) →
      Tree d (.term [] (d.lhs r) (d.rhs r) (d.lawType r))

end GeneralIIR

namespace Stratification.FiniteBounds
open IIR GeneralIIR

/-- A primitive symbol or equation label. -/
abbrev Head := Sum Symbol Rule

/-- Primitive symbols and equations in every subtree, including declaration checks. -/
def heads {d : Display} {g : Cell} : Tree d g → List Head
  | .empty => []
  | .extend p q => heads p ++ heads q
  | .contextSymm p => heads p
  | .contextTrans p q => heads p ++ heads q
  | .arrowSymm p => heads p
  | .arrowTrans p q => heads p ++ heads q
  | .symm p => heads p
  | .trans p q => heads p ++ heads q
  | .changeEnds p q t => heads p ++ heads q ++ heads t
  | .changeBase p q => heads p ++ heads q
  | .convert p q => heads p ++ heads q
  | .terminal p => heads p
  | .unique p => heads p
  | .identity p => heads p
  | .comp p q t => heads p ++ heads q ++ heads t
  | .leftId p => heads p
  | .rightId p => heads p
  | .assoc p q t => heads p ++ heads q ++ heads t
  | .weaken p => heads p
  | .last p => heads p
  | .snoc p q t => heads p ++ heads q ++ heads t
  | .first p q t => heads p ++ heads q ++ heads t
  | .second p q t => heads p ++ heads q ++ heads t
  | .snocComp p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .snocId p => heads p
  | .subst p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .substId p => heads p
  | .substComp p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .univ _ p => heads p
  | .univSub _ p => heads p
  | .pi p q => heads p ++ heads q
  | .piSub p q t => heads p ++ heads q ++ heads t
  | .lam p q t => heads p ++ heads q ++ heads t
  | .app p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .beta p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .eta p q t => heads p ++ heads q ++ heads t
  | .lamSub p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .constant s p q => [.inl s] ++ heads p ++ heads q
  | .constSub s p q t => [.inl s] ++ heads p ++ heads q ++ heads t
  | .compute r p q t => [.inr r] ++ heads p ++ heads q ++ heads t

/-- A data level counts if the signature permits branching at the full
data level and its output type can live strictly higher. The test concerns
the parameters of the primitive. It never inspects a particular branch. -/
def active (r : Levels) : List Nat :=
  if r.j ≤ r.data ∨ r.i < r.data then [] else [r.data]

/-- Charge the family, introduction, decoding, elimination and the two
associated equations. Signature codes have no charge of their own. -/
def dataLevels : Head → List Nat
  | .inl (.fam r) | .inl (.intro r) | .inl (.out r) | .inl (.elim r _) => active r
  | .inr (.out r) | .inr (.elim r _) => active r
  | _ => []

end Stratification.FiniteBounds

namespace GeneralIIR.Measure
open Stratification.FiniteBounds
variable {d : Display} {g : Cell}

/-- The indices at all universe introductions and substitutions of a universe. -/
def levels : {g : Cell} → Tree d g → List Nat
  | _, .empty => []
  | _, .univ i p | _, .univSub i p => i :: levels p
  | _, .contextSymm p | _, .arrowSymm p | _, .symm p | _, .terminal p | _, .unique p
  | _, .identity p | _, .leftId p | _, .rightId p | _, .weaken p | _, .last p
  | _, .snocId p | _, .substId p => levels p
  | _, .extend p q | _, .contextTrans p q | _, .arrowTrans p q | _, .trans p q
  | _, .changeBase p q | _, .convert p q | _, .pi p q | _, .constant _ p q =>
    levels p ++ levels q
  | _, .changeEnds p q t | _, .comp p q t | _, .assoc p q t | _, .snoc p q t
  | _, .first p q t | _, .second p q t | _, .piSub p q t | _, .lam p q t | _, .eta p q t
  | _, .constSub _ p q t | _, .compute _ p q t =>
    levels p ++ levels q ++ levels t
  | _, .snocComp p q t u | _, .subst p q t u | _, .substComp p q t u
  | _, .app p q t u | _, .beta p q t u | _, .lamSub p q t u =>
    levels p ++ levels q ++ levels t ++ levels u

/-- Count data levels with full-width branching and output strictly higher.
Traverse all premises, including declaration checks and computation rules. -/
def Uses (p : Tree d g) (j : Nat) := ∃ x ∈ heads p, j ∈ dataLevels x

end GeneralIIR.Measure

/-! ## The set-theoretic language and axioms

The new variable is numbered zero. The auxiliary predicate ad plays no
part in the induction, separation, collection or reflection schemes.
Pure selects membership formulas and Matrix selects their bounded fragment. -/

namespace SetLogic

/-- Formulas in negation normal form. -/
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

/-- Negation by duality. -/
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

/-- Universal quantification over x. -/
def ball (x : Fin n) (A : F (n+1)) : F n := .all (.or (.nmem 0 x.succ) A)
/-- Existential quantification over x. -/
def bex (x : Fin n) (A : F (n+1)) : F n := .ex (.and (.mem 0 x.succ) A)

/-- Assign x to variable zero and shift the rest. -/
def cons {α : Type} (x : α) (ρ : Fin n → α) : Fin (n+1) → α :=
  Fin.cases x ρ

/-- Formulas using only membership. -/
inductive Pure : {n : Nat} → F n → Prop where
  | pos {n : Nat} {x y : Fin n} : Pure (.mem x y)
  | negative {n : Nat} {x y : Fin n} : Pure (.nmem x y)
  | both {n : Nat} {A B : F n} : Pure A → Pure B → Pure (.and A B)
  | join {n : Nat} {A B : F n} : Pure A → Pure B → Pure (.or A B)
  | each {n : Nat} {A : F (n+1)} : Pure A → Pure (.all A)
  | some {n : Nat} {A : F (n+1)} : Pure A → Pure (.ex A)

/-- Bounded membership formulas. -/
inductive Matrix : {n : Nat} → F n → Prop where
  | pos {n : Nat} {x y : Fin n} : Matrix (.mem x y)
  | negated {n : Nat} {x y : Fin n} : Matrix (.nmem x y)
  | both {n : Nat} {A B : F n} : Matrix A → Matrix B → Matrix (.and A B)
  | either {n : Nat} {A B : F n} : Matrix A → Matrix B → Matrix (.or A B)
  | every {n : Nat} {x : Fin n} {A} : Matrix A → Matrix (ball x A)
  | some {n : Nat} {x : Fin n} {A} : Matrix A → Matrix (bex x A)

/-- A membership relation and an auxiliary predicate. -/
structure Model (D : Type) where
  mem : D → D → Prop
  ad : D → Prop

variable {D : Type} (M : Model D)

/-- Truth in M under assignment ρ. -/
def Sat {n : Nat} (ρ : Fin n → D) : F n → Prop
  | .mem x y => M.mem (ρ x) (ρ y)
  | .nmem x y => ¬ M.mem (ρ x) (ρ y)
  | .ad x => M.ad (ρ x)
  | .nad x => ¬ M.ad (ρ x)
  | .and A B => Sat ρ A ∧ Sat ρ B
  | .or A B => Sat ρ A ∨ Sat ρ B
  | .all A => ∀ x, Sat (cons x ρ) A
  | .ex A => ∃ x, Sat (cons x ρ) A

variable (d : D)

/-- Members of members of d are in d. -/
def Transitive := ∀ ⦃x y⦄, M.mem x d → M.mem y x → M.mem y d
/-- Inhabited with no maximal member. -/
def Infinite := (∃ x, M.mem x d) ∧ ∀ x, M.mem x d → ∃ y, M.mem y d ∧ M.mem x y

end SetLogic

namespace SetLogic

variable {D : Type} (M : Model D) {n : Nat}

/-- Having the same members. -/
def Same (x y : D) := ∀ z, M.mem z x ↔ M.mem z y

/-- Coextensional elements are equal. -/
def Extensional := ∀ x y, Same M x y → x = y
/-- Membership respects coextensionality. -/
def BaseExt := ∀ x y z, Same M x y → M.mem x z → M.mem y z

/-- Set induction for the predicate P. -/
def SetInd (P : D → Prop) :=
  (∀ x, (∀ y, M.mem y x → P y) → P x) → ∀ x, P x

/-- Separation using P. -/
def CanSeparate (P : D → Prop) :=
  ∀ a, ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ P x

/-- Bound witnesses to P over a given set. -/
def CanCollect (P : D → D → Prop) :=
  ∀ a, (∀ x, M.mem x a → ∃ y, P x y) →
    ∃ b, ∀ x, M.mem x a → ∃ y, M.mem y b ∧ P x y

/-- A common set for any two elements. -/
def PairBound := ∀ x y, ∃ p, M.mem x p ∧ M.mem y p
/-- A set covering the union. -/
def UnionBound := ∀ x, ∃ a, ∀ y, M.mem y x → ∀ z, M.mem z y → M.mem z a

/-- Pairing and union by bounds, an inhabited set without a last member,
set induction for every pure formula, bounded separation and bounded collection.
The model test below also takes actual equality of coextensional elements. -/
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

/-- The structure induced on the members of h. -/
def onDomain (h : D) : Model {x : D // M.mem x h} where
  mem x y := M.mem x.val y.val
  ad x := M.ad x.val

end SetLogic

/-! ## Primitive recursive programs

Kuratowski pairs code a tuple with the value at the end. Graphs need agree
on numerical inputs and outputs. We quantify over every algebra obeying
the recursion equations whose operations have such graphs in the model. -/

namespace SetLogic.Seven.Graph
variable {D : Type} (m : D → D → Prop)

/-- Some member of b satisfies P. -/
def someIn (b : D) (P : D → Prop) : Prop := ∃ x, m x b ∧ P x
/-- Every member of b satisfies P. -/
def allIn (b : D) (P : D → Prop) : Prop := ∀ x, m x b → P x
/-- Inclusion of sets. -/
def sub (x y : D) : Prop := ∀ z, m z x → m z y
/-- Mutual inclusion. -/
def same (x y : D) : Prop := sub m x y ∧ sub m y x
/-- No members. -/
def empty (z : D) : Prop := ∀ w, ¬m w z
/-- The singleton of x. -/
def single (z x : D) : Prop := m x z ∧ allIn m z (fun w => same m w x)
/-- The unordered pair of x and y. -/
def exactPair (z x y : D) : Prop :=
  m x z ∧ m y z ∧ allIn m z (fun w => same m w x ∨ same m w y)
/-- The Kuratowski pair of x and y. -/
def ordered (z x y : D) : Prop :=
  someIn m z fun p => someIn m z fun q =>
    single m p x ∧ exactPair m q x y ∧ exactPair m z p q

end SetLogic.Seven.Graph

namespace SetLogic

/-- Programs of arity n. Primitive recursion uses the first argument and
passes the preceding index, preceding result and remaining arguments to the step. -/
inductive PR : Nat → Type
  | null {n : Nat} : PR n
  | next : PR 1
  | var {n : Nat} (i : Fin n) : PR n
  | comp {m n : Nat} (f : PR m) (g : Fin m → PR n) : PR n
  | prec {n : Nat} (z : PR n) (s : PR (n+2)) : PR (n+1)

namespace PR
variable {D N : Type} {M : Model D} {w : D} {k m n : Nat}

/-- Evaluation on ordinary natural numbers. -/
def eval : {n : Nat} → PR n → (Fin n → Nat) → Nat
  | _, .null, _ => 0
  | _, .next, x => (x 0).succ
  | _, .var i, x => x i
  | _, .comp f g, x => eval f (fun i => eval (g i) x)
  | _, .prec z s, x =>
    let tail := fun i => x i.succ
    Nat.rec (eval z tail) (fun i u => eval s (cons i (cons u tail))) (x 0)

/-- Ordered argument tuple (y,x). -/
def args (y x : N) : Fin 2 → N := cons y (cons x Fin.elim0)
/-- The binary zero set on ordinary naturals. -/
def holds (q : PR 2) (y x : Nat) : Prop := eval q (args y x) = 0

/-- The same syntax satisfies the computation equations on external natural numbers
and on the internal naturals of a model. -/
structure Algebra (N : Type) where
  zero : N
  succ : N → N
  run : {n : Nat} → PR n → (Fin n → N) → N
  null {n : Nat} (x : Fin n → N) : run .null x = zero
  next (x : Fin 1 → N) : run .next x = succ (x 0)
  var {n : Nat} (i : Fin n) (x : Fin n → N) : run (.var i) x = x i
  comp {m n : Nat} (f : PR m) (g : Fin m → PR n) (x : Fin n → N) :
    run (.comp f g) x = run f (fun i => run (g i) x)
  base {n : Nat} (z : PR n) (s : PR (n+2)) (x : Fin n → N) : run (.prec z s) (cons zero x) = run z x
  step {n : Nat} (z : PR n) (s : PR (n+2)) (i : N) (x : Fin n → N) :
    run (.prec z s) (cons (succ i) x) =
      run s (cons i (cons (run (.prec z s) (cons i x)) x))

open Seven.Graph
/-- Elements of the internal number set w. -/
abbrev Digits (M : Model D) (w : D) := {x // M.mem x w}
/-- y is x together with x as a new member. -/
def Follows (M : Model D) (x y : D) :=
  M.mem x y ∧ sub M.mem x y ∧ ∀ z, M.mem z y → M.mem z x ∨ z = x
/-- Internal naturals with zero and successor. -/
structure Natural (M : Model D) (w : D) : Prop where
  trans : Transitive M w
  hereditary : ∀ x, M.mem x w → Transitive M x
  linear : ∀ x, M.mem x w → ∀ y, M.mem y w → M.mem x y ∨ x = y ∨ M.mem y x
  first : ∃ x, M.mem x w ∧ Seven.Graph.empty M.mem x
  closed : ∀ x, M.mem x w → ∃ y, M.mem y w ∧ Follows M x y
  cases : ∀ x, M.mem x w → Seven.Graph.empty M.mem x ∨ ∃ y, M.mem y x ∧ Follows M y x

/-- Induction for subsets of w in the model. -/
def SetInduction (M : Model D) (w : D) (r : Digits M w → Digits M w → Prop) : Prop :=
  ∀ X, sub M.mem X w →
    (∀ x : Digits M w, (∀ y : Digits M w, r y x → M.mem y.val X) → M.mem x.val X) →
    ∀ x : Digits M w, M.mem x.val X

/-- The binary zero set in the algebra. -/
def Algebra.rel (a : Algebra N) (q : PR 2) (y x : N) := a.run q (args y x) = a.zero

end PR
end SetLogic

namespace SetLogic.Line
variable {N : Type}

/-- Strict linear order. Well-foundedness is imposed separately. -/
structure Strict (r : N → N → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  total : ∀ {x y}, x ≠ y → r x y ∨ r y x

end SetLogic.Line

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
def tables : Display := by sorry

/-- The closed type asserting accessibility of every number for the
predecessor relation q(y,x)=0. The solution uses Annotated.AccAll. -/
def target : PR 2 → Term := by sorry

/-- One closed typing derivation witnesses both bounds. Count repeated
uses of an effective level only once. -/
abbrev accepts (h b : Nat) (q : PR 2) : Prop :=
  ∃ t, ∃ d : Tree tables (.term [] t t (target q)), (∀ i ∈ levels d, i < h) ∧
    ∃ L : List Nat, L.length ≤ b ∧ ∀ i, Uses d i → i ∈ L

/-- Exact classification for every binary PR program, including those
which give no linear order. The height and budget constrain a single proof. -/
theorem classification (h b : Nat) (q : PR 2) :
    accepts h b q ↔ reference h b q := by sorry

/-- With the bounds removed, the same test uses one theory requiring
Mahlo chains of all external finite lengths. The chains may be unrelated. -/
theorem unbounded (q : PR 2) :
    (∃ t, Nonempty (Tree tables (.term [] t t (target q)))) ↔
    ∀ {X : Type} (M : Model X), Extensional M → KPRules M →
      (∀ n, ∃ d, chain M (mahlo M) (mahlo M) n d) → inductionTest M q := by sorry

/-- Among heights at least two, inclusion of the accepted programs is
the lexicographic order of effective count, truncated at height minus one,
and height. -/
theorem inclusion (k b j c : Nat) :
    (∀ q, accepts (k+2) b q → accepts (j+2) c q) ↔
      min b (k+1) < min c (j+1) ∨ min b (k+1) = min c (j+1) ∧ k ≤ j := by sorry

/-- Each accepted program has one of the following complete cost regions. -/
theorem shape (q : PR 2) (p : ∃ h b, accepts h b q) :
    ∃ b s, 2 ≤ s ∧ b+1 ≤ s ∧ ∀ h c, accepts h c q ↔ region b s h c := by sorry

/-- Every feasible region is attained by a strict well-order. This
statement mentions only the explicit model test and ordinary PR evaluation.
In particular, one extra effective level can save any given finite height. -/
theorem separation (s b : Nat) (l : 2 ≤ s) (r : b+1 ≤ s) :
    ∃ q, genuine q ∧ ∀ h c, reference h c q ↔ region b s h c := by sorry

end LevelTests
