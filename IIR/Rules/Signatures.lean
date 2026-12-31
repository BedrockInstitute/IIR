module

public import IIR.Quotient.Russell

@[expose] public section

set_option autoImplicit false

/-! Exposing a rule under its binders, with explicit proofs in the source and quotient. Erasure is a final observation only. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

open GeneralIIR.Builder GeneralIIR.Expose

namespace Audit

def body : Nat → IIR.Expr → IIR.Expr
  | 0, e => e
  | n + 1, .lam e => body n e
  | _ + 1, e => e

def result : Nat → IIR.Expr → IIR.Expr
  | 0, e => e
  | n + 1, .pi _ b => result n b
  | _ + 1, e => e

def args : Nat → IIR.Expr → IIR.Ctx → IIR.Ctx
  | 0, _, Γ => Γ
  | n + 1, .pi a b, Γ => args n b (a :: Γ)
  | _ + 1, _, Γ => Γ

theorem stripExact {n} {A t u : Term} (p : Prefix n A t u) (Γ : Context) :
    let w := p.strip Γ
    forget w.ctx = args n A.erase (forget Γ) ∧ w.result.erase = result n A.erase ∧
      w.left.erase = body n t.erase ∧ w.right.erase = body n u.erase := by
  induction p generalizing Γ with
  | here => exact ⟨rfl,rfl,rfl,rfl⟩
  | @more n a _ _ _ _ ih => exact ih (a :: Γ)

def given (r : IIR.Rule) : IIR.Goal := (row r).goal.erase

theorem exactShape (r : IIR.Rule) :
    given r = .tm (args (arity r) (IIR.Write.run r.law.ty) [])
      (body (arity r) (IIR.Write.run r.law.lhs))
      (body (arity r) (IIR.Write.run r.law.rhs))
      (result (arity r) (IIR.Write.run r.law.ty)) := by
  obtain ⟨e,m,n,k⟩ := stripExact (binders r) []
  unfold given Opened.goal row
  change IIR.Goal.tm _ _ _ _ = _
  rw [e,m,n,k,faithful.result,faithful.source,faithful.target]
  rfl

theorem live (r : IIR.Rule) : admits fixed (row r).goal :=
  (represented _ _).mpr (everyRow r)

theorem specialize (r : IIR.Rule) {Γ σ}
    (s : Tree fixed (.map Γ σ (row r).ctx)) :
    admits fixed (Prefix.over (row r) Γ σ (Grade.height fixed (row r).ctx (row r).left)) :=
  (represented _ _).mpr (Builder.specialize r s)

end Audit

end GeneralIIR.CwF

/-! Independent de Bruijn checks of the open parameter order and the result type in the base rules. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit
open IIR
abbrev con := Expr.const
abbrev ix := Expr.var
local infixl:75 " ·· " => Expr.app

def States (r : Rule) (x y T : Expr) : Prop := ∃ Γ, given r = .tm Γ x y T

theorem spell (r : Rule) (x y T : Expr)
    (h : body (Expose.arity r) (Write.run r.law.lhs) = x)
    (k : body (Expose.arity r) (Write.run r.law.rhs) = y)
    (t : result (Expose.arity r) (Write.run r.law.ty) = T) : States r x y T :=
  ⟨_,(exactShape r).trans (by rw [h,k,t])⟩

theorem projections (i j : Nat) :
    let pair := con (.pair i j) ·· ix 3 ·· ix 2 ·· ix 1 ·· ix 0
    States (.proj₁ i j) (con (.fst i j) ·· ix 3 ·· ix 2 ·· pair) (ix 1) (ix 3) ∧
    States (.proj₂ i j) (con (.snd i j) ·· ix 3 ·· ix 2 ·· pair) (ix 0) (ix 2 ·· ix 1) := by
  exact ⟨spell _ _ _ _ rfl rfl rfl,spell _ _ _ _ rfl rfl rfl⟩

theorem pairEta (i j : Nat) :
    let localAt := fun s => con s ·· ix 2 ·· ix 1
    States (.surjective i j) (localAt (.pair i j) ·· (localAt (.fst i j) ·· ix 0)
      ·· (localAt (.snd i j) ·· ix 0)) (ix 0) (localAt (.sigma i j)) :=
  spell _ _ _ _ rfl rfl rfl

theorem unitEta (i : Nat) :
    States (.singleton i) (ix 0) (con (.star i)) (con (.unit i)) :=
  spell _ _ _ _ rfl rfl rfl

theorem choices (i : Nat) (b : Bool) :
    let tag := con (if b then .yes else .no)
    States (.boolean i b) (con (.cases i) ·· ix 2 ·· ix 1 ·· ix 0 ·· tag)
      (ix (if b then 1 else 0)) (ix 2 ·· tag) := by
  cases b <;> exact spell _ _ _ _ rfl rfl rfl

theorem J (i j : Nat) :
    let r := con (.refl i) ·· ix 3 ·· ix 2
    States (.transport i j) (con (.path i j) ·· ix 3 ·· ix 2 ·· ix 1 ·· ix 0 ·· ix 2 ·· r)
      (ix 0) (ix 1 ·· ix 2 ·· r) :=
  spell _ _ _ _ rfl rfl rfl

end Audit

end GeneralIIR.CwF

/-! The six open signature computations, checked independently at all levels. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit
open IIR
local infixl:75 " ·· " => Expr.app

/-- In a method's context, count the binders entered after the three methods.
Under the new lambda this number increases by one. -/
def runPlain (i j m a : Nat) :=
  con (.fold ⟨.plain,i,j⟩ m) ·· ix (a+4) ·· ix (a+3) ·· ix (a+2) ·· ix (a+1) ·· ix a

def runIndexed (i j k m a : Nat) :=
  con (.fold ⟨.indexed k,i,j⟩ m) ·· ix (a+5) ·· ix (a+4) ·· ix (a+3)
    ·· ix (a+2) ·· ix (a+1) ·· ix a

theorem stopPlain (i j m : Nat) :
    let r : Levels := ⟨.plain,i,j⟩
    let S := con (.stop r) ·· ix 5 ·· ix 0
    States (.stop r m) (runPlain i j m 1 ·· S) (ix 3 ·· ix 0) (ix 4 ·· S) :=
  spell _ _ _ _ rfl rfl rfl

theorem stopIndexed (i j k m : Nat) :
    let r : Levels := ⟨.indexed k,i,j⟩
    let S := con (.stop r) ·· ix 7 ·· ix 6 ·· ix 1 ·· ix 0
    States (.stop r m) (runIndexed i j k m 2 ·· S)
      (ix 4 ·· ix 1 ·· ix 0) (ix 5 ·· S) :=
  spell _ _ _ _ rfl rfl rfl

theorem argPlain (i j m : Nat) :
    let r : Levels := ⟨.plain,i,j⟩
    let S := con (.arg r) ·· ix 6 ·· ix 1 ·· ix 0
    let h := Expr.lam (runPlain i j m 3 ·· (ix 1 ·· ix 0))
    States (.arg r m) (runPlain i j m 2 ·· S)
      (ix 3 ·· ix 1 ·· ix 0 ·· h) (ix 5 ·· S) :=
  spell _ _ _ _ rfl rfl rfl

theorem argIndexed (i j k m : Nat) :
    let r : Levels := ⟨.indexed k,i,j⟩
    let S := con (.arg r) ·· ix 7 ·· ix 6 ·· ix 1 ·· ix 0
    let h := Expr.lam (runIndexed i j k m 3 ·· (ix 1 ·· ix 0))
    States (.arg r m) (runIndexed i j k m 2 ·· S)
      (ix 3 ·· ix 1 ·· ix 0 ·· h) (ix 5 ·· S) :=
  spell _ _ _ _ rfl rfl rfl

theorem recPlain (i j m : Nat) :
    let r : Levels := ⟨.plain,i,j⟩
    let S := con (.recField r) ·· ix 6 ·· ix 1 ·· ix 0
    let h := Expr.lam (runPlain i j m 3 ·· (ix 1 ·· ix 0))
    States (.recField r m) (runPlain i j m 2 ·· S)
      (ix 2 ·· ix 1 ·· ix 0 ·· h) (ix 5 ·· S) :=
  spell _ _ _ _ rfl rfl rfl

theorem recIndexed (i j k m : Nat) :
    let r : Levels := ⟨.indexed k,i,j⟩
    let S := con (.recField r) ·· ix 8 ·· ix 7 ·· ix 2 ·· ix 1 ·· ix 0
    let h := Expr.lam (runIndexed i j k m 4 ·· (ix 1 ·· ix 0))
    States (.recField r m) (runIndexed i j k m 3 ·· S)
      (ix 3 ·· ix 2 ·· ix 1 ·· ix 0 ·· h) (ix 6 ·· S) :=
  spell _ _ _ _ rfl rfl rfl

end Audit

end GeneralIIR.CwF

/-! The last four open computations retain S as a variable. F and map are not added symbols. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit
open IIR
local infixl:75 " ·· " => Expr.app

def plain (i j : Nat) : Write.Params :=
  ⟨⟨.plain,i,j⟩,Write.unit 0,Write.bound 0⟩

def indexed (i j k : Nat) : Write.Params :=
  ⟨⟨.indexed k,i,j⟩,Write.bound 0,Write.bound 1⟩

def output (p : Write.Params) (S : Write.Term) :=
  p.F (p.family S) (p.out S) S

def recursiveMap (p : Write.Params) (l : Nat) (S P b : Write.Term) :=
  p.mapIH l (p.family S) (p.out S) S P (p.elim l S P b)

theorem outPlain (i j : Nat) :
    let r : Levels := ⟨.plain,i,j⟩
    let c := con (.intro r) ·· ix 2 ·· ix 1 ·· ix 0
    let F := output (plain i j) (Write.bound 1) 3
    States (.out r) (con (.out r) ·· ix 2 ·· ix 1 ·· c) (F ·· ix 0) (ix 2) :=
  spell _ _ _ _ rfl rfl rfl

theorem outIndexed (i j k : Nat) :
    let r : Levels := ⟨.indexed k,i,j⟩
    let c := con (.intro r) ·· ix 4 ·· ix 3 ·· ix 2 ·· ix 1 ·· ix 0
    let F := output (indexed i j k) (Write.bound 2) 5
    States (.out r) (con (.out r) ·· ix 4 ·· ix 3 ·· ix 2 ·· ix 1 ·· c)
      (F ·· ix 1 ·· ix 0) (ix 3 ·· ix 1) :=
  spell _ _ _ _ rfl rfl rfl

theorem elimPlain (i j l : Nat) :
    let r : Levels := ⟨.plain,i,j⟩
    let c := con (.intro r) ·· ix 4 ·· ix 3 ·· ix 0
    let M := recursiveMap (plain i j) l (Write.bound 1) (Write.bound 2) (Write.bound 3) 5
    States (.elim r l) (con (.elim r l) ·· ix 4 ·· ix 3 ·· ix 2 ·· ix 1 ·· c)
      (ix 1 ·· ix 0 ·· (M ·· ix 0)) (ix 2 ·· c) :=
  spell _ _ _ _ rfl rfl rfl

theorem elimIndexed (i j k l : Nat) :
    let r : Levels := ⟨.indexed k,i,j⟩
    let c := con (.intro r) ·· ix 6 ·· ix 5 ·· ix 4 ·· ix 1 ·· ix 0
    let M := recursiveMap (indexed i j k) l (Write.bound 2) (Write.bound 3) (Write.bound 4) 7
    States (.elim r l) (con (.elim r l) ·· ix 6 ·· ix 5 ·· ix 4 ·· ix 3 ·· ix 2 ·· ix 1 ·· c)
      (ix 2 ·· ix 1 ·· ix 0 ·· (M ·· ix 1 ·· ix 0)) (ix 3 ·· ix 1 ·· c) :=
  spell _ _ _ _ rfl rfl rfl

end Audit

end GeneralIIR.CwF

/-! Using the equations in a dependent hypothesis is a derivation, including in the presentation by open rules. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit
open Builder

variable {d : Display} {g : Context} {i : Nat} {a b x y : Term}

/-- Full substitution of a path of arguments. The underlying substitutions
have different last components, even in the identity environment. -/
def changeFamily (e : Tree d (.term g x y a))
    (B : Tree d (.ty (a :: g) b i)) :
    Tree d (.term g (inst g i a b x) (inst g i a b y) (.U i)) :=
  B.action (.snoc e.typeOf (.identity e.base) (e.convert e.typeOf.actId.symm))

def moveAlong {t u : Term} (e : Tree d (.term g x y a))
    (B : Tree d (.ty (a :: g) b i))
    (p : Tree d (.term g t u (inst g i a b x))) :
    Tree d (.term g t u (inst g i a b y)) :=
  p.convert (changeFamily e B)

def typeAt (r : IIR.Rule) (s : Arr) :=
  let w := row r
  pull w.ctx (Grade.height fixed w.ctx w.left) w.result s

def sideAt (r : IIR.Rule) (s : Arr) (right : Bool) :=
  let w := row r
  Term.sub w.ctx w.result (if right then w.right else w.left) s

theorem computed (r : IIR.Rule) {s : Arr}
    (σ : Nonempty (Surface standard (.map g s (row r).ctx))) :
    Nonempty (Tree fixed (.term g (sideAt r s false) (sideAt r s true) (typeAt r s))) := by
  obtain ⟨z⟩ := (Builder.correspondence _).mp σ
  exact Builder.specialize r z

theorem realUse {t u : Term} (r : IIR.Rule) {s : Arr}
    (σ : Nonempty (Surface standard (.map g s (row r).ctx)))
    (B : Nonempty (Surface standard (.ty (typeAt r s :: g) b i))) :
    Nonempty (Surface standard (.term g t u (inst g i (typeAt r s) b (sideAt r s false)))) ↔
    Nonempty (Surface standard (.term g t u (inst g i (typeAt r s) b (sideAt r s true)))) := by
  obtain ⟨e⟩ := computed r σ
  obtain ⟨m⟩ := (Builder.correspondence _).mp B
  rw [Builder.correspondence,Builder.correspondence]
  exact ⟨fun ⟨p⟩ => ⟨moveAlong e m p⟩,fun ⟨p⟩ => ⟨moveAlong e.symm m p⟩⟩

theorem exampleInput (r : IIR.Rule) :
    let g := (row r).ctx
    let a := typeAt r .id
    Nonempty (Surface standard (.map g .id g)) ∧
    Nonempty (Surface standard (.ty (a :: g) (.U 1) 2)) ∧
    Nonempty (Surface standard
      (.has g (.U 0) (inst g 2 a (.U 1) (sideAt r .id false)))) := by
  obtain ⟨e⟩ := everyRow r
  have s := e.base
  have z := Tree.identity s
  have k : Tree fixed (.ty (row r).ctx (typeAt r .id) _) := e.typeOf.action z
  obtain ⟨u⟩ := Builder.specialize r z
  have v := Tree.argument k u.left
  exact ⟨⟨z.surface binders⟩,⟨(Tree.univ 1 (.extend s k)).surface binders⟩,
    ⟨((Tree.univ 0 s).convert (Tree.univSub 1 v).symm).surface binders⟩⟩

end Audit

end GeneralIIR.CwF
