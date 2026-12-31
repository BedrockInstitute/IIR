module

public import IIR.Rules.Ordinary
public import IIR.Induction.Calculation

@[expose] public section

/-! Independent observation of the ground indexing rule. The positions bind an earlier numeral and a proof that the very same program yields zero. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit.Cards
open IIR Write

open SetLogic (PR)

def natCode :=
  let q : Levels := ⟨.plain,0,0⟩
  let O := C (.unit 0)
  let stop := C (.stop q) ⬝ O ⬝ C (.star 0)
  let ask := C (.recField q) ⬝ O ⬝ C (.unit 0) ⬝ Write.lam (fun _ => stop)
  let S := C (.arg q) ⬝ O ⬝ C .bool ⬝ Write.lam (fun b =>
    C (.cases 1) ⬝ Write.lam (fun _ => C (.sig q) ⬝ O) ⬝ stop ⬝ ask ⬝ b)
  C (.fam q) ⬝ O ⬝ S

def resultZero (q : PR 2) (y x : T) :=
  C (.eq 0) ⬝ natCode ⬝ Counting.interpret q (PR.args y x) ⬝ Counting.zero

def branchesAt (q : PR 2) (x : T) :=
  choose 0 0 natCode (Write.lam fun y => resultZero q y x)

def parentOf (q : PR 2) (x : T) :=
  Write.lam fun p => first 0 0 natCode (Write.lam fun y => resultZero q y x) p

def prepared (q : PR 2) :=
  let s : Levels := ⟨.indexed 0,0,0⟩
  let O := Write.lam fun _ => C (.unit 0)
  let initial := C (.arg s) ⬝ natCode ⬝ O ⬝ natCode
  let tree := initial ⬝ Write.lam (fun x =>
    C (.recField s) ⬝ natCode ⬝ O ⬝ branchesAt q x ⬝ parentOf q x ⬝
      Write.lam (fun _ => C (.stop s) ⬝ natCode ⬝ O ⬝ x ⬝ C (.star 0)))
  run (pi natCode fun n => C (.fam s) ⬝ natCode ⬝ O ⬝ tree ⬝ n)

theorem actualWord (q : PR 2) : (Annotated.AccAll q).erase = prepared q :=
  Annotated.eraseAccAll q

theorem actualFibre (q : PR 2) :
    ∃ a, Name₂ (test q) a ∧ a.erase = prepared q := ⟨_,testName q,actualWord q⟩

theorem forgetRepresentative {q : PR 2} {v : Value (test q)} {x : GeneralIIR.Term}
    (u : Name₃ v x) : IIR.Deriv (.has [] x.erase (prepared q)) := by
  obtain ⟨p⟩ := well u (emptyName fixed) (testName q)
  rw [← actualWord]
  exact p.erase Builder.faithful

theorem groundShape (q : PR 2) :
    Closed q ↔ ∃ x, IIR.Deriv (.has [] x (prepared q)) :=
  judgment q

end Audit.Cards

end GeneralIIR.CwF

/-! Exact calculation on external numeral inputs. The converse uses the
known semantic upper bound of the unlabelled calculus, exclusively to
exclude a closed proof of accessibility for the self-looping relation. -/
namespace Annotated.Script.Arithmetic
open Write Counting
open SetLogic (PR)
variable [Book] [WithComputation]

theorem externalValue {k : Nat} (q : PR k) (a : Fin k → Nat) :
    EqAt single (K (interpret q (numeral ∘ a))) (K (numeral (PR.eval q a))) (K ℕᵢ) := by
  let ρ : Vector Unit k := fun _ => numeral ∘ a
  have h : Defined single ρ := fun i => typed single (a i)
  exact calculate q ρ a h (fun i => (h i).same)

variable (f : GeneralIIR.Matches table)
include f
omit [WithComputation] in
theorem excludeLoop (e : Instantiated (allPoints .null)) : False := by
  let a := eraseProves f (q := .null) e
  let b := (IIR.sameCode a).2
  let r := SetLogic.HC.well_founded _ (SetLogic.Origin.original.lift_proof b)
  exact r.induction (C := fun _ => False) 0 (fun n h => h n rfl)

theorem separate {n : Nat} (e : IsEqual single (K (numeral n)) (K Counting.zero)) : n = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    have w := distinguish (total .null single) (typed single m) e
    exact (excludeLoop f ((proofIff .null).mpr w)).elim

theorem numeralEquality {m n : Nat} (e : IsEqual single (K (numeral m)) (K (numeral n))) :
    m = n := by
  induction m generalizing n with
  | zero =>
    exact (separate f (Multiple.reversePath (start _) (typed _ n) e)).symm
  | succ m ih =>
    cases n with
    | zero => exact separate f e
    | succ n =>
      let a := typed single m
      let b := typed single n
      let h := congruence (predAt (nat single).var) (increment a) (increment b) e
      let w := pathTypeEq (predAt (increment a)) a (predAt (increment b)) b (nextPred a) (nextPred b)
      exact congrArg Nat.succ (ih (h.convert w))

theorem valueIff {k : Nat} (q : PR k) (a : Fin k → Nat) (m : Nat) :
    Instantiated (ident 0 ℕᵢ (interpret q (numeral ∘ a)) (numeral m)) ↔ PR.eval q a = m := by
  let r := externalValue q a
  let t := typed single m
  let h := sectionIff (idForm (nat single) r.first t)
  let w := pathTypeEq r.first r.second t t r t.same
  constructor
  · exact fun e => numeralEquality f ((h.mp e).convert w)
  · rintro rfl
    exact h.mpr ((reflAt r.second).convert w.rev)

theorem edgeIff (q : PR 2) (y x : Nat) :
    Instantiated (edge q (numeral y) (numeral x)) ↔ PR.holds q y x := by
  have a : numeral ∘ PR.args y x = PR.args (numeral y) (numeral x) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  have w := valueIff f q (PR.args y x) 0
  rw [a] at w
  exact w

end Annotated.Script.Arithmetic

/-! Closed definitional equality with a numeral is exact on standard
inputs. Both inputs to the equality have their own formation derivations. -/
namespace Annotated.Script.Arithmetic
open Write Counting
open SetLogic (PR)
variable [Book]

theorem expandEq {a b A : Term} {l : Nat}
    (p : Form single (K A) l) (s : TermAt single (K a) (K A)) (t : TermAt single (K b) (K A))
    (e : GeneralIIR.Section.Check table (.term [] (run a) (run b) (run A))) :
    EqAt single (K a) (K b) (K A) := by
  refine ⟨s,t,?_⟩
  intro Γ x h
  obtain ⟨ok⟩ := single.valid h
  let σ := GeneralIIR.Tree.terminal ok
  have link : single.link Γ x [] () .nil := ⟨σ⟩
  obtain ⟨u⟩ := p.sub link
  obtain ⟨v⟩ := p.has (x := ()) ⟨.empty⟩
  obtain ⟨r⟩ := e
  obtain ⟨a₀⟩ := s.sub link
  obtain ⟨b₀⟩ := t.sub link
  exact ⟨a₀.symm.trans (((GeneralIIR.Tree.subst .empty v r σ).convert u).trans b₀)⟩

variable [WithComputation]
theorem calculationIff (f : GeneralIIR.Matches table) {k : Nat} (q : PR k)
    (a : Fin k → Nat) (m : Nat) :
    GeneralIIR.Section.Check table
      (.term [] (run (interpret q (numeral ∘ a))) (run (numeral m)) (run ℕᵢ)) ↔ PR.eval q a = m := by
  constructor
  · intro h
    let r := externalValue q a
    let t := typed single m
    let p := expandEq (nat single) r.first t h
    have u : IsEqual single (K (numeral (PR.eval q a))) (K (numeral m)) :=
      fromJudgment r.second t (r.rev.thenEq p)
    exact numeralEquality f u
  · rintro rfl
    exact represented q a

end Annotated.Script.Arithmetic

/-! Consequences on the concrete table. The output calculation and the
binary edge use the original numeric argument order, with no recoding. -/
namespace Annotated.Endpoint
open Write Script Script.Arithmetic Counting
open SetLogic (PR)
attribute [local instance] Model.book

theorem shrinking {q : PR 2} (h : Shrinks q) : question.language.proves q :=
  (checked q).mp h.proves

theorem noLoop : ¬ question.language.proves .null :=
  fun p => excludeLoop faithful.toMatches ((checked _).mpr p)

theorem naturals : question.language.proves lessCode :=
  shrinking smaller

theorem valueAt {k : Nat} (q : PR k) (a : Fin k → Nat) (m : Nat) :
    GeneralIIR.Section.Check Model.book.display
      (.term [] (run (interpret q (numeral ∘ a))) (run (numeral m)) (run ℕᵢ)) ↔
      PR.eval q a = m :=
  calculationIff faithful.toMatches q a m

theorem pathAt {k : Nat} (q : PR k) (a : Fin k → Nat) (m : Nat) :
    Model.Derives (run (ident 0 ℕᵢ (interpret q (numeral ∘ a)) (numeral m))) ↔
      PR.eval q a = m :=
  valueIff faithful.toMatches q a m

theorem edgeAt (q : PR 2) (y x : Nat) :
    Model.Derives (run (edge q (numeral y) (numeral x))) ↔ PR.holds q y x :=
  edgeIff faithful.toMatches q y x

end Annotated.Endpoint

/-! Comparing the *same* relation in the quotient and in the arithmetic encoding, and testing a strict order and a self-loop. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit
open SetLogic (PR)
open Annotated Script.Arithmetic Counting
attribute [local instance] Model.book Model.trees

def entry (q : PR 2) (y x : Nat) :=
  Annotated.Write.run (edge q (numeral y) (numeral x))

def accepts (a : Term) : Prop := ∃ v, admits fixed (.has [] v a)

theorem byDerivation {a : Term} : accepts a ↔ Model.Derives a := by
  exact exists_congr (fun _ => represented _ _)

theorem presentations (q : PR 2) :
    Closed q ↔ Endpoint.question.language.proves q :=
  (intrinsic q).trans ((Wrap.translate q).trans (Endpoint.checked q))

theorem arbitraryNumbers {n : Nat} (q : PR n) (a : Fin n → Nat) (m : Nat) :
    admits fixed (.term [] (Annotated.Write.run (interpret q (numeral ∘ a)))
      (Annotated.Write.run (numeral m)) (Annotated.Write.run ℕᵢ)) ↔ PR.eval q a = m :=
  (represented _ _).trans (Endpoint.valueAt q a m)

theorem identityProof {n : Nat} (q : PR n) (a : Fin n → Nat) (m : Nat) :
    accepts (Annotated.Write.run (Annotated.Write.ident 0 ℕᵢ (interpret q (numeral ∘ a)) (numeral m))) ↔
      PR.eval q a = m :=
  byDerivation.trans (Endpoint.pathAt q a m)

theorem exactEdge (q : PR 2) (y x : Nat) :
    accepts (entry q y x) ↔ PR.holds q y x :=
  byDerivation.trans (Endpoint.edgeAt q y x)

theorem predecessors (y x : Nat) : accepts (entry lessCode y x) ↔ y < x :=
  (exactEdge lessCode y x).trans (meansLess y x)

theorem both : Closed lessCode ∧ ¬ Closed .null :=
  ⟨(presentations _).mpr Endpoint.naturals,fun h => Endpoint.noLoop ((presentations _).mp h)⟩

theorem separates : accepts (entry lessCode 0 1) ∧ ¬ accepts (entry lessCode 1 0) :=
  ⟨(predecessors _ _).mpr (Nat.zero_lt_succ 0),
   fun h => Nat.not_lt_zero _ ((predecessors _ _).mp h)⟩

end Audit

end GeneralIIR.CwF
