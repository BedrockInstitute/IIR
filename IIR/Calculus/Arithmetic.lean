module

public import IIR.Calculus.Judgments

@[expose] public section

set_option autoImplicit false

/-! Define the natural numbers by one ordinary IR signature. The input for zero ends
in a unit field, and successor has one recursive field indexed by the unit type. -/
namespace IIR

namespace Counting
open Write

def plain : Params := ⟨⟨.plain,0,0⟩,unit 0,unit 0⟩
def done := plain.stop (star 0) (star 0)
def branch := plain.recField (unit 0) (lam fun _ => star 0) (lam fun _ => done)
def either (b : Term) := C (.cases 1) ⬝ lam (fun _ => plain.sig) ⬝ done ⬝ branch ⬝ b
def signature := plain.arg bool (lam either)
def ℕᵢ := plain.family signature
def v := plain.out signature
def entry (b : Term) := plain.shapeType ℕᵢ v (either b) (star 0)
def choices : SumTy := ⟨0,0,bool,lam entry⟩

def zero := plain.intro signature (star 0) (choices.pair yes (star 0))
def step : SumTy := ⟨0,0,unit 0 ⟶ ℕᵢ,lam fun _ => unit 0⟩
def next (n : Term) :=
  plain.intro signature (star 0) (choices.pair no (step.pair (lam fun _ => n) (star 0)))

def motive := lam fun _ => ℕᵢ
def rest (b x : Term) := plain.hypotheses 0 ℕᵢ v (either b) motive (star 0) x
def result (b : Term) := pi (entry b) fun x => rest b x ⟶ ℕᵢ
def first (z : Term) := lam fun _ => lam fun _ => z
def more (s : Term → Term → Term) := lam fun x => lam fun ih =>
  s (step.fst x ⬝ star 0) (step.fst ih ⬝ star 0)

def alg (z : Term) (s : Term → Term → Term) := lam fun x =>
  C (.cases 0) ⬝ lam result ⬝ first z ⬝ more s ⬝ choices.fst x ⬝ choices.snd x

def recurse (z : Term) (s : Term → Term → Term) (n : Term) :=
  plain.elim 0 signature motive (alg z s) ⬝ n

end Counting

end IIR

/-! Form the accessibility type for the same primitive recursive code. A zero output
makes the binary predicate true, with the predecessor first and the current point
second. -/
namespace IIR

namespace Counting
open SetLogic Write

def interpret : {n : Nat} → PR n → (Fin n → Term) → Term
  | _, .null, _ => zero
  | _, .next, x => next (x 0)
  | _, .var i, x => x i
  | _, .comp f g, x => interpret f (fun i => interpret (g i) x)
  | _, .prec z s, x =>
    let rest := fun i => x i.succ
    recurse (interpret z rest) (fun i h => interpret s (cons i (cons h rest))) (x 0)

def edge (q : PR 2) (y x : Term) :=
  ident 0 ℕᵢ (interpret q (PR.args y x)) zero

def earlier (q : PR 2) (x : Term) : SumTy := ⟨0,0,ℕᵢ,lam fun y => edge q y x⟩
def acc : Params := ⟨⟨.indexed 0,0,0⟩,ℕᵢ,lam fun _ => unit 0⟩

def node (q : PR 2) (x : Term) :=
  let s := earlier q x
  acc.recField s.ty (lam s.fst) (lam fun _ => acc.stop x (star 0))

def tree (q : PR 2) := acc.arg ℕᵢ (lam (node q))
def atPoint (q : PR 2) (x : Term) := acc.family (tree q) ⬝ x
def allPoints (q : PR 2) := pi ℕᵢ (atPoint q)

end Counting

def AccAll (q : SetLogic.PR 2) : Expr := Write.run (Counting.allPoints q)
def Proves (q : SetLogic.PR 2) := ∃ t, Deriv (.has [] t (AccAll q))

end IIR
