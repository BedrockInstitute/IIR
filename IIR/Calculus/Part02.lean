import IIR.Calculus.Part01

set_option autoImplicit false

section
/-! 以同一个原始递归码形成可及性类型。二元谓词的真值沿用输出为零，参数次序为前驱、当前点。 -/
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

end
