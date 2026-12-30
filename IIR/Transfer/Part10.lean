import IIR.Transfer.Part09

set_option autoImplicit false

section
/-! 逐参数保留实际见证的有界检验，存在见证仍以相对存在解释。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Speech
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized

def inScope (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X)
    (V : Obj X) (p : Code (k+1)) (ρ : Fin k → Obj X) : Grid X :=
  fun x y => Bounded.val (i+1) j F N D p (SetLogic.cons (act V (hold y)) (Bounded.image V ρ)) x

theorem checkAt (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X)
    (V x : Obj X) (p : Code (k+1)) (ρ : Fin k → Obj X) :
    Place.right (inScope i j F N D V p ρ) x =
      Bounded.val (i+1) j F N D p (SetLogic.cons (act V x) (Bounded.image V ρ)) := by
  funext u
  apply Bounded.agrees p (SetLogic.cons (act V (hold (x u))) (Bounded.image V ρ))
  intro l
  cases l using Fin.cases <;> rfl

theorem moveScope (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X)
    (V : Obj X) (p : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) : (inScope i j F N D V p ρ ∘ m) =
      inScope i j (F ∘ m) (N.to m) (D ∘ m) (V ∘ m) p (change ρ m) := by
    funext u a
    have eq := congrFun (Bounded.shiftVal (i:=i+1) (j:=j) (F:=F) (M:=N) (D₀:=D)
      p (SetLogic.cons (act V (hold a)) (Bounded.image V ρ)) m) u
    rw [Bounded.consChange,Bounded.imageChange] at eq
    exact eq

theorem checkMoves (s : Display E i j M a π c G F N D σ A V t) (p : Code (k+1))
    (e : Env E i (localNames i M) ρ) :
    Moves E c.room N σ (i+1) (i+1) j (candidates i M)
      (Bounded.openAt i (i+1) (localNames i M) c.room G p ρ) (inScope i j F N D V p ρ) := by
  refine ⟨s.seen.names.namesTy,?_⟩
  intro Y L m x r x₀
  rw [Bounded.shiftOpen,Bounded.entry]
  rw [moveScope,checkAt,← Bounded.imageCons]
  exact Bounded.portable _ _ _ p (s.shape.pull r) (s.path.pull r) ((e.pull r).more x₀)

end Speech
end VTree.Guard.Outer

end IIR.Mahlo

end
