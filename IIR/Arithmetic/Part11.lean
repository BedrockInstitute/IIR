import IIR.Arithmetic.Part10

set_option autoImplicit false

section
/-! 任意输出名沿后继方程读回。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open SetLogic (F cons ball bex subeq eqv tran)
open Beth.Diagram
open Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}
open SetLogic.PR.Arith (Unordered PairOf)
open SetLogic.PR.Arith (Tuple up₂)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄)
open SetLogic.PR.Arith (At)

variable {xs : PR.Arith.Args j l} {x : Inputs w j}
variable {m n b c : Fin l}
open SetLogic.PR.Arith (Empty Next)

open SetLogic.PR.Arith (v₂ v₃ RecLaw)
variable (z : PR j) (h : PR (j+2))

variable {i : Index w} {o : Fin l}

theorem outputLaw (t : Given e xs x)
    (r : e d = graph (.prec z h) w) (v : e f = graph h w)
    (pre : e m = number i) (succ : Equals q w (e n) (number (next i)))
    (old : Equals q w (e b) (number (evaluate (.prec z h) (cons i x)))) :
    HoldsAt q w e (ball o (SetLogic.imp
      (At f.succ (cons m.succ (cons b.succ (fun j => (xs j).succ))) 0)
      (At d.succ (cons n.succ (fun j => (xs j).succ)) 0))) := by
  apply boundedAt
  intro U a y _
  apply implication
  intro T g p
  let s := link a g
  let u := ((t.forward a).extend y).forward g
  let ρ := moveAt g (cons y (moveAt a e))
  have i₀ : ρ m.succ = number (shift s i) := congrArg (writeAt s) pre
  have s₀ := equalLater s succ
  rw [carrySucc s i] at s₀
  have o₀ := equalLater s old
  rw [carryRec z h s i x] at o₀
  intro W a₁ p₁
  exact stepImpl (q := q) (w := T) (e := ρ) (d := d.succ) (f := f.succ) (b := b.succ)
    (m := m.succ) (n := n.succ) (c := 0) (i := shift s i)
    z h u (nextGraph _ s r) (nextGraph _ s v) i₀ s₀ o₀ p a₁ p₁

end NamesModel

end IIR

end

section
/-! 在步函数之前，先从递归关系本身读出前一项的值。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open SetLogic (F cons ball bex subeq eqv tran)
open Beth.Diagram
open Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}
open SetLogic.PR.Arith (Unordered PairOf)
open SetLogic.PR.Arith (Tuple up₂)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄)
open SetLogic.PR.Arith (At)

variable {xs : PR.Arith.Args j l} {x : Inputs w j}
variable {m n b c : Fin l}
open SetLogic.PR.Arith (Empty Next)

open SetLogic.PR.Arith (v₂ v₃ RecLaw)
variable (z : PR j) (h : PR (j+2))

variable {i : Index w} {o : Fin l}

theorem prevLaw (t : Given e xs x)
    (r : e d = graph (.prec z h) w) (v : e f = graph h w)
    (pre : e m = number i) (succ : Equals q w (e n) (number (next i))) :
    HoldsAt q w e (ball o (SetLogic.imp
      (At d.succ (cons m.succ (fun j => (xs j).succ)) 0)
      (ball o.succ (SetLogic.imp
        (At (up₂ f) (cons (up₂ m) (cons v₁ (fun j => up₂ (xs j)))) 0)
        (At (up₂ d) (cons (up₂ n) (fun j => up₂ (xs j))) 0))))) := by
  apply boundedAt
  intro U a y _
  apply implication
  intro T g p
  let s := link a g
  let u := ((t.forward a).extend y).forward g
  let ρ := moveAt g (cons y (moveAt a e))
  have i₀ : ρ m.succ = number (shift s i) := congrArg (writeAt s) pre
  have s₀ := equalLater s succ
  rw [carrySucc s i] at s₀
  have t₀ := u.along q
  have nm : Equals q T (ρ m.succ) (number (shift s i)) := by rw [i₀]; exact refl q _
  let d₀ := prependName (d := m.succ) (e := ρ) (xs := fun j => (xs j).succ) t₀ nm
  have old := (computed (e := ρ) (d := d.succ) (f := 0) (.prec z h)
    (cons m.succ (fun j => (xs j).succ)) _ d₀ (nextGraph _ s r)).mp p
  intro W a₁ p₁
  exact outputLaw (q := q) (w := T) (e := ρ) (d := d.succ) (f := f.succ) (b := 0)
    (m := m.succ) (n := n.succ) (o := o.succ) (i := shift s i)
    z h u (nextGraph _ s r) (nextGraph _ s v) i₀ s₀ old a₁ p₁

end NamesModel

end IIR

end

section
/-! 对任意参数块证明原始递归方程，含所有有界量词。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open SetLogic (F cons ball bex subeq eqv tran)
open Beth.Diagram
open Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}
open SetLogic.PR.Arith (Unordered PairOf)
open SetLogic.PR.Arith (Tuple up₂)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄)
open SetLogic.PR.Arith (At)

variable {xs : PR.Arith.Args j l} {x : Inputs w j}
variable {m n b c : Fin l}
open SetLogic.PR.Arith (Empty Next)

open SetLogic.PR.Arith (v₂ v₃ RecLaw)
variable (z : PR j) (h : PR (j+2))

theorem stepLaw (t : Given e xs x) (o : e m = omega w)
    (r : e d = graph (.prec z h) w) (v : e f = graph h w) :
    HoldsAt q w e (PR.Arith.Step m d f xs) := by
  apply omegaAll o
  intro V a i
  apply boundedAt
  intro U b y _
  apply implication
  intro T g p
  let s := link (link a b) g
  let u := ((((t.forward a).extend (number i)).forward b).extend y).forward g
  let ρ := moveAt g (cons y (moveAt b (cons (number i) (moveAt a e))))
  let i₀ := shift (link b g) i
  have k := readNext (q := q) (w := T) (e := ρ) (d := v₁) (f := 0) i₀ p rfl
  intro W a₁ p₁
  exact prevLaw (q := q) (w := T) (e := ρ) (d := up₂ d) (f := up₂ f)
    (m := v₁) (n := 0) (o := up₂ m) (i := i₀)
    z h u (nextGraph _ s r) (nextGraph _ s v) rfl k a₁ p₁

theorem recursive (o : e m = omega w) (r : e d = graph (.prec z h) w)
    (v : e f = graph z w) (k : e b = graph h w) :
    HoldsAt q w e (RecLaw j m d f b) := by
  apply atBlock j o
  intro V a ρ x s t
  have g := (s d).trans (nextGraph _ a r)
  constructor
  · exact baseLaw (m := skip j m) (d := skip j d) (f := skip j f)
      z h t g ((s f).trans (nextGraph _ a v))
  · exact stepLaw (m := skip j m) (d := skip j d) (f := skip j b)
      z h t ((s m).trans (omegaLater a o)) g ((s b).trans (nextGraph _ a k))

end NamesModel

end IIR

end
