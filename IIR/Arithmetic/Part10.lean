import IIR.Arithmetic.Part09

set_option autoImplicit false

section
/-! 一次解释整块同域量词。原变量与新增数名在各位置分开维护。 -/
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

abbrev Given (e : Args names l w) (xs : PR.Arith.Args j l) (x : Inputs w j) :=
  ∀ i, e (xs i) = number (x i)
variable {xs : PR.Arith.Args j l} {x : Inputs w j}

theorem Given.forward (h : Given e xs x) (a : Go q w v) :
    Given (moveAt a e) xs (send a x) := fun i => congrArg (writeAt a) (h i)

theorem Given.extend (h : Given e xs x) (t : Element w) :
    Given (cons t e) (fun i => (xs i).succ) x := h

theorem Given.more (h : Given e xs x) (t : Index w) :
    Given (cons (number t) e) (cons 0 (fun i => (xs i).succ)) (cons t x) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h i

theorem atBlock (j : Nat) {C : F (l+j)} (h : e d = omega w)
    (k : ∀ {v} (a : Go q w v) (ρ : Args names (l+j) v) (x : Inputs v j),
      (∀ i, ρ (skip j i) = writeAt a (e i)) →
      Given ρ (front j l) x → HoldsAt q v ρ C) :
    HoldsAt q w e (block j d C) := by
  induction j with
  | zero =>
    exact k (here q w) e Fin.elim0 (fun _ => rfl) (fun i => Fin.elim0 i)
  | succ j ih =>
    rw [block]
    apply ih
    intro v a ρ x r m
    apply omegaAll ((r d).trans (omegaLater a h))
    intro u b n
    apply k (link a b) _ (cons n (send b x))
    · intro i
      exact congrArg (writeAt b) (r i)
    · rw [PR.Arith.front]
      exact (m.forward b).more n

end NamesModel

end IIR

end

section
/-! 整个程序图在原 Function 矩阵下为全函数。唯一性对未经规范化的输出也成立。 -/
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

theorem eqHere (p : PR j) (h : Given e xs x) (g : e d = graph p w)
    (u : HoldsAt q w e (At d xs f)) : Equals q w (e f) (number (evaluate p x)) :=
  (useGraph (q := q) (f := f) (e := e) (d := d) p xs x g h).mp u

theorem graphIn (p : PR j) (h : Given e xs x) (g : e d = graph p w)
    (u : Equals q w (e f) (number (evaluate p x))) : HoldsAt q w e (At d xs f) :=
  (useGraph (q := q) (f := f) (e := e) (d := d) p xs x g h).mpr u

theorem total (p : PR j) (h : Given e xs x) (o : e m = omega w) (g : e d = graph p w) :
    HoldsAt q w e (Total m d xs) := by
  unfold Total
  apply someAt (number (evaluate p x))
  · rw [o]
    exact includes q _
  · apply graphIn (q := q) (d := d.succ) (f := 0) p (h.extend (number (evaluate p x))) g
    exact refl q _

theorem singleAt (p : PR j) (h : Given e xs x) (g : e d = graph p w) :
    HoldsAt q w e (Single m d xs) := by
  unfold Single
  apply boundedAt
  intro v a y _
  apply boundedAt
  intro u b z _
  apply implication
  intro V c t
  let j₀ := link (link a b) c
  let ρ := moveAt c (cons z (moveAt b (cons y (moveAt a e))))
  let r := (((h.forward a).extend y).forward b).extend z |>.forward c
  have s : ρ (up₂ d) = graph p V := nextGraph p j₀ g
  have eq := eqHere (f := v₁) (q := q) (e := ρ) (d := up₂ d) p r s t
  apply implication
  intro U i k
  apply equality.mpr
  let l₀ := r.forward i
  have u₀ := eqHere (f := 0) (q := q) (e := moveAt i ρ) (d := up₂ d)
    p l₀ (nextGraph p i s) k
  exact trans (equalLater i eq) (sym u₀)

theorem totalFunction (p : PR j) (o : e m = omega w) (g : e d = graph p w) :
    HoldsAt q w e (PR.Arith.Function j m d) := by
  unfold PR.Arith.Function
  apply atBlock j o
  intro v a ρ x r h
  let t := (r d).trans (nextGraph p a g)
  constructor
  · exact total (q := q) p h ((r m).trans (omegaLater a o)) t
  · exact singleAt (q := q) (m := skip j m) p h t

end NamesModel

end IIR

end

section
/-! 空集公式与零名双向对应，输出等同于零即可交付原公式。 -/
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

theorem memStop (p : End q w) : In q w r s :=
  positive (w := w) (good (q := q) r.property s.property) p

theorem negative (p : HoldsAt q w e (Empty d)) (x : Element w) (t : In q w x (e d)) :
    End q w := by
  have h : HoldsAt q w (cons x e) (.nmem 0 d.succ) := Diagram.read (d := basis q) (w := w) (ρ := e) (B := .nmem 0 d.succ) (x := d) p x t
  have z : HoldsAt q w (cons x e) (.mem 0 d.succ) := useMem (d := 0) (f := d.succ) (e := cons x e) t
  exact h (here q w) z

theorem isEmpty : HoldsAt q w e (Empty d) ↔ Equals q w (e d) (number (zero w)) := by
  constructor
  · intro h
    apply mutualSub.mpr
    constructor
    · intro v a x m
      exact memStop (negative (e := moveAt a e) (d := d) (q := q)
        (pass (e := e) (A := Empty d) a h) x m)
    · intro v a x m
      exact memStop (emptyCase (r := x) (q := q) (w := v) m)
  · intro h
    apply boundedAt (C := .nmem 0 d.succ)
    intro v a x m u c _
    exact Endpoint.later c (emptyCase (r := x) (mapSet (equalLater a h) m))

end NamesModel

end IIR

end

section
/-! 后继式给出包含原集合及其各成员的最小上包。由此从原句取回后继数。 -/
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

theorem leastNext (h : HoldsAt q w e (Next d f)) (m : In q w (e d) t)
    (s : Sub q w (e d) t) : Sub q w (e f) t := by
  intro v a y p
  apply enter
  intro u b k
  let j := link a b
  let C := F.or (.mem 0 d.succ) (eqv 0 d.succ)
  let ρ := cons (writeAt b y) (moveAt j e)
  have g : HoldsAt q u (moveAt j e) (ball f C) :=
    pass (e := e) (A := ball f C) j h.2.2
  have z : HoldsAt q u ρ C :=
    Diagram.read (d := basis q) (w := u) (ρ := moveAt j e) (x := f) (B := C)
      g (writeAt b y) (ship p b)
  apply alternatives (q := q) (w := u) (e := ρ) (A := .mem 0 d.succ) (B := eqv 0 d.succ) z
  · intro V c z₀
    have f := getMem (q := q) (w := V) (e := moveAt c ρ) (d := 0) (f := d.succ) z₀
    exact k c (s (link j c) _ f)
  · intro V c z₀
    have f := (equality (q := q) (w := V) (e := moveAt c ρ) (d := 0) (f := d.succ)).mp z₀
    exact k c (transport (sym f) (ship m (link j c)))

theorem readNext (i : Index w) (h : HoldsAt q w e (Next d f)) (r : e d = number i) :
    Equals q w (e f) (number (next i)) := by
  have a : In q w (e d) (e f) := getMem h.1
  have s : Sub q w (e d) (e f) := (subset (q := q) (e := e) (d := d) (f := f)).mp h.2.1
  have n : In q w (e d) (number (next i)) := by
    rw [r]
    exact order q i (next i) (Range.before i.property)
  have g : Sub q w (e d) (number (next i)) := by
    rw [r]
    exact lessSub (q := q) i (next i) (Range.before i.property)
  apply mutualSub.mpr
  refine ⟨leastNext (q := q) (e := e) (d := d) (f := f) h n g,?_⟩
  let ρ : Args names 2 w := cons (e d) (fun _ => number (next i))
  have u : HoldsAt q w ρ (Next 0 1) := by
    apply nextAt i
    · exact r
    · rfl
  intro v b z m
  exact leastNext (q := q) (e := ρ) (d := 0) (f := 1) u a s b z m

end NamesModel

end IIR

end

section
/-! 在实际图上验证零、后继和任意元投影。原值作为开放对象项保留。 -/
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

open SetLogic.PR.Arith (NullLaw VarLaw NextLaw)

theorem evalZero (x : Inputs w j) : evaluate .null x = zero w := rfl
theorem evalVar (x : Inputs w j) (i : Fin j) : evaluate (.var i) x = x i := rfl
theorem evalNext (x : Inputs w 1) : evaluate .next x = next (x 0) := rfl

theorem nullLaw (j : Nat) (o : e m = omega w) (g : e d = graph (.null (n := j)) w) :
    HoldsAt q w e (NullLaw j m d) := by
  apply atBlock j o
  intro v a ρ x r h
  apply boundedAt
  intro u b y _
  apply implication
  intro V c t
  have l : ρ (skip j d) = graph (.null (n := j)) v := (r d).trans (nextGraph _ a g)
  let y₀ := (h.forward b).extend y |>.forward c
  let gp := nextGraph _ (link b c) l
  apply isEmpty.mpr
  have r₀ := eqHere (q := q) (d := (skip j d).succ) (f := 0) .null y₀ gp t
  rw [evalZero] at r₀
  exact r₀

theorem varLaw (i : Fin j) (o : e m = omega w) (g : e d = graph (.var i) w) :
    HoldsAt q w e (VarLaw i m d) := by
  apply atBlock j o
  intro v a ρ x r h
  apply boundedAt
  intro u b y _
  apply implication
  intro V c t
  let y₀ := (h.forward b).extend y |>.forward c
  let gp := nextGraph _ (link b c) ((r d).trans (nextGraph _ a g))
  apply equality.mpr
  rw [y₀ i]
  have r₀ := eqHere (q := q) (d := (skip j d).succ) (f := 0) (.var i) y₀ gp t
  rw [evalVar] at r₀
  exact r₀

theorem nextLaw (o : e m = omega w) (g : e d = graph .next w) :
    HoldsAt q w e (NextLaw m d) := by
  apply omegaAll o
  intro v a i
  apply boundedAt
  intro u b y _
  apply implication
  intro V c p
  let t := link (link a b) c
  let x := shift (link b c) i
  let ρ := moveAt c (cons y (moveAt b (cons (number i) (moveAt a e))))
  let u₀ : Inputs V 1 := cons x Fin.elim0
  have y₀ : Given ρ (cons v₁ Fin.elim0) u₀ := by
    intro k
    cases k using Fin.cases with
    | zero => rfl
    | succ k => exact Fin.elim0 k
  have eq := eqHere (q := q) (d := up₂ d) (f := 0) .next y₀ (nextGraph .next t g) p
  rw [evalNext] at eq
  let z := moveAt (link b c) (cons (number i) (moveAt a e))
  have r : ρ = cons (writeAt c y) z := Frame.insert (M := Endpoint.frame q names)
    (w := u) (v := V) c (moveAt b (cons (number i) (moveAt a e))) y
  change HoldsAt q V ρ (Next v₁ 0)
  rw [r]
  apply substitute (sym eq) z
  apply nextAt x <;> rfl

end NamesModel

end IIR

end

section
/-! 复合程序的中间值由原 Together 矩阵逐个读出，不要求预先取规范代表。 -/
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

open SetLogic.PR.Arith (CompBody CompLaw Together)
variable {k : Nat} {ys hs : PR.Arith.Args k l} {gs : Fin k → PR j}

def results (gs : Fin k → PR j) (x : Inputs w j) : Inputs w k :=
  fun i => evaluate (gs i) x

def FamilyAt (e : Args names l w) (hs : PR.Arith.Args k l) (gs : Fin k → PR j) :=
  ∀ i, e (hs i) = graph (gs i) w

theorem FamilyAt.later (h : FamilyAt e hs gs) (a : Go q w v) :
    FamilyAt (moveAt a e) hs gs := fun i => nextGraph (gs i) a (h i)

theorem evalComp (p : PR k) (gs : Fin k → PR j) (x : Inputs w j) :
    evaluate (.comp p gs) x = evaluate p (results gs x) := rfl

theorem components (g : FamilyAt e hs gs) (h : Given e xs x)
    (t : HoldsAt q w e (Together m hs xs ys)) : Along q (results gs x) (e ∘ ys) := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [Together] at t
    intro i
    cases i using Fin.cases with
    | zero =>
      exact eqHere (q := q) (d := hs 0) (f := ys 0) (gs 0) h (g 0) t.1
    | succ i =>
      exact ih (ys := fun i => ys i.succ) (hs := fun i => hs i.succ)
        (gs := fun i => gs i.succ) (fun n => g n.succ) t.2 i

theorem Along.later {y : ListAt w j} (h : Along q x y) (a : Go q w v) :
    Along q (send a x) (reindex a y) := fun i => equalLater a (h i)

end NamesModel

end IIR

end

section
/-! 组合程序的原 CompLaw。中间量词的所有后续实参和读出的输出保持同名。 -/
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

open SetLogic.PR.Arith (CompBody CompLaw Together)
variable {k : Nat} {ys hs : PR.Arith.Args k l} {gs : Fin k → PR j}

theorem compBody (p : PR k) (g : FamilyAt e hs gs) (h : Given e xs x)
    (out : e d = graph (.comp p gs) w) (fun₀ : e f = graph p w) :
    HoldsAt q w e (CompBody m d f hs xs ys) := by
  apply implication
  intro v a t
  let j₀ := components (q := q) (ys := ys) (m := m) (g.later a) (h.forward a) t
  apply boundedAt
  intro u b r _
  apply implication
  intro V c z
  let s := link (link a b) c
  let ρ := moveAt c (cons r (moveAt b (moveAt a e)))
  let p₀ : PR.Arith.Args k (l+1) := fun i => (ys i).succ
  have u₀ : Along q (results gs (send s x)) (ρ ∘ p₀) := j₀.later (link b c)
  have q₀ := (computed (e := ρ) (d := f.succ) (f := 0) p p₀ _ u₀ (nextGraph p s fun₀)).mp z
  let v₀ := ((h.forward (link a b)).extend r).forward c
  apply graphIn (d := d.succ) (f := 0) (.comp p gs) v₀ (nextGraph _ s out)
  rw [evalComp]
  exact q₀

theorem compose (p : PR k) (g : FamilyAt e hs gs) (o : e m = omega w)
    (out : e d = graph (.comp p gs) w) (fun₀ : e f = graph p w) :
    HoldsAt q w e (CompLaw j m d f hs) := by
  apply atBlock j o
  intro v a ρ x r h
  apply atBlock k ((r m).trans (omegaLater a o))
  intro u b σ y t _
  let s := link a b
  let pos := fun i : Fin l => skip k (skip j i)
  have c (i : Fin l) : σ (pos i) = writeAt s (e i) :=
    (t _).trans (congrArg (writeAt b) (r i))
  let u₀ : PR.Arith.Args j (l+j+k) := fun i => skip k (PR.Arith.front j l i)
  have u₁ : Given σ u₀ (send b x) := fun i => (t _).trans (congrArg (writeAt b) (h i))
  have r₀ : FamilyAt σ (pos ∘ hs) gs :=
    fun i => (c _).trans (nextGraph _ s (g i))
  intro V n z
  exact compBody (q := q) (m := pos m) (d := pos d) (f := pos f)
    (ys := PR.Arith.front k (l+j)) p r₀ u₁ ((c d).trans (nextGraph _ s out))
    ((c f).trans (nextGraph _ s fun₀)) n z

end NamesModel

end IIR

end

section
/-! 展开对象语言的两条递归判断计算。步项接收旧下标和旧值。 -/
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

variable (z : PR j) (h : PR (j+2))

theorem runPrec (x : Inputs w j) :
    Course w.base 0 (Arithmetic.number w.X) (programAt z (raw x)) (compute j h (raw x)) := by
  apply recursion (program z (raw x) (allAt x))
  intro Y L g i t a k e
  have r : Defined L (raw x ∘ g) := fun n => (x n).property.pull a
  exact program h _ (prepend k (prepend e r))

theorem evalBase (x : Inputs w j) :
    Equals q w (number (evaluate (.prec z h) (cons (zero w) x))) (number (evaluate z x)) := by
  apply numberEq
  apply fromJudgment (evaluate _ _).property (evaluate _ _).property
  exact (runPrec z h x).beginEq

theorem rawCons (n : Index w) (x : Inputs w j) : raw (cons n x) =
    fun u => cons (n.val u) (raw x u) := by
  funext u i
  cases i using Fin.cases <;> rfl

theorem evalStep (x : Inputs w j) (n : Index w) :
    Equals q w (number (evaluate (.prec z h) (cons (next n) x)))
      (number (evaluate h (cons n (cons (evaluate (.prec z h) (cons n x)) x)))) := by
  apply numberEq
  apply fromJudgment (evaluate _ _).property (evaluate _ _).property
  let v := evaluate (.prec z h) (cons n x)
  change EqAt w.base _ (programAt h (raw (cons n (cons v x)))) _
  rw [rawCons, rawCons]
  exact (runPrec z h x).endEq n.property

end NamesModel

end IIR

end

section
/-! 初始方程中形式上的空集可以在当前语境里只与零同名。 -/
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

theorem Given.along (q : PR 2) (t : Given e xs x) : Along q x (e ∘ xs) := by
  intro i
  change Equals q w (e (xs i)) _
  rw [t i]
  exact refl q _

theorem prependName {i : Index w} (t : Along q x (e ∘ xs)) (p : Equals q w (e d) (number i)) :
    Along q (cons i x) (e ∘ cons d xs) := by
  intro k
  cases k using Fin.cases with
  | zero => exact p
  | succ k => exact t k

theorem startImpl (t : Given e xs x)
    (r : e d = graph (.prec z h) w) (v : e f = graph z w)
    (i : Equals q w (e b) (number (zero w))) (p : HoldsAt q w e (At f xs c)) :
    HoldsAt q w e (At d (cons b xs) c) := by
  let u := prependName (d := b) (e := e) (xs := xs) (i := zero w) (t.along q) i
  apply (computed (d := d) (f := c) (e := e) (.prec z h) (cons b xs) _ u r).mpr
  exact trans (eqHere (q := q) (d := f) (f := c) z t v p) (sym (evalBase z h x))

theorem baseLaw (t : Given e xs x)
    (r : e d = graph (.prec z h) w) (v : e f = graph z w) :
    HoldsAt q w e (PR.Arith.Base m d f xs) := by
  apply boundedAt
  intro V a i _
  apply implication
  intro U b k
  let σ := moveAt b (cons i (moveAt a e))
  have t₀ := (isEmpty (q := q) (e := σ) (d := 0)).mp k
  apply boundedAt
  intro S c y _
  apply implication
  intro T g p
  let s := link (link a b) (link c g)
  let u : Given (moveAt g (cons y (moveAt c σ))) (fun i => up₂ (xs i)) (send s x) :=
    ((((t.forward a).extend i).forward b).forward c).extend y |>.forward g
  let ρ := moveAt g (cons y (moveAt c σ))
  have g₁ : ρ (up₂ d) = graph (.prec z h) T := nextGraph (.prec z h) s r
  have g₂ : ρ (up₂ f) = graph z T := nextGraph z s v
  have i₀ : Equals q T (ρ v₁) (number (zero T)) := by
    have hh := equalLater (link c g) t₀
    rw [forward (link c g) (r := number (zero U)) rfl] at hh
    exact hh
  intro W m₀ n₀
  exact startImpl (q := q) (w := T) (e := ρ) (d := up₂ d) (f := up₂ f) (b := v₁) (c := 0)
    z h u g₁ g₂ i₀ p m₀ n₀

end NamesModel

end IIR

end

section
/-! 把前一项的值与后继的编号分别搬到下一语境，再用步函数的计算律。 -/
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

theorem stepImpl (t : Given e xs x)
    (r : e d = graph (.prec z h) w) (v : e f = graph h w)
    (pre : e m = number i) (succ : Equals q w (e n) (number (next i)))
    (old : Equals q w (e b) (number (evaluate (.prec z h) (cons i x))))
    (p : HoldsAt q w e (At f (cons m (cons b xs)) c)) :
    HoldsAt q w e (At d (cons n xs) c) := by
  let y := evaluate (.prec z h) (cons i x)
  let u := prependName (d := b) (e := e) (xs := xs) (i := y) (t.along q) old
  have h₀ : Equals q w (e m) (number i) := by rw [pre]; exact refl q _
  let s := prependName (d := m) (e := e) (xs := cons b xs) u h₀
  let k := prependName (d := n) (e := e) (xs := xs) (i := next i) (t.along q) succ
  apply (computed (d := d) (f := c) (e := e) (.prec z h) (cons n xs) _ k r).mpr
  have g := (computed (d := f) (f := c) (e := e) h (cons m (cons b xs)) _ s v).mp p
  exact trans g (sym (evalStep z h x i))

theorem carryCons (a : Go q w v) (i : Index w) (x : Inputs w j) :
    send a (cons i x) = cons (shift a i) (send a x) := by
  funext n
  cases n using Fin.cases <;> rfl

theorem carryRec (a : Go q w v) (i : Index w) (x : Inputs w j) :
    writeAt a (number (evaluate (.prec z h) (cons i x))) =
      number (evaluate (.prec z h) (cons (shift a i) (send a x))) := by
  rw [← carryCons a i x]
  rfl

theorem carrySucc (a : Go q w v) (i : Index w) :
    writeAt a (number (next i)) = number (next (shift a i)) := rfl

end NamesModel

end IIR

end
