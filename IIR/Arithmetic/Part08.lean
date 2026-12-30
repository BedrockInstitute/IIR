import IIR.Arithmetic.Part07

set_option autoImplicit false

section
/-! 空名与后继数名满足原图编码的空集式及后继式。 -/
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
open SetLogic.PR.Arith (Empty Next Ordinal NatSet v₁)

theorem emptyAt (h : e d = number (zero w)) : HoldsAt q w e (Empty d) := by
  apply boundedAt (C := .nmem 0 d.succ)
  intro v a x p u b _
  rw [h] at p
  exact emptyCase (r := writeAt b x) (ship p b)

theorem nextAt (n : Index w) (h : e d = number n) (t : e f = number (next n)) :
    HoldsAt q w e (Next d f) := by
  refine ⟨?_,?_,?_⟩
  · apply useMem
    rw [h,t]
    exact order q n (next n) (Range.before n.property)
  · apply subset.mpr
    rw [h,t]
    exact lessSub n (next n) (Range.before n.property)
  apply boundedAt (C := .or (.mem 0 d.succ) (eqv 0 d.succ))
  intro v a x p
  rw [t] at p
  apply focus
  intro u b k
  let j := link a b
  apply insideCase (shift j n) (ship p b)
  intro z c i l m
  let r := link j c
  refine Range.cut i.property (shift r n).property (Arithmetic.member q z.num) l ?_ ?_
  · intro Y L g s e₀
    let y := Go.wk q z s
    apply k (link c y)
    apply second
    apply equality.mpr
    change Equals q _ (writeAt y (writeAt c (writeAt b x))) (writeAt (link r y) (e d))
    rw [h]
    exact trans (equalLater y m) (numberEq (m := shift y i) (n := shift y (shift r n)) e₀)
  · intro Y L g s lt
    let y := Go.wk q z s
    apply k (link c y)
    apply first
    apply useMem
    change In q _ (writeAt y (writeAt c (writeAt b x))) (writeAt (link r y) (e d))
    rw [h]
    exact transport (sym (equalLater y m)) (order q (shift y i) (shift (link r y) n) lt)

end NamesModel

end IIR

end

section
/-! 以实际对象项覆盖 ω 的成员。在任意未来语境中比较数名，不判定开放项。 -/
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
open SetLogic.PR.Arith (Empty Next Ordinal NatSet v₁)

theorem omegaAll {C : F (l+1)} (h : e d = omega w)
    (p : ∀ {v} (a : Go q w v) (n : Index v),
      HoldsAt q v (cons (number n) (moveAt a e)) C) : HoldsAt q w e (ball d C) := by
  apply boundedAt
  intro v a t m
  rw [h] at m
  apply focus
  intro u b k
  apply listCases (z := writeAt b t) (omegaShows q u) (ship m b)
  intro V c n _ x
  apply k c
  change ((basis q).val C).atW
    ((Endpoint.frame q names).move (link b c) (cons t (moveAt a e)))
  rw [insert]
  exact substitute x (moveAt (link a (link b c)) e) C (p (link a (link b c)) n)

theorem compareAt (i j : Index w) (m : e d = number i) (n : e f = number j) :
    HoldsAt q w e (.or (.mem d f) (.or (eqv d f) (.mem f d))) := by
  apply focus
  intro v a k
  refine compareOpen (shift a i).property (shift a j).property (Arithmetic.member q v.num) ?_ ?_ ?_
  · intro Y L g h lt
    let b := Go.wk q v h
    let t := link a b
    apply k b
    apply first
    apply useMem
    change In q _ (writeAt t (e d)) (writeAt t (e f))
    rw [m,n]
    exact order q (shift t i) (shift t j) lt
  · intro Y L g h eq
    let b := Go.wk q v h
    let t := link a b
    apply k b
    apply second
    apply first
    apply equality.mpr
    change Equals q _ (writeAt t (e d)) (writeAt t (e f))
    rw [m,n]
    exact numberEq (m := shift t i) (n := shift t j) eq
  · intro Y L g h gt
    let b := Go.wk q v h
    let t := link a b
    apply k b
    apply second
    apply second
    apply useMem
    change In q _ (writeAt t (e f)) (writeAt t (e d))
    rw [m,n]
    exact order q (shift t j) (shift t i) gt

theorem ordinalAt (h : e d = omega w) : HoldsAt q w e (Ordinal d) := by
  refine ⟨?_,?_,?_⟩
  · exact omegaTran h
  · apply omegaAll h
    intro v a i
    apply naturalTran i
    rfl
  · apply omegaAll h
    intro v a i
    apply omegaAll
    · change writeAt a (e d) = _
      rw [h]
      rfl
    intro u b j
    apply compareAt (shift b i) j <;> rfl

end NamesModel

end IIR

end

section
/-! 原语言的自然数公理在具体名字域中成立。后继和反向析取由对象项取得。 -/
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
open SetLogic.PR.Arith (Empty Next Ordinal NatSet v₁)

theorem successorCase (n : Index w) (h : e d = number n) :
    HoldsAt q w e (.or (Empty d) (bex d (Next 0 d.succ))) := by
  apply focus
  intro v a k
  apply inspect q (shift a n)
  · intro u b eq
    apply k b
    apply first
    apply boundedAt (C := .nmem 0 d.succ)
    intro z c x m V g _
    change In q _ x (writeAt (link (link a b) c) (e d)) at m
    rw [h] at m
    exact emptyCase (r := writeAt g x) (ship (mapSet (equalLater c eq) m) g)
  · intro u b i eq
    apply k b
    apply second
    let j := link a b
    apply someAt (number i)
    · change In q u _ (writeAt j (e d))
      rw [h]
      exact mapSet (sym eq) (order q i (next i) (Range.before i.property))
    · have y : Equals q u (number (next i)) (moveAt j e d) := by
        change Equals q _ _ (writeAt j (e d))
        rw [h]
        exact sym eq
      refine ((respect q).formula (Next 0 d.succ) (ρ := cons (number i)
        (fun a => if a = d then number (next i) else moveAt j e a)) (σ := cons (number i) (moveAt j e)) ?_).mp ?_
      · intro a
        cases a using Fin.cases with
        | zero => exact refl q _
        | succ x =>
          simp only [cons, Fin.cases_succ]
          split
          · subst x; exact y
          · exact refl q _
      · apply nextAt i
        · rfl
        · change (if d = d then number (next i) else moveAt j e d) = _
          exact ite_eq_left rfl

theorem natSet (h : e d = omega w) : HoldsAt q w e (NatSet d) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ordinalAt h
  · apply someAt (number (zero w))
    · rw [h]
      exact includes q _
    · apply emptyAt
      rfl
  · apply omegaAll h
    intro v a n
    apply someAt (number (next n))
    · change In q _ _ (writeAt a (e d))
      rw [h]
      exact includes q _
    · apply nextAt n <;> rfl
  · apply omegaAll h
    intro v a n
    apply successorCase n
    rfl

end NamesModel

end IIR

end

section
/-! 对两个原名字以布尔作恰有两个候选的展示。证明两个值均在其中。 -/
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

def fork (x y : Obj X) : Obj X :=
  plainFamily 0 language (bright 0) (hold Write.bool) (chooseName 0 language x y)

theorem forkShows (q : PR 2) (p : TermAt E x tree) (r : TermAt E y tree) :
    Shows E 0 0 language (room q) (words (room q)) (hold Write.bool)
      (Place.unrestricted 0) (chooseName 0 language x y) (fork x y) :=
  (interpretAt q E).entire (alwaysOn (site q E)) (bit E) ((interpretAt q E).choicesAt p r)

theorem forkAt (p : TermAt E x tree) (r : TermAt E y tree) :
    TermAt E (fork x y) tree := (forkShows PR.null p r).code

def two (r s : Element w) : Element w := ⟨fork r.val s.val,forkAt r.property s.property⟩

theorem pairAt (q : PR 2) (r s : Element w) :
    In q w r (two r s) ∧ In q w s (two r s) := by
  let d : Display q w (hold Write.bool) (Place.unrestricted 0)
      (chooseName 0 language r.val s.val) (two r s) :=
    forkShows q r.property s.property
  let h := (interpretAt q w.base).chooseNameBeta r.property s.property
  exact ⟨displayHere d (Place.sideAt _ true) (Place.yesAt _ _ _) (h true),
    displayHere d (Place.sideAt _ false) (Place.yesAt _ _ _) (h false)⟩

def chosen (i : Obj w.X) (h : TermAt w.base i (hold Write.bool))
    (r s : Element w) : Element w :=
  ⟨_,use (bit w.base) (VTree.names (letters w.base))
    ((interpretAt PR.null w.base).choicesAt r.property s.property) h⟩

theorem value (q : PR 2) (r s : Element w) (b : Bool) :
    Equals q w (chosen _ (Place.sideAt w.base b) r s) (if b then r else s) := by
  apply fromEq
  have p := (interpretAt q w.base).chooseNameBeta r.property s.property b
  cases b <;> exact p

end NamesModel

end IIR

end

section
/-! 在任意开放语境中消去二元组的实际子项。不能在 Lean 中判定对象布尔是否为真。 -/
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

def seesBit (q : PR 2) (z x y u i : Obj X) :=
  Place.atW (equal q z (act (chooseName 0 language x y) i)) u

theorem seesAt (q : PR 2) (p : TermAt E z tree) (a : TermAt E x tree) (b : TermAt E y tree)
    (u : Num E n) (h : TermAt E i (hold Write.bool)) :
    Form E (seesBit q z x y n i) 0 := by
  let s := interpretAt q E
  let d := use (bit E) s.namesTy (s.choicesAt a b) h
  exact (s.similarAt p d).typed (Arrow.refl E) u

theorem bitCases {i : Obj w.X} (h : TermAt w.base i (hold Write.bool))
    (m : Equals q w t (chosen i h r s))
    (k : ∀ {v} (a : Go q w v) (b : Bool),
      Equals q v (writeAt a t) (writeAt a (if b then r else s)) → End q v) : End q w := by
  let d := bit w.base
  let A : Family w.X :=
    line (seesBit q (t.val ∘ Prod.fst) (r.val ∘ Prod.fst) (s.val ∘ Prod.fst)
        (w.term ∘ Prod.fst) Prod.snd) (Reached q w.term ∘ Prod.fst)
  let p := Arithmetic.member q w.num
  have h₀ : Form d.bind A 0 :=
    funSpace (E := d.bind) (seesAt (E := d.bind) (z := t.val ∘ Prod.fst) (x := r.val ∘ Prod.fst)
      (y := s.val ∘ Prod.fst) (n := w.term ∘ Prod.fst) (i := Prod.snd) q (t.property.pull d.drop) (r.property.pull d.drop)
      (s.property.pull d.drop) (w.num.pull d.drop) d.var) (p.wk d.drop)
  have k₀ (b : Bool) : Able w.base (fill A (Place.side b)) := by
    let j := seesAt q t.property r.property s.property w.num (Place.sideAt w.base b)
    apply Able.abstract j p
    let a := Go.wk q w j.drop
    exact k a b (trans (r := writeAt a t)
      (s := writeAt a (chosen _ (Place.sideAt w.base b) r s))
      ⟨_, j.var⟩ (equalLater a (value q r s b)))
  exact (Place.bySides h₀ k₀ h).arg (seesAt q t.property r.property s.property w.num h) p m

end NamesModel

end IIR

end

section
/-! 无序对满足双向成员条件，析取在以后的位置消去。 -/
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

theorem pairs (m : In q w t (two r s))
    (k : ∀ {v} (a : Go q w v), Equals q v (writeAt a t) (writeAt a r) → End q v)
    (h : ∀ {v} (a : Go q w v), Equals q v (writeAt a t) (writeAt a s) → End q v) :
    End q w := by
  let d : Display q w (hold Write.bool) (Place.unrestricted 0)
      (chooseName 0 language r.val s.val) (two r s) :=
    forkShows q r.property s.property
  apply fromDisplay d m
  intro v a i p _ x b e
  have g : x = chosen i p (writeAt a r) (writeAt a s) := Subtype.ext b
  rw [g] at e
  apply bitCases p e
  intro u c j
  cases j
  · exact h (link a c)
  · exact k (link a c)

theorem unorderedAt {b : Fin l} (p : e b = two (e d) (e f)) :
    HoldsAt q w e (Unordered d f b) := by
  have y := pairAt q (e d) (e f)
  refine ⟨?_,?_,?_⟩
  · apply useMem
    rw [p]
    exact y.1
  · apply useMem
    rw [p]
    exact y.2
  apply boundedAt (C := .or (eqv 0 d.succ) (eqv 0 f.succ))
  intro v a t m
  rw [p] at m
  apply focus
  intro u c k
  let j := link a c
  refine pairs (t := writeAt c t) (r := writeAt j (e d)) (s := writeAt j (e f))
    (ship m c) ?_ ?_
  · intro V g h
    apply k g
    apply first
    apply equality.mpr
    exact h
  · intro V g h
    apply k g
    apply second
    apply equality.mpr
    exact h

end NamesModel

end IIR

end

section
/-! 比较来自不同表示的无序对。消去负翻译的存在与析取不选取全局代表。 -/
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

variable {r' s' : Element w} {b : Fin l}

theorem eachPair (h : In q w r t) (k : In q w s t) : Sub q w (two r s) t := by
  intro v a x z
  apply enter
  intro u c p
  let j := link a c
  apply pairs (r := writeAt j r) (s := writeAt j s) (ship z c)
  · intro V g t₀
    exact p g (transport (sym t₀) (ship h (link j g)))
  · intro V g t₀
    exact p g (transport (sym t₀) (ship k (link j g)))

theorem pairChange (x : Equals q w r r') (y : Equals q w s s') :
    Equals q w (two r s) (two r' s') := by
  let h := pairAt q r s
  let k := pairAt q r' s'
  exact mutualSub.mpr ⟨eachPair (transport (sym x) k.1) (transport (sym y) k.2),
    eachPair (transport x h.1) (transport y h.2)⟩

theorem alternatives (h : HoldsAt q w e (.or A B))
    (f : ∀ {v} (a : Go q w v), HoldsAt q v (moveAt a e) A → End q v)
    (g : ∀ {v} (a : Go q w v), HoldsAt q v (moveAt a e) B → End q v) : End q w :=
  h (here q w) ⟨fun a => f a,fun a => g a⟩

theorem unorderedEq (h : HoldsAt q w e (Unordered d f b)) :
    Equals q w (e b) (two (e d) (e f)) := by
  apply mutualSub.mpr
  refine ⟨?_,eachPair (getMem h.1) (getMem h.2.1)⟩
  intro v a x m
  apply enter
  intro u c k
  let j := link a c
  let C := F.or (eqv 0 d.succ) (eqv 0 f.succ)
  have p : HoldsAt q u (moveAt j e) (ball b C) := pass (A := ball b C) (e := e) j h.2.2
  have t : HoldsAt q u (cons (writeAt c x) (moveAt j e)) C :=
    Diagram.read (d := basis q) (w := u) (ρ := moveAt j e) (x := b) (B := C)
      p (writeAt c x) (ship m c)
  let E₀ := cons (writeAt c x) (moveAt j e)
  apply alternatives (q := q) (e := E₀) (w := u) (A := eqv 0 d.succ) (B := eqv 0 f.succ) t
  · intro V s m₀
    have hx := (equality (q := q) (w := V) (e := moveAt s E₀) (d := 0) (f := d.succ)).mp m₀
    exact k s (transport (sym hx) (ship (pairAt q (e d) (e f)).1 (link j s)))
  · intro V s m₀
    have hx := (equality (q := q) (w := V) (e := moveAt s E₀) (d := 0) (f := f.succ)).mp m₀
    exact k s (transport (sym hx) (ship (pairAt q (e d) (e f)).2 (link j s)))

end NamesModel

end IIR

end

section
/-! Kuratowski 有序对。两坐标均能从任意同名的表示读回。 -/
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

variable {r' s' : Element w}
def ordered (r s : Element w) := two (two r r) (two r s)
theorem orderedChange (x : Equals q w r r') (y : Equals q w s s') :
    Equals q w (ordered r s) (ordered r' s') := pairChange (pairChange x x) (pairChange x y)

theorem forceEq (h : ∀ {v} (a : Go q w v),
    (∀ {u} (b : Go q v u), Equals q u (writeAt (link a b) r) (writeAt (link a b) s) →
      End q u) → End q v) : Equals q w r s :=
  stability (w := w) ((interpretAt q w.base).similarAt r.property s.property) (fun a k => h a (fun b => k b))

theorem singleEq (h : In q w s (two r r)) : Equals q w s r := by
  apply forceEq
  intro v a k
  exact pairs (t := writeAt a s) (r := writeAt a r) (s := writeAt a r) (ship h a) k k

theorem common (h : In q w t (ordered r s)) :
    In q w r t ∧ Sub q w t (two r s) := by
  constructor
  · apply enter
    intro v a k
    refine pairs (r := writeAt a (two r r)) (s := writeAt a (two r s))
      (t := writeAt a t) (ship h a) ?_ ?_
    · intro u b e
      exact k b (mapSet (sym e) (ship (pairAt q r r).1 (link a b)))
    · intro u b e
      exact k b (mapSet (sym e) (ship (pairAt q r s).1 (link a b)))
  · intro v a x p
    apply enter
    intro u c k
    let j := link a c
    refine pairs (r := writeAt j (two r r)) (s := writeAt j (two r s))
      (t := writeAt j t) (ship h j) ?_ ?_
    · intro V g e
      let d := link j g
      have m := singleEq (s := writeAt (link c g) x) (r := writeAt d r)
        (mapSet e (ship p (link c g)))
      exact k g (transport (sym m) (ship (pairAt q r s).1 d))
    · intro V g e
      exact k g (mapSet e (ship p (link c g)))

theorem inspectPair (h : Equals q w (ordered r s) (ordered r' s')) :
    Equals q w r r' ∧ In q w s (two r' s') := by
  let p := pairAt q (two r r) (two r s)
  exact ⟨sym (singleEq (common (r := r') (s := s') (mapSet h p.1)).1),
    (common (r := r') (s := s') (mapSet h p.2)).2 (here q w) s (pairAt q r s).2⟩

theorem coordinates (h : Equals q w (ordered r s) (ordered r' s')) :
    Equals q w r r' ∧ Equals q w s s' := by
  obtain ⟨a,y⟩ := inspectPair h
  have z := (inspectPair (sym h)).2
  refine ⟨a,?_⟩
  apply forceEq
  intro v b k
  refine pairs (r := writeAt b r') (s := writeAt b s') (t := writeAt b s) (ship y b) ?_ k
  intro u c m
  let j := link b c
  let e := trans (equalLater j a) (sym m)
  let p := pairChange e (refl q (writeAt j s))
  exact k c (sym (singleEq (mapSet p (ship z j))))

end NamesModel

end IIR

end

section
/-! 原始矩阵的有序对定义忠实于两个具体名字的 Kuratowski 编码。 -/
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

variable {b : Fin l}
theorem pairOf (p : e b = ordered (e d) (e f)) :
    HoldsAt q w e (PairOf d f b) := by
  let x := two (e d) (e d)
  let y := two (e d) (e f)
  have h := pairAt q x y
  apply someAt x
  · rw [p]
    exact h.1
  constructor
  · apply unorderedAt
    rfl
  · apply someAt y
    · change In q w y (e b)
      rw [p]
      exact h.2
    constructor
    · apply unorderedAt
      rfl
    · apply unorderedAt
      exact p

def tailPair (d f b : Fin l) :=
  F.and (Unordered d.succ.succ f.succ.succ 0) (Unordered (Fin.succ 0) 0 b.succ.succ)
def innerPair (d f b : Fin l) :=
  F.and (Unordered d.succ d.succ 0) (bex b.succ (tailPair d f b))

theorem donePair (x y : Element w)
    (m : Equals q w x (two (e d) (e d)))
    (s : HoldsAt q w (cons y (cons x e)) (tailPair d f b)) :
    Equals q w (e b) (ordered (e d) (e f)) := by
  let σ := cons y (cons x e)
  have n : Equals q w y (two (e d) (e f)) := unorderedEq (q := q) (w := w) (e := σ)
    (b := 0) (d := d.succ.succ) (f := f.succ.succ) s.1
  have j : Equals q w (e b) (two x y) := unorderedEq (q := q) (w := w) (e := σ)
    (b := b.succ.succ) (d := Fin.succ 0) (f := 0) s.2
  exact trans j (pairChange m n)

theorem midPair (x : Element w) (m : HoldsAt q w (cons x e) (innerPair d f b))
    (k : ∀ {v} (a : Go q w v), Equals q v (writeAt a (e b))
      (ordered (writeAt a (e d)) (writeAt a (e f))) → End q v) : End q w := by
  let ρ := cons x e
  have n : Equals q w x (two (e d) (e d)) :=
    unorderedEq (q := q) (w := w) (e := ρ) (b := 0) (d := d.succ) (f := d.succ) m.1
  refine fromSome (q := q) (w := w) (e := ρ) (d := b.succ) (C := tailPair d f b) m.2 ?_
  intro V g y _ s
  let τ := moveAt g e
  have c : moveAt g ρ = cons (writeAt g x) τ := Frame.insert (M := Endpoint.frame q names)
    (w := w) (v := V) g e x
  rw [c] at s
  exact k g (donePair (e := τ) (d := d) (f := f) (b := b) (writeAt g x) y (equalLater g n) s)

theorem readPair (h : HoldsAt q w e (PairOf d f b)) :
    Equals q w (e b) (ordered (e d) (e f)) := by
  apply forceEq
  intro v a k
  have h₀ : HoldsAt q v (moveAt a e) (bex b (innerPair d f b)) :=
    pass (q := q) (e := e) (w := w) (A := PairOf d f b) a h
  refine fromSome (q := q) (w := v) (e := moveAt a e) (d := b) (C := innerPair d f b) h₀ ?_
  intro u c x _ j
  refine midPair (q := q) (w := u) (e := moveAt c (moveAt a e)) (d := d) (f := f) (b := b) x j ?_
  intro V g s
  exact k (link c g) s

end NamesModel

end IIR

end

section
/-! 把用到的原始元组编解码为名字表。每次换基只须沿有序对逐项保持。 -/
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
abbrev ListAt (w : Endpoint.Place) (j : Nat) := Fin j → Element w

def nest : {j : Nat} → ListAt w j → Element w → Element w
  | 0, _, y => y
  | _+1, a, y => ordered (a 0) (nest (fun i => a i.succ) y)

abbrev reindex (a : Go q w v) (x : ListAt w j) := fun i => writeAt a (x i)

theorem nestMoves (a : Go q w v) (x : ListAt w j) (y : Element w) :
    writeAt a (nest x y) = nest (reindex a x) (writeAt a y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nest,nest,← ih (fun i => x i.succ)]
    rfl

variable {x y : ListAt w j}
theorem valuesEq (h : Equals q w (nest x r) (nest y s)) :
    (∀ i, Equals q w (x i) (y i)) ∧ Equals q w r s := by
  induction j with
  | zero => exact ⟨fun i => Fin.elim0 i,h⟩
  | succ j ih =>
    rw [nest,nest] at h
    obtain ⟨p,m⟩ := coordinates h
    obtain ⟨k,g⟩ := ih m
    exact ⟨Fin.cases p k,g⟩

theorem nestEqual (h : ∀ i, Equals q w (x i) (y i)) (p : Equals q w r s) :
    Equals q w (nest x r) (nest y s) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    rw [nest,nest]
    exact orderedChange (h 0) (ih fun i => h i.succ)

theorem assemble (xs : PR.Arith.Args j l) (h : e f = nest (e ∘ xs) (e d)) :
    HoldsAt q w e (Tuple xs d f) := by
  induction j generalizing l with
  | zero =>
    rw [Tuple]
    apply equality.mpr
    rw [h]
    exact refl q _
  | succ j ih =>
    let x := e (xs 0)
    let y := nest (fun i => e (xs i.succ)) (e d)
    let t := two x y
    rw [Tuple]
    apply someAt t
    · rw [h,nest]
      exact (pairAt q (two x x) t).2
    apply someAt y
    · exact (pairAt q x y).2
    constructor
    · apply pairOf
      exact h
    · apply ih
      rfl

end NamesModel

end IIR

end
