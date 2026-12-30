import IIR.Arithmetic.Part08

set_option autoImplicit false

section
/-! 从原有界元组公式读回相应的名字。按两次取成员的顺序读出尾部。 -/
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

def body (xs : PR.Arith.Args (j+1) l) (d f : Fin l) :=
  F.and (PairOf (up₂ (xs 0)) 0 (up₂ f)) (Tuple (fun i : Fin j => up₂ (xs i.succ)) (up₂ d) 0)

theorem openTuple (xs : PR.Arith.Args (j+1) l) (m : HoldsAt q w e (Tuple xs d f))
    (h : ∀ {v} (a : Go q w v) (x y : Element v),
      HoldsAt q v (cons y (cons x (moveAt a e))) (body xs d f) → End q v) :
    End q w := by
  rw [Tuple] at m
  refine fromSome (q := q) (e := e) (d := f) (C := bex 0 (body xs d f)) m ?_
  intro v a x _ j
  refine fromSome (q := q) (e := cons x (moveAt a e)) (d := 0) (C := body xs d f) j ?_
  intro V b y _ t
  have p : moveAt b (cons x (moveAt a e)) = cons (writeAt b x) (moveAt (link a b) e) :=
    Frame.insert (M := Endpoint.frame q names) (w := v) (v := V) b (moveAt a e) x
  rw [p] at t
  exact h (link a b) _ _ t

theorem unpack (xs : PR.Arith.Args j l) (h : HoldsAt q w e (Tuple xs d f)) :
    Equals q w (e f) (nest (e ∘ xs) (e d)) := by
  induction j generalizing l w with
  | zero =>
    rw [Tuple] at h
    exact equality.mp h
  | succ j ih =>
    apply forceEq
    intro v a k
    refine openTuple (q := q) (e := moveAt a e) (d := d) (f := f) xs
      (pass (A := Tuple xs d f) (e := e) a h) ?_
    intro u b x y m
    let c := link a b
    let ρ := cons y (cons x (moveAt c e))
    let z : PR.Arith.Args j (l+2) := fun i => up₂ (xs i.succ)
    have t : Equals q u (writeAt c (e f)) (ordered (writeAt c (e (xs 0))) y) :=
      readPair (e := ρ) (d := up₂ (xs 0)) (f := 0) (b := up₂ f) m.1
    have g : Equals q u y (nest (fun i : Fin j => writeAt c (e (xs i.succ))) (writeAt c (e d))) :=
      ih (w := u) (e := ρ) (d := up₂ d) (f := 0) z m.2
    apply k b
    rw [nestMoves,nest]
    exact trans t (orderedChange (refl q _) g)

end NamesModel

end IIR

end

section
/-! 有限参列在原演算内用自然数与尾部的依赖和编码。零元也有一个位置。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open Counting (ℕᵢ)
def domain : Nat → Term
  | 0 => unit 0
  | j+1 => (times 0 0 ℕᵢ (domain j)).ty

def boxes : (j : Nat) → (Fin j → Term) → Term
  | 0, _ => star 0
  | j+1, xs => (times 0 0 ℕᵢ (domain j)).pair (xs 0) (boxes j (fun i => xs i.succ))

def slots : (j : Nat) → Term → Fin j → Term
  | 0, _ => Fin.elim0
  | j+1, x =>
    let t := times 0 0 ℕᵢ (domain j)
    SetLogic.cons (t.fst x) (slots j (t.snd x))

def packet (xs : Arithmetic.Vector X j) : Obj X := fun u => boxes j (xs u)
def row (j : Nat) (x : Obj X) : Arithmetic.Vector X j := fun u => slots j (x u)

theorem domainAt (E : Base X) (j : Nat) : Form E (K (domain j)) 0 := by
  induction j with
  | zero => exact one E 0
  | succ j ih => exact timesForm (nat E) ih

theorem packetAt {xs : Arithmetic.Vector X j} (s : Defined E xs) :
    TermAt E (packet xs) (K (domain j)) := by
  induction j with
  | zero => exact sole E 0
  | succ j ih =>
    exact Script.pairOf (nat E) (domainAt E j) (s 0)
      (ih (xs := fun u i => xs u i.succ) fun i => s i.succ)

def tail (j : Nat) (x : Obj X) : Obj X := fun u => (times 0 0 ℕᵢ (domain j)).snd (x u)

theorem uncons (t : TermAt E x (K (domain (j+1)))) :
    TermAt E (tail j x) (K (domain j)) := by
  let n := nat E
  let d := domainAt E j
  exact (proj₂ n (constant n d) t).conv (constBeta n (project n d t) d)

theorem rowAt (t : TermAt E x (K (domain j))) : Defined E (row j x) := by
  induction j generalizing x with
  | zero => exact fun i => Fin.elim0 i
  | succ j ih =>
    exact prepend (project (nat E) (domainAt E j) t) (ih (uncons t))

theorem under {A B : Obj X} {p : Family X} {u v : Obj X}
    (a : Form E A l) (b : Form E B j) (f : TermAt a.bind p (B ∘ Prod.fst))
    (m : TermAt E u A) (n : TermAt E v A) (e : EqAt E u v A) :
    EqAt E (fill p u) (fill p v) B :=
  (Script.beta a (b.wk a.drop) f m).rev.thenEq
    ((arrowEq a b (funLam a b f).same m e).thenEq (Script.beta a (b.wk a.drop) f n))

end NamesModel

end IIR

end

section
/-! 每个坐标的投影有判断计算证明。开放参数不需要先归约为数码。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open Counting (ℕᵢ)
variable {xs : Arithmetic.Vector X j}

theorem rowBeta (s : Defined E xs) (i : Fin j) :
    EqAt E (fun u => row j (packet xs) u i) (fun u => xs u i) (K ℕᵢ) := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    let n := nat E
    let d := domainAt E j
    let ys : Arithmetic.Vector X j := fun u i => xs u i.succ
    have b : Defined E ys := fun i => s i.succ
    cases i using Fin.cases with
    | zero =>
      let p := s 0
      exact Script.firstBeta n (constant n d) p ((packetAt b).conv (constBeta n p d).rev)
    | succ i =>
      let e := Script.secondBeta n (constant n d) (s 0)
        ((packetAt b).conv (constBeta n (s 0) d).rev)
      have c : EqAt E (tail j (packet xs)) (packet ys) (K (domain j)) :=
        e.conv (constBeta n (s 0) d)
      let f := rowAt (j := j) d.var i
      exact (under d n f (uncons (packetAt s)) (packetAt b) c).thenEq (ih b i)

end NamesModel

end IIR

end

section
/-! 在开放位置运行程序，保留对象项。打包后逐投影的名字与原实参同名。 -/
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

abbrev Inputs (w : Endpoint.Place) (j : Nat) := Fin j → Index w

def send (a : Go q w v) (x : Inputs w j) : Inputs v j := fun i => shift a (x i)
def raw (x : Inputs w j) : Arithmetic.Vector w.X j := fun u i => (x i).val u
theorem allAt (x : Inputs w j) : Defined w.base (raw x) := fun i => (x i).property
def evaluate (p : PR j) (x : Inputs w j) : Index w :=
  ⟨programAt p (raw x),program p (raw x) (allAt x)⟩
def numbers (x : Inputs w j) : ListAt w j := number ∘ x

def fields {i : Obj w.X} (h : TermAt w.base i (K (domain j))) : Inputs w j :=
  fun n => ⟨_,rowAt h n⟩

variable {x y : Inputs w j}
def Match (q : PR 2) (x y : Inputs w j) :=
  ∀ i, Equals q w (number (x i)) (number (y i))

theorem packetMatch (q : PR 2) (x : Inputs w j) :
    Match q (fields (packetAt (allAt x))) x := by
  intro i
  apply numberEq
  exact fromJudgment (rowAt (packetAt (allAt x)) i) (x i).property (rowBeta (allAt x) i)

end NamesModel

end IIR

end

section
/-! 逐坐标运输原程序的值。只有在同一个坐标被使用时才在对象内取相等证明。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

variable {f : PR j} {x y : Inputs w j}
def put (x : Inputs w j) (i : Fin j) (r : Index w) : Inputs w j :=
  fun n => if n = i then r else x n

theorem putLater (a : Go q w v) (i : Fin j) (r : Index w) :
    send a (put x i r) = put (send a x) i (shift a r) := by
  funext n
  simp only [send,put]
  split <;> rfl

theorem changeArg (f : PR j) (x : Inputs w j) (i : Fin j) (a b : Index w)
    (p : IsEqual w.base a.val b.val) :
    IsEqual w.base (evaluate f (put x i a)).val (evaluate f (put x i b)).val := by
  let d := nat w.base
  let vector : Arithmetic.Vector (w.X × Term) j :=
    fun p k => if k = i then p.2 else (x k).val p.1
  have e : Defined d.bind vector := by
    intro k
    by_cases h : k = i
    · simp only [vector,h,ite_true]
      exact d.var
    · simp only [vector,h,ite_false]
      exact (x k).property.pull d.drop
  have atArg (t : Index w) : fill (programAt f vector) t.val =
      (evaluate f (put x i t)).val := by
    funext u
    apply congrArg (Counting.interpret f)
    funext k
    change (if k = i then t.val u else (x k).val u) = (put x i t k).val u
    simp only [put]
    split <;> rfl
  have h := congruence (program f vector e) a.property b.property p
  rw [atArg,atArg] at h
  exact h

theorem oneArg (f : PR j) (x : Inputs w j) (i : Fin j) {a b : Index w}
    (p : Equals q w (number a) (number b)) :
    Equals q w (number (evaluate f (put x i a))) (number (evaluate f (put x i b))) := by
  apply forceEq
  intro v u k
  apply (ordinals q).eqCase (shift u a) (shift u b) (substitute (equalLater u p))
  intro V g h
  let s := link u g
  apply k g
  change Equals q V (number (evaluate f (send s (put x i a))))
    (number (evaluate f (send s (put x i b))))
  rw [putLater,putLater]
  apply numberEq
  exact changeArg f (send s x) i (shift s a) (shift s b) h

end NamesModel

end IIR

end

section
/-! 消去任意长度实参中的异名。每一步只使用单坐标的运输与同名传递性。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

variable {x y : Inputs w j}

theorem compatible (f : PR j) (h : Match q x y) :
    Equals q w (number (evaluate f x)) (number (evaluate f y)) := by
  let mix : Nat → Inputs w j := fun n i => if i.val < n then y i else x i
  have climb (n : Nat) (l : n ≤ j) :
      Equals q w (number (evaluate f x)) (number (evaluate f (mix n))) := by
    induction n with
    | zero =>
      have e : mix 0 = x := by funext i; simp [mix]
      rw [e]
      exact refl q _
    | succ n ih =>
      let k : Fin j := ⟨n,l⟩
      have old : put (mix n) k (x k) = mix n := by
        funext a
        by_cases e : a = k
        · subst a
          simp [put,mix,k]
        · simp [put,e]
      have fresh : put (mix n) k (y k) = mix (n+1) := by
        funext a
        by_cases e : a = k
        · subst a
          simp [put,mix,k]
        · have t : a.val ≠ n := fun r => e (Fin.ext r)
          have k₀ : a.val < n + 1 ↔ a.val < n :=
            ⟨fun z => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z) t, Nat.lt_succ_of_lt⟩
          simp [put,e,mix,k₀]
      have c := oneArg f (mix n) k (h k)
      rw [old,fresh] at c
      exact trans (ih (Nat.le_of_succ_le l)) c
  have final : mix j = y := by
    funext i
    exact ite_eq_left i.isLt
  have p := climb j (Nat.le_refl _)
  rwa [final] at p

end NamesModel

end IIR

end

section
/-! 在语法内构造图的一行。所有输入和末尾的结果用同一数名编码。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

def orderedTerm (a b : Obj X) := fork (fork a a) (fork a b)
def lineOf : {j : Nat} → Arithmetic.Vector X j → Obj X → Obj X
  | 0, _, y => y
  | _+1, x, y => orderedTerm (Encoding.code language (bright 0) (fun u => x u 0))
    (lineOf (fun u i => x u i.succ) y)

def entry (p : PR j) (i : Obj X) : Obj X :=
  lineOf (row j i) (Encoding.code language (bright 0) (programAt p (row j i)))

theorem lineAt {x : Arithmetic.Vector X j} (p : Defined E x) (r : TermAt E y tree) :
    TermAt E (lineOf x y) tree := by
  induction j with
  | zero => exact r
  | succ j ih =>
    let a := Encoding.codeAt (letters E) (brightAt E) (p 0)
    let b := ih (x := fun u i => x u i.succ) (fun i => p i.succ)
    exact forkAt (forkAt a a) (forkAt a b)

theorem entryAt (p : PR j) (h : TermAt E i (K (domain j))) :
    TermAt E (entry p i) tree :=
  lineAt (rowAt h) (Encoding.codeAt (letters E) (brightAt E) (program p _ (rowAt h)))

theorem nestVal (x : Inputs w j) (r : Element w) :
    (nest (numbers x) r).val = lineOf (raw x) r.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let y : Inputs w j := fun i => x i.succ
    exact congrArg (orderedTerm (number (x 0)).val) (ih y)

def record (p : PR j) (x : Inputs w j) := nest (numbers x) (number (evaluate p x))

theorem fieldsVal {i : Obj w.X} (p : PR j) (h : TermAt w.base i (K (domain j))) :
    (record p (fields h)).val = entry p i :=
  nestVal (fields h) _

end NamesModel

end IIR

end

section
/-! 原始程序的整个图由有型的实参列生成。先作换基，再逐行给出显示。 -/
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

theorem orderedMove (x y : Obj X) (g : Y → X) :
    orderedTerm x y ∘ g = orderedTerm (x ∘ g) (y ∘ g) := rfl

theorem encMoves (x : Obj X) (g : Y → X) :
    Encoding.code language (bright 0) x ∘ g = Encoding.code language (bright 0) (x ∘ g) := rfl

theorem lineMove (x : Arithmetic.Vector X j) (y : Obj X) (g : Y → X) :
    lineOf x y ∘ g = lineOf (x ∘ g) (y ∘ g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lineOf,lineOf,orderedMove,encMoves,ih]
    <;> rfl

theorem entryMove (p : PR j) (i : Obj X) (g : Y → X) :
    entry p i ∘ g = entry p (i ∘ g) := lineMove _ _ g

def rows (p : PR j) : Obj X := abs (entry p Prod.snd)

theorem rowsAt (p : PR j) (E : Base X) :
    TermAt E (rows p) (line (K (domain j)) tree) :=
  funLam (domainAt E j) (VTree.names (letters E)) (entryAt p (domainAt E j).var)

theorem rowsMove (p : PR j) (g : Y → X) :
    rows p ∘ g = rows p := by
  funext u
  unfold rows abs
  change lam (fun z => entry p (@Prod.snd X Term) (g u,z)) = lam _
  apply congrArg Write.lam
  funext z
  exact congrFun (entryMove p (@Prod.snd X Term) (Prod.map g (@id Term))) (u,z)

theorem rowsBeta (p : PR j) (h : TermAt E i (K (domain j))) :
    EqAt E (act (rows p) i) (entry p i) tree := by
  let d := domainAt E j
  let b := Script.beta d ((VTree.names (letters E)).wk d.drop) (entryAt p d.var) h
  have e : fill (entry p (@Prod.snd X Term)) i = entry p i :=
    entryMove p Prod.snd (fun x => (x,i x))
  rw [← e]
  exact b

def graph (p : PR j) (w : Endpoint.Place) : Element w :=
  ⟨_,((interpretAt PR.null w.base).entire (alwaysOn (site PR.null w.base))
    (domainAt w.base j) (rowsAt p w.base)).code⟩

theorem visible (q : PR 2) (p : PR j) (w : Endpoint.Place) :
    Display q w (K (domain j)) (Place.unrestricted 0) (rows p) (graph p w) :=
  (interpretAt q w.base).entire (alwaysOn (site q w.base))
    (domainAt w.base j) (rowsAt p w.base)

end NamesModel

end IIR

end

section
/-! 程序图的每一行都来自有型实参。给定实参可以写入同名的一行。 -/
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

theorem graphMoves (a : Go q w v) (p : PR j) :
    writeAt a (graph p w) = graph p v := by
  apply Subtype.ext
  exact congrArg (plainFamily 0 language (bright 0) (K (domain j))) (rowsMove p a.subst)

theorem available (q : PR 2) (p : PR j) {i : Obj w.X}
    (h : TermAt w.base i (K (domain j))) :
    In q w (record p (fields h)) (graph p w) := by
  apply displayHere (visible q p w) h (Place.yesAt _ _ _)
  rw [fieldsVal]
  exact rowsBeta p h

theorem arrives (q : PR 2) (p : PR j) (x : Inputs w j) :
    In q w (record p x) (graph p w) := by
  let h := packetAt (allAt x)
  let t := packetMatch q x
  have e : Equals q w (record p (fields h)) (record p x) :=
    nestEqual (x := numbers (fields h)) (y := numbers x) t (compatible p t)
  exact transport e (available q p h)

theorem recover (p : PR j) (m : In q w t (graph p w))
    (k : ∀ {v} (a : Go q w v) (x : Inputs v j),
      Equals q v (writeAt a t) (record p x) → End q v) : End q w := by
  apply fromDisplay (visible q p w) m
  intro v a i z _ y e u
  have h : EqAt v.base y.val (record p (fields z)).val tree := by
    rw [e,rowsMove,fieldsVal]
    exact rowsBeta p z
  exact k a (fields z) (trans u (fromEq h))

end NamesModel

end IIR

end

section
/-! 原矩阵中图的求值谓词等价于该元组属于图。证明在每个可及位置直接成立。 -/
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

theorem atGraph (xs : PR.Arith.Args j l) :
    HoldsAt q w e (PR.Arith.At d xs f) ↔ In q w (nest (e ∘ xs) (e f)) (e d) := by
  constructor
  · intro h
    apply enter
    intro v a k
    let ρ := moveAt a e
    let t : PR.Arith.Args j (l+1) := fun i => (xs i).succ
    have t₀ : HoldsAt q v ρ (bex d (Tuple t f.succ 0)) :=
      pass (q := q) (e := e) (A := PR.Arith.At d xs f) a h
    refine fromSome (q := q) (w := v) (e := ρ) (d := d) (C := Tuple t f.succ 0) t₀ ?_
    intro u b y m c
    let g := link a b
    let z := cons y (moveAt b ρ)
    have h₁ : Equals q u y (nest (reindex g (e ∘ xs)) (writeAt g (e f))) :=
      unpack (d := f.succ) (f := 0) (q := q) (e := z) t c
    apply k b
    rw [nestMoves]
    exact transport h₁ m
  · intro h
    unfold PR.Arith.At
    apply someAt _ h
    apply assemble
    rfl

def Along (q : PR 2) (x : Inputs w j) (xs : ListAt w j) :=
  ∀ i, Equals q w (xs i) (number (x i))

theorem readRecord (p : PR j) (x y : Inputs w j) {xs : ListAt w j}
    (h : Along q x xs) (t : Equals q w (nest xs r) (record p y)) :
    Equals q w r (number (evaluate p x)) := by
  obtain ⟨c,z⟩ := valuesEq (x := xs) (y := numbers y) (r := r) (s := number (evaluate p y)) t
  have e : Match q y x := fun i => trans (sym (c i)) (h i)
  exact trans z (compatible p e)

theorem outputOf (p : PR j) (x : Inputs w j) {xs : ListAt w j} (h : Along q x xs)
    (g : In q w (nest xs r) (graph p w)) : Equals q w r (number (evaluate p x)) := by
  apply forceEq
  intro v a k
  have m := ship g a
  rw [graphMoves] at m
  refine recover (t := writeAt a (nest xs r)) (q := q) (w := v) p m ?_
  intro u b y t
  let s := link a b
  change Equals q u (writeAt s (nest xs r)) (record p y) at t
  rw [nestMoves] at t
  have e : Along q (send s x) (reindex s xs) := fun i => equalLater s (h i)
  exact k b (readRecord (r := writeAt s r) p (send s x) y e t)

end NamesModel

end IIR

end

section
/-! 原图的 At 对每个有型输入恰好读出它在对象演算中的值。 -/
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

theorem computed (p : PR j) (xs : PR.Arith.Args j l) (x : Inputs w j)
    (h : Along q x (e ∘ xs)) (g : e d = graph p w) :
    HoldsAt q w e (PR.Arith.At d xs f) ↔ Equals q w (e f) (number (evaluate p x)) := by
  rw [atGraph,g]
  constructor
  · exact outputOf p x h
  · intro r
    let u := nestEqual (x := e ∘ xs) (y := numbers x) h r
    exact transport (sym u) (arrives q p x)

theorem useGraph (p : PR j) (xs : PR.Arith.Args j l) (x : Inputs w j)
    (g : e d = graph p w) (h : ∀ i, e (xs i) = number (x i)) :
    HoldsAt q w e (PR.Arith.At d xs f) ↔ Equals q w (e f) (number (evaluate p x)) := by
  apply computed p xs x _ g
  intro i
  change Equals q w (e (xs i)) _
  rw [h i]
  exact refl q _

theorem omegaLater (a : Go q w v) (h : r = omega w) : writeAt a r = omega v := by
  subst r
  rfl

theorem nextGraph (p : PR j) (a : Go q w v) (g : r = graph p w) :
    writeAt a r = graph p v := by
  subst r
  exact graphMoves a p

theorem forward (a : Go q w v) (h : r = number (zero w)) :
    writeAt a r = number (zero v) := by
  subst r
  rfl

theorem implication (h : ∀ {v} (a : Go q w v),
    HoldsAt q v (moveAt a e) A → HoldsAt q v (moveAt a e) B) : HoldsAt q w e (SetLogic.imp A B) :=
  Diagram.imply (d := basis q) (w := w) (ρ := e) (A := A) (B := B) h

end NamesModel

end IIR

end
