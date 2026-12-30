import IIR.Arithmetic.Part05

set_option autoImplicit false

section
/-! 从原 WF 到原 AccAll 的抽取。扩张模型与数的基座只须在初始位置双向保持有界公式。 -/
namespace IIR

namespace Endpoint
open Write Script Script.Arithmetic Script.Arithmetic.Path Beth
open SetLogic (PR)
variable {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

open Beth.Frame Beth.Diagram
open SetLogic (cons F)
open SetLogic.PR (Good)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

variable {M : Beth.Frame} {u₀ : M.World} {g : Diagram M} {T : SetLogic.AxSet}
open SetLogic.PR.Arith (count mTI)

structure GraphData (q : PR 2) (d : Diagram (frame q N)) where
  inputs : Args N (count q+2) start
  test : N.At start
  numerals : Numerals q N
  ready : Sat d start inputs (Good q)
  probe : Test d numerals (cons test inputs) (Fin.succ 0) (Fin.succ v₁) 0

end Endpoint

end IIR

end

section
/-! 自然数 n 的第 k 项回读 n−k。表头添一项，表尾复用旧表。一步构造完全在原对象语法内进行。 -/
namespace IIR

namespace Encoding
open Write Script Script.Arithmetic Mahlo
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {F H A B I J x y z a b f g k t u v m n : Obj X} {i j : Nat}

def listOf (F : Obj X) := line (K Counting.ℕᵢ) (VTree.Name 0 F)
def unionOf (F v f : Obj X) := VTree.plainFamily 0 F v (K Counting.ℕᵢ) f

def useTail (f : Obj X) : Success X := fun p k _ => f p ⬝ k
def extend (F a f : Obj X) :=
  runNat 1 (VTree.Name 0 (F ∘ Prod.fst)) a (useTail f)
def fresh (F v : Obj X) : Success X := fun p _ f =>
  extend (K (F p)) (unionOf (K (F p)) (K (v p)) (K f)) (K f) ()
def recordAt (F v : Obj X) :=
  runNat 1 (listOf (F ∘ Prod.fst)) (simple (VTree.empty 0 F)) (fresh F v)
def history (F v n : Obj X) := act (recordAt F v) n
def read (F v n k : Obj X) := act (history F v n) k
def code (F v n : Obj X) := read F v n (K Counting.zero)

variable (h : Form E F 1)
include h

theorem listForm : Form E (listOf F) 1 := funSpace (nat E) (VTree.names h)

theorem nextCourse (s : TermAt E a (VTree.Name 0 F)) (p : TermAt E f (listOf F)) :
    Course E 1 (VTree.Name 0 (F ∘ Prod.fst)) a (useTail f) := by
  refine ⟨(VTree.names h).wk (nat E).drop,s,?_⟩
  intro Y L m n u r i _
  exact use (nat L) ((VTree.names h).wk r) (p.pull r) i

theorem extendAt (s : TermAt E a (VTree.Name 0 F)) (p : TermAt E f (listOf F)) :
    TermAt E (extend F a f) (listOf F) :=
  (nextCourse h s p).full.conv (piEq (nat E) (nat E).same
    (constBeta (nat _) (nat E).var ((VTree.names h).wk (nat E).drop)))

variable (r : TermAt E v F)
include r

theorem unionAt (p : TermAt E f (listOf F)) : TermAt E (unionOf F v f) (VTree.Name 0 F) :=
  VTree.Pack h r (nat E) p

theorem build : Course E 1 (listOf (F ∘ Prod.fst)) (simple (VTree.empty 0 F)) (fresh F v) := by
  refine ⟨(listForm h).wk (nat E).drop,
    funLam (nat E) (VTree.names h) ((VTree.emptyAt h).pull (nat E).drop),?_⟩
  intro Y L m n u t _ p
  exact extendAt (h.wk t) (unionAt (h.wk t) (r.pull t) p) p

theorem historyAt (i : Num E n) : TermAt E (history F v n) (listOf F) :=
  (build h r).apply i

theorem valueAt (i : Num E n) (j : Num E k) : TermAt E (read F v n k) (VTree.Name 0 F) :=
  use (nat E) (VTree.names h) (historyAt h r i) j

theorem codeAt (i : Num E n) : TermAt E (code F v n) (VTree.Name 0 F) :=
  valueAt h r i (start E)

end Encoding

end IIR

end

section
/-! 在任意开放参数下给出表的三条判断等式。重复末尾的空集不影响成员。 -/
namespace IIR

namespace Encoding
open Write Script Script.Arithmetic Mahlo
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {F H A B I J x y z a b f g k t u v m n : Obj X} {i j : Nat}

variable (h : Form E F 1) (r : TermAt E v F)
include h r

theorem nilAt (p : Num E k) :
    EqAt E (read F v (K Counting.zero) k) (VTree.empty 0 F) (VTree.Name 0 F) := by
  let u := arrowEq (nat E) (VTree.names h) (build h r).beginEq p p.same
  exact u.thenEq (Script.beta (nat E) ((VTree.names h).wk (nat E).drop)
    ((VTree.emptyAt h).pull (nat E).drop) p)

theorem consAt (i : Num E n) (p : Num E k) :
    EqAt E (read F v (succ n) k)
      (act (extend F (unionOf F v (history F v n)) (history F v n)) k)
      (VTree.Name 0 F) :=
  arrowEq (nat E) (VTree.names h) ((build h r).endEq i) p p.same

theorem successorAt (i : Num E n) :
    EqAt E (code F v (succ n)) (unionOf F v (history F v n)) (VTree.Name 0 F) :=
  let b := historyAt h r i
  (consAt h r i (start E)).thenEq (nextCourse h (unionAt h r b) b).beginEq

theorem carryAt (i : Num E n) (p : Num E k) :
    EqAt E (read F v (succ n) (succ k)) (read F v n k) (VTree.Name 0 F) :=
  let b := historyAt h r i
  (consAt h r i (increment p)).thenEq ((nextCourse h (unionAt h r b) b).endEq p)

theorem varyAt (s : Num E m) (t : Num E n) (e : EqAt E m n (K Counting.ℕᵢ)) :
    EqAt E (code F v m) (code F v n) (VTree.Name 0 F) :=
  arrowEq (nat E) (VTree.names h) ((build h r).congruent s t e) (start E) (start E).same

end Encoding

end IIR

end

section
/-! 把对象层的稳定谓词读为开放语境的持续真值。两种相对否定按任意开放语境逐向验证。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

def Accept (w : Endpoint.Place) (R : Place.Row w.X) :=
  Place.Has w.base R w.term

theorem persists (h : Place.Fixed w.base (room q) l R) (a : Go q w v)
    (p : Accept w R) : Accept v (R ∘ a.subst) :=
  h.move a.weakening (w.num.pull a.weakening) v.num a.along (p.pull a.weakening)

theorem rejects (h : Place.Fits w.base (room q) l R) :
    Accept w (Place.no (room q) R) ↔
    ∀ {v} (a : Go q w v), Accept v (R ∘ a.subst) → End q v := by
  constructor
  · intro t v a e
    exact (site q v.base).refute (h.pull a.weakening) (w.num.pull a.weakening)
      (t.pull a.weakening) v.num a.along e
  · intro t
    apply (site q w.base).dismiss h w.num
    intro Y L f u k i p e
    exact t (v := ⟨Y,L,u,i⟩) ⟨f,k,p⟩ e

theorem stability (h : Place.Fixed w.base (room q) l R)
    (k : ∀ {v} (a : Go q w v),
      (∀ {u} (b : Go q v u), Accept u (R ∘ (link a b).subst) → End q u) → End q v) :
    Accept w R := by
  apply h.extract w.num
  apply (rejects ((site q w.base).fitsNo h.typed)).mpr
  intro v a t
  exact k a ((rejects (w := v) (q := q) (h.typed.pull a.weakening)).mp t)

theorem positive (h : Place.Fixed w.base (room q) l R) (p : End q w) :
    Accept w R :=
  stability h (fun a _ => Endpoint.later a p)

end NamesModel

end IIR

end

section
/-! 用普通自然数消去构造开放双变量同步归纳。第二个数在每个递归步可重新选取。 -/
namespace IIR

namespace Script.Arithmetic.Range
open Write Counting Path
variable {X Y : Type} {E : Base X} {L : Base Y}
variable {a b c d x y z k n m : Obj X}

abbrev Rule := Term → Term → Term
def atPair (P : Rule) (a b : Obj X) : Obj X := fun u => P (a u) (b u)
def atRow (P : Rule) (a : Obj X) : Obj X := fun u => pi ℕᵢ (P (a u))
variable {P : Rule}

structure Diagonal (P : Rule) : Prop where
  valid : ∀ {X : Type} {E : Base X} {a b}, Num E a → Num E b → Form E (atPair P a b) 0
  left : ∀ {X : Type} {E : Base X} {b}, Num E b → Have E (atPair P (K Counting.zero) b)
  right : ∀ {X : Type} {E : Base X} {a}, Num E a → Have E (atPair P a (K Counting.zero))
  both : ∀ {X : Type} {E : Base X} {a b}, Num E a → Num E b →
    Have E (atPair P a b) → Have E (atPair P (succ a) (succ b))

variable (s : Diagonal P)
include s
theorem Diagonal.row (i : Num E a) : Form E (atRow P a) 0 :=
  makePi (nat E) (s.valid (i.pull (nat E).drop) (nat E).var)

theorem Diagonal.item (i : Num E a) (j : Num E b) (r : Have E (atRow P a)) :
    Have E (atPair P a b) :=
  Have.atArg r (nat E) (s.valid (i.pull (nat E).drop) (nat E).var) j

theorem Diagonal.next (i : Num E a) (r : Have E (atRow P a)) :
    Have E (atRow P (succ a)) := by
  let p := nat E
  let q := nat p.bind
  let m := p.drop.comp q.drop
  let h := i.pull p.drop
  let k := i.pull m
  let f := s.valid (increment h) p.var
  let w := s.valid (increment k) q.var
  exact abstractArg p f (splitNumber w (s.right (increment h))
    (s.both k q.var (s.item k q.var (r.pull m))) p.var)

theorem Diagonal.conclude (i : Num E a) (j : Num E b) : Have E (atPair P a b) := by
  let p := nat E
  let f := s.row p.var
  let z := abstractArg p (s.valid (start _) p.var) (s.left p.var)
  exact s.item i j (induct (D := atRow P Prod.snd) f z
    (s.next (p.var.pull f.drop) (given f.var)) i)

end Script.Arithmetic.Range

end IIR

end

section
/-! 从 x < 1+y 在对象语言内恢复 x−y=0，保留截断减法的原始参数次序。 -/
namespace IIR

namespace Script.Arithmetic.Range
open Write Counting Path
variable {X Y : Type} {E : Base X} {L : Base Y}
variable {a b c d x y z k n m : Obj X}

abbrev Lt (E : Base X) (a b : Obj X) := Have E (holds lessCode a b)
abbrev Le (E : Base X) (a b : Obj X) := IsEqual E (minus b a) (K Counting.zero)

theorem ltAt (i : Num E a) (j : Num E b) : Form E (holds lessCode a b) 0 :=
  positiveAt (diff i j)
theorem leAt (i : Num E a) (j : Num E b) : Form E (equalN (minus b a) (K Counting.zero)) 0 :=
  idForm (nat E) (diff j i) (start E)
theorem expand (i : Num E a) (j : Num E b) (p : Lt E a b) :
    Lt E (succ a) (succ b) :=
  let d := diff i j
  let e := diff (increment i) (increment j)
  along (positiveAt (nat E).var) d e (Multiple.reversePath e d (shift i j)) p
theorem least (j : Num E b) : Lt E (K Counting.zero) (succ b) :=
  let z := start E
  let s := increment j
  along (positiveAt (nat E).var) s (diff z s) (fromJudgment s (diff z s) (baseDiff s).rev)
    (fromJudgment (test s) z (nextCheck j))

def trimRule (x y : Term) :=
  edge lessCode x (Counting.next y) ⟶ equalN (minus (K y) (K x)) (K Counting.zero) ()

theorem trimAt (i : Num E a) (j : Num E b) :
    Form E (atPair trimRule a b) 0 := funSpace (ltAt i (increment j)) (leAt i j)

theorem trimOf (i : Num E a) (j : Num E b) (p : Have E (atPair trimRule a b))
    (t : Lt E a (succ b)) : Le E a b := Have.use p (ltAt i (increment j)) (leAt i j) t

theorem restore (i : Num E a) (j : Num E b) (e : Le E a b) : Le E (succ a) (succ b) :=
  Multiple.continuePath (diff (increment j) (increment i)) (diff j i) (start E) (shift j i) e

theorem trimmed : Diagonal trimRule := by
  refine ⟨fun i j => trimAt i j,?_,?_,?_⟩
  · intro X E b j
    let p := ltAt (start E) (increment j)
    exact imply p (leAt (start E) j) ((annihilate j).pull p.drop)
  · intro X E a i
    let p := nat E
    let z := start E
    let y := start p.bind
    let d := trimAt p.var y
    let e := ltAt z (increment z)
    let g := ltAt (increment p.var) (increment y)
    refine splitNumber d (imply e (leAt z z) ((annihilate z).pull e.drop)) ?_ i
    exact imply g (leAt (increment p.var) y)
      (smaller.bottom (p.var.pull g.drop) ((leAt (increment p.var) y).wk g.drop)
        (smaller.contract (p.var.pull g.drop) (start _) (given g.var)))
  · intro X E a b i j w
    let p := ltAt (increment i) (increment (increment j))
    let t := i.pull p.drop
    let u := j.pull p.drop
    exact imply p (leAt (increment i) (increment j))
      (restore t u (trimOf t u (w.pull p.drop) (smaller.contract t (increment u) (given p.var))))

theorem trim (i : Num E a) (j : Num E b) (t : Lt E a (succ b)) : Le E a b :=
  trimOf i j (trimmed.conclude i j) t

end Script.Arithmetic.Range

end IIR

end

section
/-! 只用对象内等式在倒序表中定位小于后继的任意开放自然数。找到的位置可在原语法内投影。 -/
namespace IIR

namespace Script.Arithmetic.Range
open Write Counting Path
variable {X Y : Type} {E : Base X} {L : Base Y}
variable {a b c d x y z k n m : Obj X}

def targetAt (x y : Obj X) : Family X :=
  equalN (x ∘ Prod.fst) (minus Prod.snd (y ∘ Prod.fst))
def occurrence (x y : Term) := someIndex (targetAt (K x) (K y)) ()
def found (x y : Obj X) := fun r => occurrence (x r) (y r)
def law (x y : Obj X) := fun r => edge lessCode (x r) (Counting.next (y r)) ⟶ found x y r
def fullRow (y : Term) := pi ℕᵢ fun x => law (K x) (K y) ()
def full (y : Obj X) := fun z => fullRow (y z)

theorem target (i : Num E x) (j : Num E y) : Over E (targetAt x y) 0 :=
  let h := nat E
  idForm (nat _) (i.pull h.drop) (diff h.var (j.pull h.drop))

theorem foundAt (i : Num E x) (j : Num E y) : Form E (found x y) 0 :=
  someType (target i j)

theorem top (i : Num E x) (j : Num E y) (p : IsEqual E x y) : Have E (found x y) :=
  let e := fromJudgment j (diff (start E) j) (baseDiff j).rev
  giveSome (target i j) (start E) (Multiple.continuePath i j (diff (start E) j) p e)

theorem includeSlot (i : Num E x) (j : Num E y) (p : Have E (found x y)) :
    Have E (found x (succ y)) := by
  obtain ⟨k,h,w⟩ := getSome (target i j) p
  let e := diff (increment h) (increment j)
  exact giveSome (target i (increment j)) (increment h)
    (Multiple.continuePath i (diff h j) e w (Multiple.reversePath e (diff h j) (shift h j)))

theorem lawAt (i : Num E x) (j : Num E y) :
    Form E (law x y) 0 := funSpace (ltAt i (increment j)) (foundAt i j)

theorem allAt (j : Num E y) : Form E (full y) 0 :=
  makePi (nat E) (lawAt (nat E).var (j.pull (nat E).drop))

theorem seek (i : Num E x) (j : Num E y) (h : Have E (full y))
    (p : Lt E x (succ y)) : Have E (found x y) :=
  let u := Have.atArg h (nat E) (lawAt (nat E).var (j.pull (nat E).drop)) i
  Have.use u (ltAt i (increment j)) (foundAt i j) p

theorem location (i : Num E x) (j : Num E y) (p : Lt E x (succ y))
    (smallerItems : ∀ {Y : Type} {L : Base Y} {f : Y → X}, Arrow L E f →
      Lt L (x ∘ f) (y ∘ f) → Have L (found (x ∘ f) (y ∘ f))) : Have E (found x y) := by
  refine byZero (diff i j) (foundAt i j) ?_ (fun e t => smallerItems e t)
  intro Y L f r e
  let s := i.pull r
  let t := j.pull r
  exact top s t (Multiple.agree s t e (trim s t (p.pull r)))

theorem baseLaw (i : Num E x) : Have E (law x (K Counting.zero)) := by
  let z := start E
  let a := ltAt i (increment z)
  let r := i.pull a.drop
  exact imply a (foundAt i z) (location r (start _) (given a.var)
    (fun f => smaller.bottom (r.pull f) (foundAt (r.pull f) (start _))))

theorem copy (i : Num E x) (j : Num E y) (h : Have E (full y))
    {f : Y → X} (u : Arrow L E f) (p : Lt L (x ∘ f) (succ (y ∘ f))) :
    Have L (found (x ∘ f) (succ (y ∘ f))) :=
  includeSlot (i.pull u) (j.pull u) (seek (i.pull u) (j.pull u) (h.pull u) p)

theorem nextLaw (i : Num E x) (j : Num E y) (h : Have E (full y)) :
    Have E (law x (succ y)) := by
  let a := ltAt i (increment (increment j))
  let r := i.pull a.drop
  exact imply a (foundAt i (increment j)) (location r (increment (j.pull a.drop))
    (given a.var) (fun f t => copy i j h (a.drop.comp f) t))

theorem allKnown (j : Num E y) : Have E (full y) := by
  let a := nat E
  let z := abstractArg a (lawAt a.var (start _)) (baseLaw a.var)
  let b := allAt a.var
  let c := nat b.bind
  let r := a.var.pull (b.drop.comp c.drop)
  exact induct (D := full Prod.snd) b z
    (abstractArg c (lawAt c.var (increment r)) (nextLaw c.var r ((given b.var).pull c.drop))) j

theorem locate (i : Num E x) (j : Num E y) (p : Lt E x (succ y)) :
    ∃ k, Num E k ∧ IsEqual E x (minus k y) :=
  getSome (target i j) (seek i j (allKnown j) p)

end Script.Arithmetic.Range

end IIR

end

section
/-! 开项表的反向包含。截断减法的每个值都小于该表代表的后继，自然数层的有界性由此取得。 -/
namespace IIR

namespace Script.Arithmetic.Range
open Write Counting Path
variable {X Y : Type} {E : Base X} {L : Base Y}
variable {a b c d x y z k n m : Obj X}

theorem transportLt (i : Num E a) (j : Num E b) (u : Num E c)
    (e : IsEqual E a b) (s : Lt E a c) : Lt E b c :=
  along (ltAt (nat E).var (u.pull (nat E).drop)) i j e s

theorem before (i : Num E a) : Lt E a (succ a) := by
  let h := nat E
  let k := ltAt h.var (increment h.var)
  let t := h.var.pull k.drop
  exact induct (D := holds lessCode Prod.snd (succ Prod.snd)) k (least (start E))
    (expand t (increment t) (given k.var)) i

def enlarge (x y : Term) := edge lessCode x y ⟶ edge lessCode x (Counting.next y)

theorem extendAt (i : Num E x) (j : Num E y) : Form E (atPair enlarge x y) 0 :=
  funSpace (ltAt i j) (ltAt i (increment j))

theorem monotone : Diagonal enlarge := by
  refine ⟨fun i j => extendAt i j,?_,?_,?_⟩
  · intro X E y j
    let h := ltAt (start E) j
    exact imply h (ltAt (start E) (increment j)) ((least j).pull h.drop)
  · intro X E x i
    let h := ltAt i (start E)
    let k := ltAt i (increment (start E))
    exact imply h k (smaller.bottom (i.pull h.drop) (k.wk h.drop) (given h.var))
  · intro X E x y i j e
    let h := ltAt (increment i) (increment j)
    let k := ltAt (increment i) (increment (increment j))
    let s := i.pull h.drop
    let t := j.pull h.drop
    exact imply h k (expand s (increment t) (Have.use (e.pull h.drop)
      (ltAt s t) (ltAt s (increment t)) (smaller.contract s t (given h.var))))

theorem later (i : Num E x) (j : Num E y) (t : Lt E x y) : Lt E x (succ y) :=
  Have.use (monotone.conclude i j) (ltAt i j) (ltAt i (increment j)) t

def inRange (k n : Term) := edge lessCode (minus (K k) (K n) ()) (Counting.next n)

theorem inside : Diagonal inRange := by
  refine ⟨fun i j => ltAt (diff i j) (increment j),?_,?_,?_⟩
  · intro X E y j
    let k := diff (start E) j
    exact transportLt j k (increment j) (fromJudgment j k (baseDiff j).rev) (before j)
  · intro X E x i
    let z := start E
    let k := diff i z
    exact transportLt z k (increment z) (Multiple.reversePath k z (annihilate i)) (least z)
  · intro X E x y i j p
    let k := diff i j
    let t := diff (increment i) (increment j)
    exact transportLt k t (increment (increment j)) (Multiple.reversePath t k (shift i j))
      (later k (increment j) p)

theorem bound (i : Num E k) (j : Num E n) : Lt E (minus k n) (succ n) :=
  inside.conclude i j

end Script.Arithmetic.Range

end IIR

end

section
/-! 把同层名字的判断相等和自然数内等式用于替换。有意分别保留两类等式。 -/
namespace IIR

namespace Encoding
open Write Script Script.Arithmetic Mahlo
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {F H A B I J x y z a b f g k t u v m n : Obj X} {i j : Nat}

abbrev SameName (E : Base X) (F a b : Obj X) :=
  Have E (Mahlo.path 1 (VTree.Name 0 F) a b)

variable (h : Form E F 1)
include h

theorem pathCong (s : TermAt E a (VTree.Name 0 F)) (s' : TermAt E x (VTree.Name 0 F))
    (t : TermAt E b (VTree.Name 0 F)) (t' : TermAt E y (VTree.Name 0 F))
    (e : EqAt E a x (VTree.Name 0 F)) (g : EqAt E b y (VTree.Name 0 F)) :
    Same E (Mahlo.path 1 (VTree.Name 0 F) a b) (Mahlo.path 1 (VTree.Name 0 F) x y) 1 := by
  let u := VTree.names h
  let k := u.wk u.drop
  exact together u k s s' e t t' g (idForm (k.wk k.drop) (u.var.pull k.drop) k.var)

theorem readSame (s : TermAt E a (VTree.Name 0 F)) (t : TermAt E b (VTree.Name 0 F))
    (e : EqAt E a b (VTree.Name 0 F)) : SameName E F a b :=
  (given (reflexive (VTree.names h) s)).convert (pathCong h s s s t s.same e)

variable (r : TermAt E v F)
include r

theorem restate (s : TermAt E a (VTree.Name 0 F)) (i : Num E m) (j : Num E n)
    (e : IsEqual E m n) (u : SameName E F a (code F v m)) : SameName E F a (code F v n) :=
  let b := nat E
  along (idForm ((VTree.names h).wk b.drop) (s.pull b.drop)
    (codeAt (h.wk b.drop) (r.pull b.drop) b.var)) i j e u

theorem respect (i : Num E m) (j : Num E n) (e : IsEqual E m n) :
    SameName E F (code F v m) (code F v n) :=
  restate h r (codeAt h r i) i j e (given (reflexive (VTree.names h) (codeAt h r i)))

end Encoding

end IIR

end

section
/-! 在原 IIR 的内等式中证明整张表精确表示截断减法。内层按下标分类，外层对表长归纳。 -/
namespace IIR

namespace Encoding
open Write Script Script.Arithmetic Mahlo
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {F H A B I J x y z a b f g k t u v m n : Obj X} {i j : Nat}

def identity (F v n k : Obj X) : Obj X :=
  Mahlo.path 1 (VTree.Name 0 F) (read F v n k) (code F v (minus k n))

def allTerm (F v n : Term) : Term :=
  pi Counting.ℕᵢ fun t => identity (K F) (K v) (K n) (K t) ()

def allEntries (F v n : Obj X) : Obj X :=
  fun p => allTerm (F p) (v p) (n p)

variable (h : Form E F 1) (r : TermAt E v F)
include h r

theorem identityAt (s : Num E n) (p : Num E k) : Form E (identity F v n k) 1 :=
  idForm (VTree.names h) (valueAt h r s p) (codeAt h r (diff p s))

theorem entriesAt (s : Num E n) : Form E (allEntries F v n) 1 :=
  let a := nat E
  makePi a (identityAt (h.wk a.drop) (r.pull a.drop) (s.pull a.drop) a.var)

theorem zeroTable (p : Num E k) : Have E (identity F v (K Counting.zero) k) := by
  let a := start E
  have e := (nilAt h r p).thenEq (nilAt h r a).rev
  let z := valueAt h r a p
  exact restate h r z a (diff p a) (Multiple.reversePath (diff p a) a (annihilate p))
    (readSame h z (codeAt h r a) e)

theorem header (s : Num E n) : Have E (identity F v n (K Counting.zero)) :=
  readSame h (codeAt h r s) (codeAt h r (diff (start E) s))
    (varyAt h r s (diff (start E) s) (baseDiff s).rev)

theorem item (s : Num E n) (p : Num E k) (e : Have E (allEntries F v n)) :
    Have E (identity F v n k) :=
  let a := nat E
  Have.atArg e a (identityAt (h.wk a.drop) (r.pull a.drop) (s.pull a.drop) a.var) p

theorem skip (s : Num E n) (p : Num E k) (e : Have E (allEntries F v n)) :
    Have E (identity F v (succ n) (succ k)) := by
  let z := valueAt h r s p
  let w := valueAt h r (increment s) (increment p)
  let b := codeAt h r (diff p s)
  let l := diff (increment p) (increment s)
  have f := (item h r s p e).convert (pathCong h z w b b (carryAt h r s p).rev b.same)
  exact restate h r w (diff p s) l (Multiple.reversePath l (diff p s) (shift p s)) f

set_option maxHeartbeats 1200000 in
theorem nextTable (s : Num E n) (e : Have E (allEntries F v n)) :
    Have E (allEntries F v (succ n)) := by
  let a := nat E
  let b := nat a.bind
  let j := a.drop.comp b.drop
  let d := identityAt (h.wk a.drop) (r.pull a.drop) (increment (s.pull a.drop)) a.var
  let u := identityAt (h.wk j) (r.pull j) (increment (s.pull j)) b.var
  exact abstractArg a d (splitNumber u
    (header (h.wk a.drop) (r.pull a.drop) (increment (s.pull a.drop)))
    (skip (h.wk j) (r.pull j) (s.pull j) b.var (e.pull j)) a.var)

theorem starts : Have E (allEntries F v (K Counting.zero)) :=
  let a := nat E
  abstractArg a (identityAt (h.wk a.drop) (r.pull a.drop) (start _) a.var)
    (zeroTable (h.wk a.drop) (r.pull a.drop) a.var)

theorem allAt (s : Num E n) : Have E (allEntries F v n) := by
  let a := nat E
  let b := entriesAt (h.wk a.drop) (r.pull a.drop) a.var
  let j := a.drop.comp b.drop
  exact induct (D := allEntries (F ∘ Prod.fst) (v ∘ Prod.fst) Prod.snd) b (starts h r)
    (nextTable (h.wk j) (r.pull j) (a.var.pull b.drop) (given b.var)) s

theorem actual (s : Num E n) (p : Num E k) :
    SameName E F (read F v n k) (code F v (minus k n)) :=
  item h r s p (allAt h r s)

end Encoding

end IIR

end

section
/-! 实际基座取原 IIR 内的 W 名字，守卫是位置上的小类型族。成员判断直接取对象稳定关系。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

def language : Obj X := Mahlo.family 0 (K Counting.ℕᵢ)
def tree : Obj X := Name 0 language

theorem letters (E : Base X) : Form E language 1 :=
  funSpace (nat E) (univ E 0)
theorem brightAt (E : Base X) : TermAt E (bright 0) language :=
  constant (nat E) (one E 0)

theorem interpretAt (q : PR 2) (E : Base X) :
    Sense E 0 0 language (room q) (words (room q)) := localWords (site q E)

def names : Endpoint.Names where
  admits E t := TermAt E t tree
  defaultName E := ⟨_,VTree.emptyAt (letters E)⟩
  change r h := h.pull r

abbrev Element (w : Endpoint.Place) := names.At w

def equal (q : PR 2) (x y : Obj X) := similar 0 0 language (room q) (words (room q)) x y
def has (q : PR 2) (x y : Obj X) := VTree.member 0 0 language (room q) (words (room q)) x y

theorem good (s : TermAt E x tree) (t : TermAt E y tree) :
    Place.Fixed E (room q) 0 (has q x y) := (interpretAt q E).memberAt s t

def member (q : PR 2) : (Endpoint.frame q names).Truth 2 where
  atW := fun {w} e => Accept w (has q (e 0).val (e 1).val)
  push := by
    intro w v a e p
    exact persists (good (q := q) (e 0).property (e 1).property) a p
  stable := by
    intro w e k
    exact stability (w := w) (good (q := q) (e 0).property (e 1).property)
      (fun a r => k a (fun b => r b))

/-- 只用于有界纯式的基座。ad 不出现在 Matrix 中，专门的扩张模型另行解释它。 -/
def basis (q : PR 2) : Diagram (Endpoint.frame q names) where
  mem := member q
  ad := by
    exact ⟨fun {_} _ => True,fun {_ _} _ {_} _ => trivial,fun {_ _} _ => trivial⟩

abbrev In (q : PR 2) (w : Endpoint.Place) (x y : Element w) := Mem (basis q) w x y
def Equals (q : PR 2) (w : Endpoint.Place) (x y : Element w) := Accept w (equal q x.val y.val)

def number (x : Index w) : Element w :=
  ⟨_,Encoding.codeAt (letters w.base) (brightAt w.base) x.property⟩

def digits (q : PR 2) : Numerals q names where
  name := number
  change _ _ := rfl

end NamesModel

end IIR

end
