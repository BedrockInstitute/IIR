import IIR.Arithmetic.Part06

set_option autoImplicit false

section
/-! 在实际基座中，内等式给出双向子树匹配，双向匹配保持原有语言中的所有公式。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

variable {r s t : Element w}

theorem refl (q : PR 2) (x : Element w) : Equals q w x x :=
  (interpretAt q w.base).self x.property w.num

theorem sym (h : Equals q w r s) : Equals q w s r :=
  (interpretAt q w.base).sym r.property s.property w.num h

theorem trans (h : Equals q w r s) (k : Equals q w s t) : Equals q w r t :=
  (interpretAt q w.base).trans r.property s.property t.property w.num h k

theorem equalLater (a : Go q w v) (h : Equals q w r s) :
    Equals q v (writeAt a r) (writeAt a s) :=
  persists ((interpretAt q w.base).similarAt r.property s.property) a h

def respect (q : PR 2) : EqualityLaw (basis q) where
  rel := fun {w} => Equals q w
  self := refl q
  push := fun a => equalLater a
  mem := fun {w x y z t} => (interpretAt q w.base).replace
    x.property y.property z.property t.property w.num
  ad := fun _ => Iff.rfl

theorem substitute (h : Equals q w r s) : SameAt (basis q) r s := by
  intro m e A
  apply ((respect q).formula A (ρ := SetLogic.cons r e) (σ := SetLogic.cons s e) ?_).mp
  intro i
  cases i using Fin.cases
  · exact h
  · exact refl q _

theorem fromEq (h : EqAt w.base r.val s.val tree) : Equals q w r s :=
  (interpretAt q w.base).conform r.property s.property w.num h

theorem fromId (h : Encoding.SameName w.base language r.val s.val) : Equals q w r s := by
  let g := interpretAt q w.base
  exact (g.linkedVia g.computeAt r.property s.property s.property w.num h).mpr (g.self s.property w.num)

theorem transport (a : Equals q w r s) (p : In q w r t) : In q w s t :=
  (interpretAt q w.base).changeMember r.property s.property t.property w.num a p

theorem mapSet (a : Equals q w s t) (p : In q w r s) : In q w r t :=
  (interpretAt q w.base).changeSet r.property s.property t.property w.num a p

theorem numberEq {m n : Index w} (h : IsEqual w.base m.val n.val) :
    Equals q w (number m) (number n) :=
  fromId (Encoding.respect (letters w.base) (brightAt w.base) m.property n.property h)

end NamesModel

end IIR

end

section
/-! 对带有自由变量的任意对象自然数分零项和后继。分类发生在待求证明的对象项内部。 -/
namespace IIR

namespace Script.Arithmetic.Range
open Write Counting Path
variable {X Y : Type} {E : Base X} {L : Base Y}
variable {a b c d x y z k n m : Obj X}

theorem casesAt (i : Num E x) (p : Form E a 0)
    (z : ∀ {Y : Type} {L : Base Y} {f : Y → X}, Arrow L E f →
      IsEqual L (x ∘ f) (K Counting.zero) → Have L (a ∘ f))
    (s : ∀ {Y : Type} {L : Base Y} {f : Y → X} {y}, Arrow L E f →
      Num L y → IsEqual L (x ∘ f) (succ y) → Have L (a ∘ f)) : Have E a := by
  let h := nat E
  let b := idForm (nat E) i (start E)
  let c := idForm (nat h.bind) (i.pull h.drop) (increment h.var)
  let t := funSpace (idForm (nat h.bind) (i.pull h.drop) h.var) (p.wk h.drop)
  let h₀ := imply b p (z b.drop (given b.var))
  let hs := imply c (p.wk h.drop) (s (h.drop.comp c.drop) (h.var.pull c.drop) (given c.var))
  exact Have.use (splitNumber t h₀ hs i) (idForm h i i) p (reflAt i)

theorem atRight (i : Num E x) (j : Num E y) (k : Num E z)
    (e : IsEqual E y z) (h : Lt E x y) : Lt E x z :=
  along (ltAt (i.pull (nat E).drop) (nat E).var) j k e h

theorem cut (i : Num E x) (j : Num E y) (p : Form E a 0) (h : Lt E x (succ y))
    (here : ∀ {Y : Type} {L : Base Y} {f : Y → X}, Arrow L E f →
      IsEqual L (x ∘ f) (y ∘ f) → Have L (a ∘ f))
    (prior : ∀ {Y : Type} {L : Base Y} {f : Y → X}, Arrow L E f →
      Lt L (x ∘ f) (y ∘ f) → Have L (a ∘ f)) : Have E a := by
  apply byZero (diff i j) p _ (fun r t => prior r t)
  intro Y L f r u
  exact here r (Multiple.agree (i.pull r) (j.pull r) u ((trim i j h).pull r))

end Script.Arithmetic.Range

end IIR

end

section
/-! 每个小于后继的对象数都实际命中一根可见分枝，且逐项读出的都是更小的数。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

abbrev zero (w : Endpoint.Place) : Index w := ⟨_,Arithmetic.start w.base⟩
def next (n : Index w) : Index w := ⟨_,increment n.property⟩
def diff (k n : Index w) : Index w := ⟨_,Arithmetic.diff k.property n.property⟩
abbrev Less (m n : Index w) := Range.Lt w.base m.val n.val

def tab (n : Index w) : Obj w.X := Encoding.history language (bright 0) n.val
def table (n : Index w) : Element w :=
  ⟨_,Encoding.unionAt (letters w.base) (brightAt w.base)
    (Encoding.historyAt (letters w.base) (brightAt w.base) n.property)⟩
def item (n k : Index w) : Element w :=
  ⟨_,Encoding.valueAt (letters w.base) (brightAt w.base) n.property k.property⟩

theorem tableEq (q : PR 2) (n : Index w) :
    Equals q w (number (next n)) (table n) :=
  fromEq (Encoding.successorAt (letters w.base) (brightAt w.base) n.property)

theorem itemEq (q : PR 2) (n k : Index w) :
    Equals q w (item n k) (number (diff k n)) :=
  fromId (Encoding.actual (letters w.base) (brightAt w.base) n.property k.property)

theorem itemLt (n k : Index w) : Less (diff k n) (next n) :=
  Range.bound k.property n.property

theorem occurrence (q : PR 2) (n k : Index w) :
    In q w (item n k) (table n) :=
  (interpretAt q w.base).atAll (alwaysOn (site q w.base)) (nat w.base)
    (Encoding.historyAt (letters w.base) (brightAt w.base) n.property) w.num k.property

theorem inside (q : PR 2) (m n : Index w) (h : Less m (next n)) :
    In q w (number m) (number (next n)) := by
  obtain ⟨k,s,p⟩ := Range.locate m.property n.property h
  let j : Index w := ⟨k,s⟩
  have a : Equals q w (number m) (number (diff j n)) := numberEq p
  exact mapSet (sym (tableEq q n)) (transport (trans (itemEq q n j) (sym a)) (occurrence q n j))

end NamesModel

end IIR

end

section
/-! 从任意对象自然数的实际严格小于证明取得名字成员。用相对稳定性承接开项，不给数名添加规范形公理。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

variable {r s : Element w}

theorem ship (p : In q w r s) (a : Go q w v) :
    In q v (writeAt a r) (writeAt a s) :=
  persists (good (q := q) r.property s.property) a p

theorem enter (h : ∀ {v} (a : Go q w v),
    (∀ {u} (b : Go q v u), In q u (writeAt (link a b) r) (writeAt (link a b) s) →
      End q u) → End q v) : In q w r s :=
  stability (w := w) (good (q := q) r.property s.property) (fun a k => h a (fun b => k b))

theorem inspect (q : PR 2) (n : Index w)
    (z : ∀ {v} (a : Go q w v), Equals q v (number (shift a n)) (number (zero v)) → End q v)
    (s : ∀ {v} (a : Go q w v) (i : Index v),
      Equals q v (number (shift a n)) (number (next i)) → End q v) : End q w := by
  refine Range.casesAt n.property (Arithmetic.member q w.num) ?_ ?_
  · intro Y L f r p
    exact z (Go.wk q w r) (numberEq p)
  · intro Y L f y r h p
    exact s (Go.wk q w r) ⟨y,h⟩ (numberEq p)

theorem order (q : PR 2) (m n : Index w) (p : Less m n) :
    In q w (number m) (number n) := by
  apply enter
  intro v a r
  refine Range.casesAt (shift a n).property (Arithmetic.member q v.num) ?_ ?_
  · intro Y L f t z
    let k := a.weakening.comp t
    exact smaller.bottom (m.property.pull k) ((Arithmetic.member q v.num).wk t)
      (Range.atRight (m.property.pull k) (n.property.pull k) (start _) z (p.pull k))
  · intro Y L f y t h e
    let b := Go.wk q v t
    let c := link a b
    let u : Endpoint.Place := ⟨Y,L,v.term ∘ f,v.num.pull t⟩
    let j : Index u := ⟨y,h⟩
    have k : Equals q _ (number (shift c n)) (number (next j)) := numberEq e
    apply r b
    apply mapSet (sym k)
    exact inside q (shift c m) j
      (Range.atRight (shift c m).property (shift c n).property
        (increment h) e (p.pull c.weakening))

end NamesModel

end IIR

end

section
/-! 实际显示的分枝使用原对象项作下标。消去时允许取更晚世界里的新实参，结论为当前点停止。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

variable {I f : Obj w.X} {H : Place.Grid w.X} {t z : Element w}

abbrev Display (q : PR 2) (w : Endpoint.Place) (I : Obj w.X)
    (H : Place.Grid w.X) (f : Obj w.X) (t : Element w) :=
  Shows w.base 0 0 language (room q) (words (room q)) I H f t.val

theorem fromDisplay (h : Display q w I H f t) (m : In q w z t)
    (k : ∀ {v} (a : Go q w v) {i : Obj v.X}, TermAt v.base i (I ∘ a.subst) →
      Accept v (Place.right (H ∘ a.subst) i) →
      ∀ x : Element v, x.val = act (f ∘ a.subst) i → Equals q v (writeAt a z) x → End q v) :
    End q w := by
  refine h.casesAt (interpretAt q w.base) z.property w.num (site q w.base).stopped m ?_
  intro Y L u s i r j d p b e
  let v : Endpoint.Place := ⟨Y,L,s,j⟩
  let a : Go q w v := ⟨u,r,d⟩
  let y : Element v := ⟨_,use (h.input.size.wk r) ((VTree.names (letters w.base)).wk r)
    (h.body.pull r) p⟩
  exact k a p b y rfl e

theorem displayHere {i : Obj w.X} (h : Display q w I H f t) (j : TermAt w.base i I)
    (a : Accept w (Place.right H i)) (e : EqAt w.base (act f i) z.val tree) :
    In q w z t := by
  let g := interpretAt q w.base
  exact h.enter g z.property w.num j a (g.conform z.property (h.actual g j) w.num e.rev)

def allDigits : Obj X := abs (Encoding.code language (bright 0) Prod.snd)

theorem allDigitsAt (E : Base X) : TermAt E allDigits (line (K Counting.ℕᵢ) tree) :=
  let a := nat E
  funLam a (VTree.names (letters E)) (Encoding.codeAt (letters _) (brightAt _) a.var)

theorem allDigitsBeta (t : Num E i) :
    EqAt E (act allDigits i) (Encoding.code language (bright 0) i) tree :=
  let a := nat E
  Script.beta a ((VTree.names (letters E)).wk a.drop)
    (Encoding.codeAt (letters _) (brightAt _) a.var) t

end NamesModel

end IIR

end

section
/-! 在同一名字域中分别收进全部数和相对路径否定成立的数。两个集合共用同一个对象枚举函数。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

def veil (q : PR 2) : Place.Grid X :=
  fun _ n s => avoid q (K n) () s

theorem mask (q : PR 2) (E : Base X) :
    Place.Batch E (room q) 0 0 (K Counting.ℕᵢ) (veil q) :=
  ⟨nat E,fun _ n => Path.stable q n⟩

def omega (w : Endpoint.Place) : Element w :=
  ⟨_,Encoding.unionAt (letters w.base) (brightAt w.base) (allDigitsAt w.base)⟩
def test (q : PR 2) (w : Endpoint.Place) : Element w :=
  ⟨_,(localPresentation (site q w.base) (mask q w.base) (allDigitsAt w.base)).code⟩

theorem omegaShows (q : PR 2) (w : Endpoint.Place) :
    Display q w (K Counting.ℕᵢ) (Place.unrestricted 0) allDigits (omega w) :=
  (interpretAt q w.base).entire (alwaysOn (site q w.base)) (nat w.base) (allDigitsAt w.base)

theorem testShows (q : PR 2) (w : Endpoint.Place) :
    Display q w (K Counting.ℕᵢ) (veil q) allDigits (test q w) :=
  localPresentation (site q w.base) (mask q w.base) (allDigitsAt w.base)

theorem listCases {H : Place.Grid w.X} {t z : Element w}
    (s : Display q w (K Counting.ℕᵢ) H allDigits t) (m : In q w z t)
    (k : ∀ {v} (a : Go q w v) (n : Index v), Accept v (Place.right (H ∘ a.subst) n.val) →
      Equals q v (number n) (writeAt a z) → End q v) : End q w := by
  apply fromDisplay s m
  intro v a i p b y e h
  let n : Index v := ⟨i,p⟩
  have j : EqAt v.base y.val (number n).val tree := by
    rw [e]
    exact allDigitsBeta p
  exact k a n b (sym (trans h (fromEq j)))

theorem includes (q : PR 2) (n : Index w) : In q w (number n) (omega w) :=
  displayHere (omegaShows q w) n.property (Place.yesAt _ _ _) (allDigitsBeta n.property)

theorem standard (q : PR 2) (w : Endpoint.Place) :
    Endpoint.Natural (basis q) (digits q) (omega w) := by
  refine ⟨fun a n => includes q n,?_⟩
  intro v a x m k
  exact listCases (z := x) (omegaShows q v) m (fun b n _ h => k b n (substitute h))

theorem selection (q : PR 2) (w : Endpoint.Place) :
    Endpoint.Selection (basis q) (digits q) (Endpoint.chosen q) (test q w) := by
  constructor
  · intro v a n b
    exact displayHere (z := number n) (testShows q v) n.property b (allDigitsBeta n.property)
  · intro v a x m k
    exact listCases (z := x) (testShows q v) m (fun b n u h => k b n u (substitute h))

end NamesModel

end IIR

end

section
/-! 对实际名字作对象内成员归纳，直接排除自成员。这里连参照理论的集合归纳实例和矩阵回读也不需要。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open Place (Has Here)

def avoidsSelf (q : PR 2) : Place.Grid X :=
  fun _ t => Place.no (room q) (has q (K t) (K t)) ()

theorem avoids (s : TermAt E x tree) :
    Place.Fixed E (room q) 0 (Place.right (avoidsSelf q) x) :=
  let p := good (q := q) s s
  (site q E).negative p.typed p.move

theorem selfBatch (q : PR 2) (E : Base X) :
    Place.Batch E (room q) 1 0 tree (avoidsSelf q) :=
  ⟨VTree.names (letters E),fun _ h => avoids h⟩

theorem selfRel (q : PR 2) (E : Base X) :
    Respects E 0 0 language (room q) (words (room q)) (avoidsSelf q) := by
  intro Y L f w x y a s t i e p
  refine (site q L).dismiss (good (q := q) t t).typed i ?_
  intro Z G g u b j h z
  let r := (interpretAt q L).similarAt s t
  let k := r.move b (i.pull b) j h (e.pull b)
  let d := (interpretAt q G).replace (s.pull b) (s.pull b) (t.pull b) (t.pull b) j k k
  exact (site q G).refute (good (q := q) (E := G) (x := x ∘ g) (y := x ∘ g) (s.pull b) (s.pull b)).typed
    (i.pull b) (p.pull b) j h (d.mpr z)

theorem exclude (s : TermAt E x tree) (i : Num E n) :
    Has E (Place.no (room q) (has q x x)) n := by
  refine (interpretAt q E).setInduction (selfBatch q E) (selfRel q E) s i ?_
  intro Y L f w y a t j earlier
  refine (site q L).dismiss (good (q := q) t t).typed j ?_
  intro Z G g u b k r h
  exact (site q G).against (good (q := q) (E := G) (x := y ∘ g) (y := y ∘ g) (t.pull b) (t.pull b)).typed k
    (earlier b k r (t.pull b) h) h

theorem noSelf (t : Element w) (m : In q w t t) : End q w :=
  (site q w.base).against (good (q := q) t.property t.property).typed w.num
    (exclude (q := q) t.property w.num) m

theorem ordinals (q : PR 2) : Endpoint.Ordinals (basis q) (digits q) :=
  ⟨order q,fun y => noSelf (number y)⟩

end NamesModel

end IIR

end

section
/-! 在对象自然数上对目标端归纳给出严格比较的传递性。后继步由截断减法的切分支付。 -/
namespace IIR

namespace Script.Arithmetic.Range
open Write Counting Path
variable {X Y : Type} {E : Base X} {L : Base Y}
variable {a b c d x y z k n m : Obj X}

def implyEdge (x y z : Term) : Term := edge lessCode y z ⟶ edge lessCode x z
def consequence (x y z : Obj X) : Obj X := fun r => implyEdge (x r) (y r) (z r)

theorem consequenceAt (s : Num E x) (t : Num E y) (u : Num E z) :
    Form E (consequence x y z) 0 := funSpace (ltAt t u) (ltAt s u)

theorem atStart (s : Num E x) (t : Num E y) :
    Have E (consequence x y (K Counting.zero)) := by
  let a := ltAt t (start _)
  let b := ltAt s (start _)
  exact imply a b (smaller.bottom (t.pull a.drop) (b.wk a.drop) (given a.var))

theorem upStep (s : Num E x) (t : Num E y) (u : Num E z)
    (p : Lt E x y) (h : Have E (consequence x y z)) (r : Lt E y (succ z)) :
    Lt E x (succ z) := by
  apply later s u
  refine cut t u (ltAt s u) r ?_ ?_
  · exact fun f e => atRight (s.pull f) (t.pull f) (u.pull f) e (p.pull f)
  · exact fun f e => Have.use (h.pull f) ((ltAt t u).wk f) ((ltAt s u).wk f) e

theorem up (s : Num E x) (t : Num E y) (u : Num E z) (p : Lt E x y)
    (h : Have E (consequence x y z)) : Have E (consequence x y (succ z)) := by
  let a := ltAt t (increment u)
  exact imply a (ltAt s (increment u)) (upStep (s.pull a.drop) (t.pull a.drop)
    (u.pull a.drop) (p.pull a.drop) (h.pull a.drop) (given a.var))

theorem trans (s : Num E x) (t : Num E y) (u : Num E z) (p : Lt E x y)
    (r : Lt E y z) : Lt E x z := by
  let a := nat E
  let b := consequenceAt (s.pull a.drop) (t.pull a.drop) a.var
  let f := a.drop.comp b.drop
  let v := induct (D := consequence (x ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd) b (atStart s t)
    (up (s.pull f) (t.pull f) (a.var.pull b.drop) (p.pull f) (given b.var)) u
  exact Have.use v (ltAt t u) (ltAt s u) r

end Script.Arithmetic.Range

end IIR

end

section
/-! 数名成员可在后续位置局部表示为原语法内的较小自然数。空名没有可见成员。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

variable {r s t : Element w}

theorem emptyCase (h : In q w r (number (zero w))) : End q w := by
  let g := interpretAt q w.base
  let x : Element w := ⟨_,VTree.emptyAt (letters w.base)⟩
  have j : Equals q w (number (zero w)) x :=
    fromEq (Encoding.nilAt (letters w.base) (brightAt w.base) (Arithmetic.start _))
  exact (site q w.base).against (good (q := q) r.property x.property).typed w.num
    (g.emptyHasNone r.property (Arrow.refl _) w.num) (mapSet j h)

theorem insideCase (n : Index w) (h : In q w r (number (next n)))
    (k : ∀ {v} (a : Go q w v) (i : Index v), Less i (next (shift a n)) →
      Equals q v (writeAt a r) (number i) → End q v) : End q w := by
  let d : Display q w (K Counting.ℕᵢ) (Place.unrestricted 0) (tab n) (table n) :=
    (interpretAt q w.base).entire (alwaysOn (site q w.base)) (nat w.base)
      (Encoding.historyAt (letters w.base) (brightAt w.base) n.property)
  apply fromDisplay (z := r) d (mapSet (tableEq q n) h)
  intro v a i p _ y e t
  let b : Index v := ⟨i,p⟩
  let j := shift a n
  have f : y = item j b := Subtype.ext e
  rw [f] at t
  exact k a (diff b j) (itemLt j b) (trans t (itemEq q j b))

theorem cases (n : Index w) (h : In q w r (number n))
    (k : ∀ {v} (a : Go q w v) (i : Index v), Less i (shift a n) →
      Equals q v (writeAt a r) (number i) → End q v) : End q w := by
  refine Range.casesAt n.property (Arithmetic.member q w.num) ?_ ?_
  · intro Y L f j p
    let a := Go.wk q w j
    have e : Equals q _ (number (shift a n)) (number (zero _)) := numberEq p
    exact emptyCase (r := writeAt a r) (mapSet e (ship h a))
  · intro Y L f y j t e
    let v : Endpoint.Place := ⟨Y,L,w.term ∘ f,w.num.pull j⟩
    let a := Go.wk q w j
    let s : Index v := ⟨y,t⟩
    have l : Equals q v (number (shift a n)) (number (next s)) := numberEq e
    refine insideCase (r := writeAt a r) s (mapSet l (ship h a)) ?_
    intro u b i lt eq
    let c := link a b
    let p := (shift b (next s)).property
    let r' := (shift c n).property
    exact k c i (Range.atRight i.property p r'
      (Multiple.reversePath r' p (e.pull b.weakening)) lt) eq

end NamesModel

end IIR

end

section
/-! 把原语言的包含与外延等同读成所有未来位置上的成员传递。 -/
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

abbrev HoldsAt (q : PR 2) (w : Endpoint.Place) (e : Args names l w) (A : F l) :=
  Endpoint.Sat (basis q) w e A

def Sub (q : PR 2) (w : Endpoint.Place) (r s : Element w) :=
  ∀ {v} (a : Go q w v) (x : Element v), In q v x (writeAt a r) → In q v x (writeAt a s)

theorem subset : HoldsAt q w e (subeq d f) ↔ Sub q w (e d) (e f) := by
  constructor
  · intro h v a x p
    exact (lookup (d := basis q) (w := v) (cons x (moveAt a e)) 0 f.succ).mp
      (Diagram.read (d := basis q) (w := v) (ρ := moveAt a e) (x := d) (B := .mem 0 f.succ)
        (stronger (d := basis q) (w := w) (v := v) (ρ := e) (A := subeq d f) a h) x p)
  · intro h
    apply bounded (B := .mem 0 f.succ)
    intro v a x p
    exact (lookup (d := basis q) (w := v) (cons x (moveAt a e)) 0 f.succ).mpr (h a x p)

theorem mutualSub : Equals q w r s ↔ Sub q w r s ∧ Sub q w s r := by
  constructor
  · intro h
    exact ⟨fun a _ p => mapSet (equalLater a h) p,fun a _ p => mapSet (equalLater a (sym h)) p⟩
  · intro h
    apply ((interpretAt q w.base).extension r.property s.property w.num).mpr
    intro Y L g y x a u z t
    let v : Endpoint.Place := ⟨Y,L,y,u⟩
    let b : Go q w v := ⟨g,a,z⟩
    let p : Element v := ⟨x,t⟩
    exact ⟨h.1 b p,h.2 b p⟩

theorem equality : HoldsAt q w e (eqv d f) ↔ Equals q w (e d) (e f) :=
  (and_congr subset subset).trans mutualSub.symm

end NamesModel

end IIR

end

section
/-! 在具体名字域上引入受限量词和析取，消去时保留位置变化。 -/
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

theorem pass (a : Go q w v) (h : HoldsAt q w e A) : HoldsAt q v (moveAt a e) A :=
  (basis q).val A |>.push a h

theorem focus (h : ∀ {v} (a : Go q w v), (∀ {u} (b : Go q v u),
    HoldsAt q u (moveAt (link a b) e) A → End q u) → End q v) : HoldsAt q w e A :=
  ((basis q).val A).stable (fun a t => h a (fun b => t b))

theorem boundedAt {C : F (l+1)}
    (h : ∀ {v} (a : Go q w v) (x : Element v), In q v x (writeAt a (e d)) →
      HoldsAt q v (cons x (moveAt a e)) C) : HoldsAt q w e (ball d C) :=
  Diagram.bounded (d := basis q) (ρ := e) (w := w) (x := d) (B := C) h

theorem someAt {C : F (l+1)} (x : Element w) (p : In q w x (e d))
    (h : HoldsAt q w (cons x e) C) : HoldsAt q w e (bex d C) := by
  refine Truth.pack ((basis q).val (.and (.mem 0 d.succ) C)) (w := w) (ρ := e) x ⟨?_,h⟩
  let ρ : Args names (l+1) w := cons x e
  exact (lookup (n := l+1) (d := basis q) (w := w) ρ 0 d.succ).mpr p

theorem fromSome {C : F (l+1)} (m : HoldsAt q w e (bex d C))
    (h : ∀ {v} (a : Go q w v) (x : Element v), In q v x (writeAt a (e d)) →
      HoldsAt q v (cons x (moveAt a e)) C → End q v) : End q w := by
  apply m (here q w)
  intro v a x u b p
  rw [insert] at p
  exact h (link a b) (writeAt b x) ((lookup (d := basis q) (w := u)
    (cons (writeAt b x) (moveAt (link a b) e)) 0 d.succ).mp p.1) p.2

theorem first (p : HoldsAt q w e A) : HoldsAt q w e (.or A B) :=
  fun a h => h.1 (here q _) (pass a p)

theorem second (p : HoldsAt q w e B) : HoldsAt q w e (.or A B) :=
  fun a h => h.2 (here q _) (pass a p)

theorem useMem (h : In q w (e d) (e f)) : HoldsAt q w e (.mem d f) :=
  (lookup (d := basis q) (w := w) e d f).mpr h

theorem getMem (h : HoldsAt q w e (.mem d f)) : In q w (e d) (e f) :=
  (lookup (d := basis q) (w := w) e d f).mp h

end NamesModel

end IIR

end

section
/-! 数名与 ω 名的传递性由表的精确取值和对象内严格序的传递性给出。 -/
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

theorem lessSub (m n : Index w) (p : Less m n) : Sub q w (number m) (number n) := by
  intro v a x h
  apply enter
  intro u b k
  apply cases (shift (link a b) m) (ship h b)
  intro z c i l t
  let j := link (link a b) c
  exact k c (transport (sym t) (order q i (shift j n)
    (Range.trans i.property (shift j m).property (shift j n).property l (p.pull j.weakening))))

theorem belowOmega (n : Index w) : Sub q w (number n) (omega w) := by
  intro v a x h
  apply enter
  intro u b k
  apply cases (shift (link a b) n) (ship h b)
  intro z c i _ t
  exact k c (transport (sym t) (includes q i))

theorem naturalTran (n : Index w) (h : e d = number n) : HoldsAt q w e (tran d) := by
  apply boundedAt (C := subeq 0 d.succ)
  intro v a x p
  rw [h] at p
  apply subset.mpr
  intro u b y t
  apply enter
  intro z c k
  let j := link a (link b c)
  apply cases (shift j n) (ship p (link b c))
  intro V g i l m
  have f := mapSet m (ship t (link c g))
  rw [show (cons x (moveAt a e)) d.succ = writeAt a (e d) from rfl, h] at k
  exact k g (lessSub i (shift (link j g) n) l (here q V) _ f)

theorem omegaTran (h : e d = omega w) : HoldsAt q w e (tran d) := by
  apply boundedAt (C := subeq 0 d.succ)
  intro v a x p
  rw [h] at p
  apply subset.mpr
  intro u b y t
  apply enter
  intro z c k
  apply listCases (z := writeAt (link b c) x) (omegaShows q z) (ship p (link b c))
  intro V g i _ m
  have f := mapSet (sym m) (ship t (link c g))
  rw [show (cons x (moveAt a e)) d.succ = writeAt a (e d) from rfl, h] at k
  exact k g (belowOmega i (here q V) _ f)

end NamesModel

end IIR

end
