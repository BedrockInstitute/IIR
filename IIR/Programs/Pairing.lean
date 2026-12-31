module

public import IIR.Programs.Interpretation

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Script.Arithmetic.Range
open Write Counting Path

section
/-! An open diagonal induction. The second variable may be chosen anew at each step. -/
variable [Book] [WithElim] {X Y : Type} {E : Base X} {L : Base Y}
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
omit [WithElim] in
theorem Diagonal.row (i : Num E a) : Form E (atRow P a) 0 :=
  makePi (nat E) (s.valid (i.pull (nat E).drop) (nat E).var)

omit [WithElim] in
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

end

section
variable [Book] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y}
variable {a b c d x y z k n m : Obj X}

section
/-! Products and order witnesses for the same truncated subtraction program. -/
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

end

section
/-! Every point strictly below a successor occurs at a concrete slot. -/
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

end

section
/-! Object transport and inclusion of the slots when a range is enlarged. -/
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

end

section
/-! An internal split between the last point and all earlier entries. -/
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

end

section
/-! Transitivity of the object order on arbitrary open numerals. -/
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

end

end

end Annotated.Layered.Script.Arithmetic.Range

namespace Annotated.Layered.NamesModel
open _root_.Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Write _root_.Annotated.Layered.Script _root_.Annotated.Layered.Script.Arithmetic.Path _root_.Annotated.Layered.Mahlo _root_.Annotated.Layered.Mahlo.VTree
open _root_.Annotated.Layered.Script.Arithmetic hiding K
open SetLogic (PR)
open IIR.Beth IIR.Beth.Frame
open _root_.Annotated.Layered.Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

section
/-! The base consists of W-names in annotated IIR with guards given by families of
small types over positions. The stable object relation interprets membership directly. -/
def language : Obj X := Mahlo.family 0 (K Counting.ℕᵢ)
def tree : Obj X := Name 0 language
def lamp : Obj X := simple (K Counting.ℕᵢ) 0 (hold (unit 0))

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
theorem letters (E : Base X) : Form E language 1 :=
  funSpace (nat E) (univ E 0)
omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
theorem brightAt (E : Base X) : TermAt E lamp language :=
  constant (nat E) (one E 0)

omit [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
theorem interpretAt (q : PR 2) (E : Base X) :
    Sense E 0 0 language (room q) (words 0 (room q)) := localWords (site q E)

def names : Endpoint.Names where
  admits E t := TermAt E t tree
  defaultName E := ⟨_,Vacant.nilAt (letters E)⟩
  change r h := h.pull r

abbrev Element (w : Endpoint.Place) := names.At w

def equal (q : PR 2) (x y : Obj X) := similar 0 0 language (room q) (words 0 (room q)) x y
def has (q : PR 2) (x y : Obj X) := VTree.member 0 0 language (room q) (words 0 (room q)) x y

omit [Vacant.Syntax]
  [Vacant.Rules] in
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

end

section
/-! At this base, internal equality gives a matching of subtrees in both directions.
Such a matching preserves every formula of the original language. -/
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

end

section
/-! Every object number below a successor occurs on a visible branch, and each branch
yields a smaller number. -/
abbrev zero (w : Endpoint.Place) : Index w := ⟨_,Arithmetic.start w.base⟩
def next (n : Index w) : Index w := ⟨_,increment n.property⟩
def diff (k n : Index w) : Index w := ⟨_,Arithmetic.diff k.property n.property⟩
abbrev Less (m n : Index w) := Range.Lt w.base m.val n.val

def tab (n : Index w) : Obj w.X := Encoding.history language lamp n.val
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
  let p : Encoding.Panel w.X := ⟨language,lamp,room q,words 0 (room q),w.term⟩
  let a : Encoding.Licensed w.base p := ⟨interpretAt q w.base,brightAt w.base,w.num⟩
  a.actual n.property k.property

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
theorem itemLt (n k : Index w) : Less (diff k n) (next n) :=
  Range.bound k.property n.property

omit [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
theorem litAt (q : PR 2) (E : Base X) :
    Lit E language (room q) (words 0 (room q)) lamp :=
  by
    have e : bright 0 (room q) = lamp (X := X) := by unfold bright lamp; rfl
    rw [← e]
    exact alwaysOn (site q E)

theorem inPoint (q : PR 2) (w : Endpoint.Place) (x y : Element w) :
    In q w x y ↔ Accept w (has q x.val y.val) := Iff.rfl

theorem occurrence (q : PR 2) (n k : Index w) :
    In q w (item n k) (table n) :=
  by
    refine (inPoint q w _ _).mpr ?_
    change Accept w (has q (Encoding.read language lamp n.val k.val)
      (Encoding.unionOf language lamp (tab n)))
    exact (interpretAt q w.base).atAll (litAt q w.base) (nat w.base)
      (Encoding.historyAt (letters w.base) (brightAt w.base) n.property) w.num k.property

theorem inside (q : PR 2) (m n : Index w) (h : Less m (next n)) :
    In q w (number m) (number (next n)) := by
  obtain ⟨k,s,p⟩ := Range.locate m.property n.property h
  let j : Index w := ⟨k,s⟩
  have a : Equals q w (number m) (number (diff j n)) := numberEq p
  exact mapSet (sym (tableEq q n)) (transport (trans (itemEq q n j) (sym a)) (occurrence q n j))

end

end Annotated.Layered.NamesModel
