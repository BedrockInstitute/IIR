module

public import IIR.Programs.Operations

@[expose] public section

set_option autoImplicit false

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
open SetLogic (F cons ball bex subeq eqv tran)
open IIR.Beth.Diagram
open _root_.Annotated.Layered.Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}

section
/-! The concrete domain of names validates the natural number axiom of the original
language. Object terms supply the successor and the converse disjunction. -/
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

end

section
open SetLogic.PR.Arith (Unordered PairOf)

section
/-! Use a Boolean index to display two given names and prove membership of both
values. -/
def fork (x y : Obj X) : Obj X :=
  plainFamily 0 language lamp (hold Write.bool) (chooseName 0 language x y)

omit [Vacant.Syntax]
  [Vacant.Rules] in
theorem forkShows (q : PR 2) (p : TermAt E x tree) (r : TermAt E y tree) :
    Shows E 0 0 language (room q) (words 0 (room q)) (hold Write.bool)
      (Place.unrestricted 0) (chooseName 0 language x y) (fork x y) :=
  (interpretAt q E).entire (litAt q E) (bit E) ((interpretAt q E).choicesAt p r)

omit [Vacant.Syntax]
  [Vacant.Rules] in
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

end

section
/-! Eliminate an actual child of a pair in any open context. The proof cannot decide
in Lean whether an object Boolean is true. -/
def seesBit (q : PR 2) (z x y u i : Obj X) :=
  Place.atW (equal q z (call (hold Write.bool) tree (chooseName 0 language x y) i)) u

omit [Vacant.Syntax]
  [Vacant.Rules] in
theorem seesAt (q : PR 2) (p : TermAt E z tree) (a : TermAt E x tree) (b : TermAt E y tree)
    (u : Num E n) (h : TermAt E i (hold Write.bool)) :
    Form E (seesBit q z x y n i) 0 := by
  let s := interpretAt q E
  let d := use (bit E) s.namesTy (s.choicesAt a b) h
  exact (s.similarAt p d).typed (GeneralIIR.Tight.Section.Arrow.refl E) u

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

end

section
/-! The unordered pair satisfies both directions of the membership condition, with
disjunction eliminated at later positions. -/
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

end

section
/-! Simultaneous replacement by equal names preserves equality of unordered pairs. -/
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

end

section
/-! The forward construction of an ordered pair respects replacement of both arguments
at once. -/
variable {r' s' : Element w}

def ordered (r s : Element w) := two (two r r) (two r s)
theorem orderedChange (x : Equals q w r r') (y : Equals q w s s') :
    Equals q w (ordered r s) (ordered r' s') := pairChange (pairChange x x) (pairChange x y)

end

section
open SetLogic.PR.Arith (Tuple up₂)

section
/-! Constructing tuples in the forward direction requires only preservation of
equality of names. -/
abbrev ListAt (w : Endpoint.Place) (j : Nat) := Fin j → Element w

def nest : {j : Nat} → ListAt w j → Element w → Element w
  | 0, _, y => y
  | _+1, a, y => ordered (a 0) (nest (fun i => a i.succ) y)

variable {x y : ListAt w j}
theorem nestEqual (h : ∀ i, Equals q w (x i) (y i)) (p : Equals q w r s) :
    Equals q w (nest x r) (nest y s) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    rw [nest,nest]
    exact orderedChange (h 0) (ih fun i => h i.succ)

end

section
/-! Run the program at an open position, retaining the object terms. Each projection
of the packed tuple denotes the same name as its original argument. -/
abbrev Inputs (w : Endpoint.Place) (j : Nat) := Fin j → Index w

def send (a : Go q w v) (x : Inputs w j) : Inputs v j := fun i => shift a (x i)
def raw (x : Inputs w j) : Arithmetic.Vector w.X j := fun u i => (x i).val u
omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees]
  [WithComputation] in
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

end

end

end

end

section
/-! Transport the program result along an actual path in one argument using the
substitution lemma for level-zero primitive recursion. -/
variable {f : PR j} {x y : Inputs w j}

def put (x : Inputs w j) (i : Fin j) (r : Index w) : Inputs w j :=
  fun n => if n = i then r else x n

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
theorem changeArg (f : PR j) (x : Inputs w j) (i : Fin j) (a b : Index w)
    (p : IsEqual w.base a.val b.val) :
    IsEqual w.base (evaluate f (put x i a)).val (evaluate f (put x i b)).val := by
  have change (n : Index w) : editAt (raw x) i n.val = raw (put x i n) := by
    funext v k
    simp only [editAt,raw,put]
    split <;> rfl
  have h := Arithmetic.changeArg f i (allAt x) a.property b.property p
  rw [change,change] at h
  exact h

end

end Annotated.Layered.NamesModel
