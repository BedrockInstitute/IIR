module

public import IIR.Programs.Recursion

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
/-! Construct a graph row in the syntax. The inputs and final output use the same
representation of numbers by names. -/
def orderedTerm (a b : Obj X) := fork (fork a a) (fork a b)
def lineOf : {j : Nat} → Arithmetic.Vector X j → Obj X → Obj X
  | 0, _, y => y
  | _+1, x, y => orderedTerm (Encoding.code language lamp (fun u => x u 0))
    (lineOf (fun u i => x u i.succ) y)

def entry (p : PR j) (i : Obj X) : Obj X :=
  lineOf (row j i) (Encoding.code language lamp (programAt p (row j i)))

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

end

section
open SetLogic (F cons ball bex subeq eqv tran)
open IIR.Beth.Diagram
open _root_.Annotated.Layered.Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}
open SetLogic.PR.Arith (Unordered PairOf)
open SetLogic.PR.Arith (Tuple up₂)

section
/-! Typed argument tuples generate the full graph of the given program. Prove
stability under change of base, then exhibit each row. -/
omit [Book]
  [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [WithTrees]
  [WithComputation] in
theorem orderedMove (x y : Obj X) (g : Y → X) :
    orderedTerm x y ∘ g = orderedTerm (x ∘ g) (y ∘ g) := rfl

omit [Book]
  [Wide.Rules]
  [Vacant.Rules]
  [WithTrees]
  [WithComputation] in
theorem encMoves (x : Obj X) (g : Y → X) :
    Encoding.code language lamp x ∘ g = Encoding.code language lamp (x ∘ g) := rfl

omit [Book]
  [Wide.Rules]
  [Vacant.Rules]
  [WithTrees]
  [WithComputation] in
theorem lineMove (x : Arithmetic.Vector X j) (y : Obj X) (g : Y → X) :
    lineOf x y ∘ g = lineOf (x ∘ g) (y ∘ g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lineOf,lineOf,orderedMove,encMoves,ih]
    <;> rfl

omit [Book]
  [Wide.Rules]
  [Vacant.Rules]
  [WithTrees]
  [WithComputation] in
theorem entryMove (p : PR j) (i : Obj X) (g : Y → X) :
    entry p i ∘ g = entry p (i ∘ g) := lineMove _ _ g

def rows (p : PR j) : Obj X := funOf (K (domain j)) tree (entry p Prod.snd)

theorem rowsAt (p : PR j) (E : Base X) :
    TermAt E (rows p) (line (K (domain j)) tree) :=
  funLam (domainAt E j) (VTree.names (letters E)) (entryAt p (domainAt E j).var)

omit [Book]
  [Wide.Rules]
  [Vacant.Rules]
  [WithTrees]
  [WithComputation] in
theorem rowsMove (p : PR j) (g : Y → X) :
    rows p ∘ g = rows p := by
  funext u
  unfold rows funOf abs
  change fn (domain j) (tree (X := X) (g u)) (fun z => entry p (@Prod.snd X Term) (g u,z)) =
    fn (domain j) (tree (X := X) (g u)) (fun z => entry p (@Prod.snd Y Term) (u,z))
  apply congrArg (fn (domain j) (tree (X := X) (g u)))
  funext z
  exact congrFun (entryMove p (@Prod.snd X Term) (Prod.map g (@id Term))) (u,z)

theorem rowsBeta (p : PR j) (h : TermAt E i (K (domain j))) :
    EqAt E (call (K (domain j)) tree (rows p) i) (entry p i) tree := by
  let d := domainAt E j
  let b := Script.beta d ((VTree.names (letters E)).wk d.drop) (entryAt p d.var) h
  have e : fill (entry p (@Prod.snd X Term)) i = entry p i :=
    entryMove p Prod.snd (fun x => (x,i x))
  rw [← e]
  exact b

def graph (p : PR j) (w : Endpoint.Place) : Element w :=
  ⟨_,((interpretAt PR.null w.base).entire (litAt PR.null w.base)
    (domainAt w.base j) (rowsAt p w.base)).code⟩

theorem visible (q : PR 2) (p : PR j) (w : Endpoint.Place) :
    Display q w (K (domain j)) (Place.unrestricted 0) (rows p) (graph p w) :=
  (interpretAt q w.base).entire (litAt q w.base)
    (domainAt w.base j) (rowsAt p w.base)

end

section
/-! Every graph entry comes from typed arguments. Conversely, given the arguments we
can insert the corresponding row into that very graph name. -/
omit [Book]
  [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [WithTrees]
  [WithComputation] in
theorem plainMove (i : Nat) (x : Obj X) (f : Y → X) :
    plainFamily 0 language lamp (K (domain i)) x ∘ f =
      plainFamily 0 language lamp (K (domain i)) (x ∘ f) := rfl

theorem graphWords (w : Endpoint.Place) (p : PR j) :
    (graph p w).val = plainFamily 0 language lamp (K (domain j)) (rows p) := rfl

theorem graphMoves (a : Go q w v) (p : PR j) :
    writeAt a (graph p w) = graph p v := by
  apply Subtype.ext
  change (graph p w).val ∘ a.subst = (graph p v).val
  rw [graphWords,graphWords,plainMove,rowsMove]

theorem available (q : PR 2) (p : PR j) {i : Obj w.X}
    (h : TermAt w.base i (K (domain j))) :
    In q w (record p (fields h)) (graph p w) := by
  apply displayHere (visible q p w) h (Place.yesAt _ _ _)
  rw [fieldsVal]
  exact rowsBeta p h

theorem recover (p : PR j) (m : In q w t (graph p w))
    (k : ∀ {v} (a : Go q w v) (x : Inputs v j),
      Equals q v (writeAt a t) (record p x) → End q v) : End q w := by
  apply fromDisplay (visible q p w) m
  intro v a i z _ y e u
  change TermAt v.base i (K (domain j)) at z
  change y.val = call (K (domain j)) tree (rows p ∘ a.subst) i at e
  have h : EqAt v.base y.val (record p (fields z)).val tree := by
    rw [e,rowsMove,fieldsVal]
    exact rowsBeta p z
  exact k a (fields z) (trans u (fromEq h))

end

end

end Annotated.Layered.NamesModel

namespace Annotated.Layered.NamesModel.Subgraph
open Annotated.Write Annotated.Layered.Script Annotated.Layered.Script.Arithmetic.Path Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Script.Arithmetic hiding K
open SetLogic (PR F cons ball bex subeq eqv tran Ren)
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open Annotated.Layered.Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt moveAt)
open SetLogic.PR.Arith (count counts roots skip front block v₁ v₂ up₂ At Together Tuple Empty Next rest)
open GeneralIIR.Subgraph
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] [WithComputation] {q : PR 2} {w v u : Endpoint.Place} {l j k : Nat}
variable {e : Args names l w} {r s t : Element w} {d f m n : Fin l} {A B : F l}

section
/-! Use path congruence in the object language to insert arguments into the graph.
This requires neither inversion of graph membership nor injectivity of tuple encoding. -/
theorem onePath (p : PR j) (x : Inputs w j) (i : Fin j) (a b : Index w)
    (e : IsEqual w.base a.val b.val) :
    Equals q w (number (evaluate p (put x i a))) (number (evaluate p (put x i b))) :=
  numberEq (NamesModel.changeArg p x i a b e)

variable {x y : Inputs w j}

theorem vectorPath (f : PR j) (h : ∀ i, IsEqual w.base (x i).val (y i).val) :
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
      have c := onePath (q := q) f (mix n) k (x k) (y k) (h k)
      rw [old,fresh] at c
      exact trans (ih (Nat.le_of_succ_le l)) c
  have final : mix j = y := by
    funext i
    exact ite_eq_left i.isLt
  have p := climb j (Nat.le_refl _)
  rwa [final] at p

theorem present (q : PR 2) (p : PR j) (x : Inputs w j) :
    In q w (record p x) (graph p w) := by
  let h := packetAt (allAt x)
  have k : ∀ i, IsEqual w.base (fields h i).val (x i).val :=
    fun i => fromJudgment (rowAt h i) (x i).property (rowBeta (allAt x) i)
  have a : Equals q w (record p (fields h)) (record p x) :=
    nestEqual (x := numbers (fields h)) (y := numbers x) (packetMatch q x) (vectorPath p k)
  exact transport a (available q p h)

end

section
/-! Use just the two judgemental equations for primitive recursion and the split of
the actual first argument into zero and successor cases. -/
omit [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
theorem casesIn (q : PR 2) (n : Index w)
    (z : ∀ {v} (a : Go q w v), IsEqual v.base (shift a n).val (zero v).val → End q v)
    (s : ∀ {v} (a : Go q w v) (i : Index v),
      IsEqual v.base (shift a n).val (next i).val → End q v) : End q w := by
  refine Range.casesAt n.property (Arithmetic.member q w.num) ?_ ?_
  · intro Y L f r p
    exact z (Go.wk q w r) p
  · intro Y L f y r h p
    exact s (Go.wk q w r) ⟨y,h⟩ p

theorem topArg (p : PR (j+1)) (x : Inputs w (j+1)) (u : Index w)
    (ax : IsEqual w.base (x 0).val u.val) :
    Equals q w (number (evaluate p x))
      (number (evaluate p (cons u (fun i => x i.succ)))) := by
  have h := onePath (q := q) p x 0 (x 0) u ax
  have a : put x 0 (x 0) = x := by
    funext i
    cases i using Fin.cases <;> simp [put,Fin.succ_ne_zero]
  have b : put x 0 u = cons u (fun i => x i.succ) := by
    funext i
    cases i using Fin.cases <;> simp [put,cons,Fin.succ_ne_zero]
  rwa [a,b] at h

variable (z : PR j) (h : PR (j+2))

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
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

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees]
  [WithComputation] in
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

end

end Annotated.Layered.NamesModel.Subgraph

namespace GeneralIIR.Subgraph.Open
open SetLogic (PR F cons ball bex subeq eqv tran Ren)
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic.PR.Arith (count counts roots skip front block v₁ v₂ up₂ At Together Tuple Empty Next rest Table)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
  {l j k : Nat} {e : M.Env l w} {x y r s t : M.D w} {b c m n : Fin l} {A B : F l}

section
/-! At an abstract open position require only forward substitution in formulas. The
internal representation of the original name need not survive. -/
def Change (d : Diagram M) (x y : M.D w) : Prop :=
  ∀ {k} (e : M.Env k w) (P : F (k+1)), d.Holds (cons x e) P → d.Holds (cons y e) P

theorem same (d : Diagram M) (x : M.D w) : Change d x x := fun _ _ h => h

theorem focus (h : ∀ {v} (a : M.Map w v), (∀ {u} (g : M.Map v u),
    d.Holds (M.move (M.comp a g) e) A → M.stop u) → M.stop v) : d.Holds e A := by
  apply (d.val A).stable
  intro v a k
  exact h a (fun g t => k g (by rwa [← Frame.past]))

theorem put {C : F (l+1)} (x : M.D w) (p : d.Has x (e b))
    (h : d.Holds (cons x e) C) : d.Holds e (bex b C) := by
  refine Truth.pack (d.val (.and (.mem 0 b.succ) C)) (w := w) (ρ := e) x ⟨?_,h⟩
  exact (lookup (d := d) (cons x e) 0 b.succ).mpr p

theorem left (p : d.Holds e A) : d.Holds e (.or A B) :=
  fun a h => h.1 M.stay (by rw [Frame.still]; exact stronger a p)

theorem right (p : d.Holds e B) : d.Holds e (.or A B) :=
  fun a h => h.2 M.stay (by rw [Frame.still]; exact stronger a p)

theorem diagonal (h : e b = e c) : d.Holds e (eqv b c) := by
  constructor
  · apply bounded
    intro v a t p
    rw [h] at p
    exact (lookup (d := d) (cons t (M.move a e)) 0 c.succ).mpr p
  · apply bounded
    intro v a t p
    rw [← h] at p
    exact (lookup (d := d) (cons t (M.move a e)) 0 b.succ).mpr p

theorem changeBack {C : F (l+1)} (t : Change d x (e b))
    (h : d.Holds (cons x e) C) : d.Holds e (SetLogic.inst C b) :=
  (d.replace C b).mpr (t e C h)

end

section
/-! Tuples require only the forward construction of unordered pairs. No injectivity,
unpacking or transport of tuples between positions is needed. -/
open SetLogic.PR.Arith (Unordered PairOf)

structure Pairs (d : Diagram M) where
  two : ∀ {w}, M.D w → M.D w → M.D w
  forms : ∀ {w l} {e : M.Env l w} {a b p : Fin l},
    e p = two (e a) (e b) → d.Holds e (Unordered a b p)

namespace Pairs
variable (p : Pairs d)

theorem haveBoth (x y : M.D w) : d.Has x (p.two x y) ∧ d.Has y (p.two x y) := by
  let e : M.Env 3 w := cons x (cons y (fun _ => p.two x y))
  have h := p.forms (e := e) (a := 0) (b := 1) (p := 2) rfl
  exact ⟨(lookup (d := d) e 0 2).mp h.1,(lookup (d := d) e 1 2).mp h.2.1⟩

def pair (x y : M.D w) := p.two (p.two x x) (p.two x y)

theorem builds (h : e m = p.pair (e b) (e c)) : d.Holds e (PairOf b c m) := by
  let x := p.two (e b) (e b)
  let y := p.two (e b) (e c)
  have t := p.haveBoth x y
  apply put x
  · rw [h]
    exact t.1
  constructor
  · apply p.forms
    rfl
  · apply put y
    · change d.Has y (e m)
      rw [h]
      exact t.2
    constructor
    · apply p.forms
      rfl
    · apply p.forms
      exact h

def pack : {j : Nat} → (Fin j → M.D w) → M.D w → M.D w
  | 0, _, y => y
  | _+1, x, y => p.pair (x 0) (pack (fun i => x i.succ) y)

theorem assemble (xs : PR.Arith.Args j l) (h : e c = p.pack (e ∘ xs) (e b)) :
    d.Holds e (Tuple xs b c) := by
  induction j generalizing l with
  | zero =>
    rw [Tuple]
    exact diagonal h
  | succ j ih =>
    let x := e (xs 0)
    let y := p.pack (fun i => e (xs i.succ)) (e b)
    let t := p.two x y
    rw [Tuple]
    apply put t
    · rw [h,pack]
      exact (p.haveBoth (p.two x x) t).2
    apply put y
    · exact (p.haveBoth x y).2
    constructor
    · apply p.builds
      exact h
    · apply ih
      rfl

theorem renamedTuple (g : Ren l k) (xs : PR.Arith.Args j l) (b c : Fin l) :
    SetLogic.ren g (Tuple xs b c) = Tuple (g ∘ xs) (g b) (g c) := by
  induction j generalizing l k with
  | zero => rfl
  | succ j ih =>
    rw [Tuple,Tuple]
    refine congrArg (bex (g c)) (congrArg (bex 0) (congrArg
      (F.and (PairOf (up₂ (g (xs 0))) 0 (up₂ (g c)))) ?_))
    exact ih (SetLogic.up (SetLogic.up g)) (fun i => up₂ (xs i.succ)) (up₂ b) 0

theorem renamedAt (g : Ren l k) (xs : PR.Arith.Args j l) (b c : Fin l) :
    SetLogic.ren g (At c xs b) = At (g c) (g ∘ xs) (g b) := by
  unfold At
  exact congrArg (bex (g c)) (renamedTuple (SetLogic.up g) (fun i => (xs i).succ) b.succ 0)

theorem assert (xs : PR.Arith.Args j l) (t : M.D w)
    (h : d.Has (p.pack (e ∘ xs) t) (e m)) (g : Change d t (e b)) :
    d.Holds e (At m xs b) := by
  let P := At m.succ (fun i => (xs i).succ) 0
  have r : d.Holds (cons t e) P := by
    unfold P At
    apply put (e := cons t e) (b := m.succ) _ h
    apply p.assemble
    rfl
  have y : d.Holds (cons (e b) e) P := g e P r
  have e₀ : e ∘ cons b id = cons (e b) e := by
    funext i
    cases i using Fin.cases <;> rfl
  have s : d.Holds e (SetLogic.ren (cons b id) P) := by
    unfold Diagram.Holds
    rw [Diagram.renamed]
    change (d.val P).atW (e ∘ cons b id)
    rwa [e₀]
  unfold P at s
  rw [renamedAt] at s
  exact @s
end Pairs

end

end GeneralIIR.Subgraph.Open
