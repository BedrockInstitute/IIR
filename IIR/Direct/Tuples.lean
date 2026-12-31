module

public import IIR.Direct.FiniteLists

@[expose] public section

set_option autoImplicit false

/-! Recover the entries of finite tuples and the full input graph. -/

/-! Reverse reading of Kuratowski pairs and tuples at an open position.
Adapted from the independent graph proof (Vectors and Graph). The forward
laws and the concrete finite fields are those of the graded interpretation. -/
namespace Annotated.Layered.NamesModel
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open Annotated.Layered.Script Annotated.Layered.Script.Arithmetic.Path
open Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Endpoint (Go End Index Args writeAt shift here link moveAt)
open SetLogic (PR F cons ball bex eqv)
open SetLogic.PR.Arith (Unordered PairOf Tuple up₂)

variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation] {w v u : Endpoint.Place} {q : PR 2}
  {l j : Nat} {e : Args names l w} {r s t r' s' : Element w}
  {d f b : Fin l} {A B : F l}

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

theorem shiftTwo (a : Go q w v) (x y : Element w) :
    writeAt a (two x y) = two (writeAt a x) (writeAt a y) := by
  apply Subtype.ext
  rfl

theorem shiftOrdered (a : Go q w v) (x y : Element w) :
    writeAt a (ordered x y) = ordered (writeAt a x) (writeAt a y) := by
  unfold ordered
  rw [shiftTwo,shiftTwo,shiftTwo]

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
  have m₀ := equalLater g n
  rw [shiftTwo] at m₀
  apply k g
  exact donePair (e := τ) (d := d) (f := f) (b := b) (writeAt g x) y m₀ s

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
  apply k (link c g)
  rw [shiftOrdered]
  exact s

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
end Annotated.Layered.NamesModel

/-! Inverting a graph row at arbitrary open number arguments. Forward
tuple formation uses the same constructor as the weaker subgraph test. -/
namespace Annotated.Layered.NamesModel
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open Annotated.Layered.Script Annotated.Layered.Script.Arithmetic.Path
open Annotated.Layered.Mahlo Annotated.Layered.Mahlo.VTree
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Endpoint (Go End Index Args writeAt shift here link moveAt)
open SetLogic (PR F cons ball bex eqv)
open SetLogic.PR.Arith (Unordered PairOf Tuple up₂)

variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation] {w v u : Endpoint.Place} {q : PR 2}
  {l j : Nat} {e : Args names l w} {r s t r' s' : Element w}
  {d f b : Fin l} {A B : F l}
variable {x y : Inputs w j}

omit [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation] in
theorem putLater (a : Go q w v) (i : Fin j) (r : Index w) :
    send a (put x i r) = put (send a x) i (shift a r) := by
  funext n
  simp only [send,put]
  split <;> rfl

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
    apply (Subgraph.paired q).assemble (w:=w) (e:=cons (nest (e ∘ xs) (e f)) e)
      (b:=f.succ) (c:=0)
    exact (Subgraph.pairNest (w:=w) q (e ∘ xs) (e f)).symm

def Along (q : PR 2) (x : Inputs w j) (xs : ListAt w j) :=
  ∀ i, Equals q w (xs i) (number (x i))

theorem readRecord (p : PR j) (x y : Inputs w j) {xs : ListAt w j}
    (h : Along q x xs) (t : Equals q w (nest xs r) (record p y)) :
    Equals q w r (number (evaluate p x)) := by
  obtain ⟨c,z⟩ := valuesEq (x := xs) (y := numbers y) (r := r) (s := number (evaluate p y)) t
  have e : Match q y x := fun i => trans (sym (c i)) (h i)
  exact trans z (compatible p e)

theorem numberMoves (a : Go q w v) (x : Index w) :
    writeAt a (number x) = number (shift a x) := Subgraph.passNum a x

omit [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] in
theorem evalMoves (a : Go q w v) (p : PR j) (x : Inputs w j) :
    shift a (evaluate p x) = evaluate p (send a x) := by
  apply Subtype.ext
  rfl

theorem moveAlong (a : Go q w v) (x : Inputs w j) {xs : ListAt w j} (h : Along q x xs) :
    Along q (send a x) (reindex a xs) := by
  intro i
  have t := equalLater a (h i)
  rw [numberMoves] at t
  exact t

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
  apply k b
  rw [numberMoves, evalMoves]
  exact readRecord (r := writeAt s r) p (send s x) y (moveAlong s x h) t

theorem computed (p : PR j) (xs : PR.Arith.Args j l) (x : Inputs w j)
    (h : Along q x (e ∘ xs)) (g : e d = graph p w) :
    HoldsAt q w e (PR.Arith.At d xs f) ↔ Equals q w (e f) (number (evaluate p x)) := by
  rw [atGraph,g]
  constructor
  · exact outputOf p x h
  · intro r
    let u := nestEqual (x := e ∘ xs) (y := numbers x) h r
    exact transport (sym u) (Subgraph.present q p x)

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
    · exact (m.forward b).more n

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

end Annotated.Layered.NamesModel
