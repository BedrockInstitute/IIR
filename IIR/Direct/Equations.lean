module

public import IIR.Direct.Tuples

@[expose] public section

set_option autoImplicit false

/-! Primitive recursive equations in the domain of names. -/

/-! Recover the empty numeral and the successor, then verify the
primitive equations and the simultaneous intermediate results. -/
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
open Annotated.Layered.Script.Arithmetic hiding K
open SetLogic (subeq tran)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄ At Empty Next)
variable {xs : PR.Arith.Args j l} {x : Inputs w j} {m n c : Fin l}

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
      rw [forward a rfl]
      exact memStop (negative (e := moveAt a e) (d := d) (q := q)
        (pass (e := e) (A := Empty d) a h) x m)
    · intro v a x m
      rw [forward a rfl] at m
      exact memStop (emptyCase (r := x) (q := q) (w := v) m)
  · intro h
    apply boundedAt (C := .nmem 0 d.succ)
    intro v a x m u c _
    have t := equalLater a h
    rw [forward a rfl] at t
    exact Endpoint.later c (emptyCase (r := x) (mapSet t m))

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

open SetLogic.PR.Arith (NullLaw VarLaw NextLaw)

omit [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] in
section
theorem evalZero (x : Inputs w j) : evaluate .null x = zero w := rfl
theorem evalVar (x : Inputs w j) (i : Fin j) : evaluate (.var i) x = x i := rfl
theorem evalNext (x : Inputs w 1) : evaluate .next x = next (x 0) := rfl

end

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

open SetLogic.PR.Arith (CompBody CompLaw Together)
variable {k : Nat} {ys hs : PR.Arith.Args k l} {gs : Fin k → PR j}

def results (gs : Fin k → PR j) (x : Inputs w j) : Inputs w k :=
  fun i => evaluate (gs i) x

def FamilyAt (e : Args names l w) (hs : PR.Arith.Args k l) (gs : Fin k → PR j) :=
  ∀ i, e (hs i) = graph (gs i) w

theorem FamilyAt.later (h : FamilyAt e hs gs) (a : Go q w v) :
    FamilyAt (moveAt a e) hs gs := fun i => nextGraph (gs i) a (h i)

omit [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] in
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
    Along q (send a x) (reindex a y) := moveAlong a x h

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

end Annotated.Layered.NamesModel

/-! The primitive recursion law with both old outputs and newly named
successors. The two computation equations already hold in Subgraph. -/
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
open Annotated.Layered.Script.Arithmetic hiding K
open SetLogic (subeq tran)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄ At Empty Next)
variable {xs : PR.Arith.Args j l} {x : Inputs w j} {m n c : Fin l}
open SetLogic.PR.Arith (v₂ v₃ RecLaw)
open Subgraph (evalBase evalStep)
variable (z : PR j) (h : PR (j+2))
variable {i : Index w} {o : Fin l}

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

omit [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] [WithComputation] in
theorem carryCons (a : Go q w v) (i : Index w) (x : Inputs w j) :
    send a (cons i x) = cons (shift a i) (send a x) := by
  funext n
  cases n using Fin.cases <;> rfl

theorem carryRec (a : Go q w v) (i : Index w) (x : Inputs w j) :
    writeAt a (number (evaluate (.prec z h) (cons i x))) =
      number (evaluate (.prec z h) (cons (shift a i) (send a x))) := by
  rw [numberMoves,evalMoves,carryCons]

theorem carrySucc (a : Go q w v) (i : Index w) :
    writeAt a (number (next i)) = number (next (shift a i)) := numberMoves a (next i)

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

end Annotated.Layered.NamesModel
