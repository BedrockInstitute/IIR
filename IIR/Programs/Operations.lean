module

public import IIR.Programs.Pairing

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
/-! Turn an object proof of strict inequality between arbitrary numerals into
membership between their names. Relative stability handles open terms without a normal
form axiom for numeral names. -/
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

end

section
/-! The displayed branches are indexed by object terms. Elimination admits fresh
arguments in later worlds and yields stopping at the current point. -/
variable {I f : Obj w.X} {H : Place.Grid w.X} {t z : Element w}

abbrev Display (q : PR 2) (w : Endpoint.Place) (I : Obj w.X)
    (H : Place.Grid w.X) (f : Obj w.X) (t : Element w) :=
  Shows w.base 0 0 language (room q) (words 0 (room q)) I H f t.val

theorem fromDisplay (h : Display q w I H f t) (m : In q w z t)
    (k : ∀ {v} (a : Go q w v) {i : Obj v.X}, TermAt v.base i (I ∘ a.subst) →
      Accept v (Place.right (H ∘ a.subst) i) →
      ∀ x : Element v, x.val = call (I ∘ a.subst) tree (f ∘ a.subst) i → Equals q v (writeAt a z) x → End q v) :
    End q w := by
  refine h.casesAt (interpretAt q w.base) z.property w.num (site q w.base).stopped m ?_
  intro Y L u s i r j d p b e
  let v : Endpoint.Place := ⟨Y,L,s,j⟩
  let a : Go q w v := ⟨u,r,d⟩
  let y : Element v := ⟨_,use (h.input.size.wk r) ((VTree.names (letters w.base)).wk r)
    (h.body.pull r) p⟩
  exact k a p b y rfl e

theorem displayHere {i : Obj w.X} (h : Display q w I H f t) (j : TermAt w.base i I)
    (a : Accept w (Place.right H i)) (e : EqAt w.base (call I tree f i) z.val tree) :
    In q w z t := by
  let g := interpretAt q w.base
  exact h.enter g z.property w.num j a (g.conform z.property (h.actual g j) w.num e.rev)

def allDigits : Obj X := funOf (K Counting.ℕᵢ) tree (Encoding.code language lamp Prod.snd)

theorem allDigitsAt (E : Base X) : TermAt E allDigits (line (K Counting.ℕᵢ) tree) :=
  let a := nat E
  funLam a (VTree.names (letters E)) (Encoding.codeAt (letters _) (brightAt _) a.var)

theorem allDigitsBeta (t : Num E i) :
    EqAt E (call (K Counting.ℕᵢ) tree allDigits i) (Encoding.code language lamp i) tree :=
  let a := nat E
  Script.beta a ((VTree.names (letters E)).wk a.drop)
    (Encoding.codeAt (letters _) (brightAt _) a.var) t

end

section
/-! Form two sets of names from a single object enumeration, one for all numbers and
one for the numbers satisfying the relative negation of the path predicate. -/
def veil (q : PR 2) : Place.Grid X :=
  fun _ n s => avoid q (K n) () s

omit [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees] in
theorem mask (q : PR 2) (E : Base X) :
    Place.Batch E (room q) 0 0 (K Counting.ℕᵢ) (veil q) :=
  ⟨nat E,fun _ n => Path.stable q n⟩

def omega (w : Endpoint.Place) : Element w :=
  ⟨_,Encoding.unionAt (letters w.base) (brightAt w.base) (allDigitsAt w.base)⟩
def test (q : PR 2) (w : Endpoint.Place) : Element w :=
  ⟨_,(localPresentation (site q w.base) (mask q w.base) (allDigitsAt w.base)).code⟩

theorem omegaShows (q : PR 2) (w : Endpoint.Place) :
    Display q w (K Counting.ℕᵢ) (Place.unrestricted 0) allDigits (omega w) :=
  (interpretAt q w.base).entire (litAt q w.base) (nat w.base) (allDigitsAt w.base)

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

end

section
/-! Membership induction on the name in the object theory excludes self-membership
directly. This needs neither set induction in the reference theory nor an
interpretation of the matrix. -/
open Place (Has Here)

def avoidsSelf (q : PR 2) : Place.Grid X :=
  fun _ t => Place.no (room q) (has q (K t) (K t)) ()

omit [Vacant.Syntax]
  [Vacant.Rules] in
theorem avoids (s : TermAt E x tree) :
    Place.Fixed E (room q) 0 (Place.right (avoidsSelf q) x) :=
  let p := good (q := q) s s
  (site q E).negative p.typed p.move

omit [Vacant.Syntax]
  [Vacant.Rules] in
theorem selfBatch (q : PR 2) (E : Base X) :
    Place.Batch E (room q) 1 0 tree (avoidsSelf q) :=
  ⟨VTree.names (letters E),fun _ h => avoids h⟩

omit [Vacant.Syntax]
  [Vacant.Rules] in
theorem selfRel (q : PR 2) (E : Base X) :
    Respects E 0 0 language (room q) (words 0 (room q)) (avoidsSelf q) := by
  intro Y L f w x y a s t i e p
  refine (site q L).dismiss (good (q := q) t t).typed i ?_
  intro Z G g u b j h z
  let r := (interpretAt q L).similarAt s t
  let k := r.move b (i.pull b) j h (e.pull b)
  let d := (interpretAt q G).replace (s.pull b) (s.pull b) (t.pull b) (t.pull b) j k k
  exact (site q G).refute (good (q := q) (E := G) (x := x ∘ g) (y := x ∘ g) (s.pull b) (s.pull b)).typed
    (i.pull b) (p.pull b) j h (d.mpr z)

omit [Vacant.Syntax]
  [Vacant.Rules] in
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

end

section
/-! At later positions each member of a numeral name can locally be represented by a
smaller number in the original syntax. The empty name has no visible member. -/
variable {r s t : Element w}

theorem emptyCase (h : In q w r (number (zero w))) : End q w := by
  let g := interpretAt q w.base
  let x : Element w := ⟨_,Vacant.nilAt (letters w.base)⟩
  have j : Equals q w (number (zero w)) x :=
    fromEq (Encoding.nilAt (letters w.base) (brightAt w.base) (Arithmetic.start _))
  exact (site q w.base).against (good (q := q) r.property x.property).typed w.num
    (Vacant.nilNone g r.property (GeneralIIR.Tight.Section.Arrow.refl _) w.num) (mapSet j h)

theorem insideCase (n : Index w) (h : In q w r (number (next n)))
    (k : ∀ {v} (a : Go q w v) (i : Index v), Less i (next (shift a n)) →
      Equals q v (writeAt a r) (number i) → End q v) : End q w := by
  let d : Display q w (K Counting.ℕᵢ) (Place.unrestricted 0) (tab n) (table n) :=
    (interpretAt q w.base).entire (litAt q w.base) (nat w.base)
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

end

section
open SetLogic (F cons ball bex subeq eqv tran)
open IIR.Beth.Diagram
open _root_.Annotated.Layered.Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}

section
/-! Interpret inclusion and extensional equality in the original language by transfer
of membership at all future positions. -/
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

end

section
/-! Introduce bounded quantifiers and disjunction in the concrete domain of names.
Their elimination tracks changes of position. -/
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

end

section
/-! Transitivity of numeral names and of the name for ω follows from the exact table
entries and transitivity of the strict order in the object theory. -/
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

end

section
open SetLogic.PR.Arith (Empty Next Ordinal NatSet v₁)

section
/-! The empty name and successor numeral names satisfy the formulas for the empty set
and successor used in the graph encoding. -/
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

end

section
/-! Cover the members of ω by actual object terms. Comparisons between numeral names
work in every future context without deciding open terms. -/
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

end

end

end

end Annotated.Layered.NamesModel
