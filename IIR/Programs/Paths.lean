module

public import IIR.Programs.Accessibility

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Script.Arithmetic
open Write Counting

section
/-! The actual accessibility rule for every shrinking program. -/
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def predicateAt (q : SetLogic.PR 2) : Family X := Reached q Prod.snd

theorem accessibleProgress (E : Base X) (q : SetLogic.PR 2) :
    Have E (progressive q (predicateAt q)) := by
  apply byStep q (familyOfProofs E q)
  intro Y F m n e t v
  obtain ⟨x,p⟩ := v
  exact given (attachTerm q t p)

theorem Shrinks.reaches {q : SetLogic.PR 2} (h : Shrinks q) (i : Num E n) :
    Have E (Reached q n) := by
  let d := familyOfProofs E q
  let p := accessibleProgress E q
  let z := closeAt d p (start E) (nothing h d)
  let u := offsetStep (D := predicateAt q) h d p
  let a := (nat E).var.pull d.drop
  have acc : Have d.bind (Reached q (Prod.snd ∘ Prod.fst)) := given d.var
  let w := Transfinite.onProof (q:=q) (n:=Prod.snd ∘ Prod.fst)
    (reindex (offsetType d) ((nat E).drop.comp d.drop)) (u.pull ((nat E).drop.comp d.drop)) a acc
  exact induct d z w i

theorem Shrinks.proves {q : SetLogic.PR 2} (h : Shrinks q) : Have single (K (allPoints q)) :=
  abstractArg (nat single) (familyOfProofs single q) (h.reaches (nat single).var)

end

section
/-! A closed derivation of object accessibility for the actual strict order on naturals. -/
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

theorem smaller : Shrinks lessCode := by
  constructor
  · intro X E A y t k v
    let z := start E
    let w := along (positiveAt (nat E).var) (diff t z) z (annihilate t) v
    let e := pathTypeEq (test z) (increment z) z z (baseCheck E) z.same
    exact distinguish k z (w.convert e)
  · intro X E y x s t v
    exact along (positiveAt (nat E).var) (diff (increment s) (increment t)) (diff s t)
      (shift s t) v

theorem naturalOrder : Have single (K (allPoints lessCode)) := smaller.proves

omit [Book] [WithComputation] in
theorem predMeaning (x : Nat) : SetLogic.PR.eval predecessorCode (fun _ => x) = x.pred := by
  cases x <;> rfl

omit [Book] [WithComputation] in
theorem minusMeaning (y x : Nat) : SetLogic.PR.eval minusCode (SetLogic.PR.args y x) = x - y := by
  induction y with
  | zero => rfl
  | succ y h =>
    change SetLogic.PR.eval predecessorCode (fun _ => SetLogic.PR.eval minusCode (SetLogic.PR.args y x)) = _
    rw [predMeaning,h,Nat.pred_eq_sub_one,Nat.sub_sub]

omit [Book] [WithComputation] in
theorem meansLess (y x : Nat) : SetLogic.PR.holds lessCode y x ↔ y < x := by
  change SetLogic.PR.eval testCode (fun _ => SetLogic.PR.eval minusCode (SetLogic.PR.args y x)) = 0 ↔ _
  simp only [minusMeaning]
  generalize h : x - y = d
  cases d with
  | zero =>
    change 1 = 0 ↔ _
    exact ⟨fun e => (Nat.succ_ne_zero 0 e).elim,fun p => (Nat.not_le_of_lt p (Nat.sub_eq_zero_iff_le.mp h)).elim⟩
  | succ n =>
    change 0 = 0 ↔ _
    exact ⟨fun _ => Nat.lt_of_not_le fun t => by
      have v := Nat.sub_eq_zero_iff_le.mpr t
      exact Nat.succ_ne_zero n (h.symm.trans v),fun _ => rfl⟩

omit [Book] [WithComputation] in
theorem strict : SetLogic.Line.Strict (SetLogic.PR.holds lessCode) :=
  ⟨fun x v => Nat.lt_irrefl x ((meansLess x x).mp v),
   fun {_ _ _} p q => (meansLess _ _).mpr (Nat.lt_trans ((meansLess _ _).mp p) ((meansLess _ _).mp q)),
   fun {_ _} e => (Nat.lt_or_gt_of_ne e).imp (meansLess _ _).mpr (meansLess _ _).mpr⟩

omit [Book] [WithComputation] in
theorem strictTwo : Stratification.FiniteBounds.joint 2 0 lessCode := by
  apply Annotated.Layered.result (k := 0)
  letI := ledger 0 0
  exact naturalOrder

end

end Annotated.Layered.Script.Arithmetic

namespace Annotated.Layered.Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)

section
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

section
/-! Access to a node grants access to every predecessor in the very same context. -/
def node (q : PR 2) : Family X := Reached q Prod.snd
def children (q : PR 2) : Family X := Prior q Prod.snd

theorem nodeType (q : PR 2) (E : Base X) : Over E (node q) 0 :=
  member q (nat E).var
theorem kidsType (q : PR 2) (E : Base X) : Over E (children q) 0 :=
  initialType q (nodeType q _) (nat E).var

theorem assemble (r : Num E x) (u₀ : Have E (Prior q x)) : Have E (Reached q x) := by
  obtain ⟨_,w⟩ := u₀
  exact given (attachTerm q r w)

theorem grow (q : PR 2) (E : Base X) : Have E (progressive q (children q)) := by
  apply byStep q (kidsType q E)
  intro Y F m n r i h₀
  apply Transfinite.enough (nodeType q _) q i
  intro Z G a y d s j e
  exact assemble j (examine (kidsType q G) (i.pull s) (h₀.pull s) j (given e))

theorem descend (i : Num E x) (j : Num E y) (r : Have E (holds q y x))
    (w : Have E (Reached q x)) : Have E (Reached q y) := by
  let s := Transfinite.onProof (kidsType q E) (grow q E) i w
  exact examine (nodeType q E) i s j r

theorem complete (h₀ : Have (nat single).bind (Reached q Prod.snd)) : Have single (K (allPoints q)) := by
  obtain ⟨_,k₀⟩ := h₀
  exact ⟨_,lambda (nat single) (nodeType q single) k₀⟩

end

section
/-! Explicit labels for the sum of predecessor witnesses and pair of proofs. -/
def someIndex (D : Family X) : Obj X :=
  fun x => (sum 0 0 (K ℕᵢ) (pred 0 D) x).ty

omit [WithElim] in
theorem someType (p : Over E D 0) : Form E (someIndex D) 0 :=
  sumForm (nat E) (chooseType (nat E) p)

omit [WithElim] in
theorem giveSome (p : Over E D 0) (i : Num E n) (v : Have E (fill D n)) :
    Have E (someIndex D) := by
  obtain ⟨_,h⟩ := v
  exact given (pack (nat E) (chooseType (nat E) p) i (h.conv (letType (nat E) p i).rev))

omit [WithElim] in
theorem getSome (p : Over E D 0) (v : Have E (someIndex D)) :
    ∃ n, Num E n ∧ Have E (fill D n) := by
  obtain ⟨_,h⟩ := v
  let j := chooseType (nat E) p
  let t := proj₁ (nat E) j h
  exact ⟨_,t,given ((proj₂ (nat E) j h).conv (letType (nat E) p t))⟩

def andAt (a b : Obj X) : Obj X := fun x => (times 0 0 (a x) (b x)).ty

omit [WithElim] in
theorem giveBoth (s : Form E a 0) (r : Form E b 0) (h : Have E a) (k : Have E b) :
    Have E (andAt a b) := by
  obtain ⟨_,v⟩ := h
  obtain ⟨_,u⟩ := k
  exact given (pairOf s r v u)

omit [WithElim] in
theorem getBoth (s : Form E a 0) (r : Form E b 0) (v : Have E (andAt a b)) :
    Have E a ∧ Have E b := by
  obtain ⟨_,p⟩ := v
  let t := project s r p
  exact ⟨given t,given ((proj₂ s (constant s r) p).conv (constBeta s t r))⟩

theorem splitAt (d : Over E D 0) (base : Have E (fill D (K Counting.zero)))
    (step : ∀ {Y : Type} {F : Base Y} {m : Y → X} {v : Obj Y}, Arrow F E m → Num F v →
       Have F (fill (rebase D m) v) → Have F (fill (rebase D m) (succ v)))
    (t : Num E n) : Have E (fill D n) :=
  induct d base (step ((nat E).drop.comp d.drop) ((nat E).var.pull d.drop) (given d.var)) t

end

end

section
variable [Book] [Wide.Syntax] [Wide.Rules] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

section
/-! Primitive recursion in the actual object calculus on the length of a path. -/
abbrev Class (E : Base X) (p : Obj X) := TermAt E p (K (ℕᵢ ⟶ U 0))
def pathSort : Family X := K (ℕᵢ ⟶ U 0)
def endpoint (y : Obj X) : Obj X := pred 0 (equalN Prod.snd (y ∘ Prod.fst))
def linkAt (q : PR 2) (x f : Obj X) : Family X :=
  andAt (holds q Prod.snd (x ∘ Prod.fst)) (call (K ℕᵢ) (K (U 0)) (f ∘ Prod.fst) Prod.snd)
def more (q : PR 2) (f : Obj X) : Obj X :=
  pred 0 (someIndex (linkAt q Prod.snd (f ∘ Prod.fst)))
def forward (q : PR 2) : Success X := fun _ _ p => more q (K p) ()
def rows (q : PR 2) (y k : Obj X) : Obj X :=
  Wide.entry (K (ℕᵢ ⟶ U 0)) (endpoint y) (forward q) k
def stepN (q : PR 2) (x y k : Obj X) : Obj X :=
  call (K ℕᵢ) (K (U 0)) (rows q y k) x

omit [Wide.Syntax]
  [Wide.Rules] in
theorem rowType (E : Base X) : Form E (K (ℕᵢ ⟶ U 0)) 1 :=
  funSpace (nat E) (univ E 0)
omit [Wide.Syntax]
  [Wide.Rules] in
theorem endpointType (j : Num E y) : Class E (endpoint y) :=
  chooseType (nat E) (idForm (nat _) (nat E).var (j.pull (nat E).drop))
omit [Wide.Syntax]
  [Wide.Rules] in
theorem fieldType (q : PR 2) (i : Num E x) (v : Class E f) : Over E (linkAt q x f) 0 :=
  timesForm (relates q (nat E).var (i.pull (nat E).drop))
    (mapType (nat _) (v.pull (nat E).drop) (nat E).var)
omit [Wide.Syntax]
  [Wide.Rules] in
theorem moreType (q : PR 2) (v : Class E f) : Class E (more q f) :=
  chooseType (nat E) (someType (fieldType q (nat E).var (v.pull (nat E).drop)))
omit [Wide.Syntax]
  [Wide.Rules] in
theorem pathCourse (q : PR 2) (j : Num E y) : Course E 1 pathSort (endpoint y) (forward q) :=
  ⟨rowType _,endpointType j,fun _ _ h => moreType q h⟩

theorem covered (q : PR 2) (j : Num E y) (s : Num E k) : Class E (rows q y k) :=
  use (nat E) (rowType E) (Wide.full (rowType E) (pathCourse q j)) s

theorem leg (q : PR 2) (i : Num E x) (j : Num E y) (s : Num E k) :
    Form E (stepN q x y k) 0 := mapType (nat E) (covered q j s) i

theorem nilEq (q : PR 2) (i : Num E x) (j : Num E y) :
    Same E (stepN q x y (K Counting.zero)) (equalN x y) 0 :=
  (arrowEq (nat E) (univ E 0) (Wide.beginEq (rowType E) (pathCourse q j)) i i.same).thenEq
    (letType (nat E) (idForm (nat _) (nat E).var (j.pull (nat E).drop)) i)

theorem consEq (q : PR 2) (i : Num E x) (j : Num E y) (s : Num E k) :
    Same E (stepN q x y (succ k)) (someIndex (linkAt q x (rows q y k))) 0 :=
  (arrowEq (nat E) (univ E 0) (Wide.endEq (rowType E) (pathCourse q j) s) i i.same).thenEq
    (letType (nat E)
      (someType (fieldType q (nat E).var ((covered q j s).pull (nat E).drop))) i)

end

section
/-! The existential path predicate has explicit elimination and introduction operations. -/
def trail (q : PR 2) (x y : Obj X) : Family X :=
  stepN q (x ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd
def route (q : PR 2) (x y : Obj X) : Obj X := someIndex (trail q x y)

abbrev Travel (E : Base X) (q : PR 2) (x y : Obj X) := Have E (route q x y)
theorem trailType (q : PR 2) (i : Num E x) (j : Num E y) : Over E (trail q x y) 0 :=
  leg q (i.pull (nat E).drop) (j.pull (nat E).drop) (nat E).var
theorem routeType (q : PR 2) (i : Num E x) (j : Num E y) : Form E (route q x y) 0 :=
  someType (trailType q i j)
theorem stationary (q : PR 2) (i : Num E x) : Travel E q x x :=
  giveSome (trailType q i i) (start E) ((reflAt i).convert (nilEq q i i).rev)

theorem link (i : Num E x) (j : Num E y) (t : Num E z) (s : Num E k)
    (e : Have E (holds q y x)) (v : Have E (stepN q y z k)) :
    Have E (stepN q x z (succ k)) :=
  (giveSome (fieldType q i (covered q t s)) j
    (giveBoth (relates q j i) (leg q j t s) e v)).convert (consEq q i t s).rev

theorem unlink (i : Num E x) (j : Num E y) (s : Num E k)
    (v : Have E (stepN q x y (succ k))) :
    ∃ m, Num E m ∧ Have E (holds q m x) ∧ Have E (stepN q m y k) := by
  obtain ⟨_,t,a⟩ := getSome (fieldType q i (covered q j s)) (v.convert (consEq q i j s))
  exact ⟨_,t,getBoth (relates q t i) (leg q t j s) a⟩

theorem first (i : Num E x) (j : Num E y) (t : Num E z)
    (e : Have E (holds q y x)) (v : Travel E q y z) : Travel E q x z := by
  obtain ⟨_,s,r⟩ := getSome (trailType q j t) v
  exact giveSome (trailType q i t) (increment s) (link i j t s e r)

theorem step (i : Num E x) (j : Num E y) (e : Have E (holds q y x)) : Travel E q x y :=
  first i j j e (stationary q j)

end

section
/-! Pulling a predicate back along a path by induction on the object length. -/
def Back (E : Base X) (q : PR 2) (D : Family X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {x y}, Arrow F E m → Num F x → Num F y →
    Have F (holds q y x) → Have F (fill (rebase D m) y) → Have F (fill (rebase D m) x)

def cell (q : PR 2) (D : Family X) (y k : Obj X) : Family X :=
  fun a => stepN q Prod.snd (y ∘ Prod.fst) (k ∘ Prod.fst) a ⟶ D a
def goal (q : PR 2) (D : Family X) (y k : Obj X) : Obj X :=
  prod (K ℕᵢ) (cell q D y k)
def demand (q : PR 2) (D : Family X) (y : Obj X) : Family X :=
  goal q (rebase D Prod.fst) (y ∘ Prod.fst) Prod.snd

theorem cellType (q : PR 2) (p : Over E D 0) (j : Num E y) (s : Num E k) :
    Over E (cell q D y k) 0 :=
  funSpace (leg q (nat E).var (j.pull (nat E).drop) (s.pull (nat E).drop)) p

theorem demandType (q : PR 2) (p : Over E D 0) (j : Num E y) :
    Over E (demand q D y) 0 :=
  makePi (nat _) (cellType q (reindex p (nat E).drop) (j.pull (nat E).drop) (nat E).var)

theorem conclude (p : Over E D 0) (j : Num E y) (s : Num E k)
    (v : Have E (goal q D y k)) (i : Num E x) (u : Have E (stepN q x y k)) :
    Have E (fill D x) :=
  (v.atArg (nat E) (cellType q p j s) i).use (leg q i j s) (atNumber p i) u

theorem establish (q : PR 2) (p : Over E D 0) (j : Num E y) (s : Num E k)
    (v : ∀ {Y : Type} {F : Base Y} {m : Y → X} {x}, Arrow F E m → Num F x →
       Have F (stepN q x (y ∘ m) (k ∘ m)) → Have F (fill (rebase D m) x)) :
    Have E (goal q D y k) := by
  let a := nat E
  let b := leg q a.var (j.pull a.drop) (s.pull a.drop)
  exact abstractArg a (cellType q p j s) (imply b p
    (v (a.drop.comp b.drop) (a.var.pull b.drop) (given b.var)))

omit [Wide.Syntax]
  [Wide.Rules] in
theorem reverse (i : Num E x) (j : Num E y) (e : IsEqual E x y) :
    IsEqual E y x :=
  along (D := equalN Prod.snd (x ∘ Prod.fst))
    (idForm (nat _) (nat E).var (i.pull (nat E).drop)) i j e (reflAt i)

theorem fold (p : Over E D 0) (b : Back E q D) (i : Num E x) (j : Num E y)
    (w : Travel E q x y) (v : Have E (fill D y)) : Have E (fill D x) := by
  obtain ⟨_,s,l⟩ := getSome (trailType q i j) w
  refine conclude p j s (splitAt (demandType q p j) ?_ ?_ s) i l
  · apply establish q p j (start E)
    intro Y F m z e t a
    let r := j.pull e
    exact along (reindex p e) r t (reverse t r (a.convert (nilEq q t r))) (v.pull e)
  · intro Y F m z e t ih
    apply establish q (reindex p e) (j.pull e) (increment t)
    intro Z G h u a n₀ path
    let c := e.comp a
    obtain ⟨_,r,r₀,w₀⟩ := unlink n₀ (j.pull c) (t.pull a) path
    exact b c n₀ r r₀ (conclude (reindex p c) (j.pull c) (t.pull a) (ih.pull a) r w₀)

end

section
/-! The site for the original predecessor program and its actual coded paths. -/
open _root_.Annotated.Layered.Mahlo.Place

theorem compose (i : Num E x) (j : Num E y) (t : Num E z)
    (u₀ : Travel E q x y) (v₀ : Travel E q y z) : Travel E q x z := by
  have p : Over E (route q Prod.snd (z ∘ Prod.fst)) 0 :=
    routeType q (nat E).var (t.pull (nat E).drop)
  have a : Back E q (route q Prod.snd (z ∘ Prod.fst)) := by
    intro Y F m r s b r₀ s₀ e w
    exact first (q := q) (z := z ∘ m) r₀ s₀ (t.pull b) e w
  exact fold (D := route q Prod.snd (z ∘ Prod.fst)) (q := q) p a i j u₀ v₀

def kept (q : PR 2) (z : Obj X) : Family X :=
  fun p => atPoint q p.2 ⟶ atPoint q (z p.1)
theorem carried (i : Num E x) (j : Num E y) (u₀ : Travel E q x y)
    (v₀ : Have E (Reached q x)) : Have E (Reached q y) := by
  have p : Over E (kept q y) 0 :=
    funSpace (nodeType q E) (member q (j.pull (nat E).drop))
  let a := member q j
  have b₀ : Have E (fill (kept q y) y) := imply a a (given a.var)
  apply Have.use (fold p ?_ i j u₀ b₀) (member q i) a v₀
  intro Y F m l r f₀ l₀ r₀ e w
  let b := member q l₀
  let d := member q (j.pull f₀)
  exact imply b d ((w.pull b.drop).use (member q (r₀.pull b.drop)) (d.wk b.drop)
    (descend (l₀.pull b.drop) (r₀.pull b.drop) (e.pull b.drop) (given b.var)))

def room (q : PR 2) : Room X where
  pt := K ℕᵢ
  rel := fun _ x y => route q (K x) (K y) ()
  stop := fun _ x => atPoint q x

theorem site (q : PR 2) (E : Base X) : Site E 0 (room q) where
  points := nat E
  passage _ := routeType q
  bottom _ := member q
  stay _ := stationary q
  chain _ := compose (q := q)
  pass _ := carried (q := q)

end

end

end Annotated.Layered.Script.Arithmetic.Path
