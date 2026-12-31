module

public import IIR.LeastHeight.Coverage

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Script.Arithmetic.SmallPath
open Write Counting

section
open SetLogic (PR)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

section
theorem trivialTrack (q : PR 2) (i : Num E x) :
    Have E (stepN q x x (K Counting.zero)) := by
  let s := keep (nat E) (nat E) i
  let d := start E
  let a := fromJudgment (getAt s d) i (beta (nat E) (nat _) (i.pull (nat E).drop) d)
  refine buildTrack i i d s a a (verify (q := q) s d ?_)
  intro Y F m n e t h
  let r := s.pull e
  exact smaller.bottom t (relates q (getAt r (increment t)) (getAt r t)) h

theorem readZero (i : Num E x) (j : Num E y)
    (h : Have E (stepN q x y (K Counting.zero))) : IsEqual E x y := by
  obtain ⟨_,s,r,t,_⟩ := exposeTrack i j (start E) h
  let a := getAt s (start E)
  exact Multiple.continuePath i a j (Multiple.reversePath a i r) t

def newSteps (q : PR 2) (f x k : Obj X) : Family X :=
  checkStep q (push (x ∘ Prod.fst) (f ∘ Prod.fst)) (succ (k ∘ Prod.fst)) Prod.snd

theorem prependOrigin (i : Num E x) (j : Num E y) (d : Num E k) (s : Tape E f)
    (e : Have E (holds q y x)) (a : IsEqual E (get f (K Counting.zero)) y) :
    Have E (fill (newSteps q f x k) (K Counting.zero)) := by
  let t := pushAt i s
  let l := increment d
  let d₀ := start E
  let d₁ := increment d₀
  let r₀ := getAt t d₀
  let r₁ := getAt t d₁
  let e₁ := Multiple.continuePath r₁ (getAt s d₀) j
    (fromJudgment r₁ (getAt s d₀) (pushNext i s d₀)) a
  let e₀ := fromJudgment r₀ i (pushZero i s)
  let h₀ := transport j i r₁ r₀ (Multiple.reversePath r₁ j e₁)
    (Multiple.reversePath r₀ i e₀) e
  let g := Range.ltAt d₀ l
  exact imply g (relates q r₁ r₀) (h₀.pull g.drop)

theorem prependShift (i : Num E x) (d : Num E k) (s : Tape E f)
    (h : Have E (checks q f k)) (v₀ : Num E n) (a : Range.Lt E (succ n) (succ k)) :
    Have E (holds q (get (push x f) (succ (succ n))) (get (push x f) (succ n))) := by
  let t := pushAt i s
  let h' := run s d h v₀ (smaller.contract v₀ d a)
  exact transport (getAt s (increment v₀)) (getAt s v₀)
    (getAt t (increment (increment v₀))) (getAt t (increment v₀))
    (fromJudgment (getAt s (increment v₀)) (getAt t (increment (increment v₀))) (pushNext i s (increment v₀)).rev)
    (fromJudgment (getAt s v₀) (getAt t (increment v₀)) (pushNext i s v₀).rev) h'

theorem certify (s : Tape E f) (d : Num E k) (n₀ : Num E n)
    (h : ∀ {Y : Type} {F : Base Y} {m : Y → X}, Arrow F E m → Range.Lt F (n ∘ m) (k ∘ m) →
      Have F (holds q (get (f ∘ m) (succ (n ∘ m))) (get (f ∘ m) (n ∘ m)))) :
    Have E (checkStep q f k n) := by
  let v := Range.ltAt n₀ d
  exact imply v (relates q (getAt s (increment n₀)) (getAt s n₀)) (h v.drop (given v.var))

theorem prependStep (i : Num E x) (d : Num E k) (s : Tape E f)
    (h : Have E (checks q f k)) (n₀ : Num E n) :
    Have E (checkStep q (push x f) (succ k) (succ n)) := by
  apply certify (pushAt i s) (increment d) (increment n₀)
  intro Y F m v u
  exact prependShift (i.pull v) (d.pull v) (s.pull v) (h.pull v) (n₀.pull v) u

theorem allSteps (p : Over E D 0) (u : Have E (fill D (K Counting.zero)))
    (v : Have (nat E).bind (fun x => D (x.1,Counting.next x.2))) : Have E (prod (K ℕᵢ) D) := by
  let b := nat E
  exact abstractArg b p (splitNumber (reindex p b.drop) (u.pull b.drop) (v.pull (b.drop.pair b)) b.var)

theorem prependChecks (i : Num E x) (j : Num E y) (d : Num E k) (s : Tape E f)
    (e : Have E (holds q y x)) (a : IsEqual E (get f (K Counting.zero)) y)
    (h : Have E (checks q f k)) : Have E (checks q (push x f) (succ k)) := by
  let t := pushAt i s
  let l := increment d
  let b := nat E
  have z : Over E (newSteps q f x k) 0 := checkAt q (t.pull b.drop) (l.pull b.drop) b.var
  exact allSteps z (prependOrigin i j d s e a)
    (prependStep (i.pull b.drop) (d.pull b.drop) (s.pull b.drop) (h.pull b.drop) b.var)

theorem link (i : Num E x) (j : Num E y) (t : Num E z) (s : Num E k)
    (e : Have E (holds q y x)) (v : Have E (stepN q y z k)) :
    Have E (stepN q x z (succ k)) := by
  obtain ⟨_,g,a,w,h⟩ := exposeTrack j t s v
  let l := pushAt i g
  exact buildTrack i t (increment s) l (fromJudgment (getAt l (start E)) i (pushZero i g))
    (Multiple.continuePath (getAt l (increment s)) (getAt g s) t
      (fromJudgment (getAt l (increment s)) (getAt g s) (pushNext i g s)) w)
    (prependChecks i j s g e a h)

end

section
theorem testTail (s : Tape E f) (d : Num E k) (h : Have E (checks q f (succ k))) :
    Have E (checks q (tail f) k) := by
  refine verify (tailAt s) d ?_
  intro Y F m n r e v
  let a := s.pull r
  let b := tailAt a
  let present := run a (increment (d.pull r)) (h.pull r) (increment e)
    (Range.expand e (d.pull r) v)
  let u := getAt a (increment (increment e))
  let t := getAt a (increment e)
  let u' := getAt b (increment e)
  let t' := getAt b e
  exact transport u t u' t' (fromJudgment u u' (tailEq a (increment e)).rev)
    (fromJudgment t t' (tailEq a e).rev) present

theorem unlink (i : Num E x) (j : Num E y) (s : Num E k)
    (v : Have E (stepN q x y (succ k))) :
    ∃ m, Num E m ∧ Have E (holds q m x) ∧ Have E (stepN q m y k) := by
  obtain ⟨_,f₀,r,d,h⟩ := exposeTrack i j (increment s) v
  let z := start E
  let l := tailAt f₀
  let u := getAt f₀ (increment z)
  let w := run f₀ (increment s) h z (Range.least s)
  refine ⟨_,u,transport u (getAt f₀ z) u i (reflAt u) r w,?_⟩
  let e := fromJudgment (getAt l z) u (tailEq f₀ z)
  let p := fromJudgment (getAt l s) (getAt f₀ (increment s)) (tailEq f₀ s)
  exact buildTrack u j s l e
    (Multiple.continuePath (getAt l s) (getAt f₀ (increment s)) j p d)
    (testTail f₀ s h)

end

end

section
open Path (someIndex someType giveSome getSome splitAt nodeType descend assemble)
open SetLogic (PR)

section
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

section
/-! The existential path predicate has explicit elimination and introduction operations. -/
def trail (q : PR 2) (x y : Obj X) : Family X :=
  stepN q (x ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd
def routeWord (q : PR 2) (x y : Term) : Term := someIndex (trail q (K x) (K y)) ()
def route (q : PR 2) (x y : Obj X) : Obj X := fun a => routeWord q (x a) (y a)

abbrev Travel (E : Base X) (q : PR 2) (x y : Obj X) := Have E (route q x y)
theorem trailType (q : PR 2) (i : Num E x) (j : Num E y) : Over E (trail q x y) 0 :=
  leg q (i.pull (nat E).drop) (j.pull (nat E).drop) (nat E).var
theorem routeType (q : PR 2) (i : Num E x) (j : Num E y) : Form E (route q x y) 0 :=
  someType (trailType q i j)
theorem stationary (q : PR 2) (i : Num E x) : Travel E q x x :=
  giveSome (trailType q i i) (start E) (trivialTrack q i)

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
    exact along (reindex p e) r t (reverse t r (readZero t r a)) (v.pull e)
  · intro Y F m z e t ih
    apply establish q (reindex p e) (j.pull e) (increment t)
    intro Z G h u a n₀ path
    let c := e.comp a
    obtain ⟨_,r,r₀,w₀⟩ := unlink n₀ (j.pull c) (t.pull a) path
    exact b c n₀ r r₀ (conclude (reindex p c) (j.pull c) (t.pull a) (ih.pull a) r w₀)

end

section
open _root_.Annotated.Layered.Mahlo.Place

section
/-! The site for the original predecessor program and its actual coded paths. -/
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
  rel := fun _ x y => routeWord q x y
  stop := fun _ x => atPoint q x

theorem site (q : PR 2) (E : Base X) : Site E 0 (room q) where
  points := nat E
  passage _ := routeType q
  bottom _ := member q
  stay _ := stationary q
  chain _ := compose (q := q)
  pass _ := carried (q := q)

end

section
/-! Disjoint cones are tested by the original accessibility type at their intersection. -/
def cone (q : PR 2) (x : Obj X) : Mahlo.Place.Row X :=
  fun t y => routeWord q (x t) y

def avoid (q : PR 2) (x : Obj X) : Mahlo.Place.Row X :=
  Mahlo.Place.no (room q) (cone q x)

abbrev Away (E : Base X) (q : PR 2) (x w : Obj X) := Has E (avoid q x) w

theorem coneType (q : PR 2) (i : Num E x) : Mahlo.Place.Fits E (room q) 0 (cone q x) :=
  fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ r j => routeType q (i.pull r) j
theorem stable (q : PR 2) (i : Num E x) : Mahlo.Place.Fixed E (room q) 0 (avoid q x) :=
  (site q E).negative (coneType q i) (fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ r j t a w => compose (q := q) (i.pull r) j t w a)

theorem cross (i : Num E x) (j : Num E y) (t : Num E z) (w : Away E q x y)
    (p : Travel E q y z) (r : Travel E q x z) : Have E (Reached q z) :=
  (site q E).refute (coneType q i) j w t p r

theorem pay (i : Num E x) (j : Num E y) (w : Away E q x y)
    (p : Travel E q y x) : Have E (Reached q x) :=
  cross i j i w p (stationary q i)

theorem recover (i : Num E x) (w : Away E q x x) : Have E (Reached q x) :=
  pay i i w (stationary q i)

def asks (E : Base X) (q : PR 2) (x y : Obj X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {z : Obj Y}, Arrow F E m →
    Num F z → Have F (holds q z (x ∘ m)) → Away F q z (y ∘ m)

theorem atRoot (i : Num E x) (j : Num E y) (p : Travel E q y x)
    (h : asks (E := E) q x y) : Have E (Reached q x) := by
  apply Path.assemble i
  apply Transfinite.enough (nodeType q _) q i
  intro Y F m z _ e l d
  let b := j.pull e
  let a := i.pull e
  exact pay (q := q) l b (h e l (given d))
    (compose b a l (p.pull e) (step a l (given d)))

end

end

end

section
/-! Analyze the first step at a common successor and discharge the negative test. -/
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}
open _root_.Annotated.Layered.Mahlo.Place

theorem carryPath {m : Y → X} (p : Travel E q x y) (r : Arrow F E m) :
    Travel F q (x ∘ m) (y ∘ m) := Have.pull (m := m) (a := route q x y) p r

theorem asks.pull {m : Y → X} (h : asks E q x y) (r : Arrow F E m) :
    asks F q (x ∘ m) (y ∘ m) :=
  fun s => h (r.comp s)

variable [WithComputation]

theorem atSame (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (e : IsEqual E x z) : Have E (Reached q z) := by
  have a : Over E (route q (y ∘ Prod.fst) Prod.snd) 0 :=
    routeType q (j.pull (nat E).drop) (nat E).var
  let b := along a t i (reverse i t e) p
  exact along (nodeType q E) i t e (atRoot i j b h)

theorem afterEdge (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (s : Num E k) (e : Have E (stepN q x z (succ k))) :
    Have E (Reached q z) := by
  obtain ⟨_,u,r,w⟩ := unlink i t s e
  exact cross (q := q) u j t (h (GeneralIIR.Tight.Section.Arrow.refl E) u r) p
    (giveSome (trailType q u t) s w)

def meeting (q : PR 2) (x z : Obj X) : Family X :=
  fun a => trail q x z a ⟶ atPoint q (z a.1)

omit [WithComputation] in
theorem shiftLeg {m : Y → X} (_r : Arrow F E m)
    (t : Have F (stepN q x z k ∘ m)) : Have F (stepN q (x ∘ m) (z ∘ m) (k ∘ m)) := t

theorem legStep (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (s : Num E k) :
    Have E (fun u => stepN q x z (succ k) u ⟶ atPoint q (z u)) := by
  let b := leg q i t (increment s)
  let r := b.drop
  exact imply b (member q t) (afterEdge (q := q) (i.pull r) (j.pull r) (t.pull r)
    (carryPath p r) (h.pull r) (s.pull r) (shiftLeg (q := q) (x := x) (z := z)
      (k := succ k) r (given b.var)))

set_option maxHeartbeats 300000 in
theorem meet (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (r : Travel E q x z) : Have E (Reached q z) := by
  obtain ⟨_,s,w⟩ := getSome (trailType q i t) r
  let f := member q t
  have d : Over E (meeting q x z) 0 := funSpace (trailType q i t) (f.wk (nat E).drop)
  apply Have.use (splitNumber d ?_ ?_ s) (leg q i t s) f w
  · let v₀ := leg q i t (start E)
    let e := v₀.drop
    exact imply v₀ f (atSame (q := q) (i.pull e) (j.pull e) (t.pull e) (carryPath p e)
      (h.pull e) (readZero (q := q) (i.pull e) (t.pull e) (given v₀.var)))
  · let a := nat E
    change Have a.bind (fun u => stepN q (x ∘ Prod.fst) (z ∘ Prod.fst) (succ Prod.snd) u ⟶ atPoint q (z u.1))
    exact legStep (q := q) (x := x ∘ Prod.fst) (y := y ∘ Prod.fst) (z := z ∘ Prod.fst) (k := Prod.snd) (i.pull a.drop) (j.pull a.drop) (t.pull a.drop)
      (carryPath p a.drop) (h.pull a.drop) a.var

theorem advance (i : Num E x) (j : Num E y) (h : asks E q x y) :
    Away E q x y :=
  (site q E).dismiss (coneType q i) j
    (fun e t₀ p => meet (i.pull e) (j.pull e) t₀ p (h.pull e))

end

end

section
open SetLogic (PR)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}
open _root_.Annotated.Layered.Mahlo.Place

section
def rows (q : PR 2) : Grid X := fun _ x => avoid q (K x) ()

theorem listed (q : PR 2) (E : Base X) :
    Batch E (room q) 0 0 (K ℕᵢ) (rows q) :=
  ⟨nat E,fun _ s => stable q s⟩

theorem retreat (i : Num E x) (j : Num E y) (h : Away E q x y) :
    asks E q x y := by
  intro Y F m z e l a
  let r := i.pull e
  let p := j.pull e
  refine (site q F).dismiss (coneType q l) p ?_
  intro Z G u w d t v k
  exact cross (q := q) (r.pull d) (p.pull d) t
    ((h.pull e).pull d) v (first (q := q) (r.pull d) (l.pull d) t (a.pull d) k)

theorem progresses (q : PR 2) (i : Num E x) (j : Num E y) :
    Has E (right (rows q) x) y ↔ asks E q x y :=
  ⟨retreat i j,advance i j⟩

theorem rejects (q : PR 2) (i : Num E x) :
    Has E (no (room q) (right (rows q) x)) x := by
  refine (site q E).dismiss (stable q i).typed i ?_
  intro Y F m z r t p w
  exact cross (q := q) (i.pull r) t t w (stationary q t) p

theorem startAt (q : PR 2)
    (h : Halt (nat single).bind (room q) Prod.snd) : Have single (K (allPoints q)) :=
  Path.complete h

end

section
def marks (q : PR 2) (a f : Obj X) : Grid X :=
  fun r u => rows q () (val (a r) ℕᵢ (f r) u)

structure Predecessors (E : Base X) (q : PR 2) (x a f : Obj X) : Prop where
  shape : Form E a 0
  value : TermAt E f (fun r => a r ⟶ ℕᵢ)
  edge : ∀ {Y : Type} {F : Base Y} {m : Y → X} {t}, Arrow F E m → TermAt F t (a ∘ m) →
    Have F (holds q (call (a ∘ m) (K ℕᵢ) (f ∘ m) t) (x ∘ m))
  fill : ∀ {Y : Type} {F : Base Y} {m : Y → X} {z}, Arrow F E m → Num F z →
    Have F (holds q z (x ∘ m)) →
    ∃ t, TermAt F t (a ∘ m) ∧ IsEqual F (call (a ∘ m) (K ℕᵢ) (f ∘ m) t) z

theorem Predecessors.batch (p : Predecessors E q x a f) :
    Batch E (room q) 0 0 a (marks q a f) :=
  ⟨p.shape,fun r t => stable q (use (p.shape.wk r) (nat _) (p.value.pull r) t)⟩

theorem rewriteAway (i : Num E x) (j : Num E y) (l : Num E z) (e : IsEqual E x z)
    (h : Away E q x y) : Away E q z y := by
  have d : Over E (Mahlo.Place.cell (rows q) Prod.snd (y ∘ Prod.fst)) 0 :=
    (stable q (nat E).var).typed.use (j.pull (nat E).drop)
  exact along d i l e h

theorem Predecessors.valid (p : Predecessors E q x a f) (i : Num E x) (j : Num E y) :
    Has E (right (rows q) x) y ↔ Has E (gather a (marks q a f)) y := by
  rw [progresses q i j]
  constructor
  · intro h
    apply p.batch.bring j
    intro Y F m t r t₀
    exact h r (use (p.shape.wk r) (nat _) (p.value.pull r) t₀) (p.edge r t₀)
  · intro h Y F m z r z₀ a₀
    obtain ⟨_,t,c⟩ := p.fill r z₀ a₀
    exact rewriteAway (q := q) (use (p.shape.wk r) (nat _) (p.value.pull r) t)
      (j.pull r) z₀ c ((p.batch.pull r).apply (j.pull r) (h.pull r) t)

theorem ordinary (q : PR 2) (i : Num E x) :
    Predecessors E q x (Below q x) (predIndex q x) := by
  refine ⟨below q i,index q i,?_,?_⟩
  · intro Y F m t r t₀
    let p := i.pull r
    let l := below q p
    let n := use l (nat F) (index q p) t₀
    let a₀ := lower q p t₀
    let e := (beta l (nat _) (lower q (p.pull l.drop) l.var) t₀).rev
    exact transport a₀ p n p (fromJudgment a₀ n e) (reflAt p) (given (condition q p t₀))
  · intro Y F m z r n h
    obtain ⟨_,e⟩ := h
    let p := i.pull r
    let t := Transfinite.entry p n e
    exact ⟨_,t,fromJudgment (use (below q p) (nat F) (index q p) t)
      n (Transfinite.identify p n e)⟩

end

end

end Annotated.Layered.Script.Arithmetic.SmallPath
