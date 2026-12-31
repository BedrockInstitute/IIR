module

public import IIR.LeastHeight.Admissibility

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Ground.Numerical
open Write Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width Annotated.Layered.Ground.Width.SameLevel
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [Recipes]

section
variable [WithComputation] [WithTrees] {w v u : World} {k : Nat} {x y z : w.D}
variable {I g f a : Obj w.X}

abbrev litAt (w : World) (g : Obj w.X) := w.sees (Mahlo.Place.right w.deck g)
def made (w : World) {I g f : Obj w.X}
    (l : TermAt w.base I (Marks 0 w.C)) (q : TermAt w.base g (Rules 0 w.C w.T I))
    (p : TermAt w.base f (Mahlo.line (Slots 0 w.C I) w.names)) : w.D :=
  ⟨_,issueAt w.c₀ w.t₀ l q p⟩

theorem self (x : w.D) : same w x x := NextDomain.relatedRefl x
theorem flip (e : same w x y) : same w y x :=
  symmetric w.view x.property y.property w.here e
theorem chain (e : same w x y) (d : same w y z) : same w x z :=
  transitive w.view x.property y.property z.property w.here e d
theorem renew (a : Step w v) (e : same w x y) : same v (send a x) (send a y) :=
  NextDomain.relay a.lift e
theorem extend (a : Step w v) (p : inside w x y) : inside v (send a x) (send a y) :=
  NextDomain.persist a.lift p
theorem transpose {x' y' : w.D} (d : same w x x') (e : same w y y') :
    inside w x y ↔ inside w x' y' := NextDomain.resize d e

variable (l : TermAt w.base I (Marks 0 w.C)) (q : TermAt w.base g (Rules 0 w.C w.T I))
  (p : TermAt w.base f (Mahlo.line (Slots 0 w.C I) w.names))
include l q p

theorem enter (d : TermAt w.base a (Slots 0 w.C I))
    (t : litAt w (call (Slots 0 w.C I) w.T g a))
    (e : EqAt w.base (call (Slots 0 w.C I) w.names f a) x.val w.names) :
    inside w x (made w l q p) := by
  let h₁ := childEq w.c₀ w.t₀ l q p d
  let b := h₁.thenEq e
  let y : w.D := ⟨_,b.first⟩
  exact SameLevel.put w.view x.property (made w l q p).property w.here
    (d.conv (itemsEq w.c₀ w.t₀ l q p).rev)
    ((guardEq w.view (gateEq w.c₀ w.t₀ l q p d) w.here).mpr t)
    (flip (fromEq (w:=w) (x:=y) (y:=x) b))

theorem witness {a : Obj w.X} (b : TermAt w.base a (items 0 w.C w.T (made w l q p).val))
    (m₀ : w.sees (lit 0 w.C w.T w.deck (made w l q p).val a))
    (e : w.sees (similar 0 w.C w.T w.s w.deck x.val (child 0 w.C w.T (made w l q p).val a))) :
    TermAt w.base a (Slots 0 w.C I) ∧ litAt w (call (Slots 0 w.C I) w.T g a) ∧
    ∃ y : w.D, y.val = call (Slots 0 w.C I) w.names f a ∧ same w x y := by
  let h := b.conv (itemsEq w.c₀ w.t₀ l q p)
  let k := gateEq w.c₀ w.t₀ l q p h
  let j := childEq w.c₀ w.t₀ l q p h
  let y : w.D := ⟨_,j.first⟩
  let z : w.D := ⟨_,j.second⟩
  exact ⟨h,(guardEq w.view k w.here).mp m₀,z,rfl,
    chain (x:=x) (y:=y) (z:=z) e (fromEq (w:=w) (x:=y) (y:=z) j)⟩

theorem casesOf (e : inside w x (made w l q p))
    (cont : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t a : Obj Y}
      (r : Arrow L w.base m) (v₀ : Here L (w.room.to m) t)
      (_d : Way L (w.room.to m) (w.term ∘ m) t),
      TermAt L a (Slots 0 (w.C ∘ m) (I ∘ m)) →
      litAt (w.after r v₀) (call (Slots 0 (w.C ∘ m) (I ∘ m)) (w.T ∘ m) (g ∘ m) a) →
      ∀ y : (w.after r v₀).D, y.val = call (Slots 0 (w.C ∘ m) (I ∘ m)) (w.names ∘ m) (f ∘ m) a →
      same (w.after r v₀) (w.past r v₀ x) y → (w.after r v₀).endAt) : w.endAt := by
  refine SameLevel.useAt w.view x.property (made w l q p).property w.here w.site.stopped e ?_
  intro Y L m t a r u d b m₀ a₀
  obtain ⟨c,h,y,o,z⟩ := witness (w:=w.after r u) (x:=w.past r u x)
    (I:=I ∘ m) (f:=f ∘ m) (g:=g ∘ m) (a:=a) (l.pull r) (q.pull r) (p.pull r) b m₀ a₀
  exact cont r u d c h y o z

end

section
open Annotated.Layered.Mahlo (line)
variable [WithComputation] [WithTrees] {w v u : World}

section
namespace World
abbrev tree (w : World) : Form w.base w.names 0 := treeAt w.c₀ w.t₀

def dark (w : World) : w.D :=
  let a := slotsAt w.c₀ (neverAt w.c₀)
  made w (neverAt w.c₀) (keep a w.t₀ w.view.syntaxAt.light)
    (keep a w.tree w.seed.property)

theorem closed (w : World) {x : w.D} (p : inside w x w.dark) : w.endAt := by
  let a := slotsAt w.c₀ (neverAt w.c₀)
  refine casesOf (w:=w) (x:=x) (neverAt w.c₀) (keep a w.t₀ w.view.syntaxAt.light)
    (keep a w.tree w.seed.property) p ?_
  intro Y L m t b r v₀ _ u _ _ _ _
  exact ⟨_,voidAt ((w.site.pull r).bottom (.refl _) v₀) (refuteAt (w.c₀.wk r) u)⟩
end World

variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {C T A f a : Obj X} {P S G : Family X}

def labels (C T : Obj X) (P G : Family X) :=
  funOf (total 0 C) T (feed G P)
def outputs (C T A f : Obj X) (P : Family X) :=
  funOf (total 0 C) (Tree 0 C T) (call (A ∘ Prod.fst)
    (Tree 0 (C ∘ Prod.fst) (T ∘ Prod.fst)) (f ∘ Prod.fst) P)
def picture (C T A f : Obj X) (P G : Family X) :=
  issue 0 C T (always 0 C) (labels C T P G) (outputs C T A f P)

variable (c : Form E C 0) (t : Form E T 0) (h : Form E A 0)
  (r : Split (Ground.Width.full c) h P S)
  (d : TermAt h.bind G (T ∘ Prod.fst)) (p : TermAt E f (line A (Tree 0 C T)))

include c t h r d in
omit [Recipes] [WithTrees] in
theorem labelsAt : TermAt E (labels C T P G) (Rules 0 C T (always 0 C)) :=
  let v := Ground.Width.full c
  funLam v t (d.pull (insertOver v.drop h r.value))

include c t h r p in
theorem outputsAt : TermAt E (outputs C T A f P) (line (total 0 C) (Tree 0 C T)) :=
  let v := Ground.Width.full c
  let l := treeAt c t
  funLam v l (use (h.wk v.drop) (l.wk v.drop) (p.pull v.drop) r.value)

include c t h r d p in
theorem pictureAt : TermAt E (picture C T A f P G) (Tree 0 C T) :=
  issueAt c t (alwaysAt c) (labelsAt c t h r d) (outputsAt c t h r p)

include c t h r d in
omit [Recipes] [WithTrees] in
theorem labelsEq (m₀ : TermAt E a (total 0 C)) :
    EqAt E (call (total 0 C) T (labels C T P G) a) (fill G (fill P a)) T :=
  let v := Ground.Width.full c
  beta v (t.wk v.drop) (d.pull (insertOver v.drop h r.value)) m₀

include c t h r p in
theorem outputsEq (m₀ : TermAt E a (total 0 C)) :
    EqAt E (call (total 0 C) (Tree 0 C T) (outputs C T A f P) a)
      (call A (Tree 0 C T) f (fill P a)) (Tree 0 C T) :=
  let v := Ground.Width.full c
  let l := treeAt c t
  beta v (l.wk v.drop) (use (h.wk v.drop) (l.wk v.drop) (p.pull v.drop) r.value) m₀

end

section
variable {A f a : Obj w.X} {P S G : Family w.X} {x : w.D}
variable (w) (h : Form w.base A 0) (r : Split (Ground.Width.full w.c₀) h P S)
  (d : TermAt h.bind G (w.T ∘ Prod.fst)) (p : TermAt w.base f (line A w.names))

def draw : w.D := ⟨picture w.C w.T A f P G,pictureAt w.c₀ w.t₀ h r d p⟩

include h r d p
theorem add (i : TermAt w.base a A) (b : litAt w (fill G a))
    (e : EqAt w.base (call A w.names f a) x.val w.names) :
    inside w x (draw w h r d p) := by
  let j := r.give (.refl _) i
  let l := r.recover (.refl _) i
  let g := labelsEq w.c₀ w.t₀ h r d j
  let u := sameBody h (w.t₀.wk h.drop) d l.first i l
  let v := outputsEq w.c₀ w.t₀ h r p j
  let k := arrowEq h w.tree p.same l.first l
  exact enter (alwaysAt w.c₀) (labelsAt w.c₀ w.t₀ h r d)
    (outputsAt w.c₀ w.t₀ h r p) j
    ((guardEq w.view (g.thenEq u) w.here).mpr b) (v.thenEq (k.thenEq e))

theorem identify (i : TermAt w.base a (total 0 w.C))
    (b : litAt w (call (total 0 w.C) w.T (labels w.C w.T P G) a))
    (y : w.D) (e : y.val = call (total 0 w.C) w.names (outputs w.C w.T A f P) a)
    (t : same w x y) :
    ∃ a, TermAt w.base a A ∧ litAt w (fill G a) ∧
      ∃ z : w.D, z.val = call A w.names f a ∧ same w x z := by
  let j := r.take (.refl _) i
  let g := labelsEq w.c₀ w.t₀ h r d i
  let u := outputsEq w.c₀ w.t₀ h r p i
  let z : w.D := ⟨_,u.second⟩
  have o : EqAt w.base y.val z.val w.names := by rw [e]; exact u
  exact ⟨_,j,(guardEq w.view g w.here).mp b,z,rfl,
    chain (w:=w) (x:=x) (y:=y) (z:=z) t (fromEq (w:=w) (x:=y) (y:=z) o)⟩

theorem unpack (e : inside w x (draw w h r d p))
    (cont : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t a : Obj Y}
      (r : Arrow L w.base m) (v₀ : Here L (w.room.to m) t)
      (_d : Way L (w.room.to m) (w.term ∘ m) t),
      TermAt L a (A ∘ m) → litAt (w.after r v₀) (plug G m a) →
      ∀ y : (w.after r v₀).D, y.val = call (A ∘ m) (w.names ∘ m) (f ∘ m) a →
      same (w.after r v₀) (w.past r v₀ x) y → (w.after r v₀).endAt) : w.endAt := by
  refine casesOf (w:=w) (x:=x) (alwaysAt w.c₀) (labelsAt w.c₀ w.t₀ h r d)
    (outputsAt w.c₀ w.t₀ h r p) e ?_
  intro Y L m t a q z o i b y u g
  obtain ⟨_,j,l,c,v,s⟩ := identify (x:=w.past q z x) (a:=a)
    (w.after q z) (h.wk q) (r.pull q) (d.pull (q.pair h)) (p.pull q) i b y u g
  exact cont q z o j l c v s

end

end

end Annotated.Layered.Ground.Numerical

namespace Annotated.Layered.SmallHistory
open Write Annotated.Layered.Script Annotated.Layered.Mahlo
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z}
variable {A z v a b x y n k m f : Obj X}

section
def listOf (A : Obj X) := line (K Counting.ℕᵢ) A
def joiner (A : Obj X) := line (listOf A) A

theorem listForm (h : Form E A 0) : Form E (listOf A) 0 :=
  funSpace (nat E) h

def entry (A z : Obj X) (s : Success X) (n : Obj X) :=
  applied 0 (A ∘ Prod.fst) (runNat 0 (A ∘ Prod.fst) z s) n

def recursion (A z : Obj X) (s : Success X) : Obj X :=
  fun p => fn Counting.ℕᵢ (A p) (fun b => entry (K (A p)) (K (z p)) (fun _ : Unit => s p) (K b) ())

variable {s : Success X} (h : Form E A 0) (c : Course E 0 (A ∘ Prod.fst) z s)
include h c

theorem full : TermAt E (recursion A z s) (listOf A) :=
  funLam (nat E) h ((c.pull (nat E).drop).apply (nat E).var)

theorem unfoldAt (t : Num E n) :
    EqAt E (call (K Counting.ℕᵢ) A (recursion A z s) n) (entry A z s n) A :=
  beta (nat E) (h.wk (nat E).drop) ((c.pull (nat E).drop).apply (nat E).var) t

theorem moveAt (t : Num E m) (u : Num E n) (e : EqAt E m n (K Counting.ℕᵢ)) :
    EqAt E (entry A z s m) (entry A z s n) A :=
  (unfoldAt h c t).rev.thenEq
    ((arrowEq (nat E) h (full h c).same t e).thenEq (unfoldAt h c u))

end

section
def useTail (A f : Obj X) : Success X := fun p n _ => val Counting.ℕᵢ (A p) (f p) n
def add (A a f : Obj X) := recursion A a (useTail A f)
def unionOf (A v f : Obj X) := call (listOf A) A v f
def fresh (A v : Obj X) : Success X := fun p _ f =>
  add (K (A p)) (unionOf (K (A p)) (K (v p)) (K f)) (K f) ()
def history (A z v n : Obj X) :=
  entry (listOf A) (fixed (K Counting.ℕᵢ) A z) (fresh A v) n
def read (A z v n k : Obj X) := call (K Counting.ℕᵢ) A (history A z v n) k
def code (A z v n : Obj X) := read A z v n (K Counting.zero)
def digits (A z v : Obj X) :=
  funOf (K Counting.ℕᵢ) A (code (A ∘ Prod.fst) (z ∘ Prod.fst) (v ∘ Prod.fst) Prod.snd)

variable (h : Form E A 0)
include h

theorem nextCourse (s : TermAt E a A) (p : TermAt E f (listOf A)) :
    Course E 0 (A ∘ Prod.fst) a (useTail A f) := by
  refine ⟨h.wk (nat E).drop,s,?_⟩
  intro Y L m n u r i _
  exact use (nat L) (h.wk r) (p.pull r) i

theorem addAt (s : TermAt E a A) (p : TermAt E f (listOf A)) :
    TermAt E (add A a f) (listOf A) :=
  full h (nextCourse h s p)

theorem unionAt (r : TermAt E v (joiner A)) (p : TermAt E f (listOf A)) :
    TermAt E (unionOf A v f) A := use (listForm h) h r p

variable (j : TermAt E z A) (r : TermAt E v (joiner A))
include j r

theorem build : Course E 0 (listOf A ∘ Prod.fst)
    (fixed (K Counting.ℕᵢ) A z) (fresh A v) := by
  refine ⟨(listForm h).wk (nat E).drop,keep (nat E) h j,?_⟩
  intro Y L m n u t _ p
  exact addAt (h.wk t) (unionAt (h.wk t) (r.pull t) p) p

theorem historyAt (s : Num E n) : TermAt E (history A z v n) (listOf A) :=
  (build h j r).apply s

theorem valueAt (s : Num E n) (p : Num E k) : TermAt E (read A z v n k) A :=
  use (nat E) h (historyAt h j r s) p

theorem codeAt (s : Num E n) : TermAt E (code A z v n) A :=
  valueAt h j r s (start E)

theorem digitsAt : TermAt E (digits A z v) (listOf A) :=
  let p := nat E
  funLam p h (codeAt (h.wk p.drop) (j.pull p.drop) (r.pull p.drop) p.var)

theorem digitsEq (s : Num E n) : EqAt E (call (K Counting.ℕᵢ) A (digits A z v) n)
    (code A z v n) A :=
  let p := nat E
  beta p (h.wk p.drop) (codeAt (h.wk p.drop) (j.pull p.drop) (r.pull p.drop) p.var) s

end

section
variable (h : Form E A 0) (j : TermAt E z A) (r : TermAt E v (joiner A))
include h j r

theorem nilAt (p : Num E k) : EqAt E (read A z v (K Counting.zero) k) z A := by
  let u := arrowEq (nat E) h (build h j r).beginEq p p.same
  exact u.thenEq (Script.beta (nat E) (h.wk (nat E).drop) (j.pull (nat E).drop) p)

theorem consAt (s : Num E n) (p : Num E k) :
    EqAt E (read A z v (succ n) k)
      (entry A (unionOf A v (history A z v n)) (useTail A (history A z v n)) k) A :=
  let b := historyAt h j r s
  let next := nextCourse h (unionAt h r b) b
  (arrowEq (nat E) h ((build h j r).endEq s) p p.same).thenEq (unfoldAt h next p)

theorem successorAt (s : Num E n) :
    EqAt E (code A z v (succ n)) (unionOf A v (history A z v n)) A :=
  let b := historyAt h j r s
  (consAt h j r s (start E)).thenEq (nextCourse h (unionAt h r b) b).beginEq

theorem carryAt (s : Num E n) (p : Num E k) :
    EqAt E (read A z v (succ n) (succ k)) (read A z v n k) A :=
  let b := historyAt h j r s
  (consAt h j r s (increment p)).thenEq ((nextCourse h (unionAt h r b) b).endEq p)

theorem varyAt (s : Num E m) (t : Num E n) (e : EqAt E m n (K Counting.ℕᵢ)) :
    EqAt E (code A z v m) (code A z v n) A :=
  arrowEq (nat E) h (moveAt (listForm h) (build h j r) s t e) (start E) (start E).same

end

section
abbrev SameName (E : Base X) (A a b : Obj X) :=
  Have E (Mahlo.path 0 A a b)

variable (h : Form E A 0)
include h

omit [WithComputation] in
theorem pathCong (s : TermAt E a A) (s' : TermAt E x A)
    (t : TermAt E b A) (t' : TermAt E y A)
    (e : EqAt E a x A) (g : EqAt E b y A) :
    Same E (Mahlo.path 0 A a b) (Mahlo.path 0 A x y) 0 := by
  let u := h
  let k := u.wk u.drop
  exact together u k s s' e t t' g (idForm (k.wk k.drop) (u.var.pull k.drop) k.var)

omit [WithComputation] in
theorem readSame (s : TermAt E a A) (t : TermAt E b A)
    (e : EqAt E a b A) : SameName E A a b :=
  (given (reflexive h s)).convert (pathCong h s s s t s.same e)

variable (j₀ : TermAt E z A) (r : TermAt E v (joiner A))
include j₀ r

theorem restate (s : TermAt E a A) (i : Num E m) (j : Num E n)
    (e : IsEqual E m n) (u : SameName E A a (code A z v m)) : SameName E A a (code A z v n) :=
  let b := nat E
  along (idForm (h.wk b.drop) (s.pull b.drop)
    (codeAt (h.wk b.drop) (j₀.pull b.drop) (r.pull b.drop) b.var)) i j e u

theorem respect (i : Num E m) (j : Num E n) (e : IsEqual E m n) :
    SameName E A (code A z v m) (code A z v n) :=
  restate h j₀ r (codeAt h j₀ r i) i j e (given (reflexive h (codeAt h j₀ r i)))

end

section
def identity (A z v n k : Obj X) : Obj X :=
  Mahlo.path 0 A (read A z v n k) (code A z v (minus k n))

def allTerm (A z v n : Term) : Term :=
  pi Counting.ℕᵢ fun t => identity (K A) (K z) (K v) (K n) (K t) ()

def allEntries (A z v n : Obj X) : Obj X :=
  fun p => allTerm (A p) (z p) (v p) (n p)

variable (h : Form E A 0) (j : TermAt E z A) (r : TermAt E v (joiner A))
include h j r

theorem identityAt (s : Num E n) (p : Num E k) : Form E (identity A z v n k) 0 :=
  idForm h (valueAt h j r s p) (codeAt h j r (diff p s))

theorem entriesAt (s : Num E n) : Form E (allEntries A z v n) 0 :=
  let a := nat E
  makePi a (identityAt (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) (s.pull a.drop) a.var)

theorem zeroTable (p : Num E k) : Have E (identity A z v (K Counting.zero) k) := by
  let a := start E
  have e := (nilAt h j r p).thenEq (nilAt h j r a).rev
  let z := valueAt h j r a p
  exact restate h j r z a (diff p a) (Multiple.reversePath (diff p a) a (annihilate p))
    (readSame h z (codeAt h j r a) e)

theorem header (s : Num E n) : Have E (identity A z v n (K Counting.zero)) :=
  readSame h (codeAt h j r s) (codeAt h j r (diff (start E) s))
    (varyAt h j r s (diff (start E) s) (baseDiff s).rev)

theorem item (s : Num E n) (p : Num E k) (e : Have E (allEntries A z v n)) :
    Have E (identity A z v n k) :=
  let a := nat E
  Have.atArg e a (identityAt (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) (s.pull a.drop) a.var) p

theorem skip (s : Num E n) (p : Num E k) (e : Have E (allEntries A z v n)) :
    Have E (identity A z v (succ n) (succ k)) := by
  let z := valueAt h j r s p
  let w := valueAt h j r (increment s) (increment p)
  let b := codeAt h j r (diff p s)
  let l := diff (increment p) (increment s)
  have f := (item h j r s p e).convert (pathCong h z w b b (carryAt h j r s p).rev b.same)
  exact restate h j r w (diff p s) l (Multiple.reversePath l (diff p s) (shift p s)) f

omit h j r [Book]
  [WithComputation] in
theorem afterMap {m : Y → X} (A z v n : Obj X) :
    allEntries A z v n ∘ m = allEntries (A ∘ m) (z ∘ m) (v ∘ m) (n ∘ m) := rfl

theorem nextItem (s : Num E n) (e : Have E (allEntries A z v n)) (p : Num E k) :
    Have E (identity A z v (succ n) k) := by
  let a := nat E
  let d := identityAt (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) (increment (s.pull a.drop)) a.var
  have t := e.pull a.drop
  rw [afterMap] at t
  let u := skip (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) (s.pull a.drop) a.var t
  exact splitNumber d (header h j r (increment s)) u p

theorem nextTable (s : Num E n) (e : Have E (allEntries A z v n)) :
    Have E (allEntries A z v (succ n)) := by
  let a := nat E
  let d := identityAt (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) (increment (s.pull a.drop)) a.var
  have t := e.pull a.drop
  rw [afterMap] at t
  exact abstractArg a d (nextItem (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) (s.pull a.drop) t a.var)

theorem starts : Have E (allEntries A z v (K Counting.zero)) :=
  let a := nat E
  abstractArg a (identityAt (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) (start _) a.var)
    (zeroTable (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) a.var)

theorem allAt (s : Num E n) : Have E (allEntries A z v n) := by
  let a := nat E
  let b := entriesAt (h.wk a.drop) (j.pull a.drop) (r.pull a.drop) a.var
  let d' := a.drop.comp b.drop
  exact induct (D := allEntries (A ∘ Prod.fst) (z ∘ Prod.fst) (v ∘ Prod.fst) Prod.snd) b (starts h j r)
    (nextTable (h.wk d') (j.pull d') (r.pull d') (a.var.pull b.drop) (given b.var)) s

theorem actual (s : Num E n) (p : Num E k) :
    SameName E A (read A z v n k) (code A z v (minus k n)) :=
  item h j r s p (allAt h j r s)

end

end Annotated.Layered.SmallHistory
