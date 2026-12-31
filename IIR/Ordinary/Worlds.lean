module

public import IIR.Ordinary.Interpretation

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3600
set_option maxHeartbeats 600000
namespace Annotated.Layered.Mahlo.VTree.Orchard
open Annotated.Write hiding U
open Annotated.Layered.Script Place Menu
open Annotated.Layered.Tableau (Test Coin)
open Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I A p q t u v x y z a b : Obj X}

section
/-! Every entry of the combined table comes from an original entry. -/
variable [Deep i] {H : Test X} {f : Family X}

/-- A converse to Menu.partOf with a specified predicate. -/
theorem collected (h : Form E A (i+1)) (k : Form E I i)
    (p₀ : Ready k.bind i (next A) f) (d : Test.Real E (i+1) A H)
    (b : Each k.bind i (next A) f (H.to Prod.fst)) :
    Each E i A (merge i A I f) H := by
  let g := Menu.shape h k p₀
  let x₀ := enumeration h k p₀
  intro Y L m x s t
  let t' := t.conv ((tagBeta h g.total x₀).pull s)
  let j := g.pull s
  let y := j.left t'
  let z := j.right t'
  let e := Mahlo.along s k y
  let u := b e z
  let u₀ := listing h k p₀
  let v := Script.beta j.total ((h.wk s).wk j.total.drop)
    (u₀.pull (g.unpacking.comp (s.pair g.total))) t'
  let w := tagged (h.wk s) j.total (x₀.pull s) t'
  let c := v.rev.thenEq w.rev
  exact Test.Real.transport (Test.Real.pull d s) (h.wk s) c.first c.second
    (.ofEq (h.wk s) c.first c) u

end

section
/-! Select by an object Boolean. A representable property proved on both sides carries
over to the selected entry. -/
variable {H : Test X}
variable [Layered.Fits j]

theorem pickSide (k : Form E A j) (x₀ : TermAt E x A) (y₀ : TermAt E y A)
    (v : Bool) : EqAt E (Menu.pick j A x y (Place.side v)) (if v then x else y) A := by
  let t := bit E
  let z := constant t k
  let b := x₀.conv (constBeta t (trueBit E) k).rev
  let c := y₀.conv (constBeta t (falseBit E) k).rev
  cases v
  · exact (bitBeta z b c false).conv (constBeta t (falseBit E) k)
  · exact (bitBeta z b c true).conv (constBeta t (trueBit E) k)

theorem pickEach [Deep i] (h : Form E A (i+1)) (p₀ : Ready E i A p) (q₀ : Ready E i A q)
    (d : Test.Real E (i+1) A H) (v : Each E i A p H) (w : Each E i A q H)
    (b₀ : TermAt E b (hold Write.bool)) :
    Each E i A (Menu.pick (i+1) (label i A) p q b) H := by
  let t := bit E
  let k := (tags h).total
  let z := pickAt (k.wk t.drop) (p₀.pull t.drop) (q₀.pull t.drop) t.var
  obtain ⟨_,f⟩ := eachForm (h.wk t.drop) z (Test.Real.pull d t.drop)
  refine (f.read (Mahlo.along (.refl E) t b₀)).mp (bySides f.form ?_ b₀)
  intro u
  let e := pickSide k p₀ q₀ u
  refine (f.read (Mahlo.along (.refl E) t (sideAt E u))).mpr
    (Each.part ?_ h d (Includes.same h e.first e.second e))
  cases u
  · exact w
  · exact v

end

section
/-! Combine two tables of subtrees, retaining each original entry and every
object-level property verified for both tables. -/
variable [Deep i]

theorem together (h : Form E A (i+1)) (p₀ : Ready E i A p) (q₀ : Ready E i A q) :
    ∃ c, Ready E i A c ∧ Includes E i A p c ∧ Includes E i A q c ∧
      ∀ {H : Test X}, Test.Real E (i+1) A H → Each E i A p H →
        Each E i A q H → Each E i A c H := by
  let u := (timesForm (bit E) (one E i)).level (Nat.zero_max i)
  let l := (tags h).total
  let g := project (bit u.bind) (one u.bind i) u.var
  let t := pickAt (l.wk u.drop) (p₀.pull u.drop) (q₀.pull u.drop) g
  let v := merged h u t
  refine ⟨_,v,?_,?_,?_⟩
  · let b := Registry.plus (j := i) (bit E) (trueBit E)
    let d := partOf h u t (.refl E) b
    exact (Includes.same h p₀ (t.pull (b.insert u)) (pickBeta l p₀ q₀ true).rev).chain d
  · let b := Registry.plus (j := i) (bit E) (falseBit E)
    let d := partOf h u t (.refl E) b
    exact (Includes.same h q₀ (t.pull (b.insert u)) (pickBeta l p₀ q₀ false).rev).chain d
  · intro H d s v₀
    exact collected h u t d (pickEach (h.wk u.drop) (p₀.pull u.drop) (q₀.pull u.drop)
      (Test.Real.pull d u.drop) (s.pull u.drop) (v₀.pull u.drop) g)

end

section
/-! Both directions for a singleton use only the object unit and β, without η. -/
variable [Deep i] {H : Test X}

theorem single (h : Form E A (i+1)) (x₀ : TermAt E x A) :
    Seed E i A (unary i A x) x := by
  obtain ⟨k,e⟩ := singleHit h x₀
  exact ⟨_,k,.ofEq h x₀ e.rev⟩

theorem sole (h : Form E A (i+1)) (x₀ : TermAt E x A)
    (d : Test.Real E (i+1) A H) (v : H.here E x) :
    Each E i A (unary i A x) H := by
  intro Y L m a r a₀
  let t := one L i
  let f := funLam t (h.wk r) (x₀.pull (r.comp t.drop))
  let j := a₀.conv (tagBeta (h.wk r) t f)
  let e := (tagged (h.wk r) t f j).thenEq (Script.beta t (h.wk (r.comp t.drop))
    (x₀.pull (r.comp t.drop)) j)
  exact Test.Real.transport (Test.Real.pull d r) (h.wk r)
    e.second e.first (.ofEq (h.wk r) e.second e.rev) (Test.Real.further d x₀ v r)

end

section
variable [Recipes] [WithTrees] [Deep i]

section
/-! For a given small list p, reaches asks only that each child occur on p. The small
index domain may vary from list to list. -/
def reaches (i : Nat) (F p : Obj X) : Test X :=
  ⟨fun L m y =>
    ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃a : Obj Z⦄,
      Arrow K L n → TermAt K a (Ix i (F ∘ m) y ∘ n) →
      Seed K i (Name i (F ∘ m ∘ n)) (p ∘ m ∘ n) (below i (F ∘ m ∘ n) (y ∘ n) a)⟩

theorem son (h : Form E F (i+1)) (x₀ : TermAt E x (Name i F))
    (a₀ : TermAt E a (Ix i F x)) : TermAt E (below i F x a) (Name i F) :=
  use (size h x₀) (names h) (children h x₀) a₀

theorem test (h : Form E F (i+1)) (p₀ : Ready E i (Name i F) p) :
    Test.Real E (i+1) (Name i F) (reaches i F p) := by
  intro Y L m y r y₀
  let z := size (h.wk r) y₀
  let b := h.wk (r.comp z.drop)
  let v := son b (y₀.pull z.drop) z.var
  let t := seedForm (names b) (p₀.pull (r.comp z.drop)) v
  exact Say.each z t (Nat.le_succ i)

theorem widen (h : Form E F (i+1)) (x₀ : TermAt E x (Name i F))
    (b : Includes E i (Name i F) p q) (v : (reaches i F p).here E x) :
    (reaches i F q).here E x := by
  intro Y L m a r a₀
  exact (v r a₀).enlarge (names (h.wk r)) (son (h.wk r) (x₀.pull r) a₀) (b.pull r)

end

section
/-! Package the table of addresses for a name and its descendants as a predicate to
which the original induction rule applies. -/
abbrev Closed (E : Base X) (i : Nat) (F p : Obj X) :=
  Each E i (Name i F) p (reaches i F p)

def saved (i : Nat) (F : Obj X) : Guard.Property X :=
  fun L m y => ∃ p, Ready L i (Name i (F ∘ m)) p ∧
    Seed L i (Name i (F ∘ m)) p y ∧ Closed L i (F ∘ m) p

theorem save (h : Form E F (i+1)) (x₀ : TermAt E x (Name i F)) :
    Say E (i+1) (fun L m => saved i F L m (x ∘ m)) := by
  let g := (tags (names h)).total
  let t := h.wk g.drop
  let w := names t
  let k := seedForm w g.var (x₀.pull g.drop)
  let c := eachForm w g.var (test t g.var)
  refine (Say.reply g (k.pair c) (Nat.le_refl _)).congr ?_
  intro Y L m r
  exact Iff.rfl

theorem run (h : Form E F (i+1)) :
    Say (names h).bind (i+1) (Guard.asks (saved i F)) := by
  refine (save (h.wk (names h).drop) (names h).var).congr ?_
  intro Y L m r
  exact Iff.rfl

theorem subset (h : Form E F (i+1)) (p₀ : Ready E i (Name i F) p)
    (b : Includes E i (Name i F) p q) (c : Closed E i F p) :
    Each E i (Name i F) p (reaches i F q) := by
  intro Y L m a r a₀
  let g := h.wk r
  exact widen g (itemAt (names g) (p₀.pull r) a₀) (b.pull r) (c r a₀)

end

section
variable {f : Family X}

section
/-! A generic child index supplies all the child tables at once. Combining them
preserves closure under children. -/
omit [WithTrees] [Deep i] in
theorem reachesTo (i : Nat) (F p : Obj X) (m : Y → X) :
    (reaches i F p).to m = reaches i (F ∘ m) (p ∘ m) := rfl

omit [WithTrees] [Deep i] [Book] in
theorem moveName (i : Nat) (F : Obj X) (m : Y → X) :
    Name i F ∘ m = Name i (F ∘ m) := rfl

theorem allClosed (h : Form E F (i+1)) (k : Form E I i)
    (s : Ready k.bind i (next (Name i F)) f) (c : Closed k.bind i (next F) f) :
    Closed E i F (merge i (Name i F) I f) := by
  let a := names h
  let w := merged a k s
  have e : Includes k.bind i (Name i F ∘ Prod.fst) f (merge i (Name i F) I f ∘ Prod.fst) :=
    partOf a k s k.drop k.var
  refine collected a k s (test h w) ?_
  rw [reachesTo,←show (Name i F ∘ Prod.fst) = next (Name i F) from rfl,moveName]
  unfold next at s
  rw [moveName] at s e
  exact subset (h.wk k.drop) s e c

theorem addRoot (h : Form E F (i+1)) (x₀ : TermAt E x (Name i F))
    (p₀ : Ready E i (Name i F) p) (c : Closed E i F p)
    (u : (reaches i F p).here E x) : saved i F E id x := by
  unfold saved
  rw [Function.comp_id]
  let a := names h
  let z := singleAt a x₀
  obtain ⟨q,q₀,b,e,d⟩ := together a z p₀
  have t : Seed E i (Name i F) q x := (single a x₀).enlarge a x₀ b
  have r := sole a x₀ (test h q₀) (widen h x₀ e u)
  exact ⟨q,q₀,t,d (test h q₀) r (subset h p₀ e c)⟩

end

section
/-! At a given name, add its root and take the dependent sum of the lists supplied at
the generic child. -/
theorem branchStep (h : Form E F (i+1)) (x₀ : TermAt E x (Name i F))
    (s : Ready (size h x₀).bind i (next (Name i F)) f)
    (c : Closed (size h x₀).bind i (next F) f)
    (h₀ : Seed (size h x₀).bind i (Name i (next F)) f
      (below i (next F) (next x) Prod.snd)) : saved i F E id x := by
  let a := names h
  let b := size h x₀
  refine addRoot h x₀ (merged a b s) (allClosed h b s c) ?_
  intro Y L m z r z₀
  let z₁ := Mahlo.along r b z₀
  let u := h₀.pull z₁
  let t := h.wk r
  let k := x₀.pull r
  have e : Includes L i (Name i F ∘ m) (f ∘ (fun y => (m y,z y)))
      (merge i (Name i F) (Ix i F x) f ∘ m) := partOf a b s r z₀
  rw [moveName] at e
  rw [moveName] at u
  exact u.enlarge (names t) (son t k z₀) e

end

end

section
/-! A small table contains the specified root and gives an address and object path for
each immediate child of an entry. This avoids both a path from a reconstructed tree to
the original and any use of an effective level for a higher output. -/
theorem directory (h : Form E F (i+1)) (x₀ : TermAt E x (Name i F)) :
    ∃ p, Ready E i (Name i F) p ∧ Seed E i (Name i F) p x ∧ Closed E i F p := by
  have j : saved i F E id x := by
    refine Guard.infer (T:=saved i F) h (run h) x₀ ?_
    intro Y L m y r y₀ ih
    let t := h.wk r
    let k := size t y₀
    obtain ⟨f,s,u,c⟩ := ih k.drop k.var
    have l : Ready k.bind i (next (Name i (F ∘ m))) f := by
      unfold next
      rw [moveName]
      exact s
    have v := branchStep t y₀ l c u
    unfold saved at v
    rw [Function.comp_id] at v
    exact v
  unfold saved at j
  rwa [Function.comp_id] at j

end

section
/-! Take the small dependent sum of name addresses and their edge addresses. Each pair
yields the entire original guard. -/
def roster (i : Nat) (F p : Obj X) := classOf i (Name i F) p
def owner (i : Nat) (F p a : Obj X) := item i (Name i F) p a

def lanes (i : Nat) (F p : Obj X) :=
  Ix i (next F) (owner i (next F) (next p) Prod.snd)
def edges (i : Nat) (F p : Obj X) :=
  sumOf i (roster i F p) (funOf (roster i F p) (hold (U i)) (lanes i F p))
def light (i : Nat) (F p a b : Obj X) :=
  call (Ix i F (owner i F p a)) F (gate i F (owner i F p a)) b
def sample (i : Nat) (F p : Obj X) : Obj ((X × Word) × Word) :=
  light i (again F) (again p) (next Prod.snd) Prod.snd
def lamps (i : Nat) (F p : Obj X) :=
  ObjectTrees.flatten i (edges i F p) F (roster i F p) (lanes i F p) (sample i F p)

variable (h : Form E F (i+1)) (p₀ : Ready E i (Name i F) p)
include h p₀

theorem small : Form E (roster i F p) i := arity (names h) p₀

theorem listed (a₀ : TermAt E a (roster i F p)) :
    TermAt E (owner i F p a) (Name i F) := itemAt (names h) p₀ a₀

theorem packet : ObjectTrees.Pairing E i (edges i F p) (roster i F p) (lanes i F p) := by
  let u := small h p₀
  let t : Ready u.bind i (Name i (F ∘ Prod.fst)) (p ∘ Prod.fst) := p₀.pull u.drop
  let d := size (h.wk u.drop) (listed (h.wk u.drop) t u.var)
  let b := (sumForm u (chooseType u d)).level (Nat.max_self _)
  exact ⟨b,u,d,b.same⟩

theorem attend (a₀ : TermAt E a (roster i F p))
    (b₀ : TermAt E b (Ix i F (owner i F p a))) : TermAt E (light i F p a b) F :=
  let u := listed h p₀ a₀
  use (size h u) h (gates h u) b₀

end

end

end Annotated.Layered.Mahlo.VTree.Orchard
