module

public import IIR.Sites.Preservation

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
/-! Unfold any well-typed proposition code by one step. Only the recursive reading
requires elimination of object identity. -/
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def formula (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  Place.right (values i F M D) x

def content (i : Nat) (M : Room X) (o : Obj X) : Place.Row X := fun q v => fibre (M.pt q) i (o q) v

omit [Recipes] [WithTrees] in
theorem typed [Layered.Fits i] (s : Site E i M) (p : TermAt E f (family i M.pt)) :
    Place.Fits E M i (content i M f) := by
  intro Y L m u r h
  exact mapType (s.points.wk r) (p.pull r) h

omit [Recipes] [WithTrees] in
theorem equalWords [Layered.Fits i] (s : Site E i M) (p : TermAt E f (family i M.pt)) (h : EqAt E f g (family i M.pt)) (w₀ : Here E M w) :
    Has E (Place.right (words i M) f) w ↔ Has E (Place.right (words i M) g) w := by
  refine s.edit (typed s p) (typed s (h.right (famTy s.points) p)) w₀ ?_
  intro Y L m u r h₀
  exact arrowEq (s.points.wk r) (univ L i) (h.pull r) h₀ h₀.same

omit [Recipes] [WithTrees] in
theorem readingAt [Layered.Fits i] (s : Site E i M) (k : Fixed E M i P)
    (p : TermAt E f (family i M.pt)) (e : EqAt E f (funOf M.pt (hold (U i)) (Registry.column P)) (family i M.pt))
    (w₀ : Here E M w) : Has E (Place.right (words i M) f) w ↔ Has E P w := by
  refine Iff.trans ?_ (k.reflectAt s w₀)
  refine s.edit (typed s p) k.typed w₀ ?_
  intro Y L m v r v₀
  let v₁ := s.pull r
  exact (arrowEq v₁.points (univ L i) (e.pull r) v₀ v₀.same).thenEq
    (letType v₁.points (Registry.inside v₁ (k.typed.pull r)) v₀)

variable (s : Sense E i i F M D)
include s

theorem fixed [Deep i] (x₀ : TermAt E x (Name i F)) :
    Fixed E M i (formula i F M D x) :=
  (decode s).light (GeneralIIR.Tight.Section.Arrow.refl _) x₀

omit [Recipes] [WithTrees] s in
theorem transport [Deep i] {G : Grid X} {A : Obj X} (h : Sense E i i A M G)
    (x₀ : TermAt E x A) (z₀ : TermAt E z A)
    (w₀ : Here E M w) (e₀ : Able E (ObjectTrees.equate (i+1) A x z)) :
    Has E (Place.right G x) w ↔ Has E (Place.right G z) w := by
  let k := h.syntaxTy
  let d := (h.light k.drop k.var).typed.use (w₀.pull k.drop)
  exact ObjectTrees.bothPaths k d x₀ z₀ e₀

theorem linked [Deep i] (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E M w) (e₀ : Able E (ObjectTrees.equate (i+1) (Name i F) x z)) :
    Has E (formula i F M D x) w ↔ Has E (formula i F M D z) w :=
  transport (decode s) x₀ z₀ w₀ e₀

theorem expand [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D x) w ↔ Has E (clause i F M D x) w := by
  let p := spine s.syntaxTy
  let z₀ := p.reconstruction x₀
  let k := result s (size s.syntaxTy x₀) (gates s.syntaxTy x₀) (nestedAt s x₀)
  let q := use s.namesTy (famTy s.site.points) (interpretAt s) z₀
  let a := use s.namesTy (famTy s.site.points) (interpretAt s) x₀
  refine (transport (localWords s.site) q a w₀
    (p.foldPath (famTy s.site.points) (step s) x₀)).symm.trans ?_
  exact readingAt s.site k q (foldBeta s (p.heading x₀) (p.familyBelow x₀)) w₀

end

section
/-! Both elimination and introduction for one layer quantify over future positions and
the branches available there. -/
variable [Book] [Recipes] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
variable {G H G' H' : Grid X}

def Reject (E : Base X) (M : Room X) (I : Obj X) (G H : Grid X) (w : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v a : Obj Y⦄,
    Arrow L E m → Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L a (I ∘ m) → Has L (Place.right (G ∘ m) a) v →
    Has L (Place.right (H ∘ m) a) v → Halt L (M.to m) v

def lineOf (i : Nat) (M : Room X) (G H : Grid X) : Grid X :=
  fun q u => Place.no M (both i (Place.right G (hold u)) (Place.right H (hold u))) q

omit [Recipes] in
theorem blanks [Layered.Fits i] (s : Site E i M) (p : Batch E M i i I G) (t : Batch E M i i I H) :
    Batch E M i i I (lineOf i M G H) := by
  refine ⟨p.size,?_⟩
  intro Y L m a r a₀
  let u := s.pull r
  let b := u.meetAt (p.item r a₀) (t.item r a₀)
  exact (u.negative b.typed b.move).levelAt (Nat.max_self _)

omit [Recipes] in
theorem criterion [Layered.Fits i] (s : Site E i M) (p : Batch E M i i I G)
    (t : Batch E M i i I H) (w₀ : Here E M w) :
    Has E (gather I (lineOf i M G H)) w ↔ Reject E M I G H w := by
  let b := blanks s p t
  constructor
  · intro z Y L m v a r v₀ j a₀ y u
    let p₀ := p.item r a₀
    let q₀ := t.item r a₀
    let g := (s.pull r).meetAt p₀ q₀
    let k := (b.pull r).apply (w₀.pull r) (z.pull r) a₀
    exact (s.pull r).refute g.typed (w₀.pull r) k v₀ j ((paired p₀ q₀ v₀).mpr ⟨y,u⟩)
  · intro h
    refine b.bring w₀ ?_
    intro Y L m a r a₀
    let p₀ := p.item r a₀
    let q₀ := t.item r a₀
    let g := (s.pull r).meetAt p₀ q₀
    refine (s.pull r).dismiss g.typed (w₀.pull r) ?_
    intro Z K n v u v₀ j z
    have y := (paired (p₀.pull u) (q₀.pull u) v₀).mp z
    exact h (r.comp u) v₀ j (a₀.pull u) y.1 y.2

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Interpret a given guard without requiring it to start syntactically with a
constructor. -/
variable {G H G' H' : Grid X}

def SameGrid (E : Base X) (M : Room X) (I : Obj X) (G H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v a : Obj Y⦄,
    Arrow L E m → Here L (M.to m) v → TermAt L a (I ∘ m) →
    (Has L (Place.right (G ∘ m) a) v ↔ Has L (Place.right (H ∘ m) a) v)

omit [Recipes] [WithTrees] in
theorem Reject.change {J : Obj X} (h : Same E I J i) (g : SameGrid E M J G G')
    (p : SameGrid E M J H H') : Reject E M I G H w ↔ Reject E M J G' H' w := by
  constructor
  · intro q Y L m v a r v₀ j a₀ y z
    exact q r v₀ j (a₀.conv (h.pull r).rev) ((g r v₀ a₀).mpr y) ((p r v₀ a₀).mpr z)
  · intro q Y L m v a r v₀ j a₀ y z
    let b := a₀.conv (h.pull r)
    exact q r v₀ j b ((g r v₀ b).mp y) ((p r v₀ b).mp z)

omit [Recipes] [WithTrees] in
theorem sameAfter [Deep i] {J A : Obj X} {b : Obj X}
    (k : Form E I i) (h : Form E J (i+1)) (u : Site E i M)
    (f₀ : TermAt E f (line J (family i M.pt)))
    (hA : Same E A (Registry.pad i (i+1) I) (i+1))
    (b₀ : TermAt E b (line A J)) :
    SameGrid E M I (hi (words i M) I (family i M.pt)
      (restrict i (i+1) I (family i M.pt) (Canopy.chain A J (family i M.pt) f b)))
      (hi (hi (words i M) J (family i M.pt) f) I J (restrict i (i+1) I J b)) := by
  intro Y L m v a r v₀ a₀
  let z := k.wk r
  let t := u.pull r
  let l := h.wk r
  let e := hA.pull r
  let c := e.first
  let h₀ := famTy t.points
  let d := f₀.pull r
  let g := b₀.pull r
  let p := compose c l h₀ d g
  let y := Registry.plus (j := i+1) z a₀
  let g' := g.conv (funEq c e l.same)
  let p' := p.conv (funEq c e h₀.same)
  let u₀ := y.conv e.rev
  let a₁ := use z l (restrictAt z l g') a₀
  let eq := (restrictBeta z l g' a₀).thenEq (arrowAlong e.rev l.same g'.same y.same)
  let bet := (((restrictBeta z h₀ p' a₀).thenEq
    (arrowAlong e.rev h₀.same p'.same y.same)).thenEq (composeBeta c l h₀ d g u₀)).thenEq
    (arrowEq l h₀ d.same a₁ eq).rev
  exact equalWords t (use z h₀ (restrictAt z h₀ p') a₀) bet v₀

variable (s : Sense E i i F M D)
include s

theorem descend [Deep i] (x₀ : TermAt E x (Name i F)) :
    SameGrid E M (Ix i F x) (hi (words i M) (Ix i F x) (family i M.pt) (nested i F M D x))
      (hi (values i F M D) (Ix i F x) (Name i F) (child i F x)) := by
  exact sameAfter (size s.syntaxTy x₀) s.namesTy s.site (interpretAt s)
    (spanBeta s.syntaxTy ((spine s.syntaxTy).heading x₀)) ((spine s.syntaxTy).familyBelow x₀)

theorem casesOf [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D x) w ↔
      Reject E M (Ix i F x) (lantern i F D x) (hi (values i F M D) (Ix i F x) (Name i F) (child i F x)) w := by
  let z := size s.syntaxTy x₀
  let t := (localWords s.site).guards z (nestedAt s x₀)
  refine (expand s x₀ w₀).trans ((criterion s.site (s.lights x₀) t w₀).trans ?_)
  exact Reject.change z.same (fun {_ _ _ _ _} _ _ _ => Iff.rfl) (descend s x₀)

end

section
/-! Each small family determines a proposition. At every reachable position the atom
and its corresponding subformula cannot hold together. -/
omit [Recipes] [WithTrees] in
theorem congruent {A J : Obj X} (s : Sense E i i F M D) (h : Form E J i)
    (j : Same E A J i) (a₀ : TermAt E f (line J F)) (b₀ : TermAt E g (line J F))
    (p : EqAt E f g (line J F)) : SameGrid E M J (hi D A F f) (hi D J F g) := by
  intro Y L m v u r v₀ u₀
  let t := s.pull r
  let l := h.wk r
  let A := t.syntaxTy
  let q := (j.pull r).rev
  let d := arrowAlong q A.same (a₀.pull r).same u₀.same
  let e := t.guardEq d.second (use l A (b₀.pull r) u₀)
    (d.rev.thenEq (arrowEq l A (p.pull r) u₀ u₀.same)) v₀
  exact ⟨fun r => r.byEq e,fun r => r.byEq e.rev⟩

variable (s : Sense E i i F M D)
include s

theorem nodeRule [Deep i] (k : Form E I i) (p : TermAt E f (line I F))
    (u : TermAt E g (line I (Name i F))) (w₀ : Here E M w) :
    Has E (formula i F M D (node i F I f g)) w ↔
      Reject E M I (hi D I F f) (hi (values i F M D) I (Name i F) g) w := by
  let h := s.syntaxTy
  let z₀ := make h k p u
  let e := sizeBeta h k p u
  let u₀ := size h z₀
  let t₀ := (gates h z₀).conv (funEq u₀ e h.same)
  let t₁ := (children h z₀).conv (funEq u₀ e s.namesTy.same)
  exact (casesOf s z₀ w₀).trans (Reject.change e
    (congruent s k e t₀ p (gatesBeta h k p u))
    (congruent (decode s) k e t₁ u (childBeta h k p u)))

end

section
/-! The empty name denotes truth. A single branch denies the conjunction of an atom
with a given proposition. -/
def denyBoth (i : Nat) (F f x : Obj X) :=
  node i F (hold (unit i)) (funOf (hold (unit i)) F (next f))
    (funOf (hold (unit i)) (Name i F) (next x))

omit [Recipes] [WithTrees] in
theorem ignoreAt {A B b : Obj X} {j l : Nat} (h : Form E A j) (v : Form E B l)
    (p : TermAt E b B) : TermAt E (funOf A B (next b)) (line A B) :=
  funLam h v (p.pull h.drop)

theorem pairAt [Deep i] (h : Form E F (i+1)) (p : TermAt E f F) (u : TermAt E x (Name i F)) :
    TermAt E (denyBoth i F f x) (Name i F) :=
  make h (one E i) (ignoreAt (one E i) h p) (ignoreAt (one E i) (names h) u)

variable (s : Sense E i i F M D)
include s

theorem trueAt [BottomRoom] [Deep i] (w₀ : Here E M w) : Has E (formula i F M D (vacant i F)) w := by
  apply (casesOf s (vacantAt s.syntaxTy) w₀).mpr
  intro Y L m v a r v₀ _ a₀ _ _
  exact impossible (s.site.bottom r v₀) (a₀.conv ((vacantIndex s).pull r))

omit [Recipes] [WithTrees] in
theorem known [Layered.Fits i] {o : Obj X} (p : TermAt E f F) (a₀ : TermAt E a (hold (unit i)))
    (w₀ : Here E M o) :
    Has E (Place.right (hi D (hold (unit i)) F (funOf (hold (unit i)) F (next f))) a) o ↔ Has E (Place.right D f) o := by
  let k := one E i
  let t := use k s.syntaxTy (ignoreAt k s.syntaxTy p) a₀
  let e := s.guardEq t p (Script.beta k (s.syntaxTy.wk k.drop) (p.pull k.drop) a₀) w₀
  exact ⟨fun r => r.byEq e,fun r => r.byEq e.rev⟩

theorem single [Deep i] (p : TermAt E f F) (u : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D (denyBoth i F f x)) w ↔
      Has E (Place.no M (both i (Place.right D f) (formula i F M D x))) w := by
  let k := one E i
  let d := decode s
  let P := s.light (GeneralIIR.Tight.Section.Arrow.refl _) p
  let Q := fixed s u
  let z := (s.site.meetAt P Q).typed
  refine (nodeRule s k (ignoreAt k s.syntaxTy p) (ignoreAt k s.namesTy u) w₀).trans ?_
  constructor
  · intro r
    refine s.site.dismiss z w₀ ?_
    intro Y L m v e v₀ j c
    have a := (paired (P.pull e) (Q.pull e) v₀).mp c
    let y := Script.sole L i
    exact r e v₀ j y ((known (s.pull e) (p.pull e) y v₀).mpr a.1)
      ((known (d.pull e) (u.pull e) y v₀).mpr a.2)
  · intro r Y L m v a e v₀ j a₀ c₁ c₂
    have y := (known (s.pull e) (p.pull e) a₀ v₀).mp c₁
    have t := (known (d.pull e) (u.pull e) a₀ v₀).mp c₂
    exact (s.site.pull e).refute (z.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (P.pull e) (Q.pull e) v₀).mpr ⟨y,t⟩)

end

section
/-! Recompute pointwise after substitution, preserving the interpretation at every
position. -/
omit [Recipes] [Book] [WithTrees] in
theorem ruleMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    rule i F M D ∘ m = rule i (F ∘ m) (M.to m) (D ∘ m) := by
  funext q a b t
  unfold rule
  simp only [Function.comp_apply]
  exact coincident i M D (m q) q rfl rfl rfl rfl rfl rfl rfl rfl

omit [Book] [WithTrees] in
theorem moveFold (i : Nat) (A B V : Obj X) (g : ObjectTrees.Handler X) (m : Y → X) :
    Canopy.iterate i i A B V g ∘ m =
      Canopy.iterate i i (A ∘ m) (B ∘ m) (V ∘ m) (g ∘ m) := rfl

omit [Book] [WithTrees] in
theorem interpretMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    interpret i F M D ∘ m = interpret i (F ∘ m) (M.to m) (D ∘ m) := by
  unfold interpret
  rw [moveFold, ruleMove]
  rfl

omit [Book] [WithTrees] in
theorem valueMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    values i F M D ∘ m = values i (F ∘ m) (M.to m) (D ∘ m) := by
  unfold values
  rw [← interpretMove]
  rfl

omit [Book] [WithTrees] in
theorem move (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) (m : Y → X) :
    formula i F M D x ∘ m =
      formula i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) := by
  unfold formula
  rw [← valueMove]
  rfl

omit [WithTrees] in
theorem emptyMove (i : Nat) (F : Obj X) (m : Y → X) :
    vacant i F ∘ m = vacant i (F ∘ m) := by cases i <;> rfl

theorem trueEverywhere [Deep i] [BottomRoom] (s : Sense E i i F M D) :
    Everywhere E M (formula i F M D (vacant i F)) := by
  intro Y L m v r v₀
  rw [move,emptyMove]
  exact trueAt (s.pull r) v₀

end

section
/-! A constantly true guard expresses negation. Taking the empty name for the
subformula gives the denial of an atom. -/
omit [Recipes] [WithTrees] in
theorem onLeft [Layered.Fits i] (s : Site E i M) (p : Fixed E M i P) (u : Fixed E M i Q)
    (k : Everywhere E M P) (w₀ : Here E M w) :
    Has E (Place.no M (both i P Q)) w ↔ Has E (Place.no M Q) w := by
  let b := s.meetAt p u
  constructor
  · intro r
    refine s.dismiss u.typed w₀ ?_
    intro Y L m v e v₀ j x
    exact (s.pull e).refute (b.typed.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (p.pull e) (u.pull e) v₀).mpr ⟨k e v₀,x⟩)
  · intro r
    refine s.dismiss b.typed w₀ ?_
    intro Y L m v e v₀ j x
    exact (s.pull e).refute (u.typed.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (p.pull e) (u.pull e) v₀).mp x).2

omit [Recipes] [WithTrees] in
theorem onRight [Layered.Fits i] (s : Site E i M) (p : Fixed E M i P) (u : Fixed E M i Q)
    (k : Everywhere E M Q) (w₀ : Here E M w) :
    Has E (Place.no M (both i P Q)) w ↔ Has E (Place.no M P) w := by
  let b := s.meetAt p u
  constructor
  · intro r
    refine s.dismiss p.typed w₀ ?_
    intro Y L m v e v₀ j x
    exact (s.pull e).refute (b.typed.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (p.pull e) (u.pull e) v₀).mpr ⟨x,k e v₀⟩)
  · intro r
    refine s.dismiss b.typed w₀ ?_
    intro Y L m v e v₀ j x
    exact (s.pull e).refute (p.typed.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (p.pull e) (u.pull e) v₀).mp x).1

def negate (i : Nat) (F t x : Obj X) := denyBoth i F t x
def counter (i : Nat) (F f : Obj X) := denyBoth i F f (vacant i F)
def atomic (i : Nat) (F t f : Obj X) := negate i F t (counter i F f)

variable (s : Sense E i i F M D)
include s

theorem rejectAtom [BottomRoom] [Deep i] (h : TermAt E f F) (w₀ : Here E M w) :
    Has E (formula i F M D (counter i F f)) w ↔
      Has E (Place.no M (Place.right D f)) w := by
  let x₀ := vacantAt s.syntaxTy
  exact (single s h x₀ w₀).trans (onRight s.site (s.light (GeneralIIR.Tight.Section.Arrow.refl _) h) (fixed s x₀)
    (trueEverywhere s) w₀)

theorem negative [Deep i] (p : Lit E F M D t) (u : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D (negate i F t x)) w ↔
      Has E (Place.no M (formula i F M D x)) w :=
  (single s p.typed u w₀).trans
    (onLeft s.site (s.light (GeneralIIR.Tight.Section.Arrow.refl _) p.typed) (fixed s u) p.on w₀)

end

section
/-! Double denial recovers a stable atom. The atomic language of the projection
includes a constantly true atom. -/
omit [WithTrees] in
theorem counterMove (i : Nat) (F f : Obj X) (m : Y → X) :
    counter i F f ∘ m = counter i (F ∘ m) (f ∘ m) := by
  unfold counter
  rw [← emptyMove]
  rfl

omit [Book] [WithTrees] in
theorem negateMove (i : Nat) (F t x : Obj X) (m : Y → X) :
    negate i F t x ∘ m = negate i (F ∘ m) (t ∘ m) (x ∘ m) := rfl

theorem negateAt [Deep i] (h : Form E F (i+1)) (p : TermAt E t F) (x₀ : TermAt E x (Name i F)) :
    TermAt E (negate i F t x) (Name i F) := pairAt h p x₀

theorem counterAt [BottomRoom] [Deep i] (h : Form E F (i+1)) (p : TermAt E f F) :
    TermAt E (counter i F f) (Name i F) := pairAt h p (vacantAt h)

theorem atomAt [BottomRoom] [Deep i] (h : Form E F (i+1)) (p : TermAt E t F) (u : TermAt E f F) :
    TermAt E (atomic i F t f) (Name i F) := negateAt h p (counterAt h u)

variable (s : Sense E i i F M D)
include s

theorem atom [BottomRoom] [Deep i] (p : Lit E F M D t) (u : TermAt E f F) (w₀ : Here E M w) :
    Has E (formula i F M D (atomic i F t f)) w ↔ Has E (Place.right D f) w := by
  let k := counterAt s.syntaxTy u
  let c := s.light (GeneralIIR.Tight.Section.Arrow.refl E) u
  refine (negative s p k w₀).trans (Iff.trans ?_ (c.reflectAt s.site w₀))
  refine s.site.exchange (fixed s k).typed (s.site.fitsNo c.typed) w₀ ?_
  intro Y L m v r v₀
  rw [move,counterMove]
  exact rejectAtom (s.pull r) (u.pull r) v₀

omit [Recipes] [WithTrees] s in
theorem litAlong [Layered.Fits i] (u : View E i i M N π) :
    Lit E (family i M.pt) N (forwards N π (words i M)) (bright i M) := by
  let b := alwaysOn u.source
  refine ⟨b.typed,?_⟩
  intro Y L m v r v₀
  exact (u.pull r).inject ((localWords u.source).light r (b.typed.pull r)) v₀
    (b.on r ((u.pull r).old v₀))

end

section
/-! Form a universal code over any small family of indices. Eliminate double denial by
stability of the subformula at each index. -/
def opposites (i : Nat) (F t I g : Obj X) :=
  funOf I (Name i F) (negate i (next F) (next t) (call (next I) (next (Name i F)) (next g) Prod.snd))

def universal (i : Nat) (F t I g : Obj X) :=
  plainFamily i F t I (opposites i F t I g)

variable (h : Form E F (i+1)) (u : TermAt E t F) (k : Form E I i)
    (b₀ : TermAt E g (line I (Name i F)))
include h u k b₀
theorem bodyAt [Deep i] : TermAt k.bind (negate i (next F) (next t) (call (next I) (next (Name i F)) (next g) Prod.snd))
    (next (Name i F)) :=
  let r := k.drop
  negateAt (h.wk r) (u.pull r) (use (k.wk r) ((names h).wk r) (b₀.pull r) k.var)

theorem oppositesAt [Deep i] : TermAt E (opposites i F t I g) (line I (Name i F)) :=
  funLam k (names h) (bodyAt h u k b₀)

theorem opposite [Deep i] (a₀ : TermAt E a I) :
    EqAt E (call I (Name i F) (opposites i F t I g) a) (negate i F t (call I (Name i F) g a)) (Name i F) :=
  Script.beta k ((names h).wk k.drop) (bodyAt h u k b₀) a₀

theorem universalAt [Deep i] : TermAt E (universal i F t I g) (Name i F) :=
  make h k (ignoreAt k h u) (oppositesAt h u k b₀)
omit h u k b₀

variable (s : Sense E i i F M D) (p : Lit E F M D t)
include s p k b₀

theorem flipped [Deep i] (a₀ : TermAt E a I) (w₀ : Here E M w) :
    Has E (formula i F M D (call I (Name i F) (opposites i F t I g) a)) w ↔
      Has E (Place.no M (formula i F M D (call I (Name i F) g a))) w := by
  let z := s.syntaxTy
  let v := use k s.namesTy b₀ a₀
  let f := use k s.namesTy (oppositesAt z p.typed k b₀) a₀
  let e := (decode s).guardEq f (negateAt z p.typed v) (opposite z p.typed k b₀ a₀) w₀
  exact Iff.trans ⟨fun r => r.byEq e,fun r => r.byEq e.rev⟩ (negative s p v w₀)

omit s p k b₀ [Book] [WithTrees] in
theorem substituted (m : Y → X) :
    opposites i F t I g ∘ m = opposites i (F ∘ m) (t ∘ m) (I ∘ m) (g ∘ m) := rfl

omit [Recipes] s p k b₀ [Book] [WithTrees] in
theorem noMove (M : Room X) (P : Place.Row X) (m : Y → X) :
    Place.no M P ∘ m = Place.no (M.to m) (P ∘ m) := rfl

omit [Recipes] s p k b₀ [Book] [WithTrees] in
theorem actMove (A B f a : Obj X) (m : Y → X) :
    call A B f a ∘ m = call (A ∘ m) (B ∘ m) (f ∘ m) (a ∘ m) := rfl

theorem inverted [Deep i] (a₀ : TermAt E a I) (w₀ : Here E M w) :
    Has E (Place.no M (formula i F M D (call I (Name i F) (opposites i F t I g) a))) w ↔
      Has E (formula i F M D (call I (Name i F) g a)) w := by
  let z := fixed s (use k s.namesTy b₀ a₀)
  let d := fixed s (use k s.namesTy (oppositesAt s.syntaxTy p.typed k b₀) a₀)
  refine Iff.trans (s.site.exchange d.typed (s.site.fitsNo z.typed) w₀ ?_) (z.reflectAt s.site w₀)
  intro Y L m v r v₀
  rw [move, noMove, move, actMove, substituted, actMove]
  exact flipped (k.wk r) (b₀.pull r) (s.pull r) (p.pull r) (a₀.pull r) v₀

end

end

end Mahlo.VTree.Guard
end Annotated.Layered
