module

public import IIR.Tests.Indices

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}

section
/-! State the three semantic laws for reinterpreting a fixed family of guard codes at
any higher level of positions. -/
structure Laws (E : Base X) (i j : Nat) (F t : Obj X) (M : Room X) (D : Grid X) : Prop where
  origin : ∃ N G, Sense E i i F N G ∧ Lit E F N G t
  target : Sense E i j (Name i F) M D
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x w : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) (negate i (F ∘ m) (t ∘ m) x)) w ↔
      Has L (Place.no (M.to m) (Place.right (D ∘ m) x)) w)
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) (conjoin i (F ∘ m) (t ∘ m) x y)) w ↔
      Has L (Place.right (D ∘ m) x) w ∧ Has L (Place.right (D ∘ m) y) w)
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f w : Obj Y}, Arrow L E m →
    Form L I i → TermAt L f (line I (Name i (F ∘ m))) → Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) (universal i (F ∘ m) (t ∘ m) I f)) w ↔
      Has L (gather I (hi (D ∘ m) I (Name i (F ∘ m)) f)) w)

omit [WithTrees] in
theorem Laws.pull (s : Laws E i j F t M D) (r : Arrow L E m) :
    Laws L i j (F ∘ m) (t ∘ m) (M.to m) (D ∘ m) := by
  obtain ⟨N,G,h,k⟩ := s.origin
  exact ⟨⟨_,_,h.pull r,k.pull r⟩,s.target.pull r,
    fun l => s.deny (r.comp l),fun l => s.meet (r.comp l),fun l => s.each (r.comp l)⟩

theorem original [Deep i] (s : Sense E i i F M D) (h : Lit E F M D t) :
    Laws E i i F t M (values i F M D) := by
  refine ⟨⟨M,D,s,h⟩,decode s,?_,?_,?_⟩
  · intro Y L m x w r x₀ w₀
    rw [valueMove]
    exact negative (s.pull r) (h.pull r) x₀ w₀
  · intro Y L m x y w r x₀ y₀ w₀
    rw [valueMove]
    exact joined (s.pull r) x₀ y₀ (h.pull r) w₀
  · intro Y L m I f w r f₀ t₀ w₀
    rw [valueMove]
    exact every (s.pull r) (h.pull r) f₀ t₀ w₀

end

section
/-! Judgemental equality of the original programs preserves their readings. Interpret
negation and conjunction pointwise by the laws at the target level. -/
structure Represents (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (x : Obj X) (P : Place.Row X) : Prop where
  code : TermAt E x (Name i F)
  row : Fixed E M j P
  reads : Equivalent E M (Place.right D x) P

omit [WithTrees] in
theorem identity (s : Sense E i j (Name i F) M D) (x₀ : TermAt E x (Name i F)) :
    Represents E i j F M D x (Place.right D x) :=
  ⟨x₀,s.light (.refl _) x₀,fun ⦃_ _ _ _⦄ _ _ => .rfl⟩

namespace Represents
variable (p : Represents E i j F M D x P)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Represents L i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (P ∘ m) :=
  ⟨p.code.pull r,p.row.pull r,fun ⦃_ _ _ _⦄ e => p.reads (r.comp e)⟩

omit [WithTrees] in
theorem atPoint (w₀ : Here E M w) : Has E (Place.right D x) w ↔ Has E P w :=
  p.reads (GeneralIIR.Tight.Section.Arrow.refl _) w₀

variable (s : Laws E i j F t M D)
include s

omit [WithTrees] in
theorem recode (y₀ : TermAt E y (Name i F)) (h : EqAt E y x (Name i F)) :
    Represents E i j F M D y P := by
  refine ⟨y₀,p.row,?_⟩
  intro Y L m v r v₀
  let q := (s.target.pull r).guardEq (y₀.pull r) (p.code.pull r) (h.pull r) v₀
  exact Iff.trans ⟨fun z => z.byEq q,fun z => z.byEq q.rev⟩ ((p.pull r).atPoint v₀)

theorem not [Deep i] : Represents E i j F M D (negate i F t x) (Place.no M P) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  refine ⟨negateAt b.syntaxTy h.typed p.code,p.row.flip s.target.site,?_⟩
  intro Y L m v r v₀
  let z := s.target.pull r
  let u := p.pull r
  exact (s.deny r u.code v₀).trans
    (z.site.exchange (z.light (.refl _) u.code).typed u.row.typed v₀ fun l w₀ => u.reads l w₀)

theorem and [Deep i] [Layered.Fits j] (q : Represents E i j F M D y Q) :
    Represents E i j F M D (conjoin i F t x y) (both j P Q) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  refine ⟨conjoinAt b p.code q.code h.typed,s.target.site.meetAt p.row q.row,?_⟩
  intro Y L m v r v₀
  let u := p.pull r
  let z := q.pull r
  exact (s.meet r u.code z.code v₀).trans
    ((and_congr (u.atPoint v₀) (z.atPoint v₀)).trans (paired u.row z.row v₀).symm)

theorem implies [Layered.Fits j] [Deep i] (q : Represents E i j F M D y Q) :
    Represents E i j F M D (implication i F t x y) (arrowTo j M P Q) :=
  (p.and s (q.not s)).not s

end Represents

end

section
/-! Quantify only over the original small type while allowing the target reading at a
higher level. -/
structure Range (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I g : Obj X) (G : Grid X) : Prop where
  size : Form E I i
  terms : TermAt E g (line I (Name i F))
  atArg : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) → Represents L i j (F ∘ m) (M.to m) (D ∘ m)
      (call (I ∘ m) (Name i F ∘ m) (g ∘ m) a) (Place.right (G ∘ m) a)

namespace Range
variable (p : Range E i j F M D I g G)
include p

omit [WithTrees] in
theorem batch : Batch E M i j I G := ⟨p.size,fun r a₀ => (p.atArg r a₀).row⟩
omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Range L i j (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (g ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,p.terms.pull r,fun u => p.atArg (r.comp u)⟩

variable (s : Laws E i j F t M D)
include s

omit [WithTrees] in
theorem atWorld (w₀ : Here E M w) :
    Has E (gather I (hi D I (Name i F) g)) w ↔ Has E (gather I G) w := by
  let b := s.target.guards p.size p.terms
  constructor
  · intro z
    exact p.batch.bring w₀ fun r a₀ => ((p.atArg r a₀).atPoint (w₀.pull r)).mp
      ((b.pull r).apply (w₀.pull r) (z.pull r) a₀)
  · intro z
    exact b.bring w₀ fun r a₀ => ((p.atArg r a₀).atPoint (w₀.pull r)).mpr
      ((p.batch.pull r).apply (w₀.pull r) (z.pull r) a₀)

theorem all [Deep i] : Represents E i j F M D (universal i F t I g) (gather I G) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  refine ⟨universalAt b.syntaxTy h.typed p.size p.terms,
    (p.batch.valid s.target.site).levelAt (Nat.max_eq_right s.target.width),?_⟩
  intro Y L m v r v₀
  let z := p.pull r
  exact (s.each r z.size z.terms v₀).trans (z.atWorld (s.pull r) v₀)

theorem flip [Deep i] : Range E i j F M D I (opposites i F t I g) (denied M G) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  refine ⟨p.size,oppositesAt b.syntaxTy h.typed p.size p.terms,?_⟩
  intro Y L m a r a₀
  rw [substituted]
  let u := b.pull r
  let e := h.pull r
  let z := p.pull r
  let o := oppositesAt u.syntaxTy e.typed z.size z.terms
  exact ((p.atArg r a₀).not (s.pull r)).recode (s.pull r)
    (use z.size u.namesTy o a₀) (opposite u.syntaxTy e.typed z.size z.terms a₀)

theorem existsAt [Deep i] : Represents E i j F M D (witness i F t I g) (someAt M I G) :=
  ((p.flip s).all s).not s

end Range

end

section
/-! For bounded existence, conjoin the guard and the consequent at the target level
while keeping the input domain at its original level. -/
structure Indexed (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I : Obj X) (B : Panel X) (G : Grid X) : Prop where
  size : Form E I i
  item : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) → Represents L i j (F ∘ m) (M.to m) (D ∘ m)
      (atIndex (B ∘ m) a) (Place.right (G ∘ m) a)

namespace Indexed
variable {B : Panel X} {G : Grid X} (p : Indexed E i j F M D I B G)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Indexed L i j (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (B ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,fun u => p.item (r.comp u)⟩

variable (s : Laws E i j F t M D)
include s

omit [WithTrees] in
theorem range : Range E i j F M D I (assemble I (Name i F) B) G := by
  let k := p.size
  let b := (p.item k.drop k.var).code
  have q : TermAt E (assemble I (Name i F) B) (line I (Name i F)) := funLam k s.target.syntaxTy b
  refine ⟨k,q,?_⟩
  intro Y L m a r a₀
  let h := k.wk r
  let u := s.pull r
  let e := ((p.pull r).item h.drop h.var).code
  exact (p.item r a₀).recode u (use h u.target.syntaxTy (q.pull r) a₀)
    (Script.beta h (u.target.syntaxTy.wk h.drop) e a₀)

end Indexed

variable {A B : Panel X} (s : Laws E i j F t M D)
include s

omit [WithTrees] in
theorem gatesRead (k : Form E I i) (f₀ : TermAt E f (line I (Name i F))) :
    Indexed E i j F M D I (applied I (Name i F) f) (hi D I (Name i F) f) := by
  refine ⟨k,?_⟩
  intro Y L m a r a₀
  rw [hiMove]
  exact identity (s.target.pull r) (use (k.wk r) (s.target.syntaxTy.wk r) (f₀.pull r) a₀)

theorem Indexed.conjunction [Layered.Fits j] [Deep i] (p : Indexed E i j F M D I A G) (q : Indexed E i j F M D I B H) :
    Indexed E i j F M D I (together i F t A B) (guardPair j G H) := by
  refine ⟨p.size,?_⟩
  intro Y L m a r a₀
  change Represents L i j (F ∘ m) (M.to m) (D ∘ m)
    (atIndex (together i (F ∘ m) (t ∘ m) (A ∘ m) (B ∘ m)) a)
    (Place.right (guardPair j (G ∘ m) (H ∘ m)) a)
  rw [togetherAt,splitGuard]
  exact (p.item r a₀).and (s.pull r) (q.item r a₀)

theorem Indexed.some [Layered.Fits j] [Deep i] (p : Indexed E i j F M D I A G) (q : Indexed E i j F M D I B H) :
    Represents E i j F M D (boundedSome i F t I A B) (someAt M I (guardPair j G H)) :=
  ((p.conjunction s q).range s).existsAt s

end

section
/-! Check matching over the small branches on each side separately. The comparison
table takes stable values in the target field. -/
structure Entries (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I J : Obj X) (R : Array₂ X) (C : Place.Matrix X) : Prop where
  entry : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y},
    Arrow L E m → TermAt L a (I ∘ m) → TermAt L b (J ∘ m) →
    Represents L i j (F ∘ m) (M.to m) (D ∘ m)
      (atIndex (rowAt (R ∘ m) a) b) (Place.right (slice (C ∘ m) a) b)

namespace Entries
variable {J : Obj X} {A B : Panel X} {R : Array₂ X} {C : Place.Matrix X}
variable {G H : Grid X} (p : Entries E i j F M D I J R C)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Entries L i j (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (J ∘ m) (R ∘ m) (C ∘ m) :=
  ⟨fun l => p.entry (r.comp l)⟩

omit [WithTrees] in
theorem switch : Entries E i j F M D J I (reverse R) (turn C) :=
  ⟨fun r b₀ a₀ => p.entry r a₀ b₀⟩

omit [WithTrees] in
theorem fromRow (k : Form E J i) (a₀ : TermAt E a I) :
    Indexed E i j F M D J (rowAt R a) (slice C a) :=
  ⟨k,fun r b₀ => p.entry r (a₀.pull r) b₀⟩

variable (s : Laws E i j F t M D)
    (l : Indexed E i j F M D I A G) (r : Indexed E i j F M D J B H)
include s l r
theorem pairs [Deep i] [Layered.Fits j] : Indexed E i j F M D I (matchAt i F t J A B R) (requireMatch j M J G H C) := by
  refine ⟨l.size,?_⟩
  intro Y L m a u a₀
  rw [matchHere,requiredHere]
  let c := (p.pull u).fromRow (r.size.wk u) a₀
  exact (l.item u a₀).implies (s.pull u) ((r.pull u).some (s.pull u) c)

theorem covers [Layered.Fits j] [Deep i] : Represents E i j F M D (matching i F t I J A B R) (coversEach j M I J G H C) :=
  ((p.pairs s l r).range s).all s

theorem compared [Layered.Fits j] [Deep i] : Represents E i j F M D (agreeing i F t I J A B R) (compareAt j M I J G H C) :=
  (p.covers s l r).and s (p.switch.covers s r l)

end Entries

end

section
/-! Test agreement of the readings at the level of the positions themselves. Raising
that level requires no further universe for truth values. -/
omit [Recipes] [WithTrees] in
theorem sayAgreement [Layered.Fits j] (s : Site E j M) (u : Fixed E M j P) (v : Fixed E M j Q) :
    Say E j (fun L m => Equivalent L (M.to m) (P ∘ m) (Q ∘ m)) := by
  let p := s.points
  let v₀ := Say.embody (u.typed p.drop p.var)
  let v₁ := Say.embody (v.typed p.drop p.var)
  refine (Say.each p ((Say.arrow v₀ v₁).pair (Say.arrow v₁ v₀)) .refl).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n w t w₀
    exact ⟨(h t w₀).1 (.refl K),(h t w₀).2 (.refl K)⟩
  · intro h Z K n w t w₀
    exact ⟨fun ⦃_ _ _⦄ l => (h (t.comp l) (w₀.pull l)).mp,
      fun ⦃_ _ _⦄ l => (h (t.comp l) (w₀.pull l)).mpr⟩

def logicalEq (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  similar i j (Name i F) M D x y

omit [Book] [WithTrees] in
theorem logicalMove (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    logicalEq i j F M D x y ∘ m =
    logicalEq i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := by
  unfold logicalEq similar
  rw [← nameMove]
  rfl

structure Accurate (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x y : Obj X) : Prop where
  accepts : Represents E i j F M D (equalNames i F t x y) (logicalEq i j F M D x y)

def comparisonAt (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x y : Obj X) : Question X :=
  fun L m => Accurate L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) (y ∘ m)

theorem sayAccuracy [Deep i] [Deep j] (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F))) :
    Say E j (comparisonAt i j F M D t x y) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  let k := equalNamesAt b h x₀ y₀
  let p := s.target.light (.refl _) k
  let q := s.target.similarAt x₀ y₀
  refine (sayAgreement s.target.site p q).congr ?_
  intro Y L m r
  change Equivalent L (M.to m) (Place.right (D ∘ m) (equalNames i F t x y ∘ m))
    (logicalEq i j F M D x y ∘ m) ↔ _
  rw [equalMove,logicalMove]
  let z := equalNamesAt (b.pull r) (h.pull r) (x₀.pull r) (y₀.pull r)
  let c := (s.target.pull r).similarAt (x₀.pull r) (y₀.pull r)
  exact ⟨fun e => ⟨⟨z,c,e⟩⟩,fun e => e.accepts.reads⟩

end

section
/-! Correctness of the equality code holds uniformly for all names on the right. The
induction predicate needs only the larger of the two levels for names and positions. -/
structure Total (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x : Obj X) : Prop where
  test : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
    Arrow L E m → TermAt L y (Name i (Name i (F ∘ m))) →
    Accurate L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) y

def allRights (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t : Obj X) : Property X :=
  fun L m x => Total L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) x

omit [WithTrees] in
theorem eachTest (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (t x : Obj X)
    (L : Base Y) (m : Y → X) :
    Question.each (Name i (Name i F))
      (comparisonAt i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next t) (next x) Prod.snd) L m ↔
        allRights i j F M D t L m (x ∘ m) := by
  constructor
  · intro a
    refine ⟨?_⟩
    intro Z K n y u y₀
    have h : TermAt K y (Name i (Name i F) ∘ m ∘ n) := by
      rw [nameMove,nameMove]
      exact y₀
    exact a u h
  · intro a Z K n y u y₀
    rw [nameMove,nameMove] at y₀
    exact a.test u y₀

omit [WithTrees] in
theorem givenSecond (k : Form E (Name i (Name i F)) (i+1))
    (a : Say k.bind j
      (comparisonAt i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next t) (next x) Prod.snd)) :
    Say E (max (i+1) j) (fun L m => allRights i j F M D t L m (x ∘ m)) := by
  refine (Say.all k a).congr ?_
  intro Y L m e
  exact eachTest i j F M D t x L m

theorem sayAllRights [Deep j] [Deep i] (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) :
    Say E (max (i+1) j) (fun L m => allRights i j F M D t L m (x ∘ m)) := by
  let A := s.target.namesTy
  let r := A.drop
  exact givenSecond A (sayAccuracy (s.pull r) (x₀.pull r) A.var)

theorem sayInduction [Deep j] [Deep i] (s : Laws E i j F t M D) :
    Say (names s.target.syntaxTy).bind (max (i+1) j) (asks (allRights i j F M D t)) := by
  let A := names s.target.syntaxTy
  refine (sayAllRights (s.pull A.drop) A.var).congr ?_
  intro Y L m r
  exact Iff.rfl

end

section
/-! At each pair of subtrees the recursive program uses its original computation
equation. The target interpretation reads off agreement at the higher level. -/
def entries (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  VTree.cells i j (Name i F) M D x y

def entry (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y a b : Obj X) :=
  Place.right (slice (entries i j F M D x y) a) b

omit [Book] [WithTrees] in
theorem entriesMove (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    entries i j F M D x y ∘ m =
      entries i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := by
  unfold entries VTree.cells recursive
  rw [← nameMove]
  rfl

omit [Book] [WithTrees] in
theorem entryMove (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y a b : Obj X)
    (m : Y → X) :
    entry i j F M D x y a b ∘ m =
      entry i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) (a ∘ m) (b ∘ m) := by
  unfold entry
  rw [← entriesMove]
  rfl

variable (s : Laws E i j F t M D) (x₀ : TermAt E x (Name i (Name i F)))
    (y₀ : TermAt E y (Name i (Name i F))) (a₀ : TermAt E a (Ix i (Name i F) x))
    (b₀ : TermAt E b (Ix i (Name i F) y))
include s x₀ y₀ a₀ b₀
theorem sameEntry [Deep j] [Deep i] :
    Equivalent E M (entry i j F M D x y a b)
      (logicalEq i j F M D (below i (Name i F) x a) (below i (Name i F) y b)) := by
  intro Y L m v r v₀
  rw [entryMove,logicalMove]
  exact (s.target.pull r).matchChildren (x₀.pull r) (y₀.pull r) (a₀.pull r) (b₀.pull r) v₀

theorem composed [Deep i] [Deep j]
    (z : Accurate E i j F M D t (below i (Name i F) x a) (below i (Name i F) y b)) :
    Represents E i j F M D (call (Name i (Name i F)) (Name i F) (call (Ix i (Name i F) x) (answerType i F) (childFunctions i F t x) a)
      (below i (Name i F) y b)) (entry i j F M D x y a b) := by
  obtain ⟨_,_,src,h⟩ := s.origin
  let d := s.target
  let u := d.sub y₀ b₀
  let k := use (size src.namesTy x₀) (answerTypeAt src) (childFunctionsAt src h x₀) a₀
  let e := arrowEq d.namesTy src.namesTy (childBeta src h x₀ a₀) u u.same
  let q := z.accepts.recode s (use d.namesTy src.namesTy k u) e
  refine ⟨q.code,(d.table x₀ y₀).entry (GeneralIIR.Tight.Section.Arrow.refl E) a₀ b₀,?_⟩
  intro Y L m v r v₀
  exact (q.reads r v₀).trans (sameEntry s x₀ y₀ a₀ b₀ r v₀).symm

end

end Model
end Mahlo.VTree.Guard
end Annotated.Layered
