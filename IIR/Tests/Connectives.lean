module

public import IIR.Tests.Equality

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Interpret the universal code over all available addresses. -/
variable (s : Sense E i i F M D) (p : Lit E F M D t) (k : Form E I i)
    (b₀ : TermAt E g (line I (Name i F)))
include s p k

omit [Recipes] [WithTrees] in
theorem everywhereLit (a₀ : TermAt E a I) (w₀ : Here E M w) :
    Has E (Place.right (hi D I F (funOf I F (next t))) a) w := by
  let h := s.syntaxTy
  let f := use k h (ignoreAt k h p.typed) a₀
  let e := s.guardEq f p.typed (Script.beta k (h.wk k.drop) (p.typed.pull k.drop) a₀) w₀
  exact (p.on (GeneralIIR.Tight.Section.Arrow.refl _) w₀).byEq e.rev

include b₀
theorem stopRule [Deep i] (w₀ : Here E M w) :
    Has E (formula i F M D (plainFamily i F t I g)) w ↔
      Has E (gather I (denied M (hi (values i F M D) I (Name i F) g))) w := by
  let d := (decode s).guards k b₀
  let q := d.stops s.site
  refine (nodeRule s k (ignoreAt k s.syntaxTy p.typed) b₀ w₀).trans ?_
  constructor
  · intro z
    refine q.bring w₀ ?_
    intro Y L m a r a₀
    refine (s.pull r).site.dismiss (d.item r a₀).typed (w₀.pull r) ?_
    intro Z K n v u v₀ j h
    let c := r.comp u
    exact z c v₀ j (a₀.pull u) (everywhereLit (s.pull c) (p.pull c)
      (k.wk c) (a₀.pull u) v₀) h
  · intro h Y L m v a r v₀ j a₀ _ z
    let q₀ := (q.pull r).apply (w₀.pull r) (h.pull r) a₀
    exact (s.pull r).site.refute (d.item r a₀).typed (w₀.pull r) q₀ v₀ j z

theorem literalAt [Deep i] (r : Arrow L E m) {a v : Obj Y}
    (a₀ : TermAt L a (I ∘ m)) (v₀ : Here L (M.to m) v) :
    Has L (Place.right (denied M (hi (values i F M D) I (Name i F) (opposites i F t I g)) ∘ m) a) v ↔
      Has L (Place.right (hi (values i F M D) I (Name i F) g ∘ m) a) v := by
  let V := values i F M D
  change Has L (Place.no (M.to m) (Place.right (V ∘ m) (call (I ∘ m) (Name i F ∘ m) (opposites i F t I g ∘ m) a))) v ↔
    Has L (Place.right (V ∘ m) (call (I ∘ m) (Name i F ∘ m) (g ∘ m) a)) v
  unfold V
  rw [valueMove, substituted]
  exact inverted (k.wk r) (b₀.pull r) (s.pull r) (p.pull r) a₀ v₀

theorem every [Deep i] (w₀ : Here E M w) :
    Has E (formula i F M D (universal i F t I g)) w ↔
      Has E (gather I (hi (values i F M D) I (Name i F) g)) w := by
  let d := (decode s).guards k b₀
  let u := oppositesAt s.syntaxTy p.typed k b₀
  let q := ((decode s).guards k u).stops s.site
  refine (stopRule s p k u w₀).trans ?_
  constructor
  · intro h
    exact d.bring w₀ fun r a₀ => (literalAt s p k b₀ r a₀ (w₀.pull r)).mp
      ((q.pull r).apply (w₀.pull r) (h.pull r) a₀)
  · intro h
    exact q.bring w₀ fun r a₀ => (literalAt s p k b₀ r a₀ (w₀.pull r)).mpr
      ((d.pull r).apply (w₀.pull r) (h.pull r) a₀)

end

section
/-! Boolean elimination in an open context gives both directions of the interpretation
of conjunction. -/
variable (s : Sense E i i F M D) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
include s x₀ y₀ w₀

theorem byChoice [Deep i] (x₁ : Has E (formula i F M D x) w) (y₁ : Has E (formula i F M D y) w)
    (a₀ : TermAt E a (hold Write.bool)) :
    Has E (formula i F M D (call (hold Write.bool) (Name i F) (chooseName i F x y) a)) w := by
  let c := s.choicesAt x₀ y₀
  let h := bit E
  let z := decode s
  let V : Family X := atW (Place.right (values i F M D ∘ Prod.fst)
    (call (hold Write.bool) (next (Name i F)) (chooseName i F x y ∘ Prod.fst) Prod.snd)) (next w)
  have e : Form h.bind V i :=
    (z.light h.drop (use (h.wk h.drop) (s.namesTy.wk h.drop) (c.pull h.drop) h.var)).typed.use
      (w₀.pull h.drop)
  refine Place.bySides e ?_ a₀
  intro r
  let t := use h s.namesTy c (sideAt E r)
  have b : TermAt E (if r then x else y) (Name i F) := by cases r <;> simp [x₀,y₀]
  have l : Has E (formula i F M D (if r then x else y)) w := by cases r <;> simp [x₁,y₁]
  exact l.byEq (z.guardEq t b (s.chooseNameBeta x₀ y₀ r) w₀).rev

end

section
/-! The guard code for conjunction uses only the original small branches and one
universal quantifier. -/
open Place.Registry (pad up forget retract)

def options (i : Nat) (F x y : Obj X) :=
  spread 0 i (hold Write.bool) (Name i F) (chooseName i F x y)
def conjoin (i : Nat) (F t x y : Obj X) :=
  universal i F t (pad 0 i (hold Write.bool)) (options i F x y)

variable (s : Sense E i i F M D) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F))
include s x₀ y₀

theorem optionsAt [Deep i] : TermAt E (options i F x y) (line (pad 0 i (hold Write.bool)) (Name i F)) :=
  spreadAt (bit E) s.namesTy (s.choicesAt x₀ y₀)

theorem conjoinAt [Deep i] (u : TermAt E t F) : TermAt E (conjoin i F t x y) (Name i F) :=
  universalAt s.syntaxTy u ((timesForm (bit E) (one E i)).level (Nat.zero_max _)) (optionsAt s x₀ y₀)

theorem atBoth [Deep i] (a₀ : TermAt E a (pad 0 i (hold Write.bool))) (w₀ : Here E M w)
    (x₁ : Has E (formula i F M D x) w) (y₁ : Has E (formula i F M D y) w) :
    Has E (formula i F M D (call (pad 0 i (hold Write.bool)) (Name i F) (options i F x y) a)) w := by
  let c := s.choicesAt x₀ y₀
  let d := project (bit E) (one E i) a₀
  let o := use (timesForm (bit E) (one E i)) s.namesTy (optionsAt s x₀ y₀) a₀
  let e := spreadBeta (bit E) s.namesTy c a₀
  let r := (decode s).guardEq o (use (bit E) s.namesTy c d) e w₀
  exact (byChoice s x₀ y₀ w₀ x₁ y₁ d).byEq r.rev

theorem onSide [Deep i] (w₀ : Here E M w) (r : Bool)
    (h : Has E (gather (pad 0 i (hold Write.bool)) (hi (values i F M D) (pad 0 i (hold Write.bool)) (Name i F) (options i F x y))) w) :
    Has E (formula i F M D (if r then x else y)) w := by
  let k := (timesForm (bit E) (one E i)).level (Nat.zero_max _)
  let c := s.choicesAt x₀ y₀
  let d := sideAt E r
  let a₀ := Registry.plus (j := i) (bit E) d
  let o := optionsAt s x₀ y₀
  let t := ((decode s).guards k o).apply w₀ h a₀
  let e := spreadBeta (bit E) s.namesTy c a₀
  let p := arrowEq (bit E) s.namesTy c.same (project (bit E) (one E i) a₀) (retract (bit E) d)
  have b : TermAt E (if r then x else y) (Name i F) := by cases r <;> simp [x₀,y₀]
  exact t.byEq ((decode s).guardEq (use k s.namesTy o a₀) b
    ((e.thenEq p).thenEq (s.chooseNameBeta x₀ y₀ r)) w₀)

theorem joined [Deep i] (p : Lit E F M D t) (w₀ : Here E M w) :
    Has E (formula i F M D (conjoin i F t x y)) w ↔
    Has E (formula i F M D x) w ∧ Has E (formula i F M D y) w := by
  let k := (timesForm (bit E) (one E i)).level (Nat.zero_max _)
  let o := optionsAt s x₀ y₀
  refine (every s p k o w₀).trans ?_
  constructor
  · intro h
    exact ⟨onSide s x₀ y₀ w₀ true h,onSide s x₀ y₀ w₀ false h⟩
  · rintro ⟨u,v⟩
    refine ((decode s).guards k o).bring w₀ ?_
    intro Y L m a r a₀
    change Has L (Place.right (values i F M D ∘ m) (call (pad 0 i (hold Write.bool)) (Name i F ∘ m) (options i F x y ∘ m) a)) _
    rw [valueMove]
    change Has L (Place.right (values i (F ∘ m) (M.to m) (D ∘ m))
        (call (pad 0 i (hold Write.bool)) (Name i (F ∘ m)) (options i (F ∘ m) (x ∘ m) (y ∘ m)) a)) _
    have h := u.pull r
    have z := v.pull r
    change Has L (Place.right (values i F M D ∘ m) (x ∘ m)) _ at h
    change Has L (Place.right (values i F M D ∘ m) (y ∘ m)) _ at z
    rw [valueMove] at h z
    exact atBoth (s.pull r) (x₀.pull r) (y₀.pull r) a₀ (w₀.pull r) h z

end

end

section
variable [Book] [Recipes] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Across two projections, registration of the cover for the two alternatives of the
original atom suffices to compose the readings. -/
variable {R : Room X} {σ : Place.Row X} {G H U V : Grid X}

omit [Recipes] in
theorem pulled (u : View E i i M N π) (p : Place.Fits E M i P)
    (w₀ : Here E N w)
    (c : Fork E M N π P) (h : Has E (closedAt M P) (atW π w)) :
    Has E (reading N π P) w := by
  let z := u.form p
  refine u.target.dismiss (u.target.fitsNo z) w₀ ?_
  intro Y L m v r v₀ j a
  let k := u.pull r
  let p₀ := p.pull r
  have e := k.returnNo p₀ (c.pull r) v₀ a
  let b := u.source.stable p
  have y := b.move r (u.maps r (w₀.pull r)) (u.maps r v₀)
    (u.future r (w₀.pull r) v₀ j) (h.pull r)
  refine k.run (k.source.fitsNo p₀) v₀ e ?_
  intro Z K n s d s₀ l e'
  let v₁ := v₀.pull d
  let m' := k.future d v₁ s₀ l
  exact k.finish d s₀ ((k.source.pull d).against ((k.source.fitsNo p₀).pull d)
    (k.maps d s₀) (b.move (r.comp d) (k.maps d v₁) (k.maps d s₀) m' (y.pull d)) e')

omit [Recipes] in
theorem composeReading (u : View E i i M N π) (v : View E i i N R σ)
    (p : Fixed E M i P) (c : Fork E N R σ (Place.raw π P)) :
    Kept E N R σ i i (reading N π P) (reading R (Place.raw σ π) P) := by
  let q := (u.result p.typed).levelAt (Nat.max_self _)
  let z := u.compose v
  let e := (z.result p.typed).levelAt (Nat.max_self _)
  refine ⟨q,e,?_⟩
  intro Y L m w r w₀
  let g := u.pull r
  let f := v.pull r
  let p₀ := p.pull r
  constructor
  · intro h
    refine f.access (q.typed.pull r) w₀ h (e.pull r) ?_
    intro Z K n t l t₀ _ b
    exact pulled (f.pull l) ((g.form p₀.typed).pull l)
      t₀ (c.pull (r.comp l)) b
  · intro h
    refine (z.pull r).access p₀.typed w₀ h (f.result (q.typed.pull r)) ?_
    intro Z K n t l t₀ _ b
    exact (f.pull l).inject (q.pull (r.comp l)) t₀
      ((g.pull l).inject (p₀.pull l) (f.maps l t₀) b)

end

section
/-! Register the whole family once per node. Each branch then needs only preservation
of the child itself. -/
variable {G H : Grid X} (p : Moves E M N π i i i I G H) (v : View E i i M N π)
include p v

omit [Recipes] in
theorem preserveNo (w₀ : Here E N w) (h : Has E (reading N π (gather I (denied M G))) w) :
    Has E (gather I (denied N H)) w := by
  let z := p.left.stops v.source
  let t := p.second.stops v.target
  refine v.access z.fits w₀ h (t.valid v.target) ?_
  intro Y L m u r u₀ _ c
  refine (t.pull r).bring u₀ ?_
  intro Z K n a l a₀
  let d := r.comp l
  let g := v.pull d
  let s := u₀.pull l
  let b := (z.pull d).apply (v.maps d s) (c.pull l) a₀
  exact g.outNo (p.link d a₀) s (g.inject (z.item d a₀) s b)

omit [Recipes] in
theorem recoverNo (c : AddressClosure E M N π I (denied M G)) (w₀ : Here E N w)
    (h : Has E (gather I (denied N H)) w) :
    Has E (reading N π (gather I (denied M G))) w := by
  let z := p.left.stops v.source
  let t := p.second.stops v.target
  refine v.reverseRows z c w₀ ((v.stopRows z).bring w₀ ?_)
  intro Y L m a r a₀
  let u := v.pull r
  let s := w₀.pull r
  let y := (t.pull r).apply s (h.pull r) a₀
  refine u.target.dismiss (u.form ((z.stops v.source).item r a₀).typed) s ?_
  intro Z K n x l x₀ j e
  let d := r.comp l
  let g := v.pull d
  let b := p.link d (a₀.pull l)
  let a₁ := b.before.extract (g.old x₀) e
  exact g.target.refute b.after.typed (s.pull l) (y.pull l) x₀ j (b.liftAt g x₀ a₁)

omit [Recipes] in
theorem retain (c : AddressClosure E M N π I (denied M G)) :
    Kept E M N π i i (gather I (denied M G)) (gather I (denied N H)) :=
  ⟨((p.left.stops v.source).valid v.source).levelAt (by omega),
    ((p.second.stops v.target).valid v.target).levelAt (by omega),
    fun r w₀ => ⟨preserveNo (p.pull r) (v.pull r) w₀,
      recoverNo (p.pull r) (v.pull r) (c.pull r) w₀⟩⟩

end

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Recover the reading of the original code from the test for the whole family. -/
variable {G H G' H' : Grid X} {P' Q' : Place.Row X}

def simultaneous (i : Nat) (G H : Grid X) : Grid X :=
  fun y a => both i (Place.right G (hold a)) (Place.right H (hold a)) y

omit [Recipes] [WithTrees] in
theorem linkedRows [Layered.Fits i] (v : View E i i M N π)
    (p : Moves E M N π i i i I G H) (q : Moves E M N π i i i I G' H') :
    Moves E M N π i i i I (simultaneous i G G') (simultaneous i H H') :=
  ⟨p.size,fun r a₀ => (v.pull r).combine (p.link r a₀) (q.link r a₀)⟩

def Equivalent (E : Base X) (M : Room X) (P Q : Place.Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v : Obj Y⦄, Arrow L E m →
    Here L (M.to m) v → (Has L (P ∘ m) v ↔ Has L (Q ∘ m) v)

omit [Recipes] [WithTrees] in
theorem exchange (v : View E i i M N π) (p : Fixed E M i P) (q : Fixed E N i Q)
    (z : Kept E M N π i i P' Q') (h : Equivalent E M P P') (e : Equivalent E N Q Q') :
    Kept E M N π i i P Q := by
  refine ⟨p,q,?_⟩
  intro Y L m w r w₀
  refine Iff.trans ?_ ((z.agrees r w₀).trans (e r w₀).symm)
  refine (v.target.pull r).exchangeBoth ((v.form p.typed).pull r)
    ((v.form z.before.typed).pull r) w₀ ?_
  exact fun u t => h (r.comp u) (v.maps (r.comp u) t)

def coupled (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  simultaneous i (lantern i F D x) (hi (values i F M D) (Ix i F x) (Name i F) (child i F x))

def checked (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  denied M (coupled i F M D x)

variable (s : Sense E i i F M D)
include s

theorem issued [Deep i] (x₀ : TermAt E x (Name i F)) :
    Batch E M i i (Ix i F x) (checked i F M D x) :=
  blanks s.site (s.lights x₀) ((decode s).guards (size s.syntaxTy x₀) (children s.syntaxTy x₀))

theorem unfoldAt [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D x) w ↔ Has E (gather (Ix i F x) (checked i F M D x)) w :=
  (casesOf s x₀ w₀).trans (criterion s.site (s.lights x₀)
    ((decode s).guards (size s.syntaxTy x₀) (children s.syntaxTy x₀)) w₀).symm

end

section
/-! Represent an open assertion by a local formula whose interpretation is preserved
by every further substitution. -/
structure Represents (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (x : Obj X) (P : Place.Row X) : Prop where
  code : TermAt E x (Name i F)
  row : Fixed E M i P
  reads : Equivalent E M (formula i F M D x) P

namespace Represents
variable (p : Represents E i F M D x P)
include p
omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Represents L i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (P ∘ m) := by
  refine ⟨p.code.pull r,p.row.pull r,?_⟩
  rw [← move]
  intro Z K n v e h
  exact p.reads (r.comp e) h

omit [WithTrees] in
theorem atPoint (w₀ : Here E M w) : Has E (formula i F M D x) w ↔ Has E P w :=
  p.reads (GeneralIIR.Tight.Section.Arrow.refl _) w₀

variable (s : Sense E i i F M D)
include s

theorem recode [Deep i] (y₀ : TermAt E y (Name i F)) (h : EqAt E y x (Name i F)) :
    Represents E i F M D y P := by
  refine ⟨y₀,p.row,?_⟩
  intro Y L m v r v₀
  rw [move]
  let q := (decode (s.pull r)).guardEq (y₀.pull r) (p.code.pull r) (h.pull r) v₀
  exact Iff.trans ⟨fun z => z.byEq q,fun z => z.byEq q.rev⟩ ((p.pull r).atPoint v₀)

variable (h : Lit E F M D t)
include h

theorem not [Deep i] : Represents E i F M D (negate i F t x) (Place.no M P) := by
  refine ⟨negateAt s.syntaxTy h.typed p.code,p.row.flip s.site,?_⟩
  intro Y L m v r v₀
  rw [move,negateMove,noMove]
  let z := s.pull r
  let e := p.pull r
  exact (negative z (h.pull r) e.code v₀).trans
    (z.site.exchange (fixed z e.code).typed e.row.typed v₀ fun l w₀ => e.reads l w₀)

theorem and [Deep i] (q : Represents E i F M D y Q) :
    Represents E i F M D (conjoin i F t x y) (both i P Q) := by
  refine ⟨conjoinAt s p.code q.code h.typed,s.site.meetAt p.row q.row,?_⟩
  intro Y L m v r v₀
  rw [move]
  let u := p.pull r
  let z := q.pull r
  exact (joined (s.pull r) u.code z.code (h.pull r) v₀).trans
    ((and_congr (u.atPoint v₀) (z.atPoint v₀)).trans (paired u.row z.row v₀).symm)

end Represents

end

section
/-! One open subterm in the object calculus interprets the universal over the entire
family. -/
structure Range (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I g : Obj X) (G : Grid X) : Prop where
  size : Form E I i
  terms : TermAt E g (line I (Name i F))
  atArg : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) → Represents L i (F ∘ m) (M.to m) (D ∘ m)
      (call (I ∘ m) (Name i F ∘ m) (g ∘ m) a) (Place.right (G ∘ m) a)

namespace Range
variable {G : Grid X} (p : Range E i F M D I g G)
include p

omit [WithTrees] in
theorem batch : Batch E M i i I G := ⟨p.size,fun r a₀ => (p.atArg r a₀).row⟩
omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Range L i (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (g ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,p.terms.pull r,fun u => p.atArg (r.comp u)⟩

omit [WithTrees] in
theorem exchange (r : Arrow L E m) {a v : Obj Y}
    (a₀ : TermAt L a (I ∘ m)) (v₀ : Here L (M.to m) v) :
    Has L (Place.right (hi (values i F M D) I (Name i F) g ∘ m) a) v ↔
    Has L (Place.right (G ∘ m) a) v := by
  change Has L (Place.right (values i F M D ∘ m) (call (I ∘ m) (Name i F ∘ m) (g ∘ m) a)) v ↔ _
  rw [valueMove]
  exact (p.atArg r a₀).atPoint v₀

variable (s : Sense E i i F M D) (h : Lit E F M D t)
include s
theorem atWorld [Deep i] (w₀ : Here E M w) :
    Has E (gather I (hi (values i F M D) I (Name i F) g)) w ↔ Has E (gather I G) w := by
  let b := (decode s).guards p.size p.terms
  constructor
  · intro z
    exact p.batch.bring w₀ fun r a₀ => (p.exchange r a₀ (w₀.pull r)).mp
      ((b.pull r).apply (w₀.pull r) (z.pull r) a₀)
  · intro z
    exact b.bring w₀ fun r a₀ => (p.exchange r a₀ (w₀.pull r)).mpr
      ((p.batch.pull r).apply (w₀.pull r) (z.pull r) a₀)

include h
theorem all [Deep i] : Represents E i F M D (universal i F t I g) (gather I G) := by
  refine ⟨universalAt s.syntaxTy h.typed p.size p.terms,
    (p.batch.valid s.site).levelAt (Nat.max_self _),?_⟩
  intro Y L m v r v₀
  rw [move]
  let z := p.pull r
  exact (every (s.pull r) (h.pull r) z.size z.terms v₀).trans (z.atWorld (s.pull r) v₀)

end Range

end

section
/-! Form an existential by pointwise denial, universal quantification and a further
denial. This retains the original stopping semantics. -/
def implication (i : Nat) (F t x y : Obj X) :=
  negate i F t (conjoin i F t x (negate i F t y))
def witness (i : Nat) (F t I g : Obj X) :=
  negate i F t (universal i F t I (opposites i F t I g))

variable (s : Sense E i i F M D) (h : Lit E F M D t)
include s h
theorem Represents.implies [Deep i] (p : Represents E i F M D x P) (q : Represents E i F M D y Q) :
    Represents E i F M D (implication i F t x y) (arrowTo i M P Q) :=
  (p.and s h (q.not s h)).not s h

variable {G : Grid X}
theorem Range.flip [Deep i] (p : Range E i F M D I g G) :
    Range E i F M D I (opposites i F t I g) (denied M G) := by
  refine ⟨p.size,oppositesAt s.syntaxTy h.typed p.size p.terms,?_⟩
  intro Y L m a r a₀
  rw [substituted]
  let u := s.pull r
  let e := h.pull r
  let z := p.pull r
  let o := oppositesAt u.syntaxTy e.typed z.size z.terms
  exact ((p.atArg r a₀).not u e).recode u
    (use z.size u.namesTy o a₀) (opposite u.syntaxTy e.typed z.size z.terms a₀)

theorem Range.existsAt [Deep i] (p : Range E i F M D I g G) :
    Represents E i F M D (witness i F t I g) (someAt M I G) :=
  ((p.flip s h).all s h).not s h

end

end

end Mahlo.VTree.Guard
end Annotated.Layered
