module

public import IIR.Tests.Connectives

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
/-! Form the open branch at the generic index and instantiate it using only
judgemental computation. -/
abbrev Panel (X : Type) := X → Word → Word
def atIndex (B : Panel X) (a : Obj X) : Obj X := fun q => B q (a q)
def assemble (I N : Obj X) (B : Panel X) : Obj X := fun q => fn (I q) (N q) (B q)

structure Indexed (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I : Obj X) (B : Panel X) (G : Grid X) : Prop where
  size : Form E I i
  item : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) → Represents L i (F ∘ m) (M.to m) (D ∘ m)
      (atIndex (B ∘ m) a) (Place.right (G ∘ m) a)

namespace Indexed
variable {B : Panel X} {G : Grid X} (p : Indexed E i F M D I B G)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Indexed L i (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (B ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,fun u => p.item (r.comp u)⟩

variable (s : Sense E i i F M D)
include s

theorem range [Deep i] : Range E i F M D I (assemble I (Name i F) B) G := by
  let k := p.size
  let b := (p.item k.drop k.var).code
  have q : TermAt E (assemble I (Name i F) B) (line I (Name i F)) := funLam k s.namesTy b
  refine ⟨k,q,?_⟩
  intro Y L m a r a₀
  let h := k.wk r
  let u := s.pull r
  let e := ((p.pull r).item h.drop h.var).code
  exact (p.item r a₀).recode u (use h u.namesTy (q.pull r) a₀)
    (Script.beta h (u.namesTy.wk h.drop) e a₀)

end Indexed

end

section
/-! If atoms and subformulas can be transported branchwise and the joint registration
at the node is retained, the reading of the node can be recomputed. -/
variable {J : Grid X}

omit [Book] [WithTrees] in
theorem coupledMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) (m : Y → X) :
    coupled i F M D x ∘ m = coupled i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) := by
  unfold coupled
  change simultaneous i _ (hi (values i F M D ∘ m) (Ix i F x ∘ m) (Name i F ∘ m) (child i F x ∘ m)) = _
  rw [valueMove]
  rfl

omit [Book] [WithTrees] in
theorem checkedMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) (m : Y → X) :
    checked i F M D x ∘ m = checked i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) := by
  unfold checked
  rw [← coupledMove]
  rfl

theorem expandAll [Deep i] (s : Sense E i i F M D) (x₀ : TermAt E x (Name i F)) :
    Equivalent E M (formula i F M D x) (gather (Ix i F x) (checked i F M D x)) := by
  intro Y L m v r v₀
  change _ ↔ Has L (gather (Ix i F x ∘ m) (checked i F M D x ∘ m)) v
  rw [move, checkedMove]
  exact unfoldAt (s.pull r) (x₀.pull r) v₀

theorem connect [Deep i] (s : Sense E i i F M D) (q : Sense E i i F N J)
    (v : View E i i M N π) (x₀ : TermAt E x (Name i F))
    (p : Moves E M N π i i i (Ix i F x) (lantern i F D x) (lantern i F J x))
    (u : Moves E M N π i i i (Ix i F x) (hi (values i F M D) (Ix i F x) (Name i F) (child i F x))
      (hi (values i F N J) (Ix i F x) (Name i F) (child i F x)))
    (c : Cover E N (Place.raw π (ballot i i M (Ix i F x) (checked i F M D x)))) :
    Kept E M N π i i (formula i F M D x) (formula i F N J x) :=
  exchange v (fixed s x₀) (fixed q x₀)
    (retain (linkedRows v p u) v ((v.surveyed (issued s x₀)).mp c))
    (expandAll s x₀) (expandAll q x₀)

end

section
/-! Induct on names in the object language for a representable property. Existential
quantification yields a term of the object calculus. -/
abbrev Property (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Prop

def asks (T : Property X) : Question (X × Word) := fun L m =>
  T L (Prod.fst ∘ m) (Prod.snd ∘ m)

theorem infer [Deep i] {T : Property X} {l : Nat} [Layered.Fits l] (h : Form E F (i+1))
    (test : Say (names h).bind l (asks T)) (x₀ : TermAt E x (Name i F))
    (stepAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (Name i (F ∘ m)) →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {a : Obj Z}, Arrow K L n →
        TermAt K a (Ix i (F ∘ m) y ∘ n) →
        T K (m ∘ n) (below i (F ∘ m ∘ n) (y ∘ n) a)) → T L m y) :
    T E id x := by
  obtain ⟨A,d⟩ := test
  let p : Predicate X := fun q t => A (q,t)
  have v : Valid E i l F p := by
    intro Y L m u r b
    exact d.form.wk (Mahlo.along r (names h) b)
  refine (d.read (Mahlo.along (GeneralIIR.Tight.Section.Arrow.refl E) (names h) x₀)).mp (descendants h v x₀ ?_)
  intro Y L m y r y₀ ih
  refine (d.read (Mahlo.along r (names h) y₀)).mpr (stepAt r y₀ ?_)
  intro Z K n a t a₀
  let b := h.wk (r.comp t)
  let k := use (size b (y₀.pull t)) (names b) (children b (y₀.pull t)) a₀
  exact (d.read (Mahlo.along (r.comp t) (names h) k)).mp (ih t a₀)

end

end

section
variable [Book] [Recipes] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Express preservation of readings within one world at the level immediately above
that world's level. -/
def remains (i : Nat) (M N : Room X) (π P Q : Place.Row X) : Question X :=
  fun L m => Kept L (M.to m) (N.to m) (π ∘ m) i i (P ∘ m) (Q ∘ m)

def agrees (N : Room X) (π P Q : Place.Row X) : Question (X × Word) :=
  let A : Question (X × Word) := Question.yes (Registry.column (reading N π P))
  let B : Question (X × Word) := Question.yes (Registry.column Q)
  Question.join (Question.send A B) (Question.send B A)

omit [Recipes] in
theorem sayKept [Deep i] (v : View E i i M N π) (p : Fixed E M i P) (q : Fixed E N i Q) :
    Say E (i+1) (remains i M N π P Q) := by
  let a := Say.embody (Registry.inside v.target (v.result p.typed).typed)
  let b := Say.embody (Registry.inside v.target q.typed)
  have A : Say v.target.points.bind i (agrees N π P Q) := by
    let t := a.transport (Nat.max_self _)
    exact (t.arrow b).pair (b.arrow t)
  refine (Say.each v.target.points A (Nat.le_refl i)).ascend.congr ?_
  intro Y L m r
  constructor
  · intro u
    refine ⟨p.pull r,q.pull r,?_⟩
    intro Z K n w l w₀
    exact ⟨(u l w₀).1 (.refl _),(u l w₀).2 (.refl _)⟩
  · intro u Z K n w l w₀
    exact ⟨fun ⦃_ _ _⦄ e => (u.agrees (l.comp e) (w₀.pull e)).mp,
      fun ⦃_ _ _⦄ e => (u.agrees (l.comp e) (w₀.pull e)).mpr⟩

end

section
/-! Register the two alternatives for any small row. When the original row is a cover,
a later position can recover it. -/
variable {c : AddressClosure.Cases X} {d : AddressClosure.Field X}

omit [Recipes] in
theorem carried (c₀ : AddressClosure.Registry E i M c)
    (t : AddressClosure.InOrder E i d) (v₁ : View E i i M d.room π)
    (p : AddressClosure.Carry E d.room c d.cases π) (a₀ : TermAt E a c.ix) :
    Cover E d.room (Place.raw π (Place.right c.hits a)) := by
  obtain ⟨b,b₀,z⟩ := p (GeneralIIR.Tight.Section.Arrow.refl _) a₀
  have e : Cover E d.room (Place.right d.cases.hits b) := by
    intro Y L m w r w₀
    refine (t.site.pull r).dismiss ((t.site.fitsNo (t.quoted.fits b₀)).pull r) w₀ ?_
    intro Z K n y k u _ h
    exact t.dense (r.comp k) (b₀.pull (r.comp k)) u h
  exact Cover.map t.site (t.quoted.fits b₀) (v₁.form (c₀.fits a₀)) e z

omit [Recipes] in
theorem pass [Deep i] (v : View E i i M N π) (p : Place.Fits E M i P) (h : Cover E M P)
    (c : Cover E N (Place.raw π (signify i M P))) :
    Cover E N (Place.raw π P) := by
  let f := (v.forked p).mp c
  intro Y L m w r w₀
  let g := v.pull r
  refine g.target.dismiss (g.target.fitsNo (g.form (p.pull r))) w₀ ?_
  intro Z K n y l y₀ _ a
  let e := r.comp l
  let t := v.pull e
  let z := t.returnNo (p.pull e) (f.pull e) y₀ a
  refine t.run (t.source.fitsNo (p.pull e)) y₀ z ?_
  intro U B f' u q u₀ _ b
  let d₀ := e.comp q
  exact v.finish d₀ u₀ ((v.source.pull d₀).against
    ((v.source.fitsNo p).pull d₀) (v.maps d₀ u₀) (h d₀ (v.maps d₀ u₀)) b)

end

section
/-! Form a registry of covers valid at all old positions. Its small table admits
arbitrary rows and registers the two alternatives for each row. -/
open Menu

abbrev Agenda (E : Base X) (i : Nat) (M : Room X) (x : Obj X) :=
  Ready E i (family i M.pt) x

def tests (i : Nat) (M : Room X) (x : Obj X) : AddressClosure.Cases X :=
  ⟨classOf i (family i M.pt) x,fun q a =>
    signify i M (content i M (item i (family i M.pt) x (hold a))) q⟩

def stage (i : Nat) (M : Room X) (x : Obj X) : AddressClosure.Field X := ⟨M,tests i M x⟩

variable (s : Site E i M)
include s
omit [Recipes] in
theorem typedSign [Deep i] (h : TermAt E f (family i M.pt)) : Place.Fits E M i (signify i M (content i M f)) :=
  Place.Fits.sign s (typed s h)

omit [Recipes] in
theorem denseSign [Deep i] (h : TermAt E f (family i M.pt)) : Cover E M (signify i M (content i M f)) :=
  s.coverSingle (typed s h)

omit [Recipes] in
theorem order [Deep i] (h : Agenda E i M x) : AddressClosure.InOrder E i (stage i M x) := by
  let k := famTy s.points
  refine ⟨s,⟨arity k h,?_⟩,?_⟩
  · intro Y L m a u r a₀ u₀
    exact typedSign (s.pull r) (itemAt (k.wk r) (h.pull r) a₀) (GeneralIIR.Tight.Section.Arrow.refl _) u₀
  · intro Y L m a u r a₀ u₀ b
    let t := s.pull r
    let l := itemAt (k.wk r) (h.pull r) a₀
    exact t.against (t.fitsNo (typedSign t l)) u₀ (denseSign t l (GeneralIIR.Tight.Section.Arrow.refl _) u₀) b

omit [Recipes] in
theorem sameSign [Deep i] (h : TermAt E f (family i M.pt)) (l : TermAt E g (family i M.pt))
    (e : EqAt E f g (family i M.pt)) (w₀ : Here E M w) :
    Same E (atW (signify i M (content i M f)) w) (atW (signify i M (content i M g)) w) i := by
  let z := famTy s.points
  exact sameFill z (typedSign (s.pull z.drop) z.var (GeneralIIR.Tight.Section.Arrow.refl _) (w₀.pull z.drop)) h l e

end

section
/-! Under pointwise judgemental equality of the rows, a projection preserving the
encompassing table also preserves the original small table. -/
open Menu
variable {d : AddressClosure.Field X}
variable (s : Site E i M) (h : Agenda E i M x) (l : Agenda E i M y)
    (e : Includes E i (family i M.pt) x y)
include s h l e

omit [Recipes] in
theorem limit [Deep i] {c : AddressClosure.Cases X} (v : View E i i M N π) (p : AddressClosure.Carry E N (tests i M y) c π) :
    AddressClosure.Carry E N (tests i M x) c π := by
  intro Y L m a r a₀
  obtain ⟨b,b₀,z⟩ := e r a₀
  obtain ⟨g,g₀,t⟩ := p r b₀
  refine ⟨g,g₀,?_⟩
  intro Z K n w f w₀ u
  let j := r.comp f
  let o := s.pull j
  let k := famTy o.points
  let q := sameSign o (itemAt k (h.pull j) (a₀.pull f)) (itemAt k (l.pull j) (b₀.pull f))
    (z.pull f) (v.maps j w₀)
  exact (t f w₀ u).byEq q.rev

omit [Recipes] in
theorem restrictLink [Deep i] (v : AddressClosure.Link E i (stage i M y) d f) :
    AddressClosure.Link E i (stage i M x) d f :=
  ⟨v.term,order s h,v.obeys.dst,v.obeys.view,
    limit s h l e v.obeys.view v.obeys.passage⟩

end

section
/-! Combine small supports by collecting the family at a generic address in the object
context. This avoids separate choices in the metatheory. -/
open Menu

abbrev Ensures (E : Base X) (i : Nat) (M : Room X) (x : Obj X) (T : AddressClosure.Report X) :=
  AddressClosure.ever i (stage i M x) T E id

def Small (E : Base X) (i : Nat) (M : Room X) (T : AddressClosure.Report X) : Prop :=
  ∃ x, Agenda E i M x ∧ Ensures E i M x T

variable {T U : AddressClosure.Report X}

omit [Recipes] in
theorem Ensures.enlarge [Deep i] (s : Site E i M) (h : Agenda E i M x) (l : Agenda E i M y)
    (e : Includes E i (family i M.pt) x y) (u : Ensures E i M x T) :
    Ensures E i M y T := by
  intro Y L m d g r a b
  exact u r a (restrictLink (s.pull r) (h.pull r) (l.pull r) (e.pull r) b)

def joint (T U : AddressClosure.Report X) : AddressClosure.Report X :=
  fun L m d f => T L m d f ∧ U L m d f

omit [Recipes] in
theorem Small.both [Deep i] (s : Site E i M) (h : Small E i M T) (l : Small E i M U) :
    Small E i M (joint T U) := by
  obtain ⟨x,x₀,e⟩ := h
  obtain ⟨y,y₀,c⟩ := l
  obtain ⟨z,z₀,p,q⟩ := Menu.together (famTy s.points) x₀ y₀
  refine ⟨z,z₀,?_⟩
  intro Y L m d g r a b
  exact ⟨Ensures.enlarge s x₀ z₀ p e r a b, Ensures.enlarge s y₀ z₀ q c r a b⟩

def allAt (I : Obj X) (T : AddressClosure.Report (X × Word)) : AddressClosure.Report X :=
  fun L m d f =>
    ∀ {Z : Type} {K : Base Z} {n : Z → _} {a : Obj Z}, Arrow K L n →
      TermAt K a (I ∘ m ∘ n) → T K (fun t => (m (n t), a t)) (d.to n) (f ∘ n)

omit [Recipes] in
theorem Small.all [Deep i] {T : AddressClosure.Report (X × Word)} (s : Site E i M) (k : Form E I i)
    (h : Small k.bind i (M.to Prod.fst) T) :
    Small E i M (allAt I T) := by
  obtain ⟨x,x₀,u⟩ := h
  let t := famTy s.points
  let c := merged t k x₀
  refine ⟨_,c,?_⟩
  intro Y L m d f r p q Z K n a l a₀
  let z := r.comp l
  let y := Mahlo.along z k a₀
  let e := partOf t k x₀ z a₀
  exact u y (p.pull l) (restrictLink (s.pull z) (x₀.pull y) (c.pull z) e (q.pull l))

end

section
/-! Register a small row known to be dense for a successor projection. The row itself
need not be decidable. -/
open Menu
variable {d : AddressClosure.Field X}

def wants (P : Place.Row X) : AddressClosure.Report X :=
  fun L m d f => Cover L d.room (Place.raw f (P ∘ m))

omit [Recipes] in
theorem getOne [Deep i] (s : Site E i M) (h : Agenda E i M x) (p : Place.Fits E M i P)
    (c : Cover E M P) (a₀ : TermAt E a (classOf i (family i M.pt) x))
    (e : EqAt E (item i (family i M.pt) x a) (funOf M.pt (hold (U i)) (Registry.column P)) (family i M.pt))
    (v : AddressClosure.Link E i (stage i M x) d f) :
    Cover E d.room (Place.raw (AddressClosure.eval M d.room f) P) := by
  let u := v.obeys.view
  let y := order s h
  let z := carried y.quoted v.obeys.dst u v.obeys.passage a₀
  let t := itemAt (famTy s.points) h a₀
  have same : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
      Here L (M.to m) w →
      Same L (atW (content i M (item i (family i M.pt) x a) ∘ m) w) (atW (P ∘ m) w) i := by
    intro Y L m w r w₀
    let b := s.pull r
    exact (arrowEq b.points (univ L i) (e.pull r) w₀ w₀.same).thenEq
      (letType b.points (Registry.inside b (p.pull r)) w₀)
  have r₀ : Cover E M (content i M (item i (family i M.pt) x a)) :=
    Cover.map s p (typed s t) c (fun r w₀ b => b.byEq (same r w₀).rev)
  exact Cover.map u.target (u.form (typed s t)) (u.form p) (pass u (typed s t) r₀ z)
    (fun r w₀ b => b.byEq (same r (u.maps r w₀)))

omit [Recipes] in
theorem Small.one [Deep i] (s : Site E i M) (p : Place.Fits E M i P) (c : Cover E M P) :
    Small E i M (wants P) := by
  let l := famTy s.points
  let t := chooseType s.points (Registry.inside s p)
  let k := Script.one E i
  let u := ignoreAt k l t
  let z := tagAt l k u
  let a := Script.sole E i
  let a₀ := a.conv (tagBeta l k u).rev
  let e := (tagged l k u a).thenEq (Script.beta k (l.wk k.drop) (t.pull k.drop) a)
  refine ⟨_,z,?_⟩
  intro Y L m d f r _ g
  exact getOne (s.pull r) (z.pull r) (p.pull r) (Everywhere.pull c r) (a₀.pull r) (e.pull r) g

end

end

end Mahlo.VTree.Guard
end Annotated.Layered
