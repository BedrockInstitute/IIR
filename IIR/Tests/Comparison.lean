module

public import IIR.Tests.BoundedFormulas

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

section
/-! Express in the object calculus that a small support suffices to preserve the
interpretation along every projection. -/
def meaning (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) :=
  formula i (family i M.pt) N (forwards N π (words i M)) x

omit [Book] [WithTrees] in
theorem meaningMove (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) (m : Y → X) :
    meaning i M N π x ∘ m = meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m) :=
  move i _ _ _ x m

def track (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) : AddressClosure.Report X :=
  fun L m d f =>
    Kept L (N.to m) d.room f i i
      (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m))
      (meaning i (M.to m) d.room (Place.raw f (π ∘ m)) (x ∘ m))

def supported (i : Nat) (M N : Room X) (π : Place.Row X) : Property X :=
  fun L m x => Small L i (N.to m) (track i (M.to m) (N.to m) (π ∘ m) x)

variable (v : View E i i M N π) (x₀ : TermAt E x (localNames i M))
include v x₀

theorem tryAt [Deep i] {u : Obj X} :
    AddressClosure.Tries E i (stage i N u) (track i M N π x) := by
  intro Y L m d f r _ z
  let g := v.pull r
  let b := z.obeys.view
  let q := sayKept b (fixed (along g) (x₀.pull r)) (fixed (along (g.compose b)) (x₀.pull r))
  refine q.congr ?_
  intro Z K n l
  unfold remains
  rw [move,move]
  exact Iff.rfl

theorem giveTable [Deep i] :
    Say E (i+1) (fun L m => Small L i (N.to m)
      (track i (M.to m) (N.to m) (π ∘ m) (x ∘ m))) := by
  let k := (tags (famTy v.target.points)).total
  have p := AddressClosure.allLinks (order (v.target.pull k.drop) k.var)
    (tryAt (v.pull k.drop) (x₀.pull k.drop))
  exact Say.reply k p (Nat.le_refl _)

end

section
/-! Register the test for the whole family at a node separately from the old readings
of its atoms. -/
variable {R : Room X} {σ : Place.Row X}

def demanded (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) :=
  ballot i i N (Ix i (family i M.pt) x)
    (checked i (family i M.pt) N (forwards N π (words i M)) x)

omit [Book] [WithTrees] in
theorem demandMove (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) (m : Y → X) :
    demanded i M N π x ∘ m = demanded i (M.to m) (N.to m) (π ∘ m) (x ∘ m) := by
  unfold demanded
  let A := family i M.pt
  let G := forwards N π (words i M)
  change ballot i i (N.to m) (Ix i A x ∘ m) (checked i A N G x ∘ m) = _
  rw [checkedMove]
  rfl

def rawEntry (i : Nat) (M : Room X) (π : Place.Row X) (x a : Obj X) :=
  Place.raw π (Place.right (lantern i (family i M.pt) (words i M) x) a)

omit [Recipes] [Book] [WithTrees] in
theorem lightAt (N : Room X) (π : Place.Row X) (D : Grid X) (I F f a : Obj X) :
    Place.right (hi (forwards N π D) I F f) a =
      reading N π (Place.right (hi D I F f) a) := by
  funext q t
  simp only [Place.right,hi,forwards,reading,closedAt,Place.no,Place.raw,hold]

omit [Book] [WithTrees] in
theorem lanternAt (i : Nat) (F : Obj X) (N : Room X) (π : Place.Row X) (D : Grid X) (x a : Obj X) :
    Place.right (lantern i F (forwards N π D) x) a =
      reading N π (Place.right (lantern i F D x) a) :=
  lightAt N π D (Ix i F x) F (gate i F x) a

variable (u : View E i i M N π) (x₀ : TermAt E x (localNames i M))
include u x₀

theorem requestAt [Deep i] :
    Small E i N (wants (demanded i M N π x)) := by
  let p := issued (along u) x₀
  have k := p.poll u.target
  rw [Nat.max_self] at k
  exact Small.one u.target k (u.target.coverList p)

theorem rawAt [Deep i] (a₀ : TermAt E a (Ix i (family i M.pt) x)) :
    Place.Fits E N i (rawEntry i M π x a) :=
  u.form (((localWords u.source).lights x₀).part a₀).typed

theorem reuse [Deep i] (v : View E i i N R σ) (a₀ : TermAt E a (Ix i (family i M.pt) x))
    (c : Cover E R (Place.raw σ (signify i N (rawEntry i M π x a)))) :
    Kept E N R σ i i
      (Place.right (lantern i (family i M.pt) (forwards N π (words i M)) x) a)
      (Place.right (lantern i (family i M.pt)
        (forwards R (Place.raw σ π) (words i M)) x) a) := by
  rw [lanternAt, lanternAt]
  exact composeReading u v (((localWords u.source).lights x₀).part a₀)
    ((v.forked (rawAt u x₀ a₀)).mp c)

end

section
/-! Combine the three supports for the subformulas, atoms and whole family in one
step. -/
def bud (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) : AddressClosure.Report (X × Word) :=
  track i (M.to Prod.fst) (N.to Prod.fst) (π ∘ Prod.fst)
    (below i (family i (next M.pt)) (next x) Prod.snd)

def leaf (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) : AddressClosure.Report (X × Word) :=
  wants (signify i (N.to Prod.fst) (rawEntry i (M.to Prod.fst) (π ∘ Prod.fst) (next x) Prod.snd))

def requests (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X) : AddressClosure.Report X :=
  let A := Ix i (family i M.pt) x
  joint (wants (demanded i M N π x)) (joint (allAt A (leaf i M N π x)) (allAt A (bud i M N π x)))

variable (u : View E i i M N π) (x₀ : TermAt E x (localNames i M))
include u x₀

omit [Recipes] [WithTrees] u x₀ in
theorem signEntry [Deep i] (t : Site E i N) (k : Form E I i) (R : Place.Row (X × Word))
    (h : Place.Fits k.bind (N.to Prod.fst) i R) :
    Small E i N (allAt I (wants (signify i (N.to Prod.fst) R))) :=
  let v := t.pull k.drop
  Small.all t k (Small.one v (Place.Fits.sign v h) (v.coverSingle h))

omit [Book] [WithTrees] u x₀ in
theorem reIx (i : Nat) (M : Room X) (x : Obj X) (m : Y → X) :
    Ix i (family i M.pt) x ∘ m = Ix i (family i (M.to m).pt) (x ∘ m) := rfl

omit [Book] [WithTrees] u x₀ in
theorem reName (i : Nat) (M : Room X) (m : Y → X) :
    localNames i M ∘ m = localNames i (M.to m) := rfl

theorem compileLeaves [Deep i] :
    Small E i N (allAt (Ix i (family i M.pt) x) (leaf i M N π x)) := by
  let k := size (famTy u.source.points) x₀
  let R := rawEntry i (M.to Prod.fst) (π ∘ Prod.fst) (next x) Prod.snd
  let m : X × Word → X := Prod.fst
  have z : TermAt k.bind (x ∘ m) (localNames i (M.to m)) := by
    rw [←reName]
    exact x₀.pull k.drop
  have b : TermAt k.bind Prod.snd (Ix i (family i (M.to m).pt) (x ∘ m)) := by
    rw [←reIx]
    exact k.var
  exact signEntry u.target k R (rawAt (u.pull k.drop) z b)

theorem compileAll [Deep i]
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
      TermAt L a (Ix i (family i M.pt) x ∘ m) →
      Small L i (N.to m) (track i (M.to m) (N.to m) (π ∘ m)
        (below i (family i (M.to m).pt) (x ∘ m) a))) :
    Small E i N (requests i M N π x) := by
  let k := size (famTy u.source.points) x₀
  exact Small.both u.target (requestAt u x₀) (Small.both u.target (compileLeaves u x₀)
    (Small.all (T := bud i M N π x) u.target k (h k.drop k.var)))

end

section
/-! The three conditions give pointwise preservation of the question, the guard and
the subformula respectively. -/
omit [Recipes] [Book] [WithTrees] in
theorem hiMove (G : Grid X) (I F f : Obj X) (m : Y → X) :
    hi G I F f ∘ m = hi (G ∘ m) (I ∘ m) (F ∘ m) (f ∘ m) := rfl

omit [Recipes] [Book] [WithTrees] in
theorem reRight (A : Obj X) (m : Y → X) (n : Z → Y) :
    (A ∘ m) ∘ n = A ∘ m ∘ n := rfl

omit [Book] [WithTrees] in
theorem reLamp (i : Nat) (F : Obj X) (D : Grid X) (x : Obj X) (m : Y → X) :
    lantern i F D x ∘ m = lantern i (F ∘ m) (D ∘ m) (x ∘ m) := rfl

omit [Book] [WithTrees] in
theorem reChild (i : Nat) (M : Room X) (x : Obj X) (m : Y → X) :
    child i (family i M.pt) x ∘ m =
      child i (family i (M.to m).pt) (x ∘ m) := rfl

omit [Book] [WithTrees] in
theorem childRow (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X)
    (m : Y → X) (a : Obj Y) :
    Place.right (hi (values i (family i M.pt) N (forwards N π (words i M)))
      (Ix i (family i M.pt) x) (localNames i M) (child i (family i M.pt) x) ∘ m) a =
      meaning i (M.to m) (N.to m) (π ∘ m)
        (below i (family i (M.to m).pt) (x ∘ m) a) := by
  rw [hiMove,valueMove]
  rfl

omit [WithTrees] in
theorem reBud (i : Nat) (M N : Room X) (π : Place.Row X) (x : Obj X)
    (m : Y → X) (a : Obj Y) (L : Base Y) (d : AddressClosure.Field Y) (h : Place.Row Y) :
    bud i M N π x L (fun z => (m z, a z)) d h =
    Kept L (N.to m) d.room h i i
      (meaning i (M.to m) (N.to m) (π ∘ m)
        (below i (family i (M.to m).pt) (x ∘ m) a))
      (meaning i (M.to m) d.room (Place.raw h (π ∘ m))
        (below i (family i (M.to m).pt) (x ∘ m) a)) := by
  let f := fun z => (m z,a z)
  have w :
      below i (family i (next M.pt)) (next x) Prod.snd ∘ f =
        below i (family i (M.to m).pt) (x ∘ m) a := rfl
  unfold bud track
  rw [w]
  rfl

variable {d : AddressClosure.Field Y} (u : View E i i M N π) (x₀ : TermAt E x (localNames i M))
    (r : Arrow L E m) {h : Place.Row Y} (v : View L i i (N.to m) d.room h)
    (c : requests i M N π x L m d h)
include u x₀ r v c

theorem readyAtoms [Deep i] :
    Moves L (N.to m) d.room h i i i (Ix i (family i M.pt) x ∘ m)
      (lantern i (family i (M.to m).pt) (forwards (N.to m) (π ∘ m) (words i (M.to m))) (x ∘ m))
      (lantern i (family i (M.to m).pt) (forwards d.room (Place.raw h (π ∘ m))
        (words i (M.to m))) (x ∘ m)) := by
  refine ⟨(size (famTy u.source.points) x₀).wk r,?_⟩
  intro Z K n a l a₀
  let e := r.comp l
  rw [reRight] at a₀
  have b := c.2.1 l a₀
  rw [reIx] at a₀
  have t := x₀.pull e
  rw [reName] at t
  rw [reLamp,reLamp]
  exact reuse (u.pull e) t (v.pull l) a₀ b

omit v in
theorem readyChildren [Deep i] :
    Moves L (N.to m) d.room h i i i (Ix i (family i M.pt) x ∘ m)
      (hi (values i (family i (M.to m).pt) (N.to m)
        (forwards (N.to m) (π ∘ m) (words i (M.to m))))
        (Ix i (family i M.pt) x ∘ m) (localNames i M ∘ m) (child i (family i M.pt) x ∘ m))
      (hi (values i (family i (M.to m).pt) d.room (forwards d.room
        (Place.raw h (π ∘ m)) (words i (M.to m))))
        (Ix i (family i M.pt) x ∘ m) (localNames i M ∘ m) (child i (family i M.pt) x ∘ m)) := by
  refine ⟨(size (famTy u.source.points) x₀).wk r,?_⟩
  intro Z K n a l a₀
  rw [reIx,reName,reChild,childRow,childRow]
  rw [reRight] at a₀
  exact Eq.mp (reBud i M N π x (m ∘ n) a K (d.to n) (h ∘ n)) (c.2.2 l a₀)

theorem finishAt [Deep i] : track i M N π x L m d h := by
  have e := c.1
  change Cover L d.room (Place.raw h (demanded i M N π x ∘ m)) at e
  rw [demandMove] at e
  exact connect (along (u.pull r)) (along ((u.pull r).compose v)) v (x₀.pull r)
    (readyAtoms u x₀ r v c) (readyChildren u x₀ r c) e

end

section
/-! Read the guard at each child name and take bounded existence of the conjunction of
the guard with the condition. -/
def applied (A B g : Obj X) : Panel X := fun q a => val (A q) (B q) (g q) a
def together (i : Nat) (F t : Obj X) (A B : Panel X) : Panel X :=
  fun q a => conjoin i (next F) (next t) (Function.uncurry A) (Function.uncurry B) (q,a)
def boundedSome (i : Nat) (F t I : Obj X) (A B : Panel X) :=
  witness i F t I (assemble I (Name i F) (together i F t A B))

omit [Book] [WithTrees] in
theorem conjoinMove (i : Nat) (F t x y : Obj X) (m : Y → X) :
    conjoin i F t x y ∘ m = conjoin i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := rfl

omit [Book] [WithTrees] in
theorem togetherAt (i : Nat) (F t : Obj X) (A B : Panel X) (a : Obj X) :
    atIndex (together i F t A B) a =
      conjoin i F t (atIndex A a) (atIndex B a) := by
  exact conjoinMove i (next F) (next t) (Function.uncurry A) (Function.uncurry B)
    (fun q => (q,a q))

omit [Recipes] [Book] [WithTrees] in
theorem splitGuard (i : Nat) (G H : Grid X) (a : Obj X) :
    Place.right (guardPair i G H) a = both i (Place.right G a) (Place.right H a) := rfl

variable (s : Sense E i i F M D) (h : Lit E F M D t)
variable {A B : Panel X} {G H : Grid X}
include s

theorem identity [Deep i] (x₀ : TermAt E x (Name i F)) :
    Represents E i F M D x (formula i F M D x) :=
  ⟨x₀,fixed s x₀,by intro _ _ _ _ _ _; exact Iff.rfl⟩

theorem gatesRead [Deep i] (k : Form E I i) (f₀ : TermAt E f (line I (Name i F))) :
    Indexed E i F M D I (applied I (Name i F) f) (hi (values i F M D) I (Name i F) f) := by
  refine ⟨k,?_⟩
  intro Y L m a r a₀
  rw [hiMove,valueMove]
  exact identity (s.pull r) (use (k.wk r) (s.namesTy.wk r) (f₀.pull r) a₀)

include h
theorem Indexed.conjunction [Deep i] (p : Indexed E i F M D I A G) (q : Indexed E i F M D I B H) :
    Indexed E i F M D I (together i F t A B) (guardPair i G H) := by
  refine ⟨p.size,?_⟩
  intro Y L m a r a₀
  change Represents L i (F ∘ m) (M.to m) (D ∘ m)
    (atIndex (together i (F ∘ m) (t ∘ m) (A ∘ m) (B ∘ m)) a)
    (Place.right (guardPair i (G ∘ m) (H ∘ m)) a)
  rw [togetherAt,splitGuard]
  exact (p.item r a₀).and (s.pull r) (h.pull r) (q.item r a₀)

theorem Indexed.some [Deep i] (p : Indexed E i F M D I A G) (q : Indexed E i F M D I B H) :
    Represents E i F M D (boundedSome i F t I A B) (someAt M I (guardPair i G H)) :=
  ((p.conjunction s h q).range s).existsAt s h

end

section
/-! Express guarded pointwise matching between any two small families of branches. -/
abbrev Array₂ (X : Type) := X → Word → Word → Word
def rowAt (B : Array₂ X) (a : Obj X) : Panel X := fun q => B q (a q)
def reverse (B : Array₂ X) : Array₂ X := fun q a b => B q b a

def matchAt (i : Nat) (F t J : Obj X) (A B : Panel X) (R : Array₂ X) : Panel X :=
  fun q a => implication i (next F) (next t) (Function.uncurry A)
    (boundedSome i (next F) (next t) (next J) (B ∘ Prod.fst) (Function.uncurry R)) (q,a)

def matching (i : Nat) (F t I J : Obj X) (A B : Panel X) (R : Array₂ X) :=
  universal i F t I (assemble I (Name i F) (matchAt i F t J A B R))

def agreeing (i : Nat) (F t I J : Obj X) (A B : Panel X) (R : Array₂ X) :=
  conjoin i F t (matching i F t I J A B R) (matching i F t J I B A (reverse R))

omit [Book] [WithTrees] in
theorem implicationMove (i : Nat) (F t x y : Obj X) (m : Y → X) :
    implication i F t x y ∘ m = implication i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := rfl

omit [Book] [WithTrees] in
theorem matchHere (i : Nat) (F t J : Obj X) (A B : Panel X) (R : Array₂ X)
    (m : Y → X) (a : Obj Y) :
    atIndex (matchAt i F t J A B R ∘ m) a =
      implication i (F ∘ m) (t ∘ m) (atIndex (A ∘ m) a)
        (boundedSome i (F ∘ m) (t ∘ m) (J ∘ m) (B ∘ m) (rowAt (R ∘ m) a)) :=
  implicationMove i (next F) (next t) (Function.uncurry A)
    (boundedSome i (next F) (next t) (next J) (B ∘ Prod.fst) (Function.uncurry R))
    (fun q => (m q,a q))

omit [Recipes] [Book] [WithTrees] in
theorem requiredHere (i : Nat) (M : Room X) (J : Obj X) (G H : Grid X) (C : Place.Matrix X)
    (m : Y → X) (a : Obj Y) :
    Place.right (requireMatch i M J G H C ∘ m) a =
      arrowTo i (M.to m) (Place.right (G ∘ m) a)
        (someAt (M.to m) (J ∘ m) (guardPair i (H ∘ m) (slice (C ∘ m) a))) := rfl

structure Entries (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I J : Obj X) (R : Array₂ X) (C : Place.Matrix X) : Prop where
  entry : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y},
    Arrow L E m → TermAt L a (I ∘ m) → TermAt L b (J ∘ m) →
    Represents L i (F ∘ m) (M.to m) (D ∘ m)
      (atIndex (rowAt (R ∘ m) a) b) (Place.right (slice (C ∘ m) a) b)

namespace Entries
variable {J : Obj X} {A B : Panel X} {R : Array₂ X} {C : Place.Matrix X}
variable {G H : Grid X} (p : Entries E i F M D I J R C)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Entries L i (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (J ∘ m) (R ∘ m) (C ∘ m) :=
  ⟨fun l => p.entry (r.comp l)⟩

omit [WithTrees] in
theorem switch : Entries E i F M D J I (reverse R) (turn C) :=
  ⟨fun r b₀ a₀ => p.entry r a₀ b₀⟩

omit [WithTrees] in
theorem fromRow (k : Form E J i) (a₀ : TermAt E a I) :
    Indexed E i F M D J (rowAt R a) (slice C a) :=
  ⟨k,fun r b₀ => p.entry r (a₀.pull r) b₀⟩

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (l : Indexed E i F M D I A G) (r : Indexed E i F M D J B H)
include s h l r
theorem pairs [Deep i] : Indexed E i F M D I (matchAt i F t J A B R) (requireMatch i M J G H C) := by
  refine ⟨l.size,?_⟩
  intro Y L m a u a₀
  rw [matchHere,requiredHere]
  let c := (p.pull u).fromRow (r.size.wk u) a₀
  exact (l.item u a₀).implies (s.pull u) (h.pull u) ((r.pull u).some (s.pull u) (h.pull u) c)

theorem covers [Deep i] : Represents E i F M D (matching i F t I J A B R) (coversEach i M I J G H C) :=
  ((p.pairs s h l r).range s).all s h

theorem compared [Deep i] : Represents E i F M D (agreeing i F t I J A B R) (compareAt i M I J G H C) :=
  (p.covers s h l r).and s h (p.switch.covers s h r l)

end Entries

end

section
/-! Compare names by recursion on the left name. Each recursive result maps a right
name to a local formula. -/
def answerType (i : Nat) (F : Obj X) := line (Name i (Name i F)) (Name i F)
def cross (i : Nat) (F I g y : Obj X) : Array₂ X :=
  fun q a b => val (Name i (Name i F) q) (Name i F q)
    (val (I q) (answerType i F q) (g q) a)
    (val (Ix i (Name i F) y q) (Name i (Name i F) q) (child i (Name i F) y q) b)
def compareBody (i : Nat) (F t I f g y : Obj X) :=
  agreeing i F t I (Ix i (Name i F) y) (applied I (Name i F) f)
    (applied (Ix i (Name i F) y) (Name i F) (gate i (Name i F) y)) (cross i F I g y)
def matchFunction (i : Nat) (F t I f g : Obj X) :=
  funOf (Name i (Name i F)) (Name i F) (compareBody i (next F) (next t) (next I) (next f) (next g) Prod.snd)

def readArray (V : Grid X) (R : Array₂ X) : Place.Matrix X :=
  fun q a b => V q (R q a b)
variable (s : Sense E i i F M D)
include s
theorem answerTypeAt [Deep i] : Form E (answerType i F) (i+1) :=
  (funSpace (decode s).namesTy s.namesTy).level (Nat.max_self _)

variable (k : Form E I i) (g₀ : TermAt E g (line I (answerType i F)))
include k g₀
theorem crossAt [Deep i] (y₀ : TermAt E y (Name i (Name i F))) :
    Entries E i F M D I (Ix i (Name i F) y) (cross i F I g y)
      (readArray (values i F M D) (cross i F I g y)) := by
  refine ⟨?_⟩
  intro Y L m a b r a₀ b₀
  let u := s.pull r
  let t := use (k.wk r) (answerTypeAt u) (g₀.pull r) a₀
  let z := (decode u).sub (y₀.pull r) b₀
  have e := identity u (use (decode u).namesTy u.namesTy t z)
  change Represents L i (F ∘ m) (M.to m) (D ∘ m) _
    (Place.right (values i F M D ∘ m) (call (Name i (Name i F) ∘ m) (Name i F ∘ m) (call (I ∘ m) (answerType i F ∘ m) (g ∘ m) a)
      (below i (Name i (F ∘ m)) (y ∘ m) b)))
  rw [valueMove]
  exact e

variable (h : Lit E F M D t) (f₀ : TermAt E f (line I (Name i F)))
include h f₀
theorem compareBodyAt [Deep i] (y₀ : TermAt E y (Name i (Name i F))) :
    TermAt E (compareBody i F t I f g y) (Name i F) :=
  ((crossAt s k g₀ y₀).compared s h (gatesRead s k f₀)
    (gatesRead s (size s.namesTy y₀) (gates s.namesTy y₀))).code

theorem matchFunctionAt [Deep i] : TermAt E (matchFunction i F t I f g) (answerType i F) := by
  let A := (decode s).namesTy
  let r := A.drop
  exact funLam A s.namesTy
    (compareBodyAt (s.pull r) (k.wk r) (g₀.pull r) (h.pull r) (f₀.pull r) A.var)

end

section
/-! W-elimination forms the guard function comparing two names and gives its
judgemental computation on open terms. -/
def compareAction (i : Nat) (F t a g : Obj X) :=
  matchFunction i F t (classOf i (Name i F) a) (guardAt i (Name i F) a)
    (restrict i (i+1) (classOf i (Name i F) a) (answerType i F) g)

def compareStep (i : Nat) (F t : Obj X) : ObjectTrees.Handler X :=
  fun q a _ g => compareAction i (next (next F)) (next (next t))
    (next Prod.snd) Prod.snd ((q,a),g)

def compareNames (i : Nat) (F t : Obj X) :=
  Canopy.iterate (i+1) (i+1) (label i (Name i F)) (span i (Name i F))
    (answerType i F) (compareStep i F t)

def equalNames (i : Nat) (F t x y : Obj X) :=
  call (Name i (Name i F)) (Name i F) (call (Name i (Name i F)) (answerType i F) (compareNames i F t) x) y

omit [Book] [WithTrees] in
theorem universalMove (i : Nat) (F t I g : Obj X) (m : Y → X) :
    universal i F t I g ∘ m =
      universal i (F ∘ m) (t ∘ m) (I ∘ m) (g ∘ m) := rfl

omit [Recipes] [Book] [WithTrees] in
theorem assembleMove (I F : Obj X) (A : Panel X) (m : Y → X) :
    assemble I F A ∘ m = assemble (I ∘ m) (F ∘ m) (A ∘ m) := rfl

omit [Book] [WithTrees] in
theorem panelMove (i : Nat) (F t J : Obj X) (A B : Panel X) (R : Array₂ X) (m : Y → X) :
    matchAt i F t J A B R ∘ m =
      matchAt i (F ∘ m) (t ∘ m) (J ∘ m) (A ∘ m) (B ∘ m) (R ∘ m) := by
  funext q a
  let u := matchHere i F t J A B R m (hold a)
  let v := matchHere i (F ∘ m) (t ∘ m) (J ∘ m) (A ∘ m) (B ∘ m) (R ∘ m) id (hold a)
  exact (congrFun u q).trans (congrFun v q).symm

omit [Book] [WithTrees] in
theorem matchingMove (i : Nat) (F t I J : Obj X) (A B : Panel X) (R : Array₂ X)
    (m : Y → X) :
    matching i F t I J A B R ∘ m =
      matching i (F ∘ m) (t ∘ m) (I ∘ m) (J ∘ m) (A ∘ m) (B ∘ m) (R ∘ m) := by
  unfold matching
  rw [universalMove, assembleMove, panelMove]
  rfl

omit [Book] [WithTrees] in
theorem agreeingMove (i : Nat) (F t I J : Obj X) (A B : Panel X) (R : Array₂ X)
    (m : Y → X) :
    agreeing i F t I J A B R ∘ m =
      agreeing i (F ∘ m) (t ∘ m) (I ∘ m) (J ∘ m) (A ∘ m) (B ∘ m) (R ∘ m) :=
  by
    unfold agreeing
    rw [conjoinMove,matchingMove,matchingMove]
    rfl

omit [Book] [WithTrees] in
theorem compareBodyMove (i : Nat) (F t I f g y : Obj X) (m : Y → X) :
    compareBody i F t I f g y ∘ m =
      compareBody i (F ∘ m) (t ∘ m) (I ∘ m) (f ∘ m) (g ∘ m) (y ∘ m) :=
  agreeingMove i F t I (Ix i (Name i F) y) (applied I (Name i F) f)
    (applied (Ix i (Name i F) y) (Name i F) (gate i (Name i F) y)) (cross i F I g y) m

omit [Book] [WithTrees] in
theorem matchFunctionMove (i : Nat) (F t I f g : Obj X) (m : Y → X) :
    matchFunction i F t I f g ∘ m =
      matchFunction i (F ∘ m) (t ∘ m) (I ∘ m) (f ∘ m) (g ∘ m) :=
  congrArg (funOf (Name i (Name i F) ∘ m) (Name i F ∘ m)) (compareBodyMove i (next F) (next t) (next I) (next f) (next g) Prod.snd
    (fun q : Y × Word => (m q.1,q.2)))

omit [Book] [WithTrees] in
theorem actionMove (i : Nat) (F t a g : Obj X) (m : Y → X) :
    compareAction i F t a g ∘ m =
    compareAction i (F ∘ m) (t ∘ m) (a ∘ m) (g ∘ m) :=
  matchFunctionMove i F t (classOf i (Name i F) a) (guardAt i (Name i F) a)
    (restrict i (i+1) (classOf i (Name i F) a) (answerType i F) g) m

omit [Book] [WithTrees] in
theorem acting (i : Nat) (F t : Obj X) (m : Y → X) (a b g : Obj Y) :
    ObjectTrees.applied (compareStep i F t ∘ m) a b g = compareAction i (F ∘ m) (t ∘ m) a g :=
  actionMove i (next (next F)) (next (next t)) (next Prod.snd) Prod.snd
    (fun q => ((m q,a q),g q))

variable (s : Sense E i i F M D) (h : Lit E F M D t)
include s

theorem restrictAnswers [Deep i] (a₀ : TermAt E a (label i (Name i F)))
    (g₀ : TermAt E g (line (see (i+1) (label i (Name i F)) (span i (Name i F)) a) (answerType i F))) :
    TermAt E (restrict i (i+1) (classOf i (Name i F) a) (answerType i F) g)
      (line (classOf i (Name i F) a) (answerType i F)) :=
  restrictAt (arity s.namesTy a₀) (answerTypeAt s) (g₀.conv
    (funEq ((spine s.namesTy).field a₀) (spanBeta s.namesTy a₀) (answerTypeAt s).same))

include h
theorem stepTyped [Deep i] :
    Canopy.Step E (i+1) (label i (Name i F)) (span i (Name i F))
      (answerType i F) (compareStep i F t) := by
  intro Y L m a b g r a₀ _ g₀
  rw [acting]
  let v := s.pull r
  exact matchFunctionAt v (arity v.namesTy a₀) (restrictAnswers v a₀ g₀)
    (h.pull r) (gateAt v.namesTy a₀)

theorem compareNamesAt [Deep i] :
    TermAt E (compareNames i F t) (line (Name i (Name i F)) (answerType i F)) :=
  (spine s.namesTy).iterates (answerTypeAt s) (stepTyped s h)

theorem equalNamesAt [Deep i] (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F))) :
    TermAt E (equalNames i F t x y) (Name i F) :=
  use (decode s).namesTy s.namesTy
    (use (decode s).namesTy (answerTypeAt s) (compareNamesAt s h) x₀) y₀

end

end Mahlo.VTree.Guard
end Annotated.Layered
