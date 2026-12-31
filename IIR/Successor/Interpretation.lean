module

public import IIR.Successor.Quantifiers

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 440000
set_option maxRecDepth 3800
namespace Annotated.Layered.StableTest.Width.SameLevel.Citation
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {i j : Nat} {A C T a b c e f I x y z w : Obj X}
variable {M N : Room X} {G D : Grid X} {s : Ops X}

section
open Annotated.Layered.Script.Arithmetic hiding K
variable {B u v t : Obj X} {α β γ : Mahlo.Place.Row X}
variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}
variable [Deep i] {p : Sheet E M i}
variable {d k l : Nat} {U₀ : Window E i d A C M N p H}

section
/-! Track a matched pair through both orientations of the clause.
There is no appeal to symmetry of the comparison in the new room. -/
variable {J : Obj X} {P' Q' : Grid X} {R R' : Mahlo.Place.Matrix X}

theorem Read.findSmall (e : Spans E i C I i) (a : Form E I i)
    (h : Read (U₀.pull a.drop) k (Atom (P ∘ Prod.fst) Prod.snd) (Atom (Q ∘ Prod.fst) Prod.snd))
    (z : k+3 ≤ d) : Read U₀ (k+3) (someAt M I P) (someAt N I Q) :=
  (Read.allSmall (P := denied M P) (Q := denied N Q) a e (h.negate (by omega)) (by omega)).negate z

theorem Read.arrowAt (a : Read U₀ k α α') (b : Read U₀ k β β')
    (z : k+3 ≤ d) :
    Read U₀ (k+3) (arrowTo (i+1) M α β) (arrowTo (i+1) N α' β') :=
  ((a.lift (Nat.le_succ _)).andAt (b.negate (by omega)) (by omega)).negate z

structure Match (U₀ : Window E i d A C M N p H) (I J : Obj X)
    (P Q P' Q' : Grid X) (R R' : Mahlo.Place.Matrix X) : Prop where
  left : Form E I i
  right : Form E J i
  first : Spans E i C I i
  last : Spans E i C J i
  l : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a}, (r : Arrow L E m) → TermAt L a (I ∘ m) →
    Read (U₀.pull r) 0 (Atom (P ∘ m) a) (Atom (P' ∘ m) a)
  r : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b}, (r : Arrow L E m) → TermAt L b (J ∘ m) →
    Read (U₀.pull r) 0 (Atom (Q ∘ m) b) (Atom (Q' ∘ m) b)
  compare : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b}, (r : Arrow L E m) →
    TermAt L a (I ∘ m) → TermAt L b (J ∘ m) →
    Read (U₀.pull r) 0 (Atom (slice (R ∘ m) a) b) (Atom (slice (R' ∘ m) a) b)

namespace Match
variable (w₀ : Match U₀ I J P Q P' Q' R R')
include w₀
theorem swap : Match U₀ J I Q P Q' P' (turn R) (turn R') :=
  ⟨w₀.right,w₀.left,w₀.last,w₀.first,w₀.r,w₀.l,fun r y₀ x₀ => w₀.compare r x₀ y₀⟩

theorem single (a₀ : TermAt E a I) (z : 4 ≤ d) :
    Read U₀ 4 (someAt M J (guardPair (i+1) Q (slice R a)))
      (someAt N J (guardPair (i+1) Q' (slice R' a))) := by
  let r := w₀.right.drop
  let x := w₀.right.var
  exact Read.findSmall w₀.last w₀.right
    ((w₀.r r x).andAt (w₀.compare r (a₀.pull r) x) (by omega)) z

theorem pull (r : Arrow L E m) :
    Match (U₀.pull r) (I ∘ m) (J ∘ m) (P ∘ m) (Q ∘ m) (P' ∘ m) (Q' ∘ m) (R ∘ m) (R' ∘ m) :=
  ⟨w₀.left.wk r,w₀.right.wk r,w₀.first.pull r,w₀.last.pull r,
    fun e => w₀.l (r.comp e), fun e => w₀.r (r.comp e), fun e => w₀.compare (r.comp e)⟩

theorem forward (z : 8 ≤ d) :
    Read U₀ 8 (coversEach (i+1) M I J P Q R) (coversEach (i+1) N I J P' Q' R') := by
  let r := w₀.left.drop
  let x := w₀.left.var
  refine Read.allSmall w₀.left w₀.first ?_ z
  exact ((w₀.l r x).lift (Nat.zero_le 4)).arrowAt ((w₀.pull r).single x (by omega)) (by omega)

theorem pair (z : 9 ≤ d) :
    Read U₀ 9 (compareAt (i+1) M I J P Q R) (compareAt (i+1) N I J P' Q' R') :=
  (w₀.forward (by omega)).andAt (w₀.swap.forward (by omega)) z

end Match

end

section
variable {R R' : Mahlo.Place.Matrix X}

section
/-! An old relation on a fixed pair of names can itself be
registered as one block of the alphabet. -/
def atPair (R : Mahlo.Place.Matrix X) (x y : Obj X) := Atom (slice R x) y
def pairRows (i : Nat) (A : Obj X) (R : Mahlo.Place.Matrix X) : Grid X :=
  fun q t => R q (fstAt (i+1) (i+1) A A (K t) q) (sndAt (i+1) (i+1) A A (K t) q)

structure MatrixRows (E : Base X) (i : Nat) (A : Obj X) (M : Room X)
    (R : Mahlo.Place.Matrix X) : Prop where
  size : Form E A (i+1)
  fixed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y}, Arrow L E m → TermAt L x (A ∘ m) →
    TermAt L y (A ∘ m) → Fixed L (M.to m) (i+1) (atPair (R ∘ m) x y)

namespace MatrixRows
variable (g : MatrixRows E i A M R)
include g
omit [Deep i] in
theorem pull (r : Arrow L E m) :
    MatrixRows L i (A ∘ m) (M.to m) (R ∘ m) := ⟨g.size.wk r,fun k => g.fixed (r.comp k)⟩

def page (d : TermAt E x A) : Sheet E M i where
  A := Duo (i+1) (i+1) A A
  G := pairRows i A R
  batch := by
    refine ⟨(duo g.size g.size).level (Nat.max_self _),?_⟩
    intro Y L m t r z
    let u := g.size.wk r
    exact g.fixed r (projectA u u z) (projectB u u z)
  seed := ⟨_,putAt g.size g.size d d⟩

omit [Deep i] in
theorem atEq (a₀ : EqAt E x a A) (b₀ : EqAt E y b A) (w₀ : Here E M w) :
    Has E (atPair R x y) w ↔ Has E (atPair R a b) w := by
  let f : Batch E M (i+1) (i+1) A (fun q t => R q t (y q)) :=
    ⟨g.size,fun r u => g.fixed r u (b₀.first.pull r)⟩
  let k : Batch E M (i+1) (i+1) A (slice R a) := ⟨g.size,fun r u => g.fixed r (a₀.second.pull r) u⟩
  exact (atomEq f a₀ w₀).trans (atomEq k b₀ w₀)

theorem recode (x₀ : TermAt E x A) (y₀ : TermAt E y A) :
    Coincide E M (Atom (pairRows i A R) (Annotated.Layered.StableTest.Width.put (i+1) (i+1) A A x y)) (atPair R x y) := by
  intro Y L m w r w₀
  exact (g.pull r).atEq ((insertedA g.size g.size x₀ y₀).pull r)
    ((insertedB g.size g.size x₀ y₀).pull r) w₀

end MatrixRows

omit [Deep i] in
theorem Sheet.Prints.along {q : Sheet E M i} (h : q.Prints α) (e : Coincide E M α β) :
    q.Prints β := by
  obtain ⟨x,a,b⟩ := h
  exact ⟨x,a,fun r u => (b r u).trans (e r u)⟩

end

section
theorem Read.rename (g : Read U₀ k α β) (h : Fixed E M (i+1) γ) (e : Coincide E M α γ) :
    Read U₀ k γ β := by
  refine ⟨h,g.new,g.saved.along e,?_⟩
  obtain ⟨a,x,u,v⟩ := g.quoted
  exact ⟨a,x,fun r w₀ => (u r w₀).trans (e r w₀),v⟩

structure Loaded (U₀ : Window E i d A C M N p H) (B : Obj X) (G : Grid X) (f : Obj X) : Prop where
  issued : FamilyMap p B G f
  early : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x},
    (r : Arrow L E m) → TermAt L x (B ∘ m) →
      ((U₀.chain.row 0).pull r).Prints (Atom (G ∘ m) x)

namespace Loaded
theorem issue {q : Sheet E M i} (e : (U₀.chain.row 0).Contains q) :
    ∃ f, Loaded U₀ q.A q.G f := by
  obtain ⟨f,h⟩ := Sheet.bind (Sheet.Contains.through U₀.paid
    (Sheet.Contains.through (U₀.chain.mono (Nat.zero_le _)) e))
  exact ⟨f,h,e⟩

variable (h : Loaded U₀ B G f)
include h
theorem pull (r : Arrow L E m) : Loaded (U₀.pull r) (B ∘ m) (G ∘ m) (f ∘ m) :=
  ⟨h.issued.pull r,fun e => h.early (r.comp e)⟩

theorem read (x₀ : TermAt E x B) :
    Read U₀ 0 (Atom G x) (Atom (hi H B p.A f) x) :=
  ⟨h.issued.batch.part x₀,(h.issued.batchAt U₀.ticket.new).part x₀,h.early (.refl _) x₀,
    h.issued.dual N H x₀⟩
end Loaded

def relabel (i : Nat) (A : Obj X) (G : Grid X) : Mahlo.Place.Matrix X :=
  fun q x y => G q ((times (i+1) (i+1) (A q) (A q)).pair x y)

theorem Loaded.comparison (h : Loaded U₀ (Duo (i+1) (i+1) A A) (pairRows i A R) f)
    (b : MatrixRows E i A M R) (x₀ : TermAt E x A) (y₀ : TermAt E y A) :
    Read U₀ 0 (atPair R x y)
      (atPair (relabel i A (hi H (Duo (i+1) (i+1) A A) p.A f)) x y) :=
  (h.read (putAt b.size b.size x₀ y₀)).rename (b.fixed (.refl _) x₀ y₀) (b.recode x₀ y₀)

end

section
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.VTree (Name Ix size gates below)
open Annotated.Layered.Mahlo.VTree.DomainTests (Deck)
variable [Recipes] [WithTrees] [WithComputation]
  {F : Obj X} {S D' : Deck X}
  {U₁ : Window E i d (Name i F) (Initial.carrier i F) M N p H}
open Annotated.Layered.Mahlo.VTree.DomainTests

section
def faces (S : Deck X) : Mahlo.Place.Matrix X := fun q => (S q).pair

structure Retype (U₁ : Window E i d (Name i F) (Initial.carrier i F) M N p H) (S D' : Deck X) : Prop where
  source : Sense E i (i+1) F M S
  guard : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x}, (r : Arrow L E m) → TermAt L x (F ∘ m) →
    Read (U₁.pull r) 0 (Atom (marks S ∘ m) x) (Atom (marks D' ∘ m) x)
  face : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y}, (r : Arrow L E m) →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Read (U₁.pull r) 0 (atPair (faces S ∘ m) x y) (atPair (faces D' ∘ m) x y)

namespace Retype
variable (h : Retype U₁ S D')
include h

omit [WithComputation] [WithTrees] in
theorem pull (r : Arrow L E m) : Retype (F:= F ∘ m) (U₁.pull r) (S ∘ m) (D' ∘ m) :=
  ⟨h.source.pull r,fun t => h.guard (r.comp t),fun t => h.face (r.comp t)⟩

omit [WithComputation] in
theorem light (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    Read U₁ 0 (Mahlo.VTree.DomainTests.visible i F S x a) (Mahlo.VTree.DomainTests.visible i F D' x a) := by
  let f₀ := h.source.core.syntaxTy
  exact h.guard (.refl E) (use (size f₀ x₀) f₀ (Mahlo.VTree.gates f₀ x₀) a₀)

theorem together (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Match U₁ (Ix i F x) (Ix i F y) (lantern i F S x) (lantern i F S y)
      (lantern i F D' x) (lantern i F D' y) (cells i (i+1) F M S x y) (cells i (i+1) F N D' x y) := by
  let f₀ := h.source.core.syntaxTy
  refine ⟨size f₀ x₀,size f₀ y₀,Initial.branch f₀ x₀ (size f₀ x₀),Initial.branch f₀ y₀ (size f₀ y₀),
    fun r a => (h.pull r).light (x₀.pull r) a, fun r b => (h.pull r).light (y₀.pull r) b,?_⟩
  intro Y L m a b r a₀ b₀
  let e := h.source.core.pull r
  exact h.face r (e.sub (x₀.pull r) a₀) (e.sub (y₀.pull r) b₀)

theorem membership (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (z : 4 ≤ d) : Read U₁ 4 (Annotated.Layered.Mahlo.VTree.DomainTests.member i (i+1) F M S x y) (Annotated.Layered.Mahlo.VTree.DomainTests.member i (i+1) F N D' x y) := by
  let f₀ := h.source.core.syntaxTy
  let a := size f₀ y₀
  let r := a.drop
  let b := a.var
  let c := h.face r (x₀.pull r) ((h.source.core.pull r).sub (y₀.pull r) b)
  exact Read.findSmall (P := guardPair (i+1) (lantern i F S y) (checks i (i+1) F M S false x y))
    (Q := guardPair (i+1) (lantern i F D' y) (checks i (i+1) F N D' false x y))
    (Initial.branch f₀ y₀ a) a (((h.pull r).light (y₀.pull r) b).andAt c (by omega)) z
end Retype

end

section
/-! The proposed new comparison satisfies the *old* recursive
matching equation, now at every condition of the new room. -/
omit [Recipes] [WithTrees] [WithComputation] in
theorem Transfer.converted (t₀ : Transfer E i C M N p H)
    (a : Dual p N H α α') (b : Dual p N H β β') (e : Coincide E M α β) :
    Coincide E N α' β' := by
  obtain ⟨x,u,h,g⟩ := a
  have k : Coincide E N (Atom H x) β' := t₀.recover b u (fun r w => (h r w).trans (e r w))
  intro Y L m v r w
  exact (g r w).symm.trans (k r w)

namespace Retype
theorem reopened (h : Retype U₁ S D') (z : 9 ≤ d) :
    Sense E i (i+1) F N D' := by
  refine ⟨⟨h.source.core.syntaxTy,U₁.ticket.tgt,Nat.le_succ _,fun r x => (h.guard r x).new⟩,
    fun r x y => (h.face r x y).new,?_⟩
  intro Y L m x y w r x₀ y₀ w₀
  let a := h.face r x₀ y₀
  let b := ((h.pull r).together x₀ y₀).pair z
  exact (U₁.ticket.pull r).converted a.quoted b.quoted
    (fun e u => h.source.split (r.comp e) (x₀.pull e) (y₀.pull e) u) (.refl _) w₀
end Retype

namespace SummitData
variable (s₀ : Sense E i (i+1) F M S)
include s₀

omit [WithComputation] in
theorem facesAt : MatrixRows E i (Name i F) M (faces S) :=
  ⟨s₀.core.namesTy,fun r => s₀.stable r⟩

def gatesPage (f₀ : TermAt E f F) : Sheet E M i :=
  ⟨F,marks S,⟨s₀.core.syntaxTy,fun r => s₀.core.light r⟩,⟨_,f₀⟩⟩
def namesPage (x₀ : TermAt E x (Name i F)) : Sheet E M i := (facesAt s₀).page x₀

def bothPages (f₀ : TermAt E f F) (x₀ : TermAt E x (Name i F)) : Sheet E M i :=
  Sheet.union s₀.core.site (gatesPage s₀ f₀) (namesPage s₀ x₀)

def change (i : Nat) (F A a b : Obj X) (H : Grid X) : Deck X :=
  fun r => ⟨hi H F A a r, relabel i (Name i F)
    (hi H (Duo (i+1) (i+1) (Name i F) (Name i F)) A b) r⟩

omit [WithComputation] in
theorem transfer [BottomRoom] (f₀ : TermAt E f F) (x₀ : TermAt E x (Name i F))
    (h : U₁.chain.row 0 = bothPages s₀ f₀ x₀) :
    ∃ D' g, Retype U₁ S D' ∧ FamilyMap p F (marks S) g ∧ marks D' = hi H F p.A g := by
  have a : (U₁.chain.row 0).Contains (gatesPage s₀ f₀) := by
    rw [h]
    exact Sheet.unionLeft s₀.core.site _ _
  have b : (U₁.chain.row 0).Contains (namesPage s₀ x₀) := by
    rw [h]
    exact Sheet.unionRight s₀.core.site _ _
  obtain ⟨g,e⟩ := Loaded.issue (U₀ := U₁) a
  obtain ⟨t,k⟩ := Loaded.issue (U₀ := U₁) b
  refine ⟨change i F p.A g t H,g,⟨s₀,fun r u => (e.pull r).read u,?_⟩,e.issued,rfl⟩
  intro Y L m x y r u v
  exact Loaded.comparison (U₀ := U₁.pull r) (R := faces S ∘ m) (f := t ∘ m)
    (k.pull r) ((facesAt s₀).pull r) u v
end SummitData

end

end

end

end

section
/-! The positive and negative clauses of the existing pure grammar
are evaluated through three connectives and the original atoms. -/
open SetLogic (F Pure cons)
open IIR.Beth (Frame Diagram)

inductive Branch : Nat → Type where
  | atom : {k : Nat} → Fin k → Fin k → Branch k
  | anti : {k : Nat} → Branch k → Branch k
  | pair : {k : Nat} → Branch k → Branch k → Branch k
  | each : {k : Nat} → Branch (k+1) → Branch k

namespace Branch
variable {k : Nat}
def length : {k : Nat} → Branch k → Nat
  | _, .atom _ _ => 4
  | _, .anti p => p.length + 1
  | _, .pair p q => max p.length q.length + 1
  | _, .each p => p.length + 1

/-- The input to 'pure' excludes both ad cases. -/
def code : {k : Nat} → F k → Branch k
  | _, .mem x y => .atom x y
  | _, .nmem x y => .anti (.atom x y)
  | _, .ad x => .atom x x
  | _, .nad x => .anti (.atom x x)
  | _, .and p q => .pair (code p) (code q)
  | _, .or p q => .anti (.pair (.anti (code p)) (.anti (code q)))
  | _, .all p => .each (code p)
  | _, .ex p => .anti (.each (.anti (code p)))

def truth {F₀ : Frame} (g : Diagram F₀) : {k : Nat} → Branch k → F₀.Truth k
  | _, .atom x y => g.val (.mem x y)
  | _, .anti p => (truth g p).deny
  | _, .pair p q => (truth g p).meet (truth g q)
  | _, .each p => (truth g p).each

omit [Book] in
theorem pure {F₀ : Frame} (g : Diagram F₀) {B : F k} (h : Pure B) :
    truth g (code B) = g.val B := by
  induction h with
  | pos | negative => rfl
  | both _ _ u v | join _ _ u v => simp only [code,truth,u,v,Diagram.val]; try rfl
  | each _ u | some _ u => simp only [code,truth,u,Diagram.val]; try rfl

def leaf (i : Nat) (A z : Word) (r : Word → Word → Word) (stop : Word → Word)
    (R : Word → Word → Word → Word) : {k : Nat} → Branch k → (Fin k → Word) → Word → Word
  | _, .atom x y, σ => R (σ x) (σ y)
  | _, .anti p, σ => fun w => pi z fun v => r w v ⟶ leaf i A z r stop R p σ v ⟶ stop v
  | _, .pair p q, σ => fun w =>
      (times (i+1) (i+1) (leaf i A z r stop R p σ w) (leaf i A z r stop R q σ w)).ty
  | _, .each p, σ => fun w => pi A fun a => leaf i A z r stop R p (cons a σ) w

def value (i : Nat) (A : Obj X) (M : Room X) (R : Mahlo.Place.Matrix X) (p : Branch k)
    (σ : Fin k → Obj X) : Mahlo.Place.Row X :=
  fun q => leaf i (A q) (M.pt q) (M.rel q) (M.stop q) (R q) p (fun j => σ j q)
def family (i : Nat) (A : Obj X) (M : Room X) (R : Mahlo.Place.Matrix X) (p : Branch (k+1))
    (σ : Fin k → Obj X) : Grid X :=
  fun q x => leaf i (A q) (M.pt q) (M.rel q) (M.stop q) (R q) p (cons x (fun j => σ j q))

omit [Book] in
theorem insert (i : Nat) (A : Obj X) (M : Room X) (R : Mahlo.Place.Matrix X)
    (p : Branch (k+1)) (σ : Fin k → Obj X) (x : Obj X) :
    Atom (family i A M R p σ) x = value i A M R p (cons x σ) := by
  funext q
  change leaf i (A q) (M.pt q) (M.rel q) (M.stop q) (R q) p (cons (x q) (fun j => σ j q)) = _
  have h : cons (x q) (fun j => σ j q) = fun n => cons x σ n q := by
    funext n
    cases n using Fin.cases <;> rfl
  rw [h]
  rfl

end Branch

end

section
open Annotated.Layered.Script.Arithmetic hiding K
variable {B u v t : Obj X} {α β γ : Mahlo.Place.Row X}
variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}
variable [Deep i] {p : Sheet E M i}
variable {d k l : Nat} {U₀ : Window E i d A C M N p H}
variable {R R' : Mahlo.Place.Matrix X}
open SetLogic (F Pure cons)
open IIR.Beth (Frame Diagram)
variable {σ : Fin k → Obj X}

structure Vocabulary (U₀ : Window E i d A C M N p H) (R R' : Mahlo.Place.Matrix X) : Prop where
  all : Spans E i C A (i+1)
  mem : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y},
    (r : Arrow L E m) → TermAt L x (A ∘ m) → TermAt L y (A ∘ m) →
    Read (U₀.pull r) 4 (atPair (R ∘ m) x y) (atPair (R' ∘ m) x y)

theorem Vocabulary.pull (v : Vocabulary U₀ R R') (r : Arrow L E m) :
    Vocabulary (U₀.pull r) (R ∘ m) (R' ∘ m) := ⟨v.all.pull r,fun e => v.mem (r.comp e)⟩

theorem Vocabulary.read (v : Vocabulary U₀ R R') (q : Branch k)
    (a : ∀ j, TermAt E (σ j) A) (l : q.length ≤ d) :
    Read U₀ q.length (Branch.value i A M R q σ) (Branch.value i A N R' q σ) := by
  induction q generalizing X with
  | atom x y => exact v.mem (.refl _) (a x) (a y)
  | anti q ih =>
    change q.length + 1 ≤ d at l
    exact (ih v a (by omega)).negate l
  | pair q e ih jh =>
    change max q.length e.length + 1 ≤ d at l
    exact ((ih v a (by omega)).lift (Nat.le_max_left _ _)).andAt
      ((jh v a (by omega)).lift (Nat.le_max_right _ _)) l
  | each q ih =>
    change q.length + 1 ≤ d at l
    let u := U₀.chain.names
    let r := u.drop
    refine Read.allNames (P := Branch.family i A M R q σ) (Q := Branch.family i A N R' q σ)
      v.all ?_ l
    let ρ := fun j => σ j ∘ @Prod.fst X Word
    have e : ∀ j, TermAt u.bind (cons Prod.snd ρ j) (A ∘ Prod.fst) := by
      intro j
      cases j using Fin.cases with
      | zero => exact u.var
      | succ k => exact (a k).pull r
    change Read _ _ (Atom (Branch.family i (A ∘ Prod.fst) (M.to Prod.fst) (R ∘ Prod.fst) q ρ) Prod.snd)
      (Atom (Branch.family i (A ∘ Prod.fst) (N.to Prod.fst) (R' ∘ Prod.fst) q ρ) Prod.snd)
    rw [Branch.insert,Branch.insert]
    exact ih (v.pull r) e (by omega)

end

end Annotated.Layered.StableTest.Width.SameLevel.Citation

end

set_option maxHeartbeats 500000
set_option maxRecDepth 3600

namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Annotated.Layered.StableTest.Width.SameLevel.Citation
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
open SetLogic (F Pure cons)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {k : Nat} {w v : Point}

def incidence (w : Point) : Mahlo.Place.Matrix w.X :=
  fun q => DomainTests.memberPoint w.i (w.i+1) (w.F q) (w.room.pt q) (w.room.rel q) (w.room.stop q) (w.deck q)

def inspect (w : Point) (q : Branch k) (ρ : w.args k) :=
  Branch.value w.i w.names w.room (incidence w) q (values w ρ)
def part (w : Point) (q : Branch (k+1)) (ρ : w.args k) :=
  Branch.family w.i w.names w.room (incidence w) q (values w ρ)

omit [WithTrees] [WithComputation] in
theorem partAt (w : Point) (q : Branch (k+1)) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
    (x : (w.after r u).D) :
    Mahlo.Place.right (part w q ρ ∘ m) x.val =
      inspect (w.after r u) q (cons x fun j => w.past r u (ρ j)) := by
  let a := w.after r u
  let σ := fun j => w.past r u (ρ j)
  change Atom (Branch.family a.i a.names a.room (incidence a) q (values a σ)) x.val = _
  rw [Branch.insert]
  have e : cons x.val (values a σ) = values a (cons x σ) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [e]
  rfl

omit [WithComputation] in
theorem interpret (q : Branch k) (w : Point) (ρ : w.args k) :
    Fixed w.base w.room (w.i+1) (inspect w q ρ) ∧
      ((q.truth localDiagram).atW (w:=w) ρ ↔ w.sees (inspect w q ρ)) := by
  induction q generalizing w with
  | atom x y => exact ⟨w.view.memberAt (ρ x).property (ρ y).property,Iff.rfl⟩
  | anti q h =>
    let f := (h w ρ).1
    refine ⟨f.flip w.site,?_⟩
    constructor
    · intro g
      refine w.site.dismiss f.typed w.here ?_
      intro Y L m t r u l b
      exact g (.along w r u l) ((h (w.after r u) (move (.along w r u l) ρ)).2.mpr b)
    · intro g v a
      refine single a (fun v b => (q.truth localDiagram).atW (w:=v) (fun i => b (ρ i)) → v.endAt) ?_
      intro Y L m t r u e b
      exact (w.site.pull r).refute (f.typed.pull r) (w.here.pull r) (g.pull r) u e
        ((h (w.after r u) (move (.along w r u e) ρ)).2.mp b)
  | pair p q hp hq =>
    obtain ⟨a,g⟩ := hp w ρ
    obtain ⟨b,h⟩ := hq w ρ
    exact ⟨w.site.meetAt a b,(and_congr g h).trans (paired a b w.here).symm⟩
  | each q h =>
    have b : Batch w.base w.room (w.i+1) (w.i+1) w.names (part w q ρ) := by
      refine ⟨w.view.core.namesTy,?_⟩
      intro Y L m a r x
      let u := w.here.pull r
      rw [partAt w q ρ r u ⟨a,x⟩]
      exact (h (w.after r u) _).1
    let d := (b.valid w.site).levelAt (Nat.max_self _)
    refine ⟨d,?_⟩
    constructor
    · intro t
      refine b.bring w.here ?_
      intro Y L m a r x
      let u := w.here.pull r
      let f := Step.along w r u (w.site.stay r u)
      let o : (w.after r u).D := ⟨a,x⟩
      rw [partAt w q ρ r u o]
      exact (h _ _).2.mp (t f o)
    · intro t v a
      refine single a (fun v f => ∀ x : v.D, (q.truth localDiagram).atW (w:=v)
        (cons x (fun j => f (ρ j)))) ?_
      intro Y L m z r u g x
      apply (h _ _).2.mpr
      erw [← partAt w q ρ r u x]
      exact (b.pull r).apply u (d.move r (w.here.pull r) u g (t.pull r)) x.property

omit [WithComputation] in
theorem pureAt (w : Point) (ρ : w.args k) {B : F k} (h : Pure B) :
    (scene w).sees ρ B ↔ w.sees (inspect w (Branch.code B) ρ) := by
  have l := (interpret (Branch.code B) w ρ).2
  rw [Branch.pure localDiagram h] at l
  exact l

end Annotated.Layered.Mahlo.VTree.ReflectionStep

namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.StableTest.Width.SameLevel.Citation
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
open SetLogic (F Pure cons)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {k : Nat} {w v : Point}

def incidence (w : Point) : Mahlo.Place.Matrix w.X :=
  fun q a b => w.deck q (member w.i w.C w.T w.s (fun _ => a) (fun _ => b) q)

def inspect (w : Point) (q : Branch k) (ρ : w.args k) :=
  Branch.value w.i w.names w.room (incidence w) q (values w ρ)
def part (w : Point) (q : Branch (k+1)) (ρ : w.args k) :=
  Branch.family w.i w.names w.room (incidence w) q (values w ρ)

omit [WithTrees] [WithComputation] in
theorem partAt (w : Point) (q : Branch (k+1)) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
    (x : (w.after r u).D) :
    Mahlo.Place.right (part w q ρ ∘ m) x.val =
      inspect (w.after r u) q (cons x fun j => w.past r u (ρ j)) := by
  let a := w.after r u
  let σ := fun j => w.past r u (ρ j)
  change Atom (Branch.family a.i a.names a.room (incidence a) q (values a σ)) x.val = _
  rw [Branch.insert]
  have e : cons x.val (values a σ) = values a (cons x σ) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [e]
  rfl

theorem interpret (q : Branch k) (w : Point) (ρ : w.args k) :
    Fixed w.base w.room (w.i+1) (inspect w q ρ) ∧
      ((q.truth localDiagram).atW (w:=w) ρ ↔ w.sees (inspect w q ρ)) := by
  induction q generalizing w with
  | atom x y => exact ⟨belongsAt w.view (ρ x).property (ρ y).property,Iff.rfl⟩
  | anti q h =>
    let f := (h w ρ).1
    refine ⟨f.flip w.site,?_⟩
    constructor
    · intro g
      refine w.site.dismiss f.typed w.here ?_
      intro Y L m t r u l b
      exact g (.along w r u l) ((h (w.after r u) (move (.along w r u l) ρ)).2.mpr b)
    · intro g v a
      refine single a (fun v b => (q.truth localDiagram).atW (w:=v) (fun i => b (ρ i)) → v.endAt) ?_
      intro Y L m t r u e b
      exact (w.site.pull r).refute (f.typed.pull r) (w.here.pull r) (g.pull r) u e
        ((h (w.after r u) (move (.along w r u e) ρ)).2.mp b)
  | pair p q hp hq =>
    obtain ⟨a,g⟩ := hp w ρ
    obtain ⟨b,h⟩ := hq w ρ
    exact ⟨w.site.meetAt a b,(and_congr g h).trans (paired a b w.here).symm⟩
  | each q h =>
    have b : Batch w.base w.room (w.i+1) (w.i+1) w.names (part w q ρ) := by
      refine ⟨treeAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy,?_⟩
      intro Y L m a r x
      let u := w.here.pull r
      rw [partAt w q ρ r u ⟨a,x⟩]
      exact (h (w.after r u) _).1
    let d := (b.valid w.site).levelAt (Nat.max_self _)
    refine ⟨d,?_⟩
    constructor
    · intro t
      refine b.bring w.here ?_
      intro Y L m a r x
      let u := w.here.pull r
      let f := Step.along w r u (w.site.stay r u)
      let o : (w.after r u).D := ⟨a,x⟩
      rw [partAt w q ρ r u o]
      exact (h _ _).2.mp (t f o)
    · intro t v a
      refine single a (fun v f => ∀ x : v.D, (q.truth localDiagram).atW (w:=v)
        (cons x (fun j => f (ρ j)))) ?_
      intro Y L m z r u g x
      apply (h _ _).2.mpr
      erw [← partAt w q ρ r u x]
      exact (b.pull r).apply u (d.move r (w.here.pull r) u g (t.pull r)) x.property

theorem pureAt (w : Point) (ρ : w.args k) {B : F k} (h : Pure B) :
    (scene w).sees ρ B ↔ w.sees (inspect w (Branch.code B) ρ) := by
  have l := (interpret (Branch.code B) w ρ).2
  rw [Branch.pure localDiagram h] at l
  exact l

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain
