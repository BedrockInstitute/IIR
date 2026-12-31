module

public import IIR.Successor.Membership

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}

section
/-! At each successor position the projection accounts both for the original label and
for the given subtree argument. -/
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
variable [Recipes]
namespace Next
variable [WithTrees] [WithComputation] [Deep i]
  (b₁ : Form E B (i+1)) (f₁ : Form E F (i+1))
  (t₀ : Form E T (i+1)) (f₀ : TermAt E f (line F T))
  (x₀ : TermAt E x (Tree i B F)) (y₀ : TermAt E y (Tree i B F))
include b₁ f₁ t₀ f₀ x₀ y₀

theorem alignPull (r : Arrow L E m) :
    Align L (items i B F y ∘ m) (items i (carrier i B F) T (opened i B F T x f y) ∘ m) (T ∘ m)
      (Tree i (carrier i B F) T ∘ m) (rebase (splice F T f (flames i B F y)) m)
      (rebase (splice (Tree i B F) (Tree i (carrier i B F) T) (liftAll i B F T x f) (nodes i B F y)) m)
      (rebase (flames i (carrier i B F) T (opened i B F T x f y)) m)
      (rebase (nodes i (carrier i B F) T (opened i B F T x f y)) m)
  := by
  have h := align (b₁.wk r) (f₁.wk r) (t₀.wk r) (f₀.pull r) (x₀.pull r) (y₀.pull r)
  rw [← pullOpened,← pullLift] at h
  exact h

end Next

end

section
/-! Apply the successor step to formulas already reinterpreted by quotation at the
same level. The old and new widths may differ. -/
variable {A B C T a b c u z x y s t f n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
namespace Next
variable {s₀ s₁ : Ops X} (a₁ : Logic E i B F s₀ M G)
  (b₁ : Logic E i (carrier i B F) T s₁ M D)
  (x₀ : TermAt E x (Tree i B F)) (f₀ : TermAt E f (line F T))
  (g : Quoted E M F T f G D)
include a₁ b₁ x₀ f₀ g

theorem follow :
    Correspond E (i+1) (i+1) (i+1) M (vault i B F s₀ G)
      (vault i (carrier i B F) T s₁ D) (liftAll i B F T x f) := by
  let c := a₁.syntaxAt.content
  let h := a₁.syntaxAt.syntaxTy
  let t := b₁.syntaxAt.syntaxTy
  refine ⟨vaultAt a₁,vaultAt b₁,(real c h t f₀ x₀).transfer,?_⟩
  intro Y L m y k y₀
  let v := real (c.wk k) (h.wk k) (t.wk k) (f₀.pull k) (x₀.pull k)
  refine ⟨_,(v.openEq y₀).second,v.path y₀,?_⟩
  refine traceOrbit (P:=flames i (B ∘ m) (F ∘ m) y)
    (R:=flames i (carrier i (B ∘ m) (F ∘ m)) (T ∘ m)
      (opened i (B ∘ m) (F ∘ m) (T ∘ m) (x ∘ m) (f ∘ m) y))
    (b₁.pull k) (g.pull k) ?_ ?_
  · intro Z K n u r u₀
    exact gateAt (c.wk (k.comp r)) (h.wk (k.comp r)) (y₀.pull r) u₀
  · intro Z K n r
    exact alignPull (c.wk k) (h.wk k) (t.wk k) (f₀.pull k) (x₀.pull k) y₀ r

end Next

end

section
/-! Quoting the specified old guards in the same field recovers the original equality
and membership readings at both stages. -/
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}
variable [Recipes] [WithTrees] [WithComputation] [Deep i]

namespace Initial
open Annotated.Layered.Mahlo.VTree (Name)
open Annotated.Layered.Mahlo.VTree.DomainTests (Deck Sense marks)
variable {deck : Deck X} {s₁ : Ops X} (a₁ : Sense E i (i+1) F M deck)
  (b₁ : Logic E i (carrier i F) T s₁ M D)
  (x₀ : TermAt E x (Name i F))
  (f₀ : TermAt E f (line F T))
  (g₀ : Quoted E M F T f (marks deck) D)
include a₁ b₁ x₀ f₀ g₀

def named (i : Nat) (F T x f y : Obj X) := call (Name i F) (Tree i (carrier i F) T) (liftAll i F T x f) y

theorem transfer (a₀ : TermAt E a (Name i F)) (b₀ : TermAt E b (Name i F)) (w₀ : Here E M w) :
    (Has E (Mahlo.VTree.DomainTests.similar i (i+1) F M deck a b) w ↔
     Has E (similar i (carrier i F) T s₁ D (named i F T x f a) (named i F T x f b)) w) ∧
    (Has E (Mahlo.VTree.DomainTests.member i (i+1) F M deck a b) w ↔
     Has E (belongs i (carrier i F) T s₁ D (named i F T x f a) (named i F T x f b)) w) := by
  let p := follow a₁ b₁ x₀ f₀ g₀
  let u := crestActive a₁
  exact ⟨p.comparison (u (.refl _)) a₀ b₀ w₀,(p.member u a₀ b₀ w₀).trans
    (contains b₁ (p.put a₀) (p.put b₀) w₀).symm⟩

end Initial

namespace Next
variable {s₀ s₁ : Ops X} (a₁ : Logic E i B F s₀ M G)
  (b₁ : Logic E i (carrier i B F) T s₁ M D)
  (x₀ : TermAt E x (Tree i B F)) (f₀ : TermAt E f (line F T))
  (g₀ : Quoted E M F T f G D)
include a₁ b₁ x₀ f₀ g₀
def named (i : Nat) (B F T x f y : Obj X) :=
  call (Tree i B F) (Tree i (carrier i B F) T) (liftAll i B F T x f) y

theorem transfer (a₀ : TermAt E a (Tree i B F)) (b₀ : TermAt E b (Tree i B F)) (w₀ : Here E M w) :
    (Has E (similar i B F s₀ G a b) w ↔
     Has E (similar i (carrier i B F) T s₁ D (named i B F T x f a) (named i B F T x f b)) w) ∧
    (Has E (belongs i B F s₀ G a b) w ↔
     Has E (belongs i (carrier i B F) T s₁ D (named i B F T x f a) (named i B F T x f b)) w) := by
  let p := follow a₁ b₁ x₀ f₀ g₀
  let u := vaultActive a₁
  exact ⟨p.comparison (u (.refl _)) a₀ b₀ w₀,(contains a₁ a₀ b₀ w₀).trans
    ((p.member u a₀ b₀ w₀).trans (contains b₁ (p.put a₀) (p.put b₀) w₀).symm)⟩

end Next

end

end Annotated.Layered.StableTest.Width.SameLevel

end

section
/-! A judgementally equal preimage may also be used for an old parameter, with
evidence of occurrence for each of its children. -/
set_option maxRecDepth 2600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}
variable {A f b : Obj w.X}

def ContainsAll.support (h : ContainsAll w z) : Packed localDiagram (w:=w) z where
  old := fun {v} j x => ∃ y, Listed v (send j z) y ∧ related v y x
  lands := by
    intro v j x p
    obtain ⟨y,t,s⟩ := p
    exact (resize s (relatedRefl (send j z))).mp ((h.later j).insideName t)
  exhaust := by
    intro v j x i q
    refine h.packed.exhaust j x i ?_
    intro u g x' t s
    exact q g x' ⟨x',t,relatedRefl x'⟩ s
  children := by
    intro v j x y p m q
    obtain ⟨x',t,s⟩ := p
    have m' : inside v y x' := (resize (relatedRefl y) s).mpr m
    refine h.packed.children j x' y t m' ?_
    intro u g y' c r
    exact q g y' ⟨y',c,relatedRefl y'⟩ r

/-- A concrete old domain and its inclusion in the new room. -/
def Collects (w : Point) (z : w.D) (A f : Obj w.X) : Prop :=
  HoldsOver w.base w.i A w.C w.T w.s.light f z.val

namespace Collects
variable (h : Collects w z A f)
include h

def put (t : TermAt w.base b A) : w.D :=
  let q := h (GeneralIIR.Tight.Section.Arrow.refl _)
  ⟨_,use q.ground (treeAt q.base q.color) q.rise t⟩

omit [WithTrees]
  [WithComputation] in
theorem containsAll : ContainsAll w z := ⟨A,f,h⟩

theorem recorded (t : TermAt w.base b A) :
    h.containsAll.support.old frame.stay (h.put t) := by
  let q := h (GeneralIIR.Tight.Section.Arrow.refl _)
  obtain ⟨a,a₀,u⟩ := q.admits t
  let y := realChild w z a₀
  refine ⟨y,⟨a,a₀,rfl⟩,?_⟩
  exact ((vaultAt w.view).change w.here y.property.same u).mp (relatedRefl y)

theorem registeredAt (t : TermAt w.base b A) :
    inside w (h.put t) z :=
  h.containsAll.support.lands frame.stay _ (h.recorded t)

end Collects

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel.Roster
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place

section
/-! Read the current guard at each registered position on the list. -/
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

def read (i : Nat) (C T γ a : Obj X) := call (Tree i C T) T γ a
def entries (i : Nat) (C T : Obj X) (D : Grid X) (γ I f : Obj X) : Grid X :=
  fun p a => D p (read i C T γ (call (Slots i C I) (Tree i C T) f (fun _ => a)) p)
def due (i : Nat) (C T : Obj X) (D : Grid X) (γ I f : Obj X) :=
  gather (Slots i C I) (entries i C T D γ I f)

variable (h : Logic E i C T s₁ M D)
include h

theorem tree : Form E (Tree i C T) (i+1) :=
  treeAt h.syntaxAt.content h.syntaxAt.syntaxTy

theorem task : Form E (line (Tree i C T) T) (i+1) :=
  (funSpace (tree h) h.syntaxAt.syntaxTy).level (Nat.max_self _)

theorem inspect (γ₀ : TermAt E γ (line (Tree i C T) T)) (x₀ : TermAt E x (Tree i C T)) :
    TermAt E (read i C T γ x) T :=
  use (tree h) h.syntaxAt.syntaxTy γ₀ x₀

variable (γ₀ : TermAt E γ (line (Tree i C T) T))
  (u : TermAt E I (Marks i C))
  (d₀ : TermAt E f (Rules i C (Tree i C T) I))
include γ₀ u d₀

theorem group : Mahlo.Place.Batch E M (i+1) (i+1)
    (Slots i C I) (entries i C T D γ I f) := by
  let t := slotsAt h.syntaxAt.content u
  refine ⟨t,?_⟩
  intro Y L m a r a₀
  exact h.fixed r (inspect (h.pull r) (γ₀.pull r)
    (use (t.wk r) ((tree h).wk r) (d₀.pull r) a₀))

theorem settled : Fixed E M (i+1) (due i C T D γ I f) :=
  ((group h γ₀ u d₀).valid h.site).levelAt (Nat.max_self _)

end

section
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

section
/-! Specify a list z together with all judgements still required of it at the current
position. -/
def Menu (i : Nat) (C T : Obj X) := Label i C (Tree i C T)
def size (i : Nat) (C T z : Obj X) := mark i C (Tree i C T) z
def names (i : Nat) (C T z : Obj X) := rule i C (Tree i C T) z
def allAt (i : Nat) (C T : Obj X) (D : Grid X) (γ z : Obj X) :=
  due i C T D γ (size i C T z) (names i C T z)
def Listens (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ z w : Obj X)
    (α : Mahlo.Place.Row X) :=
  atW (arrowTo (i+1) M (allAt i C T D γ z) α) w

variable (h : Logic E i C T s₁ M D)
include h

theorem roster : Form E (Menu i C T) (i+1) := labelAt h.syntaxAt.content (tree h)
theorem sizeAt (z₀ : TermAt E z (Menu i C T)) :
    TermAt E (size i C T z) (Marks i C) := markAt h.syntaxAt.content (tree h) z₀

theorem namesAt (z₀ : TermAt E z (Menu i C T)) :
    TermAt E (names i C T z) (Rules i C (Tree i C T) (size i C T z)) :=
  ruleAt h.syntaxAt.content (tree h) z₀

variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem paidAt (z₀ : TermAt E z (Menu i C T)) :
    Fixed E M (i+1) (allAt i C T D γ z) :=
  settled h γ₀ (sizeAt h z₀) (namesAt h z₀)

variable (w₀ : Here E M w) (d : Fixed E M (i+1) α)
include w₀ d

theorem listensAt (z₀ : TermAt E z (Menu i C T)) :
    Form E (Listens i C T D M γ z w α) (i+1) :=
  (h.site.arrow (paidAt h γ₀ z₀) d).typed.use w₀

theorem regroup (e : EqAt E z z₁ (Menu i C T)) :
    Same E (Listens i C T D M γ z w α) (Listens i C T D M γ z₁ w α) (i+1) :=
  let p := roster h
  let a := listensAt (h.pull p.drop) (γ₀.pull p.drop) (w₀.pull p.drop) (d.pull p.drop) p.var
  sameFill p a e.first e.second e

end

section
/-! Construct and read a single Σ-witness without forming a domain of all predicates. -/
def allowance (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ w : Obj X)
    (α : Mahlo.Place.Row X) : Family X :=
  Listens i (C ∘ Prod.fst) (T ∘ Prod.fst) (D ∘ Prod.fst) (M.to Prod.fst)
    (γ ∘ Prod.fst) Prod.snd (w ∘ Prod.fst) (α ∘ Prod.fst)
def file (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ w : Obj X)
    (α : Mahlo.Place.Row X) :=
  abs (Menu i C T) (K (U (i+1))) (allowance i C T D M γ w α)
def docket (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ w : Obj X)
    (α : Mahlo.Place.Row X) :=
  sum (i+1) (i+1) (Menu i C T) (file i C T D M γ w α)
def Record (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ w : Obj X)
    (α : Mahlo.Place.Row X) : Obj X :=
  fun p => (docket i C T D M γ w α p).ty

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (w₀ : Here E M w) (d : Fixed E M (i+1) α)
include w₀ d

theorem allowanceAt :
    Form (roster h).bind (allowance i C T D M γ w α) (i+1) :=
  let a₀ := roster h
  listensAt (h.pull a₀.drop) (γ₀.pull a₀.drop) (w₀.pull a₀.drop) (d.pull a₀.drop) a₀.var

theorem fileAt :
    TermAt E (file i C T D M γ w α) (line (Menu i C T) (K (U (i+1)))) :=
  chooseType (roster h) (allowanceAt h γ₀ w₀ d)

theorem recordAt : Form E (Record i C T D M γ w α) (i+1) :=
  (sumForm (roster h) (fileAt h γ₀ w₀ d)).level (Nat.max_self _)

theorem decode : Able E (Record i C T D M γ w α) ↔
    ∃ z, TermAt E z (Menu i C T) ∧ Able E (Listens i C T D M γ z w α) := by
  let t := roster h
  let p := fileAt h γ₀ w₀ d
  let a₀ := allowanceAt h γ₀ w₀ d
  constructor
  · rintro ⟨k,v₀⟩
    let l := proj₁ t p v₀
    exact ⟨_,l,_,(proj₂ t p v₀).conv (letType t a₀ l)⟩
  · rintro ⟨z,z₀,k,v₀⟩
    exact ⟨_,Annotated.Layered.Script.pack t p z₀ (v₀.conv (letType t a₀ z₀).rev)⟩

end

section
/-! Express the given list width and its candidates at the original level. The
computation equations need not hold by definitional reduction. -/
def ticket (i : Nat) (C T I f : Obj X) := tag i C (Tree i C T) I f
variable (h : Logic E i C T s₁ M D)
include h

variable (i₀ : TermAt E I (Marks i C))
  (f₀ : TermAt E f (Rules i C (Tree i C T) I))
include i₀ f₀

theorem ticketAt : TermAt E (ticket i C T I f) (Menu i C T) :=
  tagAt h.syntaxAt.content (tree h) i₀ f₀

theorem takeSize :
    Same E (Slots i C (size i C T (ticket i C T I f))) (Slots i C I) (i+1) :=
  slotEq h.syntaxAt.content (markEq h.syntaxAt.content (tree h) i₀ f₀)

theorem takeName (a₀ : TermAt E a (Slots i C I)) :
    EqAt E (call (Slots i C (size i C T (ticket i C T I f))) (Tree i C T)
      (names i C T (ticket i C T I f)) a) (call (Slots i C I) (Tree i C T) f a) (Tree i C T) :=
  let p := takeSize h i₀ f₀
  arrowAlong p (tree h).same ((ruleEq h.syntaxAt.content (tree h) i₀ f₀).conv
    (funEq p.second p.rev (tree h).same)) (a₀.conv p.rev).same

variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem takeDue (w₀ : Here E M w)
    (p : Has E (allAt i C T D γ (ticket i C T I f)) w) :
    Has E (due i C T D γ I f) w := by
  let z₀ := ticketAt h i₀ f₀
  let t := group h γ₀ (sizeAt h z₀) (namesAt h z₀)
  refine (group h γ₀ i₀ f₀).bring w₀ ?_
  intro Y L m a r a₀
  let q := h.pull r
  let e := takeName q (i₀.pull r) (f₀.pull r) a₀
  let u := arrowAlong (tree q).same q.syntaxAt.syntaxTy.same (γ₀.pull r).same e
  exact (guardEq q u (w₀.pull r)).mp ((t.pull r).apply (w₀.pull r) (p.pull r)
    (a₀.conv (takeSize q (i₀.pull r) (f₀.pull r)).rev))

end

section
/-! Decompose each reply into a typed list and a derived rule that also applies to
open terms. -/
abbrev Paid (E : Base X) (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X)
    (γ w : Obj X) (α : Mahlo.Place.Row X) :=
  Able E (Record i C T D M γ w α)

def Entails (E : Base X) (M : Room X) (w : Obj X) (α β : Mahlo.Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    Has L (α ∘ m) v → Has L (β ∘ m) v

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (w₀ : Here E M w) (d : Fixed E M (i+1) α)
include w₀ d

theorem pay (i₀ : TermAt E I (Marks i C))
    (f₀ : TermAt E f (Rules i C (Tree i C T) I))
    (p : Entails E M w (due i C T D γ I f) α) :
    Paid E i C T D M γ w α := by
  let z₀ := ticketAt h i₀ f₀
  refine (decode h γ₀ w₀ d).mpr ⟨_,z₀,h.site.produce (paidAt h γ₀ z₀) d w₀ ?_⟩
  exact fun r v₀ e l => p r v₀ e
    (takeDue (h.pull r) (i₀.pull r) (f₀.pull r) (γ₀.pull r) v₀ l)

theorem splitPay (p : Paid E i C T D M γ w α) :
    ∃ I f, TermAt E I (Marks i C) ∧ TermAt E f (Rules i C (Tree i C T) I) ∧
      Entails E M w (due i C T D γ I f) α := by
  obtain ⟨z,z₀,k⟩ := (decode h γ₀ w₀ d).mp p
  let b₀ := paidAt h γ₀ z₀
  refine ⟨_,_,sizeAt h z₀,namesAt h z₀,?_⟩
  intro Y L m v r v₀ e u
  let b := h.site.arrow b₀ d
  exact (h.site.pull r).arrive (b₀.pull r) (d.pull r) v₀
    (b.move r (w₀.pull r) v₀ e (k.pull r)) u

end

section
/-! The width code may vary with the input. Recover any component list from the
dependent sum at the original position. -/
variable {K₁ N : Family X}

def value (i : Nat) (C T : Obj X) (K₁ N : Family X) : ((X × Term) × Term) → Term :=
  call (sizes i C K₁ ∘ Prod.fst) (valueType (Tree i C T)) (N ∘ Prod.fst) Prod.snd
def bundle (i : Nat) (C T I : Obj X) (K₁ N : Family X) :=
  heap i C I K₁ (Tree i C T) (value i C T K₁ N)

variable (h : Logic E i C T s₁ M D)
include h

variable (i₀ : TermAt E I (Marks i C))
  (k₀ : TermAt (slotsAt h.syntaxAt.content i₀).bind K₁ (Marks i (C ∘ Prod.fst)))
  (n₀ : TermAt (slotsAt h.syntaxAt.content i₀).bind N
    (Rules i (C ∘ Prod.fst) ((Tree i C T) ∘ Prod.fst) K₁))
include i₀ k₀ n₀

theorem valueAt :
    TermAt (sizesAt h.syntaxAt.content i₀ k₀).bind (value i C T K₁ N)
      (valueType (Tree i C T)) :=
  let t := slotsAt h.syntaxAt.content i₀
  let p := sizesAt h.syntaxAt.content i₀ k₀
  use (p.wk p.drop) ((tree h).wk (t.drop.comp p.drop)) (n₀.pull p.drop) p.var

theorem bundleAt : TermAt E (bundle i C T I K₁ N)
    (Rules i C (Tree i C T) (batch i C I K₁)) :=
  heapAt h.syntaxAt.content i₀ k₀ (tree h) (valueAt h i₀ k₀ n₀)

omit [WithTrees]
  k₀ in
theorem restrictAt (r : Arrow L E m) :
    TermAt (slotsAt (h.syntaxAt.content.wk r) (i₀.pull r)).bind (rebase N m)
      (Rules i ((C ∘ m) ∘ Prod.fst) ((Tree i C T) ∘ m ∘ Prod.fst) (rebase K₁ m)) :=
  n₀.pull (r.pair (slotsAt h.syntaxAt.content i₀))

theorem bundleEq (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C K₁) a)) :
    EqAt E (call (Slots i C (batch i C I K₁)) (Tree i C T)
      (bundle i C T I K₁ N) (index i C I K₁ a b))
      (call (Slots i C (fill K₁ a)) (Tree i C T) (fill N a) b) (Tree i C T) :=
  heapEq h.syntaxAt.content i₀ k₀ (tree h) (valueAt h i₀ k₀ n₀) p q

end

end

end Annotated.Layered.StableTest.Width.SameLevel.Roster
