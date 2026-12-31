module

public import IIR.ReflectionData.NaturalTransformation

@[expose] public section

set_option autoImplicit false

/-! Record each displayed arity, its children and the guards at their use sites. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

def Split (E : Base X) (i : Nat) (M : Room X) (W B C : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y},
    Arrow L E m → TermAt L u (localNames i (M.to m)) →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) u →
    Internal L i (W ∘ m) (B ∘ m) (Ix i (family i (M.pt ∘ m)) u) ∧
    ∀ {j}, TermAt L j (Ix i (family i (M.pt ∘ m)) u) →
      Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m)
        (call (Ix i (family i (M.pt ∘ m)) u) (localNames i (M.to m)) (child i (family i (M.pt ∘ m)) u) j) ∧
      ∀ {v}, Here L (M.to m) v →
        Internal L i (W ∘ m) (B ∘ m)
          (atW (right (words i (M.to m)) (call (Ix i (family i (M.pt ∘ m)) u) (family i (M.pt ∘ m)) (gate i (family i (M.pt ∘ m)) u) j)) v)

omit [WithTrees] [WithComputation] in
theorem Split.pull (p : Split E i M W B C) (r : Arrow L E m) :
    Split L i (M.to m) (W ∘ m) (B ∘ m) (C ∘ m) :=
  fun t => p (r.comp t)

theorem Slots.splitAt [Deep i] (p : Slots E i O (localNames i M) T B A C D)
    (s : Site E i M) :
    Code E i O (fun L m W y =>
      Split L i (M.to m) W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y)) := by
  obtain ⟨_,q⟩ := p.branch
  obtain ⟨_,h⟩ := p.entry
  let a := famTy s.points
  let r := h.target.drop
  let b := VTree.size (a.wk r) h.target.var
  let d := r.comp b.drop
  let m₁ := use (b.wk b.drop) (h.target.wk d)
    ((VTree.children (a.wk r) h.target.var).pull b.drop) b.var
  let m₂ := use (b.wk b.drop) (a.wk d)
    ((VTree.gates (a.wk r) h.target.var).pull b.drop) b.var
  let k := s.points.wk d
  let w := ((localWords s).light d m₂).typed k.drop k.var
  let t := Code.both (h.big.wk d)
    (Code.birth (h.pull d) m₁)
    (Code.input (h.big.wk d) k (Code.birth (q.pull (d.comp k.drop)) w))
  let c := Code.prev h (Code.both (h.big.wk r)
    (Code.birth (q.pull r) b) (Code.input (h.big.wk r) b t))
  refine c.deduce ?_
  intro Y L m W y _ _ e Z K n x f x₀ x₁
  obtain ⟨u,j⟩ := e f x₀ x₁
  exact ⟨u,fun v => ⟨(j v).1,fun y => (j v).2 y⟩⟩

end LocalFields
end AddressClosure
end Place
end Annotated.Layered.Mahlo

/-! The result type is constant but a successor method can use the
    actual predecessor. The representation of the original naturals is fixed. -/
namespace Annotated.Layered.Wide
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo (line)

class Syntax where
  run : Term → Term → (Term → Term → Term) → Term

variable {X : Type} [Syntax]
def recursion (A z : Obj X) (s : Success X) : Obj X :=
  fun q => Syntax.run (A q) (z q) (s q)

def entry (A z : Obj X) (s : Success X) (n : Obj X) : Obj X :=
  Script.call (K Counting.ℕᵢ) A (recursion A z s) n

class Rules [Book] [Syntax] : Prop where
  full : ∀ {X : Type} {E : Base X} {A z s}, Form E A 1 → Course E 1 (A ∘ Prod.fst) z s →
    TermAt E (recursion A z s) (line (K Counting.ℕᵢ) A)
  beginEq : ∀ {X : Type} {E : Base X} {A z s}, Form E A 1 → Course E 1 (A ∘ Prod.fst) z s →
    EqAt E (entry A z s (K Counting.zero)) z A
  endEq : ∀ {X : Type} {E : Base X} {A z s n}, Form E A 1 → Course E 1 (A ∘ Prod.fst) z s →
    Num E n → EqAt E (entry A z s (succ n)) (fun x => s x (n x) (entry A z s n x)) A

export Rules (full beginEq endEq)

end Annotated.Layered.Wide

namespace Annotated.Layered.Vacant
open Annotated.Write hiding U
open Annotated.Layered.Script

section
/-! Eliminate the small empty type into any type in U₁. The construction using an
effective level needs only fam and out for the data. It requires neither an
introduction term for the family nor an identification of its data with its unfolding. -/
open Annotated.Layered.Mahlo
open Annotated.Layered.Mahlo.VTree (trivialize trivializeAt)

class Syntax where
  cast : Term → Term
def abort [Syntax] {X : Type} (A : Obj X) : Obj X := fun x => Syntax.cast (A x)

class Rules [Book] [Syntax] : Prop where
  typed : ∀ {X : Type} {E : Base X} {A : Obj X}, Form E A 1 → TermAt E (abort A) (line (void 0) A)
export Rules (typed)

abbrev old : Syntax := ⟨fun a => trivialize 0 1 (hold a) ()⟩
theorem older [b : Book] [Deep 1] : @Rules b old := by
  letI : Syntax := old
  exact ⟨fun h => trivializeAt 0 h⟩

def scheme (a : Term) : Params := ⟨⟨.plain,0,1⟩,unit 0,a⟩
def ticket (a : Term) : Term :=
  let p := scheme a
  p.recField (unit 0) (fn (unit 0) (unit 0) fun _ => star 0)
    (fn (unit 0 ⟶ a) p.sig fun f => p.stop (star 0) (val (unit 0) a f (star 0)))

abbrev small : Syntax := ⟨fun a =>
  let p := scheme a
  let b := p.family (ticket a)
  fn (void 0 ()) a fun x => val b a (p.out (ticket a))
    (val (void 0 ()) b (trivialize 0 0 (hold b) ()) x)⟩

variable [b : Book] {X : Type} {E : Base X} {A : Obj X}
theorem signature [WithData] (h : Form E A 1) :
    TermAt E (fun x => ticket (A x)) (fun x => (scheme (A x)).sig) := by
  let v := Scheme.basic 0 h
  let t := one E 0
  let l := funSpace t h
  have b := (v.pull l.drop).stop (sole _ 0) (use (one _ 0) (h.wk l.drop) l.var (sole _ 0))
  exact v.recField t (trivialMap t) (funLam l v.sig b)

theorem cheaper [WithData] [Charged 0] : @Rules b small := by
  letI : Syntax := small
  refine ⟨?_⟩
  intro X E A h
  let v := Scheme.basic 0 h
  let r := v.decoder (signature h)
  let w := voidType E 0
  let c : Form E (fun x => (scheme (A x)).family (ticket (A x))) 0 := r.carrier
  let emptyWitness := use (w.wk w.drop) (c.wk w.drop) ((trivializeAt 0 c).pull w.drop) w.var
  exact funLam w h (use (c.wk w.drop) (h.wk w.drop) (r.readout.pull w.drop) emptyWitness)

end

section
/-! Large elimination with a constant target needs just one additional map, from the
small empty type. -/
open Annotated.Layered.Mahlo Annotated.Layered.Mahlo.Canopy Annotated.Layered.Mahlo.Place Annotated.Layered.Mahlo.VTree
variable [Book] [Recipes] [WithTrees] [Syntax] [Rules] {X : Type} {E : Base X}
  {F x : Obj X} {M : Room X} {D : Grid X}

def nil (F : Obj X) := node 0 F (void 0) (abort F) (abort (Name 0 F))

theorem nilAt (h : Form E F 1) : TermAt E (nil F) (Name 0 F) :=
  make h (voidType E 0) (typed h) (typed (names h))

theorem nilIndex (s : Sense E 0 0 F M D) :
    Same E (Ix 0 F (nil F)) (void 0) 0 :=
  sizeBeta s.syntaxTy (voidType E 0) (typed s.syntaxTy) (typed s.namesTy)

theorem nilNone (s : Sense E 0 0 F M D) (x₀ : TermAt E x (Name 0 F)) :
    Everywhere E M (Place.no M (member 0 0 F M D x (nil F))) := by
  intro Y L m w r w₀
  let u := s.pull r
  let t := (nilAt s.syntaxTy).pull r
  refine u.site.dismiss (u.memberAt (x₀.pull r) t).typed w₀ ?_
  intro Z K n v e v₀ _ h
  let c := r.comp e
  let d := s.pull c
  refine d.byMember (x₀.pull c) (t.pull e) v₀ d.site.stopped h ?_
  intro _ _ _ _ _ e₀ k₀ _ a₀ _ _
  let z := c.comp e₀
  exact impossible (s.site.bottom z k₀) (a₀.conv ((nilIndex s).pull z))

end

end Annotated.Layered.Vacant

/-! At the bottom, the original naturals index an unbounded chain
    of singletons. All action on higher names is in the constant codomain. -/
namespace Annotated.Layered.Mahlo.VTree
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Place
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {F t a w : Obj X} {M : Room X} {D : Grid X}
namespace FirstNumerals

abbrev num : Obj X := K Counting.ℕᵢ
def advance (F t : Obj X) : Success X :=
  fun x _ v => pairNames 0 F t (hold v) (hold v) x
def terms (F t : Obj X) := Wide.recursion (Name 0 F) (Vacant.nil F) (advance F t)
def eachName (F t a : Obj X) := call num (Name 0 F) (terms F t) a
def forever (F t : Obj X) := plainFamily 0 F t num (terms F t)

variable [Deep j] (s : Sense E 0 j F M D) (p : Lit E F M D t)
include s p

omit [Wide.Syntax] [Wide.Rules] in
theorem course : Course E 1 (next (Name 0 F)) (Vacant.nil F) (advance F t) := by
  refine ⟨s.namesTy.wk (nat E).drop,Vacant.nilAt s.syntaxTy,?_⟩
  intro Y L m n b r _ h
  exact (s.pull r).pairedAt (p.pull r) h h

theorem termsAt : TermAt E (terms F t) (line num (Name 0 F)) :=
  Wide.full s.namesTy (course s p)

theorem numberAt (q : TermAt E a num) : TermAt E (eachName F t a) (Name 0 F) :=
  use (nat E) s.namesTy (termsAt s p) q

theorem full : Shows E 0 j F M D num (unrestricted j) (terms F t) (forever F t) :=
  s.entire p (nat E) (termsAt s p)

theorem successor (q : TermAt E a num) (w₀ : Here E M w) :
    Has E (member 0 j F M D (eachName F t a) (eachName F t (succ a))) w := by
  let h := numberAt s p q
  let b := s.pairedAt p h h
  let c := numberAt s p (increment q)
  let e := Wide.endEq s.namesTy (course s p) q
  exact s.changeSet h b c w₀ (s.conform b c w₀ e.rev) (s.pairing p h h w₀).1

end FirstNumerals
end Annotated.Layered.Mahlo.VTree

section
/-! The branching type used for infinity is an object-level W-type with nullary and
unary nodes. Give the typing judgements for zero and for successor at each argument. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable [Deep i] [Deep (i+1)]
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace HigherNumerals

def arityOf (i : Nat) : Obj X :=
  spread 0 (i+1) (hold Write.bool) (hold (U (i+1))) (either (i+1) (hold (unit (i+1))) (void (i+1)))

def num (i : Nat) : Obj X := Canopy.treeOf (i+1) (flag (i+1)) (arityOf i)
def zero (i : Nat) : Obj X :=
  Canopy.sup (i+1) (flag (i+1)) (arityOf i) (key (i+1) false) (trivialize (i+1) (i+1) (num i))
def succ (i : Nat) (a : Obj X) :=
  Canopy.sup (i+1) (flag (i+1)) (arityOf i) (key (i+1) true) (funOf (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) (num i) (next a))

omit [Recipes] [WithTrees] in
theorem labels (E : Base X) (i : Nat) [Deep (i+1)] : Canopy.FamilyOf E (i+1) (flag (i+1)) (arityOf i) :=
  ⟨flagType E (i+1),spreadAt (bit E) (univ E (i+1))
    (Annotated.Layered.Mahlo.branchType (one E (i+1)) (voidType E (i+1)))⟩

omit [Recipes] [WithTrees] in
theorem keyBeta (E : Base X) (i : Nat) [Deep (i+1)] (r : Bool) :
    Same E (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) r)) (if r then hold (unit (i+1)) else void (i+1)) (i+1) := by
  let k := univ E (i+1)
  let b := bit E
  let u := one E (i+1)
  let o := voidType E (i+1)
  let c := Annotated.Layered.Mahlo.branchType u o
  let a := sideAt E r
  let p := Registry.plus (j:=(i+1)) b a
  let t := spreadBeta b k c p
  let e := arrowEq b k c.same (project b u p) (Registry.retract b a)
  exact (t.thenEq e).thenEq (chooseSide u o r)

theorem numType (E : Base X) (i : Nat) [Deep i] [Deep (i+1)] : Form E (num i) (i+1) := (labels E i).tree

theorem zeroType (E : Base X) (i : Nat) [Deep i] [Deep (i+1)] : TermAt E (zero i) (num i) := by
  let k := numType E i
  let v := voidType E (i+1)
  have e : Same E (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) false)) (void (i+1)) (i+1) := keyBeta E i false
  exact (labels E i).cons (keyType E (i+1) false) ((trivializeAt (i+1) k).conv (funEq v e.rev k.same))

theorem nextType (h : TermAt E a (num i)) :
    TermAt E (funOf (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) (num i) (next a)) (Canopy.branch (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) := by
  let p := (labels E i).field (keyType E (i+1) true)
  exact funLam p (numType E i) (h.pull p.drop)

theorem succType (h : TermAt E a (num i)) : TermAt E (succ i a) (num i) :=
  (labels E i).cons (keyType E (i+1) true) (nextType h)

end HigherNumerals
end VTree

end Annotated.Layered.Mahlo

/-! Ordinary W-elimination maps finite unary trees to names. For every substitution
and every argument, the predecessor is a member of the resulting successor name. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable [Deep i] [Deep (i+1)]
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace HigherNumerals

def step (i : Nat) (F t : Obj X) : ObjectTrees.Handler X :=
  fun q a _ z => plainFamily (i+1) F t (see (i+1) (flag (i+1)) (arityOf i) (hold a)) (hold z) q
def terms (i : Nat) (F t : Obj X) :=
  Canopy.iterate (i+1) ((i+1)+1) (flag (i+1)) (arityOf i) (Name (i+1) F) (step i F t)
def eachName (i : Nat) (F t a : Obj X) := call (num i) (Name (i+1) F) (terms i F t) a
def forever (i : Nat) (F t : Obj X) := plainFamily (i+1) F t (num i) (terms i F t)

variable (s : Sense E (i+1) j F M D₀) (p : Lit E F M D₀ t)
include s p

theorem action [Layered.Fits j] : Canopy.Step E (i+1) (flag (i+1)) (arityOf i) (Name (i+1) F) (step i F t) := by
  intro Y L m a b v r h _ k
  exact ((s.pull r).entire (p.pull r) ((labels L i).field h) k).code
theorem termsAt [Layered.Fits j] : TermAt E (terms i F t) (line (num i) (Name (i+1) F)) :=
  (labels E i).iterates s.namesTy (action s p)
theorem numberAt [Layered.Fits j] (q : TermAt E a (num i)) : TermAt E (eachName i F t a) (Name (i+1) F) :=
  use (numType E i) s.namesTy (termsAt s p) q
theorem full [Layered.Fits j] : Shows E (i+1) j F M D₀ (num i) (unrestricted j) (terms i F t) (forever i F t) :=
  s.entire p (numType E i) (termsAt s p)
omit [Book] [WithTrees] s p in
theorem asFamily (i : Nat) (F t a b z : Obj X) :
    ObjectTrees.applied (step i F t) a b z = plainFamily (i+1) F t (see (i+1) (flag (i+1)) (arityOf i) a) z := rfl

theorem termSucc [Layered.Fits j] (q : TermAt E a (num i)) :
    EqAt E (eachName i F t (succ i a))
      (plainFamily (i+1) F t (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) (Canopy.chain (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) (num i) (Name (i+1) F) (terms i F t) (funOf (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) (num i) (next a))))
      (Name (i+1) F) := by
  rw [← asFamily i F t (key (i+1) true) (funOf (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) (num i) (next a))]
  exact (labels E i).iteratesBeta s.namesTy (action s p) (keyType E (i+1) true) (nextType q)

theorem successor [Deep j] (q : TermAt E a (num i)) (w₀ : Here E M w) :
    Has E (member (i+1) j F M D₀ (eachName i F t a) (eachName i F t (succ i a))) w := by
  let k := keyType E (i+1) true
  let h := (labels E i).field k
  let u : TermAt E (hold (star (i+1))) (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) :=
    (Script.sole E (i+1)).conv (keyBeta E i true).rev
  let f := termsAt s p
  let r := compose h (numType E i) s.namesTy f (nextType q)
  let e := composeBeta h (numType E i) s.namesTy f (nextType q) u
  let a₀ := use h (numType E i) (nextType q) u
  let q₀ := Script.beta h ((numType E i).wk h.drop) (q.pull h.drop) u
  let d := e.thenEq (arrowEq (numType E i) s.namesTy f.same a₀ q₀)
  let h₀ := numberAt s p q
  let part := s.each p h r w₀ u h₀ d
  let e₀ := termSucc s p q
  let i₀ := (s.entire p h r).code
  let i₁ := numberAt s p (succType q)
  exact s.changeSet h₀ i₀ i₁ w₀ (s.conform i₀ i₁ w₀ e₀.rev) part

end HigherNumerals
end VTree

end Annotated.Layered.Mahlo

end

/-! The domain is always small. At 0 use the constant-result recursor.
    At a successor level use the signature tree in that very level. -/
namespace Annotated.Layered.Mahlo.VTree
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Place
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {F t a w : Obj X} {M : Room X} {D : Grid X}
namespace Infinite

def number : Nat → Term
  | 0 => Counting.ℕᵢ
  | k+1 => HigherNumerals.num k ()
def initial : Nat → Term
  | 0 => Counting.zero
  | k+1 => HigherNumerals.zero k ()
def incrementWord : Nat → Term → Term
  | 0, n => Arithmetic.succ (hold n) ()
  | k+1, n => HigherNumerals.succ k (hold n) ()
def namesWord : Nat → Term → Term → Term
  | 0, o, u => FirstNumerals.terms (hold o) (hold u) ()
  | k+1, o, u => HigherNumerals.terms k (hold o) (hold u) ()

def num (i : Nat) : Obj X := hold (number i)
def zero (i : Nat) : Obj X := hold (initial i)
def succ (i : Nat) (a : Obj X) : Obj X := fun x => incrementWord i (a x)
def terms (i : Nat) (F t : Obj X) : Obj X := fun x => namesWord i (F x) (t x)
def eachName (i : Nat) (F t a : Obj X) := call (num i) (Name i F) (terms i F t) a
def forever (i : Nat) (F t : Obj X) := plainFamily i F t (num i) (terms i F t)

omit [Recipes] [WithTrees] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] in
theorem lowerDepth (k : Nat) [h : Deep (k+1)] : Deep k :=
  ⟨Nat.le_trans (Nat.le_succ _) h.height⟩

omit [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] in
theorem numType (E : Base X) (i : Nat) [Deep i] : Form E (num i) i := by
  cases i with
  | zero => exact nat E
  | succ k =>
    letI := lowerDepth k
    exact HigherNumerals.numType E k

omit [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] in
theorem zeroType (E : Base X) (i : Nat) [Deep i] : TermAt E (zero i) (num i) := by
  cases i with
  | zero => exact start E
  | succ k =>
    letI := lowerDepth k
    exact HigherNumerals.zeroType E k

omit [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] in
theorem succType [Deep i] (q : TermAt E a (num i)) : TermAt E (succ i a) (num i) := by
  cases i with
  | zero => exact increment q
  | succ k =>
    letI := lowerDepth k
    exact HigherNumerals.succType (i := k) q

variable [Deep i] [Deep j] (s : Sense E i j F M D) (p : Lit E F M D t)
include s p

theorem full : Shows E i j F M D (num i) (unrestricted j) (terms i F t) (forever i F t) := by
  cases i with
  | zero => exact FirstNumerals.full s p
  | succ k =>
    letI := lowerDepth k
    exact HigherNumerals.full s p

theorem successor (q : TermAt E a (num i)) (w₀ : Here E M w) :
    Has E (member i j F M D (eachName i F t a) (eachName i F t (succ i a))) w := by
  cases i with
  | zero => exact FirstNumerals.successor s p q w₀
  | succ k =>
    letI := lowerDepth k
    exact HigherNumerals.successor s p q w₀

end Infinite
end Annotated.Layered.Mahlo.VTree

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

section
/-! Register the finite widths, natural number width and binary sums. -/
structure FiniteWidths (E : Base X) (i : Nat) (W B : Obj X) : Prop where
  none : Internal E i W B (void i)
  one : Internal E i W B (hold (unit i))
  two : Internal E i W B (flag i)
  numbers : Internal E i W B (Infinite.num i)
  plus : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I J : Obj Y},
    Arrow L E m → Form L I i → Internal L i (W ∘ m) (B ∘ m) I →
      Form L J i → Internal L i (W ∘ m) (B ∘ m) J →
      Internal L i (W ∘ m) (B ∘ m) (coproduct i I J)

omit [WithTrees] [WithComputation] in
theorem FiniteWidths.pull (c : FiniteWidths E i W B) (r : Arrow L E m) :
    FiniteWidths L i (W ∘ m) (B ∘ m) :=
  ⟨c.none.pull r,c.one.pull r,c.two.pull r,c.numbers.pull r,fun s => c.plus (r.comp s)⟩

theorem Code.widths [Deep i] (p : Port E i O (hold (U i)) B u) :
    Code E i O (fun L m W y => FiniteWidths L i W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)) := by
  let q := Code.both p.big (Code.birth p (voidType E i)) (Code.birth p (one E i))
  let t := Code.both p.big (Code.birth p (flagType E i)) (Code.birth p (Infinite.numType E i))
  let k := p.target
  let h := k.wk k.drop
  let w := p.pull (k.drop.comp h.drop)
  let a := coprodWell (i:=i) (k.var.pull h.drop) h.var
  let v := Code.prev p (Code.prev (p.pull k.drop) (Code.birth w a))
  refine (Code.both p.big (Code.both p.big q t) v).deduce ?_
  intro Y L m W y _ _ e
  obtain ⟨⟨a,b⟩,c,d⟩ := (e (.refl _)).1
  exact ⟨a,b,c,d,fun r t t₀ u u₀ => (e r).2 t t₀ u u₀⟩

omit [Recipes] [WithTrees] [WithComputation] in
theorem Cabinet.single [Deep i] (s : Cabinet E i W B V A)
    (h : Internal E i W B (hold (unit i))) (x₀ : TermAt E x W) :
    Recorded E i W B V A (Menu.unary i A (call W A V x)) := by
  let z := one E i
  let f := use s.basis.small s.data s.decode x₀
  let q := funLam z s.data (f.pull z.drop)
  let e := tagBeta s.data z q
  refine ⟨singleAt s.data f,h.change e.rev,?_⟩
  intro Y L m j r j₀
  let u := j₀.conv (e.pull r)
  let b := tagged (s.data.wk r) (z.wk r) (q.pull r) u
  let c := Script.beta (z.wk r) ((s.data.wk z.drop).wk (r.pair z))
    ((f.pull z.drop).pull (r.pair z)) u
  exact ⟨_,x₀.pull r,(b.thenEq c).rev⟩

end

section
/-! Register the actual outputs of unary and binary scripts. -/
omit [WithTrees] in
theorem Code.unary [Deep i] {U : Obj X}
    (p : Port E i O U A u) (q : Port E i O (localNames i M) C v)
    (r : TermAt E f (line U (localNames i M))) :
    Code E i O (fun L m W y =>
      Scoped L i (M.to m) W (Canopy.chain W (O ∘ m) (U ∘ m) (A ∘ m) y) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y) (U ∘ m) (f ∘ m)) := by
  let k := p.target
  let z := use (p.target.wk k.drop) (q.target.wk k.drop) (r.pull k.drop) k.var
  let b := Code.prev p (Code.birth (q.pull k.drop) z)
  refine b.deduce ?_
  intro Y L m W y _ _ e Z K n x a₀ x₀ j
  exact e a₀ x₀ j

def ScopedPair (E : Base X) (i : Nat) (M : Room X) (W V B C U F f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (U ∘ m) → Hull.Has L (U ∘ m) (W ∘ m) (V ∘ m) x →
      Scoped L i (M.to m) (W ∘ m) (B ∘ m) (C ∘ m) (F ∘ m) (call (U ∘ m) (question i (M.to m) (F ∘ m)) (f ∘ m) x)

omit [WithTrees] [WithComputation] in
theorem ScopedPair.pull {U : Obj X} (h : ScopedPair E i M W V B C U F f) (r : Arrow L E m) :
    ScopedPair L i (M.to m) (W ∘ m) (V ∘ m) (B ∘ m) (C ∘ m) (U ∘ m) (F ∘ m) (f ∘ m) :=
  fun h₀ => h (r.comp h₀)

omit [WithTrees] in
theorem Code.binary [Deep i] {U : Obj X}
    (p : Port E i O U A u) (v₀ : Port E i O F B w)
    (q : Port E i O (localNames i M) C v)
    (r : TermAt E f (line U (line F (localNames i M)))) :
    Code E i O (fun L m W y =>
      ScopedPair L i (M.to m) W (Canopy.chain W (O ∘ m) (U ∘ m) (A ∘ m) y) (Canopy.chain W (O ∘ m) (F ∘ m) (B ∘ m) y)
        (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y) (U ∘ m) (F ∘ m) (f ∘ m)) := by
  let k := p.target
  let a := (funSpace v₀.target q.target).level (Nat.max_self _)
  let z := use (p.target.wk k.drop) (a.wk k.drop) (r.pull k.drop) k.var
  let b := Code.prev p (Code.unary (M:=M.to Prod.fst) (v₀.pull k.drop) (q.pull k.drop) z)
  refine b.deduce ?_
  intro Y L m W y _ _ e Z K n x a₀ x₀ j
  exact e a₀ x₀ j

end

section
/-! Combine the required input scripts in a single simultaneous declaration. -/
structure Inputs (E : Base X) (i : Nat) (M : Room X) (f g h y : Obj X) : Prop where
  old : TermAt E f (line (Name i (localNames i M)) (localNames i M))
  ask : TermAt E g (line (Name i (localNames i M))
    (line (Name i (localNames i M)) (localNames i M)))
  join : TermAt E h (line (localNames i M) (line (localNames i M) (localNames i M)))
  empty : TermAt E y (localNames i M)

structure Loaded (E : Base X) (i : Nat) (M : Room X) (W A C f g h y : Obj X) : Prop where
  old : Scoped E i M W A C (Name i (localNames i M)) f
  ask : ScopedPair E i M W A A C (Name i (localNames i M)) (Name i (localNames i M)) g
  join : ScopedPair E i M W C C C (localNames i M) (localNames i M) h
  empty : Hull.Has E (localNames i M) W C y

variable {j₀ : Obj X}
omit [WithTrees] [WithComputation] in
theorem Inputs.pull (c : Inputs E i M f g j₀ y) (r : Arrow L E m) :
    Inputs L i (M.to m) (f ∘ m) (g ∘ m) (j₀ ∘ m) (y ∘ m) :=
  ⟨c.old.pull r,c.ask.pull r,c.join.pull r,c.empty.pull r⟩

omit [WithTrees] [WithComputation] in
theorem Loaded.pull (c : Loaded E i M W A C f g j₀ y) (r : Arrow L E m) :
    Loaded L i (M.to m) (W ∘ m) (A ∘ m) (C ∘ m)
      (f ∘ m) (g ∘ m) (j₀ ∘ m) (y ∘ m) := by
  obtain ⟨_,s,z⟩ := c.empty
  exact ⟨Scoped.pull c.old r,ScopedPair.pull c.ask r,ScopedPair.pull c.join r,
    ⟨_,s.pull r,z.pull r⟩⟩

omit [WithTrees] in
theorem Slots.load [Deep i] (p : Slots E i O (localNames i M) T B A C D) (h : Inputs E i M f g j₀ y) :
    Code E i O (fun L m W z =>
      Loaded L i (M.to m) W (Canopy.chain W (O ∘ m) (Name i (localNames i (M.to m))) (A ∘ m) z) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) z)
        (f ∘ m) (g ∘ m) (j₀ ∘ m) (y ∘ m)) := by
  obtain ⟨_,a⟩ := p.title
  obtain ⟨_,c⟩ := p.entry
  let k := Code.both p.output (Code.unary a c h.old) (Code.binary a a c h.ask)
  let q := Code.both p.output (Code.binary c c c h.join) (Code.birth c h.empty)
  refine (Code.both p.output k q).deduce ?_
  intro Y L m W z _ _ u
  obtain ⟨⟨a₀,b₀⟩,c₀,t₀⟩ := u (.refl _)
  exact ⟨a₀,b₀,c₀,t₀⟩

end

end LocalFields
end AddressClosure
end Place
end Annotated.Layered.Mahlo
