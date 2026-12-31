module

public import IIR.LeastHeight.Decision

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! The next base contains only the original names, the base of the old widths and a
Boolean, all at most at level i+1. -/
namespace Annotated.Layered.Ground.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J : Obj X} {i j k l : Nat}

namespace Rise
def tail (i : Nat) (B : Obj X) := Duo i 0 B (K bool)
def core (i : Nat) (A B : Obj X) := Duo i i A (tail i B)
def base (i : Nat) (A B a b : Obj X) := put i i A (tail i B) a (put i 0 B (K bool) b (K yes))
def readA (i : Nat) (A B : Obj X) := feed (fst i i A (tail i B)) (look (core i A B))
def insertA (i : Nat) (A B b : Obj X) :=
  feed (wrap (core i A B)) (place i i A (tail i B) (put i 0 B (K bool) b (K yes)))

def readT (i : Nat) (A B : Obj X) := feed (snd i i A (tail i B)) (look (core i A B))
def insertT (i : Nat) (A B a : Obj X) :=
  feed (wrap (core i A B)) (other i i A (tail i B) a)

def readB (i : Nat) (A B : Obj X) := feed (fst i 0 B (K bool)) (readT i A B)
def insertB (i : Nat) (A B a : Obj X) := feed (insertT i A B a) (place i 0 B (K bool) (K yes))
def readBit (i : Nat) (A B : Obj X) := feed (snd i 0 B (K bool)) (readT i A B)
def insertBit (i : Nat) (A B a b : Obj X) := feed (insertT i A B a) (other i 0 B (K bool) b)

variable [Low i]
variable (a₀ : Form E A i) (b₀ : Form E B i)
include a₀ b₀

omit a₀ in
theorem tailAt : Form E (tail i B) i := (duo b₀ (bit E)).level (Nat.max_eq_left (Nat.zero_le _))

theorem coreAt : Form E (core i A B) i := (duo a₀ (tailAt b₀)).level (Nat.max_self _)

theorem baseAt (u : TermAt E a A) (v : TermAt E b B) :
    TermAt E (base i A B a b) (core i A B) :=
  putAt a₀ (tailAt b₀) u (putAt b₀ (bit E) v (trueBit E))

variable [WithComputation]

theorem toA (v : TermAt E b B) :
    Split (bin (coreAt a₀ b₀)) a₀ (readA i A B) (insertA i A B b) :=
  (observe (coreAt a₀ b₀)).chain (fstSplit a₀ (tailAt b₀) (putAt b₀ (bit E) v (trueBit E))).changeLevels

theorem toT (u : TermAt E a A) :
    Split (bin (coreAt a₀ b₀)) (tailAt b₀) (readT i A B) (insertT i A B a) :=
  (observe (coreAt a₀ b₀)).chain (sndSplit a₀ (tailAt b₀) u).changeLevels

theorem toB (u : TermAt E a A) :
    Split (bin (coreAt a₀ b₀)) b₀ (readB i A B) (insertB i A B a) :=
  (toT a₀ b₀ u).chain (fstSplit b₀ (bit E) (trueBit E)).changeLevels

theorem toBit (u : TermAt E a A) (v : TermAt E b B) :
    Split (bin (coreAt a₀ b₀)) (bit E) (readBit i A B) (insertBit i A B a b) :=
  (toT a₀ b₀ u).chain (sndSplit b₀ (bit E) v).changeLevels

end Rise
end Annotated.Layered.Ground.Width

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
namespace Plant
/-! The same polynomial for proof and formula trees. A leaf retains
its entire payload, even when its arity is empty. -/
def label (i : Nat) (C T : Obj X) := Tall.carrier i i (Marks i C) (T ∘ Prod.fst)
def index (i : Nat) (C T a : Obj X) := Tall.fst i i (Marks i C) (T ∘ Prod.fst) a
def datum (i : Nat) (C T a : Obj X) := Tall.snd i i (Marks i C) (T ∘ Prod.fst) a
def set (i : Nat) (C T I t : Obj X) := Tall.pair i i (Marks i C) (T ∘ Prod.fst) I t
def arity (i : Nat) (C T : Obj X) :=
  funOf (label i C T) (K (U i))
    (Slots i (C ∘ Prod.fst) (index i (C ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd))
variable [WithComputation] [Low i] (c : Form E C i) (d : Form E T i)
include c d
omit [Low i] in
theorem cell : Tall.Cell E i i (Marks i C) (T ∘ Prod.fst) :=
  ⟨marksAt c,d.wk (marksAt c).drop⟩
theorem labelAt : Form E (label i C T) i := (cell c d).form.level (Nat.max_self _)
theorem indexAt (s : TermAt E a (label i C T)) : TermAt E (index i C T a) (Marks i C) :=
  (cell c d).before s
theorem datumAt (s : TermAt E a (label i C T)) : TermAt E (datum i C T a) T :=
  (cell c d).after s
theorem setAt (v : TermAt E I (Marks i C)) (s : TermAt E t T) :
    TermAt E (set i C T I t) (label i C T) := (cell c d).packAt v s
theorem system : FamilyOf E i (label i C T) (arity i C T) :=
  let l := labelAt c d
  let e := c.wk l.drop
  ⟨l,chooseType l (slotsAt e (indexAt e (d.wk l.drop) l.var))⟩
theorem width (s : TermAt E a (label i C T)) :
    Same E (Mahlo.see i (label i C T) (arity i C T) a)
      (Slots i C (index i C T a)) i :=
  let l := labelAt c d
  let e := c.wk l.drop
  letType l (slotsAt e (indexAt e (d.wk l.drop) l.var)) s

variable [Recipes]
def Tree (i : Nat) (C T : Obj X) :=
  treeOf i (label i C T) (arity i C T)
def root (i : Nat) (C T x : Obj X) :=
  headAt i (label i C T) (arity i C T) x
def desc (i : Nat) (C T x : Obj X) :=
  lower i (label i C T) (arity i C T) x
def tag (i : Nat) (C T x : Obj X) := index i C T (root i C T x)
def pos (i : Nat) (C T x : Obj X) := Slots i C (tag i C T x)
def dataAt (i : Nat) (C T x : Obj X) := datum i C T (root i C T x)
def sub (i : Nat) (C T x b : Obj X) := call (pos i C T x) (Tree i C T) (desc i C T x) b
def node (i : Nat) (C T I g f : Obj X) :=
  sup i (label i C T) (arity i C T) (set i C T I g) f

variable [WithTrees]

theorem trees : Form E (Tree i C T) i := (system c d).tree

theorem rootAt (h : TermAt E x (Tree i C T)) : TermAt E (root i C T x) (label i C T) :=
  (system c d).heading h

theorem tagAt (h : TermAt E x (Tree i C T)) : TermAt E (tag i C T x) (Marks i C) :=
  indexAt c d (rootAt c d h)

theorem positions (h : TermAt E x (Tree i C T)) : Form E (pos i C T x) i :=
  slotsAt c (tagAt c d h)

theorem payload (h : TermAt E x (Tree i C T)) :
    TermAt E (dataAt i C T x) T :=
  datumAt c d (rootAt c d h)

theorem descAt (h : TermAt E x (Tree i C T)) :
    TermAt E (desc i C T x) (line (pos i C T x) (Tree i C T)) := by
  let p := width c d (rootAt c d h)
  exact ((system c d).familyBelow h).conv (funEq p.first p (trees c d).same)

theorem child (h : TermAt E x (Tree i C T)) (s : TermAt E b (pos i C T x)) :
    TermAt E (sub i C T x b) (Tree i C T) :=
  use (positions c d h) (trees c d) (descAt c d h) s

end Plant

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
namespace Plant
variable [Recipes] [WithTrees] [WithComputation] [Low i]
  (c : Form E C i) (d : Form E T i)
include c d

variable (m₀ : TermAt E I (Marks i C)) (s : TermAt E t T) (r : TermAt E f (line (Slots i C I) (Tree i C T)))
include m₀ s

omit [Recipes] [WithTrees] in
theorem chosenWidth :
    Same E (Mahlo.see i (label i C T) (arity i C T) (set i C T I t)) (Slots i C I) i :=
  let h := setAt c d m₀ s
  (width c d h).thenEq (Ground.Width.SameLevel.slotEq c ((cell c d).beforeEq m₀ s h.same))

include r
theorem family : TermAt E f (branch i (label i C T) (arity i C T) (set i C T I t)) :=
  let e := (chosenWidth c d m₀ s).rev
  r.conv (funEq e.first e (trees c d).same)

theorem formNode : TermAt E (node i C T I t f) (Tree i C T) :=
  (system c d).cons (setAt c d m₀ s) (family c d m₀ s r)
theorem rootEq : EqAt E (root i C T (node i C T I t f)) (set i C T I t) (label i C T) :=
  (system c d).headingBeta (setAt c d m₀ s) (family c d m₀ s r)
theorem indexEq : EqAt E (tag i C T (node i C T I t f)) I (Marks i C) :=
  (cell c d).beforeEq m₀ s (rootEq c d m₀ s r)
theorem dataEq : EqAt E (dataAt i C T (node i C T I t f)) t T :=
  (cell c d).afterEq m₀ s (rootEq c d m₀ s r)
theorem posEq : Same E (pos i C T (node i C T I t f)) (Slots i C I) i :=
  Ground.Width.SameLevel.slotEq c (indexEq c d m₀ s r)

theorem descEq : EqAt E (desc i C T (node i C T I t f)) f
    (line (pos i C T (node i C T I t f)) (Tree i C T)) :=
  let p := (chosenWidth c d m₀ s).thenEq (posEq c d m₀ s r).rev
  ((system c d).lowerBeta (setAt c d m₀ s) (family c d m₀ s r)).conv
    (funEq p.first p (trees c d).same)

theorem subEq (a₀ : TermAt E a (Slots i C I)) :
    EqAt E (sub i C T (node i C T I t f) a) (call (Slots i C I) (Tree i C T) f a) (Tree i C T) :=
  let p := posEq c d m₀ s r
  arrowAlong p (trees c d).same (descEq c d m₀ s r) (a₀.conv p.rev).same

end Plant

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
namespace Plant
variable [Recipes] [WithTrees] [WithComputation] [Low i]
  (c : Form E C i) (d : Form E T i)
include c d

/-- Induction on the actual open subtrees. The motive need only be
representable, and may use every displayed parameter. -/
theorem induction [Deep j] (p : Say (trees c d).bind j V)
    (x₀ : TermAt E x (Tree i C T))
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
      TermAt L y (Tree i (C ∘ m) (T ∘ m)) →
      (∀ {Z : Type} {J : Base Z} {n : Z → Y} {a : Obj Z}, Arrow J L n →
        TermAt J a (pos i (C ∘ m) (T ∘ m) y ∘ n) →
        V J (fun z => (m (n z), sub i (C ∘ m ∘ n) (T ∘ m ∘ n) (y ∘ n) a z))) →
      V L (fun v => (m v,y v))) :
    V E (fun v => (v,x v)) := by
  obtain ⟨R,h⟩ := p
  let v := trees c d
  let P : Pred X := fun x y => R (x,y)
  have u : Ground.Canopy.Valid E i j (label i C T) (arity i C T) P := by
    intro Y L m y f y₀
    exact h.form.wk (insertOver f v y₀)
  refine (h.read (insertOver (.refl E) v x₀)).mp
    ((WithTrees.realize (system c d)).induct u x₀ ?_)
  intro Y L m y f y₀ b
  refine (h.read (insertOver f v y₀)).mpr (step f y₀ ?_)
  intro Z J n a g a₀
  let r := f.comp g
  let c₁ := c.wk r
  let d₁ := d.wk r
  let t₁ := trees c₁ d₁
  let y₁ := y₀.pull g
  let e := width c₁ d₁ (rootAt c₁ d₁ y₁)
  let w := a₀.conv e.rev
  let z := arrowAlong e t₁.same ((system c₁ d₁).familyBelow y₁).same w.same
  let h₁ := u (r.comp t₁.drop) t₁.var
  exact (h.read (insertOver r v z.second)).mp
    ((b g w).byEq (sameFill t₁ h₁ z.first z.second z))

end Plant

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

/-! A predicate is locally represented by object types. Quantifying
over predicates in these lemmas is external to the displayed calculus. -/
structure Test (X : Type) [Book] where
  run : ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Prop

namespace Test
variable {F G : Test X}

def to (F : Test X) (m : Y → X) : Test Y :=
  ⟨fun L n => F.run L (m ∘ n)⟩

def here (F : Test X) (E : Base X) (x : Obj X) := F.run E id x

def bind (F : Test X) : Question (X × Word) :=
  fun L m => F.run L (Prod.fst ∘ m) (Prod.snd ∘ m)

def join (F G : Test X) : Test X :=
  ⟨fun L m x => F.run L m x ∧ G.run L m x⟩

def atVar (F : Test X) (x : Obj X) : Question X := fun L m => F.run L m (x ∘ m)

def Real (E : Base X) (j : Nat) (A : Obj X) (F : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → Say L j ((F.to m).atVar x)
def Below (E : Base X) (A : Obj X) (F G : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → F.run L m x → G.run L m x

namespace Real
variable (h : Real E j A F)
include h

theorem pull (r : Arrow L E m) : Real L j (A ∘ m) (F.to m) :=
  fun s => h (r.comp s)
theorem atTerm (t₀ : TermAt E t A) : Say E j (F.atVar t) := h (.refl E) t₀
theorem display (a : Form E A i) : Say a.bind j F.bind := h a.drop a.var

theorem join [Fits j] (s : Real E j A G) : Real E j A (F.join G) :=
  fun r t => (h r t).pair (s r t)

theorem further (t₀ : TermAt E t A) (v : F.here E t) (r : Arrow L E m) :
    F.run L m (t ∘ m) := persist (P := F.atVar t) (h.atTerm t₀) r v

theorem transport [Fits i] [Fits j] (a : Form E A i)
    (x₀ : TermAt E x A) (y₀ : TermAt E y A) (e : Coin E i A x y)
    (v : F.here E x) : F.here E y :=
  e.subst a x₀ y₀ (h.display a) v
end Real
end Test

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

structure Rule (X : Type) [Book] where
  act : ∀ {Y : Type}, (Y → X) → Test Y → Test Y
  natural : ∀ {Y Z : Type} (m : Y → X) (n : Z → Y) (P : Test Y),
    (act m P).to n = act (m ∘ n) (P.to n)

def Rule.to (s : Rule X) (m : Y → X) : Rule Y :=
  ⟨fun n => s.act (m ∘ n),fun n f => s.natural (m ∘ n) f⟩

/-- The rule is positive only on represented predicates. In particular
we do not require an object universe closed under taking all subobjects. -/
structure Positive (E : Base X) (j : Nat) (A : Obj X) (s : Rule X) : Prop where
  real : ∀ {Y : Type} {L : Base Y} {m : Y → X} {F : Test Y}, Arrow L E m →
    Test.Real L j (A ∘ m) F → Test.Real L j (A ∘ m) (s.act m F)
  mono : ∀ {Y : Type} {L : Base Y} {m : Y → X} {F G : Test Y}, Arrow L E m →
    Test.Real L j (A ∘ m) F → Test.Real L j (A ∘ m) G →
    Test.Below L (A ∘ m) F G → Test.Below L (A ∘ m) (s.act m F) (s.act m G)

variable {s : Rule X} {F G : Test X}

theorem Positive.pull (p : Positive E j A s) (r : Arrow L E m) :
    Positive L j (A ∘ m) (s.to m) :=
  ⟨fun a => p.real (r.comp a),fun a => p.mono (r.comp a)⟩

theorem Rule.push (p : Positive E j A s) (f : Test.Real E j A F)
    (t₀ : TermAt E t A) (w : (s.act id F).here E t) (r : Arrow L E m) :
    (s.act m (F.to m)).here L (t ∘ m) := by
  have e := Test.Real.further (p.real (.refl E) f) t₀ w r
  change ((s.act id F).to m).here L (t ∘ m) at e
  rw [s.natural] at e
  exact e

def Range (j : Nat) (A B : Obj X) (q : Family X) : Test X :=
  ⟨fun L m x => ∃ a : Obj _, TermAt L a (B ∘ m) ∧
    Coin L j (A ∘ m) (fun z => q (m z,a z)) x⟩

theorem covered [Fits j] {q : Family X} (h : Form E A j) (k : Form E B j)
    (w : TermAt k.bind q (A ∘ Prod.fst)) : Test.Real E j A (Range j A B q) := by
  intro Y L m t r t₀
  let b := k.wk r
  let v := w.pull (r.pair k)
  exact Say.reply b (sayCoin (h.wk (r.comp b.drop)) v (t₀.pull b.drop)) (Nat.le_refl _)

theorem offer [Fits j] {q : Family X} (h : Form E A j) (k : Form E B j)
    (w : TermAt k.bind q (A ∘ Prod.fst)) (v : TermAt E t B) :
    (Range j A B q).here E (fill q t) :=
  ⟨_,v,Coin.refl h (specialize k w v)⟩

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Canopy hiding Valid
open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
open Annotated.Layered.Mahlo.Place (Row Grid atW)
namespace Growth
open Plant
variable {s : Rule X} {H : Grid X} {D : Row X} {P₀ P₁ : Test X}
variable [Recipes]

def forest (i : Nat) (C T x : Obj X) : Family X :=
  sub i (C ∘ Prod.fst) (T ∘ Prod.fst) (x ∘ Prod.fst) Prod.snd

def edges (i : Nat) (C T x : Obj X) : Test X :=
  Range i (Tree i C T) (pos i C T x) (forest i C T x)

def branches (i : Nat) (C T x : Obj X) : Test X :=
  Range i T (pos i C T x) (fun p => dataAt i (C ∘ Prod.fst) (T ∘ Prod.fst)
    (forest i C T x) p)

/-- An occurrence of a child is witnessed by its slot. Different
branches may give the same premise. -/
def premise (i : Nat) (C T : Obj X) (s : Rule X) : Test X :=
  ⟨fun L m x => (s.act m (branches i (C ∘ m) (T ∘ m) x)).here L
    (dataAt i (C ∘ m) (T ∘ m) x)⟩

structure Model (E : Base X) (i : Nat) (C T : Obj X) (s : Rule X)
    (H : Grid X) (D : Row X) : Prop where
  graph : Graph E i (Tree i C T) H D
  down : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
    TermAt L a (Tree i (C ∘ m) (T ∘ m)) → TermAt L b (Tree i (C ∘ m) (T ∘ m)) →
    (Able L (Mahlo.Place.cell (H ∘ m) a b) ↔ (edges i (C ∘ m) (T ∘ m) a).here L b)
  fits : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (Tree i (C ∘ m) (T ∘ m)) →
    (Able L (atW (D ∘ m) a) ↔ (premise i C T s).run L m a)

theorem Model.pull (h : Model E i C T s H D) (r : Arrow L E m) :
    Model L i (C ∘ m) (T ∘ m) (s.to m) (H ∘ m) (D ∘ m) :=
  ⟨h.graph.pull r,fun e => h.down (r.comp e),fun e => h.fits (r.comp e)⟩

variable [WithTrees] [WithComputation] [Low i]
variable (c : Form E C i) (d : Form E T i)
include c d

theorem realEdges (p : TermAt E x (Tree i C T)) :
    Test.Real E i (Tree i C T) (edges i C T x) :=
  let a := positions c d p
  covered (trees c d) a (child (c.wk a.drop) (d.wk a.drop) (p.pull a.drop) a.var)

theorem realBranches (p : TermAt E x (Tree i C T)) :
    Test.Real E i T (branches i C T x) :=
  let a := positions c d p
  let c₁ := c.wk a.drop
  let d₁ := d.wk a.drop
  covered d a (payload c₁ d₁ (child c₁ d₁ (p.pull a.drop) a.var))

theorem realPremise (p : Positive E i T s) :
    Test.Real E i (Tree i C T) (premise i C T s) := by
  intro Y L m x r t₀
  let f := c.wk r
  let e := d.wk r
  let b := branches i (C ∘ m) (T ∘ m) x
  refine (Test.Real.atTerm (p.real r (realBranches f e t₀)) (payload f e t₀)).congr ?_
  intro Z K n g
  change ((s.act m b).to n).here K (dataAt i _ _ x ∘ n) ↔ _
  rw [s.natural]
  rfl

theorem display (p : Positive E i T s) :
    ∃ H D, Model E i C T s H D := by
  let h := trees c d
  let k := h.wk h.drop
  obtain ⟨R,r⟩ := Test.Real.display (realEdges (c.wk h.drop) (d.wk h.drop) h.var) k
  obtain ⟨B,b⟩ := Test.Real.display (realPremise c d p) h
  refine ⟨(fun v a b => R ((v,a),b)),(fun v a => B (v,a)),⟨h,?_,?_⟩,?_,?_⟩
  · intro Y L m x y e x₀ y₀
    exact r.form.wk (insertOver (insertOver e h x₀) k y₀)
  · intro Y L m x e x₀
    exact b.form.wk (insertOver e h x₀)
  · intro Y L m x y e x₀ y₀
    exact r.read (insertOver (insertOver e h x₀) k y₀)
  · intro Y L m x e x₀
    exact b.read (insertOver e h x₀)
end Growth

end Annotated.Layered.Ground.Tableau
