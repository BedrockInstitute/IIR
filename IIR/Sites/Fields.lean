module

public import IIR.Sites.Formation
public import IIR.Sites.Positions

@[expose] public section

set_option autoImplicit false

section
/-! Lift a small index and extend the branch function. Both composites compute by
judgemental equality. For a general large index first use uniqueness for the unit type
and reconstruction for Σ. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

theorem expandFun (h : Form E A i) (k : Form E B j) (p : TermAt E f (line A B)) :
    EqAt E (funOf A B (call (next A) (next B) (next f) Prod.snd)) f (line A B) :=
  arrowEta h k p

theorem recover [Layered.Fits i] [Layered.Fits j] (h : Form E A i) (s : TermAt E x (pad i j A)) :
    EqAt E (up i j A (forget i j A x)) x (pad i j A) := by
  let k := constant h (one _ j)
  let z := proj₁ h k s
  let t := proj₂ h k s
  let e := constBeta h z (one _ j)
  let u₀ := (t.conv e)
  let e' := unitPath u₀
  let c := (one E j)
  let v := pairOf (h.wk c.drop) (one _ j) (z.pull c.drop) c.var
  let w := sameBody c ((timesForm h c).wk c.drop) v (Script.sole _ j) u₀ e'.rev
  exact w.thenEq (etaPair h k s)

def spread (i j : Nat) (A B f : Obj X) : Obj X :=
  funOf (pad i j A) B (call (next A) (next B) (next f) (forget i j (next A) Prod.snd))
def restrict (i j : Nat) (A B f : Obj X) : Obj X :=
  funOf A B (call (next (pad i j A)) (next B) (next f) (up i j (next A) Prod.snd))

theorem spreadAt [Layered.Fits i] [Layered.Fits j] (h : Form E A i) (k : Form E B l) (s : TermAt E f (line A B)) :
    TermAt E (spread i j A B f) (line (pad i j A) B) := by
  let q := timesForm h (one E j)
  exact funLam q k (use (h.wk q.drop) (k.wk q.drop) (s.pull q.drop)
    (project (h.wk q.drop) (one _ j) q.var))

theorem restrictAt [Layered.Fits i] [Layered.Fits j] (h : Form E A i) (k : Form E B l)
    (s : TermAt E f (line (pad i j A) B)) : TermAt E (restrict i j A B f) (line A B) := by
  let q := timesForm h (one E j)
  exact funLam h k (use (q.wk h.drop) (k.wk h.drop)
    (s.pull h.drop) (Place.Registry.plus (j := j) (h.wk h.drop) h.var))
end VTree

end Annotated.Layered.Mahlo

/-! The computation relating small branches to lifted branches applies at arbitrary
open terms. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable (h : Form E A i) (k : Form E B l)
include h k

theorem spreadBeta [Layered.Fits i] [Layered.Fits j] (s : TermAt E f (line A B)) (t₀ : TermAt E t (pad i j A)) :
    EqAt E (call (pad i j A) B (spread i j A B f) t) (call A B f (forget i j A t)) B := by
  let q := timesForm h (one E j)
  exact Script.beta q (k.wk q.drop) (use (h.wk q.drop) (k.wk q.drop) (s.pull q.drop)
    (project (h.wk q.drop) (one _ j) q.var)) t₀

theorem restrictBeta [Layered.Fits i] [Layered.Fits j] (s : TermAt E f (line (pad i j A) B)) (t₀ : TermAt E t A) :
    EqAt E (call A B (restrict i j A B f) t) (call (pad i j A) B f (up i j A t)) B := by
  let q := timesForm h (one E j)
  exact Script.beta h (k.wk h.drop) (use (q.wk h.drop) (k.wk h.drop)
    (s.pull h.drop) (Place.Registry.plus (j := j) (h.wk h.drop) h.var)) t₀

theorem upDown [Layered.Fits i] [Layered.Fits j] (s : TermAt E f (line (pad i j A) B)) :
    EqAt E (spread i j A B (restrict i j A B f)) f (line (pad i j A) B) := by
  let u₀ := timesForm h (one E j)
  let r := u₀.drop
  let a₀ := h.wk r
  let b₀ := k.wk r
  let t₀ := project a₀ (one _ j) u₀.var
  let p := s.pull r
  let w := restrictBeta a₀ b₀ p t₀
  let z := arrowEq (u₀.wk r) b₀ p.same
    (Place.Registry.plus (j := j) a₀ t₀) (recover a₀ u₀.var)
  exact (lamEq u₀ b₀ (w.thenEq z)).thenEq (expandFun u₀ k s)

theorem downUp [Layered.Fits i] [Layered.Fits j] (s : TermAt E f (line A B)) :
    EqAt E (restrict i j A B (spread i j A B f)) f (line A B) := by
  let r := h.drop
  let a₀ := h.wk r
  let b₀ := k.wk r
  let t₀ := Place.Registry.plus (j := j) a₀ h.var
  let p := s.pull r
  let w := spreadBeta a₀ b₀ p t₀
  let z := arrowEq a₀ b₀ p.same (project a₀ (one _ j) t₀) (retract a₀ h.var)
  exact (lamEq h b₀ (w.thenEq z)).thenEq (expandFun h k s)
end VTree

end Annotated.Layered.Mahlo

end

/-! At the ceiling we only compare results of iterations on a tree and
    its reconstruction. There is no requirement that the trees be equal. -/
namespace Annotated.Layered.Mahlo.Canopy
open Annotated.Write hiding U
open Annotated.Layered.Script
open ObjectTrees (Handler applied equate)

class Recipes where
  trees : Nat → Term → Term → Term
  build : Nat → Term → Term → Term → Term → Term
  read : Nat → Term → Term → Term → Term
  branches : Nat → Term → Term → Term → Term
  run : Nat → Nat → Term → Term → Term → (Term → Term → Term → Term) → Term

variable {X Y : Type} {i l : Nat}

def chain (A B V f g : Obj X) : Obj X :=
  funOf A V (Script.call (next B) (next V) (next f)
    (Script.call (next A) (next B) (next g) Prod.snd))

variable [Recipes]

def treeOf (i : Nat) (A B : Obj X) : Obj X := fun q => Recipes.trees i (A q) (B q)
def branch (i : Nat) (A B a : Obj X) := line (see i A B a) (treeOf i A B)
def sup (i : Nat) (A B a b : Obj X) : Obj X :=
  fun q => Recipes.build i (A q) (B q) (a q) (b q)
def headAt (i : Nat) (A B x : Obj X) : Obj X :=
  fun q => Recipes.read i (A q) (B q) (x q)
def lower (i : Nat) (A B x : Obj X) : Obj X :=
  fun q => Recipes.branches i (A q) (B q) (x q)
def rebuilt (i : Nat) (A B x : Obj X) :=
  sup i A B (headAt i A B x) (lower i A B x)
def iterate (i l : Nat) (A B V : Obj X) (H : Handler X) : Obj X :=
  fun q => Recipes.run i l (A q) (B q) (V q) (H q)

variable [Book] {E : Base X} {L : Base Y} {m : Y → X}
variable {A B x a b V : Obj X} {H : Handler X}

structure FamilyOf (E : Base X) (i : Nat) (A B : Obj X) : Prop where
  base : Form E A i
  fibers : TermAt E B (family i A)

def Step (E : Base X) (i : Nat) (A B V : Obj X) (H : Handler X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b t : Obj Y⦄,
    Arrow L E m → TermAt L a (A ∘ m) →
    TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
    TermAt L t (line (see i (A ∘ m) (B ∘ m) a) (V ∘ m)) →
    TermAt L (applied (H ∘ m) a b t) (V ∘ m)

abbrev Pred (X : Type) := X → Term → Term

def atTree (P : Pred X) (x : Obj X) : Obj X := fun q => P q (x q)

def Valid (E : Base X) (i l : Nat) (A B : Obj X) (P : Pred X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃y : Obj Y⦄, Arrow L E m →
    TermAt L y (treeOf i (A ∘ m) (B ∘ m)) → Form L (atTree (P ∘ m) y) l

def Below (E : Base X) (i : Nat) (A B : Obj X) (P : Pred X) (x : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃u : Obj Y⦄,
    Arrow L E m → TermAt L u (see i (A ∘ m) (B ∘ m) (headAt i A B x ∘ m)) →
    Able L (atTree (P ∘ m)
      (Script.call (see i (A ∘ m) (B ∘ m) (headAt i A B x ∘ m))
        (treeOf i (A ∘ m) (B ∘ m)) (lower i A B x ∘ m) u))

def Progressive (E : Base X) (i : Nat) (A B : Obj X) (P : Pred X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
    Arrow L E m → TermAt L y (treeOf i (A ∘ m) (B ∘ m)) →
    Below L i (A ∘ m) (B ∘ m) (P ∘ m) y → Able L (atTree (P ∘ m) y)

structure Realization (E : Base X) (i : Nat) (A B : Obj X) : Prop where
  tree : Form E (treeOf i A B) i
  cons : ∀ {a b}, TermAt E a A → TermAt E b (branch i A B a) →
    TermAt E (sup i A B a b) (treeOf i A B)
  heading : ∀ {x}, TermAt E x (treeOf i A B) → TermAt E (headAt i A B x) A
  familyBelow : ∀ {x}, TermAt E x (treeOf i A B) →
    TermAt E (lower i A B x) (branch i A B (headAt i A B x))
  headingBeta : ∀ {a b}, TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (headAt i A B (sup i A B a b)) a A
  lowerBeta : ∀ {a b}, TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (lower i A B (sup i A B a b)) b (branch i A B a)
  iterates : ∀ {l} [Layered.Fits l] {V H}, Form E V l → Step E i A B V H →
    TermAt E (iterate i l A B V H) (line (treeOf i A B) V)
  iteratesBeta : ∀ {l} [Layered.Fits l] {V H a b}, Form E V l → Step E i A B V H →
    TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (Script.call (treeOf i A B) V (iterate i l A B V H) (sup i A B a b))
      (applied H a b (chain (see i A B a) (treeOf i A B) V (iterate i l A B V H) b)) V
  foldPath : ∀ {l} [Layered.Fits l] {V H x}, Form E V l → Step E i A B V H →
    TermAt E x (treeOf i A B) →
    Able E (equate l V
      (Script.call (treeOf i A B) V (iterate i l A B V H) (rebuilt i A B x))
      (Script.call (treeOf i A B) V (iterate i l A B V H) x))
  induct : ∀ {l} [Layered.Fits l] {P x}, Valid E i l A B P → TermAt E x (treeOf i A B) →
    Progressive E i A B P → Able E (atTree P x)

class WithTrees [Book] [Recipes] : Prop where
  realize : ∀ {X : Type} {E : Base X} {i : Nat} [Deep i] {A B},
    FamilyOf E (i+1) A B → Realization E (i+1) A B

namespace FamilyOf

omit [Recipes] in
theorem pull (p : FamilyOf E i A B) (r : Arrow L E m) :
    FamilyOf L i (A ∘ m) (B ∘ m) := ⟨p.base.wk r, p.fibers.pull r⟩

omit [Recipes] in
theorem field [Layered.Fits i] (p : FamilyOf E i A B) (n : TermAt E a A) :
    Form E (see i A B a) i := mapType p.base p.fibers n

variable [WithTrees] [Deep i] (p : FamilyOf E (i+1) A B)
include p

theorem tree : Form E (treeOf (i+1) A B) (i+1) := (WithTrees.realize p).tree

theorem domain (n : TermAt E a A) : Form E (branch (i+1) A B a) (i+1) :=
  (funSpace (p.field n) p.tree).level (Nat.max_self _)

theorem cons (n : TermAt E a A) (v : TermAt E b (branch (i+1) A B a)) :
    TermAt E (sup (i+1) A B a b) (treeOf (i+1) A B) :=
  (WithTrees.realize p).cons n v

theorem heading (n : TermAt E x (treeOf (i+1) A B)) :
    TermAt E (headAt (i+1) A B x) A := (WithTrees.realize p).heading n

theorem familyBelow (n : TermAt E x (treeOf (i+1) A B)) :
    TermAt E (lower (i+1) A B x) (branch (i+1) A B (headAt (i+1) A B x)) :=
  (WithTrees.realize p).familyBelow n

theorem reconstruction (n : TermAt E x (treeOf (i+1) A B)) :
    TermAt E (rebuilt (i+1) A B x) (treeOf (i+1) A B) :=
  p.cons (p.heading n) (p.familyBelow n)

theorem headingBeta (n : TermAt E a A) (v : TermAt E b (branch (i+1) A B a)) :
    EqAt E (headAt (i+1) A B (sup (i+1) A B a b)) a A :=
  (WithTrees.realize p).headingBeta n v

theorem lowerBeta (n : TermAt E a A) (v : TermAt E b (branch (i+1) A B a)) :
    EqAt E (lower (i+1) A B (sup (i+1) A B a b)) b (branch (i+1) A B a) :=
  (WithTrees.realize p).lowerBeta n v

theorem iterates [Layered.Fits l] (h : Form E V l) (c : Step E (i+1) A B V H) :
    TermAt E (iterate (i+1) l A B V H) (line (treeOf (i+1) A B) V) :=
  (WithTrees.realize p).iterates h c

theorem iteratesBeta [Layered.Fits l] (h : Form E V l) (c : Step E (i+1) A B V H)
    (n : TermAt E a A) (v : TermAt E b (branch (i+1) A B a)) :
    EqAt E (Script.call (treeOf (i+1) A B) V (iterate (i+1) l A B V H) (sup (i+1) A B a b))
      (applied H a b
        (chain (see (i+1) A B a) (treeOf (i+1) A B) V (iterate (i+1) l A B V H) b)) V :=
  (WithTrees.realize p).iteratesBeta h c n v

theorem foldPath [Layered.Fits l] (h : Form E V l) (c : Step E (i+1) A B V H)
    (n : TermAt E x (treeOf (i+1) A B)) :
    Able E (equate l V
      (Script.call (treeOf (i+1) A B) V (iterate (i+1) l A B V H) (rebuilt (i+1) A B x))
      (Script.call (treeOf (i+1) A B) V (iterate (i+1) l A B V H) x)) :=
  (WithTrees.realize p).foldPath h c n

end FamilyOf

end Annotated.Layered.Mahlo.Canopy

/-! Literal labels of the three cases in a large indexed signature.
The input type, output family, methods and final operand remain open. -/
namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script

abbrev quoteRank (j : Nat) : IIR.Levels := ⟨.indexed j,0,j⟩
abbrev bookAt (j : Nat) (A B : Term) : Params := ⟨quoteRank j,A,B⟩
def domain (j : Nat) {X : Type} (A B : Obj X) := sigTy (quoteRank j) A B
def shell (j : Nat) {X : Type} (A B z : Obj X) := ix (quoteRank j) A j B z

namespace Labels
variable (p : Params) (l : Nat) (P : Term)
def atSig (s : Term) := val p.sig (U l) P s
def sides (a f : Term) :=
  pi a fun x => atSig p l P (val a p.sig f x)
def stopPart (z o : Term) := atSig p l P (p.stop z o)
def noField (z : Term) := pi (p.output z) (stopPart p l P z)
def ending := pi p.I (noField p l P)

def ordinary (a f : Term) := sides p l P a f ⟶ atSig p l P (p.arg a f)
def oneField (a : Term) := pi (a ⟶ p.sig) (ordinary p l P a)
def immediate := pi (U p.r.i) (oneField p l P)

def recursive (a d f : Term) := sides p l P (p.results a d) f ⟶ atSig p l P (p.recField a d f)
def tail (a d : Term) := pi (p.results a d ⟶ p.sig) (recursive p l P a d)
def extension (a : Term) := pi (a ⟶ p.I) (tail p l P a)
def later := pi (U p.r.i) (extension p l P)

def sequence := pi p.sig (atSig p l P)
def last := later p l P ⟶ sequence p l P
def middle := immediate p l P ⟶ last p l P
def first := ending p l P ⟶ middle p l P

def fold (a b c : Term) :=
  let init := p.tag (.fold p.r l) (fun q => pi (q.sig ⟶ U l) (first q l))
  let f := app (p.sig ⟶ U l) (first p l) init P
  let g := val (ending p l P) (middle p l P) f a
  let h := val (immediate p l P) (last p l P) g b
  val (later p l P) (sequence p l P) h c
def read (a b c s : Term) := app p.sig (atSig p l P) (fold p l P a b c) s
def descend (a b c d f : Term) := lam d
  (fun x => atSig p l P (val d p.sig f x))
  (fun x => read p l P a b c (val d p.sig f x))
def endValue (a z o : Term) :=
  app (p.output z) (stopPart p l P z) (app p.I (noField p l P) a z) o
def argValue (a b c d f : Term) :=
  let t := app (U p.r.i) (oneField p l P) b d
  let u := app (d ⟶ p.sig) (ordinary p l P d) t f
  val (sides p l P d f) (atSig p l P (p.arg d f)) u (descend p l P a b c d f)
def recValue (a b c d e f : Term) :=
  let t := app (U p.r.i) (extension p l P) c d
  let u := app (d ⟶ p.I) (tail p l P d) t e
  let v := app (p.results d e ⟶ p.sig) (recursive p l P d e) u f
  val (sides p l P (p.results d e) f) (atSig p l P (p.recField d e f)) v
    (descend p l P a b c (p.results d e) f)
end Labels

end Annotated.Layered.Tall

section
set_option maxHeartbeats 750000
set_option maxRecDepth 2200
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] {H : Requirement} {X : Type} {E : Stage H X} {r : Rank}
variable {l : Nat} [Fits l]

def Motive.atom (m : Motive E r l) (x : X) : Annotated.Write.Params :=
  ⟨r.cfg,m.par.I.code x,m.par.O.code x⟩

open GeneralIIR.Section
open Annotated.Layered.Tall.Labels

theorem penPi {i j} (A : TypeAt E i) (B : TypeAt A.bind j) (x : X) (a : Word) (b : Word → Word)
    (u : A.code x = a) (v : ∀ z, B.code (x,z) = b z) :
    (A.pi B).code x = Annotated.Write.pi a b := by
  subst a
  rw [← show (fun z => B.code (x,z)) = b from funext v]
  rfl

theorem penArrow {i j} (A : TypeAt E i) (B : TypeAt E j) (x : X) (a b : Word)
    (u : A.code x = a) (v : B.code x = b) :
    (A.arrow B).code x = Annotated.Write.arrow a b := by
  subst a b
  rfl

namespace Motive
variable (m : Motive E r l)
theorem ownNeed (x : X) (a i s : Word) :
    m.need.code (((x,a),i),s) = recursive (m.atom x) l (m.demand.code x) a i s := by
  let n := m.head.up m.items
  let A := m.varA.pull m.items.drop
  let f := m.nextMap.var.pull m.items.drop
  exact penArrow (n.hypothesis (n.par.outputs A f) m.items.var)
    (n.result (n.par.recField n.ready A f m.items.var)) (((x,a),i),s)
    (sides (m.atom x) l (m.demand.code x) ((m.atom x).results a i) s)
    (atSig (m.atom x) l (m.demand.code x) ((m.atom x).recField a i s)) rfl rfl

theorem ownGate (x : X) (a i : Word) :
    m.gate.code ((x,a),i) = tail (m.atom x) l (m.demand.code x) a i :=
  penPi m.items m.need ((x,a),i) (Annotated.Write.arrow ((m.atom x).results a i) (m.atom x).sig)
    (recursive (m.atom x) l (m.demand.code x) a i) rfl (m.ownNeed x a i)

theorem ownSeed (x : X) (a : Word) :
    m.recursiveSeed.code (x,a) = extension (m.atom x) l (m.demand.code x) a :=
  penPi m.nextMap m.gate (x,a) (Annotated.Write.arrow a (m.atom x).I)
    (tail (m.atom x) l (m.demand.code x) a) rfl (m.ownGate x a)

theorem ownRec (x : X) :
    m.recCase.code x = later (m.atom x) l (m.demand.code x) :=
  penPi m.varType m.recursiveSeed x (U r.i) (extension (m.atom x) l (m.demand.code x))
    rfl (m.ownSeed x)
theorem spellEnd (x : X) :
    ((generic r l).endCase.over m.place).code x =
      Annotated.Layered.Tall.Labels.ending (m.atom x) l (m.demand.code x) := rfl
theorem spellArg (x : X) :
    ((generic r l).argCase.over m.place).code x =
      Annotated.Layered.Tall.Labels.immediate (m.atom x) l (m.demand.code x) := rfl
theorem spellRec (x : X) :
    ((generic r l).recCase.over m.place).code x =
      Annotated.Layered.Tall.Labels.later (m.atom x) l (m.demand.code x) := (m.caseSpell x).symm.trans (m.ownRec x)
end Motive

end GeneralIIR.Tight.Builder.Indexed

end

section
set_option maxHeartbeats 530000
set_option maxRecDepth 2400
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] {H : Requirement} {X : Type} {E : Stage H X} {r : Rank}
variable {l : Nat} [Fits l]
open GeneralIIR.Section Annotated.Layered.Tall.Labels

namespace Motive
variable (r : Rank) (l : Nat) [Fits l] (I O P : Word)

def literal (r : Rank) (I O : Word) : Annotated.Write.Params := ⟨r.cfg,I,O⟩

theorem spellLast :
    (generic r l).lastClause.code ((((),I),O),P) = last (literal r I O) l P :=
  penArrow (generic r l).recCase (generic r l).replies ((((),I),O),P)
    (later (literal r I O) l P) (sequence (literal r I O) l P)
    ((generic r l).ownRec ((((),I),O),P)) rfl

theorem spellMiddle :
    (generic r l).middleClause.code ((((),I),O),P) = middle (literal r I O) l P :=
  penArrow (generic r l).argCase (generic r l).lastClause ((((),I),O),P)
    (immediate (literal r I O) l P) (last (literal r I O) l P)
    ((generic r l).spellArg ((((),I),O),P)) (spellLast r l I O P)

theorem spellFirst :
    (generic r l).clauses.code ((((),I),O),P) = first (literal r I O) l P :=
  penArrow (generic r l).endCase (generic r l).middleClause ((((),I),O),P)
    (ending (literal r I O) l P) (middle (literal r I O) l P)
    ((generic r l).spellEnd ((((),I),O),P)) (spellMiddle r l I O P)

def formalBody (p : Annotated.Write.Params) (l : Nat) :=
  Annotated.Write.pi (Annotated.Write.arrow p.sig (U l)) (first p l)

theorem spellStart :
    ((motiveAt r l).pi (generic r l).clauses).code (((),I),O) =
      formalBody (literal r I O) l :=
  penPi (motiveAt r l) (generic r l).clauses (((),I),O)
    (Annotated.Write.arrow (literal r I O).sig (U l)) (first (literal r I O) l)
    rfl (spellFirst r l I O)

def upper (r : Rank) (l : Nat) (I : Word) :=
  Annotated.Write.pi (Annotated.Write.arrow I (U r.j)) fun O => formalBody (literal r I O) l

theorem spellUpper :
    let a := TypeAt.U (root Fields) r.k
    let b := a.var.el.family r.j
    (b.pi ((motiveAt r l).pi (generic r l).clauses)).code ((),I) = upper r l I :=
  let a := TypeAt.U (root Fields) r.k
  penPi (a.var.el.family r.j) ((motiveAt r l).pi (generic r l).clauses) ((),I)
    (Annotated.Write.arrow I (U r.j)) (fun O => formalBody (literal r I O) l) rfl
    (spellStart r l I)

theorem spellTop :
    (foldTy r l).code () = Annotated.Write.pi (U r.k) (upper r l) :=
  let a := TypeAt.U (root Fields) r.k
  penPi a ((a.var.el.family r.j).pi ((motiveAt r l).pi (generic r l).clauses))
    () (U r.k) (upper r l) rfl (spellUpper r l)

end Motive

section
namespace Methods
open Motive
variable (r : Rank) (l : Nat) [Fits l] (I O P a b c : Word)

theorem spellTag :
    tagCode r l I O =
    (literal r I O).tag (.fold r.cfg l) (fun q => formalBody q l) := by
  unfold tagCode
  dsimp only
  rw [spellUpper r l I]
  change appCode _ (appCode ((foldTy r l).code ()) _ _) _ = _
  rw [spellTop]
  rfl

theorem spellMatrix :
    matrix r l I O P a b c =
      Annotated.Layered.Tall.Labels.fold (literal r I O) l P a b c := by
  unfold matrix
  dsimp only
  rw [spellStart,spellFirst,spellMiddle,spellLast,spellTag]
  rfl
end Methods

namespace Methods
variable (m : Methods E r l)
theorem spellRead (s : Value m.m.sig) (x : X) :
    (m.read s).code x = Annotated.Layered.Tall.Labels.read (m.m.atom x) l (m.m.demand.code x)
      (m.atEnd.code x) (m.atArg.code x) (m.atRec.code x) (s.code x) := by
  have e := (m.spell x).trans (spellMatrix _ _ _ _ _ _ _ _)
  exact congrArg (fun t => Annotated.Write.app (m.m.atom x).sig
    (atSig (m.m.atom x) l (m.m.demand.code x)) t (s.code x)) e
end Methods

end

end GeneralIIR.Tight.Builder.Indexed

end

namespace Annotated.Layered.Tall
open Annotated.Write hiding U
open Annotated.Layered.Script
open GeneralIIR.Tight.Builder
variable [Book] {X Y : Type} {E : Base X} {F : Base Y}
  {i j l : Nat} {A B C P x y z e v u t a b c s f g d : Obj X}

def pos (j l : Nat) (A B P s : Obj X) := call (domain j A B) (K (U l)) P s

structure Plan (E : Base X) (j l : Nat) (A B P a b c : Obj X) : Prop where
  frame : Scheme E (quoteRank j) A B
  family : TermAt E P (fun x => domain j A B x ⟶ U l)
  done : TermAt E a (fun x => Labels.ending (bookAt j (A x) (B x)) l (P x))
  arg : TermAt E b (fun x => Labels.immediate (bookAt j (A x) (B x)) l (P x))
  rec' : TermAt E c (fun x => Labels.later (bookAt j (A x) (B x)) l (P x))

def read (j l : Nat) (A B P a b c s : Obj X) :=
  fun x => Labels.read (bookAt j (A x) (B x)) l (P x) (a x) (b x) (c x) (s x)

theorem packLaws : Includes Fixed.atTable Indexed.Laws := fun h => (Fixed.core h).indexed

def slot {k : Nat} (t : TypeAt (Fixed.site E) k) (h : TermAt E x t.code) : Value t where
  code := x
  ok := by
    intro d eq
    cases eq
    exact h

set_option maxRecDepth 2200
namespace Plan
variable [Layered.Fits j] [Layered.Fits l] (p : Plan E j l A B P a b c)

def focus (p : Plan E j l A B P a b c) :
    Indexed.Motive (Fixed.site E) (withIndex j 0 j) l :=
  ⟨p.frame.labelled,Fixed.indexed,Fixed.tm (funSpace p.frame.sig (univ E l)) p.family⟩

def signed {k : Nat} (t : TypeAt (Fixed.site E) k) (h : TermAt E x y)
    (w : y = t.code) : Value t :=
  ⟨x,by
    intro d eq
    cases eq
    rw [← w]
    exact h⟩

set_option maxHeartbeats 1150000 in
def methods (p : Plan E j l A B P a b c) :
    Indexed.Methods (Fixed.site E) (withIndex j 0 j) l :=
  ⟨p.focus,fun h => (packLaws h).toFolds,signed _ p.done (funext fun x => (p.focus.spellEnd x).symm),
    signed _ p.arg (funext fun x => (p.focus.spellArg x).symm),
    signed _ p.rec' (funext fun x => (p.focus.spellRec x).symm)⟩

include p
set_option maxHeartbeats 780000 in
theorem typed (k : TermAt E s (domain j A B)) :
    TermAt E (read j l A B P a b c s) (pos j l A B P s) :=
  by
    have e := Fixed.typed (p.methods.read (Fixed.tm p.frame.sig k))
    have w := funext (p.methods.spellRead (Fixed.tm p.frame.sig k))
    rw [w] at e
    exact e

end Plan

end Annotated.Layered.Tall

set_option maxHeartbeats 530000
set_option maxRecDepth 2400
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] {H : Requirement} {X : Type} {E : Stage H X} {r : Rank}
variable {l : Nat} [Fits l]
open GeneralIIR.Section Annotated.Layered.Tall.Labels

theorem penLam {i j} (A : TypeAt E i) {B : TypeAt A.bind j} (u : Value B)
    (x : X) (a : Word) (b v : Word → Word)
    (e : A.code x = a) (f : ∀ z, B.code (x,z) = b z) (s : ∀ z, u.code (x,z) = v z) :
    (A.lam u).code x = Annotated.Write.lam a b v := by
  subst a
  rw [← show (fun z => B.code (x,z)) = b from funext f]
  rw [← show (fun z => u.code (x,z)) = v from funext s]
  rfl

namespace Methods
variable (g : Methods E r l)
theorem spellDown {k} (A : TypeAt E k) (f : Value (A.arrow g.m.sig)) (x : X) :
    (g.descend A f).code x = Annotated.Layered.Tall.Labels.descend (g.m.atom x) l (g.m.demand.code x)
      (g.atEnd.code x) (g.atArg.code x) (g.atRec.code x) (A.code x) (f.code x) := by
  let h := g.up A
  let s := (A.pull A.drop).call h.m.sig (f.pull A.drop) A.var
  let p := g.m.atom x
  let t := fun z => Annotated.Write.val (A.code x) p.sig (f.code x) z
  exact penLam A (h.read s) x (A.code x) (fun z => atSig p l (g.m.demand.code x) (t z))
    (fun z => Annotated.Layered.Tall.Labels.read p l (g.m.demand.code x)
      (g.atEnd.code x) (g.atArg.code x) (g.atRec.code x) (t z))
    rfl (fun _ => rfl) (fun z => h.spellRead s (x,z))

theorem spellFinish (z : Value g.m.par.I) (o : Value (g.m.par.out z)) (x : X) :
    (g.finish z o).code x = endValue (g.m.atom x) l (g.m.demand.code x)
      (g.atEnd.code x) (z.code x) (o.code x) := rfl

theorem spellPlain (A : TypeAt E r.i) (f : Value (A.arrow g.m.sig)) (x : X) :
    (g.plain A f).code x = argValue (g.m.atom x) l (g.m.demand.code x)
      (g.atEnd.code x) (g.atArg.code x) (g.atRec.code x) (A.code x) (f.code x) := by
  unfold argValue
  rw [← g.spellDown A f x]
  rfl

theorem spellLater (A : TypeAt E r.i) (i : Value (g.m.par.maps A))
    (f : Value ((g.m.par.outputs A i).arrow g.m.sig)) (x : X) :
    (g.recursive A i f).code x = recValue (g.m.atom x) l (g.m.demand.code x)
      (g.atEnd.code x) (g.atArg.code x) (g.atRec.code x) (A.code x) (i.code x) (f.code x) := by
  let n := generic r l
  let y := g.m.place.fn x
  let inj := (g.descend (g.m.par.outputs A i) f).code x
  let a := A.code x
  let u := i.code x
  let R := f.code x
  have w : (g.recursive A i f).code x =
      spine (n.recCase.code y) (n.recursiveSeed.code (y,a)) (n.gate.code ((y,a),u))
        (g.m.need.code (((x,a),u),R)) (g.atRec.code x) a u R inj := rfl
  rw [w,n.ownRec,n.ownSeed,n.ownGate,g.m.ownNeed]
  unfold inj
  rw [g.spellDown]
  rfl

end Methods

end GeneralIIR.Tight.Builder.Indexed
