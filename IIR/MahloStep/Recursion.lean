module

public import IIR.MahloStep.Closure

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Wide.Raise
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo (next hold line level)
open Annotated.Layered.Hull
open Annotated.Layered.Hull.Actual

section
/-! The two constructors used by the natural recursion. Each equation
    is a judgment over the original open script. -/
variable [Book] {X Y : Type} {E : Base X} {L : Base Y}
variable {O W D S A n t z : Obj X} {s : Success X}

def first (O z : Obj X) (s : Success X) :=
  outer 0 O (plan O z s)
    (part 0 O (domain O z s) (readout O z s) (empty O z) (more O s) true (hold (star 0)))

def step (O z : Obj X) (s : Success X) (n t : Obj X) :=
  let V := domain O z s
  let d := readout O z s
  let Q := fun p : X × Term => operation O s ((p.1,n p.1),p.2)
  outer 0 O (plan O z s) (part 0 O V d (empty O z) (more O s) false
    (send 0 O V d N (funOf N (sig 0 O) (rightSide O s)) n
      (give 0 O V d Q t (hold (star 0)))))

def advance (O z : Obj X) (s : Success X) : Success X :=
  fun x q b => step O z s (hold q) (hold b) x

variable [WithComputation] [Charged 0]
variable (o : Form E O 1) (c : Course E 1 (next O) z s)
include o c

theorem startRep : Represents E O (domain O z s) (readout O z s) (first O z s) z :=
  let d := ready o c
  Actual.grant o (planAt o c)
    (Actual.inject o (emptyAt o c) (moreAt o c) d true (Actual.leaf d c.begin))

theorem stepRep (k : Num E n) (b : TermAt E t (domain O z s)) :
    Represents E O (domain O z s) (readout O z s) (step O z s n t)
      (fun x => s x (n x) (call (domain O z s) O (readout O z s) t x)) := by
  let d := ready o c
  let e := point d b
  let j := nat E
  let m := k.insert j
  let u := Mahlo.along (m.comp o.drop) (o.wk j.drop) o.var
  let Q := fun p : X × Term => operation O s ((p.1,n p.1),p.2)
  have q : Sig o.bind 0 (next O) Q := (operationAt o c).pull u
  let v := c.forward (GeneralIIR.Tight.Section.Arrow.refl E) k e
  let z₀ := Actual.leaf d v
  let a := Actual.respond d o q b z₀
  let r := Actual.sendLam d j (sideAt o c) k a
  exact Actual.grant o (planAt o c) (Actual.inject o (emptyAt o c) (moreAt o c) d false r)

theorem low : Course E 0 (next (domain O z s)) (first O z s) (advance O z s) := by
  refine ⟨?_,(startRep o c).1,?_⟩
  · exact (small o c).wk (nat E).drop
  · intro Y L m n h r k b
    exact (stepRep (o.wk r) (c.pull r) k b).1

end

section
/-! One effective data level gives the large constant-target recursor
    on the original natural numbers. No additional universe is needed. -/
variable [b : Book] {X Y : Type} {E : Base X} {L : Base Y}
variable {O W D S A n t z : Obj X} {s : Success X}

def path (O z : Obj X) (s : Success X) (n : Obj X) :=
  let F := next (domain O z s)
  applied 0 F (runNat 0 F (first O z s) (advance O z s)) n

def answer (O z : Obj X) (s : Success X) (n : Obj X) :=
  call (domain O z s) O (readout O z s) (path O z s n)

def method (O z : Obj X) (s : Success X) :=
  funOf N O (answer (next O) (next z) (s ∘ Prod.fst) Prod.snd)

abbrev ordinary : Syntax := ⟨fun A z s => method (hold A) (hold z) (fun _ => s) ()⟩

section
local instance : Syntax := ordinary
variable [WithComputation] [Charged 0]
variable (o : Form E O 1) (c : Course E 1 (next O) z s)
include o c

theorem resultAt (k : Num E n) : TermAt E (answer O z s n) O :=
  point (ready o c) ((low o c).apply k)

theorem typed : TermAt E (recursion O z s) (line N O) :=
  let a := nat E
  funLam a o (resultAt (o.wk a.drop) (c.pull a.drop) a.var)

theorem opens (k : Num E n) : EqAt E (entry O z s n) (answer O z s n) O :=
  let a := nat E
  beta a (o.wk a.drop) (resultAt (o.wk a.drop) (c.pull a.drop) a.var) k

theorem computeZero : EqAt E (entry O z s (K Counting.zero)) z O := by
  let k := start E
  let f := (ready o c).inspect (Script.sole _ _)
  let r := low o c
  exact (opens o c k).thenEq ((arrowEq (small o c) o f.same (r.apply k) r.beginEq).thenEq
    (startRep o c).2)

theorem computeNext (k : Num E n) :
    EqAt E (entry O z s (succ n)) (fun x => s x (n x) (entry O z s n x)) O := by
  let f := (ready o c).inspect (Script.sole _ _)
  let r := low o c
  let h := increment k
  let e := arrowEq (small o c) o f.same (r.apply h) (r.endEq k)
  let a := (opens o c h).thenEq (e.thenEq (stepRep o c k (r.apply k)).2)
  let p := opens o c k
  let g := c.forward o.drop (k.pull o.drop) o.var
  exact a.thenEq (sameBody o (o.wk o.drop) g (resultAt o c k)
    (use (nat E) o (typed o c) k) p.rev)
end

theorem validated [WithComputation] [Charged 0] : @Rules b ordinary :=
  letI : Syntax := ordinary
  ⟨typed,computeZero,fun o c k => computeNext o c k⟩

end

end Annotated.Layered.Wide.Raise

/-! With level one available for elimination, direct elimination of natural numbers
gives recursion into a fixed type without an output at a higher level. -/
namespace Annotated.Layered.StableTest
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo (line)
variable [b : Book] [Deep 1] [WithComputation]

abbrev spare : Wide.Syntax := ⟨fun A z s =>
  runNat 1 (K A) (K z) (fun _ => s) ()⟩
attribute [local instance] spare
variable {X : Type} {E : Base X} {A z n : Obj X} {s : Success X}
  (c : Course E 1 (A ∘ Prod.fst) z s)
include c

theorem started : TermAt E (Wide.recursion A z s) (line (K Counting.ℕᵢ) A) := by
  let a := nat E
  let h := c.motive
  let d := letType (nat a.bind) (reindex h a.drop) a.var
  exact c.full.conv (piEq a a.same d)

theorem apply (t : Num E n) :
    EqAt E (Wide.entry A z s n)
      (applied 1 (A ∘ Prod.fst) (runNat 1 (A ∘ Prod.fst) z s) n) A := by
  let a := nat E
  let d := letType (nat a.bind) (reindex c.motive a.drop) a.var
  exact applyAlong a.same d.rev (started c).same t.same

theorem start : EqAt E (Wide.entry A z s (K Counting.zero)) z A :=
  (apply c (Arithmetic.start E)).thenEq c.beginEq

theorem step (t : Num E n) : EqAt E (Wide.entry A z s (succ n))
    (fun x => s x (n x) (Wide.entry A z s n x)) A := by
  let a := nat E
  let h := c.motive
  let e := (apply c t).rev
  let u := a.drop.comp h.drop
  let v := a.var.pull h.drop
  let w := specialize (nat h.bind) (reindex h u) (increment v)
  let z₀ := c.forward u v h.var
  let b := togetherBody a h t t t.same e.first e.second e w z₀
  exact ((apply c (increment t)).thenEq (c.endEq t)).thenEq b

omit c in
theorem plenty : @Wide.Rules b spare :=
  ⟨fun _ r => started r,fun _ r => start r,fun _ r t => step r t⟩

end Annotated.Layered.StableTest

/-! The two operations for the initial collection tests and the final
well-foundedness extraction use the same resource bound. -/
namespace Annotated.Layered.Starting
variable [b : Book]

scoped instance recursion : Wide.Syntax :=
  BottomRoom.select Wide.Raise.ordinary StableTest.spare

scoped instance recursionRules [BottomRoom] : Wide.Rules :=
  BottomRoom.certify (@Wide.Rules b)
    (fun _ => Wide.Raise.validated) (fun _ => StableTest.plenty)

scoped instance abort : Vacant.Syntax :=
  BottomRoom.select Vacant.small Vacant.old

scoped instance abortRules [BottomRoom] : Vacant.Rules :=
  BottomRoom.certify (@Vacant.Rules b)
    (fun _ => Vacant.cheaper) (fun _ => Vacant.older)

end Annotated.Layered.Starting

namespace Annotated.Layered.Mahlo

section
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree

section
/-! Each parameter supplied has the original name type and an address in the same
table. -/
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {k : Nat} {ρ : Fin k → Obj X}

def AtType (E : Base X) (U : Obj X) (ρ : Fin k → Obj X) := ∀ j, TermAt E (ρ j) U

def Batches (X : Type) (k : Nat) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → (Fin k → Obj Y) → Prop

def familyUse (O A B : Obj X) (p : Batches X k) : Postcondition X :=
  fun L m W D => ∀ {ρ : Fin k → _}, AtType L (A ∘ m) ρ →
    AtCode L (A ∘ m) W (ObjectTrees.chain W (O ∘ m) (A ∘ m) (B ∘ m) D) ρ → p L m W D ρ

def enterEach (E : Base X) (i : Nat) (O A : Obj X) (p : Batches X k) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} (_r : Arrow L E m) {ρ : Fin k → Obj Y},
    AtType L (A ∘ m) ρ → Code L i (O ∘ m) (fun K n W D => p K (m ∘ n) W D (Bounded.change ρ n))

def extendBatch (p : Batches X (k+1)) : Batches (X × Term) k :=
  fun L m W D ρ => p L (Prod.fst ∘ m) W D (SetLogic.cons (Prod.snd ∘ m) ρ)

theorem enterEach.extend {p : Batches X (k+1)}
    (h : enterEach E i O A p) (b : Form E A (i+1)) :
    enterEach b.bind i (next O) (next A) (extendBatch p) := by
  intro Y L m r ρ y
  let x₀ := b.var.pull r
  have e : AtType L (A ∘ Prod.fst ∘ m) (SetLogic.cons (Prod.snd ∘ m) ρ) := by
    intro j
    cases j using Fin.cases with
    | zero => exact x₀
    | succ a => exact y a
  refine (h (b.drop.comp r) e).deduce ?_
  intro Z K n W D _ _ q
  have g := q (.refl K)
  change p K (Prod.fst ∘ m ∘ n) W D (Bounded.change (SetLogic.cons (Prod.snd ∘ m) ρ) n) at g
  rw [Bounded.consChange] at g
  exact g

end

section
/-! Refer to one registered address at a time. Induction on the arity codes the entire
family of closure operations. -/
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {k : Nat} {ρ : Fin k → Obj X}

theorem Code.multi [Deep i] {p : Batches X k} (u : Port E i O A f g)
    (h : enterEach E i O A p) : Code E i O (familyUse O A f p) := by
  induction k generalizing X with
  | zero =>
      let σ : Fin 0 → Obj X := Fin.elim0
      have e : AtType E A σ := fun z => Fin.elim0 z
      refine (h (.refl E) e).deduce ?_
      intro Y L m W D _ _ t ρ _ _
      have d : Bounded.change σ (m ∘ id) = ρ := by funext z; exact Fin.elim0 z
      have q := t (.refl L)
      change p L m W D (Bounded.change σ (m ∘ id)) at q
      rw [d] at q
      exact q
  | succ k ih =>
      let j := ih (u.pull u.target.drop) (enterEach.extend h u.target)
      refine (Code.prev u j).deduce ?_
      intro Y L m W D _ _ t ρ e a
      let y := e 0
      let z := a 0
      have b : AtType L (A ∘ m) (ρ ∘ Fin.succ) := fun l => e l.succ
      have d : AtCode L (A ∘ m) W (ObjectTrees.chain W (O ∘ m) (A ∘ m) (f ∘ m) D) (ρ ∘ Fin.succ) :=
        fun l => a l.succ
      have q := t (.refl L) y z b d
      change p L m W D (SetLogic.cons (ρ 0) (ρ ∘ Fin.succ)) at q
      have j₀ : SetLogic.cons (ρ 0) (ρ ∘ Fin.succ) = ρ := by
        funext a
        cases a using Fin.cases <;> rfl
      rw [j₀] at q
      exact q

end

end Place.AddressClosure.LocalFields

end

section
open Canopy (Recipes WithTrees)

section
/-! Fix a bounded formula and allow its remaining parameters to be registered in any
later context. -/
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {k : Nat} {ρ : Fin k → Obj X}

def pred2 (i : Nat) (M : Room X) (C : Bounded.Code (k+2)) (ρ : Fin k → Obj X) :=
  Guard.relation i M (Name i (localNames i M)) C ρ Prod.snd

def sky (i : Nat) (M : Room X) := Name i (localNames i M)

omit [WithComputation] in
theorem pred2Typed [Deep i] (z : Site E i M) (C : Bounded.Code (k+2))
    (p : Bounded.Env E i (localNames i M) ρ) :
    TermAt E (pred2 i M C ρ) (line (sky i M) (line (sky i M) (localNames i M))) :=
  let b := names (localWords z).namesTy
  Guard.relationAt z C p b b.var

omit [Book] [WithTrees] [WithComputation] in
theorem pred2Move (i : Nat) (M : Room X) (C : Bounded.Code (k+2)) (ρ : Fin k → Obj X)
    (m : Y → X) :
    pred2 i M C ρ ∘ m = pred2 i (M.to m) C (Bounded.change ρ m) :=
  Guard.relationMove i M (Name i (localNames i M)) C ρ Prod.snd m

def finiteStock (i : Nat) (M : Room X) (O A C : Obj X)
    (P : Bounded.Code (k+2)) : Batches X k :=
  fun L m W D ρ =>
    ScopedPair L i (M.to m) W (chain W (O ∘ m) (sky i M ∘ m) (A ∘ m) D) (chain W (O ∘ m) (sky i M ∘ m) (A ∘ m) D) (chain W (O ∘ m) (localNames i M ∘ m) (C ∘ m) D)
      (sky i (M.to m)) (sky i (M.to m)) (pred2 i (M.to m) P ρ)

theorem stockOf [Deep i] (s : Site E i M) (P : Bounded.Code (k+2))
    (a : Port E i O (sky i M) A u) (b : Port E i O (localNames i M) C v) :
    Code E i O (familyUse O (sky i M) A (finiteStock i M O A C P)) := by
  refine Code.multi a ?_
  intro Y L m r ρ d
  let t := pred2Typed (s.pull r) P (ρ:=ρ) d
  refine (Code.binary (M:=M.to m) (a.pull r) (a.pull r) (b.pull r) t).deduce ?_
  intro Z K n W D _ _ h
  have u₀ : ScopedPair K i ((M.to m).to n) W
      (chain W (O ∘ m ∘ n) (sky i M ∘ m ∘ n) (A ∘ m ∘ n) D) (chain W (O ∘ m ∘ n) (sky i M ∘ m ∘ n) (A ∘ m ∘ n) D) (chain W (O ∘ m ∘ n) (localNames i M ∘ m ∘ n) (C ∘ m ∘ n) D)
      (sky i (M.to m) ∘ n) (sky i (M.to m) ∘ n) (pred2 i (M.to m) P ρ ∘ n) :=
    h (.refl K)
  rw [pred2Move] at u₀
  exact @u₀

end Place.AddressClosure.LocalFields

end

section
/-! Express implication over the current room with all reindexings retained. -/
variable [Book] [Recipes] [WithTrees]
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

def Binds (E : Base X) (N : Room X) (P Q : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (N.to m) v → Has L (P ∘ m) v → Has L (Q ∘ m) v

variable {P₀ Q₀ P₁ : Place.Row X}

omit [Recipes] [WithTrees] in
theorem Binds.pull (c : Binds E N P₀ Q₀) (r : Arrow L E m) :
    Binds L (N.to m) (P₀ ∘ m) (Q₀ ∘ m) := fun h => c (r.comp h)
omit [Recipes] [WithTrees] in
theorem Binds.compose (s : Binds E N P₀ Q₀) (t : Binds E N Q₀ P₁) :
    Binds E N P₀ P₁ := fun r v h => t r v (s r v h)
omit [Recipes] [WithTrees] in
theorem Binds.stay : Binds E N P₀ P₀ := fun _ _ p => p

def bindsAt (N : Room X) (P Q : Place.Row X) : Question X :=
  fun L m => Binds L (N.to m) (P ∘ m) (Q ∘ m)

omit [Recipes] [WithTrees] in
theorem sayBinds (s : Site E i N) (h : Fits E N i P₀) (k : Fits E N i Q₀) :
    Say E i (bindsAt N P₀ Q₀) := by
  let j := s.points
  let l := Say.arrow (Say.embody (h j.drop j.var)) (Say.embody (k j.drop j.var))
  refine (Say.each j l (.refl)).congr ?_
  intro Y L m r
  constructor
  · intro c Z K n v b v₀
    exact c b v₀ (.refl K)
  · intro c Z K n v b v₀ U J u e
    exact c (b.comp e) (v₀.pull e)

def Forwards (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (C f g W : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (W ∘ m) →
    Binds L (N.to m)
      (meaning i (M.to m) (N.to m) (π ∘ m) (call (W ∘ m) (localNames i (M.to m)) (C ∘ m) (call (W ∘ m) (W ∘ m) (f ∘ m) t)))
      (meaning i (M.to m) (N.to m) (π ∘ m) (call (W ∘ m) (localNames i (M.to m)) (C ∘ m) (call (W ∘ m) (W ∘ m) (g ∘ m) t)))

omit [WithTrees] in
theorem Branches.code (u : Branches E i W B A C (localNames i M))
    (j : TermAt E f (line W W)) (z : TermAt E x W) :
    TermAt E (call W (localNames i M) C (call W W f x)) (localNames i M) :=
  use u.base.small u.form u.expr (use u.base.small u.base.small j z)

theorem remap [Deep i] (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    Say E i (fun L m => Binds L (N.to m)
      (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m))
      (meaning i (M.to m) (N.to m) (π ∘ m) (y ∘ m))) := by
  let r := Guard.along s
  let c := sayBinds (P₀:=meaning i M N π x) (Q₀:=meaning i M N π y)
    s.target (fixed r x₀).typed (fixed r y₀).typed
  refine c.congr ?_
  intro Y L m v
  unfold bindsAt
  rw [meaningMove,meaningMove]

theorem sayForwards [Deep i] (s : View E i i M N π)
    (b : Branches E i W B A C (localNames i M))
    (u : TermAt E f (line W W)) (v : TermAt E g (line W W)) :
    Say E i (fun L m => Forwards L i (M.to m) (N.to m) (π ∘ m)
      (C ∘ m) (f ∘ m) (g ∘ m) (W ∘ m)) := by
  let k := b.base.small
  have x : Branches _ i _ _ _ _ (localNames i (M.to Prod.fst)) := b.pull k.drop
  let t := remap (M:=M.to Prod.fst) (s.pull k.drop) (x.code (u.pull k.drop) k.var) (x.code (v.pull k.drop) k.var)
  refine (Say.each k t (.refl)).congr ?_
  intro Y L m r
  exact Iff.rfl

end LocalFields
end AddressClosure
end Place

end

end

section
/-! Compose and compile the two projections used in a transfer of refusals. -/
variable [Book]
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

structure Paths (E : Base X) (i : Nat) (a b c d : Field X) (x y : Obj X)
    (P Q σ τ : Place.Row X) : Prop where
  source : Link E i a b x
  target : Link E i a c y
  old : Projection E i b d σ
  later : Projection E i c d τ
  compare : Parallel E a.room d.room (raw σ (via a b x)) (raw τ (via a c y))
  retain : Binds E d.room (raw τ Q) (raw σ P)

namespace Paths
variable {P₀ Q₀ : Place.Row X}
variable (s : Paths E i a b c d x y P₀ Q₀ σ τ)
include s

theorem pull (r : Arrow L E m) :
    Paths L i (a.to m) (b.to m) (c.to m) (d.to m) (x ∘ m) (y ∘ m)
      (P₀ ∘ m) (Q₀ ∘ m) (σ ∘ m) (τ ∘ m) :=
  ⟨s.source.pull r,s.target.pull r,s.old.pull r,s.later.pull r,
    s.compare.pull r,Binds.pull s.retain r⟩

theorem deeper (t : Projection E i d e H) :
    Paths E i a b c e x y P₀ Q₀ (raw H σ) (raw H τ) :=
  ⟨s.source,s.target,s.old.compose t,s.later.compose t,
    ⟨fun r h => s.compare.forward r (t.view.maps r h),
     fun r h => s.compare.backward r (t.view.maps r h)⟩,
    fun r h => s.retain r (t.view.maps r h)⟩

theorem compiled (l : Travels E b.room P₀) :
    Paths E i a b c d x y P₀ Q₀ (via b d (graph b.room d.room σ)) τ := by
  let k := s.old
  let v := k.asLink.obeys
  let h := eqPass k.src.site v.view.maps k.view.maps
    (expandGraph k.src.site k.dst.site k.view.maps)
  let u := s.source.obeys
  let t := h.aim u.view v.view.maps k.view.maps
  refine ⟨s.source,s.target,v,s.later,?_,?_⟩
  · exact t.follow s.compare u.src.site (u.compose v).view.maps (u.compose k).view.maps
      (s.target.obeys.compose s.later).view.maps
  · intro Y L m w r w₀ z
    exact l r (k.view.maps r w₀) (v.view.maps r w₀) (h.backward r w₀) (s.retain r w₀ z)

theorem routes (u : View E i i M a.room π) :
    Parallel E M d.room (raw σ (raw (via a b x) π)) (raw τ (raw (via a c y) π)) :=
  s.compare.aim u (s.source.obeys.compose s.old).view.maps
    (s.target.obeys.compose s.later).view.maps

omit s in
theorem byRide (r : Ride E i a b c x y H) (t : Projection E i c d τ)
    (l : Binds E c.room Q₀ (raw H P₀)) :
    Paths E i a b c d x y P₀ Q₀ (raw τ H) τ :=
  ⟨r.source,r.target,r.projection.compose t,t,
    ⟨fun v h => r.sync.forward v (t.view.maps v h),
     fun v h => r.sync.backward v (t.view.maps v h)⟩,
    fun v h => l v (t.view.maps v h)⟩

end Paths

end LocalFields
end AddressClosure
end Place

end

section
/-! Form small expansion queries over all the displayed projection terms. -/
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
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

def readAcross (i : Nat) (M : Room X) (π : Place.Row X) (W C f g : Obj X) : Report X :=
  fun L m e t => Forwards L i (M.to m) e.room (raw t (π ∘ m))
      (C ∘ m) (f ∘ m) (g ∘ m) (W ∘ m)

def Expands (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (b : Field (X × Term)) (T W C D f g : Obj X) :=
  everyAge i a b T D W (readAcross i M π W C f g) E id

omit [WithTrees] in
theorem Expands.pull (p : Expands E i M a π b₀ T W C D f g) (r : Arrow L E m) :
    Expands L i (M.to m) (a.to m) (π ∘ m) (b₀.to (changed m)) (T ∘ m) (W ∘ m) (C ∘ m)
      (D ∘ m) (f ∘ m) (g ∘ m) := by
  intro Z K n t u h t₀ l
  exact p (r.comp h) t₀ l

omit [WithTrees] in
theorem Expands.stay : Expands E i M a π b₀ T W C D f f := by
  intro Y L m z g _ _ _ Z K n t _ _
  exact Binds.stay

omit [WithTrees] in
theorem Expands.compose (p : Expands E i M a π b₀ T W C D f g)
    (q : Expands E i M a π b₀ T W C D g v) :
    Expands E i M a π b₀ T W C D f v := by
  intro Y L m z g r z₀ l Z K n t h t₀
  exact Binds.compose (p r z₀ l h t₀) (q r z₀ l h t₀)

theorem Logbook.sayExpansion [Deep i] (c : Logbook E i M a π T b₀ l₀ W B A C D R)
    (u : TermAt E f (line W W)) (v : TermAt E g (line W W)) :
    Say E i (fun L m => Expands L i (M.to m) (a.to m) (π ∘ m) (b₀.to (changed m)) (T ∘ m)
      (W ∘ m) (C ∘ m) (D ∘ m) (f ∘ m) (g ∘ m)) := by
  suffices j : Say E i (everyAge i a b₀ T D W (readAcross i M π W C f g))
      from j.congr (fun _ => .rfl)
  refine smallLinks c.display c.home.toInOrder c.names.base.small c.ages ?_
  intro Y L m x z r _ k
  let d := c.pull r
  exact (sayForwards (d.original.compose k.obeys.view) d.names.toBranches
    (u.pull r) (v.pull r)).congr (fun _ => .rfl)

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo
