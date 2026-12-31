module

public import IIR.Successor.Monotonicity

@[expose] public section

set_option autoImplicit false

section
/-! Both base widths in the table project onto the Booleans with a section. Hence the
same registration procedure applies to both. -/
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
open StableTest.Rise (Current Jobs Passage Local)
open Annotated.Layered.Mahlo.VTree
open SetLogic (F Pure)
variable {A : F k} {L : List (F 0)} {p : Scene}
open Annotated.Layered.Tableau (BaseWidth)
open Width.Rise (core coreAt toBit)

/-- Input from the old-claim extension. Elevation and the site are unchanged. -/
def Offering : Prop :=
  ∀ {X : Type} {E : Base X} {i : Nat} [Deep i] [Charged i] {C : Obj X} {M : Room X},
    BaseWidth E i C → Citation.Offer E i C M

omit [Recipes] [WithTrees] in
theorem baseFor {X : Type} {E : Base X} {i : Nat} [Deep i] {A B x y : Obj X}
    (p : Form E A (i+1)) (q : Form E B (i+1))
    (r : TermAt E x A) (s : TermAt E y B) : BaseWidth E i (core i A B) := by
  let k := coreAt p q
  exact ⟨k,_,_,_,alwaysAt k,(extract k).chain (toBit p q r s)⟩

theorem baseInitial (p : ReflectionStep.Point) :
    BaseWidth p.base p.i (Initial.carrier p.i p.F) :=
  baseFor (names p.view.core.syntaxTy) (Annotated.Layered.Script.one _ (p.i+1)) p.seed.property (sole _ _)

theorem baseNext (p : Point) (d : Ready p) :
    BaseWidth p.base p.i (Next.carrier p.i p.C p.T) := by
  let z := p.view.syntaxAt
  obtain ⟨_,q⟩ := Roster.Equipped.inhabit z.content d.parts
  exact baseFor (treeAt z.content z.syntaxTy) (bin z.content) p.seed.property q

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

section
set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}
open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.StableTest.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Deep i]
variable [Recipes] [WithTrees]
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
open Annotated.Layered.StableTest.Width.SameLevel.Citation (Letters Offer Extension)
open Annotated.Layered.StableTest.Width.SameLevel.NextDomain (Offering)

theorem provide [BottomRoom] (b : BaseWidth E i C) : Offer E i C M := by
  intro A G l
  let U₀ : Alphabet X := ⟨C,A,M,G⟩
  let k : Language E i U₀ := ⟨b,l.source,l.batch⟩
  obtain ⟨H,g⟩ := realize k
  obtain ⟨R,s⟩ := g.evaluate
  obtain ⟨a,a₀,v⟩ := l.yes
  obtain ⟨t,t₀,u⟩ := l.empty
  obtain ⟨I,P,Q,h₀,y⟩ := b.signals
  let d : Connectives X := ⟨a,I,P,Q⟩
  let c : Defined E i U₀ d := ⟨k,a₀,h₀,y⟩
  exact ⟨⟨R.place i U₀,U₀.project i,U₀.Formulas i,d.ops i U₀,R.deck,U₀.spelling i,
    s.view,s.logic c v,k.spelling,s.equations,s.handoff a₀ t₀ v u⟩⟩

theorem offerAll [BottomRoom] : Offering := by
  intro Y L i _ _ C M k
  exact provide k

end Annotated.Layered.Tableau

end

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
open Annotated.Layered.Script.Arithmetic hiding K
variable {B u v t : Obj X} {α β γ : Mahlo.Place.Row X}

section
/-! A Boolean mask for combining two stable readings. Its two selectors
quantify over small Boolean identity types, never over the top universe. -/
def lower (t : Obj X) := fun x => ident 0 bool Write.yes (t x)
def upper (t : Obj X) := fun x => ident 0 bool (t x) Write.no
def latch (A : Obj X) (α : Mahlo.Place.Row X) :=
  gather A (fun q _ => α q)
def switched (i : Nat) (t : Obj X) (α β : Mahlo.Place.Row X) :=
  Mahlo.Place.both (i+1) (latch (lower t) α) (latch (upper t) β)

theorem gated (p : Form E A 0) (g : Fixed E M (i+1) α) :
    Batch E M 0 (i+1) A (fun q _ => α q) :=
  ⟨p,fun r _ => g.pull r⟩

theorem latchSelf (p : Form E A 0) (u₀ : TermAt E u A) (g : Fixed E M (i+1) α)
    (w₀ : Here E M w) : Has E (latch A α) w ↔ Has E α w :=
  ⟨fun r => (gated p g).apply w₀ r u₀,
    fun r => (gated p g).bring w₀ (fun j _ => r.pull j)⟩

theorem latched (s₀ : Site E (i+1) M) (p : Form E A 0) (g : Fixed E M (i+1) α) :
    Fixed E M (i+1) (latch A α) :=
  ((gated p g).valid s₀).levelAt (Nat.max_eq_right (Nat.zero_le _))

variable [Deep i] (s₀ : Site E (i+1) M) (g : Fixed E M (i+1) α) (h : Fixed E M (i+1) β)
include s₀ g h

theorem switching (b₀ : Bit E t) :
    Fixed E M (i+1) (switched i t α β) :=
  s₀.meetAt (latched s₀ (idForm (bit E) (trueBit _) b₀) g)
    (latched s₀ (idForm (bit E) b₀ (falseBit _)) h)

theorem switchEq (e₀ : EqAt E t u (K bool)) (w₀ : Here E M w) :
    Has E (switched i t α β) w ↔ Has E (switched i u α β) w := by
  let d := bit E
  let k := switching (s₀.pull d.drop) (g.pull d.drop) (h.pull d.drop) d.var
  let q := sameFill d (k.typed.use (w₀.pull d.drop)) e₀.first e₀.second e₀
  exact ⟨fun p => p.byEq q,fun p => p.byEq q.rev⟩

variable [BottomRoom]

omit h s₀ in
theorem latchVoid (w₀ : Here E M w) :
    Has E (latch (K Tall.falsehood) α) w := by
  apply (gated (Tall.absurdForm E) g).bring w₀
  intro Y L m x r e
  exact ⟨_,BottomRoom.blastAt ((g.pull r).typed.use (w₀.pull r)) e⟩

theorem chosen (b : Bool) (e₀ : EqAt E t (yesNo b) (K bool)) (w₀ : Here E M w) :
    Has E (switched i t α β) w ↔ Has E (if b then α else β) w := by
  have p := bitYN E b
  refine (switchEq s₀ g h e₀ w₀).trans
    ((paired (latched s₀ (idForm (bit E) (trueBit E) p) g)
      (latched s₀ (idForm (bit E) p (falseBit E)) h) w₀).trans ?_)
  cases b
  · let q := latchSelf (idForm (bit E) (falseBit E) (falseBit E))
      (Script.reflexive (bit E) (falseBit E)) h w₀
    exact ⟨fun u => q.mp u.2,fun u => ⟨latchVoid g w₀,q.mpr u⟩⟩
  · let q := latchSelf (idForm (bit E) (trueBit E) (trueBit E))
      (Script.reflexive (bit E) (trueBit E)) g w₀
    exact ⟨fun u => q.mp u.1,fun u => ⟨q.mpr u,latchVoid h w₀⟩⟩

end

section
/-! Projection equations for the actual pairs coding the finite
alphabet. The right entry may itself be a tuple. -/
def fstAt (i j : Nat) (A B x : Obj X) : Obj X :=
  fun r => (times i j (A r) (B r)).fst (x r)
def sndAt (i j : Nat) (A B x : Obj X) : Obj X :=
  fun r => (times i j (A r) (B r)).snd (x r)
variable [Layered.Fits i] [Layered.Fits j] (p : Form E A i) (q : Form E B j)
include p q
theorem projectA (t : TermAt E x (Duo i j A B)) :
    TermAt E (fstAt i j A B x) A := Script.project p q t

theorem projectB (t : TermAt E x (Duo i j A B)) :
    TermAt E (sndAt i j A B x) B :=
  (proj₂ p (constant p q) t).conv (constBeta p (Script.project p q t) q)

theorem traceA (e : EqAt E x y (Duo i j A B)) :
    EqAt E (fstAt i j A B x) (fstAt i j A B y) A := by
  let d := duo p q
  exact sameBody d (p.wk d.drop) (projectA (p.wk d.drop) (q.wk d.drop) d.var) e.first e.second e

theorem traceB (e : EqAt E x y (Duo i j A B)) :
    EqAt E (sndAt i j A B x) (sndAt i j A B y) B := by
  let d := duo p q
  exact sameBody d (q.wk d.drop) (projectB (p.wk d.drop) (q.wk d.drop) d.var) e.first e.second e

theorem insertedA (x₀ : TermAt E x A) (y₀ : TermAt E y B) :
    EqAt E (fstAt i j A B (Annotated.Layered.StableTest.Width.put i j A B x y)) x A :=
  firstBeta p (constant p q) x₀ (y₀.conv (constBeta p x₀ q).rev)

theorem insertedB (x₀ : TermAt E x A) (y₀ : TermAt E y B) :
    EqAt E (sndAt i j A B (Annotated.Layered.StableTest.Width.put i j A B x y)) y B :=
  (secondBeta p (constant p q) x₀ (y₀.conv (constBeta p x₀ q).rev)).conv (constBeta p x₀ q)

omit p q [Layered.Fits i] [Layered.Fits j] in
theorem atomEq (g : Batch E M i j A G) (e : EqAt E x y A) (w₀ : Here E M w) :
    Has E (Atom G x) w ↔ Has E (Atom G y) w := by
  let a := g.size
  let t := sameFill a (g.inside w₀) e.first e.second e
  exact ⟨fun u => u.byEq t,fun u => u.byEq t.rev⟩

end

section
structure Sheet (E : Base X) (M : Room X) (i : Nat) where
  A : Obj X
  G : Grid X
  batch : Batch E M (i+1) (i+1) A G
  seed : {u : Obj X // TermAt E u A}

variable {P Q R : Sheet E M i}
namespace Sheet
variable (p : Sheet E M i)
abbrev size := p.batch.size
abbrev atCode (x : Obj X) := Atom p.G x
def pull (r : Arrow L E m) : Sheet L (M.to m) i :=
  ⟨p.A ∘ m,p.G ∘ m,p.batch.pull r,⟨_,p.seed.property.pull r⟩⟩

def Prints (α : Mahlo.Place.Row X) : Prop :=
  ∃ x, TermAt E x p.A ∧ Coincide E M (p.atCode x) α
def Contains (q : Sheet E M i) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, (r : Arrow L E m) →
    TermAt L x (q.A ∘ m) → Prints (p.pull r) (Atom (q.G ∘ m) x)

theorem Prints.shift (p₀ : P.Prints α) (r : Arrow L E m) :
    (P.pull r).Prints (α ∘ m) := by
  obtain ⟨x,h,t⟩ := p₀
  exact ⟨_,h.pull r,fun k => t (r.comp k)⟩

theorem Contains.here (a : P.Contains Q) (t : TermAt E x Q.A) :
    P.Prints (Q.atCode x) := a (.refl _) t

theorem Contains.pull (a : P.Contains Q) (r : Arrow L E m) :
    (P.pull r).Contains (Q.pull r) := fun s => a (r.comp s)

theorem Prints.raise (p₀ : P.Prints α) (a : Q.Contains P) : Q.Prints α := by
  obtain ⟨x,h,t⟩ := p₀
  obtain ⟨y,f,g⟩ := Contains.here a h
  exact ⟨y,f,fun r w₀ => (g r w₀).trans (t r w₀)⟩

theorem Contains.through (a : P.Contains Q) (b : Q.Contains R) : P.Contains R := by
  intro Y L m x r h
  exact Prints.raise (b r h) (Contains.pull a r)

theorem self : p.Contains p :=
  fun _ t => ⟨_,t,fun _ _ => Iff.rfl⟩

def sent (i : Nat) (A B x y t : Obj X) :=
  Annotated.Layered.StableTest.Width.put (i+1) (i+1) A (Width.Rise.tail i B) x (Annotated.Layered.StableTest.Width.put (i+1) 0 B (K bool) y t)
def first (i : Nat) (A B x : Obj X) :=
  fstAt (i+1) (i+1) A (Width.Rise.tail i B) x
def rest (i : Nat) (A B x : Obj X) :=
  sndAt (i+1) (i+1) A (Width.Rise.tail i B) x
def second (i : Nat) (A B x : Obj X) :=
  fstAt (i+1) 0 B (K bool) (rest i A B x)
def flag (i : Nat) (A B x : Obj X) :=
  sndAt (i+1) 0 B (K bool) (rest i A B x)
def formula (i : Nat) (A B : Obj X) (G H : Grid X) (x : Obj X) :=
  switched i (flag i A B x) (Atom G (first i A B x)) (Atom H (second i A B x))
def rows (i : Nat) (A B : Obj X) (G H : Grid X) : Grid X :=
  fun q x => formula i A B G H (K x) q

end Sheet

end

namespace Sheet
variable {P Q R : Sheet E M i}

section
/-! The joined alphabet is a product with a Boolean flag. Each code
is total and has a reading, even for an unknown flag. -/
section
variable [Deep i] (p : Form E A (i+1)) (q : Form E B (i+1))
include p q
theorem sentAt (a₀ : TermAt E a A) (b₀ : TermAt E b B) (t₀ : Bit E t) :
    TermAt E (sent i A B a b t) (Width.Rise.core i A B) :=
  putAt p (Width.Rise.tailAt q) a₀ (putAt q (bit E) b₀ t₀)

theorem coordinates (t₀ : TermAt E t (Width.Rise.core i A B)) :
    Bit E (flag i A B t) ∧ TermAt E (first i A B t) A ∧ TermAt E (second i A B t) B := by
  let r := Width.Rise.tailAt q
  let u := projectB p r t₀
  exact ⟨projectB q (bit E) u,projectA p r t₀,projectA q (bit E) u⟩

theorem restored (a₀ : TermAt E a A) (b₀ : TermAt E b B) (t₀ : Bit E t) :
    EqAt E (flag i A B (sent i A B a b t)) t (K bool) ∧
    EqAt E (first i A B (sent i A B a b t)) a A ∧ EqAt E (second i A B (sent i A B a b t)) b B := by
  let u := putAt q (bit E) b₀ t₀
  let r := Width.Rise.tailAt q
  let e := insertedB p r a₀ u
  exact ⟨(traceB q (bit E) e).thenEq (insertedB q (bit E) b₀ t₀),
    insertedA p r a₀ u,(traceA q (bit E) e).thenEq (insertedA q (bit E) b₀ t₀)⟩
end

variable [Deep i] (s₀ : Site E (i+1) M) (p q : Sheet E M i)
include s₀

def union : Sheet E M i where
  A := Width.Rise.core i p.A q.A
  G := rows i p.A q.A p.G q.G
  batch := by
    refine ⟨Width.Rise.coreAt p.size q.size,?_⟩
    intro Y L m x r x₀
    obtain ⟨t,a,b⟩ := coordinates (p.size.wk r) (q.size.wk r) x₀
    exact switching (s₀.pull r) (p.batch.item r a) (q.batch.item r b) t
  seed := ⟨_,sentAt p.size q.size p.seed.property q.seed.property (trueBit E)⟩

variable [BottomRoom]
theorem reads (a₀ : TermAt E a p.A) (b₀ : TermAt E b q.A)
    (k : Bool) (w₀ : Here E M w) :
    Has E (formula i p.A q.A p.G q.G (sent i p.A q.A a b (yesNo k))) w ↔
      Has E (if k then p.atCode a else q.atCode b) w := by
  obtain ⟨t,l,r⟩ := restored p.size q.size a₀ b₀ (bitYN E k)
  refine (chosen s₀ (p.batch.part l.first) (q.batch.part r.first) k t w₀).trans ?_
  cases k
  · exact atomEq q.batch r w₀
  · exact atomEq p.batch l w₀

theorem unionLeft : (union s₀ p q).Contains p := by
  intro Y L m x r x₀
  let y := q.seed.property.pull r
  refine ⟨_,sentAt (p.size.wk r) (q.size.wk r) x₀ y (trueBit _),?_⟩
  intro Z J n w e w₀
  exact reads (s₀.pull (r.comp e)) (p.pull (r.comp e)) (q.pull (r.comp e))
    (x₀.pull e) (y.pull e) true w₀

theorem unionRight : (union s₀ p q).Contains q := by
  intro Y L m y r y₀
  let x := p.seed.property.pull r
  refine ⟨_,sentAt (p.size.wk r) (q.size.wk r) x y₀ (falseBit _),?_⟩
  intro Z J n w e w₀
  exact reads (s₀.pull (r.comp e)) (p.pull (r.comp e)) (q.pull (r.comp e))
    (x.pull e) (y₀.pull e) false w₀

end

section
/-! Finish a finite alphabet by adjoining a true and a stopped
letter. This step makes no assertion of completeness for all formulas. -/
variable [Deep i]

def card (d : Fixed E M (i+1) α) : Sheet E M i where
  A := K (unit (i+1))
  G := fun x _ => α x
  batch := ⟨Script.one E (i+1),fun r _ => d.pull r⟩
  seed := ⟨_,sole E (i+1)⟩

theorem cardPrints (d : Fixed E M (i+1) α) : (card d).Prints α :=
  ⟨_,sole E (i+1),fun _ _ => Iff.rfl⟩

variable (s₀ : Site E (i+1) M) (p : Sheet E M i)
def ready := union s₀ (union s₀ p (card s₀.stopped)) (card (s₀.stopped.flip s₀))

variable [BottomRoom]
theorem readyIncludes : (ready s₀ p).Contains p :=
  Contains.through (unionLeft s₀ _ _) (unionLeft s₀ _ _)

theorem letters : Letters E M i (ready s₀ p).A (ready s₀ p).G := by
  refine ⟨s₀,(ready s₀ p).batch,?_,?_⟩
  · have t : (ready s₀ p).Prints (Mahlo.Place.no M M.stop) :=
      Prints.raise (cardPrints (s₀.stopped.flip s₀)) (unionRight s₀ _ _)
    obtain ⟨a,a₀,k⟩ := t
    refine ⟨a,a₀,?_⟩
    intro Y L m v r u
    exact (k r u).mpr ((s₀.pull r).dismiss (s₀.stops.pull r) u (fun _ _ _ h => h))
  · exact Prints.raise (cardPrints s₀.stopped)
      (Contains.through (unionLeft s₀ _ _) (unionRight s₀ _ _))

end

end Sheet

section
variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}

section
/-! A citation is a single old letter with the prescribed reading
in both rooms. No choice of a later point enters its code. -/
theorem coincideHere (r : Coincide E M α β) (z : Here E M w) :
    Has E α w ↔ Has E β w := r (.refl E) z

theorem coincidePull (p : Coincide E M α β) (r : Arrow L E m) :
    Coincide L (M.to m) (α ∘ m) (β ∘ m) :=
  fun a => p (r.comp a)

theorem coincideNeg (s : Site E i M) (b : Fixed E M i α) (c : Fixed E M i β)
    (p : Coincide E M α β) : Coincide E M (no M α) (no M β) := by
  intro Y L m t r u
  constructor
  · intro g
    refine (s.pull r).dismiss (c.typed.pull r) u ?_
    intro Z J n v k v₀ e h
    let d := r.comp k
    exact (s.pull d).refute (b.typed.pull d) (u.pull k) (g.pull k) v₀ e ((p d v₀).mpr h)
  · intro g
    refine (s.pull r).dismiss (b.typed.pull r) u ?_
    intro Z J n v k v₀ e h
    let d := r.comp k
    exact (s.pull d).refute (c.typed.pull d) (u.pull k) (g.pull k) v₀ e ((p d v₀).mp h)

theorem coincideBoth [Layered.Fits i] (p : Fixed E M i α) (q : Fixed E M i β)
    (p' : Fixed E M i α') (q' : Fixed E M i β')
    (a : Coincide E M α α') (b : Coincide E M β β') :
    Coincide E M (Mahlo.Place.both i α β) (Mahlo.Place.both i α' β') := by
  intro Y L m v r u
  exact (paired (p.pull r) (q.pull r) u).trans
    ((and_congr (a r u) (b r u)).trans (paired (p'.pull r) (q'.pull r) u).symm)

variable [Deep i]

structure Transfer (E : Base X) (i : Nat) [Deep i] (C : Obj X) (M N : Room X)
    (p : Sheet E M i) (H : Grid X) : Prop where
  src : Site E (i+1) M
  tgt : Site E (i+1) N
  new : Batch E N (i+1) (i+1) p.A H
  rules : Equations E i C M N p.A p.G H

variable {p : Sheet E M i}

theorem Transfer.pull (b : Transfer E i C M N p H) (r : Arrow L E m) :
    Transfer L i (C ∘ m) (M.to m) (N.to m) (p.pull r) (H ∘ m) :=
  ⟨b.src.pull r,b.tgt.pull r,b.new.pull r,⟨fun e => b.rules.truth (r.comp e),
    fun e => b.rules.deny (r.comp e), fun e => b.rules.meet (r.comp e),
    fun e => b.rules.every (r.comp e)⟩⟩

def Dual (p : Sheet E M i) (N : Room X) (H : Grid X) (α β : Mahlo.Place.Row X) : Prop :=
  ∃ a, TermAt E a p.A ∧ Coincide E M (p.atCode a) α ∧ Coincide E N (Atom H a) β

omit [Deep i] in
theorem Dual.pull (d : Dual p N H α β) (r : Arrow L E m) :
    Dual (p.pull r) (N.to m) (H ∘ m) (α ∘ m) (β ∘ m) := by
  obtain ⟨x,h,k,v⟩ := d
  exact ⟨_,h.pull r,coincidePull k r,coincidePull v r⟩

omit [Deep i] in
theorem Dual.atInput (d : Dual p N H α β) {v : Obj X}
    (u : Here E M w) (t : Here E N v)
    (f : ∀ {a}, TermAt E a p.A → Has E (p.atCode a) w → Has E (Atom H a) v)
    (s : Has E α w) : Has E β v := by
  obtain ⟨a,h,k,g⟩ := d
  exact (coincideHere g t).mp (f h ((coincideHere k u).mpr s))

end

section
/-! Identify readings by a duplicated conjunction. Quoted letters
are not required to have unique codes or to satisfy a test of equality. -/
variable [Deep i] {p : Sheet E M i}
namespace Transfer
variable (t₀ : Transfer E i C M N p H)
include t₀

theorem same (a₀ : TermAt E a p.A) (b₀ : TermAt E b p.A)
    (g : Coincide E M (p.atCode a) (p.atCode b)) :
    Coincide E N (Atom H a) (Atom H b) := by
  have h : Coincide E M (p.atCode a)
      (Mahlo.Place.both (i+1) (p.atCode b) (p.atCode b)) := by
    intro Y L m w r u
    let h := p.batch.item r (b₀.pull r)
    exact (g r u).trans ((show _ ↔ _ ∧ _ from ⟨fun x => ⟨x,x⟩,And.left⟩).trans (paired h h u).symm)
  intro Y L m w r u
  have s := t₀.rules.meet (.refl _) a₀ b₀ b₀ h r u
  let k := t₀.new.item r (b₀.pull r)
  exact s.trans ((paired k k u).trans ⟨And.left,fun x => ⟨x,x⟩⟩)

theorem recover (d : Dual p N H α β) (a₀ : TermAt E a p.A)
    (g : Coincide E M (p.atCode a) α) :
    Coincide E N (Atom H a) β := by
  obtain ⟨b,b₀,k,f⟩ := d
  have h : Coincide E N (Atom H a) (Atom H b) := t₀.same a₀ b₀ (by intro Y L m w r u; exact (g r u).trans (k r u).symm)
  intro Y L m w r u
  exact (h r u).trans (f r u)

theorem denial (d : Dual p N H α β) (a₀ : Fixed E M (i+1) α)
    (b₀ : Fixed E N (i+1) β) (v : p.Prints (no M α)) :
    Dual p N H (no M α) (no N β) := by
  obtain ⟨x,d₀,g,k⟩ := d
  obtain ⟨y,e,t⟩ := v
  refine ⟨y,e,t,?_⟩
  have l : Coincide E M (no M (p.atCode x)) (no M α) := coincideNeg t₀.src (p.batch.part d₀) a₀ g
  have h : Coincide E N (Atom H y) (no N (Atom H x)) := t₀.rules.deny (.refl _) e d₀ (by intro Y L m w r u; exact (t r u).trans (l r u).symm)
  have j : Coincide E N (no N (Atom H x)) (no N β) := coincideNeg t₀.tgt (t₀.new.part d₀) b₀ k
  intro Y L m w r u
  exact (h r u).trans (j r u)

theorem join (d : Dual p N H α α') (f : Dual p N H β β') (a₀ : Fixed E M (i+1) α)
    (b₀ : Fixed E M (i+1) β) (a₁ : Fixed E N (i+1) α')
    (b₁ : Fixed E N (i+1) β') (v : p.Prints (Mahlo.Place.both (i+1) α β)) :
    Dual p N H (Mahlo.Place.both (i+1) α β) (Mahlo.Place.both (i+1) α' β') := by
  obtain ⟨x,d₀,g,k⟩ := d
  obtain ⟨y,e₀,a,b⟩ := f
  obtain ⟨z,e,t⟩ := v
  refine ⟨z,e,t,?_⟩
  have l : Coincide E M (Mahlo.Place.both (i+1) (p.atCode x) (p.atCode y)) (Mahlo.Place.both (i+1) α β) := coincideBoth (p.batch.part d₀) (p.batch.part e₀) a₀ b₀ g a
  have h : Coincide E N (Atom H z) (Mahlo.Place.both (i+1) (Atom H x) (Atom H y)) := t₀.rules.meet (.refl _) e d₀ e₀ (by
    intro Y L m w r u
    exact (t r u).trans (l r u).symm)
  have j : Coincide E N (Mahlo.Place.both (i+1) (Atom H x) (Atom H y)) (Mahlo.Place.both (i+1) α' β') := coincideBoth (t₀.new.part d₀) (t₀.new.part e₀) a₁ b₁ k b
  intro Y L m w r u
  exact (h r u).trans (j r u)

end Transfer

end

section
/-! A code chosen with one free argument gives a real function by
abstraction. At each later argument use the beta equation in both rooms. -/
theorem gatherEq (p : Batch E M j i I P) (q : Batch E M j i I Q)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x}, Arrow L E m → TermAt L x (I ∘ m) →
      Coincide L (M.to m) (Atom (P ∘ m) x) (Atom (Q ∘ m) x)) :
    Coincide E M (gather I P) (gather I Q) := by
  intro Y L m w r w₀
  constructor
  · intro z
    apply (q.pull r).bring w₀
    intro Z J n x d x₀
    exact (coincideHere (h (r.comp d) x₀) (w₀.pull d)).mp
      ((p.pull (r.comp d)).apply (w₀.pull d) (z.pull d) x₀)
  · intro z
    apply (p.pull r).bring w₀
    intro Z J n x d x₀
    exact (coincideHere (h (r.comp d) x₀) (w₀.pull d)).mpr
      ((q.pull (r.comp d)).apply (w₀.pull d) (z.pull d) x₀)

variable {b₁ : Family X}
theorem onArguments (t : Batch E M i i A G) (d : Form E I j)
    (a : TermAt E f (line I A)) : Batch E M j i I (hi G I A f) :=
  ⟨d,fun r x₀ => t.item r (use (d.wk r) (t.size.wk r) (a.pull r) x₀)⟩

theorem written (t : Batch E M i i A G) (d : Form E I j)
    (a : TermAt d.bind b₁ (A ∘ Prod.fst))
    {x : Obj Y} (r : Arrow L E m) (x₀ : TermAt L x (I ∘ m)) :
    Coincide L (M.to m) (Atom (hi G I A (funOf I A b₁) ∘ m) x)
      (Atom (G ∘ m) (fun q => b₁ (m q,x q))) := by
  let k := d.wk r
  let e := Script.beta k ((t.size.wk r).wk k.drop) (a.pull (r.pair d)) x₀
  intro Z J n v l u
  exact atomEq (t.pull (r.comp l)) (e.pull l) u

theorem prepared (t : Batch E M i i A G) (q : Batch E M j i I Q)
    (a : TermAt q.size.bind b₁ (A ∘ Prod.fst))
    (h : Coincide q.size.bind (M.to Prod.fst) (Atom (G ∘ Prod.fst) b₁)
      (Atom (Q ∘ Prod.fst) Prod.snd)) :
    Coincide E M (gather I (hi G I A (funOf I A b₁))) (gather I Q) := by
  refine gatherEq (onArguments t q.size (funLam q.size t.size a)) q ?_
  intro Y L m x r x₀ Z J n w b u
  exact (written t q.size a r x₀ b u).trans (h ((insertOver r q.size x₀).comp b) u)

variable [Deep i] {p : Sheet E M i}
theorem Transfer.allAt (t : Transfer E i C M N p H) (h : Batch E M j (i+1) I P)
    (g : Batch E N j (i+1) I Q) (e : Spans E i C I j) (l : j ≤ i+1)
    (b : Dual (p.pull h.size.drop) (N.to Prod.fst) (H ∘ Prod.fst)
      (Atom (P ∘ Prod.fst) Prod.snd) (Atom (Q ∘ Prod.fst) Prod.snd))
    (a : p.Prints (gather I P)) : Dual p N H (gather I P) (gather I Q) := by
  obtain ⟨x,x₀,p₀,q₀⟩ := b
  obtain ⟨y,y₀,d⟩ := a
  refine ⟨y,y₀,d,?_⟩
  intro Y L m w r w₀
  refine Iff.trans ?_ (prepared t.new g x₀ q₀ r w₀)
  refine t.rules.every (.refl E) y₀ h.size (funLam h.size p.size x₀) e l ?_ r w₀
  intro Z J n v u v₀
  exact (d u v₀).trans (prepared p.batch h x₀ p₀ u v₀).symm

end

end

end Annotated.Layered.StableTest.Width.SameLevel.Citation
