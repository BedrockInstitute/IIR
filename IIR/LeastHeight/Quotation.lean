module

public import IIR.LeastHeight.Substitution

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! The request to the proof-search construction. Equations are
conditional on their full open interpretation in the old room. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {i j : Nat} {A C T a b c e f I x y z w : Obj X}
variable {M N : Room X} {G D : Grid X} {s : Ops X}

abbrev Everywhere (E : Base X) (M : Room X) (α : Mahlo.Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (M.to m) w → Has L (α ∘ m) w
abbrev Coincide (E : Base X) (M : Room X) (α β : Mahlo.Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (M.to m) w → (Has L (α ∘ m) w ↔ Has L (β ∘ m) w)

abbrev Atom (G : Grid X) (a : Obj X) := Mahlo.Place.right G a

structure Letters (E : Base X) (M : Room X) (i : Nat) (A : Obj X) (G : Grid X) : Prop where
  source : Site E i M
  batch : Batch E M i i A G
  yes : ∃ a, TermAt E a A ∧ Everywhere E M (Atom G a)
  empty : ∃ a, TermAt E a A ∧ Coincide E M (Atom G a) M.stop

structure Equations (E : Base X) (i : Nat) [Low i] (C : Obj X)
    (M N : Room X) (A : Obj X) (G H : Grid X) : Prop where
  truth : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → Everywhere L (M.to m) (Atom (G ∘ m) a) →
    Everywhere L (N.to m) (Atom (H ∘ m) a)
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → TermAt L b (A ∘ m) →
    Coincide L (M.to m) (Atom (G ∘ m) a) (no (M.to m) (Atom (G ∘ m) b)) →
    Coincide L (N.to m) (Atom (H ∘ m) a) (no (N.to m) (Atom (H ∘ m) b))
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b c : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → TermAt L b (A ∘ m) → TermAt L c (A ∘ m) →
    Coincide L (M.to m) (Atom (G ∘ m) a)
      (Mahlo.Place.both i (Atom (G ∘ m) b) (Atom (G ∘ m) c)) →
    Coincide L (N.to m) (Atom (H ∘ m) a)
      (Mahlo.Place.both i (Atom (H ∘ m) b) (Atom (H ∘ m) c))
  every : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a I f : Obj Y} {j : Nat},
    Arrow L E m → TermAt L a (A ∘ m) → Form L I j → TermAt L f (line I (A ∘ m)) →
    Spans L i (C ∘ m) I j → j ≤ i →
    Coincide L (M.to m) (Atom (G ∘ m) a) (gather I (hi (G ∘ m) I (A ∘ m) f)) →
    Coincide L (N.to m) (Atom (H ∘ m) a) (gather I (hi (H ∘ m) I (A ∘ m) f))

structure Handoff (E : Base X) (M N : Room X) (A : Obj X) (G H : Grid X) : Prop where
  start : ∀ {w}, Here E M w → ∃ v, Here E N v ∧ (Halt E N v → Halt E M w) ∧
    ∀ {a}, TermAt E a A → Has E (Atom G a) w → Has E (Atom H a) v

structure Extension (E : Base X) (i : Nat) [Low i] (C : Obj X)
    (M : Room X) (A : Obj X) (G : Grid X) where
  room : Room X
  π : Mahlo.Place.Row X
  T : Obj X
  ops : Ops X
  deck : Grid X
  index : Obj X
  view : View E i i M room π
  logic : Logic E i C T ops room deck
  typed : TermAt E index (line A T)
  laws : Equations E i C M room A G (hi deck A T index)
  entry : Handoff E M room A G (hi deck A T index)

abbrev Offer (E : Base X) (i : Nat) [Low i] (C : Obj X) (M : Room X) :=
  ∀ {A : Obj X} {G : Grid X}, Letters E M i A G → Nonempty (Extension E i C M A G)

end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! A Boolean mask for combining two stable readings. Its two selectors
quantify over small Boolean identity types, never over the top universe. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

def lower (t : Obj X) := fun x => ident 0 bool Write.yes (t x)
def upper (t : Obj X) := fun x => ident 0 bool (t x) Write.no
def latch (A : Obj X) (α : Mahlo.Place.Row X) :=
  gather A (fun q _ => α q)
def switched (i : Nat) (t : Obj X) (α β : Mahlo.Place.Row X) :=
  Mahlo.Place.both i (latch (lower t) α) (latch (upper t) β)

theorem gated (p : Form E A 0) (g : Fixed E M i α) :
    Batch E M 0 i A (fun q _ => α q) :=
  ⟨p,fun r _ => g.pull r⟩

theorem latchSelf (p : Form E A 0) (u₀ : TermAt E u A) (g : Fixed E M i α)
    (w₀ : Here E M w) : Has E (latch A α) w ↔ Has E α w :=
  ⟨fun r => (gated p g).apply w₀ r u₀,
    fun r => (gated p g).bring w₀ (fun j _ => r.pull j)⟩

theorem latched (s₀ : Site E i M) (p : Form E A 0) (g : Fixed E M i α) :
    Fixed E M i (latch A α) :=
  ((gated p g).valid s₀).levelAt (Nat.max_eq_right (Nat.zero_le _))

variable [Low i] (s₀ : Site E i M) (g : Fixed E M i α) (h : Fixed E M i β)
include s₀ g h

theorem switching (b₀ : Bit E t) :
    Fixed E M i (switched i t α β) :=
  s₀.meetAt (latched s₀ (idForm (bit E) (trueBit _) b₀) g)
    (latched s₀ (idForm (bit E) b₀ (falseBit _)) h)

theorem switchEq (e₀ : EqAt E t u (K bool)) (w₀ : Here E M w) :
    Has E (switched i t α β) w ↔ Has E (switched i u α β) w := by
  let d := bit E
  let k := switching (s₀.pull d.drop) (g.pull d.drop) (h.pull d.drop) d.var
  let q := sameFill d (k.typed.use (w₀.pull d.drop)) e₀.first e₀.second e₀
  exact ⟨fun p => p.byEq q,fun p => p.byEq q.rev⟩

omit h s₀ in
theorem latchVoid (w₀ : Here E M w) :
    Has E (latch (K Tall.falsehood) α) w := by
  apply (gated (Tall.absurdForm E) g).bring w₀
  intro Y L m x r e
  exact ⟨_,Ground.voidAt ((g.pull r).typed.use (w₀.pull r)) e⟩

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

end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! Projection equations for the actual pairs coding the finite
alphabet. The right entry may itself be a tuple. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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
    EqAt E (fstAt i j A B (put i j A B x y)) x A :=
  firstBeta p (constant p q) x₀ (y₀.conv (constBeta p x₀ q).rev)

theorem insertedB (x₀ : TermAt E x A) (y₀ : TermAt E y B) :
    EqAt E (sndAt i j A B (put i j A B x y)) y B :=
  (secondBeta p (constant p q) x₀ (y₀.conv (constBeta p x₀ q).rev)).conv (constBeta p x₀ q)

omit p q [Layered.Fits i] [Layered.Fits j] in
theorem atomEq (g : Batch E M i j A G) (e : EqAt E x y A) (w₀ : Here E M w) :
    Has E (Atom G x) w ↔ Has E (Atom G y) w := by
  let a := g.size
  let t := sameFill a (g.inside w₀) e.first e.second e
  exact ⟨fun u => u.byEq t,fun u => u.byEq t.rev⟩

end Annotated.Layered.Ground.Width.SameLevel.Citation

namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

structure Sheet (E : Base X) (M : Room X) (i : Nat) where
  A : Obj X
  G : Grid X
  batch : Batch E M i i A G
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
  put i i A (Width.Rise.tail i B) x (put i 0 B (K bool) y t)
def first (i : Nat) (A B x : Obj X) :=
  fstAt i i A (Width.Rise.tail i B) x
def rest (i : Nat) (A B x : Obj X) :=
  sndAt i i A (Width.Rise.tail i B) x
def second (i : Nat) (A B x : Obj X) :=
  fstAt i 0 B (K bool) (rest i A B x)
def flag (i : Nat) (A B x : Obj X) :=
  sndAt i 0 B (K bool) (rest i A B x)
def formula (i : Nat) (A B : Obj X) (G H : Grid X) (x : Obj X) :=
  switched i (flag i A B x) (Atom G (first i A B x)) (Atom H (second i A B x))
def rows (i : Nat) (A B : Obj X) (G H : Grid X) : Grid X :=
  fun q x => formula i A B G H (K x) q

end Sheet
end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! The joined alphabet is a product with a Boolean flag. Each code
is total and has a reading, even for an unknown flag. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

namespace Sheet
variable {P Q R : Sheet E M i}

section
variable [Low i] (p : Form E A i) (q : Form E B i)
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

variable [Low i] (s₀ : Site E i M) (p q : Sheet E M i)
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

end Sheet
end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! Finish a finite alphabet by adjoining a true and a stopped
letter. This step makes no assertion of completeness for all formulas. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

namespace Sheet
variable {P Q R : Sheet E M i}

variable [Low i]
def card (d : Fixed E M i α) : Sheet E M i where
  A := K (unit i)
  G := fun x _ => α x
  batch := ⟨Script.one E i,fun r _ => d.pull r⟩
  seed := ⟨_,sole E i⟩

theorem cardPrints (d : Fixed E M i α) : (card d).Prints α :=
  ⟨_,sole E i,fun _ _ => Iff.rfl⟩

variable (s₀ : Site E i M) (p : Sheet E M i)
def ready := union s₀ (union s₀ p (card s₀.stopped)) (card (s₀.stopped.flip s₀))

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

end Sheet
end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! A citation is a single old letter with the prescribed reading
in both rooms. No choice of a later point enters its code. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}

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

variable [Low i]

structure Transfer (E : Base X) (i : Nat) [Low i] (C : Obj X) (M N : Room X)
    (p : Sheet E M i) (H : Grid X) : Prop where
  src : Site E i M
  tgt : Site E i N
  new : Batch E N i i p.A H
  rules : Equations E i C M N p.A p.G H

variable {p : Sheet E M i}

theorem Transfer.pull (b : Transfer E i C M N p H) (r : Arrow L E m) :
    Transfer L i (C ∘ m) (M.to m) (N.to m) (p.pull r) (H ∘ m) :=
  ⟨b.src.pull r,b.tgt.pull r,b.new.pull r,⟨fun e => b.rules.truth (r.comp e),
    fun e => b.rules.deny (r.comp e), fun e => b.rules.meet (r.comp e),
    fun e => b.rules.every (r.comp e)⟩⟩

def Dual (p : Sheet E M i) (N : Room X) (H : Grid X) (α β : Mahlo.Place.Row X) : Prop :=
  ∃ a, TermAt E a p.A ∧ Coincide E M (p.atCode a) α ∧ Coincide E N (Atom H a) β

omit [Low i] in
theorem Dual.pull (d : Dual p N H α β) (r : Arrow L E m) :
    Dual (p.pull r) (N.to m) (H ∘ m) (α ∘ m) (β ∘ m) := by
  obtain ⟨x,h,k,v⟩ := d
  exact ⟨_,h.pull r,coincidePull k r,coincidePull v r⟩

omit [Low i] in
theorem Dual.atInput (d : Dual p N H α β) {v : Obj X}
    (u : Here E M w) (t : Here E N v)
    (f : ∀ {a}, TermAt E a p.A → Has E (p.atCode a) w → Has E (Atom H a) v)
    (s : Has E α w) : Has E β v := by
  obtain ⟨a,h,k,g⟩ := d
  exact (coincideHere g t).mp (f h ((coincideHere k u).mpr s))

end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! One round of Boolean formation on a total alphabet. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

namespace Sheet
variable {P Q R : Sheet E M i}

variable [Low i] (s₀ : Site E i M)

def deniedRows (M : Room X) (G : Grid X) : Grid X :=
  fun r x => no M (Atom G (K x)) r

def negative (p : Sheet E M i) : Sheet E M i where
  A := p.A
  G := deniedRows M p.G
  batch := ⟨p.size,fun r a => (p.batch.item r a).flip (s₀.pull r)⟩
  seed := p.seed

def bothRows (i : Nat) (A : Obj X) (G : Grid X) : Grid X :=
  fun r x => Mahlo.Place.both i
    (Atom G (fstAt i i A A (K x)))
    (Atom G (sndAt i i A A (K x))) r

def binary (p : Sheet E M i) : Sheet E M i where
  A := Duo i i p.A p.A
  G := bothRows i p.A p.G
  batch := by
    refine ⟨(duo p.size p.size).level (Nat.max_self _),?_⟩
    intro Y L m y r z
    let u := p.size.wk r
    exact (s₀.pull r).meetAt (p.batch.item r (projectA u u z)) (p.batch.item r (projectB u u z))
  seed := ⟨_,putAt p.size p.size p.seed.property p.seed.property⟩

omit [Low i] in
theorem printsNeg (a₀ : Fixed E M i α) (h : P.Prints α) :
    (negative s₀ P).Prints (no M α) := by
  obtain ⟨x,x₀,k⟩ := h
  exact ⟨x,x₀,coincideNeg s₀ (P.batch.part x₀) a₀ k⟩

theorem printsBoth (a₀ : Fixed E M i α) (b₀ : Fixed E M i β)
    (h : P.Prints α) (g : P.Prints β) :
    (binary s₀ P).Prints (Mahlo.Place.both i α β) := by
  obtain ⟨x,x₀,k⟩ := h
  obtain ⟨y,y₀,l⟩ := g
  let e := insertedA P.size P.size x₀ y₀
  let f := insertedB P.size P.size x₀ y₀
  refine ⟨_,putAt P.size P.size x₀ y₀,
    coincideBoth (P.batch.part e.first) (P.batch.part f.first) a₀ b₀ ?_ ?_⟩
  · intro Y L m w r t
    exact (atomEq (P.batch.pull r) (e.pull r) t).trans (k r t)
  · intro Y L m w r t
    exact (atomEq (P.batch.pull r) (f.pull r) t).trans (l r t)
end Sheet
end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! The positive and negative clauses of the existing pure grammar
are evaluated through three connectives and the original atoms. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {i j : Nat} {A C T a b c e f I x y z w : Obj X}
variable {M N : Room X} {G D : Grid X} {s : Ops X}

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
      (times i i (leaf i A z r stop R p σ w) (leaf i A z r stop R q σ w)).ty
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
end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! A code chosen with one free argument gives a real function by
abstraction. At each later argument use the beta equation in both rooms. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}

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

variable [Low i] {p : Sheet E M i}
theorem Transfer.allAt (t : Transfer E i C M N p H) (h : Batch E M j i I P)
    (g : Batch E N j i I Q) (e : Spans E i C I j) (l : j ≤ i)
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

end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! One further sort of universal letter is enough at the top:
its domain is the type of names, fixed before the room changes. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

namespace Sheet
variable {P Q R : Sheet E M i}

variable [Low i] (s₀ : Site E i M)

def wideRows (I A : Obj X) (G : Grid X) : Grid X := fun q f =>
  gather I (hi G I A (K f)) q

def large (d : Form E A i) (p : Sheet E M i) : Sheet E M i where
  A := line A p.A
  G := wideRows A p.A p.G
  batch := by
    refine ⟨(funSpace d p.size).level (Nat.max_self _),?_⟩
    intro Y L m f r f₀
    exact ((onArguments (p.batch.pull r) (d.wk r) f₀).valid (s₀.pull r)).levelAt (Nat.max_self _)
  seed := ⟨_,funLam d p.size (p.seed.property.pull d.drop)⟩

omit [Low i] in
theorem printsLarge (v : Batch E M i i A G)
    (h : (P.pull v.size.drop).Prints (Atom (G ∘ Prod.fst) Prod.snd)) :
    (large s₀ v.size P).Prints (gather A G) := by
  obtain ⟨a,a₀,g⟩ := h
  exact ⟨_,funLam v.size P.size a₀,prepared P.batch v a₀ g⟩

structure NextRound (s₀ : Site E i M) (d : Form E A i) (p q : Sheet E M i) : Prop where
  keep : q.Contains p
  neg : q.Contains (negative s₀ p)
  pairs : q.Contains (binary s₀ p)
  high : q.Contains (large s₀ d p)

variable {s₁ : Site E i M} {d : Form E A i}
theorem NextRound.pull (v : NextRound s₁ d P Q) (r : Arrow L E m) :
    NextRound (s₁.pull r) (d.wk r) (P.pull r) (Q.pull r) :=
  ⟨Contains.pull v.keep r,Contains.pull v.neg r,Contains.pull v.pairs r,Contains.pull v.high r⟩

def extend (d : Form E A i) (p : Sheet E M i) :
    { q // NextRound s₀ d p q } := by
  let q := large s₀ d p
  let r := union s₀ (binary s₀ p) q
  let t := union s₀ (negative s₀ p) r
  refine ⟨union s₀ p t,unionLeft s₀ p t,?_,?_,?_⟩
  · exact Contains.through (unionRight s₀ p t) (unionLeft s₀ _ _)
  · exact Contains.through (unionRight s₀ p t) (Contains.through (unionRight s₀ _ r) (unionLeft s₀ _ _))
  · exact Contains.through (unionRight s₀ p t) (Contains.through (unionRight s₀ _ r)
      (unionRight s₀ _ q))

end Sheet
end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! We ask for a single finite alphabet. The Lean sequence is only a
recipe for producing it at the required external syntactic depth. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}

variable [Low i] {p : Sheet E M i}

structure Series (E : Base X) (i : Nat) [Low i] (A : Obj X) (M : Room X) where
  src : Site E i M
  names : Form E A i
  row : Nat → Sheet E M i
  after : ∀ n, Sheet.NextRound src names (row n) (row (n+1))

variable {d k l : Nat}

namespace Series
variable (u : Series E i A M)
def pull (r : Arrow L E m) : Series L i (A ∘ m) (M.to m) :=
  ⟨u.src.pull r,u.names.wk r,fun t => (u.row t).pull r,fun t => (u.after t).pull r⟩

theorem mono (z : k ≤ l) : (u.row l).Contains (u.row k) := by
  induction z with
  | refl => exact Sheet.self _
  | step _ ih => exact Sheet.Contains.through (u.after _).keep ih

theorem beginAt (q : Sheet E M i) (s₀ : Site E i M)
    (a₀ : Form E A i) : ∃ u : Series E i A M, u.row 0 = q := by
  let line : Nat → Sheet E M i := Nat.rec q (fun _ t => (Sheet.extend s₀ a₀ t).val)
  exact ⟨⟨s₀,a₀,line,fun n => (Sheet.extend s₀ a₀ (line n)).property⟩,rfl⟩
end Series

structure Window (E : Base X) (i d : Nat) [Low i] (A C : Obj X)
    (M N : Room X) (p : Sheet E M i) (H : Grid X) where
  chain : Series E i A M
  ticket : Transfer E i C M N p H
  paid : p.Contains (chain.row d)

variable (u₀ : Window E i d A C M N p H)
def Window.pull (r : Arrow L E m) :
    Window L i d (A ∘ m) (C ∘ m) (M.to m) (N.to m) (p.pull r) (H ∘ m) :=
  ⟨u₀.chain.pull r,u₀.ticket.pull r,Sheet.Contains.pull u₀.paid r⟩

structure Read (u₀ : Window E i d A C M N p H) (k : Nat)
    (α β : Mahlo.Place.Row X) : Prop where
  old : Fixed E M i α
  new : Fixed E N i β
  saved : (u₀.chain.row k).Prints α
  quoted : Dual p N H α β

variable {u₀}
namespace Read
theorem pull (h : Read u₀ k α β) (r : Arrow L E m) :
    Read (u₀.pull r) k (α ∘ m) (β ∘ m) :=
  ⟨h.old.pull r,h.new.pull r,h.saved.shift r,h.quoted.pull r⟩

theorem lift (h : Read u₀ k α β) (z : k ≤ l) :
    Read u₀ l α β :=
  ⟨h.old,h.new,h.saved.raise (u₀.chain.mono z),h.quoted⟩
end Read

end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! An old relation on a fixed pair of names can itself be
registered as one block of the alphabet. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Citation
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

variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}

variable [Low i] {p : Sheet E M i}

variable {d k l : Nat} {U₀ : Window E i d A C M N p H}

variable {R R' : Mahlo.Place.Matrix X}

def atPair (R : Mahlo.Place.Matrix X) (x y : Obj X) := Atom (slice R x) y
def pairRows (i : Nat) (A : Obj X) (R : Mahlo.Place.Matrix X) : Grid X :=
  fun q t => R q (fstAt i i A A (K t) q) (sndAt i i A A (K t) q)

structure MatrixRows (E : Base X) (i : Nat) (A : Obj X) (M : Room X)
    (R : Mahlo.Place.Matrix X) : Prop where
  size : Form E A i
  fixed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y}, Arrow L E m → TermAt L x (A ∘ m) →
    TermAt L y (A ∘ m) → Fixed L (M.to m) i (atPair (R ∘ m) x y)

namespace MatrixRows
variable (g : MatrixRows E i A M R)
include g
omit [Low i] in
theorem pull (r : Arrow L E m) :
    MatrixRows L i (A ∘ m) (M.to m) (R ∘ m) := ⟨g.size.wk r,fun k => g.fixed (r.comp k)⟩

def page (d : TermAt E x A) : Sheet E M i where
  A := Duo i i A A
  G := pairRows i A R
  batch := by
    refine ⟨(duo g.size g.size).level (Nat.max_self _),?_⟩
    intro Y L m t r z
    let u := g.size.wk r
    exact g.fixed r (projectA u u z) (projectB u u z)
  seed := ⟨_,putAt g.size g.size d d⟩

omit [Low i] in
theorem atEq (a₀ : EqAt E x a A) (b₀ : EqAt E y b A) (w₀ : Here E M w) :
    Has E (atPair R x y) w ↔ Has E (atPair R a b) w := by
  let f : Batch E M i i A (fun q t => R q t (y q)) :=
    ⟨g.size,fun r u => g.fixed r u (b₀.first.pull r)⟩
  let k : Batch E M i i A (slice R a) := ⟨g.size,fun r u => g.fixed r (a₀.second.pull r) u⟩
  exact (atomEq f a₀ w₀).trans (atomEq k b₀ w₀)

theorem recode (x₀ : TermAt E x A) (y₀ : TermAt E y A) :
    Coincide E M (Atom (pairRows i A R) (put i i A A x y)) (atPair R x y) := by
  intro Y L m w r w₀
  exact (g.pull r).atEq ((insertedA g.size g.size x₀ y₀).pull r)
    ((insertedB g.size g.size x₀ y₀).pull r) w₀

end MatrixRows

omit [Low i] in
theorem Sheet.Prints.along {q : Sheet E M i} (h : q.Prints α) (e : Coincide E M α β) :
    q.Prints β := by
  obtain ⟨x,a,b⟩ := h
  exact ⟨x,a,fun r u => (b r u).trans (e r u)⟩
end Annotated.Layered.Ground.Width.SameLevel.Citation
