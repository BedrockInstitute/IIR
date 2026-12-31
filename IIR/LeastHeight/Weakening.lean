module

public import IIR.LeastHeight.Membership

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! Match each old coordinate with a new one and conversely. Both directions preserve
guards and children. No bijection of slots is required. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

variable [Recipes]

structure Align (E : Base X) (I J T F : Obj X) (g c h d : Family X) : Prop where
  send : ∀ {x}, TermAt E x I → ∃ y, TermAt E y J ∧
    EqAt E (fill g x) (fill h y) T ∧ EqAt E (fill c x) (fill d y) F
  back : ∀ {y}, TermAt E y J → ∃ x, TermAt E x I ∧
    EqAt E (fill g x) (fill h y) T ∧ EqAt E (fill c x) (fill d y) F

namespace Align
variable {G H R S K P : Family X}

omit [Recipes] in
theorem compose (u : Align E I J T F G H R S) (v : Align E J A T F R S K P) :
    Align E I A T F G H K P := by
  constructor
  · intro x x₀
    obtain ⟨y,y₀,e,f⟩ := u.send x₀
    obtain ⟨z,z₀,g,h⟩ := v.send y₀
    exact ⟨z,z₀,e.thenEq g,f.thenEq h⟩
  · intro z z₀
    obtain ⟨y,y₀,g,h⟩ := v.back z₀
    obtain ⟨x,x₀,e,f⟩ := u.back y₀
    exact ⟨x,x₀,e.thenEq g,f.thenEq h⟩
end Align

def actAt (A B f : Obj X) : Family X :=
  call (A ∘ Prod.fst) (B ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd

def splice (B F g : Obj X) (f : Family X) : Family X :=
  call (B ∘ Prod.fst) (F ∘ Prod.fst) (g ∘ Prod.fst) f

def mounted (i : Nat) (A B C T : Obj X) (p : Codec X) (x : Obj X) : Family X :=
  splice (old i A B) (Tree i C T) (convert i A B C T p)
    (actAt (see i A B (headAt i A B x)) (old i A B) (lower i A B x))
def flames (i : Nat) (C T y : Obj X) : Family X :=
  gate i (C ∘ Prod.fst) (T ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd
def nodes (i : Nat) (C T y : Obj X) : Family X :=
  child i (C ∘ Prod.fst) (T ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd

end Annotated.Layered.Ground.Width.SameLevel

/-! Compare two tables of slots in one world, moving only at the actual coordinates
with enabled guards. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}

def ShiftAt (E : Base X) (M : Room X) (A B T : Obj X) (G H : Grid X) (P Q : Family X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄,
    Arrow L E m → Here L (M.to m) w → TermAt L a (A ∘ m) → Has L (Mahlo.Place.right (G ∘ m) a) w →
      ∃ b, TermAt L b (B ∘ m) ∧ Has L (Mahlo.Place.right (H ∘ m) b) w ∧
        EqAt L (fill (rebase P m) a) (fill (rebase Q m) b) (T ∘ m)

def Paired (E : Base X) (M : Room X) (A B A' B' T : Obj X) (P Q R S : Family X)
    (J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a b c d : Obj Y⦄,
    Arrow L E m → Here L (M.to m) w → TermAt L a (A ∘ m) → TermAt L b (B ∘ m) →
    TermAt L c (A' ∘ m) → TermAt L d (B' ∘ m) →
    EqAt L (fill (rebase P m) a) (fill (rebase Q m) c) (T ∘ m) →
    EqAt L (fill (rebase R m) b) (fill (rebase S m) d) (T ∘ m) →
    (Has L (Mahlo.Place.right (slice (J₀ ∘ m) a) b) w ↔ Has L (Mahlo.Place.right (slice (J₁ ∘ m) c) d) w)

theorem Paired.flip (p : Paired E M A B A' B' T P Q R S J₀ J₁) :
    Paired E M B A B' A' T R S P Q (turn J₀) (turn J₁) :=
  @fun _ _ _ _ _ _ _ _ t h b a d c q r => p t h a b c d r q

theorem Paired.reverse (p : Paired E M A B A' B' T P Q R S J₀ J₁) :
    Paired E M A' B' A B T Q P S R J₁ J₀ :=
  @fun _ _ _ _ _ _ _ _ t h c d a b r s => (p t h a b c d r.rev s.rev).symm

variable [Annotated.Layered.Fits j] (p : Table E M i j A B G H J₀)
  (q : Table E M k j A' B' G' H' J₁)
include p q

theorem Paired.forward (s : Paired E M A B A' B' T P Q R S J₀ J₁)
    (u : ShiftAt E M A' A T G' G Q P) (v : ShiftAt E M B B' T H H' R S)
    (w₀ : Here E M w) (h : Has E (coversEach j M A B G H J₀) w) :
    Has E (coversEach j M A' B' G' H' J₁) w := by
  refine q.write w₀ ?_
  intro Y L m z a r z₀ t a₀ α
  obtain ⟨c,c₀,γ,e⟩ := u r z₀ a₀ α
  refine (p.pull r).proceed ((q.pull r).any a₀) z₀ (p.cover.move r (w₀.pull r) z₀ t (h.pull r)) c₀ γ ?_
  intro Z K n w b y w₁ _ b₀ β j₀
  obtain ⟨d,d₀,δ,f⟩ := v (r.comp y) w₁ b₀ β
  exact (q.pull (r.comp y)).chooseAt w₁ (a₀.pull y) d₀ δ
    ((s (r.comp y) w₁ (c₀.pull y) b₀ (a₀.pull y) d₀ (e.pull y).rev f).mp j₀)

end Annotated.Layered.Ground.Width.SameLevel

/-! Compose transport of the same guard with comparison of the actual subterms in each
direction. -/
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}

structure Orbit (E : Base X) (M : Room X) (A B T : Obj X) (G H : Grid X) (P Q : Family X) : Prop where
  send : ShiftAt E M A B T G H P Q
  back : ShiftAt E M B A T H G Q P

theorem Paired.both [Annotated.Layered.Fits j] (p : Table E M i j A B G H J₀)
    (q : Table E M k j A' B' G' H' J₁)
    (s : Paired E M A B A' B' T P Q R S J₀ J₁)
    (u : Orbit E M A A' T G G' P Q) (v : Orbit E M B B' T H H' R S)
    (w₀ : Here E M w) :
    Has E (compareAt j M A B G H J₀) w ↔ Has E (compareAt j M A' B' G' H' J₁) w := by
  rw [p.bothWays w₀,q.bothWays w₀]
  exact and_congr ⟨s.forward p q u.back v.send w₀,s.reverse.forward q p u.send v.back w₀⟩
    ⟨s.flip.forward p.switch q.switch v.back u.send w₀,
      s.reverse.flip.forward q.switch p.switch v.send u.back w₀⟩

/-- Only ask about the current guard, under actual substitution. -/
def Quoted (E : Base X) (M : Room X) (F T f : Obj X) (G D : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄,
    Arrow L E m → Here L (M.to m) w → TermAt L a (F ∘ m) →
    (Has L (Mahlo.Place.right (G ∘ m) a) w ↔
      Has L (Mahlo.Place.right (D ∘ m) (call (F ∘ m) (T ∘ m) (f ∘ m) a)) w)

def loom (G : Grid X) (P : Family X) : Grid X := fun q a => G q (P (q,a))

theorem traceOrbit {s : Ops X}
    (h : Logic E i C T s M D) (v : Quoted E M F T f G D)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y},
      Arrow L E m → TermAt L a (A ∘ m) → TermAt L (fill (rebase P m) a) (F ∘ m))
    (e : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Align L (A ∘ m) (B ∘ m) (T ∘ m) (I ∘ m)
        (rebase (splice F T f P) m) (rebase Q m) (rebase R m) (rebase S m)) :
    Orbit E M A B I (loom G P) (loom D R) Q S := by
  constructor
  · intro Y L m w a r u x₀ α
    obtain ⟨b,y₀,g,k⟩ := (e r).send x₀
    exact ⟨b,y₀,(guardEq (h.pull r) g u).mp ((v r u (p r x₀)).mp α),k⟩
  · intro Y L m w b r u y₀ β
    obtain ⟨a,x₀,g,k⟩ := (e r).back y₀
    exact ⟨a,x₀,(v r u (p r x₀)).mpr ((guardEq (h.pull r) g u).mpr β),k.rev⟩

end Annotated.Layered.Ground.Width.SameLevel

/-! A whole guard family, including each of its arbitrary new
arguments, is represented by a single map of the object language. -/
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

structure FamilyMap (p : Sheet E M i) (A : Obj X) (G : Grid X) (f : Obj X) : Prop where
  batch : Batch E M i i A G
  typed : TermAt E f (line A p.A)
  similar : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) →
    Coincide L (M.to m) (Atom (hi p.G A p.A f ∘ m) x) (Atom (G ∘ m) x)

omit [Low i] in
theorem Sheet.bind {q : Sheet E M i} (d : p.Contains q) :
    ∃ f, FamilyMap p q.A q.G f := by
  obtain ⟨b,b₀,h⟩ := d q.size.drop q.size.var
  refine ⟨_,q.batch,funLam q.size p.size b₀,?_⟩
  intro Y L m x r x₀ Z J n v s w₀
  exact (written p.batch q.size b₀ r x₀ s w₀).trans (h ((insertOver r q.size x₀).comp s) w₀)

namespace FamilyMap
variable (d : FamilyMap p A G f)
include d
omit [Low i] in
theorem pull (r : Arrow L E m) :
    FamilyMap (p.pull r) (A ∘ m) (G ∘ m) (f ∘ m) :=
  ⟨d.batch.pull r,d.typed.pull r,fun s => d.similar (r.comp s)⟩

omit [Low i] in
theorem dual (N : Room X) (H : Grid X) (a₀ : TermAt E a A) :
    Dual p N H (Atom G a) (Atom (hi H A p.A f) a) :=
  ⟨_,use d.batch.size p.size d.typed a₀,d.similar (.refl _) a₀,fun _ _ => Iff.rfl⟩

omit [Low i] in
theorem batchAt (r : Batch E N i i p.A H) :
    Batch E N i i A (hi H A p.A f) :=
  onArguments r d.batch.size d.typed

end FamilyMap
namespace Extension
variable (b : Extension E i C M p.A p.G)
abbrev images := hi b.deck p.A b.T b.index
theorem payment : Transfer E i C M b.room p (images (p:=p) b) :=
  ⟨b.view.source,b.view.target,
    ⟨p.size,fun r x₀ => b.logic.fixed r
      (use (p.size.wk r) (b.logic.syntaxAt.syntaxTy.wk r) (b.typed.pull r) x₀)⟩,b.laws⟩

variable (d : FamilyMap p A G f)
include d
theorem register :
    ∃ e, TermAt E e (line A b.T) ∧
      Quoted E b.room A b.T e (hi (images (p:=p) b) A p.A f) b.deck := by
  let a := d.batch.size
  let q := b.logic.syntaxAt.syntaxTy
  refine ⟨_,Mahlo.VTree.compose a p.size q b.typed d.typed,?_⟩
  intro Y L m w x r w₀ x₀
  let h := Mahlo.VTree.composeBeta (a.wk r) (p.size.wk r) (q.wk r)
    (b.typed.pull r) (d.typed.pull r) x₀
  exact (guardEq (b.logic.pull r) h w₀).symm
end Extension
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

variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}

variable [Low i] {p : Sheet E M i}

variable {d k l : Nat} {U₀ : Window E i d A C M N p H}

variable {R R' : Mahlo.Place.Matrix X}

theorem Read.rename (g : Read U₀ k α β) (h : Fixed E M i γ) (e : Coincide E M α γ) :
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
  fun q x y => G q ((times i i (A q) (A q)).pair x y)

theorem Loaded.comparison (h : Loaded U₀ (Duo i i A A) (pairRows i A R) f)
    (b : MatrixRows E i A M R) (x₀ : TermAt E x A) (y₀ : TermAt E y A) :
    Read U₀ 0 (atPair R x y)
      (atPair (relabel i A (hi H (Duo i i A A) p.A f)) x y) :=
  (h.read (putAt b.size b.size x₀ y₀)).rename (b.fixed (.refl _) x₀ y₀) (b.recode x₀ y₀)

end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! Use the old alphabet's actual operation codes, not arbitrary new
words. For a universally quantified argument only its split image is needed. -/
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

namespace FamilyMap
variable (t₀ : Transfer E i C M N p H) (d : FamilyMap p A G f)
include d
omit [Low i] in
theorem fact (a₀ : TermAt E a A) (k : Coincide E M (Atom G a) α) :
    p.Prints α :=
  ⟨_,use d.batch.size p.size d.typed a₀,
    fun r u => (d.similar (.refl E) a₀ r u).trans (k r u)⟩

include t₀
theorem give (a₀ : TermAt E a A) (k : Coincide E M (Atom G a) α) (v : Dual p N H α β) :
    Coincide E N (Atom (hi H A p.A f) a) β :=
  t₀.recover v (use d.batch.size p.size d.typed a₀)
    (fun r u => (d.similar (.refl E) a₀ r u).trans (k r u))

theorem denial (a₀ : TermAt E a A) (b₀ : TermAt E b A)
    (q : Coincide E M (Atom G a) (no M (Atom G b))) :
    Coincide E N (Atom (hi H A p.A f) a) (no N (Atom (hi H A p.A f) b)) :=
  d.give t₀ a₀ q (t₀.denial (d.dual N H b₀) (d.batch.part b₀)
    ((d.batchAt t₀.new).part b₀) (d.fact a₀ q))

theorem join (a₀ : TermAt E a A) (b₀ : TermAt E b A) (c₀ : TermAt E c A)
    (q : Coincide E M (Atom G a) (Mahlo.Place.both i (Atom G b) (Atom G c))) :
    Coincide E N (Atom (hi H A p.A f) a)
      (Mahlo.Place.both i (Atom (hi H A p.A f) b) (Atom (hi H A p.A f) c)) :=
  d.give t₀ a₀ q (t₀.join (d.dual N H b₀) (d.dual N H c₀)
    (d.batch.part b₀) (d.batch.part c₀)
    ((d.batchAt t₀.new).part b₀) ((d.batchAt t₀.new).part c₀) (d.fact a₀ q))

theorem allAt (a₀ : TermAt E a A) (b₀ : TermAt E b (line I A))
    (h : Form E I j) (e : Spans E i C I j) (l : j ≤ i)
    (q : Coincide E M (Atom G a) (gather I (hi G I A b))) :
    Coincide E N (Atom (hi H A p.A f) a) (gather I (hi (hi H A p.A f) I A b)) :=
  d.give t₀ a₀ q (t₀.allAt (onArguments d.batch h b₀)
    (onArguments (d.batchAt t₀.new) h b₀) e l
      ((d.pull h.drop).dual _ _ (use (h.wk h.drop) (d.batch.size.wk h.drop)
        (b₀.pull h.drop) h.var))
      (d.fact a₀ q))

end FamilyMap
end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! The whole previous guard logic survives extension. A mark of
the previous syntax is interpreted by its actual split image. -/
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

variable [Ground.Canopy.Recipes] [Ground.Canopy.WithTrees] [WithComputation]

theorem reinstate
    (t₀ : Transfer E i (Next.carrier i B A) M N p H)
    (h : Logic E i B A s M G) (d : FamilyMap p A G f)
    (x₀ : TermAt E x (Tree i B A)) :
    Logic E i B A s N (hi H A p.A f) := by
  let g := d.batchAt t₀.new
  refine ⟨h.syntaxAt,t₀.tgt,fun r => g.item r,?_,?_,?_,?_⟩
  · intro Y L m w r u
    let a := h.syntaxAt.light
    let b := use d.batch.size p.size d.typed a
    refine t₀.rules.truth (.refl _) b ?_ r u
    intro Z J n v k z
    exact (d.similar (.refl _) a k z).mpr (h.light k z)
  · intro Y L m y w r y₀ u
    let q := h.syntaxAt.deny r y₀
    exact (d.pull r).denial (t₀.pull r) q y₀
      (fun k t => h.deny (r.comp k) (y₀.pull k) t) (.refl _) u
  · intro Y L m y z w r y₀ z₀ u
    let q := h.syntaxAt.meet r y₀ z₀
    refine ((d.pull r).join (t₀.pull r) q y₀ z₀ ?_ (.refl _) u).trans
      (paired (g.item r y₀) (g.item r z₀) u)
    intro Z J n v k t
    let e := r.comp k
    exact (h.meet e (y₀.pull k) (z₀.pull k) t).trans
      (paired (h.fixed e (y₀.pull k)) (h.fixed e (z₀.pull k)) t).symm

  · intro Y L m I t w r i₀ f₀ u
    let a := h.syntaxAt.content.wk r
    let q := h.syntaxAt.each r i₀ f₀
    let y := Next.rise a (h.syntaxAt.syntaxTy.wk r) (x₀.pull r) i₀
    exact (d.pull r).allAt (t₀.pull r) q f₀ (slotsAt a i₀) y (Nat.le_refl _)
      (fun k v => h.each (r.comp k) (i₀.pull k) (f₀.pull k) v) (.refl _) u

end Annotated.Layered.Ground.Width.SameLevel.Citation

/-! Each actual entry of the list has a reading of its current guard. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Roster
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}

variable [Recipes] [WithTrees] [WithComputation] [Low i]

variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

def read (i : Nat) (C T γ a : Obj X) := call (Tree i C T) T γ a
def entries (i : Nat) (C T : Obj X) (D : Grid X) (γ I f : Obj X) : Grid X :=
  fun p a => D p (read i C T γ (call (Slots i C I) (Tree i C T) f (fun _ => a)) p)
def due (i : Nat) (C T : Obj X) (D : Grid X) (γ I f : Obj X) :=
  gather (Slots i C I) (entries i C T D γ I f)

variable (h : Logic E i C T s₁ M D)
include h

theorem tree : Form E (Tree i C T) i :=
  treeAt h.syntaxAt.content h.syntaxAt.syntaxTy

theorem task : Form E (line (Tree i C T) T) i :=
  (funSpace (tree h) h.syntaxAt.syntaxTy).level (Nat.max_self _)

theorem inspect (γ₀ : TermAt E γ (line (Tree i C T) T)) (x₀ : TermAt E x (Tree i C T)) :
    TermAt E (read i C T γ x) T :=
  use (tree h) h.syntaxAt.syntaxTy γ₀ x₀

variable (γ₀ : TermAt E γ (line (Tree i C T) T))
  (u : TermAt E I (Marks i C))
  (d₀ : TermAt E f (Rules i C (Tree i C T) I))
include γ₀ u d₀

theorem group : Mahlo.Place.Batch E M i i
    (Slots i C I) (entries i C T D γ I f) := by
  let t := slotsAt h.syntaxAt.content u
  refine ⟨t,?_⟩
  intro Y L m a r a₀
  exact h.fixed r (inspect (h.pull r) (γ₀.pull r)
    (use (t.wk r) ((tree h).wk r) (d₀.pull r) a₀))

theorem settled : Fixed E M i (due i C T D γ I f) :=
  ((group h γ₀ u d₀).valid h.site).levelAt (Nat.max_self _)

end Annotated.Layered.Ground.Width.SameLevel.Roster

/-! An actual list z with all the judgements still to be satisfied at this site. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Roster
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}

variable [Recipes] [WithTrees] [WithComputation] [Low i]

variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

def Menu (i : Nat) (C T : Obj X) := Label i C (Tree i C T)
def size (i : Nat) (C T z : Obj X) := mark i C (Tree i C T) z
def names (i : Nat) (C T z : Obj X) := rule i C (Tree i C T) z
def allAt (i : Nat) (C T : Obj X) (D : Grid X) (γ z : Obj X) :=
  due i C T D γ (size i C T z) (names i C T z)
def Listens (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ z w : Obj X)
    (α : Mahlo.Place.Row X) :=
  atW (arrowTo i M (allAt i C T D γ z) α) w

variable (h : Logic E i C T s₁ M D)
include h

theorem roster : Form E (Menu i C T) i := labelAt h.syntaxAt.content (tree h)
theorem sizeAt (z₀ : TermAt E z (Menu i C T)) :
    TermAt E (size i C T z) (Marks i C) := markAt h.syntaxAt.content (tree h) z₀

theorem namesAt (z₀ : TermAt E z (Menu i C T)) :
    TermAt E (names i C T z) (Rules i C (Tree i C T) (size i C T z)) :=
  ruleAt h.syntaxAt.content (tree h) z₀

variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem paidAt (z₀ : TermAt E z (Menu i C T)) :
    Fixed E M i (allAt i C T D γ z) :=
  settled h γ₀ (sizeAt h z₀) (namesAt h z₀)

variable (w₀ : Here E M w) (d : Fixed E M i α)
include w₀ d

theorem listensAt (z₀ : TermAt E z (Menu i C T)) :
    Form E (Listens i C T D M γ z w α) i :=
  (h.site.arrow (paidAt h γ₀ z₀) d).typed.use w₀

theorem regroup (e : EqAt E z z₁ (Menu i C T)) :
    Same E (Listens i C T D M γ z w α) (Listens i C T D M γ z₁ w α) i :=
  let p := roster h
  let a := listensAt (h.pull p.drop) (γ₀.pull p.drop) (w₀.pull p.drop) (d.pull p.drop) p.var
  sameFill p a e.first e.second e

end Annotated.Layered.Ground.Width.SameLevel.Roster
