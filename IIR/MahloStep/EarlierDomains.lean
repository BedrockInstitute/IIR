module

public import IIR.MahloStep.Restriction

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)

section
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)

/-! At any position of the original field, ask a trivially true two-block question.
Each input name serves as its own reply. -/
namespace Estate
open AddressClosure.LocalFields.LocalTruth
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}
open Bounded (image)
open Relativized Speech

def easy : Code 2 := LocalTruth.into (.mem 0 1) (.mem 0 1)

variable [WithComputation]

theorem eachEasy [Charged i] [Deep (i + 1)] [Charged 0] [Deep i] (s : Interpretation E i M a π c G) (w₀ : Here E (c.room i) w) :
    Has E (demand i M c G easy Fin.elim0) w := by
  have e : Env E i (localNames i M) Fin.elim0 := fun j => Fin.elim0 j
  let t := s.questions easy e
  apply (t.typed s.positions).bring w₀
  intro Y L m x r x₀
  let p := t.replies r x₀
  refine p.rows.witness (s.positions.site.pull r) (w₀.pull r) x₀ ?_
  change Has L (holds (Bounded.binary i (i+1) (localNames i M) (c.room i) G easy Fin.elim0 ∘ m) x x) _
  rw [Bounded.binaryChange,Bounded.binaryAt]
  exact Meant.intro (s.names.pull r) (((e.pull r).more x₀).more x₀)
    (w₀.pull r) fun _ _ _ h => h

end Estate

/-! A single type of original addresses accommodates any externally specified finite
list of separation instances for standard bounded formulas. -/
namespace Imprint
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}

abbrev Index := Σ k : Nat, Code (k+1)

def Screens (E : Base X) (i : Nat) (M : Room X) (W A : Obj X) (S : List Index) :=
  ∀ z ∈ S, Closed E i M W A (slice z.2)

def screens (i : Nat) (M : Room X) (S : List Index) : Supplement X :=
  fun L m W _ A _ => Screens L i (M.to m) W A S

variable [WithComputation]

theorem screensReady [Charged 0] [Deep i] (h : Site E i M) (S : List Index) : Supply E i M (screens i M S) := by
  induction S with
  | nil =>
    intro O T V A C D p
    refine ((green h) p).deduce ?_
    intro Y L m W d _ _ _ z b
    exact False.elim (List.not_mem_nil b)
  | cons z S ih =>
    intro O T V A C D p
    refine ((Supply.add ((sliceMethod z.2).supply h) ih) p).deduce ?_
    intro Y L m W d _ _ v t u
    obtain ⟨a,b⟩ := v (.refl L)
    obtain rfl|e := List.mem_cons.mp u
    · exact a
    · exact b _ e

structure Intact (E : Base X) (i : Nat) (M : Room X) (W A : Obj X) (S : List Index) : Prop where
  pairs : Closed E i M W A pair
  unions : Closed E i M W A join
  infinite : Closed E i M W A omega
  filters : Screens E i M W A S

omit [WithTrees] [WithComputation] in
theorem Intact.pull {S : List Index} (p : Intact E i M W A S) (r : Arrow L E m) :
    Intact L i (M.to m) (W ∘ m) (A ∘ m) S :=
  ⟨fun n => p.pairs (r.comp n),fun n => p.unions (r.comp n),
    fun n => p.infinite (r.comp n),fun t u {_ _ _ _} n => p.filters t u (r.comp n)⟩

def intact (i : Nat) (M : Room X) (S : List Index) : Supplement X :=
  fun L m W _ A _ => Intact L i (M.to m) W A S

theorem intactReady [Charged 0] [Deep i] (h : Site E i M) (S : List Index) : Supply E i M (intact i M S) := by
  intro O T V A C D p
  refine ((Supply.add (pairMethod.supply h) (Supply.add (joinMethod.supply h)
    (Supply.add (omegaMethod.supply h) (screensReady h S)))) p).deduce ?_
  intro Y L m W d _ _ e
  obtain ⟨a,b,c,z⟩ := e (.refl _)
  exact ⟨a,b,c,z⟩

end Imprint

end VTree.Guard.Outer

end

section
/-! A single small closure registers every open instance of each matrix in a given
finite list of collection matrices (Col). The number of external parameters may vary
with the matrix. -/
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open LocalTruth (Meant unitEnv unitAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

abbrev Row := Σ k : Nat, Code (k+2)
abbrev Data := List Row

def pad : Row := ⟨0,Estate.easy⟩

def OnFile (E : Base X) (i : Nat) (M : Room X) (W A C : Obj X) (S : Data) :=
  ∀ z ∈ S, CanAsk E i M W A C z.2

def file (i : Nat) (M : Room X) (S : Data) : Supplement X :=
  fun L m W _ A C => OnFile L i (M.to m) W A C S

theorem fileReady [Charged 0] [Deep i] (h : Site E i M) (S : Data) : Supply E i M (file i M S) := by
  induction S with
  | nil =>
    intro O T V A C D p
    refine ((green h) p).deduce ?_
    intro Y L m W d _ _ _ z b
    exact False.elim (List.not_mem_nil b)
  | cons z S ih =>
    intro O T V A C D p
    refine ((Supply.add (prepare h z.2) ih) p).deduce ?_
    intro Y L m W d _ _ v t u
    obtain ⟨a,b⟩ := v (.refl L)
    obtain rfl|e := List.mem_cons.mp u
    · exact a
    · exact b _ e

def stamp : Data → Code 1
  | [] => LocalTruth.certificate pad.2
  | t :: S => .meet (LocalTruth.certificate t.2) (stamp S)

def Cols (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X) (z : Obj X)
    (S : Data) (w : Obj X) :=
  ∀ a ∈ pad :: S, Meant E i j F N D (LocalTruth.certificate a.2) (unitEnv z) w

end Folio
end VTree.Guard.Outer

end

end Annotated.Layered.Mahlo

section
set_option maxRecDepth 3000
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D G H : Grid X} {P Q π : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
open Guard.Outer
variable {a₀ : Field X} {c : Guard.Outer.Table X} {R : Place.Matrix X}
namespace Folio
open Guard.Outer.Folio (Row Data pad stamp)
open AddressClosure.LocalFields.LocalTruth (certificate unitEnv unitAt)
open DomainTests.LocalTruth (Meant)
variable {l : Nat} {D₁ : Deck X}

structure Actual (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Deck X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Code (l+2)) (w W V A C : Obj X) : Prop where
  shape : Branches E i W V A C (localNames i M)
  args : Inscribed E i M W A ρ
  domain : TransitiveDomain E i (i+1) (localNames i M) N G (Outer.domain i M W A) ρ
  answers : AllSolved E i (i+1) (localNames i M) N G R
    (Outer.domain i M W A) (Outer.domain i M W A) w
  collected : Meant E i (i+1) (localNames i M) N G
    (certificate B) (unitEnv (Outer.domain i M W A)) w

def Cols (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Deck X) (z : Obj X)
    (S : Data) (w : Obj X) :=
  ∀ a ∈ pad :: S, Meant E i j F N D (certificate a.2) (unitEnv z) w

theorem certs [Deep i] [Layered.Fits j] (t : Sense E i j F N D₁) (z₀ : TermAt E z (Name i F)) (w₀ : Here E N w)
    (S : Data) : Meant E i j F N D₁ (stamp S) (unitEnv z) w ↔ Cols E i j F N D₁ z S w := by
  induction S with
  | nil =>
    rw [stamp,Cols]
    exact ⟨fun h v p => (List.mem_singleton.mp p).symm ▸ h, fun h => h pad (.head _)⟩
  | cons v S ih =>
    rw [stamp,DomainTests.Relativized.joined t (unitAt z₀) w₀,ih]
    constructor
    · intro h a e
      rcases List.mem_cons.mp e with rfl|e
      · exact h.2 pad (.head _)
      rcases List.mem_cons.mp e with rfl|e
      · exact h.1
      exact h.2 a (.tail _ e)
    · intro h
      refine ⟨h v (.tail _ (.head _)),?_⟩
      intro a e
      rcases List.mem_cons.mp e with rfl|e
      · exact h pad (.head _)
      exact h a (.tail _ (.tail _ e))

end Folio
end Annotated.Layered.Mahlo.VTree.DomainTests

end

namespace Annotated.Layered.Mahlo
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
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}

section
/-! Every well-typed registration has a representative linked in both directions. -/
omit [WithTrees] in
theorem Serial.pull [Deep i] {z : Slip (X × Term)} (t : Serial E i s V z) (r : Arrow L E m) :
    Serial L i (s.to m) (V ∘ m) (z.to (changed m)) :=
  ⟨t.known.pull r,t.head.wk r,t.lives.pull (r.pair t.head),fun k => t.emit (r.comp k)⟩

namespace Counting

variable [Deep i] (p₀ : Counting E i s c)
include p₀

omit [WithTrees] in
theorem pull [Deep i] (r : Arrow L E m) : Counting L i (s.to m) (c.to m) :=
  ⟨p₀.table.pull r,⟨p₀.moving.formed.pull r,fun k => p₀.moving.read (r.comp k)⟩,
    ⟨p₀.stop.formed.pull r,fun k => p₀.stop.read (r.comp k)⟩⟩

omit [WithTrees] in
theorem actual (x₀ : Here E (c.room i) x) : Warrant E i s (c.entry x) :=
  p₀.table.sits (.refl E) x x₀

omit [WithTrees] in
theorem direction (x₀ : Here E (c.room i) x) (y₀ : Here E (c.room i) y) :
    Way E (c.room i) x y ↔ Proceed E i s (c.entry x) (c.entry y) :=
  p₀.moving.read (.refl E) x₀ y₀

omit [WithTrees] in
theorem finished (x₀ : Here E (c.room i) x) :
    Halt E (c.room i) x ↔ Ends E i s (c.entry x) :=
  p₀.stop.read (.refl E) x₀

theorem registerAt (p : Warrant E i s z₀) : ∃ x, Here E (c.room i) x ∧
    SameSlip E s z₀ (c.entry x) ∧
    Proceed E i s z₀ (c.entry x) ∧ Proceed E i s (c.entry x) z₀ := by
  obtain ⟨x,h,e⟩ := p₀.table.emit (.refl E) p
  have t : SameSlip E s z₀ (c.entry x) := e (.refl E) h h.same
  let v := p₀.actual h
  let k := p₀.table.known
  exact ⟨x,h,t,t.proceed k p v,(t.rev k p v).proceed k v p⟩

theorem dial (x₀ : Here E (c.room i) x) (p : Warrant E i s z₀)
    (h : Proceed E i s (c.entry x) z₀) :
    ∃ y, Here E (c.room i) y ∧ Way E (c.room i) x y ∧ SameSlip E s z₀ (c.entry y) ∧
      Proceed E i s z₀ (c.entry y) ∧ Proceed E i s (c.entry y) z₀ := by
  obtain ⟨y,y₀,j,f,g⟩ := p₀.registerAt p
  exact ⟨y,y₀,(p₀.direction x₀ y₀).mpr
    (Proceed.chain (p₀.actual x₀) p (p₀.actual y₀) h f),j,f,g⟩

end Counting

end

section
/-! Transport a stop from the anchor and recover the view of the original room. -/
def Counter.home (c : Counter X) : Place.Row X := fun r t => c.log.anchor (r,t)

theorem Warrant.fromEmpty [Deep i] (c₀ : Built E i s) (p : Warrant E i s z₀)
    (h₀ : Binds E (s.atHome z₀).room (s.given i z₀) (s.atHome z₀).room.stop) :
    Ends E i s z₀ := by
  obtain ⟨x,x₀,_⟩ := p.booked
  refine Warrant.hit c₀ p x₀ ?_
  intro Y L m y σ v r _ _ k v₀ h
  let u := ((Warrant.source c₀ p).pull r).compose k.view
  let q := (c₀.book.names.toBranches.code p.note x₀).pull r
  exact (Guard.fixed (Guard.along u) q).crash k.dst.site v₀
    (k.view.finish (.refl L) v₀ (h₀ r (k.view.maps (.refl L) v₀) h))

theorem Warrant.anchorPaid [Deep i] (c₀ : Built E i s) (p : Warrant E i s z₀)
    (h₀ : Halt E s.origin.room z₀.anchor) :
    Ends E i s z₀ := by
  refine Warrant.fromEmpty c₀ p ?_
  intro Y L m v r v₀ l
  let k := p.via.obeys.view
  exact k.finish r v₀ (k.source.pass r (p.anchor.pull r) (k.maps r v₀) (p.valid r v₀ l)
    (h₀.pull r))

theorem Counting.view [Deep i] (p : Counting E i s c) :
    View E i i s.origin.room (c.room i) c.home := by
  refine ⟨p.table.known.book.home.site,p.site,?_,?_,?_⟩
  · exact fun r x₀ => (p.table.sits r _ x₀).anchor
  · exact fun r x₀ y₀ h => ((p.moving.read r x₀ y₀).mp h).rising
  · exact fun r x₀ h => (p.stop.read r x₀).mpr
      (Warrant.anchorPaid (p.table.known.pull r) (p.table.sits r _ x₀) h)

end

section
/-! Quantify over actual typed graphs at the registered ages. -/
def reportAt (i : Nat) (M : Room X) (π H : Place.Row X) (x : Obj X) : Report X :=
  fun L m d f => Binds L d.room (raw f (H ∘ m))
    (meaning i (M.to m) d.room (raw f (π ∘ m)) (x ∘ m))

theorem localReport [Deep i] (d₀ : Display E i d T b₀ l₀) (p : InOrder E i a)
    (k : Form E W i) (l : TermAt E D (line W T))
    (h₀ : Fits E a.room i H) (q₀ : View E i i M a.room π)
    (x₀ : TermAt E x (localNames i M)) :
    Say E i (everyAge i a b₀ T D W (reportAt i M π H x)) := by
  refine smallLinks d₀ p k l ?_
  intro Y L m w f r _ g
  let u := g.obeys.view
  let v := (q₀.pull r).compose u
  have j : Fits L (age b₀ T W D m w).room i (meaning i (M.to m) (age b₀ T W D m w).room (raw (via (a.to m) (age b₀ T W D m w) f) (π ∘ m)) (x ∘ m)) := (Guard.fixed (Guard.along v) (x₀.pull r)).typed
  refine (sayBinds u.target (u.form (h₀.pull r)) j).congr ?_
  intro Z K n e
  unfold bindsAt atLink reportAt
  rw [meaningMove]
  rfl

omit [Recipes] [WithTrees] in
theorem alongId (h : Enlarges E i d e unitRow unitRow) :
    OpenMap E i d.room e.room unitRow := by
  refine ⟨h.down.view,?_,?_⟩
  · exact fun r v₀ => h.start.finish r (h.down.view.maps r v₀)
  · intro Y L m v w r v₀ w₀ z
    exact ⟨_,h.start.maps r w₀,h.start.future r (h.down.view.maps r v₀) w₀ z,w₀.same⟩

end

end LocalFields
end AddressClosure
end Place
end Annotated.Layered.Mahlo
