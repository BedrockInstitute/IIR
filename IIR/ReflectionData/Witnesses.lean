module

public import IIR.ReflectionData.BoundedQueries

@[expose] public section

set_option autoImplicit false

section
/-! Use the output of the small comparison program directly. Its equation
on children is already valid for every larger set of positions. -/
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

def packet (i : Nat) (F t : Obj X) (D : Grid X) : Deck X :=
  fun q => ⟨D q,fun x y => D q (equalNames i F t (hold x) (hold y) q)⟩

omit [Book] [WithTrees] in
theorem packetMove (i : Nat) (F t : Obj X) (D : Grid X) (m : Y → X) :
    packet i F t D ∘ m = packet i (F ∘ m) (t ∘ m) (D ∘ m) := rfl

variable [Deep i] (s : Model.Laws E i j F t M D)
include s

theorem equality (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F))) :
    Model.Represents E i j F M D (equalNames i F t x y)
      (similar i j (Name i F) M (packet i F t D) x y) := by
  obtain ⟨_,_,src,h⟩ := s.origin
  exact Model.identity s.target (equalNamesAt src h x₀ y₀)

theorem trueEntries (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F))) :
    Model.Entries E i j F M D (Ix i (Name i F) x) (Ix i (Name i F) y)
      (cross i F (Ix i (Name i F) x) (childFunctions i F t x) y)
      (cells i j (Name i F) M (packet i F t D) x y) := by
  refine ⟨?_⟩
  intro Y L m a b r a₀ b₀
  let u := s.pull r
  let d := u.target
  obtain ⟨_,_,src,h⟩ := u.origin
  let y₁ := d.sub (y₀.pull r) b₀
  let x₁ := d.sub (x₀.pull r) a₀
  let k := use (size src.namesTy (x₀.pull r)) (answerTypeAt src)
    (childFunctionsAt src h (x₀.pull r)) a₀
  let e := arrowEq d.namesTy src.namesTy (Guard.childBeta src h (x₀.pull r) a₀) y₁ y₁.same
  exact (equality u x₁ y₁).recode u (use d.namesTy src.namesTy k y₁) e

variable [Layered.Fits j]
theorem equationReads (x₀ : TermAt E x (Name i (Name i F)))
    (y₀ : TermAt E y (Name i (Name i F))) :
    Model.Represents E i j F M D (equation i F t x y)
      (window i j (Name i F) M (packet i F t D) x y) :=
  (trueEntries s x₀ y₀).compared s
    (Model.gatesRead s (size s.target.syntaxTy x₀) (gates s.target.syntaxTy x₀))
    (Model.gatesRead s (size s.target.syntaxTy y₀) (gates s.target.syntaxTy y₀))

theorem read : Sense E i j (Name i F) M (packet i F t D) := by
  refine ⟨s.target,?_,?_⟩
  · intro Y L m x y r a₀ b₀
    exact (equality (s.pull r) a₀ b₀).row
  · intro Y L m x y w r a₀ b₀ w₀
    let u := s.pull r
    exact (Model.readEquation u a₀ b₀ w₀).trans ((equationReads u a₀ b₀).atPoint w₀)

end Annotated.Layered.Mahlo.VTree.DomainTests

end

/-! Keep the old name width while the space of conditions moves up.
No point in this frame presupposes a name type above its own room. -/
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes]

structure Point where
  X : Type
  base : Base X
  i : Nat
  bound : Deep i
  F : Obj X
  room : Room X
  deck : DomainTests.Deck X
  view : DomainTests.Sense base i (i+1) F room deck
  term : Obj X
  here : Here base room term
  seed : {x : Obj X // TermAt base x (Name i F)}

namespace Point
variable (w : Point)
instance width : Deep w.i := w.bound
abbrev site := w.view.core.site
abbrev names := Name w.i w.F
abbrev D := {x : Obj w.X // TermAt w.base x w.names}
abbrev endAt := Halt w.base w.room w.term
abbrev args (k : Nat) := Fin k → w.D
abbrev sees (P : Place.Row w.X) := Has w.base P w.term

def after {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) : Point :=
  ⟨Y,L,w.i,w.bound,w.F ∘ m,w.room.to m,w.deck ∘ m,w.view.pull r,t,u,⟨_,w.seed.property.pull r⟩⟩

def past {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) (x : w.D) :
    (w.after r u).D := ⟨x.val ∘ m,x.property.pull r⟩
end Point

inductive Step : Point → Point → Type 1 where
  | stay (w : Point) : Step w w
  | comp {w v u : Point} (a : Step w v) (b : Step v u) : Step w u
  | along (w : Point) {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
      (l : Way L (w.room.to m) (w.term ∘ m) t) : Step w (w.after r u)

variable {w v u : Point} {k : Nat}

def send : {w v : Point} → Step w v → w.D → v.D
  | _, _, .stay _, x => x
  | _, _, .comp a b, x => send b (send a x)
  | _, _, .along w r u _, x => w.past r u x

theorem pass (a : Step w v) : w.endAt → v.endAt := by
  induction a with
  | stay => exact id
  | comp _ _ h k => exact k ∘ h
  | along w r u l =>
    exact fun h => w.site.pass r (w.here.pull r) u l (h.pull r)

def frame : Frame where
  World := Point
  D := Point.D
  Map := Step
  stay := .stay _
  comp := .comp
  send := send
  here _ := rfl
  path _ _ _ := rfl
  stop := Point.endAt
  keep := pass
  seed := Point.seed

theorem single (a : Step w v)
    (P : (v : Point) → (w.D → v.D) → Prop)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t → P (w.after r u) (w.past r u)) : P v (send a) := by
  induction a with
  | stay w => exact h (GeneralIIR.Tight.Section.Arrow.refl _) w.here (w.site.stay (GeneralIIR.Tight.Section.Arrow.refl _) w.here)
  | along w r z e => exact h r z e
  | @comp w v u a b k l =>
    refine k (fun v f => ∀ {u : Point} (g : v.D → u.D),
      (∀ (R : (t : Point) → (v.D → t.D) → Prop),
        (∀ {Y : Type} {L : Base Y} {m : Y → v.X} {t : Obj Y}
          (r : Arrow L v.base m) (z : Here L (v.room.to m) t),
          Way L (v.room.to m) (v.term ∘ m) t → R (v.after r z) (v.past r z)) →
        R u g) → P u (g ∘ f)) ?_ (send b) l
    intro Y L m t r z e u g i
    apply i (fun u g => P u (g ∘ w.past r z))
    intro Z K n f d f₀ j
    exact h (r.comp d) f₀
      (w.site.chain (r.comp d) (w.here.pull (r.comp d)) (z.pull d) f₀ (e.pull d) j)

end Annotated.Layered.Mahlo.VTree.ReflectionStep

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Word)}

section
/-! Interpret every bounded matrix throughout the field at the new position. Its
original code stays in the small guard language. -/
variable [WithComputation]

theorem Interpretation.matrix [Deep (i + 1)] [BottomRoom] [Charged i] [Deep i] (s : Interpretation E i M a π c G)
    (B : Code k) (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w) :
    Force E i M a π (c.entry w) (localCode i M B ρ) ↔
      Has E (Bounded.val i (i+1) (localNames i M) (c.room i) G B ρ) w := by
  have v := s.positions.actual w₀
  have d := Model.matrixSound i (i+1) B (Model.outer v.origin.source s) h
  exact (s.here d.code w₀).symm.trans (d.atPoint w₀)

end

section
/-! Requests that agree along all future projections have the same stable reading at
the new position. -/
theorem answerForce [Deep i] (s : Valid E i M a π p) {B : Code (k+1)}
    (h : Env E i (localNames i M) ρ) (f₀ : Answers E i M f B ρ)
    (y₀ : TermAt E y (candidates i M)) :
    Force E i M a π p (call (candidates i M) (localNames i M) f y) ↔ Force E i M a π p (localCode i M B (SetLogic.cons y ρ)) := by
  have e : ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y} {w : Obj Y},
      Arrow L E m → Projection L i (a.to m) d σ → Here L d.room w →
      (Has L (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (call (candidates i M) (localNames i M) f y ∘ m)) w ↔
       Has L (meaning i (M.to m) d.room (Place.raw σ (π ∘ m))
         (localCode i M B (SetLogic.cons y ρ) ∘ m)) w) := by
    intro Y L m d σ w r b w₀
    let V := (s.origin.pull r).compose b.view
    rw [localMove,Bounded.consChange]
    exact (f₀.matchesAt r V (y₀.pull r) w₀).trans
      (localMeaning V B ((h.pull r).more (y₀.pull r)) w₀).symm
  exact ⟨fun k => Force.implies k fun r _ b w₀ => (e r b w₀).mp,
    fun k => Force.implies k fun r _ b w₀ => (e r b w₀).mpr⟩

variable [WithComputation]

theorem Interpretation.answer [Deep (i + 1)] [Charged i] [Deep i] [BottomRoom] (s : Interpretation E i M a π c G) {B : Code (k+1)}
    (h : Env E i (localNames i M) ρ) (f₀ : Answers E i M f B ρ)
    (y₀ : TermAt E y (candidates i M)) (w₀ : Here E (c.room i) w) :
    Force E i M a π (c.entry w) (call (candidates i M) (localNames i M) f y) ↔
      Has E (Bounded.val i (i+1) (localNames i M) (c.room i) G B (SetLogic.cons y ρ)) w :=
  (answerForce (s.positions.actual w₀) h f₀ y₀).trans (s.matrix B (h.more y₀) w₀)

end

section
/-! Characterise the absence of replies at every successor context and candidate. A
negative row permits successive changes of the field and the candidate. -/
structure Replies (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) (f : Obj X) (D : Grid X) : Prop where
  rows : Batch E (c.room i) (i+1) (i+1) (candidates i M) D
  correct : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w y : Obj Y},
    Arrow L E m → Here L ((c.room i).to m) w → TermAt L y (candidates i M ∘ m) →
    (Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry w) (call (candidates i M ∘ m) (localNames i M ∘ m) (f ∘ m) y) ↔
      Has L (Place.right (D ∘ m) y) w)

omit [WithTrees] in
theorem Replies.pull (s : Replies E i M a π c f D) (h : Arrow L E m) :
    Replies L i (M.to m) (a.to m) (π ∘ m) (c.to m) (f ∘ m) (D ∘ m) :=
  ⟨s.rows.pull h,fun j => s.correct (h.comp j)⟩

omit [WithTrees] in
theorem Step.noAnswer (z : Step E i M a π p q σ)
    (s : Valid E i M a π p) (v : Valid E i M a π q) (h : NoAnswer E i M a π p f) :
    NoAnswer E i M a π q f := by
  intro Y L m t τ y r t₀ b
  exact h r t₀ ((z.pull r).compose b (s.pull r) (v.pull r) t₀)

theorem Replies.none [Deep i] (s : Replies E i M a π c f D)
    (b : Ledger E i M a π c) (w₀ : Here E (c.room i) w) :
    NoAnswer E i M a π (c.entry w) f ↔
      Has E (gather (candidates i M) (denied (c.room i) D)) w := by
  let d := s.rows.stops b.site
  constructor
  · intro h
    apply d.bring w₀
    intro Y L m y j y₀
    apply (b.site.pull j).dismiss (s.rows.item j y₀).typed (w₀.pull j)
    intro Z K n z k z₀ r t
    let u := j.comp k
    let l := b.pull u
    obtain ⟨σ,e⟩ := (l.later (w₀.pull u) z₀).mp r
    exact (l.stopAt z₀).mpr (h u (l.actual z₀) e (y₀.pull k)
      ((s.correct u z₀ (y₀.pull k)).mpr t))
  · intro h Y L m p σ y j p₀ e y₀ z
    let l := b.pull j
    obtain ⟨v,v₀,r,u,k⟩ := l.advance (w₀.pull j) p₀ e
    apply k
    exact l.site.refute (s.rows.item j y₀).typed (w₀.pull j)
      ((d.pull j).apply (w₀.pull j) (h.pull j) y₀) v₀ r
      ((s.correct j v₀ y₀).mp (u.force p₀ (l.actual v₀) z))

end

section
variable {R : Place.Matrix X}

section
/-! The universal-existential assertion for a binary relation is equivalent to
totality along every projection. In one direction choose a representative at a
successor. In the other it suffices to transfer stopping back. -/
def solutions (N : Room X) (A : Obj X) (R : Place.Matrix X) : Grid X :=
  fun z x => someAt N A (slice R (hold x)) z

structure Inquiry (E : Base X) (i j : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) (I f : Obj X) (R : Place.Matrix X) : Prop where
  inputs : Form E I j
  replies : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (I ∘ m) →
    Replies L i (M.to m) (a.to m) (π ∘ m) (c.to m) (call (I ∘ m) (queries i M ∘ m) (f ∘ m) x) (slice (R ∘ m) x)

namespace Inquiry
variable (s : Inquiry E i j M a π c I f R) (book : Ledger E i M a π c)
include s book

theorem typed [Deep i] : Batch E (c.room i) j (i+1) I (solutions (c.room i) (candidates i M) R) := by
  refine ⟨s.inputs,?_⟩
  intro Y L m x r x₀
  exact ((s.replies r x₀).rows.anyRow (book.site.pull r)).levelAt (by omega)

theorem total [Deep i] (w₀ : Here E (c.room i) w) :
    All E i M a π (c.entry w) I f ↔
      Has E (gather I (solutions (c.room i) (candidates i M) R)) w := by
  let u := s.typed book
  constructor
  · intro h
    apply u.bring w₀
    intro Y L m x r x₀
    let d := s.replies r x₀
    let l := book.pull r
    apply l.site.dismiss (d.rows.stops l.site).fits (w₀.pull r)
    intro Z K n v j v₀ e k
    let t := l.pull j
    obtain ⟨σ,z⟩ := (t.later (w₀.pull (r.comp j)) v₀).mp e
    exact (t.stopAt v₀).mpr (h (r.comp j) (t.actual v₀) z (x₀.pull j)
      (((d.pull j).none t v₀).mpr k))
  · intro h Y L m p σ x r p₀ e x₀ t
    let d := s.replies r x₀
    let l := book.pull r
    obtain ⟨v,v₀,g,z,k⟩ := l.advance (w₀.pull r) p₀ e
    apply k
    have l₀ := l.actual v₀
    exact l.site.refute (d.rows.stops l.site).fits (w₀.pull r)
      ((u.pull r).apply (w₀.pull r) (h.pull r) x₀) v₀ g
      ((d.none l v₀).mp (z.noAnswer p₀ l₀ t))

end Inquiry

end

section
/-! Use the binary matrix and relative existence of the set semantics for the
universal-existential assertion. Names require no further coding. -/
def demand (i : Nat) (M : Room X) (c : Table X) (G : Grid X)
    (B : Code (k+2)) (ρ : Fin k → Obj X) : Place.Row X :=
  gather (candidates i M)
    (solutions (c.room i) (candidates i M) (Bounded.binary i (i+1) (localNames i M) (c.room i) G B ρ))

omit [Book] [WithTrees] in
theorem scriptMove (i : Nat) (M : Room X) (B : Code (k+2)) (ρ : Fin k → Obj X) (m : Y → X) :
    script i M B ρ ∘ m = script i (M.to m) B (change ρ m) :=
  relationMove i M (candidates i M) B ρ Prod.snd m

variable [WithComputation]

theorem Interpretation.two [BottomRoom] [Charged i] [Deep (i + 1)] [Deep i] (s : Interpretation E i M a π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (x₀ : TermAt E x (candidates i M)) (y₀ : TermAt E y (candidates i M))
    (w₀ : Here E (c.room i) w) :
    Force E i M a π (c.entry w) (call (candidates i M) (localNames i M) (call (candidates i M) (queries i M) (script i M B ρ) x) y) ↔
      Has E (holds (Bounded.binary i (i+1) (localNames i M) (c.room i) G B ρ) x y) w := by
  have v := s.positions.actual w₀
  let d := (read v.view).namesTy
  rw [Bounded.binaryAt]
  exact s.answer (h.more x₀) (askTwo v.origin.source B h d d.var x₀) y₀ w₀

theorem Interpretation.questions [BottomRoom] [Charged i] [Deep (i + 1)] [Deep i] (s : Interpretation E i M a π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ) :
    Inquiry E i (i+1) M a π c (candidates i M) (script i M B ρ)
      (Bounded.binary i (i+1) (localNames i M) (c.room i) G B ρ) := by
  refine ⟨s.names.namesTy,?_⟩
  intro Y L m x r x₀
  refine ⟨⟨s.names.namesTy.wk r,?_⟩,?_⟩
  · intro Z K n y j y₀
    exact (Bounded.regular s.names B h).fixed (r.comp j) (x₀.pull j) y₀
  · intro Z K n w y j w₀ y₀
    let v := r.comp j
    change Force K i _ _ _ _ (call (candidates i M ∘ (m ∘ n)) (localNames i M ∘ (m ∘ n)) (call (candidates i M ∘ (m ∘ n)) (queries i M ∘ (m ∘ n)) (script i M B ρ ∘ (m ∘ n)) (x ∘ n)) y) ↔
      Has K (holds (Bounded.binary i (i+1) (localNames i M) (c.room i) G B ρ ∘ (m ∘ n)) (x ∘ n) y) w
    rw [scriptMove,Bounded.binaryChange]
    exact (s.pull v).two B (h.pull v) (x₀.pull j) y₀ w₀

theorem Interpretation.total [BottomRoom] [Charged i] [Deep (i + 1)] [Deep i] (s : Interpretation E i M a π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w) :
    All E i M a π (c.entry w) (candidates i M) (script i M B ρ) ↔
      Has E (demand i M c G B ρ) w :=
  (s.questions B h).total s.positions w₀

end

end

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered

namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

section
/-! Finite paths as small W trees with optional labels. -/
def labels (i : Nat) (I : Obj X) : Obj X := either i I (hold (unit i))
def width (i : Nat) : Obj X := either i (hold (unit i)) (void i)
def slot (i : Nat) (I : Obj X) := coproduct i I (hold (unit i))
def make (i : Nat) (I a b : Obj X) : Obj X := fun r =>
  (sum 0 i (hold Write.bool) (labels i I) r).pair (a r) (b r)
def mark (i : Nat) (I x : Obj X) : Obj X := fun r =>
  (sum 0 i (hold Write.bool) (labels i I) r).fst (x r)
def entry (i : Nat) (I x : Obj X) : Obj X := fun r =>
  (sum 0 i (hold Write.bool) (labels i I) r).snd (x r)
def arity (i : Nat) (I : Obj X) :=
  funOf (slot i I) (hold (U i)) (see i (hold Write.bool) (width i) (mark i (next I) Prod.snd))
def list (i : Nat) (I : Obj X) := treeOf i (slot i I) (arity i I)

theorem widthAt (E : Base X) (i : Nat) [Deep i] : TermAt E (width i) (family i (hold Write.bool)) :=
  Annotated.Layered.Mahlo.branchType (one E i) (voidType E i)

variable (h : Form E I i)
include h
theorem labelsAt [Deep i] : TermAt E (labels i I) (family i (hold Write.bool)) :=
  Annotated.Layered.Mahlo.branchType h (one E i)
theorem slotAt [Deep i] : Form E (slot i I) i := coprodWell h (one E i)
theorem makeAt [Deep i] (p : TermAt E a (hold Write.bool)) (q : TermAt E b (see i (hold Write.bool) (labels i I) a)) :
    TermAt E (make i I a b) (slot i I) :=
  pack (bit E) (labelsAt h) p q
theorem markAt [Deep i] (p : TermAt E x (slot i I)) : TermAt E (mark i I x) (hold Write.bool) :=
  proj₁ (bit E) (labelsAt h) p
theorem entryAt [Deep i] (p : TermAt E x (slot i I)) : TermAt E (entry i I x) (see i (hold Write.bool) (labels i I) (mark i I x)) :=
  proj₂ (bit E) (labelsAt h) p
theorem edgeAt [Deep i] (p : TermAt E x (slot i I)) : Form E (see i (hold Write.bool) (width i) (mark i I x)) i :=
  mapType (bit E) (widthAt E i) (markAt h p)

theorem plan [Deep i] : ObjectTrees.FamilyOf E i (slot i I) (arity i I) :=
  ⟨slotAt h,chooseType (slotAt h) (edgeAt (h.wk (slotAt h).drop) (slotAt h).var)⟩
theorem listAt [Deep i] [WithW] : Form E (list i I) i := (plan h).tree

theorem lower [Deep i] (p : TermAt E x (slot i I)) :
    Same E (see i (slot i I) (arity i I) x) (see i (hold Write.bool) (width i) (mark i I x)) i :=
  letType (slotAt h) (edgeAt (h.wk (slotAt h).drop) (slotAt h).var) p

theorem release [Deep i] (p : TermAt E a (hold Write.bool)) (q : TermAt E b (see i (hold Write.bool) (labels i I) a)) :
    Same E (see i (slot i I) (arity i I) (make i I a b)) (see i (hold Write.bool) (width i) a) i :=
  (lower h (makeAt h p q)).thenEq (imageSame (bit E) (widthAt E i)
    (markAt h (makeAt h p q)) (firstBeta (bit E) (labelsAt h) p q))

end

section
/-! Both constructors of the path type in an arbitrary open context. -/
def blank (i : Nat) (I : Obj X) := make i I (Place.side false) (hold (star i))
def index (i : Nat) (I x : Obj X) := make i I (Place.side true) x
def nil (i : Nat) (I : Obj X) :=
  ObjectTrees.sup i (slot i I) (arity i I) (blank i I) (trivialize i i (list i I))
def cons (i : Nat) (I p x : Obj X) :=
  ObjectTrees.sup i (slot i I) (arity i I) (index i I x) (funOf (see i (slot i I) (arity i I) (index i I x)) (list i I) (next p))

variable (h : Form E I i)
include h
theorem noEntry [Deep i] : TermAt E (hold (star i)) (see i (hold Write.bool) (labels i I) (Place.side false)) :=
  (Script.sole E i).conv (chooseSide h (one E i) false).rev
theorem addEntry [Deep i] (x₀ : TermAt E x I) : TermAt E x (see i (hold Write.bool) (labels i I) (Place.side true)) :=
  x₀.conv (chooseSide h (one E i) true).rev
theorem blankAt [Deep i] : TermAt E (blank i I) (slot i I) :=
  makeAt h (falseBit E) (noEntry h)
theorem indexAt [Deep i] (x₀ : TermAt E x I) : TermAt E (index i I x) (slot i I) :=
  makeAt h (trueBit E) (addEntry h x₀)
theorem noWidth [Deep i] : Same E (see i (slot i I) (arity i I) (blank i I)) (void i) i :=
  (release h (falseBit E) (noEntry h)).thenEq (chooseSide (one E i) (voidType E i) false)
theorem atWidth [Deep i] (x₀ : TermAt E x I) : Same E (see i (slot i I) (arity i I) (index i I x)) (hold (unit i)) i :=
  (release h (trueBit E) (addEntry h x₀)).thenEq (chooseSide (one E i) (voidType E i) true)
theorem abortAt [Deep i] [WithW] : TermAt E (trivialize i i (list i I))
    (ObjectTrees.branch i (slot i I) (arity i I) (blank i I)) :=
  (trivializeAt i (listAt h)).conv (funEq (voidType E i) (noWidth h).rev (listAt h).same)

theorem emptyAt [Deep i] [WithW] : TermAt E (nil i I) (list i I) := (plan h).cons (blankAt h) (abortAt h)

theorem priorAt [Deep i] [WithW] (x₀ : TermAt E x I) (a₀ : TermAt E a (list i I)) :
    TermAt E (funOf (see i (slot i I) (arity i I) (index i I x)) (list i I) (next a)) (ObjectTrees.branch i (slot i I) (arity i I) (index i I x)) := by
  let p := (plan h).field (indexAt h x₀)
  exact funLam p (listAt h) (a₀.pull p.drop)

theorem consAt [Deep i] [WithW] (a₀ : TermAt E a (list i I)) (x₀ : TermAt E x I) :
    TermAt E (cons i I a x) (list i I) :=
  (plan h).cons (indexAt h x₀) (priorAt h x₀ a₀)

end

end Trails
end Annotated.Layered.Mahlo
