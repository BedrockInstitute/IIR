module

public import IIR.Successor.Transfer

@[expose] public section

set_option autoImplicit false

section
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
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}
variable (h : Logic E i C T s₁ M D)
include h

section
/-! This list works for the given bounded relation at every successor. -/
variable (t₀ : Equipped E i C T)
  (a₀ : TermAt E a T) (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (i₀ : TermAt E I (Marks i C)) (f₀ : TermAt E f (Rules i C (Tree i C T) I))
include t₀ a₀ p₀ i₀ f₀

theorem winning (w₀ : TermAt E w (Seat i C T M))
    (k : Paid E i C T D M (current i C T M w) (oldPoint i C T M w)
      (Mahlo.Place.no M (checksOn i C T D (opposed s₁ a P) I f))) :
    Wins E i C T (station i C T M D) (roll i C T M D) w a P I f := by
  intro Y L m v r v₀ e l b
  let q := h.pull r
  let j := t₀.pull r
  let u := a₀.pull r
  let y := p₀.pull (r.pair (tree h))
  rw [gridPull] at b l
  rw [stationPull] at v₀ e b ⊢
  exact applyAll q (opposedAt q u y) (i₀.pull r) (f₀.pull r) j (w₀.pull r) (k.pull' r) v₀ e
    (blocked (logic q j) u y (i₀.pull r) (f₀.pull r) v₀ l b)

end

section
/-! All bounded questions at the original position share one field of lists. Each
question opens its own challenge when it is asked. -/
variable (t₀ : Equipped E i C T)
  (a₀ : TermAt E a T) (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (w₀ : TermAt E w (Seat i C T M))
include t₀ a₀ p₀ w₀

theorem challenge :
    ∃ v, Challenge E i C T (station i C T M D) (roll i C T M D) w a P v := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let q := currentAt h w₀
  let z := oldAt h w₀
  let u := approved h a₀ p₀ q
  let d := opposedAt h a₀ p₀
  let e := h.site.stay r z
  obtain ⟨_,x₀⟩ := t₀.seed
  refine ⟨_,seatAt h z u,edgeTo h w₀ z e u (appendedStep h q d),
    (signed h t₀ a₀ p₀ q z x₀).1,?_,?_⟩
  · intro Y L m v b g
    exact bars h t₀ a₀ p₀ q z g
  · intro k
    let p := (seatReads h h.site.stopped z u).mp k
    obtain ⟨_,_,i₀,f₀,n⟩ := takeRecord h d q z p
    refine ⟨_,_,i₀,f₀,?_⟩
    intro Y L m v g
    exact winning h t₀ a₀ p₀ i₀ f₀ w₀ n g

end

end Annotated.Layered.StableTest.Width.SameLevel.Roster

end

section
set_option maxRecDepth 3600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open SetLogic (F)
open StableTest.Rise (Reply Ask Menu)
variable {A : F (k+2)}

section
/-! An open denial at the actual child yields the challenge in the
original frame, including replies arriving after a composite move. -/
def trigger (w : Point) (x : w.D) : Obj (fresh w x).X :=
  gate w.i (fresh w x).C (fresh w x).T (x.val ∘ Prod.fst) Prod.snd

theorem triggerAt (w : Point) (x : w.D) :
    TermAt (fresh w x).base (trigger w x) (fresh w x).T :=
  let d := (fresh w x).view.syntaxAt
  gateAt d.content d.syntaxTy (x.property.pull (indicesAt w x).drop) (indicesAt w x).var

abbrev Trial (w : Point) (x : w.D) (R : Family (fresh w x).X) (t : Obj (fresh w x).X) :=
  let u := fresh w x
  Roster.Challenge u.base u.i u.C u.T u.room u.deck u.term (trigger w x) R t

def askAt (w : Point) (x : w.D) (ρ : w.args k) {R : Family (fresh w x).X}
    (p : Payload (fresh w x) A (move (line w x) ρ) (item w x) R)
    {t : Obj (fresh w x).X} (h : Trial w x R t) :
    Ask (k:=k) (slot w x) A ρ where
  challenged := (fresh w x).after (.refl _) h.here
  step := .along (fresh w x) (.refl _) h.here h.path
  guard := activate (.refl _) h.here h.path h.lit
  rejects := by
    intro v g
    let u := fresh w x
    let o := u.after (.refl _) h.here
    let m := u.past (.refl _) h.here
    refine single (w:=o) g (fun v f => ∀ z : v.D,
      Reply (M:=frame) (w:=v) (k:=k) localDiagram A
        (fun j => f (m (move (line w x) ρ j))) (f (m (item w x))) z → v.endAt) ?_
    intro Y L n b r u₀ path z a
    exact h.bars r u₀ path z.property ((p.reads r u₀ z).mpr a)

end

section
/-! Covers holds by actual membership. In the test against this name
we use just the coordinates supplied by the returned list. -/
def Closing (u : Point) (A : F (k+2)) (ρ : u.args k) (x b : u.D)
    (v : Point) (h : u.D → v.D) :=
    (∀ ⦃z : Point⦄ (g : Step v z) (y : z.D), inside z y (send g (h b)) →
      Reply (M:=frame) (w:=z) (k:=k) localDiagram A (move g (fun i => h (ρ i)))
        (send g (h x)) y → z.endAt) → v.endAt

abbrev Answer (w : Point) (x : w.D) (R : Family (fresh w x).X) (I f : Obj (fresh w x).X) :=
  let u := fresh w x
  Roster.Wins u.base u.i u.C u.T u.room u.deck u.term (trigger w x) R I f

theorem closeAt (w : Point) (x b : w.D) (ρ : w.args k)
    {R : Family (fresh w x).X} {I f : Obj (fresh w x).X}
    (p : Payload (fresh w x) A (move (line w x) ρ) (item w x) R)
    (d : TermAt (fresh w x).base I (Marks w.i (fresh w x).C))
    (l : TermAt (fresh w x).base f (Rules w.i (fresh w x).C (fresh w x).names I))
    (e : Answer w x R I f) (h : Covers w x I f b)
    {v : Point} (g : Step (fresh w x) v) (r₀ : active w x g) :
    Closing (fresh w x) A (move (line w x) ρ) (item w x) (send (line w x) b) v (send g) := by
  let u := fresh w x
  refine r₀ (Closing u A (move (line w x) ρ) (item w x) (send (line w x) b)) ?_
  intro Y L m t r q path sig bar
  refine e r q path sig ?_
  intro Z N n s a j v₀ step a₀ z
  let k := r.comp j
  let loc := slotsAt u.view.syntaxAt.content d
  let y₀ := use (loc.wk k) ((tree u).wk k) (l.pull k) a₀
  let y : (u.after k v₀).D := ⟨_,y₀⟩
  let b₁ := h.carries k v₀ a₀
  let q₁ := (p.reads k v₀ y).mp z
  exact bar (.along (u.after r q) j v₀ step) y b₁ q₁

def received (w : Point) (x b : w.D) (ρ : w.args k)
    {R : Family (fresh w x).X} {I f : Obj (fresh w x).X}
    (p : Payload (fresh w x) A (move (line w x) ρ) (item w x) R)
    (d : TermAt (fresh w x).base I (Marks w.i (fresh w x).C))
    (l : TermAt (fresh w x).base f (Rules w.i (fresh w x).C (fresh w x).names I))
    (e : Answer w x R I f) (h : Covers w x I f b) : Menu (k:=k) (slot w x) A ρ where
  bound := b
  covers := fun ⦃v⦄ g y => inside v y (send g (send (line w x) b))
  test := fun ⦃_⦄ g r => closeAt w x b ρ p d l e h g r
  contains := fun ⦃_⦄ _ _ t => t

end

section
/-! One real challenge at an open child suffices. Contests need only
hold at the inputs actually reached after this child is opened. -/
open StableTest.Rise (Payments Jobs)

theorem paidAt (w : Point) (x : w.D) (p : SetLogic.Matrix A) (ρ : w.args k)
    (h : Contests (fresh w x)) :
    ∃ a : Ask (k:=k) (slot w x) A ρ,
      frame.stop a.challenged → Nonempty (Menu (k:=k) (slot w x) A ρ) := by
  obtain ⟨R,l⟩ := payload (fresh w x) p (move (line w x) ρ) (item w x)
  obtain ⟨t,c⟩ := h (triggerAt w x) l.code
  refine ⟨askAt w x ρ l c,?_⟩
  intro st
  obtain ⟨I,f,d,r,u⟩ := c.collect st
  obtain ⟨b,j⟩ := gatherMenu w x d r
  exact ⟨received w x b ρ l d r u j⟩

def StopsHere (w : Point) : Prop :=
  ∀ ⦃v : Point⦄, Step w v → ∀ x : v.D, Contests (fresh v x)

theorem payments (p : SetLogic.Matrix A) (h : StopsHere w) : Payments localDiagram w A := by
  intro v g x ρ
  exact ⟨slot v x,paidAt v x p ρ (h g x)⟩

theorem collect (p : SetLogic.Matrix A) (h : StopsHere w) :
    StableTest.Present localDiagram w (SetLogic.close (SetLogic.collect A)) :=
  StableTest.Rise.collected p (extended w) (payments p h)

theorem assigned (L : StableTest.Sheet SetLogic.KP) (b : Bits w) (h : StopsHere w) :
    Jobs (scene w) L :=
  jobs b (fun _ p _ => payments p h)

theorem upcoming (w : Point)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t → Contests (w.after r u)) :
    StopsHere w := by
  intro v g
  refine single g (fun v _ => ∀ x : v.D, Contests (fresh v x)) ?_
  intro Y L m t r u e x
  let f := (indicesAt (w.after r u) x).drop
  intro a P a₀ p₀
  exact p (r.comp f) (u.pull f) (e.pull f) a₀ p₀

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

section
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
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

section
/-! Supply the field of lists for the proof of bounded collection at the successor. -/
open NextDomain
variable (h : Logic E i C T s₁ M D)
  (t₀ : Equipped E i C T)
  (x₀ : TermAt E x (Tree i C T))
  (v₀ : TermAt E v (Seat i C T M))
include h t₀ x₀ v₀

def sceneAt : NextDomain.Point where
  X := X
  base := E
  i := i
  bound := inferInstance
  C := C
  T := T
  s := s₁
  room := station i C T M D
  deck := roll i C T M D
  view := logic h t₀
  term := v
  here := v₀
  seed := ⟨x,x₀⟩

theorem bits : Bits (sceneAt h t₀ x₀ v₀) := by
  obtain ⟨I,P,Q,_,_,u,p⟩ := t₀.parts
  exact ⟨I,u,P,Q,p⟩

theorem anticipated : StopsHere (sceneAt h t₀ x₀ v₀) := by
  refine upcoming _ ?_
  intro Y L m t r u l a P a₀ p₀
  let j := h.pull r
  let e := t₀.pull r
  let k := challenge j e a₀ p₀ u
  change ∃ b, Challenge L i (C ∘ m) (T ∘ m) ((station i C T M D).to m)
    (roll i C T M D ∘ m) t a P b
  erw [gridPull,stationPull]
  exact k

end

section
/-! Provide collection for the original formulas at the same level and the terminal
condition for iteration along the tail. -/
open NextDomain
variable (h : Logic E i C T s₁ M D)
  (t₀ : Equipped E i C T)
  (x₀ : TermAt E x (Tree i C T))
  (w₀ : Here E M w)
include h t₀ x₀ w₀

def point := sceneAt h t₀ x₀ (startAt h w₀)

theorem ends : (point h t₀ x₀ w₀).endAt ↔ Halt E M w :=
  reflects h t₀ w₀

theorem collects {A : SetLogic.F (k+2)} (p : SetLogic.Matrix A) :
    StableTest.Present NextDomain.localDiagram (point h t₀ x₀ w₀) (SetLogic.close (SetLogic.collect A)) :=
  NextDomain.collect p (anticipated h t₀ x₀ (startAt h w₀))

theorem funded (B : StableTest.Sheet SetLogic.KP) :
    StableTest.Rise.Jobs (scene (point h t₀ x₀ w₀)) B :=
  assigned B (bits h t₀ x₀ (startAt h w₀)) (anticipated h t₀ x₀ (startAt h w₀))

theorem withInfinity (B : StableTest.Sheet SetLogic.KP)
    (u : StableTest.Present NextDomain.localDiagram (point h t₀ x₀ w₀) SetLogic.infAx) :
    StableTest.Rise.Supply (scene (point h t₀ x₀ w₀)) B :=
  (funded h t₀ x₀ w₀ B).make (extended _) u

end

/-! For the initial and subsequent steps, the starting parameters require only one old
name and a point in the preceding base. -/
namespace Equipped
open Width.Rise (core coreAt toBit)
open Annotated.Layered.Mahlo.VTree (Name)

omit [WithTrees] in
theorem ofCore (a₀ : Form E A (i+1)) (b₀ : Form E B (i+1)) (p : TermAt E x A) (q : TermAt E y B)
    (s₀ : Able E (Tree i (core i A B) T)) :
    Equipped E i (core i A B) T :=
  let c₀ := coreAt a₀ b₀
  ⟨s₀,_,_,_,c₀,bit E,alwaysAt c₀,(extract c₀).chain (toBit a₀ b₀ p q)⟩

theorem first (f₁ : Form E F (i+1)) (x₀ : TermAt E x (Name i F))
    (t₁ : Form E T (i+1)) (f₀ : TermAt E f (line F T)) (b₀ : TermAt E b T) :
    Equipped E i (Initial.carrier i F) T := by
  let k := Initial.full f₁ x₀ t₁ f₀ b₀ (GeneralIIR.Tight.Section.Arrow.refl _)
  exact ofCore (Mahlo.VTree.names f₁) (Annotated.Layered.Script.one E (i+1)) x₀ (sole E (i+1)) ⟨_,k.name⟩

omit [Recipes]
  [WithTrees] in
theorem inhabit (b₁ : Form E B (i+1)) (p : CanPair E i B) : Able E (Bin B) := by
  obtain ⟨I,_,_,_,_,i₀,l⟩ := p
  let x₀ := l.give (GeneralIIR.Tight.Section.Arrow.refl _) (trueBit E)
  exact ⟨_,rootAt b₁ i₀ x₀⟩

theorem after (b₁ : Form E B (i+1)) (f₁ : Form E F (i+1)) (t₁ : Form E T (i+1))
    (f₀ : TermAt E f (line F T)) (x₀ : TermAt E x (Tree i B F))
    (p : CanPair E i B) (b₀ : TermAt E b T) : Equipped E i (Next.carrier i B F) T := by
  obtain ⟨_,q⟩ := inhabit b₁ p
  let k := Next.full b₁ f₁ t₁ f₀ x₀ q b₀ (GeneralIIR.Tight.Section.Arrow.refl _)
  exact ofCore (treeAt b₁ f₁) (bin b₁) x₀ q ⟨_,k.name⟩

end Equipped

end Annotated.Layered.StableTest.Width.SameLevel.Roster

end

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

section
/-! Enter a list position using the old syntax and one open name. The level and all
original names are retained. -/
abbrev Ready (w : Point) := Roster.Equipped w.base w.i w.C w.T

def online (w : Point) (d : Ready w) : Point :=
  Roster.point w.view d w.seed.property w.here

def Full : StableTest.Class := fun p =>
  ∃ w : Point, Charged w.i ∧ Ready w ∧ p = scene w

theorem onlineStops (d : Ready w) : (online w d).endAt ↔ w.endAt :=
  Roster.ends w.view d w.seed.property w.here

theorem onlineFull (d : Ready w) (a : Charged w.i) : Full (scene (online w d)) :=
  ⟨online w d,a,d,rfl⟩

theorem onlineJobs (d : Ready w) (J : StableTest.Sheet SetLogic.KP) :
    Jobs (scene (online w d)) J :=
  Roster.funded w.view d w.seed.property w.here J

def Moving : Prop :=
  ∀ (w : Point) (d : Ready w) {n : Nat} {B : F n}, Pure B → ∀ (z : w.D) (e : w.args n),
  StableTest.Rise.Local localDiagram (w:=w) z e B → StableTest.Rise.Local localDiagram (w:=online w d) z e B

end

section
/-! Reuse the same table for an original name at the old and new positions, preserving
all its coordinates. -/
def sendPacket (m : Moving) (d : Ready w) {e : p.env k} {X f : Obj w.X}
    (t : Collects w z X f) (g : p.D → {x : Obj w.X // TermAt w.base x X})
    (l : ∀ C ∈ SetLogic.infAx :: L, Pure C) (a : Pure A)
    (b : StableTest.Rise.Passage p (scene w) L A e) (u : b.z = z)
    (h : ∀ j, b.image j = Collects.put t (g (e j)).property) :
    StableTest.Rise.Passage p (scene (online w d)) L A e where
  z := z
  ext := extended _
  packed := (Collects.containsAll (w:=online w d) (z:=z) (A:=X) (f:=f) t).support
  image := b.image
  old := by
    intro j
    rw [h j]
    exact Collects.recorded (w:=online w d) (z:=z) (A:=X) (f:=f) t (g (e j)).property
  table := by
    intro C i r
    subst z
    exact m w d (l C i) b.z Fin.elim0 (b.table C i r)
  ask := by
    intro r
    subst z
    exact m w d a b.z b.image (b.ask r)

end

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain
