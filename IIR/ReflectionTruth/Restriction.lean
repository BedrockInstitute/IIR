module

public import IIR.ReflectionData.Support

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)

section
/-! Combine the input scripts, expenses, data decomposition and widths in one simultaneous derivation. -/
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

structure Atlas (E : Base X) (i : Nat) [Deep i] (M : Room X) (a : Field X)
    (π : Place.Row X) (T : Obj X) (b : Field (X × Term)) (l : Family X)
    (W B A C D : Obj X) (R : Rate X) : Prop
    extends Logbook E i M a π T b l W B A C D R where
  stages : Charges E i M a π T b W B C D
  parts : Split E i M W B C
  widths : FiniteWidths E i W B

omit [WithTrees] in
theorem Atlas.pull [Deep i] (h : Atlas E i M a π T b₀ l₀ W B A C D R) (r : Arrow L E m) :
    Atlas L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (l₀ ∘ changed m) (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (D ∘ m) (rateAt R m) :=
  ⟨h.toLogbook.pull r,h.stages.pull r,Split.pull h.parts r,h.widths.pull r⟩

theorem Slots.atlas [Deep i] (p : Slots E i O (localNames i M) T B A C D)
    (k : Display E i a T b₀ l₀) (s : Ground E i a) (v : View E i i M a.room π)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R) :
    Code E i O (fun L m W y =>
      Atlas L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ changed m)
        W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y) (Canopy.chain W (O ∘ m) (Name i (localNames i (M.to m))) (A ∘ m) y) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y) (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)
        (rateAt R m)) := by
  obtain ⟨_,q⟩ := p.branch
  let h := Code.both p.output (p.log k s v r) (p.charges k s.toInOrder v)
  let t := Code.both p.output (p.splitAt v.source) (Code.widths q)
  refine (Code.both p.output h t).deduce ?_
  intro Y L m W z _ _ u
  obtain ⟨⟨a₀,b₀⟩,c₀,t₀⟩ := u (.refl _)
  exact ⟨a₀,b₀,c₀,t₀⟩

theorem makeAtlas [Charged i] [Charged 0] [Deep i] (s : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (k : Inputs E i M f g u y) :
    ∃ T b o W B A C D, Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t := by
  obtain ⟨T,b,o,h⟩ := display s.toInOrder
  obtain ⟨_,l,_⟩ := h.embed (.refl _) s (.unit s.toInOrder)
  let d := (localWords v.source).syntaxTy
  obtain ⟨O,B,A,C,D,p⟩ := Slots.allocate (names d) h.form (Annotated.Layered.Mahlo.VTree.Guard.vacantAt d) l
  obtain ⟨_,a₀⟩ := p.branch
  obtain ⟨_,j⟩ := p.title
  let z := Code.both p.output (p.atlas h s v r)
    (Code.both p.output (p.load k) (Code.record a₀ j p₀))
  obtain ⟨_,_,_,e⟩ := z.derive p.output
  exact ⟨_,_,_,_,_,_,_,_,e (.refl _)⟩

end LocalFields
end AddressClosure
end Place

end

section
/-! Turn a candidate at every registered active projection into the terminal answer. -/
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

def ActiveHere (E : Base X) (i : Nat) (M : Room X) (d : Field X)
    (π H : Place.Row X) (T : Obj X) (b : Field (X × Term)) (W D x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y} {σ : Row Y} {v : Obj Y},
    Arrow L E m → TermAt L j (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) j →
    Projection L i (d.to m) (component b m j) σ → Here L (component b m j).room v →
    Has L (H ∘ m) (atW σ v) →
      Has L (meaning i (M.to m) (component b m j).room (raw σ (π ∘ m)) (x ∘ m)) v

theorem Atlas.hit [Deep i] (c : Atlas E i M a π T b₀ l₀ W B A C D R)
    (p : Projection E i a d σ) (z : TermAt E f (line W W))
    (h : Fits E d.room i H) (w : Travels E d.room H)
    (x₀ : TermAt E x W)
    (k : ActiveHere E i M d (raw σ π) H T b₀ W D (call W (localNames i M) C (call W W f x))) :
    last i M d (raw σ π) H T b₀ W B C D f E id := by
  refine c.toLogbook.fromHere p z h w ?_
  intro Y L m y l r y₀ y₁ u
  let j := c.pull r
  let v := u.obeys.dst
  let e := Extend.refl v
  let s := j.names.base.menuType.single j.widths.one (x₀.pull r)
  refine ⟨y,_,_,_,y₀,y₁,e,s,_,u.obeys.compose e.link.obeys,fun q x => (u.obeys.compose e.link.obeys).view.maps q x |>.same,?_⟩
  intro Z K n t q t₀ z₀ n₀
  let b := r.comp q
  let c₀ := c.pull b
  let U₀ := (u.obeys.compose e.link.obeys).pull q
  let a₁ := (c₀.original.compose (p.pull b).view).compose U₀.view
  let v₀ := c₀.names.toBranches
  let g := use v₀.base.small v₀.form v₀.expr
    (use v₀.base.small v₀.base.small (z.pull b) (x₀.pull b))
  unfold Registering.checks at n₀
  rw [moveReject] at n₀
  obtain ⟨r₀,r₁,r₂⟩ := y₁
  refine a₁.target.against (fixed (Guard.along a₁) g).typed t₀
    (oneHit v₀ (z.pull b) (x₀.pull b) a₁ t₀ n₀) ?_
  exact k b (y₀.pull q) ⟨_,r₁.pull q,r₂.pull q⟩ U₀ t₀ z₀

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo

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

section
/-! Under stable totality for the given matrix, register the old question, the new
one, their pointwise disjunction and the empty reply in one domain. -/
open AddressClosure.LocalFields

theorem inputs [BottomRoom] [Deep i] (s : Valid E i M a π p) (c : Bounded.Code (k+2))
    (r : Env E i (localNames i M) ρ) :
    AddressClosure.LocalFields.Inputs E i M p.prior (script i M c ρ) (join i M) (blank i M) :=
  let d : Form E (candidates i M) (i+1) := (read s.view).namesTy
  ⟨s.prompt,relationAt s.origin.source c r d d.var,joinAt s.view,blankAt s.view⟩

variable [WithComputation]

theorem matrixAtlas [Deep (i + 1)] [Charged 0] [Charged i] [Deep i] (s : Valid E i M a π p) (c : Bounded.Code (k+2))
    (r : Env E i (localNames i M) ρ)
    (h : All E i M a π p (candidates i M) (script i M c ρ))
    (y₀ : Ready E i (candidates i M) y) :
    ∃ T b o W B A C D, Atlas E i M p.field (p.route a π) T b o W B A C D
      (asked i M a π p (candidates i M) (script i M c ρ)) ∧
      Loaded E i M W A C p.prior (script i M c ρ) (join i M) (blank i M) ∧
      Recorded E i W B A (candidates i M) y :=
  let k := inputs s c r
  makeAtlas s.localSite s.view y₀ (All.team h s (read s.view).namesTy k.ask) k

end

section
variable {c : Table X} {r : World (X × Word)}
open AddressClosure.LocalFields

section
/-! Obtain a small domain from the two-block assertion on the whole field. The finite
assignment gives an initial list registering all the parameters at once. -/
def Inscribed (E : Base X) (i : Nat) (M : Room X)
    (W A : Obj X) (ρ : Fin k → Obj X) :=
  ∀ v, Hull.Has E (candidates i M) W A (ρ v)

end

section
variable {W V A C : Obj X}

section
/-! The registered names form a set containing each child of each registered name.
This needs no syntactic comparison of names. -/
omit [Book] [WithTrees] in
theorem familyAlong (i : Nat) (F z W A : Obj X) (m : Y → X) :
    plainFamily i F z W A ∘ m = plainFamily i (F ∘ m) (z ∘ m) (W ∘ m) (A ∘ m) := rfl

omit [Book] [WithTrees] in
theorem memberAlong (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    member i j F N D x y ∘ m =
      member i j (F ∘ m) (N.to m) (D ∘ m) (x ∘ m) (y ∘ m) := rfl

namespace House
variable (s : Sense E i j F N D) (on₀ : Lit E F N D z)
variable (b₀ : Branches E i W V A C F)
include s on₀ b₀

theorem occupants [Deep i] [Layered.Fits j] :
    Shows E i j F N D W (unrestricted j) A (plainFamily i F z W A) :=
  s.entire on₀ b₀.base.small b₀.names

theorem enter [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (d : Hull.Has E (Name i F) W A x) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  obtain ⟨u,u₀,e⟩ := d
  exact s.each on₀ b₀.base.small b₀.names w₀ u₀ x₀ e

theorem belowEntry [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w) (d : Hull.Has E (Name i F) W A y)
    (h : Has E (member i j F N D x y) w) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  let U := (occupants s on₀ b₀).code
  refine s.byMember x₀ y₀ w₀ (s.memberAt x₀ U) h ?_
  intro Y L m v r l v₀ _ r₀ _ e₀
  let t := s.pull l
  let r₁ := t.sub (y₀.pull l) r₀
  obtain ⟨u,u₀,e⟩ := d
  let k := b₀.parts l (y₀.pull l) ⟨_,u₀.pull l,e.pull l⟩ r₀
  rw [memberAlong,familyAlong]
  exact t.changeMember r₁ (x₀.pull l) (occupants t (on₀.pull l) (b₀.pull l)).code v₀ (t.sym (x₀.pull l) r₁ v₀ e₀)
    (enter t (on₀.pull l) (b₀.pull l) r₁ v₀ k.1)

theorem transitive [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w) (h : Has E (member i j F N D y (plainFamily i F z W A)) w)
    (p : Has E (member i j F N D x y) w) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  let d := occupants s on₀ b₀
  refine d.casesAt s y₀ w₀ (s.memberAt x₀ d.code) h ?_
  intro Y L m v r l v₀ q r₀ _ e₀
  let t := s.pull l
  let h₀ := (s.memberAt x₀ y₀).move l (w₀.pull l) v₀ q (p.pull l)
  let h₁ := use (b₀.base.small.wk l) t.namesTy (b₀.names.pull l) r₀
  rw [memberAlong] at h₀
  rw [memberAlong,familyAlong]
  exact belowEntry t (on₀.pull l) (b₀.pull l) (x₀.pull l) h₁ v₀ ⟨_,r₀,h₁.same⟩
    (t.changeSet (x₀.pull l) (y₀.pull l) h₁ v₀ e₀ h₀)

end House

end

section
/-! The empty name serves as a true guard along every projection. Use it for a name
all of whose branches are visible at the new position. -/
def topGate (i : Nat) (M : Room X) := Annotated.Layered.Mahlo.VTree.Guard.vacant i (family i M.pt)

omit [WithTrees] in
theorem topMove (i : Nat) (M : Room X) (m : Y → X) :
    topGate i M ∘ m = topGate i (M.to m) := by cases i <;> rfl

theorem liveTop [Deep i] [BottomRoom] (s : Valid E i M a π p) :
    Live E i M a π p (topGate i M) := by
  intro Y L m b σ w r _ t w₀ _
  rw [topMove]
  exact trueAt (along ((s.view.pull r).compose t.view)) w₀

theorem Interpretation.lit [BottomRoom] [Deep i] (s : Interpretation E i M a π c G) (b : Site E i M) :
    Lit E (localNames i M) (c.room i) G (topGate i M) := by
  have h : TermAt E (topGate i M) (localNames i M) := Annotated.Layered.Mahlo.VTree.Guard.vacantAt (localWords b).syntaxTy
  refine ⟨h,?_⟩
  intro Y L m v r v₀
  have d := (s.positions.pull r).actual v₀
  apply (s.reads r (h.pull r) v₀).mpr
  apply liveForce d (h.pull r)
  rw [topMove]
  exact liveTop d

end

end

end

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered

/-! The first point keeps the guard program as its comparison.
The empty name used for the distinguished object has the old width. -/
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer
variable [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [Charged 0] [Charged i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X}

def point (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w) : Point :=
  ⟨X,E,i,inferInstance,localNames i M,c.room i,DomainTests.packet i (family i M.pt) (bright i M) G,
    DomainTests.read (Guard.Model.outer s d),w,w₀,⟨_,vacantAt d.names.syntaxTy⟩⟩

variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)

set_option maxRecDepth 4096 in
theorem pointMove (r : Arrow L E m) {v : Obj Y} (v₀ : Here L ((c.room i).to m) v) :
    (point s d w₀).after r v₀ = point (s.pull r) (d.pull r) v₀ := by
  cases i <;> rfl

theorem pointLit : Lit (point s d w₀).base (point s d w₀).F (point s d w₀).room
    (DomainTests.marks (point s d w₀).deck) (topGate i M) :=
  d.lit s

theorem retained (x y : (point s d w₀).D) :
    (point s d w₀).sees
      (DomainTests.similar i (i+1) (localNames i M) (c.room i) (point s d w₀).deck x.val y.val)
    ↔ Force E i M a π (c.entry w)
      (equalNames i (family i M.pt) (bright i M) x.val y.val) := by
  let h := equalNamesAt (localWords s) (alwaysOn s) x.property y.property
  exact d.reads (GeneralIIR.Tight.Section.Arrow.refl _) h w₀

end Annotated.Layered.Mahlo.VTree.ReflectionStep

set_option maxRecDepth 3000
set_option maxHeartbeats 720000

/-! Membership uses relative existence. For the reverse comparison keep the same
orientation of the recursive equality for now. On either side the branch index may be
supplied at a later position. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree.DomainTests

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Deck X} {o w : Obj X}

def visible (i : Nat) (F : Obj X) (D : Deck X) (x a : Obj X) := Place.right (lantern i F D x) a

def oriented (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (rev : Bool) (x y : Obj X) :=
  fun q => if rev then similar i j F M D y x q else similar i j F M D x y q

def checks (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (rev : Bool) (x y : Obj X) :
    Grid X :=
  fun q b => oriented i j F M D rev x (below i F y (hold b)) q

def lookupAt (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (rev : Bool) (x y : Obj X) :=
  someAt M (Ix i F y)
    (guardPair j (lantern i F D y) (checks i j F M D rev x y))

def memberPoint (i j : Nat) (F p : Word) (a : GridAt) (z : Word → Word)
    (D : Packet) (x y : Word) : Word → Word :=
  lookupAt i j (hold F) (focus p a z) (fun _ => D) false (hold x) (hold y) ()

def member (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X) (x y : Obj X) :=
  fun q => memberPoint i j (F q) (M.pt q) (M.rel q) (M.stop q) (D q) (x q) (y q)

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem visibleAt [Deep i] (x₀ : TermAt E x (Name i F)) (a₀ : TermAt E a (Ix i F x)) :
    Fixed E M j (visible i F D₀ x a) :=
  (s.core.lights x₀).part a₀

omit [WithTrees] in
theorem orientedAt (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (oriented i j F M D₀ rev x y) := by
  cases rev
  · exact s.similarAt x₀ y₀
  · exact s.similarAt y₀ x₀

theorem testsAt [Layered.Fits j] [Deep i] (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E M i j (Ix i F y) (checks i j F M D₀ rev x y) :=
  ⟨size s.core.syntaxTy y₀,fun r b₀ =>
    (s.pull r).orientedAt rev (x₀.pull r) ((s.pull r).core.sub (y₀.pull r) b₀)⟩

theorem terms [Layered.Fits j] [Deep i] (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Batch E M i j (Ix i F y)
      (guardPair j (lantern i F D₀ y) (checks i j F M D₀ rev x y)) :=
  (s.core.lights y₀).guarded s.core.site (s.testsAt rev x₀ y₀)

theorem lookup [Layered.Fits j] [Deep i] (rev : Bool) (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (lookupAt i j F M D₀ rev x y) :=
  ((s.terms rev x₀ y₀).anyRow s.core.site).levelAt (by have := s.core.width; omega)

theorem memberAt [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (member i j F M D₀ x y) := s.lookup false x₀ y₀

theorem offer [Layered.Fits j] [Deep i] {rev : Bool} (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (b₀ : TermAt E b (Ix i F y))
    (h : Has E (visible i F D₀ y b) w)
    (h₀ : Has E (oriented i j F M D₀ rev x (below i F y b)) w) :
    Has E (lookupAt i j F M D₀ rev x y) w :=
  (s.terms rev x₀ y₀).witness s.core.site w₀ b₀
    ((paired (s.visibleAt y₀ b₀) ((s.testsAt rev x₀ y₀).part b₀) w₀).mpr ⟨h,h₀⟩)

theorem seek [Layered.Fits j] [Deep i] {R₀ : Place.Row X} {rev : Bool} (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (r₀ : Fixed E M d R₀) (h : Has E (lookupAt i j F M D₀ rev x y) w)
    (u₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      TermAt L b (Ix i (F ∘ m) (y ∘ m)) →
      Has L (visible i (F ∘ m) (D₀ ∘ m) (y ∘ m) b) v →
      Has L (oriented i j (F ∘ m) (M.to m) (D₀ ∘ m) rev (x ∘ m)
        (below i (F ∘ m) (y ∘ m) b)) v → Has L (R₀ ∘ m) v) : Has E R₀ w := by
  refine (s.terms rev x₀ y₀).obtainSome s.core.site r₀ w₀ h ?_
  intro Y L m v b r v₀ z b₀ h₀
  let u := (paired ((s.core.lights y₀).item r b₀) ((s.testsAt rev x₀ y₀).item r b₀) v₀).mp h₀
  exact u₀ r v₀ z b₀ u.1 u.2

end Sense
end VTree.DomainTests

end Annotated.Layered.Mahlo

/-! Eliminate equality in either direction to obtain relative membership for each
visible child. Conversely, take witnesses at the given indices, allowing different
future positions on the two sides. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree.DomainTests

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Deck X} {o w : Obj X}

def Matched (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Deck X)
    (rev : Bool) (x y w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L a (Ix i (F ∘ m) (x ∘ m)) →
    Has L (visible i (F ∘ m) (D ∘ m) (x ∘ m) a) v →
    Has L (lookupAt i j (F ∘ m) (M.to m) (D ∘ m) rev
      (below i (F ∘ m) (x ∘ m) a) (y ∘ m)) v

namespace Sense
variable (s : Sense E i j F M D₀)
include s

theorem forward [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w)
    (a₀ : TermAt E a (Ix i F x)) (r₀ : Has E (visible i F D₀ x a) w) :
    Has E (member i j F M D₀ (below i F x a) y) w := by
  let p := s.table x₀ y₀
  let p₀ := ((p.bothWays w₀).mp ((s.unfoldPair x₀ y₀ w₀).mp h)).1
  refine p.proceed (s.memberAt (s.core.sub x₀ a₀) y₀) w₀ p₀ a₀ r₀ ?_
  intro Y L m v b r v₀ _ b₀ f₀ t₀
  let u := s.pull r
  exact u.offer (rev := false) ((s.core.sub x₀ a₀).pull r) (y₀.pull r) v₀ b₀ f₀ t₀

theorem backward [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (h : Has E (similar i j F M D₀ x y) w)
    (b₀ : TermAt E b (Ix i F y)) (r₀ : Has E (visible i F D₀ y b) w) :
    Has E (lookupAt i j F M D₀ true (below i F y b) x) w := by
  let p := s.table x₀ y₀
  let p₀ := ((p.bothWays w₀).mp ((s.unfoldPair x₀ y₀ w₀).mp h)).2
  refine p.switch.proceed (s.lookup true (s.core.sub y₀ b₀) x₀) w₀ p₀ b₀ r₀ ?_
  intro Y L m v a r v₀ _ a₀ f₀ t₀
  let u := s.pull r
  exact u.offer (rev := true) ((s.core.sub y₀ b₀).pull r) (x₀.pull r) v₀ a₀ f₀ t₀

end Sense
end VTree.DomainTests
end Annotated.Layered.Mahlo
