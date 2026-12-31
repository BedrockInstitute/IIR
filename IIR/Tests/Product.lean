module

public import IIR.Tests.Combination

@[expose] public section

set_option autoImplicit false

section
/-! Replies can be combined whenever their final test can be recovered from local
replies at individual positions. Construct the small list as tasks are scheduled,
without assuming uniqueness of the witnesses or of the final projection. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

open VTree Menu
variable {R : Rate X} {e : Field X} {q t : Obj X}

def Refund (E : Base X) (i : Nat) (a : Field X) (A : Obj X) (R : Review X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {η : Place.Row Y} {u : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (a.to m) b η →
    Ready L i (A ∘ m) u → Split L i (a.to m) b η (A ∘ m) (after R m) u → R L m b η u

def Reusable (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
      Refund L i (a.to m) (A ∘ m) (task R m j)

def Wages (E : Base X) (i : Nat) (e : Field X) (I : Obj X) (R : Rate X)
    (π : Place.Row X) (q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
      bought i (e.to m) (task R m j) (π ∘ m) (q ∘ m) L id

theorem Schedule.wages [Layered.Fits i] {c : Cases X} {J : Obj X} {y : Twin X}
    (p : Schedule E i a A I R W d o y q r s c J w) (v : Reusable E i a A I R) :
    Wages E i (endOf i W d r s c) I R (exit i a W d o) q := by
  intro Y L m j h j₀ Z K n k u z g l
  let e₀ := h.comp z
  exact v h j₀ z g ((p.start.down.pull e₀).compose l.obeys)
    (p.work.whole.pull e₀)
    (p.split e₀ (j₀.pull z) g l.obeys)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! To recover several refusals, map each entry back to the relevant sublist. The
condition on the original field need only persist under advance. For a joint request,
first restrict each new denial along the given open map. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

open VTree Menu
variable {B₀ : Refusals X} {e : Field X} {q : Obj X}

def transfer (B : Refusals X) (m : Y → X) : Refusals Y :=
  fun n => B (m ∘ n)

structure Recoverable (E : Base X) (i : Nat) (a : Field X) (A : Obj X) (B : Refusals X) :
    Prop extends Handles E i a A B where
  moves : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {θ : Place.Row Y} {q : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (a.to m) b θ →
    Ready L i (A ∘ m) q → Travels L b.room (B m b θ q)
  slice : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b k : Field Y} {θ π η : Place.Row Y}
    {q p u : Obj Y}, Arrow L E m → Ground L i b → Projection L i (a.to m) b θ →
    Ready L i (A ∘ m) q → Ground L i k → OpenMap L i b.room k.room π →
    Projection L i (a.to m) k η → Parallel L (a.room.to m) k.room η (raw π θ) →
    Ready L i (A ∘ m) p → Includes L i (A ∘ m) p q → Here L k.room u →
    Has L (B m b θ q) (atW π u) → Has L (B m k η p) u

theorem Recoverable.pull (h : Recoverable E i a A B₀) (e₀ : Arrow L E m) :
    Recoverable L i (a.to m) (A ∘ m) (transfer B₀ m) :=
  ⟨⟨fun k => h.available (e₀.comp k),fun {_ _ n d₀ π₀ x₀} t => h.compatible (m:=m ∘ n) (d:=d₀) (π:=π₀) (x:=x₀) t⟩,
   fun k => h.moves (e₀.comp k),fun k => h.slice (e₀.comp k)⟩

theorem Recoverable.settle (o₁ : Recoverable E i a A B₀)
    (h₁ : Fits E a.room i H) (h₂ : Travels E a.room H)
    (b : Ground E i e) (k : Projection E i a e σ) (q₀ : Ready E i A q)
    (x₀ : Here E e.room x) (hx : Has E H (atW σ x)) (bx : Has E (B₀ id e σ q) x)
    (c : Cashed E i a e σ A (resolve H B₀) q x) : Halt E e.room x := by
  obtain ⟨z,π,α,η,p,zz,r,u₀,eq,j,η₀,p₀,ins,answer⟩ := c
  let s := b.site
  have tp : Fits E e.room i (raw σ H) := fun _ _ _ _ d₀ t => h₁ d₀ (k.view.maps d₀ t)
  let y₀ := r.maps (.refl _) u₀
  let y₁ := k.view.maps (.refl _) y₀
  let y₂ := j.view.maps (.refl _) u₀
  let hxy := s.sameAt tp x₀ y₀ eq.rev
  let hy : Has E H (atW σ (atW π α)) := hx.byEq hxy
  let hu := h₂ (.refl _) y₁ y₂ (η₀.backward (.refl _) u₀) hy
  let ty := o₁.available (.refl _) b k q₀
  let by' := bx.byEq (s.sameAt ty x₀ y₀ eq.rev)
  let bu := o₁.slice (.refl _) b k q₀ zz r j η₀ p₀ ins u₀ by'
  let u₁ := answer (.refl _) u₀ hu bu
  exact (r.reflect (.refl _) u₀ u₁).byEq (s.sameAt s.stops y₀ x₀ eq)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! A small family of individually admissible requests has a common reply when
refusals can be recovered along open maps. The check assumes neither choice nor
decidability of proof existence. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

open VTree Menu
variable {B₀ : Refusals X} {e : Field X} {q : Obj X}

theorem Recoverable.refund (b : Recoverable E i a A B₀) (u : Fits E a.room i H)
    (v : Travels E a.room H) : Refund E i a A (resolve H B₀) := by
  intro Y L m e θ q j e₀ t q₀ p
  intro Z K n x k x₀ h z
  let g := b.moves j e₀ t q₀
  refine p k x₀ ?_
  intro T F o' y l y₀ w c
  let m₂ := k.comp l
  let m₃ := j.comp m₂
  let nx := t.view.maps m₂ (x₀.pull l)
  let ny := t.view.maps m₂ y₀
  let r₀ := t.view.future m₂ (x₀.pull l) y₀ w
  let a₀ := v m₃ nx ny r₀ (h.pull l)
  let bv := g m₂ (x₀.pull l) y₀ w (z.pull l)
  have by₀ : Has F (B₀ (m ∘ (n ∘ o')) (e.to (n ∘ o')) (θ ∘ n ∘ o')
      (q ∘ n ∘ o')) y := by
    rw [b.compatible (m:=m) (d:=e) (π:=θ) (x:=q) (n ∘ o')]
    exact bv
  exact (b.pull m₃).settle (u.pull m₃) (v.pull m₃)
    (e₀.pull m₂) (t.pull m₂) (q₀.pull m₂) y₀ a₀ by₀ c

abbrev Lists (X : Type) :=
  ∀ {Y : Type}, (Y → X) → Obj Y → Field Y → Place.Row Y → Obj Y → Place.Row Y

def report (B : Lists X) (m : Y → X) (j : Obj Y) : Refusals Y :=
  fun n => B (m ∘ n) (j ∘ n)

def posting (h : Grid X) (B : Lists X) : Rate X :=
  fun L m j => resolve (right (h ∘ m) j) (report B m j) L id

structure Payable (E : Base X) (i : Nat) (a : Field X) (A I : Obj X)
    (h : Grid X) (B : Lists X) : Prop where
  condition : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) → Fits L (a.room.to m) i (right (h ∘ m) j) ∧
      Travels L (a.room.to m) (right (h ∘ m) j) ∧
      Recoverable L i (a.to m) (A ∘ m) (report B m j)

theorem Payable.reusable {B : Lists X} (p : Payable E i a A I G B) :
    Reusable E i a A I (posting G B) := by
  intro Y L m j r₀ j₀
  obtain ⟨u,v,s₀⟩ := p.condition r₀ j₀
  exact s₀.refund u v

end AddressClosure
end Place

end Annotated.Layered.Mahlo

end

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Express agreement of readings along two paths as a predicate suitable for
induction on names. -/
variable {σ : Place.Row X} (u : View E i i M N π) (v : View E i i M N σ)
    (p : AddressClosure.Parallel E M N π σ) (x₀ : TermAt E x (localNames i M))

structure Twin (E : Base X) (i : Nat) (M N : Room X) (π σ : Place.Row X) (x : Obj X) : Prop where
  holds : Kept E N N (Place.direct X) i i (meaning i M N π x) (meaning i M N σ x)

def comparing (i : Nat) (M N : Room X) (π σ : Place.Row X) : Property X := fun L m y =>
  Twin L i (M.to m) (N.to m) (π ∘ m) (σ ∘ m) y

include u v x₀
theorem comparison [Deep i] :
    Say E (i+1) (fun L m => comparing i M N π σ L m (x ∘ m)) := by
  refine (sayKept (View.idAt u.target) (fixed (along u) x₀) (fixed (along v) x₀)).congr ?_
  intro Y L m r
  unfold remains
  rw [move,move]
  exact ⟨fun h => ⟨h⟩,fun h => h.holds⟩

include p in
theorem twinLights [Deep i] :
    Moves E N N (Place.direct _) i i i (Ix i (family i M.pt) x)
      (lantern i (family i M.pt) (forwards N π (words i M)) x)
      (lantern i (family i M.pt) (forwards N σ (words i M)) x) := by
  refine ⟨size (famTy u.source.points) x₀,?_⟩
  intro Y L m a r a₀
  let g := u.pull r
  have h := ((localWords g.source).lights (x₀.pull r)).part a₀
  have k := parallelLight g (v.pull r) (p.pull r) h
  rw [← lanternAt,← lanternAt] at k
  exact k

end

section
variable {σ : Place.Row X}

section
/-! The two interpretations of one name share a cover at the current level. -/
theorem twinsAt [Deep i] (u : View E i i M N π) (v : View E i i M N σ)
    (p : AddressClosure.Parallel E M N π σ) (x₀ : TermAt E x (localNames i M))
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
      TermAt L a (Ix i (family i M.pt) x ∘ m) →
      comparing i M N π σ L m (below i (family i (M.to m).pt) (x ∘ m) a)) :
    comparing i M N π σ E id x := by
  constructor
  refine connect (along u) (along v) (View.idAt u.target) x₀
    (twinLights u v p x₀) ⟨size (famTy u.source.points) x₀,?_⟩
    (u.target.coverList (issued (along u) x₀))
  intro Y L m a r h
  rw [hiMove,hiMove,valueMove,valueMove]
  exact (b r h).holds

end

section
/-! Pointwise mutual reachability of two projections gives equivalent readings of
every local guard formula. -/
theorem parallelMeaning [Deep i] (u : View E i i M N π) (v : View E i i M N σ)
    (p : AddressClosure.Parallel E M N π σ) (x₀ : TermAt E x (localNames i M)) :
    Equivalent E N (meaning i M N π x) (meaning i M N σ x) := by
  let l := famTy u.source.points
  have c : Say (names l).bind (i+1) (asks (comparing i M N π σ)) :=
    comparison (u.pull (names l).drop) (v.pull (names l).drop) (names l).var
  have e : comparing i M N π σ E id x := by
    refine infer (T := comparing i M N π σ) l c x₀ ?_
    intro Y L m y r y₀ b
    exact twinsAt (u.pull r) (v.pull r) (p.pull r) y₀ b
  exact directEq u.target e.holds

end

end

section
/-! First represent a projection by an object function, then recover the original
projection by pointwise mutual reachability. -/
variable {σ τ : Place.Row X} {R : Room X}

theorem onParallel [Deep i] (u : View E i i M N π) (v : View E i i N R σ)
    (t : View E i i N R τ) (h : AddressClosure.Parallel E N R σ τ)
    (x₀ : TermAt E x (localNames i M))
    (e : Kept E N R σ i i (meaning i M N π x) (meaning i M R (Place.raw σ π) x)) :
    Kept E N R τ i i (meaning i M N π x) (meaning i M R (Place.raw τ π) x) := by
  let y := u.compose t
  have b := parallelMeaning (u.compose v) y (h.aim u v.maps t.maps) x₀
  have a := parallelRow v t h e.before
  refine ⟨e.before,fixed (along y) x₀,?_⟩
  intro Y L m w r w₀
  exact (a r w₀).symm.trans ((e.agrees r w₀).trans (b r w₀))

open AddressClosure
theorem uncode [Deep i] {a d : Field X} (u : View E i i M a.room π)
    (v : Projection E i a d σ) (x₀ : TermAt E x (localNames i M))
    (e : Kept E a.room d.room (via a d (graph a.room d.room σ)) i i (meaning i M a.room π x)
      (meaning i M d.room (Place.raw (via a d (graph a.room d.room σ)) π) x)) :
    Kept E a.room d.room σ i i (meaning i M a.room π x)
      (meaning i M d.room (Place.raw σ π) x) := by
  let w := v.asLink.obeys.view
  let p := eqPass v.src.site w.maps v.view.maps (expandGraph v.src.site v.dst.site v.view.maps)
  exact onParallel u w v.view p x₀ e

end

section
/-! Fix the guard before registration. Along every later projection preserving that
small table, the new reading agrees with the original formula. -/
open AddressClosure

theorem register [Deep i] (u : View E i i M N π) (x₀ : TermAt E x (localNames i M)) :
    ∃ c : Cases X, Registry E i N c ∧ Founded E N c ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y},
      Arrow L E m → Ground L i d → View L i i (N.to m) d.room σ →
      Carry L d.room (c.to m) d.cases σ →
      Kept L (N.to m) d.room σ i i
        (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m))
        (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (x ∘ m)) := by
  obtain ⟨z,t,h⟩ := support u x₀
  let j := order u.target t
  refine ⟨tests i N z,j.quoted,j.dense,?_⟩
  intro Y L m d σ r g v k
  let p : Projection L i ((stage i N z).to m) d σ := ⟨j.pull r,g.toInOrder,v,k⟩
  exact uncode (u.pull r) p (x₀.pull r) (h r g p.asLink)

end

end Mahlo.VTree.Guard
end Annotated.Layered

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}
namespace AddressClosure
open VTree Guard
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

section
/-! An open map lifts any given dense small table to a successor. A positive reply for
a guard can therefore be recovered at corresponding points along the map. -/
omit [Recipes] [WithTrees] in
theorem OpenMap.adopt [Layered.Fits i] {c : Cases X} (p₀ : OpenMap E i M N π)
    (d₀ : MarkedRoom E i N) (k : Registry E i M c) (l : Founded E M c) :
    ∃ r, Ground E i ⟨N,r⟩ ∧ Carry E N c r π := by
  have b₀ : Bank E i N (liftCases c π) := by
    refine ⟨p₀.target,⟨k.bearing,fun u v w => k.prices u v (p₀.maps u w)⟩,?_⟩
    intro Y L m j x u j₀ x₀ h
    exact p₀.finish u x₀ (l u j₀ (p₀.maps u x₀)
      ((p₀.pull u).deny ((k.pull u).fits j₀) x₀ h))
  obtain ⟨r,h,t₀,s⟩ := b₀.signed
  refine ⟨_,⟨h.order,d₀,t₀⟩,?_⟩
  intro Y L m j u j₀
  obtain ⟨g,v,z⟩ := s u j₀
  exact ⟨_,v,fun j w => z j w⟩

theorem OpenMap.keeps [Deep i] (p₀ : OpenMap E i M N π) (d₀ : MarkedRoom E i N)
    (u₀ : View E i i S M σ) (t₀ : TermAt E t (localNames i S)) :
    Kept E M N π i i (Guard.meaning i S M σ t) (Guard.meaning i S N (Place.raw π σ) t) := by
  obtain ⟨c,k,l,d⟩ := Guard.register u₀ t₀
  obtain ⟨r,v,w⟩ := p₀.adopt d₀ k l
  exact d (GeneralIIR.Tight.Section.Arrow.refl _) v p₀.toView w

theorem OpenMap.lifts [Deep i] (p₀ : OpenMap E i M N π) (d₀ : MarkedRoom E i N)
    (u₀ : View E i i S M σ) (v₀ : View E i i S N τ)
    (k : Parallel E S N τ (Place.raw π σ)) (t₀ : TermAt E t (localNames i S))
    (w₀ : Here E N w) (h : Has E (Guard.meaning i S M σ t) (atW π w)) :
    Has E (Guard.meaning i S N τ t) w := by
  let z := (p₀.keeps d₀ u₀ t₀).liftAt p₀.toView w₀ h
  exact (Guard.parallelMeaning v₀ (u₀.compose p₀.toView) k t₀ (GeneralIIR.Tight.Section.Arrow.refl _) w₀).mpr z

end

namespace Registering
open Menu

section
/-! Interpret refusal of a list along any projection between small fields. Each entry
may be replaced by a judgementally equal old entry without assuming decidable equality
of candidates. -/
def tests (i : Nat) (M N : Room X) (π : Row X) :=
  Guard.values i (family i M.pt) N (forwards N π (words i M))

def question (i : Nat) (M : Room X) (A : Obj X) :=
  line A (localNames i M)

def survey (i : Nat) (M N : Room X) (π : Row X) (A f p : Obj X) :=
  hi (hi (tests i M N π) A (localNames i M) f) (classOf i A p) A (guardAt i A p)

def reject (i : Nat) (M N : Room X) (π : Row X) (A f p : Obj X) :=
  Place.gather (classOf i A p) (denied N (survey i M N π A f p))

omit [Book] [WithTrees] in
theorem moveTests (i : Nat) (M N : Room X) (π : Row X) (m : Y → X) :
    tests i M N π ∘ m = tests i (M.to m) (N.to m) (π ∘ m) := by
  unfold tests
  rw [Guard.valueMove]
  rfl

omit [Book] [WithTrees] in
theorem moveSurvey (i : Nat) (M N : Room X) (π : Row X) (A f p : Obj X) (m : Y → X) :
    survey i M N π A f p ∘ m =
      survey i (M.to m) (N.to m) (π ∘ m) (A ∘ m) (f ∘ m) (p ∘ m) := by
  unfold survey
  rw [Guard.hiMove,Guard.hiMove,moveTests]
  rfl

omit [Book] [WithTrees] in
theorem moveReject (i : Nat) (M N : Room X) (π : Row X) (A f p : Obj X) (m : Y → X) :
    reject i M N π A f p ∘ m =
      reject i (M.to m) (N.to m) (π ∘ m) (A ∘ m) (f ∘ m) (p ∘ m) := by
  unfold reject
  rw [← moveSurvey]
  rfl

variable (b₀ : View E i i M N π) (k : Form E A (i+1)) (r : TermAt E f (question i M A))
  (s : Ready E i A p)
include b₀ k r s

theorem whole [Deep i] : Batch E N i i (classOf i A p) (survey i M N π A f p) :=
  ⟨arity k s,fun j v₀ => (Guard.read b₀).light j
    (use (k.wk j) ((Guard.read b₀).syntaxTy.wk j) (r.pull j)
      (itemAt (k.wk j) (s.pull j) v₀))⟩

theorem negativeRows [Deep i] : Batch E N i i (classOf i A p) (denied N (survey i M N π A f p)) := by
  have l := (whole b₀ k r s).stops b₀.target
  rw [Nat.max_self] at l
  exact l

theorem valid [Deep i] : Fixed E N i (reject i M N π A f p) := by
  have l := (negativeRows b₀ k r s).valid b₀.target
  rw [Nat.max_self] at l
  exact l

theorem take [Deep i] (w₀ : Here E N w) (v : Has E (reject i M N π A f p) w)
    (x₀ : TermAt E x (classOf i A p)) :
    Has E (Place.no N (Guard.meaning i M N π (call A (localNames i M) f (item i A p x)))) w :=
  (negativeRows b₀ k r s).apply w₀ v x₀

theorem introduce [Deep i] (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
      Arrow L E m → TermAt L x (classOf i A p ∘ m) →
      Has L (Place.no (N.to m) (Guard.meaning i (M.to m) (N.to m) (π ∘ m)
        (call (A ∘ m) (localNames i M ∘ m) (f ∘ m) (item i (A ∘ m) (p ∘ m) x)))) (w ∘ m)) :
    Has E (reject i M N π A f p) w := by
  refine (negativeRows b₀ k r s).bring w₀ ?_
  intro Y L m x j x₀
  change Has L (Place.no (N.to m) (Place.right (survey i M N π A f p ∘ m) x)) _
  rw [moveSurvey]
  exact h j x₀

end

section
/-! Transfer refusal along judgemental equality of candidates and then along an open
projection and mutually reachable source points. Refusal of the larger list suffices
for each entry selected from it. -/
theorem change [Deep i] (k : View E i i M N σ)
    (h : TermAt E x (localNames i M)) (q₀ : TermAt E y (localNames i M))
    (u : EqAt E x y (localNames i M)) (v₀ : Here E N w) :
    Has E (Place.no N (Guard.meaning i M N σ x)) w ↔
    Has E (Place.no N (Guard.meaning i M N σ y)) w := by
  let z := Guard.read k
  refine k.target.exchange (z.light (GeneralIIR.Tight.Section.Arrow.refl _) h).typed
    (z.light (GeneralIIR.Tight.Section.Arrow.refl _) q₀).typed v₀ ?_
  intro Y L m v r v₁
  let e₀ := (z.pull r).guardEq (h.pull r) (q₀.pull r) (u.pull r) v₁
  exact ⟨fun l => l.byEq e₀,fun l => l.byEq e₀.rev⟩

theorem lift [Deep i] (q₀ : View E i i S M σ) (p₀ : OpenMap E i M N π)
    (d₀ : MarkedRoom E i N)
    (t₀ : View E i i S N τ) (h : Parallel E S N τ (Place.raw π σ))
    (r : TermAt E x (localNames i S)) (w₀ : Here E N w)
    (v : Has E (Place.no M (Guard.meaning i S M σ x)) (atW π w)) :
    Has E (Place.no N (Guard.meaning i S N τ x)) w := by
  let a₀ := Guard.litAlong q₀
  let g := Guard.negateAt (Guard.along q₀).syntaxTy a₀.typed r
  let t := (Guard.negative (Guard.along q₀) a₀ r (p₀.maps (GeneralIIR.Tight.Section.Arrow.refl _) w₀)).mpr v
  exact (Guard.negative (Guard.along t₀) (Guard.litAlong t₀) r w₀).mp
    (p₀.lifts d₀ q₀ t₀ h g w₀ t)

theorem prior [Deep i] (b₀ : View E i i S M σ)
    (k : Form E A (i+1)) (r : TermAt E f (question i S A))
    (s : Ready E i A p) (u : Ready E i A q) (incl : Includes E i A p q)
    (w₀ : Here E M w) (v : Has E (reject i S M σ A f q) w)
    (x₀ : TermAt E x (classOf i A p)) :
    Has E (Place.no M (Guard.meaning i S M σ (call A (localNames i S) f (item i A p x)))) w := by
  obtain ⟨y,y₀,h⟩ := incl (GeneralIIR.Tight.Section.Arrow.refl _) x₀
  let l := (Guard.read b₀).syntaxTy
  exact (change b₀ (use k l r (itemAt k s x₀)) (use k l r (itemAt k u y₀))
    (arrowEq k l r.same (itemAt k s x₀) h) w₀).mpr (take b₀ k r u w₀ v y₀)

theorem restrictMenu [Deep i] (s₀ : View E i i S M σ)
    (p₀ : OpenMap E i M N π) (d₀ : MarkedRoom E i N)
    (t₀ : View E i i S N τ) (h : Parallel E S N τ (Place.raw π σ))
    (k : Form E A (i+1)) (r : TermAt E f (question i S A))
    (s : Ready E i A p) (u : Ready E i A q) (incl : Includes E i A p q)
    (w₀ : Here E N w) (v : Has E (reject i S M σ A f q) (atW π w)) :
    Has E (reject i S N τ A f p) w := by
  refine introduce t₀ k r s w₀ ?_
  intro Z K n z e₀ z₀
  have c := v.pull e₀
  change Has K (reject i S M σ A f q ∘ n) _ at c
  rw [moveReject] at c
  let vx := prior (s₀.pull e₀) (k.wk e₀) (r.pull e₀) (s.pull e₀) (u.pull e₀)
    (incl.pull e₀) (p₀.maps e₀ (w₀.pull e₀)) c z₀
  let b := use (k.wk e₀) ((Guard.read t₀).syntaxTy.wk e₀) (r.pull e₀)
    (itemAt (k.wk e₀) (s.pull e₀) z₀)
  exact lift (s₀.pull e₀) (p₀.pull e₀) (d₀.pull e₀)
    (t₀.pull e₀) (h.pull e₀) b (w₀.pull e₀) vx

end

section
/-! Prove in the object calculus that refusals can be recovered along open maps. Each
task may ask a different formula, and the original field may retain a projection to a
further base. -/
def checks (i : Nat) (S : Room X) (π : Row X) (A f : Obj X) : Refusals X :=
  fun m d σ p => reject i (S.to m) d.room (Place.raw σ (π ∘ m)) (A ∘ m) (f ∘ m) p

def submit (i : Nat) (S : Room X) (π : Row X) (H : Row X) (A f : Obj X) : Review X :=
  resolve H (checks i S π A f)

theorem basis [Deep i] (s : View E i i S a.room π) (k : Form E A (i+1))
    (h : TermAt E f (question i S A)) :
    Recoverable E i a A (checks i S π A f) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro Y L m b l q r _ p q₀
    exact (valid ((s.pull r).compose p.view) (k.wk r) (h.pull r) q₀).typed
  · intro Y Z m b l q n
    exact (moveReject i (S.to m) b.room (Place.raw l (π ∘ m)) (A ∘ m) (f ∘ m) q n).symm
  · intro Y L m b l q r _ p q₀
    exact (valid ((s.pull r).compose p.view) (k.wk r) (h.pull r) q₀).move
  · intro Y L m b d θ ρ η q p u r _ v q₀ d₀ o j v₁ p₀ inc u₀
    let b₀ := s.pull r
    have cp : MapTo L (a.room.to m) d.room (Place.raw ρ θ) :=
      fun t z => v.view.maps t (o.maps t z)
    exact restrictMenu (b₀.compose v.view) o d₀.name (b₀.compose j.view)
      (v₁.aim b₀ j.view.maps cp) (k.wk r) (h.pull r) p₀ q₀ inc u₀

def jobs (i : Nat) (S : Room X) (π : Row X) (I A f : Obj X) : Lists X :=
  fun m u d σ q => reject i (S.to m) d.room (Place.raw σ (π ∘ m))
    (A ∘ m) (call (I ∘ m) (question i S A ∘ m) (f ∘ m) u) q

def assignments (i : Nat) (S : Room X) (π : Row X) (G : Grid X) (I A f : Obj X) : Rate X :=
  posting G (jobs i S π I A f)

theorem askAt [Deep i] (s : View E i i S a.room π) (k : Form E A (i+1)) (z : InOrder E i a)
    (h : TermAt E f (question i S A)) (u : Fits E a.room i H) :
    Say E (i+1) (due i a A (submit i S π H A f)) :=
  canResolve z k u (basis s k h).toHandles

theorem payable [Deep i] (s : View E i i S a.room π) (k : Form E A (i+1)) (t₀ : Form E I i)
    (h : TermAt E f (line I (question i S A)))
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
      Arrow L E m → TermAt L j (I ∘ m) → Fits L (a.room.to m) i (right (G ∘ m) j) ∧
        Travels L (a.room.to m) (right (G ∘ m) j)) :
    Payable E i a A I G (jobs i S π I A f) := by
  constructor
  intro Y L m j r j₀
  let b := (funSpace k (names (famTy s.source.points))).level (Nat.max_self _)
  have g : TermAt L (call (I ∘ m) (question i S A ∘ m) (f ∘ m) j) (question i (S.to m) (A ∘ m)) :=
    use (t₀.wk r) (b.wk r) (h.pull r) j₀
  refine ⟨(u r j₀).1,(u r j₀).2,?_⟩
  change Recoverable L i (a.to m) (A ∘ m)
    (checks i (S.to m) (π ∘ m) (A ∘ m) (call (I ∘ m) (question i S A ∘ m) (f ∘ m) j))
  exact basis (a:=a.to m) (s.pull r) (k.wk r) g

end

end Registering

end AddressClosure
end Place
end Annotated.Layered.Mahlo
