module

public import IIR.ReflectionTruth.Transitivity

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered

/-! An external combination requires registration of each entry. The resulting width
need not itself be registered in the original small domain. -/
namespace Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j : Nat}
variable {A B C u v w x y z f g b : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
namespace LocalFields
variable {R : Rate X} {W D V T F : Obj X}
  {d₀ : Field (X × Word)} {o : Obj (X × Word)} {s : Twin X} {p₀ : Family X}

structure Entries (E : Base X) (i : Nat) (W D A p : Obj X) : Prop where
  typed : Ready E i A p
  slots : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (classOf i A p ∘ m) →
      Hull.Has L (A ∘ m) (W ∘ m) (D ∘ m) (item i (A ∘ m) (p ∘ m) x)

theorem Entries.pull (u : Entries E i W D A p) (r : Arrow L E m) :
    Entries L i (W ∘ m) (D ∘ m) (A ∘ m) (p ∘ m) :=
  ⟨u.typed.pull r,fun j => u.slots (r.comp j)⟩

end LocalFields
end AddressClosure
end Place
end Mahlo

namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}

section
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Word)}
open AddressClosure.LocalFields
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}

section
/-! Refusing the new request and the old request on the same list suffices to refuse
their disjunction. -/
theorem rejectJoint [Deep i] (s : View E i i M N π) (b : Form E I j)
    (v : TermAt E f (line I (queries i M))) (h : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : Ready E i (candidates i M) y) (w₀ : Here E N w)
    (z : Has E (reject i M N π (candidates i M) (call I (queries i M) f x) y) w)
    (r : Has E (reject i M N π (candidates i M) g y) w) :
    Has E (reject i M N π (candidates i M) (call I (queries i M) (extended i M I f g) x) y) w := by
  let k := (read s).namesTy
  let u := use b (queryType s.source) (extendedAt s b v h) x₀
  refine Registering.introduce s k u y₀ w₀ ?_
  intro Y L m l q l₀
  let t := s.pull q
  let y₁ := y₀.pull q
  have z₁ : Has L (reject i M N π (candidates i M) (call I (queries i M) f x) y ∘ m) (w ∘ m) := z.pull q
  have r₁ : Has L (reject i M N π (candidates i M) g y ∘ m) (w ∘ m) := r.pull q
  rw [moveReject,actMove] at z₁
  rw [moveReject] at r₁
  rw [actMove,extendMove]
  apply (extendedRefusal t (b.wk q) (v.pull q) (h.pull q) (x₀.pull q)
    (itemAt (k.wk q) y₁ l₀) (w₀.pull q)).mpr
  exact ⟨Registering.take t (k.wk q) (use (b.wk q) (queryType t.source) (v.pull q) (x₀.pull q))
    y₁ (w₀.pull q) z₁ l₀, Registering.take t (k.wk q) (h.pull q) y₁ (w₀.pull q) r₁ l₀⟩

end

section
/-! Under refusal of the previous pending request, the individual replies give a
relative witness for the current question on that same list. -/
def takeSome (i : Nat) (M : Room X) (f y : Obj X) := Guard.accepted i M (candidates i M) f y

omit [Book] [WithTrees] in
theorem takeMove (i : Nat) (M : Room X) (f y : Obj X) (m : Y → X) :
    takeSome i M f y ∘ m = takeSome i (M.to m) (f ∘ m) (y ∘ m) := rfl

theorem takeAt [Deep i] (s : View E i i M N π) (h : TermAt E f (queries i M))
    (k : Ready E i (candidates i M) y) :
    TermAt E (takeSome i M f y) (localNames i M) :=
  acceptedTyped s.source (read s).namesTy h k

theorem Ticket.accept [Deep i] (t : Ticket E i M d π H (call I (queries i M) (extended i M I f g) x) y)
    (s : View E i i M d.room π) (b : Form E I j)
    (v : TermAt E f (line I (queries i M))) (h : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : Ready E i (candidates i M) y)
    (l : Travels E d.room H) :
    Condition E i M d π H g y (takeSome i M (call I (queries i M) f x) y) := by
  intro Y L m u σ w r u₀ p w₀ c e₀
  let U := (s.pull r).compose p.view
  let k := Registering.valid U (Guard.read U).namesTy (h.pull r) (y₀.pull r)
  let a₀ := use (b.wk r) (queryType U.source) (v.pull r) (x₀.pull r)
  rw [takeMove,actMove]
  apply (acceptedTruth U (Guard.read U).namesTy a₀ (y₀.pull r) w₀).mpr
  apply u₀.site.dismiss (Registering.valid U (Guard.read U).namesTy a₀ (y₀.pull r)).typed w₀
  intro Z K n z r₀ z₀ w₁ t₀
  let j₀ := r.comp r₀
  have b₀ := k.move r₀ (w₀.pull r₀) z₀ w₁ (e₀.pull r₀)
  rw [moveReject] at b₀
  have c₀ := l j₀ (p.view.maps r₀ (w₀.pull r₀)) (p.view.maps r₀ z₀)
    (p.view.future r₀ (w₀.pull r₀) z₀ w₁) (c.pull r₀)
  rw [moveReject,actMove] at t₀
  apply t j₀ (u₀.pull r₀) (p.pull r₀) z₀ c₀
  rw [actMove,extendMove]
  exact rejectJoint (U.pull r₀) (b.wk j₀) (v.pull j₀) (h.pull j₀) (x₀.pull j₀)
    (y₀.pull j₀) z₀ t₀ b₀

end

end Outer

end

section
/-! Express in the original language that each input has a solution on the list. The
input list may be wider than any internal width already registered in the domain. -/
variable {i : Nat} {F I x y a f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Word)}
open AddressClosure.LocalFields
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}

def roster (i : Nat) (M : Room X) (W A f y : Obj X) :=
  funOf W (localNames i M) (takeSome i (M.to Prod.fst) (call (next (candidates i M)) (next (queries i M)) (next f) (call (next W) (next (candidates i M)) (next A) Prod.snd)) (next y))

def serves (i : Nat) (M : Room X) (W A f y : Obj X) :=
  everyName i M W (roster i M W A f y)

omit [Book] [WithTrees] in
theorem rosterMove (i : Nat) (M : Room X) (W A f y : Obj X) (m : Y → X) :
    roster i M W A f y ∘ m = roster i (M.to m) (W ∘ m) (A ∘ m) (f ∘ m) (y ∘ m) := rfl

omit [Book] [WithTrees] in
theorem servesMove (i : Nat) (M : Room X) (W A f y : Obj X) (m : Y → X) :
    serves i M W A f y ∘ m = serves i (M.to m) (W ∘ m) (A ∘ m) (f ∘ m) (y ∘ m) := rfl

variable (s : View E i i M N π) (b : Form E W i)
    (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Ready E i (candidates i M) y)
include s b v h y₀

theorem rosterAt [Deep i] : TermAt E (roster i M W A f y) (line W (localNames i M)) := by
  let a₀ := (read s).namesTy.wk b.drop
  let v₀ := use (b.wk b.drop) a₀ (v.pull b.drop) b.var
  let u := use a₀ ((queryType s.source).wk b.drop) (h.pull b.drop) v₀
  exact funLam b (localWords s.source).namesTy (takeAt (s.pull b.drop) u (y₀.pull b.drop))

theorem servesAt [Deep i] : TermAt E (serves i M W A f y) (localNames i M) :=
  everyTyped s b (rosterAt s b v h y₀)

theorem rosterBeta [Deep i] (x₀ : TermAt E x W) :
    EqAt E (call W (localNames i M) (roster i M W A f y) x) (takeSome i M (call (candidates i M) (queries i M) f (call W (candidates i M) A x)) y) (localNames i M) := by
  let a₀ := (read s).namesTy.wk b.drop
  let v₀ := use (b.wk b.drop) a₀ (v.pull b.drop) b.var
  let u := use a₀ ((queryType s.source).wk b.drop) (h.pull b.drop) v₀
  exact Script.beta b ((localWords s.source).namesTy.wk b.drop)
    (takeAt (s.pull b.drop) u (y₀.pull b.drop)) x₀

end Outer

end

section
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Word)}
open AddressClosure.LocalFields
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}

section
/-! A list available in every new context turns separate external replies into a
single universal guard. -/
def Owed (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (W A f g y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (W ∘ m) →
    Ticket L i (M.to m) (d.to m) (π ∘ m) (H ∘ m)
      (call (candidates i M ∘ m) (queries i M ∘ m) (extended i (M.to m) (candidates i M ∘ m) (f ∘ m) (g ∘ m)) (call (W ∘ m) (candidates i M ∘ m) (A ∘ m) x)) (y ∘ m)

theorem Condition.recode [Deep i] (c : Condition E i M d π H f x y)
    (s : View E i i M d.room π)
    (y₀ : TermAt E y (localNames i M)) (z₀ : TermAt E z (localNames i M))
    (h : EqAt E z y (localNames i M)) :
    Condition E i M d π H f x z := by
  intro Y L m u σ w r u₀ j w₀ a₁ b₁
  let V := (s.pull r).compose j.view
  exact (((original V (y₀.pull r)).recode (along V) (z₀.pull r) (h.pull r)).atPoint w₀).mpr
    (c r u₀ j w₀ a₁ b₁)

theorem Owed.one [Deep i] (t : Owed E i M d π H W A f g y)
    (s : View E i i M d.room π) (b : Form E W i)
    (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M))) (g₀ : TermAt E g (queries i M))
    (y₀ : Ready E i (candidates i M) y) (l : Travels E d.room H) (x₀ : TermAt E x W) :
    Condition E i M d π H g y (call W (localNames i M) (roster i M W A f y) x) := by
  let e := (read s).namesTy
  let d₁ := use b e v x₀
  let d₂ := use e (queryType s.source) h d₁
  let f₁ := use b (localWords s.source).namesTy (rosterAt s b v h y₀) x₀
  intro Y L m u σ w r
  exact Condition.recode (Ticket.accept (t (.refl E) x₀) s e h g₀ d₁ y₀ l) s
    (takeAt s d₂ y₀) f₁ (rosterBeta s b v h y₀ x₀) r

omit [WithTrees] in
theorem Owed.pull (t : Owed E i M d π H W A f g y) (r : Arrow L E m) :
    Owed L i (M.to m) (d.to m) (π ∘ m) (H ∘ m)
      (W ∘ m) (A ∘ m) (f ∘ m) (g ∘ m) (y ∘ m) :=
  fun j => t (r.comp j)

theorem Owed.full [Deep i] (t : Owed E i M d π H W A f g y)
    (s : View E i i M d.room π) (b : Form E W i)
    (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M))) (g₀ : TermAt E g (queries i M))
    (y₀ : Ready E i (candidates i M) y) (l : Travels E d.room H) :
    Condition E i M d π H g y (serves i M W A f y) := by
  intro Y L m u σ w r u₀ j w₀ q₀ z
  let k := (s.pull r).compose j.view
  rw [servesMove]
  apply assembly k (b.wk r) (rosterAt k (b.wk r) (v.pull r) (h.pull r) (y₀.pull r)) w₀
  intro Z K n x v₀ x₀
  let a₁ := r.comp v₀
  have g₁ : Has K (reject i (M.to m) u.room (Place.raw σ (π ∘ m))
      (candidates i M ∘ m) (g ∘ m) (y ∘ m) ∘ n) (w ∘ n) := z.pull v₀
  rw [moveReject] at g₁
  rw [rosterMove]
  exact Owed.one (Owed.pull t a₁) (s.pull a₁) (b.wk a₁) (v.pull a₁)
    (h.pull a₁) (g₀.pull a₁) (y₀.pull a₁) (l.pull a₁) x₀
    (.refl K) (u₀.pull v₀) (j.pull v₀) (w₀.pull v₀) (q₀.pull v₀) g₁

end

section
/-! The original small field interprets refusal of the entire list as pointwise
negation. Preservation of small universals and negation gives the same interpretation
in the outer field. -/
def counterList (i : Nat) (M : Room X) (I g : Obj X) :=
  everyName i M I (opposites i (family i M.pt) (bright i M) I g)

omit [WithTrees] in
theorem rawRange (s : Sense E i j (Name i F) N D)
    (k : Form E I i) (h : TermAt E g (line I (Name i F))) :
    Model.Range E i j F N D I g (hi D I (Name i F) g) := by
  refine ⟨k,h,?_⟩
  intro Y L m x r x₀
  rw [hiMove]
  exact Model.identity (s.pull r) (use (k.wk r) (s.syntaxTy.wk r) (h.pull r) x₀)

theorem countList [Deep i] (s : Model.Laws E i j (family i M.pt) (bright i M) N D)
    (k : Form E I i) (h : TermAt E g (line I (localNames i M))) (w₀ : Here E N w) :
    Has E (Place.right D (counterList i M I g)) w ↔
      Has E (gather I (denied N (hi D I (localNames i M) g))) w :=
  (((rawRange s.target k h).flip s).all s).atPoint w₀

theorem rawList [Deep i] (s : View E i i M N π)
    (k : Form E I i) (h : TermAt E g (line I (localNames i M))) (w₀ : Here E N w) :
    Has E (meaning i M N π (counterList i M I g)) w ↔
      Has E (meaning i M N π (plainFamily i (family i M.pt) (bright i M) I g)) w := by
  let b := along s
  let u := litAlong s
  exact (countList (Model.original b u) k h w₀).trans (stopRule b u k h w₀).symm

end

section
/-! In the outer field the guard asserting a solution on the list yields relative
existence, ranging over every address on the list. -/
omit [Book] [WithTrees] in
theorem listMove (i : Nat) (M : Room X) (I g : Obj X) (m : Y → X) :
    counterList i M I g ∘ m = counterList i (M.to m) (I ∘ m) (g ∘ m) := rfl

variable [WithComputation]

theorem Interpretation.refused [BottomRoom] [Charged i] [Deep i] (s : Interpretation E i M a π c G)
    (k : Form E I i) (h : TermAt E g (line I (localNames i M))) (w₀ : Here E (c.room i) w)
    (v : Has E (gather I (denied (c.room i) (hi G I (localNames i M) g))) w) :
    Force E i M a π (c.entry w) (plainFamily i (family i M.pt) (bright i M) I g) := by
  let z := s.positions.actual w₀
  let r := Model.outer z.origin.source s
  let t := ((rawRange s.names k h).flip r).all r
  have b : Force E i M a π (c.entry w) (counterList i M I g) :=
    (s.here t.code w₀).mp ((t.atPoint w₀).mpr v)
  apply Force.implies b
  intro Y L m d σ w l _ e w₁ x
  rw [listMove] at x
  rw [familyAlong]
  exact (rawList ((z.origin.pull l).compose e.view) (k.wk l) (h.pull l) w₁).mp x

theorem Interpretation.some [Charged i] [BottomRoom] [Deep i] (s : Interpretation E i M a π c G)
    (h : TermAt E f (queries i M)) (y₀ : Ready E i (candidates i M) y)
    (w₀ : Here E (c.room i) w)
    (t : Force E i M a π (c.entry w) (takeSome i M f y)) :
    Has E (someAt (c.room i) (classOf i (candidates i M) y)
      (hi G (classOf i (candidates i M) y) (localNames i M) (listedAt i M (candidates i M) f y))) w := by
  let k := s.names.namesTy
  let v := s.positions.actual w₀
  let u := arity k y₀
  let l := listedTyped v.origin.source k h y₀
  let z := holdOffAt v.view h y₀
  let d := s.names.guards u l
  have n₀ := (s.invert z w₀).mp ((s.here (takeAt v.view h y₀) w₀).mpr t)
  apply s.names.site.dismiss (d.stops s.names.site).fits w₀
  intro Y L m v r v₀ b g
  apply (s.names.site.pull r).refute (s.names.light r (z.pull r)).typed (w₀.pull r) (n₀.pull r) v₀ b
  apply (s.reads r (z.pull r) v₀).mpr
  have e := (s.pull r).refused (u.wk r) (l.pull r) v₀
  unfold holdOff refusal
  rw [familyAlong]
  intro Z K n t σ r₀
  exact e g r₀

end

section
/-! When eliminating relative existence, recover an address of the witness in the
original domain and the original relation at the very position where the witness was
obtained. -/
variable {R : Place.Matrix X} {D₀ : Obj X}

theorem listEq [Deep i] (s : Interpretation E i M a π c G) (h : TermAt E f (queries i M))
    (y₀ : Ready E i (candidates i M) y) (w₀ : Here E (c.room i) w)
    (x₀ : TermAt E x (classOf i (candidates i M) y))
    (z : Has E (Place.right (hi G (classOf i (candidates i M) y) (localNames i M) (listedAt i M (candidates i M) f y)) x) w) :
    Force E i M a π (c.entry w) (call (candidates i M) (localNames i M) f (item i (candidates i M) y x)) := by
  let k := s.names.namesTy
  let p := (s.positions.actual w₀).origin.source
  let u := use (arity k y₀) s.names.syntaxTy (listedTyped p k h y₀) x₀
  let v := use k s.names.syntaxTy h (itemAt k y₀ x₀)
  apply (s.here v w₀).mp
  exact z.byEq (s.names.guardEq u v (listedBeta p k h y₀ x₀) w₀)

omit [Book] [WithTrees] in
theorem ledgerMove (i : Nat) (M : Room X) (A f y : Obj X) (m : Y → X) :
    listedAt i M A f y ∘ m = listedAt i (M.to m) (A ∘ m) (f ∘ m) (y ∘ m) := rfl

variable [WithComputation]

theorem Interpretation.useSome [BottomRoom] [Charged i] [Deep i] (s : Interpretation E i M a π c G)
    (h : TermAt E f (queries i M)) (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (w₀ : Here E (c.room i) w) (t : Force E i M a π (c.entry w) (takeSome i M f y))
    (q₀ : Fixed E (c.room i) j P)
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x : Obj Y},
      Arrow L E m → Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      TermAt L x (candidates i M ∘ m) → Hull.Has L (candidates i M ∘ m) (W ∘ m) (A ∘ m) x →
      Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry v) (call (candidates i M ∘ m) (localNames i M ∘ m) (f ∘ m) x) →
      Has L (P ∘ m) v) : Has E P w := by
  let k := s.names.namesTy
  let p := (s.positions.actual w₀).origin.source
  let d := s.names.guards (arity k y₀.typed) (listedTyped p k h y₀.typed)
  apply d.obtainSome s.names.site q₀ w₀ (s.some h y₀.typed w₀ t)
  intro Y L m v z r v₀ e z₀ g
  let y₁ := y₀.typed.pull r
  rw [hiMove,ledgerMove] at g
  exact u r v₀ e (itemAt (k.wk r) y₁ z₀) (y₀.slots r z₀)
    (listEq (s.pull r) (h.pull r) y₁ v₀ z₀ g)

end

end Outer

end

end Mahlo.VTree.Guard

end Annotated.Layered
