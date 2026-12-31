module

public import IIR.Bounds.Comparison

@[expose] public section

set_option autoImplicit false

/-! A recoding can depend on the current step. No functional assignment
of representatives, injectivity, decidability or reflection of edges is
required of the simulation. Its target must still be a strict line. -/
namespace Stratification.FiniteBounds
open IIR SetLogic SetLogic.PR SetLogic.Ordinal MahloDomains GeneralIIR
open RecursiveMahlo (stage)
variable {k : Nat} {p q : PR 2}

/-- A point of the target is allowed to choose a new representative
of each incoming source edge after the edge is given. -/
def Tracks (R S : Nat → Nat → Prop) : Prop :=
  ∃ Q : Nat → Nat → Prop, (∃ y, Q 0 y) ∧
    ∀ x y, Q x y → ∀ u, R u x → ∃ v, S v y ∧ Q u v

theorem noStep {R S : Nat → Nat → Prop} (w : WellFounded R)
    (i : Nat → Nat) (b : ∀ y, R (i y) 0)
    (e : ∀ x y, S x y → R (i x) (i y)) : ¬ Tracks R S := by
  rintro ⟨Q,⟨r,u⟩,t⟩
  have g : ∀ x y, Q x y → ¬ R (i y) x := by
    intro x
    induction x using w.induction with
    | h x ih =>
      intro y m l
      obtain ⟨v,a,z⟩ := t x y m _ l
      exact ih _ l v z (e _ _ a)
  exact g 0 r u (b r)

theorem trackOfMap {R S : Nat → Nat → Prop} (f : Nat → Nat)
    (e : ∀ x y, R x y → S (f x) (f y)) : Tracks R S :=
  ⟨fun i j => f i = j, ⟨_,rfl⟩,fun x _ m u h => ⟨_,m ▸ e u x h,rfl⟩⟩

theorem charged (a : L (Thin.theory k) p) :
    ¬Tracks (PR.holds (Thin.line k)) (PR.holds p) := by
  obtain ⟨f,l,_,d⟩ := Increment.contains (Thin.pure k) a.1 a.2
  exact noStep (Thin.separation k).2.1 f (fun x => Increment.top _ _ (l x))
    (fun x y => (d x y).mp)

theorem steps (k : Nat) (q : PR 2) :
    (AnyBook k q → Provable (Thin.theory k) (PR.WF q)) ∧
    (Provable (Thin.theory k) (PR.WF q) → Provable (stage k) (PR.WF q)) ∧
    (Provable (stage k) (PR.WF q) → Provable (Tails.Theory k) (PR.WF q)) ∧
    (Provable (Tails.Theory k) (PR.WF q) → Provable (Thin.theory (k+1)) (PR.WF q)) := by
  refine ⟨fun ⟨_,m,_,a,t⟩ => result m a t,?_,fun h => (Tails.codes k q).mp (Three.wf h),
    fromTails⟩
  intro e
  exact RecursiveMahlo.proof_up (Intervals.lift (j:=1) (k:=k)
    (by rw [Intervals.twice]; exact e))

theorem noRecode (s : Line.Strict (PR.holds p))
    (t : Tracks (PR.holds (Thin.line k)) (PR.holds p)) : ¬AnyBook k p :=
  fun a => charged ⟨s,(steps _ _).1 a⟩ t

theorem noTailsRecode (s : Line.Strict (PR.holds p))
    (t : Tracks (PR.holds (Thin.line (k+1))) (PR.holds p)) :
    ¬Provable (Tails.Theory k) (PR.WF p) :=
  fun a => charged ⟨s,fromTails a⟩ t

end Stratification.FiniteBounds
