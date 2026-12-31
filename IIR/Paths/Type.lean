module

public import IIR.Paths.Restriction

@[expose] public section

set_option autoImplicit false

/-! An individual admitted line always falls strictly below the
supremum. In particular the exact program cannot be admitted in
the source theory, even after an external order embedding. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse
variable {C : F 0} {L H : B 2} {k u v x y t d j : Nat} {q : PR 2}

theorem room (a : SetLogic.Pure C) (r : Reliable (Increment.theory C))
    (p : Provable (Increment.theory C) (PR.WF (Algebra.compile L))) :
    ∃ α, α < o (Increment.theory C) ∧ Short (PR.holds (Algebra.compile L)) α := by
  obtain ⟨g,d,l⟩ := Ribbon.fits a r _ (given a p)
  refine ⟨g 0,l 0,fun i => g (ref 0 i),?_,?_⟩
  · intro y x h
    apply d
    apply (Algebra.eval_compile _ _).mpr
    exact (readPlus _ _ _ _).mpr
      ⟨y,0,indexed ..,.inr ⟨x,0,indexed ..,(Algebra.eval_compile _ _).mp h⟩⟩
  · intro x
    apply d
    apply (Algebra.eval_compile _ _).mpr
    exact (readPlus _ _ _ _).mpr ⟨x,0,indexed ..,.inl rfl⟩

theorem space (a : SetLogic.Pure C) (r : Reliable (Increment.theory C))
    (p : Provable (Increment.theory C) (PR.WF q)) :
    ∃ α, α < o (Increment.theory C) ∧ Short (PR.holds q) α := by
  obtain ⟨B,j,g⟩ := Ribbon.column a (Action.compile q)
  obtain ⟨α,h,f,d,l⟩ := room a r j
  refine ⟨α,h,fun i => f (point q i),?_,fun i => l _⟩
  intro y x e
  obtain ⟨b,t,z⟩ := Ribbon.move a p e
  have first := (g x 0 _ (z 0)).choose_spec.choose_spec.2
  have second := (g y b _ (returnEdge _ _ _ t)).choose_spec.choose_spec.2
  change f (locate.eval (args (Action.compile q) y)) < f (locate.eval (args (Action.compile q) x))
  rw [address,address]
  exact lt_trans (d ((Algebra.eval_compile _ _).mpr second))
    (d ((Algebra.eval_compile _ _).mpr first))

theorem noMap (a : SetLogic.Pure C) (r : Reliable (Increment.theory C))
    (p : Provable (Increment.theory C) (PR.WF q)) (f : Nat → Nat)
    (e : ∀ y x, PR.holds (schedule C) y x → PR.holds q (f y) (f x)) : False := by
  obtain ⟨α,h,g,d,l⟩ := space a r p
  have k : Short (PR.holds (schedule C)) α :=
    ⟨fun i => g (f i),fun {y x} u => d (e y x u),fun i => l _⟩
  exact lt_not_ge.mp h (le_trans (floor a (soundLine a r)) (Ribbon.bound k _ _))

theorem escapes (a : SetLogic.Pure C) (r : Reliable (Increment.theory C)) :
    ¬Provable (Increment.theory C) (PR.WF (schedule C)) :=
  fun p => noMap a r p id (fun _ _ h => h)

theorem below (a : SetLogic.Pure C) (r : Reliable (Increment.theory C))
    (p : SetLogic.Ordinal.L (Increment.theory C) q) :
    lineType q p.1 (r _ p) < o (Increment.theory C) := by
  obtain ⟨α,h,s⟩ := space a r p.2
  exact le_lt (Ribbon.bound s _ _) h

end Stratification.FiniteBounds.Scale

/-! The exact line has no distinguished largest point. The reverse
test consequently asks for a starting point for each line position. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse
variable {C : F 0} {L H : B 2} {k u v x y t d j : Nat} {q : PR 2}

def Answers (R S : Nat → Nat → Prop) :=
  ∃ Q : Nat → Nat → Prop, (∀ x, ∃ y, Q x y) ∧ Follows R S Q

variable {R S : Nat → Nat → Prop} {α : Ord}

theorem alongRoute {g : Nat → Ord} (r : Rising S g) (p : Route S u v) : g u < g v := by
  induction p with
  | one e => exact r e
  | more _ e ih => exact lt_trans ih (r e)

theorem smallestResponse (Q : Nat → Nat → Prop) (h : ∀ x, ∃ y, Q x y)
    (g : Nat → Ord) (x : Nat) :
    ∃ y, Q x y ∧ ∀ z, Q x z → g y ≤ g z := by
  suffices ∀ a, (∃ y, Q x y ∧ g y = a) → ∃ y, Q x y ∧ ∀ z, Q x z → g y ≤ g z by
    obtain ⟨y,r⟩ := h x
    exact this _ ⟨y,r,rfl⟩
  intro a
  induction a using SetLogic.Ordinal.wellFounded.induction with
  | h a ih =>
    rintro ⟨y,p,rfl⟩
    by_cases other : ∃ z, Q x z ∧ g z < g y
    · obtain ⟨z,t,e⟩ := other
      exact ih (g z) e ⟨z,t,rfl⟩
    exact ⟨y,p,fun z t => le_of_not_gt (fun e => other ⟨z,t,e⟩)⟩

theorem shrinks (s : Answers R S) (p : Short S α) : Short R α := by
  obtain ⟨Q,h,f⟩ := s
  obtain ⟨g,r,v⟩ := p
  let l := smallestResponse Q h g
  refine ⟨fun x => g (l x).choose,?_,fun _ => v _⟩
  intro y x e
  obtain ⟨z,d,m⟩ := f x _ (l x).choose_spec.1 y e
  exact le_lt ((l y).choose_spec.2 z m) (alongRoute r d)

theorem noAnswer (a : SetLogic.Pure C) (r : Reliable (Increment.theory C))
    (p : Provable (Increment.theory C) (PR.WF q)) :
    ¬ Answers (PR.holds (schedule C)) (PR.holds q) := by
  intro s
  obtain ⟨α,h,m⟩ := space a r p
  exact lt_not_ge.mp h (le_trans (floor a (soundLine a r)) (Ribbon.bound (shrinks s m) _ _))

theorem handles (a : SetLogic.Pure C) (r : Reliable (Increment.theory C))
    (p : Provable (Increment.theory C) (PR.WF q)) :
    Answers (PR.holds q) (PR.holds (schedule C)) := by
  obtain ⟨f,h⟩ := embeds a (soundLine a r) p
  exact ⟨fun x y => f x = y,fun x => ⟨f x,rfl⟩,fun _ _ e y t =>
    ⟨f y,e ▸ Route.one (h _ _ t),rfl⟩⟩

end Stratification.FiniteBounds.Scale

/-! A single explicit strict primitive recursive line of exactly
the finite layer's type. The statement concerns the measured
theories H_m and not an identification with a classical diagram. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.PR SetLogic.Ordinal IIR
open IIR.RecursiveMahlo (add KPM stage)
open Stratification.FiniteBounds.Ribbon

def serial (m : Nat) := schedule (Thin.requirement m)

theorem licensed (m : Nat) : Provable (Intervals.system 3 m) (PR.WF (serial m)) := by
  apply Increment.in_theory (Intervals.pure 3 m)
  intro D M w f u
  have h := Intervals.above 2 m f.kp u
  rw [condition] at h
  exact Browse.realize f (Ribbon.certify f (Increment.funds f (Thin.pure m) h))

theorem nextStage (m : Nat) : Provable (add KPM m) (PR.WF (serial m)) :=
  Intervals.lift (j:=2) (licensed m)

theorem sound (m : Nat) : WellFounded (PR.holds (serial m)) :=
  soundLine (Thin.pure m) (rel m)

theorem strict (m : Nat) : Line.Strict (PR.holds (serial m)) := law _

theorem measure (m : Nat) :
    lineType (serial m) (strict m) (sound m) = o (Thin.theory m) :=
  exactly (Thin.pure m) (sound m)

theorem excluded (m : Nat) : ¬AnyBook m (serial m) :=
  fun u => escapes (Thin.pure m) (rel m) ((steps m _).1 u)

theorem segments (m k : Nat) : supports (Thin.theory m) (serial m) k :=
  support (Thin.pure m) k

noncomputable def value (m : Nat) := lineType (serial m) (strict m) (sound m)

theorem sandwich (m : Nat) : value m < o (stage m) ∧ o (stage m) ≤ value (m+1) := by
  unfold value
  rw [measure,measure]
  exact ⟨(tower m).2,Increment.relation fun _ => thinNext⟩

theorem next (m : Nat) : value m < value (m+1) :=
  lt_of_le (sandwich m).1 (sandwich m).2

theorem cofinal : sup value = o RecursiveMahlo.external := by
  rw [RecursiveMahlo.stages]
  exact le_antisymm
    (sup_le fun m => le_trans (lt_le (sandwich m).1) (le_sup (fun i => o (stage i)) m))
    (sup_le fun m => le_trans (sandwich m).2 (le_sup value (m+1)))

end Stratification.FiniteBounds.Scale

/-! External coordinates j (iterated covers) and m (Mahlo
members). The entire grid consists of actual PR lines. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.PR SetLogic.Ordinal IIR
open IIR.RecursiveMahlo (add KPM KPl stage)
open Stratification.FiniteBounds.Ribbon

def mesh (j m : Nat) := schedule (Intervals.condition j m)

theorem run (j m : Nat) :
    Provable (Intervals.system (j+1) m) (PR.WF (mesh j m)) := by
  apply Increment.in_theory (Intervals.pure _ _) _
  intro D M w f u
  exact Browse.realize f (Ribbon.certify f (Increment.funds f (Intervals.pure j m)
    (Intervals.above j m f.kp u)))

theorem atMember (j m : Nat) : Provable (add KPM m) (PR.WF (mesh j m)) :=
  Intervals.lift (run j m)

theorem linear (j m : Nat) : Line.Strict (PR.holds (mesh j m)) := law _

theorem well (j m : Nat) : WellFounded (PR.holds (mesh j m)) :=
  total (RecursiveMahlo.proof_up (atMember j m))

theorem trust (j m : Nat) : Reliable (Intervals.system j m) :=
  (reliableIff (Intervals.pure j m)).mp (well j m)

theorem deny (j m : Nat) : ¬Provable (Intervals.system j m) (PR.WF (mesh j m)) :=
  escapes (Intervals.pure j m) (trust j m)

noncomputable def heightAt (j m : Nat) := lineType (mesh j m) (linear j m) (well j m)

theorem precise (j m : Nat) : heightAt j m = o (Intervals.system j m) :=
  exactly (Intervals.pure j m) (well j m)

theorem horizontal (j m : Nat) : heightAt j m < heightAt (j+1) m := by
  rw [precise,precise]
  exact Intervals.increase j m

theorem low (m : Nat) : heightAt 0 (m+1) = o (stage m) := by
  rw [precise,Intervals.zero]

theorem intermediate (m : Nat) : heightAt 1 m = o (add KPl m) := by
  rw [precise,Intervals.once]

theorem atTwo (m : Nat) : mesh 2 m = serial m := by
  unfold mesh serial
  rw [condition]

theorem vertical (j m : Nat) : heightAt j m < heightAt 0 (m+1) := by
  rw [precise,low]
  exact lt_of_le (Intervals.bounded j m) (Increment.relation fun _ => RecursiveMahlo.proof_up)

theorem byCounts (j m : Nat) : heightAt 2 m ≤ heightAt (j+2) m := by
  induction j with
  | zero => exact le_refl _
  | succ j h => exact le_trans h (lt_le (horizontal _ _))

theorem verticalSup (j : Nat) :
    sup (heightAt j) = o RecursiveMahlo.external := by
  rw [RecursiveMahlo.stages]
  apply le_antisymm
  · apply sup_le
    intro m
    have e := vertical j m
    rw [low] at e
    exact le_trans (lt_le e) (le_sup (fun i => o (stage i)) m)
  · apply sup_le
    intro m
    rw [← low]
    apply le_trans _ (le_sup (heightAt j) (m+1))
    induction j with
    | zero => exact le_refl _
    | succ i h => exact le_trans h (lt_le (horizontal i (m+1)))

end Stratification.FiniteBounds.Scale
