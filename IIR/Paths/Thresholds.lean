module

public import IIR.Paths.Type

@[expose] public section

set_option autoImplicit false

/-! Derivations witnessing the exact threshold. Increasing the
number of covers uses the old domains with their own internal KP.
An additional Mahlo member accepts all previous finite cover counts. -/
namespace Stratification.FiniteBounds.Scale
open IIR SetLogic SetLogic.PR SetLogic.Ordinal
open IIR.RecursiveMahlo (add KPM stage)
open IIR.Intervals (system condition)
variable {D : Type} {M : Model D} {j i m n l : Nat} {Γ : Seq l} {q : PR 2}

theorem inherited (k : KPRules M) (e : Extensional M) (j : Nat)
    (h : TrueIn M (Thin.ax (j+1))) : TrueIn M (Thin.ax j) := by
  induction j generalizing D with
  | zero => exact (kp_rules _).mpr k .extAx
  | succ j ih =>
    apply (Increment.read ..).mpr
    intro x
    obtain ⟨y,p,t,r⟩ := (Increment.read ..).mp h x
    exact ⟨y,p,t,(true_domain ..).mp
      (ih ((kp_rules _).mp (Seven.all_KP k e t)) (ext_domain e t.trans)
        ((true_domain ..).mpr r))⟩

theorem addOne (p : SetLogic.Deriv (system i m) Γ) : SetLogic.Deriv (system (i+1) m) Γ := by
  apply p.replace
  intro _ a
  cases a with
  | base c => exact ax_theorem (.base c)
  | step =>
    apply complete_extensional (.base .extAx) (Increment.pure (Intervals.pure _ _)) (Intervals.pure _ _)
    intro D M e h
    have k := Increment.base_kp h
    have s := h .step
    cases m with
    | zero => exact inherited k e i s
    | succ m =>
      change TrueIn M (Thin.ax (i+1)) ∧ TrueIn M (FiniteTarget.sentence m) at s
      exact ⟨inherited k e i s.1,s.2⟩

theorem ascend (t : i ≤ j) (p : SetLogic.Deriv (system i m) Γ) : SetLogic.Deriv (system j m) Γ := by
  induction t with
  | refl => exact p
  | step _ ih => exact addOne ih

theorem accept (t : m < n) (p : Provable (add KPM m) (PR.WF q)) :
    Provable (system j n) (PR.WF q) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ t).elim
  | succ n =>
    have a := (RecursiveMahlo.same_stage m _).mp (RecursiveMahlo.proof_up p)
    apply (FiniteTarget.step (b:=n) (Nat.le_of_lt_succ t) a).replace
    intro _ r
    cases r with
    | base c => exact ax_theorem (.base c)
    | step =>
      apply complete
      intro N h
      exact (show TrueIn N (Thin.ax j) ∧ TrueIn N (FiniteTarget.sentence n) from h .step).2

def earlier (i m j n : Nat) := m < n ∨ m = n ∧ i < j

theorem costs (p : earlier i m j n) : Provable (system j n) (PR.WF (mesh i m)) := by
  rcases p with t|⟨rfl,t⟩
  · exact accept t (atMember i m)
  · exact ascend t (run i m)

theorem pays (p : Provable (system j n) (PR.WF (mesh i m))) : heightAt i m < heightAt j n := by
  rw [precise j n]
  exact below (Intervals.pure j n) (trust j n) (q:=mesh i m) ⟨linear i m,p⟩

theorem necessary (h : heightAt i m < heightAt j n) : earlier i m j n := by
  by_cases t : earlier i m j n
  · exact t
  by_cases r : earlier j n i m
  · exact (lt_not_ge.mp h (lt_le (pays (costs r)))).elim
  unfold earlier at *
  obtain ⟨rfl,rfl⟩ : m = n ∧ i = j := by omega
  exact (irrefl _ h).elim

theorem compare (i m j n : Nat) : heightAt i m < heightAt j n ↔ earlier i m j n :=
  ⟨necessary,fun e => pays (costs e)⟩

theorem iffHigher (i m j n : Nat) :
    Provable (system j n) (PR.WF (mesh i m)) ↔ earlier i m j n :=
  ⟨fun p => necessary (pays p),costs⟩

end Stratification.FiniteBounds.Scale

/-! Read the same comparison in the three familiar base theories
KP, KPl and KPM. The number of Mahlo members beneath the ambient
model is the primary coordinate. -/
namespace Stratification.FiniteBounds.Scale
open IIR SetLogic SetLogic.PR SetLogic.Ordinal
open IIR.RecursiveMahlo (add KPM KPl stage covered pureCovered)
open IIR.Intervals (system condition)
variable {m n l : Nat} {Γ : Seq l}

theorem asStage (m : Nat) :
    SetLogic.Deriv (stage m) Γ ↔ SetLogic.Deriv (system 0 (m+1)) Γ := by
  rw [RecursiveMahlo.same_stage]
  constructor
  · intro h
    apply h.replace
    intro _ a
    cases a with
    | base p => exact ax_theorem (.base p)
    | step =>
      apply complete
      intro N h
      exact (show TrueIn N (Thin.ax 0) ∧ TrueIn N (FiniteTarget.sentence m) from h .step).2
  · intro h
    apply h.replace
    intro _ a
    cases a with
    | base p => exact ax_theorem (.base p)
    | step => exact complete fun _ t => ⟨t (.base .extAx),t .step⟩

theorem asLimit (m : Nat) :
    SetLogic.Deriv (add KPl m) Γ ↔ SetLogic.Deriv (system 1 m) Γ := by
  rw [RecursiveMahlo.covered_iff]
  constructor
  · intro h
    apply h.replace
    intro _ a
    cases a with
    | base p => exact ax_theorem (.base p)
    | step =>
      apply complete_extensional (.base .extAx)
        (Increment.pure (Intervals.pure _ _)) (pureCovered m)
      exact fun _ e t => (Intervals.covers (Increment.base_kp t) e m).mpr (t .step)
  · intro h
    apply h.replace
    intro _ a
    cases a with
    | base p => exact ax_theorem (.base p)
    | step =>
      apply complete_extensional (.base .extAx)
        (Increment.pure (pureCovered m)) (Intervals.pure _ _)
      exact fun _ e t => (Intervals.covers (Increment.base_kp t) e m).mp (t .step)

theorem atStage (j m n : Nat) :
    Provable (stage n) (PR.WF (mesh j m)) ↔ m ≤ n := by
  refine (asStage n).trans ((iffHigher j m 0 (n+1)).trans ?_)
  unfold earlier
  omega

theorem atLimit (j m n : Nat) :
    Provable (add KPl n) (PR.WF (mesh j m)) ↔ m < n ∨ m = n ∧ j = 0 := by
  refine (asLimit n).trans ((iffHigher j m 1 n).trans ?_)
  unfold earlier
  omega

theorem atMahlo (j m n : Nat) :
    Provable (add KPM n) (PR.WF (mesh j m)) ↔ m ≤ n := by
  constructor
  · exact fun p => (atStage j m n).mp (RecursiveMahlo.proof_up p)
  · intro h
    rcases Nat.lt_or_eq_of_le h with l|rfl
    · exact Intervals.lift (j:=0) (accept l (atMember j m))
    · exact atMember j m

theorem noBook (j m : Nat) (b : AnyBook n (mesh j m)) : m < n ∨ m = n ∧ j < 2 := by
  have p := (steps n _).1 b
  rw [← Intervals.twice] at p
  exact (iffHigher j m 2 n).mp p

theorem gap (j m : Nat) :
    (∀ n, Provable (stage n) (PR.WF (mesh j m)) ↔ m ≤ n) ∧
    (∀ n, Provable (add KPl n) (PR.WF (mesh j m)) ↔ m < n ∨ m = n ∧ j = 0) ∧
    (∀ n, Provable (add KPM n) (PR.WF (mesh j m)) ↔ m ≤ n) ∧
    (∀ i n, Provable (system i n) (PR.WF (mesh j m)) ↔ m < n ∨ m = n ∧ j < i) :=
  ⟨atStage _ _,atLimit _ _,atMahlo _ _,iffHigher _ _⟩

end Stratification.FiniteBounds.Scale

/-! The existentially bounded finite computation test can be
read in every numerical view that preserves the indicated PR program.
The previously supplied closed program table need not live there. -/
namespace Stratification.FiniteBounds.Above
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic
variable {D X : Type} {M : Model D} {w a d : D} {n : Nat}
noncomputable section

variable {A : Type} {m : Machine A} {s : Scope D X}
  {v : View m M w} {B : Test.B 4} {k b y x : X → A}

theorem readNamed (u : Seen v s k) (p : Seen v s b)
    (q : Seen v s y) (r : Seen v s x) :
    Seen v s (fun z => Line.edge B v.frame.ops (v.code (k z))
      (v.code (b z)) (v.code (y z)) (v.code (x z))) := by
  let args := fun z => Line.args4 (v.code (k z)) (v.code (b z)) (v.code (y z)) (v.code (x z))
  have names (i : Fin 4) : Named s (fun z => args z i) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · intro Y t π a z r₀; exact u.ok a z r₀
    · intro Y t π a z r₀; exact p.ok a z r₀
    · intro Y t π a z r₀; exact q.ok a z r₀
    · intro Y t π a z r₀; exact r.ok a z r₀
  have h : Named s (fun z => v.frame.arithmetic.run (Algebra.compile B) (args z)) :=
    Named.run v.frame (Algebra.compile B) (v:=args) names
  exact ⟨(Named.equal h (Named.fixed v.frame.ext v.frame.zero)).transport
    (fun z => v.frame.test_ok B (args z))⟩

theorem readBounded (k : A)
    (B : Test.B 4) (v : View m M w) :
    Basic v (fun y x => ∃ b, Line.edge B v.frame.ops
      (v.code k) (v.code b) (v.code y) (v.code x)) := by
  apply Seen.lam
  intro X s π _ y a
  apply Seen.lam
  intro Y t σ h x c
  apply Seen.ex
  exact readNamed (Seen.fixed _ _) (Seen.new _ _) (a.map h).down c.down

variable (f : Frame M w) {h : M.mem w d} (u : Frame (onDomain M d) ⟨w,h⟩)
  (t : Transitive M d)

theorem sameTests (p : Test.B n) (ρ : Fin n → Digits M w) :
    p.eval u.ops (Numeric.down t h ∘ ρ) ↔ p.eval f.ops ρ := by
  have z : u.zero = Numeric.down t h f.zero := sameTerm f u t ρ .zero
  rw [← u.test_ok,← f.test_ok,sameRun f u t,z]
  exact (down_inj t).eq_iff

theorem sameEdges (B : Test.B 4) (k b y x : Digits M w) :
    Line.edge B u.ops (Numeric.down t h k) (Numeric.down t h b)
      (Numeric.down t h y) (Numeric.down t h x) ↔ Line.edge B f.ops k b y x := by
  have eq : Numeric.down t h ∘ Line.args4 k b y x =
      Line.args4 (Numeric.down t h k) (Numeric.down t h b)
      (Numeric.down t h y) (Numeric.down t h x) := by
    funext i
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  unfold Line.edge
  rw [← eq]
  exact sameTests f u t _ _

theorem inside (B : Test.B 4) (k : Digits M w) :
    Basic (within f t h u) (fun y x => ∃ b, Line.edge B f.ops k b y x) := by
  have eq :
      (fun y x => ∃ b, Line.edge B f.ops k b y x) =
      (fun y x => ∃ b, Line.edge B u.ops
        (Numeric.down t h k) (Numeric.down t h b) (Numeric.down t h y) (Numeric.down t h x)) := by
    funext y x
    exact propext (exists_congr fun b => (sameEdges f u t _ _ _ _ _).symm)
  rw [eq]
  exact readBounded k B (within f t h u)

end
end Stratification.FiniteBounds.Above

/-! Two admissibles, chosen before any induction claim. The
closed table is used only to restrict the induction to the actual
checked edges in the upper domain. -/
namespace Stratification.FiniteBounds.Above
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic
variable {D X : Type} {M : Model D} {w a d : D} {n : Nat}
noncomputable section

open IIR.FiniteTarget SetLogic.Uniform
variable (f : Frame M w)
variable (z : M.mem a d) (p : Interior M a Seven.table) (r : Interior M d Seven.table)

include z p r in
theorem funded {k : Digits M w}
    (l : Scoped M d (Algebra.single k.val) Action.L) :
    SetInduction M w (fun y x => ∃ b, Line.edge actionEdge f.ops k b y x) := by
  obtain ⟨m,u⟩ := holdsDigits f r.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext r))
  obtain ⟨h,v⟩ := holdsDigits f p.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext p))
  obtain ⟨_,hg,g⟩ := insideGraph f r.trans m u
  obtain ⟨B,_,c,ti⟩ := table_L f k g r.trans m hg l
  refine ascend f r.trans m u z p.trans h v (readBounded k actionEdge (IIR.Arithmetic.actual f))
    (inside f u r.trans actionEdge k) (inside f v p.trans actionEdge k) ?_
  intro A hA s pr
  apply ti A hA s
  intro x all
  apply pr x
  rintro y ⟨b,e⟩
  exact all y (in_closed f c e)

include z p r in
theorem paid {C : F 0} (c : SetLogic.Pure C) (g : Within M d C) :
    f.Pays (Increment.approval C) actionEdge := by
  obtain ⟨m,_⟩ := holdsDigits f r.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext r))
  intro k t permit
  exact funded f z p r (Increment.pay f ⟨f.kp,f.ext,r⟩ c g m permit)

end
end Stratification.FiniteBounds.Above
