module

public import IIR.Upper.Soundness

@[expose] public section

set_option autoImplicit false

/-! Take the union of the axiom sets of the standard targets. Cut and conjunction need
only the maximum of two previously chosen indices, so each proof in the union already
belongs to some standard target. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Ordinal

def bundle : AxSet := fun C => ∃ i, theory i C

theorem install {i : Nat} {Γ : Seq n} (p : SetLogic.Deriv (theory i) Γ) :
    SetLogic.Deriv bundle Γ :=
  p.replace fun _ a => ax_theorem (show bundle _ from ⟨i,a⟩)

theorem finite {Γ : Seq n} (p : SetLogic.Deriv bundle Γ) :
    ∃ i, SetLogic.Deriv (theory i) Γ := by
  induction p with
  | init A => exact ⟨0,.init A⟩
  | ax r =>
    obtain ⟨i,a⟩ := r
    exact ⟨i,.ax a⟩
  | sub e _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.sub e a⟩
  | cut A _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.cut A (step (Nat.le_max_left ..) a) (step (Nat.le_max_right ..) b)⟩
  | and _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.and (step (Nat.le_max_left ..) a) (step (Nat.le_max_right ..) b)⟩
  | or _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.or a⟩
  | all _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.all a⟩
  | ex A x _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.ex A x a⟩
  | fresh _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.fresh a⟩

theorem toBundle {q : PR 2} (b : Local) (g : Proves q) : Provable bundle (PR.WF q) := by
  obtain ⟨i,p⟩ := same b g
  exact install p

theorem scale : o bundle = ceiling := by
  apply Ordinal.le_antisymm
  · apply o_le
    intro q h w
    obtain ⟨i,p⟩ := finite h.2
    exact Ordinal.le_trans (line_le ⟨h.1,p⟩ w) (le_sup stage i)
  · apply sup_le
    intro i
    exact o_le fun _ h w => line_le ⟨h.1,install h.2⟩ w

theorem embeds (q : PR 2) (p : L bundle q) :
    ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
      ∀ i j, PR.holds q i j → PR.holds mega (f i) (f j) := by
  obtain ⟨i,r⟩ := finite p.2
  exact contains i q ⟨p.1,r⟩

theorem reliable : Reliable bundle := source_reliable mega embeds externalWF

theorem beyond : ¬ Provable bundle (PR.WF mega) := by
  intro a
  have u := line_le (S := bundle) ⟨linear,a⟩ externalWF
  rw [scale] at u
  exact (lt_not_ge.mp lower) u

end
end IIR.FiniteTarget

/-! Reconstruct the internal certificate for level n in any model by external
recursion of length n. Every internal number below this standard n in a transitive
domain is standard, so finitely many steps suffice. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Heights

variable (f : Frame M w)

theorem predecessor (i : Nat) {x : D} (h : M.mem x (f.numeral i).val) :
    ∃ j : Nat, j < i ∧ x = (f.numeral j).val := by
  induction i with
  | zero => exact False.elim (f.emp _ h)
  | succ i ih =>
    let y : Digits M w := ⟨x,f.nat.trans (f.numeral (i+1)).property h⟩
    have e : M.mem y.val (f.numeral i).val ∨ y = f.numeral i :=
      f.below.mp h
    rcases e with e|e
    · obtain ⟨j,r,l⟩ := ih e
      exact ⟨j,Nat.lt_succ_of_lt r,l⟩
    · exact ⟨i,Nat.lt_succ_self _,congrArg Subtype.val e⟩

theorem realizations (p : Nested M n d) :
    ∀ i : Nat, i < n → ∃ y, M.mem y d ∧ Exhibit M (f.numeral i).val y := by
  induction n generalizing d with
  | zero => intro i h; exact False.elim ((Nat.not_lt_zero i) h)
  | succ n ih =>
    obtain ⟨t,z,m,b⟩ := p
    intro i r
    by_cases e : i < n
    · obtain ⟨y,a,v⟩ := ih b i e
      exact ⟨y,t.1.trans m a,v⟩
    have eq : i = n := by omega
    subst i
    have q : Domain M z := by
      cases n with
      | zero => exact b
      | succ => exact b.1
    obtain ⟨l,_⟩ := Numeric.holdsDigits f q.1.trans (q.kp f.kp f.ext)
    apply makeInside f.kp f.ext t m q (q.1.trans l (f.numeral n).property)
    intro x r
    obtain ⟨j,h,e⟩ := predecessor f n r
    rw [e]
    exact ih b j h

theorem numeric (i : Nat) (p : TrueIn M (sentence (i+1))) :
    ∃ y, Exhibit M (f.numeral i).val y := by
  obtain ⟨_,d⟩ := (meaning ..).mp p
  obtain ⟨y,_,h⟩ := realizations f d i (Nat.lt_succ_self _)
  exact ⟨y,h⟩

theorem any_standard (v : Models M bundle) (i : Nat) :
    ∃ y, Exhibit M (f.numeral i).val y :=
  numeric f i (v ⟨i+1,.step⟩)

end
end IIR.FiniteTarget

/-! If all standard sequences exist in a countermodel but the full table is absent,
the realisable indices form a closed initial segment with a nonstandard greatest
element. Induction for pure formulas in the model supplies that element. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Heights
variable (f : Frame M w)

def Ends (f : Frame M w) (i : Digits M w) :=
  (∀ j : Digits M w, (∃ y, Exhibit M j.val y) ↔ M.mem j.val (f.succ i).val) ∧
    ∀ n : Nat, M.mem (f.numeral n).val i.val

include f in
theorem full (p : ∀ i : Digits M w, ∃ y, Exhibit M i.val y) :
    TrueIn M Heights.sentence := by
  obtain ⟨b,l⟩ := Heights.collect f.kp f.ext w (fun a m => p ⟨a,m⟩)
  exact (Heights.meaning f.ext).mpr ⟨w,b,(Origin.natural_iff f.kp f.ext).mp f.nat,l⟩

theorem first_lost (u : Models M bundle) (p : ¬ TrueIn M Heights.sentence) :
    ∃ i : Digits M w, (∃ y, Exhibit M i.val y) ∧ ¬ ∃ y, Exhibit M (f.succ i).val y := by
  apply Classical.byContradiction
  intro no
  apply p
  apply full f
  have h : Express M .unbounded (Scope.one (@Subtype.val D (fun x => M.mem x w)))
      (fun j => ∃ y, Exhibit M j.val y) :=
    Express.apply dExists f.ext (fun _ => Subtype.val) (fun _ => Scope.only _)
  apply f.induction h
  · exact any_standard f u 0
  · intro i v
    exact Classical.byContradiction fun m => no ⟨i,v,m⟩

theorem downward (k : KPRules M) (e : Extensional M) {x z : D}
    (v : ∃ y, Exhibit M x y) (m : M.mem z x) : ∃ y, Exhibit M z y := by
  obtain ⟨_,_,_,_,_,b,r⟩ := v
  obtain ⟨y,_,l⟩ := prepare k e x _ _ b r z m
  exact ⟨y,l⟩

theorem last (u : Models M bundle) (p : ¬ TrueIn M Heights.sentence) :
    ∃ i : Digits M w, Ends f i := by
  obtain ⟨i,h,a⟩ := first_lost f u p
  refine ⟨i,?_,?_⟩
  · intro j
    constructor
    · intro l
      rcases f.nat.linear _ j.property _ (f.succ i).property with t|t|t
      · exact t
      · exact False.elim (a (t ▸ l))
      · exact False.elim (a (downward f.kp f.ext l t))
    · intro t
      rcases f.below.mp t with t|rfl
      · exact downward f.kp f.ext h t
      · exact h
  · intro n
    have e (j : Nat) : (f.numeral j).val ≠ i.val := by
      intro r
      have g : f.numeral j = i := Subtype.ext r
      subst i
      exact a (any_standard f u (j+1))
    rcases f.nat.linear _ (f.numeral n).property _ i.property with t|t|t
    · exact t
    · exact False.elim (e n t)
    · obtain ⟨j,_,b⟩ := predecessor f n t
      exact False.elim (e j b.symm)

theorem failure {C : F 0} (c : SetLogic.Pure C) (p : Provable Heights.theory C)
    (b : ¬ Provable bundle C) :
    ∃ (D : Type) (M : Model D) (w : D) (g : Frame M w),
      Models M bundle ∧ ¬ TrueIn M C ∧ ∃ i, Ends g i := by
  apply Classical.byContradiction
  intro no
  apply b
  refine complete_extensional (show bundle ext from ⟨0,.base .extAx⟩) ?_ c ?_
  · intro A h
    obtain ⟨i,a⟩ := h
    exact Increment.pure (pure i) a
  intro D M e u
  have k := (kp_rules M).mp (fun _ a => u ⟨0,.base a⟩)
  letI := k.nonempty
  obtain ⟨w,t⟩ := Origin.has_natural k e
  let g : Frame M w := ⟨k,e,t⟩
  apply Classical.byContradiction
  intro bad
  refine no ⟨D,M,w,g,u,bad,last g u ?_⟩
  intro l
  apply bad
  apply sound _ p
  intro C z
  cases z with
  | base h => exact u ⟨0,.base h⟩
  | step => exact l

theorem modelWithFailure :
    ∃ (D : Type) (M : Model D) (w : D) (g : Frame M w),
      Models M bundle ∧ ¬ TrueIn M (PR.WF mega) ∧ ∃ i, Ends g i :=
  failure (pure_wf mega) paid.2 beyond

end
end IIR.FiniteTarget

/-! Transfer the same codes into the union of the standard finite targets. Exhibit a
specific linear order whose well-foundedness is provable in Heights and unprovable in
IIR. -/
namespace IIR

open SetLogic SetLogic.PR Ordinal Table Numeric Ordinary FiniteTarget

theorem bundleProof {q : PR 2} (p : Proves q) : Provable bundle (PR.WF q) :=
  toBundle (weaken realization) p

theorem separator : Line.Strict (PR.holds mega) ∧ WellFounded (PR.holds mega) ∧
    Provable Heights.theory (PR.WF mega) ∧ ¬ Proves mega ∧
      ordinal < lineType mega linear externalWF :=
  ⟨linear,externalWF,paid.2,fun h => beyond (bundleProof h),le_lt towerBound.1 lower⟩

end IIR

/-! The two presentations agree on derivations at each standard height and also after
taking their external unions. This yields an upper bound preserving the program code
and a strict separation from the internal uniform sequence of levels. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

variable {k : Nat} {Γ : Seq n}

theorem build {a : F 0} (v : stage k a) :
    Provable (FiniteTarget.theory k) a := by
  cases v with
  | base h => exact ax_theorem (.base h)
  | levels L =>
    apply complete_extensional (.base .extAx) (Increment.pure (FiniteTarget.pure k)) (pure_demand k L)
    intro D M e t
    exact to_list k (Increment.base_kp t) e (t .step) L

theorem expose {a : F 0} (v : FiniteTarget.theory k a) : Provable (stage k) a := by
  cases v with
  | base h => exact ax_theorem (.base h)
  | step => exact complete fun _ t => to_old k (t (.levels fixedPart))

theorem same_stage (k : Nat) (Γ : Seq n) :
    SetLogic.Deriv (stage k) Γ ↔ SetLogic.Deriv (FiniteTarget.theory k) Γ :=
  ⟨fun d => d.replace fun _ a => build a,fun d => d.replace fun _ a => expose a⟩

theorem lift_stage (d : SetLogic.Deriv (stage k) Γ) : SetLogic.Deriv external Γ :=
  d.replace fun _ a => ax_theorem (show external _ from ⟨k,a⟩)

theorem in_bundle (d : SetLogic.Deriv external Γ) : SetLogic.Deriv FiniteTarget.bundle Γ :=
  d.replace fun _ ⟨_,a⟩ => FiniteTarget.install (build a)

theorem from_bundle (d : SetLogic.Deriv FiniteTarget.bundle Γ) : SetLogic.Deriv external Γ :=
  d.replace fun _ ⟨_,a⟩ => lift_stage (expose a)

theorem finite (Γ : Seq n) :
    SetLogic.Deriv external Γ ↔ ∃ k, SetLogic.Deriv (stage k) Γ := by
  constructor
  · intro d
    obtain ⟨i,r⟩ := FiniteTarget.finite (in_bundle d)
    exact ⟨i,(same_stage i _).mpr r⟩
  · rintro ⟨_,d⟩
    exact lift_stage d

open Ordinal

theorem compare {A B : AxSet} (v : ∀ {n : Nat} (Γ : Seq n), SetLogic.Deriv A Γ ↔ SetLogic.Deriv B Γ) :
    o A = o B := by
  apply le_antisymm
  · exact o_le fun _ h w => line_le ⟨h.1,(v _).mp h.2⟩ w
  · exact o_le fun _ h w => line_le ⟨h.1,(v _).mpr h.2⟩ w

theorem value : o external = o FiniteTarget.bundle :=
  compare fun _ => ⟨in_bundle,from_bundle⟩

theorem stages : o external = sup (fun k => o (stage k)) := by
  rw [value,FiniteTarget.scale]
  exact congrArg (sup (I := Nat)) (funext fun k => (compare (same_stage k)).symm)

end RecursiveMahlo

end IIR
