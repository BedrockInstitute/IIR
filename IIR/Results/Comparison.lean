module

public import IIR.Height.Exhaustion
public import IIR.Direct.Readback

@[expose] public section

set_option autoImplicit false

/-! Closed judgments in the displayed general IIR calculus. The set-theoretic
proof and the type-theoretic goal use the identical binary program. -/

namespace Annotated.Comparison
open IIR.RecursiveMahlo
open SetLogic (PR)
open Wrap (Intrinsic)
attribute [local instance] Model.book Model.trees

theorem lower {q : PR 2} (p : SetLogic.Provable external (PR.WF q)) : Intrinsic q :=
  Layered.Direct.lower p

theorem sameCode (q : PR 2) :
    Intrinsic q ↔ SetLogic.Provable external (PR.WF q) := ⟨upper, lower⟩

theorem sameJudgment (q : PR 2) : Intrinsic q ↔ IIR.Proves q :=
  UniverseLevels.Exhaustion.both q

theorem surface (q : PR 2) :
    (∃ t, Nonempty (GeneralIIR.Surface GeneralIIR.Builder.standard (.has [] t (AccAll q)))) ↔
      SetLogic.Provable external (PR.WF q) :=
  UniverseLevels.Exhaustion.onSurface q

def Consistent : Prop :=
  ¬∃ A : Wrap.ClosedType, A.code = Boolean.collision ∧ Nonempty (GeneralIIR.Tm A)

theorem boolean :
    (∃ A : Wrap.ClosedType, A.code = Boolean.collision ∧ Nonempty (GeneralIIR.Tm A)) ↔
      Boolean.FalseIdentity := by
  rw [Boolean.inBook]
  constructor
  · rintro ⟨A,e,⟨u⟩⟩
    unfold Boolean.Refutable
    rw [← e]
    exact ⟨u.code,⟨u.formed⟩⟩
  · rintro ⟨t,⟨p⟩⟩
    obtain ⟨f⟩ := (Mahlo.VTree.contraTy Script.Arithmetic.single).has (x := ()) ⟨.empty⟩
    exact ⟨⟨_, f⟩,rfl,⟨⟨t,p⟩⟩⟩

theorem zeroCriterion : Consistent ↔ ¬Intrinsic .null :=
  not_congr (boolean.trans (Boolean.atZero.trans (Wrap.translate _).symm))

theorem equiconsistency : Consistent ↔ SetLogic.Consistent external :=
  by
    rw [zeroCriterion, sameCode]
    refine ⟨fun h p => h (.sub (by simp) p),fun h p => ?_⟩
    exact h (.cut (SetLogic.PR.WF .null) p
      (Boolean.kill.replace fun _ s => SetLogic.ax_theorem ⟨0,.base s⟩))

end Annotated.Comparison
