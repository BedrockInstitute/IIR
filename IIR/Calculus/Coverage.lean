module

public import IIR.Audit.Admissibility

@[expose] public section

set_option autoImplicit false

/-!
# Open declarations in the erased calculus

The checked calculus already derives each primitive and both sides of
each equation. Transport just the context or substitution there, then
forget the evidence about boundaries. This uses admissibility at the
same open judgement and does not pass through a semantic model.
-/
namespace IIR.Script
open Write Audited

variable {Γ Δ : Ctx} {σ : Sub}

theorem declarations (h : Deriv (.ctx Γ Γ)) (s : Symbol) :
    ∃ i, Deriv (.ty Γ s.type i) := by
  obtain ⟨i,hA⟩ := schemas h s
  exact ⟨i,forget hA⟩

theorem equations (h : Deriv (.ctx Γ Γ)) (r : Rule) :
    ∃ i, Deriv (.ty Γ (run r.law.ty) i) ∧
      Deriv (.has Γ (run r.law.lhs) (run r.law.ty)) ∧
      Deriv (.has Γ (run r.law.rhs) (run r.law.ty)) := by
  obtain ⟨i,hA,hl,hr⟩ := lawTypes h r
  exact ⟨i,forget hA,forget hl,forget hr⟩

theorem substitution (h : Deriv (.ctx Γ Γ)) (d : Deriv (.ctx Δ Δ))
    (k : Deriv (.mor Γ σ Δ)) (r : Rule) :
    ∃ i, Deriv (.tm Γ ((run r.law.ty).sub σ) (run r.law.ty) (.U i)) ∧
      Deriv (.tm Γ ((run r.law.lhs).sub σ) (run r.law.lhs) (run r.law.ty)) ∧
      Deriv (.tm Γ ((run r.law.rhs).sub σ) (run r.law.rhs) (run r.law.ty)) := by
  obtain ⟨i,hA,hl,hr⟩ := Audited.Script.substitution (check h) (check d) (check k) r
  exact ⟨i,forget hA,forget hl,forget hr⟩

theorem stableType (h : Deriv (.ctx Γ Γ)) (d : Deriv (.ctx Δ Δ))
    (k : Deriv (.mor Γ σ Δ)) (s : Symbol) :
    ∃ i, Deriv (.tm Γ (s.type.sub σ) s.type (.U i)) := by
  obtain ⟨i,f⟩ := Audited.Script.allTypes s
  have link : Audited.Script.point.link Γ () Δ () σ := ⟨check h,check d,check k⟩
  exact ⟨i,forget (f.sub link)⟩

end IIR.Script
