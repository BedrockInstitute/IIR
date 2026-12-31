module

public import IIR.Calculus.Language

@[expose] public section

set_option autoImplicit false

/-! Present the rules of Kovács §4.2 by typed judgemental equalities between parallel
expressions. Reflexive instances express formation and typing, and judgemental
equality also permits conversion of contexts. -/
namespace IIR

open Goal Expr

/-- The parameters are explicit syntax. Each derivation records its substitutions,
universe levels and endpoints. -/
inductive Deriv : Goal → Prop where
  | empty : Deriv (.ctx [] [])
  | extend {Γ Δ A B i} :
      Deriv (.ctx Γ Δ) → Deriv (.tm Γ A B (.U i)) → Deriv (.ctx (A :: Γ) (B :: Δ))
  | symCtx {Γ Δ} : Deriv (.ctx Γ Δ) → Deriv (.ctx Δ Γ)
  | transCtx {Γ Δ Θ} : Deriv (.ctx Γ Δ) → Deriv (.ctx Δ Θ) → Deriv (.ctx Γ Θ)
  | symSub {Γ σ τ Δ} : Deriv (.sub Γ σ τ Δ) → Deriv (.sub Γ τ σ Δ)
  | transSub {Γ σ τ υ Δ} :
      Deriv (.sub Γ σ τ Δ) → Deriv (.sub Γ τ υ Δ) → Deriv (.sub Γ σ υ Δ)
  | sym {Γ t u A} : Deriv (.tm Γ t u A) → Deriv (.tm Γ u t A)
  | trans {Γ t u v A} :
      Deriv (.tm Γ t u A) → Deriv (.tm Γ u v A) → Deriv (.tm Γ t v A)
  | convSub {Γ Γ' σ τ Δ Δ'} :
      Deriv (.ctx Γ Γ') → Deriv (.ctx Δ Δ') →
      Deriv (.sub Γ σ τ Δ) → Deriv (.sub Γ' σ τ Δ')
  | convCtx {Γ Δ t u A} : Deriv (.ctx Γ Δ) → Deriv (.tm Γ t u A) → Deriv (.tm Δ t u A)
  | conv {Γ t u A B i} :
      Deriv (.tm Γ t u A) → Deriv (.tm Γ A B (.U i)) → Deriv (.tm Γ t u B)
  | terminal {Γ} : Deriv (.ctx Γ Γ) → Deriv (.mor Γ .nil [])
  | unique {Γ σ} : Deriv (.mor Γ σ []) → Deriv (.sub Γ σ .nil [])
  | identity {Γ} : Deriv (.ctx Γ Γ) → Deriv (.mor Γ .id Γ)
  | comp {Γ Δ Θ σ τ ρ θ} :
      Deriv (.sub Δ σ τ Θ) → Deriv (.sub Γ ρ θ Δ) →
      Deriv (.sub Γ (.comp σ ρ) (.comp τ θ) Θ)
  | leftId {Γ σ Δ} : Deriv (.mor Γ σ Δ) → Deriv (.sub Γ (.comp .id σ) σ Δ)
  | rightId {Γ σ Δ} : Deriv (.mor Γ σ Δ) → Deriv (.sub Γ (.comp σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Deriv (.mor Θ σ Ξ) → Deriv (.mor Δ τ Θ) → Deriv (.mor Γ ρ Δ) →
      Deriv (.sub Γ (.comp (.comp σ τ) ρ) (.comp σ (.comp τ ρ)) Ξ)
  | wk {Γ A i} :
      Deriv (.ty Γ A i) → Deriv (.mor (A :: Γ) .p Γ)
  | last {Γ A i} :
      Deriv (.ty Γ A i) → Deriv (.has (A :: Γ) .q A.wk)
  | snoc {Γ Δ A i σ τ t u} :
      Deriv (.ty Δ A i) → Deriv (.sub Γ σ τ Δ) → Deriv (.tm Γ t u (A.sub σ)) →
      Deriv (.sub Γ (.snoc σ t) (.snoc τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Deriv (.ty Δ A i) → Deriv (.mor Γ σ Δ) → Deriv (.has Γ t (A.sub σ)) →
      Deriv (.sub Γ (.comp .p (.snoc σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Deriv (.ty Δ A i) → Deriv (.mor Γ σ Δ) → Deriv (.has Γ t (A.sub σ)) →
      Deriv (.tm Γ (.sub .q (.snoc σ t)) t (A.sub σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Deriv (.ty Θ A i) → Deriv (.mor Δ σ Θ) → Deriv (.has Δ t (A.sub σ)) →
      Deriv (.mor Γ τ Δ) →
      Deriv (.sub Γ (.comp (.snoc σ t) τ) (.snoc (.comp σ τ) (t.sub τ)) (A :: Θ))
  | snocId {Γ A i} :
      Deriv (.ty Γ A i) → Deriv (.sub (A :: Γ) (.snoc .p .q) .id (A :: Γ))
  | subst {Γ Δ t u A σ τ} :
      Deriv (.tm Δ t u A) → Deriv (.sub Γ σ τ Δ) →
      Deriv (.tm Γ (t.sub σ) (u.sub τ) (A.sub σ))
  | substId {Γ t A} :
      Deriv (.has Γ t A) → Deriv (.tm Γ (t.sub .id) t A)
  | substComp {Γ Δ Θ σ τ t A} :
      Deriv (.has Θ t A) → Deriv (.mor Δ σ Θ) → Deriv (.mor Γ τ Δ) →
      Deriv (.tm Γ ((t.sub σ).sub τ) (t.sub (.comp σ τ)) (A.sub (.comp σ τ)))
  | univ {Γ} (i : Nat) : Deriv (.ctx Γ Γ) → Deriv (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Deriv (.mor Γ σ Δ) → Deriv (.tm Γ (.sub (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Deriv (.tm Γ A A' (.U i)) → Deriv (.tm (A :: Γ) B B' (.U j)) →
      Deriv (.tm Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Deriv (.ty Δ A i) → Deriv (.ty (A :: Δ) B j) → Deriv (.mor Γ σ Δ) →
      Deriv (.tm Γ (.sub (.pi A B) σ) (.pi (A.sub σ) (B.sub σ.lift)) (.U (max i j)))
  | lam {Γ A B i j t u} :
      Deriv (.ty Γ A i) → Deriv (.ty (A :: Γ) B j) → Deriv (.tm (A :: Γ) t u B) →
      Deriv (.tm Γ (.lam t) (.lam u) (.pi A B))
  | app {Γ A B f g t u} :
      Deriv (.tm Γ f g (.pi A B)) → Deriv (.tm Γ t u A) →
      Deriv (.tm Γ (.app f t) (.app g u) (B.instantiate t))
  | applyLast {Γ A B f g} :
      Deriv (.tm Γ f g (.pi A B)) → Deriv (.tm (A :: Γ) f.applyLast g.applyLast B)
  | beta {Γ A B i j t u} :
      Deriv (.ty Γ A i) → Deriv (.ty (A :: Γ) B j) → Deriv (.has (A :: Γ) t B) →
      Deriv (.has Γ u A) → Deriv (.tm Γ (.app (.lam t) u) (t.instantiate u) (B.instantiate u))
  | eta {Γ A B f} : Deriv (.has Γ f (.pi A B)) →
      Deriv (.tm Γ (.lam f.applyLast) f (.pi A B))
  | unlam {Γ A B i j t} :
      Deriv (.ty Γ A i) → Deriv (.ty (A :: Γ) B j) → Deriv (.has (A :: Γ) t B) →
      Deriv (.tm (A :: Γ) (Expr.lam t).applyLast t B)
  | lamSub {Γ Δ A B i j t σ} :
      Deriv (.ty Δ A i) → Deriv (.ty (A :: Δ) B j) → Deriv (.has (A :: Δ) t B) →
      Deriv (.mor Γ σ Δ) →
      Deriv (.tm Γ (.sub (.lam t) σ) (.lam (t.sub σ.lift)) (.sub (.pi A B) σ))
  | appSub {Γ Δ A B f t σ} :
      Deriv (.has Δ f (.pi A B)) → Deriv (.has Δ t A) → Deriv (.mor Γ σ Δ) →
      Deriv (.tm Γ (.sub (.app f t) σ) (.app (f.sub σ) (t.sub σ)) ((B.instantiate t).sub σ))
  | declared {Γ} (s : Symbol) :
      Deriv (.ctx Γ Γ) → Deriv (.has Γ (.const s) s.type)
  | constSub {Γ Δ σ} (s : Symbol) :
      Deriv (.mor Γ σ Δ) → Deriv (.tm Γ (.sub (.const s) σ) (.const s) s.type)
  | computation {Γ} (r : Rule) : Deriv (.ctx Γ Γ) → Deriv (r.law.goal Γ)

end IIR

/-! Recover the typings of both sides of a parallel equality, substitution for Russell
universes and the round trip between application and abstraction over Γ.A. -/
namespace IIR

namespace Deriv
variable {Γ Δ : Ctx} {A B f g t u : Expr} {σ τ : Sub} {i j : Nat}

theorem left (h : Deriv (.tm Γ t u A)) : Deriv (.has Γ t A) := h.trans h.sym
theorem right (h : Deriv (.tm Γ t u A)) : Deriv (.has Γ u A) := h.sym.trans h
theorem source (h : Deriv (.sub Γ σ τ Δ)) : Deriv (.mor Γ σ Δ) := h.transSub h.symSub
theorem target (h : Deriv (.sub Γ σ τ Δ)) : Deriv (.mor Γ τ Δ) := h.symSub.transSub h

theorem tySub (h : Deriv (.tm Δ A B (.U i))) (v : Deriv (.sub Γ σ τ Δ)) :
    Deriv (.tm Γ (A.sub σ) (B.sub τ) (.U i)) :=
  (h.subst v).conv (univSub i v.source)

end Deriv

end IIR
