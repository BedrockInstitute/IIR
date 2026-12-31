module

public import IIR.Judgments.Contradiction

@[expose] public section

set_option autoImplicit false

/-!
# Finite universe use in the presented calculus

A trace records every constructor and each implicit argument of a derivation.
Its height charges every occurrence in every intermediate judgment as well as
the indices of the rule used there. For the level of a primitive we remove
the two levels of slack built into the semantic cut.
-/
namespace IIR.Universes
open Expr Goal

inductive Trace : Goal → Type where
  | empty : Trace (.ctx [] [])
  | extend {Γ Δ A B i} :
      Trace (.ctx Γ Δ) → Trace (.tm Γ A B (.U i)) → Trace (.ctx (A :: Γ) (B :: Δ))
  | symCtx {Γ Δ} : Trace (.ctx Γ Δ) → Trace (.ctx Δ Γ)
  | transCtx {Γ Δ Θ} : Trace (.ctx Γ Δ) → Trace (.ctx Δ Θ) → Trace (.ctx Γ Θ)
  | symSub {Γ σ τ Δ} : Trace (.sub Γ σ τ Δ) → Trace (.sub Γ τ σ Δ)
  | transSub {Γ σ τ υ Δ} :
      Trace (.sub Γ σ τ Δ) → Trace (.sub Γ τ υ Δ) → Trace (.sub Γ σ υ Δ)
  | sym {Γ t u A} : Trace (.tm Γ t u A) → Trace (.tm Γ u t A)
  | trans {Γ t u v A} :
      Trace (.tm Γ t u A) → Trace (.tm Γ u v A) → Trace (.tm Γ t v A)
  | convSub {Γ Γ' σ τ Δ Δ'} :
      Trace (.ctx Γ Γ') → Trace (.ctx Δ Δ') →
      Trace (.sub Γ σ τ Δ) → Trace (.sub Γ' σ τ Δ')
  | convCtx {Γ Δ t u A} : Trace (.ctx Γ Δ) → Trace (.tm Γ t u A) → Trace (.tm Δ t u A)
  | conv {Γ t u A B i} :
      Trace (.tm Γ t u A) → Trace (.tm Γ A B (.U i)) → Trace (.tm Γ t u B)
  | terminal {Γ} : Trace (.ctx Γ Γ) → Trace (.mor Γ .nil [])
  | unique {Γ σ} : Trace (.mor Γ σ []) → Trace (.sub Γ σ .nil [])
  | identity {Γ} : Trace (.ctx Γ Γ) → Trace (.mor Γ .id Γ)
  | comp {Γ Δ Θ σ τ ρ θ} :
      Trace (.sub Δ σ τ Θ) → Trace (.sub Γ ρ θ Δ) →
      Trace (.sub Γ (.comp σ ρ) (.comp τ θ) Θ)
  | leftId {Γ σ Δ} : Trace (.mor Γ σ Δ) → Trace (.sub Γ (.comp .id σ) σ Δ)
  | rightId {Γ σ Δ} : Trace (.mor Γ σ Δ) → Trace (.sub Γ (.comp σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Trace (.mor Θ σ Ξ) → Trace (.mor Δ τ Θ) → Trace (.mor Γ ρ Δ) →
      Trace (.sub Γ (.comp (.comp σ τ) ρ) (.comp σ (.comp τ ρ)) Ξ)
  | wk {Γ A i} :
      Trace (.ty Γ A i) → Trace (.mor (A :: Γ) .p Γ)
  | last {Γ A i} :
      Trace (.ty Γ A i) → Trace (.has (A :: Γ) .q A.wk)
  | snoc {Γ Δ A i σ τ t u} :
      Trace (.ty Δ A i) → Trace (.sub Γ σ τ Δ) → Trace (.tm Γ t u (A.sub σ)) →
      Trace (.sub Γ (.snoc σ t) (.snoc τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Trace (.ty Δ A i) → Trace (.mor Γ σ Δ) → Trace (.has Γ t (A.sub σ)) →
      Trace (.sub Γ (.comp .p (.snoc σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Trace (.ty Δ A i) → Trace (.mor Γ σ Δ) → Trace (.has Γ t (A.sub σ)) →
      Trace (.tm Γ (.sub .q (.snoc σ t)) t (A.sub σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Trace (.ty Θ A i) → Trace (.mor Δ σ Θ) → Trace (.has Δ t (A.sub σ)) →
      Trace (.mor Γ τ Δ) →
      Trace (.sub Γ (.comp (.snoc σ t) τ) (.snoc (.comp σ τ) (t.sub τ)) (A :: Θ))
  | snocId {Γ A i} :
      Trace (.ty Γ A i) → Trace (.sub (A :: Γ) (.snoc .p .q) .id (A :: Γ))
  | subst {Γ Δ t u A σ τ} :
      Trace (.tm Δ t u A) → Trace (.sub Γ σ τ Δ) →
      Trace (.tm Γ (t.sub σ) (u.sub τ) (A.sub σ))
  | substId {Γ t A} :
      Trace (.has Γ t A) → Trace (.tm Γ (t.sub .id) t A)
  | substComp {Γ Δ Θ σ τ t A} :
      Trace (.has Θ t A) → Trace (.mor Δ σ Θ) → Trace (.mor Γ τ Δ) →
      Trace (.tm Γ ((t.sub σ).sub τ) (t.sub (.comp σ τ)) (A.sub (.comp σ τ)))
  | univ {Γ} (i : Nat) : Trace (.ctx Γ Γ) → Trace (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Trace (.mor Γ σ Δ) → Trace (.tm Γ (.sub (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Trace (.tm Γ A A' (.U i)) → Trace (.tm (A :: Γ) B B' (.U j)) →
      Trace (.tm Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Trace (.ty Δ A i) → Trace (.ty (A :: Δ) B j) → Trace (.mor Γ σ Δ) →
      Trace (.tm Γ (.sub (.pi A B) σ) (.pi (A.sub σ) (B.sub σ.lift)) (.U (max i j)))
  | lam {Γ A B i j t u} :
      Trace (.ty Γ A i) → Trace (.ty (A :: Γ) B j) → Trace (.tm (A :: Γ) t u B) →
      Trace (.tm Γ (.lam t) (.lam u) (.pi A B))
  | app {Γ A B f g t u} :
      Trace (.tm Γ f g (.pi A B)) → Trace (.tm Γ t u A) →
      Trace (.tm Γ (.app f t) (.app g u) (B.instantiate t))
  | applyLast {Γ A B f g} :
      Trace (.tm Γ f g (.pi A B)) → Trace (.tm (A :: Γ) f.applyLast g.applyLast B)
  | beta {Γ A B i j t u} :
      Trace (.ty Γ A i) → Trace (.ty (A :: Γ) B j) → Trace (.has (A :: Γ) t B) →
      Trace (.has Γ u A) → Trace (.tm Γ (.app (.lam t) u) (t.instantiate u) (B.instantiate u))
  | eta {Γ A B f} : Trace (.has Γ f (.pi A B)) →
      Trace (.tm Γ (.lam f.applyLast) f (.pi A B))
  | unlam {Γ A B i j t} :
      Trace (.ty Γ A i) → Trace (.ty (A :: Γ) B j) → Trace (.has (A :: Γ) t B) →
      Trace (.tm (A :: Γ) (Expr.lam t).applyLast t B)
  | lamSub {Γ Δ A B i j t σ} :
      Trace (.ty Δ A i) → Trace (.ty (A :: Δ) B j) → Trace (.has (A :: Δ) t B) →
      Trace (.mor Γ σ Δ) →
      Trace (.tm Γ (.sub (.lam t) σ) (.lam (t.sub σ.lift)) (.sub (.pi A B) σ))
  | appSub {Γ Δ A B f t σ} :
      Trace (.has Δ f (.pi A B)) → Trace (.has Δ t A) → Trace (.mor Γ σ Δ) →
      Trace (.tm Γ (.sub (.app f t) σ) (.app (f.sub σ) (t.sub σ)) ((B.instantiate t).sub σ))
  | declared {Γ} (s : Symbol) :
      Trace (.ctx Γ Γ) → Trace (.has Γ (.const s) s.type)
  | constSub {Γ Δ σ} (s : Symbol) :
      Trace (.mor Γ σ Δ) → Trace (.tm Γ (.sub (.const s) σ) (.const s) s.type)
  | computation {Γ} (r : Rule) : Trace (.ctx Γ Γ) → Trace (r.law.goal Γ)

namespace Trace
variable {g : Goal}

theorem forget (d : Trace g) : IIR.Deriv g := by
  induction d with
  | @empty =>
    exact @IIR.Deriv.empty
  | @extend Γ Δ A B i _ _ iha ihb =>
    exact @IIR.Deriv.extend Γ Δ A B i iha ihb
  | @symCtx Γ Δ _ iha =>
    exact @IIR.Deriv.symCtx Γ Δ iha
  | @transCtx Γ Δ Θ _ _ iha ihb =>
    exact @IIR.Deriv.transCtx Γ Δ Θ iha ihb
  | @symSub Γ σ τ Δ _ iha =>
    exact @IIR.Deriv.symSub Γ σ τ Δ iha
  | @transSub Γ σ τ υ Δ _ _ iha ihb =>
    exact @IIR.Deriv.transSub Γ σ τ υ Δ iha ihb
  | @sym Γ t u A _ iha =>
    exact @IIR.Deriv.sym Γ t u A iha
  | @trans Γ t u v A _ _ iha ihb =>
    exact @IIR.Deriv.trans Γ t u v A iha ihb
  | @convSub Γ Γ' σ τ Δ Δ' _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.convSub Γ Γ' σ τ Δ Δ' iha ihb ihc
  | @convCtx Γ Δ t u A _ _ iha ihb =>
    exact @IIR.Deriv.convCtx Γ Δ t u A iha ihb
  | @conv Γ t u A B i _ _ iha ihb =>
    exact @IIR.Deriv.conv Γ t u A B i iha ihb
  | @terminal Γ _ iha =>
    exact @IIR.Deriv.terminal Γ iha
  | @unique Γ σ _ iha =>
    exact @IIR.Deriv.unique Γ σ iha
  | @identity Γ _ iha =>
    exact @IIR.Deriv.identity Γ iha
  | @comp Γ Δ Θ σ τ ρ θ _ _ iha ihb =>
    exact @IIR.Deriv.comp Γ Δ Θ σ τ ρ θ iha ihb
  | @leftId Γ σ Δ _ iha =>
    exact @IIR.Deriv.leftId Γ σ Δ iha
  | @rightId Γ σ Δ _ iha =>
    exact @IIR.Deriv.rightId Γ σ Δ iha
  | @assoc Γ Δ Θ Ξ σ τ ρ _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.assoc Γ Δ Θ Ξ σ τ ρ iha ihb ihc
  | @wk Γ A i _ iha =>
    exact @IIR.Deriv.wk Γ A i iha
  | @last Γ A i _ iha =>
    exact @IIR.Deriv.last Γ A i iha
  | @snoc Γ Δ A i σ τ t u _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.snoc Γ Δ A i σ τ t u iha ihb ihc
  | @first Γ Δ A i σ t _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.first Γ Δ A i σ t iha ihb ihc
  | @second Γ Δ A i σ t _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.second Γ Δ A i σ t iha ihb ihc
  | @snocComp Γ Δ Θ A i σ τ t _ _ _ _ iha ihb ihc ihd =>
    exact @IIR.Deriv.snocComp Γ Δ Θ A i σ τ t iha ihb ihc ihd
  | @snocId Γ A i _ iha =>
    exact @IIR.Deriv.snocId Γ A i iha
  | @subst Γ Δ t u A σ τ _ _ iha ihb =>
    exact @IIR.Deriv.subst Γ Δ t u A σ τ iha ihb
  | @substId Γ t A _ iha =>
    exact @IIR.Deriv.substId Γ t A iha
  | @substComp Γ Δ Θ σ τ t A _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.substComp Γ Δ Θ σ τ t A iha ihb ihc
  | @univ Γ i _ iha =>
    exact @IIR.Deriv.univ Γ i iha
  | @univSub Γ Δ σ i _ iha =>
    exact @IIR.Deriv.univSub Γ Δ σ i iha
  | @pi Γ A A' B B' i j _ _ iha ihb =>
    exact @IIR.Deriv.pi Γ A A' B B' i j iha ihb
  | @piSub Γ Δ A B i j σ _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.piSub Γ Δ A B i j σ iha ihb ihc
  | @lam Γ A B i j t u _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.lam Γ A B i j t u iha ihb ihc
  | @app Γ A B f g t u _ _ iha ihb =>
    exact @IIR.Deriv.app Γ A B f g t u iha ihb
  | @applyLast Γ A B f g _ iha =>
    exact @IIR.Deriv.applyLast Γ A B f g iha
  | @beta Γ A B i j t u _ _ _ _ iha ihb ihc ihd =>
    exact @IIR.Deriv.beta Γ A B i j t u iha ihb ihc ihd
  | @eta Γ A B f _ iha =>
    exact @IIR.Deriv.eta Γ A B f iha
  | @unlam Γ A B i j t _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.unlam Γ A B i j t iha ihb ihc
  | @lamSub Γ Δ A B i j t σ _ _ _ _ iha ihb ihc ihd =>
    exact @IIR.Deriv.lamSub Γ Δ A B i j t σ iha ihb ihc ihd
  | @appSub Γ Δ A B f t σ _ _ _ iha ihb ihc =>
    exact @IIR.Deriv.appSub Γ Δ A B f t σ iha ihb ihc
  | @declared Γ s _ iha =>
    exact @IIR.Deriv.declared Γ s iha
  | @constSub Γ Δ σ s _ iha =>
    exact @IIR.Deriv.constSub Γ Δ σ s iha
  | @computation Γ r _ iha =>
    exact @IIR.Deriv.computation Γ r iha

theorem record (d : IIR.Deriv g) : Nonempty (Trace g) := by
  induction d with
  | empty => exact ⟨.empty⟩
  | extend _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.extend a b⟩
  | symCtx _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.symCtx a⟩
  | transCtx _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.transCtx a b⟩
  | symSub _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.symSub a⟩
  | transSub _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.transSub a b⟩
  | sym _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.sym a⟩
  | trans _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.trans a b⟩
  | convSub _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.convSub a b c⟩
  | convCtx _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.convCtx a b⟩
  | conv _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.conv a b⟩
  | terminal _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.terminal a⟩
  | unique _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.unique a⟩
  | identity _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.identity a⟩
  | comp _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.comp a b⟩
  | leftId _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.leftId a⟩
  | rightId _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.rightId a⟩
  | assoc _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.assoc a b c⟩
  | wk _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.wk a⟩
  | last _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.last a⟩
  | snoc _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.snoc a b c⟩
  | first _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.first a b c⟩
  | second _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.second a b c⟩
  | snocComp _ _ _ _ iha ihb ihc ihd =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    obtain ⟨d⟩ := ihd
    exact ⟨.snocComp a b c d⟩
  | snocId _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.snocId a⟩
  | subst _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.subst a b⟩
  | substId _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.substId a⟩
  | substComp _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.substComp a b c⟩
  | univ i _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.univ i a⟩
  | univSub i _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.univSub i a⟩
  | pi _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.pi a b⟩
  | piSub _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.piSub a b c⟩
  | lam _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.lam a b c⟩
  | app _ _ iha ihb =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    exact ⟨.app a b⟩
  | applyLast _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.applyLast a⟩
  | beta _ _ _ _ iha ihb ihc ihd =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    obtain ⟨d⟩ := ihd
    exact ⟨.beta a b c d⟩
  | eta _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.eta a⟩
  | unlam _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.unlam a b c⟩
  | lamSub _ _ _ _ iha ihb ihc ihd =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    obtain ⟨d⟩ := ihd
    exact ⟨.lamSub a b c d⟩
  | appSub _ _ _ iha ihb ihc =>
    obtain ⟨a⟩ := iha
    obtain ⟨b⟩ := ihb
    obtain ⟨c⟩ := ihc
    exact ⟨.appSub a b c⟩
  | declared s _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.declared s a⟩
  | constSub s _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.constSub s a⟩
  | computation r _ iha =>
    obtain ⟨a⟩ := iha
    exact ⟨.computation r a⟩

mutual
  def term : Expr → Nat
    | .U i => i
    | .const s => s.cut - 2
    | .q => 0
    | .pi A B | .app A B => max (term A) (term B)
    | .lam t => term t
    | .sub t σ => max (term t) (mapLevel σ)
  def mapLevel : Sub → Nat
    | .nil | .id | .p => 0
    | .comp σ τ => max (mapLevel σ) (mapLevel τ)
    | .snoc σ t => max (mapLevel σ) (term t)
end

def context : Ctx → Nat
  | [] => 0
  | A :: Γ => max (term A) (context Γ)

def peak : Goal → Nat
  | .ctx Γ Δ => max (context Γ) (context Δ)
  | .sub Γ σ τ Δ => max (max (context Γ) (context Δ)) (max (mapLevel σ) (mapLevel τ))
  | .tm Γ t u A => max (max (context Γ) (term A)) (max (term t) (term u))

def height {goal : Goal} (x : Trace goal) : Nat :=
  max (peak goal) <| match x with
    | .empty => 0
    | @Trace.extend _ _ _ _ i a b => (max a.height (max b.height i))
    | @Trace.symCtx _ _ a => (max a.height 0)
    | @Trace.transCtx _ _ _ a b => (max a.height (max b.height 0))
    | @Trace.symSub _ _ _ _ a => (max a.height 0)
    | @Trace.transSub _ _ _ _ _ a b => (max a.height (max b.height 0))
    | @Trace.sym _ _ _ _ a => (max a.height 0)
    | @Trace.trans _ _ _ _ _ a b => (max a.height (max b.height 0))
    | @Trace.convSub _ _ _ _ _ _ a b c => (max a.height (max b.height (max c.height 0)))
    | @Trace.convCtx _ _ _ _ _ a b => (max a.height (max b.height 0))
    | @Trace.conv _ _ _ _ _ i a b => (max a.height (max b.height i))
    | @Trace.terminal _ a => (max a.height 0)
    | @Trace.unique _ _ a => (max a.height 0)
    | @Trace.identity _ a => (max a.height 0)
    | @Trace.comp _ _ _ _ _ _ _ a b => (max a.height (max b.height 0))
    | @Trace.leftId _ _ _ a => (max a.height 0)
    | @Trace.rightId _ _ _ a => (max a.height 0)
    | @Trace.assoc _ _ _ _ _ _ _ a b c => (max a.height (max b.height (max c.height 0)))
    | @Trace.wk _ _ i a => (max a.height i)
    | @Trace.last _ _ i a => (max a.height i)
    | @Trace.snoc _ _ _ i _ _ _ _ a b c => (max a.height (max b.height (max c.height i)))
    | @Trace.first _ _ _ i _ _ a b c => (max a.height (max b.height (max c.height i)))
    | @Trace.second _ _ _ i _ _ a b c => (max a.height (max b.height (max c.height i)))
    | @Trace.snocComp _ _ _ _ i _ _ _ a b c d => (max a.height (max b.height (max c.height (max d.height i))))
    | @Trace.snocId _ _ i a => (max a.height i)
    | @Trace.subst _ _ _ _ _ _ _ a b => (max a.height (max b.height 0))
    | @Trace.substId _ _ _ a => (max a.height 0)
    | @Trace.substComp _ _ _ _ _ _ _ a b c => (max a.height (max b.height (max c.height 0)))
    | @Trace.univ _ i a => (max a.height (i + 1))
    | @Trace.univSub _ _ _ i a => (max a.height (i + 1))
    | @Trace.pi _ _ _ _ _ i j a b => (max a.height (max b.height (max i j)))
    | @Trace.piSub _ _ _ _ i j _ a b c => (max a.height (max b.height (max c.height (max i j))))
    | @Trace.lam _ _ _ i j _ _ a b c => (max a.height (max b.height (max c.height (max i j))))
    | @Trace.app _ _ _ _ _ _ _ a b => (max a.height (max b.height 0))
    | @Trace.applyLast _ _ _ _ _ a => (max a.height 0)
    | @Trace.beta _ _ _ i j _ _ a b c d => (max a.height (max b.height (max c.height (max d.height (max i j)))))
    | @Trace.eta _ _ _ _ a => (max a.height 0)
    | @Trace.unlam _ _ _ i j _ a b c => (max a.height (max b.height (max c.height (max i j))))
    | @Trace.lamSub _ _ _ _ i j _ _ a b c d => (max a.height (max b.height (max c.height (max d.height (max i j)))))
    | @Trace.appSub _ _ _ _ _ _ _ a b c => (max a.height (max b.height (max c.height 0)))
    | @Trace.declared _ s a => (max a.height (s.cut - 2))
    | @Trace.constSub _ _ _ s a => (max a.height (s.cut - 2))
    | @Trace.computation _ r a => (max a.height (r.cut - 2))
termination_by structural x

end Trace

def Fragment (n : Nat) (g : Goal) := ∃ d : Trace g, d.height ≤ n

theorem union (g : Goal) : IIR.Deriv g ↔ ∃ n, Fragment n g := by
  constructor
  · intro p
    obtain ⟨d⟩ := Trace.record p
    exact ⟨d.height,d,Nat.le_refl _⟩
  · rintro ⟨_,d,_⟩
    exact d.forget

def access (n : Nat) (q : SetLogic.PR 2) : Prop :=
  ∃ t, Fragment n (.has [] t (AccAll q))

theorem monotone {m n} {q : SetLogic.PR 2} (le : m ≤ n) (p : access m q) : access n q := by
  obtain ⟨t,d,b⟩ := p
  exact ⟨t,d,Nat.le_trans b le⟩

theorem exhaustive (q : SetLogic.PR 2) : IIR.Proves q ↔ ∃ n, access n q := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,d⟩ := (union _).mp h
    exact ⟨n,t,d⟩
  · rintro ⟨n,t,h⟩
    exact ⟨t,(union _).mpr ⟨n,h⟩⟩

end IIR.Universes

/-! A quantitative form of soundness. The two inequalities use only explicit
    syntactic heights and do not take any soundness premise about derivations. -/
namespace IIR.Universes

open SetLogic (PR Provable)
open RecursiveMahlo
namespace Trace

theorem sound {D : Type} (V : Space D) {n : Nat} (law : V.Laws (n + 2))
    {g : Goal} (d : Trace g) (h : d.height ≤ n) : V.trueAt g := by
  have pad : n ≤ n+2 := Nat.le_add_right _ _
  induction d with
  | @empty => exact rfl
  | @extend Γ Δ A B i _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Space.longer (iha ha) (ihb hb)
  | @symCtx Γ Δ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Eq.symm (iha ha)
  | @transCtx Γ Δ Θ _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Eq.trans (iha ha) (ihb hb)
  | @symSub Γ σ τ Δ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Space.sends_rev (iha ha)
  | @transSub Γ σ τ υ Δ _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Space.sends_chain (iha ha) (ihb hb)
  | @sym Γ t u A _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Space.Equal.reverse (iha ha)
  | @trans Γ t u v A _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Space.Equal.trans (iha ha) (ihb hb)
  | @convSub Γ Γ' σ τ Δ Δ' _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact Space.change_sub (iha ha) (ihb hb) (ihc hc)
  | @convCtx Γ Δ t u A _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Space.change_ctx (iha ha) (ihb hb)
  | @conv Γ t u A B i _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Space.convert (iha ha) (ihb hb)
  | @terminal Γ _ iha => exact V.terminal _
  | @unique Γ σ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Space.unique (iha ha)
  | @identity Γ _ iha => exact V.id _
  | @comp Γ Δ Θ σ τ ρ θ _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Space.comp (iha ha) (ihb hb)
  | @leftId Γ σ Δ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Space.leftId (iha ha)
  | @rightId Γ σ Δ _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Space.rightId (iha ha)
  | @assoc Γ Δ Θ Ξ σ τ ρ _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact Space.assoc (iha ha) (ihb hb) (ihc hc)
  | @wk Γ A i _ iha => exact V.projection _ _
  | @last Γ A i _ iha => exact V.latest _ _
  | @snoc Γ Δ A i σ τ t u _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact Space.snoc (iha ha) (ihb hb) (ihc hc)
  | @first Γ Δ A i σ t _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, _, hb, hc, _⟩ := h
    exact Space.takeFirst (ihb hb) (ihc hc)
  | @second Γ Δ A i σ t _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, _, hb, hc, _⟩ := h
    exact Space.takeLast (ihb hb) (ihc hc)
  | @snocComp Γ Δ Θ A i σ τ t _ _ _ _ iha ihb ihc ihd =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, hd, _⟩ := h
    exact Space.snocComp (iha ha) (ihb hb) (ihc hc) (ihd hd)
  | @snocId Γ A i _ iha => exact V.snocId _ _
  | @subst Γ Δ t u A σ τ _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Space.replace (iha ha) (ihb hb)
  | @substId Γ t A _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Space.substId (iha ha)
  | @substComp Γ Δ Θ σ τ t A _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact Space.substComp (iha ha) (ihb hb) (ihc hc)
  | @univ Γ i _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, _, price⟩ := h
    exact Space.university (law.levels i (Nat.le_trans price pad))
  | @univSub Γ Δ σ i _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, price⟩ := h
    exact Space.univSub (law.levels i (Nat.le_trans price pad)) (iha ha)
  | @pi Γ A A' B B' i j _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, price⟩ := h
    have z := Nat.le_trans (Nat.max_le.mpr price) pad
    exact Space.form (law.products i j z) (iha ha) (ihb hb)
  | @piSub Γ Δ A B i j σ _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, price⟩ := h
    have z := Nat.le_trans (Nat.max_le.mpr price) pad
    exact Space.piSub (law.products i j z) (iha ha) (ihb hb) (ihc hc)
  | @lam Γ A B i j t u _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, price⟩ := h
    have z := Nat.le_trans (Nat.max_le.mpr price) pad
    exact Space.abstract (law.products i j z) (law.functions _ z) (iha ha) (ihb hb) (ihc hc)
  | @app Γ A B f g t u _ _ iha ihb =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, _⟩ := h
    exact Space.application (iha ha) (ihb hb)
  | @applyLast Γ A B f g _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Space.applyLast (iha ha)
  | @beta Γ A B i j t u _ _ _ _ iha ihb ihc ihd =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _, hc, hd, _⟩ := h
    exact Space.beta (iha ha) (ihc hc) (ihd hd)
  | @eta Γ A B f _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, _⟩ := h
    exact Space.eta (iha ha)
  | @unlam Γ A B i j t _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, _, _, hc, _⟩ := h
    exact Space.unlam (ihc hc)
  | @lamSub Γ Δ A B i j t σ _ _ _ _ iha ihb ihc ihd =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, hd, price⟩ := h
    have z := Nat.le_trans (Nat.max_le.mpr price) pad
    exact Space.lamSub (Space.abstract (law.products i j z) (law.functions _ z)
      (iha ha) (ihb hb) (ihc hc)) (ihd hd)
  | @appSub Γ Δ A B f t σ _ _ _ iha ihb ihc =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, hb, hc, _⟩ := h
    exact Space.appSub (iha ha) (ihb hb) (ihc hc)
  | @declared Γ s _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, _, price⟩ := h
    exact law.symbols s (Nat.sub_le_iff_le_add.mp price) _
  | @constSub Γ Δ σ s _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, ha, price⟩ := h
    exact Space.constSub (law.symbols s (Nat.sub_le_iff_le_add.mp price) _) (iha ha)
  | @computation Γ r _ iha =>
    rw [height] at h
    simp only [Nat.max_le] at h
    obtain ⟨_, _, price⟩ := h
    exact law.equations r (Nat.sub_le_iff_le_add.mp price) _

end Trace

theorem atDepth {n : Nat} {q : PR 2} (p : access n q) :
    Provable (stage (n + 3)) (PR.WF q) := by
  obtain ⟨t,r,b⟩ := p
  apply (same_stage (n + 3) _).mpr
  apply SetLogic.Increment.in_theory (FiniteTarget.pure _) q
  intro D M w f h
  obtain ⟨d,v⟩ := (FiniteTarget.meaning ..).mp h
  obtain ⟨T,s,a⟩ := hasInterpretation (n := n + 2) f v
  obtain ⟨l⟩ := Access.reading s v.1 q
  exact Descent.read l (r.sound _ a b)

end IIR.Universes

/-! The ordinal supremum is over externally well-founded linear orders. -/
namespace IIR.Universes
open SetLogic SetLogic.PR SetLogic.Ordinal
open RecursiveMahlo (stage)
abbrev Lines (n : Nat) := {q : PR 2 //
  (Line.Strict (PR.holds q) ∧ access n q) ∧ WellFounded (PR.holds q)}

def typeOfLine (n : Nat) (q : Lines n) : Ord :=
  lineType q.val q.property.1.1 q.property.2

noncomputable def strength (n : Nat) : Ord := sup (typeOfLine n)

theorem measured {q : PR 2} (l : Line.Strict (PR.holds q))
    (w : WellFounded (PR.holds q)) {n} (h : access n q) :
    lineType q l w ≤ strength n :=
  le_sup (typeOfLine n) ⟨q, ⟨l,h⟩,w⟩

theorem below (n : Nat) : strength n ≤ o (stage (n+3)) := by
  apply sup_le
  intro x
  exact line_le ⟨x.property.1.1,atDepth x.property.1.2⟩ x.property.2

theorem increasing {n m : Nat} (e : n ≤ m) : strength n ≤ strength m := by
  apply sup_le
  intro x
  exact measured x.property.1.1 x.property.2 (monotone e x.property.1.2)

theorem cofinal : IIR.ordinal = sup strength := by
  apply le_antisymm
  · apply sup_le
    intro c
    obtain ⟨k,h⟩ := (exhaustive c.val).mp c.property.1.2
    exact le_trans (measured c.property.1.1 c.property.2 h) (le_sup strength k)
  · apply sup_le
    intro k
    apply sup_le
    intro c
    exact le_sup IIR.value ⟨c.val, ⟨c.property.1.1, (exhaustive _).mpr ⟨k,c.property.1.2⟩⟩,
      c.property.2⟩

end IIR.Universes

/-!
# No fixed finite universe bound suffices

The distinguishing program is explicit. No estimate of the height of its
positive derivation is taken for granted.
-/
namespace IIR.Universes
open SetLogic SetLogic.PR SetLogic.Ordinal
open RecursiveMahlo (stage same_stage lift_stage)
open FiniteTarget (rise_line test well)

def witness (n : Nat) : PR 2 := test (n + 3)

theorem linear (n : Nat) : Line.Strict (PR.holds (witness n)) :=
  (rise_line (n+3)).1

theorem wf (n : Nat) : WellFounded (PR.holds (witness n)) := well (n+3)

theorem bound (n : Nat) :
    o (stage (n+3)) < lineType (witness n) (linear n) (wf n) := by
  rw [RecursiveMahlo.compare (same_stage (n+3))]
  have h := bounds _ (rise_line (n+3)) (Increment.top _)
    (Increment.includes (FiniteTarget.pure (n+3))) (well (n+3))
  exact le_lt h.1 h.2.1

end IIR.Universes
