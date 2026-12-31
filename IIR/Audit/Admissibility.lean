module

public import IIR.Audit.Elimination

@[expose] public section

set_option autoImplicit false

/-!
# Admissibility and recovery for the released calculus

All claims concern the very same open judgement. In particular the
comparison never changes the program or picks a new witness.
-/
namespace IIR.Audited
open Write

theorem forget {g : Goal} (d : Checked g) : Deriv g := by
  induction d with
  | empty => exact Deriv.empty
  | extend _ _ a b => exact Deriv.extend a b
  | symCtx _ a => exact Deriv.symCtx a
  | transCtx _ _ a b => exact Deriv.transCtx a b
  | symSub _ a => exact Deriv.symSub a
  | transSub _ _ a b => exact Deriv.transSub a b
  | sym _ a => exact Deriv.sym a
  | trans _ _ a b => exact Deriv.trans a b
  | convSub _ _ _ a b c => exact Deriv.convSub a b c
  | convCtx _ _ a b => exact Deriv.convCtx a b
  | conv _ _ a b => exact Deriv.conv a b
  | terminal _ a => exact Deriv.terminal a
  | unique _ a => exact Deriv.unique a
  | identity _ a => exact Deriv.identity a
  | comp _ _ a b => exact Deriv.comp a b
  | leftId _ a => exact Deriv.leftId a
  | rightId _ a => exact Deriv.rightId a
  | assoc _ _ _ a b c => exact Deriv.assoc a b c
  | wk _ a => exact Deriv.wk a
  | last _ a => exact Deriv.last a
  | snoc _ _ _ a b c => exact Deriv.snoc a b c
  | first _ _ _ a b c => exact Deriv.first a b c
  | second _ _ _ a b c => exact Deriv.second a b c
  | snocComp _ _ _ _ a b c d => exact Deriv.snocComp a b c d
  | snocId _ a => exact Deriv.snocId a
  | subst _ _ a b => exact Deriv.subst a b
  | substId _ a => exact Deriv.substId a
  | substComp _ _ _ a b c => exact Deriv.substComp a b c
  | univ i _ a => exact Deriv.univ i a
  | univSub i _ a => exact Deriv.univSub i a
  | pi _ _ a b => exact Deriv.pi a b
  | piSub _ _ _ a b c => exact Deriv.piSub a b c
  | lam _ _ _ a b c => exact Deriv.lam a b c
  | app _ _ a b => exact Deriv.app a b
  | beta _ _ _ _ a b c d => exact Deriv.beta a b c d
  | eta _ a => exact Deriv.eta a
  | lamSub _ _ _ _ a b c d => exact Deriv.lamSub a b c d
  | declared r _ _ c _ => exact .declared r c
  | constSub r _ _ _ s _ _ => exact .constSub r s
  | computation r _ _ _ _ c _ _ _ => exact .computation r c

theorem check {g : Goal} (d : Deriv g) : Checked g := by
  induction d with
  | empty => exact Checked.empty
  | extend _ _ a b => exact Checked.extend a b
  | symCtx _ a => exact Checked.symCtx a
  | transCtx _ _ a b => exact Checked.transCtx a b
  | symSub _ a => exact Checked.symSub a
  | transSub _ _ a b => exact Checked.transSub a b
  | sym _ a => exact Checked.sym a
  | trans _ _ a b => exact Checked.trans a b
  | convSub _ _ _ a b c => exact Checked.convSub a b c
  | convCtx _ _ a b => exact Checked.convCtx a b
  | conv _ _ a b => exact Checked.conv a b
  | terminal _ a => exact Checked.terminal a
  | unique _ a => exact Checked.unique a
  | identity _ a => exact Checked.identity a
  | comp _ _ a b => exact Checked.comp a b
  | leftId _ a => exact Checked.leftId a
  | rightId _ a => exact Checked.rightId a
  | assoc _ _ _ a b c => exact Checked.assoc a b c
  | wk _ a => exact Checked.wk a
  | last _ a => exact Checked.last a
  | snoc _ _ _ a b c => exact Checked.snoc a b c
  | first _ _ _ a b c => exact Checked.first a b c
  | second _ _ _ a b c => exact Checked.second a b c
  | snocComp _ _ _ _ a b c d => exact Checked.snocComp a b c d
  | snocId _ a => exact Checked.snocId a
  | subst _ _ a b => exact Checked.subst a b
  | substId _ a => exact Checked.substId a
  | substComp _ _ _ a b c => exact Checked.substComp a b c
  | univ i _ a => exact Checked.univ i a
  | univSub i _ a => exact Checked.univSub i a
  | pi _ _ a b => exact Checked.pi a b
  | piSub _ _ _ a b c => exact Checked.piSub a b c
  | lam _ _ _ a b c => exact Checked.lam a b c
  | app _ _ a b => exact Checked.app a b
  | applyLast _ h =>
    obtain ⟨_,_,a,b⟩ := Regular.domains h
    exact Regular.applyLast (Regular.boundaries h).1 a b h
  | beta _ _ _ _ a b c d => exact Checked.beta a b c d
  | eta _ a => exact Checked.eta a
  | unlam _ _ _ a b h =>
    exact Regular.unlam (Regular.boundaries a).1 a b h
  | lamSub _ _ _ _ a b c d => exact Checked.lamSub a b c d
  | appSub _ _ _ h t s =>
    obtain ⟨_,_,a,b⟩ := Regular.domains h
    exact Regular.appSub (Regular.boundaries s).1 (Regular.boundaries s).2 a b h t s
  | declared r _ c =>
    obtain ⟨_,h⟩ := Script.declarations c r
    exact .declared r c h
  | constSub r _ s =>
    obtain ⟨c,d⟩ := Regular.boundaries s
    obtain ⟨_,f⟩ := Script.allTypes r
    exact .constSub r s (f.has (x := ()) d) (f.sub (x := ()) (y := ()) ⟨c,d,s⟩)
  | computation r _ c =>
    exact (Script.allLaws r).openAt c

theorem admissibility (g : Goal) : Deriv g ↔ Checked g :=
  ⟨check,forget⟩

theorem schemas {Γ : Ctx} (h : Deriv (.ctx Γ Γ)) (s : Symbol) :
    ∃ i, Checked (.ty Γ (run s.schema) i) := Script.declarations (check h) s

theorem lawTypes {Γ : Ctx} (h : Deriv (.ctx Γ Γ)) (r : Rule) :
    ∃ i, Checked (.ty Γ (run r.law.ty) i) ∧
      Checked (.has Γ (run r.law.lhs) (run r.law.ty)) ∧
      Checked (.has Γ (run r.law.rhs) (run r.law.ty)) :=
  Script.equations (check h) r

theorem access (q : SetLogic.PR 2) :
    Proves q ↔ ∃ t, Checked (.has [] t (AccAll q)) :=
  exists_congr fun _ => admissibility _

end IIR.Audited
