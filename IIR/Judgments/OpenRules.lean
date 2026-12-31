module

public import IIR.Constructors.OrdinaryReduction
public import IIR.Judgments.Telescopes

@[expose] public section

set_option autoImplicit false

/-!
The surface calculus. This inventory has only symbol declarations
and open equality judgements. No closed equation or typing witness
from another calculus occurs in the rules. Application of a function
uses one variable in the extended context, with explicit abbreviation
as in Unary. Abstracting over an already displayed context entry
implicitly carries that entry's formation and the type of its body.
-/
namespace GeneralIIR

structure Inventory where
  level : IIR.Symbol → Nat
  type : IIR.Symbol → Term
  eqn : IIR.Rule → Expose.Opened

def Inventory.localType (d : Inventory) (s : IIR.Symbol) :=
  pull [] (d.level s) (d.type s) .nil

inductive Surface (d : Inventory) : Cell → Type where
  | empty : Surface d (.ok [])
  | extend {Γ Δ A B i} :
      Surface d (.context Γ Δ) → Surface d (.term Γ A B (.U i)) →
      Surface d (.context (A :: Γ) (B :: Δ))
  | contextSymm {Γ Δ} : Surface d (.context Γ Δ) → Surface d (.context Δ Γ)
  | contextTrans {Γ Δ Θ} : Surface d (.context Γ Δ) → Surface d (.context Δ Θ) →
      Surface d (.context Γ Θ)
  | arrowSymm {Γ Δ σ τ} : Surface d (.arrow Γ σ τ Δ) → Surface d (.arrow Γ τ σ Δ)
  | arrowTrans {Γ Δ σ τ ρ} : Surface d (.arrow Γ σ τ Δ) → Surface d (.arrow Γ τ ρ Δ) →
      Surface d (.arrow Γ σ ρ Δ)
  | symm {Γ t u A} : Surface d (.term Γ t u A) → Surface d (.term Γ u t A)
  | trans {Γ t u v A} : Surface d (.term Γ t u A) → Surface d (.term Γ u v A) →
      Surface d (.term Γ t v A)
  | changeEnds {Γ Γ' Δ Δ' σ τ} :
      Surface d (.context Γ Γ') → Surface d (.context Δ Δ') →
      Surface d (.arrow Γ σ τ Δ) → Surface d (.arrow Γ' σ τ Δ')
  | changeBase {Γ Δ t u A} :
      Surface d (.context Γ Δ) → Surface d (.term Γ t u A) → Surface d (.term Δ t u A)
  | convert {Γ t u A B i} :
      Surface d (.term Γ t u A) → Surface d (.term Γ A B (.U i)) → Surface d (.term Γ t u B)

  | terminal {Γ} : Surface d (.ok Γ) → Surface d (.map Γ .nil [])
  | unique {Γ σ} : Surface d (.map Γ σ []) → Surface d (.arrow Γ σ .nil [])
  | identity {Γ} : Surface d (.ok Γ) → Surface d (.map Γ .id Γ)
  | comp {Γ Δ Δ' Θ σ τ ρ θ} :
      Surface d (.context Δ Δ') → Surface d (.arrow Δ σ τ Θ) → Surface d (.arrow Γ ρ θ Δ) →
      Surface d (.arrow Γ (.comp Δ σ ρ) (.comp Δ' τ θ) Θ)
  | leftId {Γ Δ σ} : Surface d (.map Γ σ Δ) →
      Surface d (.arrow Γ (.comp Δ .id σ) σ Δ)
  | rightId {Γ Δ σ} : Surface d (.map Γ σ Δ) →
      Surface d (.arrow Γ (.comp Γ σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Surface d (.map Θ σ Ξ) → Surface d (.map Δ τ Θ) → Surface d (.map Γ ρ Δ) →
      Surface d (.arrow Γ (.comp Δ (.comp Θ σ τ) ρ) (.comp Θ σ (.comp Δ τ ρ)) Ξ)
  | weaken {Γ A i} : Surface d (.ty Γ A i) → Surface d (.map (A :: Γ) .p Γ)
  | last {Γ A i} : Surface d (.ty Γ A i) →
      Surface d (.has (A :: Γ) .q (pull Γ i A .p))
  | snoc {Γ Δ A A' i σ τ t u} :
      Surface d (.term Δ A A' (.U i)) → Surface d (.arrow Γ σ τ Δ) →
      Surface d (.term Γ t u (pull Δ i A σ)) →
      Surface d (.arrow Γ (.snoc A σ t) (.snoc A' τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Surface d (.ty Δ A i) → Surface d (.map Γ σ Δ) → Surface d (.has Γ t (pull Δ i A σ)) →
      Surface d (.arrow Γ (.comp (A :: Δ) .p (.snoc A σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Surface d (.ty Δ A i) → Surface d (.map Γ σ Δ) → Surface d (.has Γ t (pull Δ i A σ)) →
      Surface d (.term Γ (.sub (A :: Δ) (pull Δ i A .p) .q (.snoc A σ t)) t (pull Δ i A σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Surface d (.ty Θ A i) → Surface d (.map Δ σ Θ) → Surface d (.has Δ t (pull Θ i A σ)) →
      Surface d (.map Γ τ Δ) →
      Surface d (.arrow Γ (.comp Δ (.snoc A σ t) τ)
        (.snoc A (.comp Δ σ τ) (.sub Δ (pull Θ i A σ) t τ)) (A :: Θ))
  | snocId {Γ A i} :
      Surface d (.ty Γ A i) → Surface d (.arrow (A :: Γ) (.snoc A .p .q) .id (A :: Γ))

  | subst {Γ Δ Δ' A A' i t u σ τ} :
      Surface d (.context Δ Δ') → Surface d (.term Δ A A' (.U i)) →
      Surface d (.term Δ t u A) → Surface d (.arrow Γ σ τ Δ) →
      Surface d (.term Γ (.sub Δ A t σ) (.sub Δ' A' u τ) (pull Δ i A σ))
  | substId {Γ A t} :
      Surface d (.has Γ t A) → Surface d (.term Γ (.sub Γ A t .id) t A)
  | substComp {Γ Δ Θ A i σ τ t} :
      Surface d (.ty Θ A i) → Surface d (.has Θ t A) → Surface d (.map Δ σ Θ) → Surface d (.map Γ τ Δ) →
      Surface d (.term Γ (.sub Δ (pull Θ i A σ) (.sub Θ A t σ) τ)
        (.sub Θ A t (.comp Δ σ τ)) (pull Θ i A (.comp Δ σ τ)))
  | univ {Γ} (i : Nat) : Surface d (.ok Γ) → Surface d (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Surface d (.map Γ σ Δ) →
      Surface d (.term Γ (.sub Δ (.U (i+1)) (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Surface d (.term Γ A A' (.U i)) → Surface d (.term (A :: Γ) B B' (.U j)) →
      Surface d (.term Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Surface d (.ty Δ A i) → Surface d (.ty (A :: Δ) B j) → Surface d (.map Γ σ Δ) →
      Surface d (.term Γ (pull Δ (max i j) (.pi A B) σ)
        (.pi (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))) (.U (max i j)))

  | lam {Γ A A' B B' i j t u} :
      Surface d (.term Γ A A' (.U i)) → Surface d (.term (A :: Γ) B B' (.U j)) →
      Surface d (.term (A :: Γ) t u B) →
      Surface d (.term Γ (.lam A B t) (.lam A' B' u) (.pi A B))
  | openPi {Γ A A' B B' i j f g} :
      Surface d (.term Γ A A' (.U i)) → Surface d (.term (A :: Γ) B B' (.U j)) →
      Surface d (.term Γ f g (.pi A B)) →
      Surface d (.term (A :: Γ) (applyLast Γ i j A B f) (applyLast Γ i j A' B' g) B)
  | openLam {Γ A B i j t} :
      Surface d (.ty Γ A i) → Surface d (.ty (A :: Γ) B j) →
      Surface d (.has (A :: Γ) t B) →
      Surface d (.term (A :: Γ) (applyLast Γ i j A B (.lam A B t)) t B)
  | abbrevCall {Γ A B i j f t} :
      Surface d (.ty Γ A i) → Surface d (.ty (A :: Γ) B j) →
      Surface d (.has Γ f (.pi A B)) → Surface d (.has Γ t A) →
      Surface d (.has Γ (.sub (A :: Γ) B (applyLast Γ i j A B f) (.atArg A t))
        (inst Γ j A B t)) →
      Surface d (.term Γ (.app A B f t)
        (.sub (A :: Γ) B (applyLast Γ i j A B f) (.atArg A t)) (inst Γ j A B t))
  | eta {Γ A B i j f} :
      Surface d (.ty Γ A i) → Surface d (.ty (A :: Γ) B j) → Surface d (.has Γ f (.pi A B)) →
      Surface d (.term Γ (.lam A B (applyLast Γ i j A B f)) f (.pi A B))
  | lamSub {Γ Δ A B i j t σ} :
      Surface d (.ty Δ A i) → Surface d (.ty (A :: Δ) B j) → Surface d (.has (A :: Δ) t B) →
      Surface d (.map Γ σ Δ) →
      Surface d (.term Γ (.sub Δ (.pi A B) (.lam A B t) σ)
        (.lam (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))
          (.sub (A :: Δ) B t (.lift Γ A σ))) (pull Δ (max i j) (.pi A B) σ))

  | abstractLast {Γ A B t u} :
      Surface d (.term (A :: Γ) t u B) →
      Surface d (.term Γ (.lam A B t) (.lam A B u) (.pi A B))
  | constant {Γ} (s : IIR.Symbol) : Surface d (.ok Γ) →
      Surface d (.has Γ (.const s) (d.localType s))
  | constSub {Γ Δ σ} (s : IIR.Symbol) :
      Surface d (.ok Γ) → Surface d (.map Γ σ Δ) →
      Surface d (.term Γ (.sub Δ (d.localType s) (.const s) σ) (.const s) (d.localType s))
  | equation (r : IIR.Rule) : Surface d (d.eqn r).goal

namespace Expose
variable {d : Display} {c : Inventory}

def inventory (e : Table d) : Inventory :=
  ⟨d.level, d.type, fun r => (e r).strip []⟩

def Prefix.wrap {Γ : Context} {n : Nat} {C t u : Term}
    (p : Prefix n C t u) (k : Surface c (p.strip Γ).goal) :
    Surface c (.term Γ t u C) := by
  cases p with
  | here => exact k
  | more p => exact .abstractLast (wrap p k)
termination_by structural p

end Expose
end GeneralIIR

/-!
Structural translations in both directions on all three judgement
sorts, parametric in the inventory and its opening certificates.
-/
namespace GeneralIIR
open Expose
variable {d : Display} {g : Cell}

def Unary.surface (e : Table d) {g : Cell} : Unary d g → Surface (inventory e) g
  | .empty => .empty
  | .extend p q => .extend (surface e p) (surface e q)
  | .contextSymm p => .contextSymm (surface e p)
  | .contextTrans p q => .contextTrans (surface e p) (surface e q)
  | .arrowSymm p => .arrowSymm (surface e p)
  | .arrowTrans p q => .arrowTrans (surface e p) (surface e q)
  | .symm p => .symm (surface e p)
  | .trans p q => .trans (surface e p) (surface e q)
  | .changeEnds p q t => .changeEnds (surface e p) (surface e q) (surface e t)
  | .changeBase p q => .changeBase (surface e p) (surface e q)
  | .convert p q => .convert (surface e p) (surface e q)
  | .terminal p => .terminal (surface e p)
  | .unique p => .unique (surface e p)
  | .identity p => .identity (surface e p)
  | .comp p q t => .comp (surface e p) (surface e q) (surface e t)
  | .leftId p => .leftId (surface e p)
  | .rightId p => .rightId (surface e p)
  | .assoc p q t => .assoc (surface e p) (surface e q) (surface e t)
  | .weaken p => .weaken (surface e p)
  | .last p => .last (surface e p)
  | .snoc p q t => .snoc (surface e p) (surface e q) (surface e t)
  | .first p q t => .first (surface e p) (surface e q) (surface e t)
  | .second p q t => .second (surface e p) (surface e q) (surface e t)
  | .snocComp p q t y => .snocComp (surface e p) (surface e q) (surface e t) (surface e y)
  | .snocId p => .snocId (surface e p)
  | .subst p q t y => .subst (surface e p) (surface e q) (surface e t) (surface e y)
  | .substId p => .substId (surface e p)
  | .substComp p q t y => .substComp (surface e p) (surface e q) (surface e t) (surface e y)
  | .univ i p => .univ i (surface e p)
  | .univSub i p => .univSub i (surface e p)
  | .pi p q => .pi (surface e p) (surface e q)
  | .piSub p q t => .piSub (surface e p) (surface e q) (surface e t)
  | .lam p q t => .lam (surface e p) (surface e q) (surface e t)
  | .openPi p q t => .openPi (surface e p) (surface e q) (surface e t)
  | .openLam p q t => .openLam (surface e p) (surface e q) (surface e t)
  | .abbrevCall p q t y z => .abbrevCall (surface e p) (surface e q) (surface e t) (surface e y) (surface e z)
  | .eta p q t => .eta (surface e p) (surface e q) (surface e t)
  | .lamSub p q t y => .lamSub (surface e p) (surface e q) (surface e t) (surface e y)
  | .constant s c _ => .constant s (surface e c)
  | .constSub s c σ _ => .constSub s (surface e c) (surface e σ)
  | .compute r _ _ _ => (e r).wrap (.equation r)

def Tree.surface (e : Table d) (k : Tree d g) : Surface (inventory e) g :=
  k.unary.surface e

def Surface.toTree (e : Table d) (h : Legal d) {g : Cell} : Surface (inventory e) g → Tree d g
  | .empty => .empty
  | .extend p q => .extend (toTree e h p) (toTree e h q)
  | .contextSymm p => .contextSymm (toTree e h p)
  | .contextTrans p q => .contextTrans (toTree e h p) (toTree e h q)
  | .arrowSymm p => .arrowSymm (toTree e h p)
  | .arrowTrans p q => .arrowTrans (toTree e h p) (toTree e h q)
  | .symm p => .symm (toTree e h p)
  | .trans p q => .trans (toTree e h p) (toTree e h q)
  | .changeEnds p q t => .changeEnds (toTree e h p) (toTree e h q) (toTree e h t)
  | .changeBase p q => .changeBase (toTree e h p) (toTree e h q)
  | .convert p q => .convert (toTree e h p) (toTree e h q)
  | .terminal p => .terminal (toTree e h p)
  | .unique p => .unique (toTree e h p)
  | .identity p => .identity (toTree e h p)
  | .comp p q t => .comp (toTree e h p) (toTree e h q) (toTree e h t)
  | .leftId p => .leftId (toTree e h p)
  | .rightId p => .rightId (toTree e h p)
  | .assoc p q t => .assoc (toTree e h p) (toTree e h q) (toTree e h t)
  | .weaken p => .weaken (toTree e h p)
  | .last p => .last (toTree e h p)
  | .snoc p q t => .snoc (toTree e h p) (toTree e h q) (toTree e h t)
  | .first p q t => .first (toTree e h p) (toTree e h q) (toTree e h t)
  | .second p q t => .second (toTree e h p) (toTree e h q) (toTree e h t)
  | .snocComp p q t y => .snocComp (toTree e h p) (toTree e h q) (toTree e h t) (toTree e h y)
  | .snocId p => .snocId (toTree e h p)
  | .subst p q t y => .subst (toTree e h p) (toTree e h q) (toTree e h t) (toTree e h y)
  | .substId p => .substId (toTree e h p)
  | .substComp p q t y => .substComp (toTree e h p) (toTree e h q) (toTree e h t) (toTree e h y)
  | .univ i p => .univ i (toTree e h p)
  | .univSub i p => .univSub i (toTree e h p)
  | .pi p q => .pi (toTree e h p) (toTree e h q)
  | .piSub p q t => .piSub (toTree e h p) (toTree e h q) (toTree e h t)
  | .lam p q t => .lam (toTree e h p) (toTree e h q) (toTree e h t)
  | .openPi p q t => .lastAcross (toTree e h p) (toTree e h q) (toTree e h t)
  | .openLam p q t => .unlam (toTree e h p) (toTree e h q) (toTree e h t)
  | .abbrevCall p q t y _ => .call (toTree e h p) (toTree e h q) (toTree e h t) (toTree e h y)
  | .eta p q t => .eta (toTree e h p) (toTree e h q) (toTree e h t)
  | .lamSub p q t y => .lamSub (toTree e h p) (toTree e h q) (toTree e h t) (toTree e h y)
  | .abstractLast k =>
      let p := toTree e h k
      .lam p.base.top p.typeOf p
  | .constant s c => .constant s (toTree e h c) (h.declaration s)
  | .constSub s c σ => .constSub s (toTree e h c) (toTree e h σ) (h.declaration s)
  | .equation r => (e r).opening (h.computation r).equation

def Surface.toUnary (e : Table d) (h : Legal d) (k : Surface (inventory e) g) : Unary d g :=
  (k.toTree e h).unary

end GeneralIIR

/-! The canonical table opens at the advertised, rule-specific arity.
All parameters, including an arbitrary neutral signature, are variables.
-/
namespace GeneralIIR.Builder
open Expose
set_option maxRecDepth 3500
set_option maxHeartbeats 800000

def binders : Table finished.display
  | .proj₁ _ _ => .more (.more (.more (.more .here)))
  | .proj₂ _ _ => .more (.more (.more (.more .here)))
  | .surjective _ _ => .more (.more (.more .here))
  | .singleton _ => .more .here
  | .boolean _ _ => .more (.more (.more .here))
  | .transport _ _ => .more (.more (.more (.more .here)))
  | .stop ⟨.plain,_,_⟩ _ => .more (.more (.more (.more (.more (.more .here)))))
  | .stop ⟨.indexed _,_,_⟩ _ => .more (.more (.more (.more (.more (.more (.more (.more .here)))))))
  | .arg ⟨.plain,_,_⟩ _ => .more (.more (.more (.more (.more (.more (.more .here))))))
  | .arg ⟨.indexed _,_,_⟩ _ => .more (.more (.more (.more (.more (.more (.more (.more .here)))))))
  | .recField ⟨.plain,_,_⟩ _ => .more (.more (.more (.more (.more (.more (.more .here))))))
  | .recField ⟨.indexed _,_,_⟩ _ => .more (.more (.more (.more (.more (.more (.more (.more (.more .here))))))))
  | .out ⟨.plain,_,_⟩ => .more (.more (.more .here))
  | .out ⟨.indexed _,_,_⟩ => .more (.more (.more (.more (.more .here))))
  | .elim ⟨.plain,_,_⟩ _ => .more (.more (.more (.more (.more .here))))
  | .elim ⟨.indexed _,_,_⟩ _ => .more (.more (.more (.more (.more (.more (.more .here))))))

def row (r : IIR.Rule) := (binders r).strip []

theorem row_arity (r : IIR.Rule) : (row r).ctx.length = arity r :=
  (binders r).length []

def openRow {r : IIR.Rule} (s : Side finished.display r) : Tree finished.display (row r).goal :=
  (binders r).opening (Tree.compute r s.typ s.lhs s.rhs)

theorem everyRow (r : IIR.Rule) : Nonempty (Tree finished.display (row r).goal) :=
  by obtain ⟨s⟩ := ready.computation r; exact ⟨openRow s⟩

theorem specialize {Γ : Context} {σ : Arr} (r : IIR.Rule)
    (s : Tree finished.display (.map Γ σ (row r).ctx)) :
    Nonempty (Tree finished.display
      (Prefix.over (row r) Γ σ (Grade.height finished.display (row r).ctx (row r).left))) := by
  obtain ⟨e⟩ := everyRow r
  exact ⟨.reflSubst e.typeOf e s⟩

theorem closed_iff_open (r : IIR.Rule) :
    Nonempty (Tree finished.display
      (.term [] (finished.display.lhs r) (finished.display.rhs r) (finished.display.lawType r))) ↔
    Nonempty (Tree finished.display (row r).goal) :=
  ⟨fun ⟨k⟩ => ⟨(binders r).opening k⟩,fun ⟨k⟩ => ⟨(binders r).closing (Γ := []) k⟩⟩

end GeneralIIR.Builder

/-!
Derivability for the fixed table. At each leaf only the row actually
used is requested. We never select an infinite family of derivations.
-/
namespace GeneralIIR
open Expose
variable {d : Display}

structure Rows (d : Display) : Prop where
  declaration (s) : Nonempty (Tree d (.ty [] (d.type s) (d.level s)))
  law (r) : Nonempty (Side d r)

theorem Surface.recheck (e : Table d) (h : Rows d) {g : Cell} :
    Surface (inventory e) g → Nonempty (Tree d g)
  | .empty => by
      exact ⟨.empty⟩
  | .extend p q => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      exact ⟨.extend p q⟩
  | .contextSymm p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.contextSymm p⟩
  | .contextTrans p q => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      exact ⟨.contextTrans p q⟩
  | .arrowSymm p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.arrowSymm p⟩
  | .arrowTrans p q => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      exact ⟨.arrowTrans p q⟩
  | .symm p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.symm p⟩
  | .trans p q => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      exact ⟨.trans p q⟩
  | .changeEnds p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.changeEnds p q t⟩
  | .changeBase p q => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      exact ⟨.changeBase p q⟩
  | .convert p q => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      exact ⟨.convert p q⟩
  | .terminal p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.terminal p⟩
  | .unique p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.unique p⟩
  | .identity p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.identity p⟩
  | .comp p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.comp p q t⟩
  | .leftId p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.leftId p⟩
  | .rightId p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.rightId p⟩
  | .assoc p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.assoc p q t⟩
  | .weaken p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.weaken p⟩
  | .last p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.last p⟩
  | .snoc p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.snoc p q t⟩
  | .first p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.first p q t⟩
  | .second p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.second p q t⟩
  | .snocComp p q t y => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      obtain ⟨y⟩ := recheck e h y
      exact ⟨.snocComp p q t y⟩
  | .snocId p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.snocId p⟩
  | .subst p q t y => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      obtain ⟨y⟩ := recheck e h y
      exact ⟨.subst p q t y⟩
  | .substId p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.substId p⟩
  | .substComp p q t y => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      obtain ⟨y⟩ := recheck e h y
      exact ⟨.substComp p q t y⟩
  | .univ i p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.univ i p⟩
  | .univSub i p => by
      obtain ⟨p⟩ := recheck e h p
      exact ⟨.univSub i p⟩
  | .pi p q => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      exact ⟨.pi p q⟩
  | .piSub p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.piSub p q t⟩
  | .lam p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.lam p q t⟩
  | .openPi p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.lastAcross p q t⟩
  | .openLam p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.unlam p q t⟩
  | .abbrevCall p q t y _ => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      obtain ⟨y⟩ := recheck e h y
      exact ⟨.call p q t y⟩
  | .eta p q t => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      exact ⟨.eta p q t⟩
  | .lamSub p q t y => by
      obtain ⟨p⟩ := recheck e h p
      obtain ⟨q⟩ := recheck e h q
      obtain ⟨t⟩ := recheck e h t
      obtain ⟨y⟩ := recheck e h y
      exact ⟨.lamSub p q t y⟩
  | .abstractLast k => by
      obtain ⟨p⟩ := recheck e h k
      exact ⟨.lam p.base.top p.typeOf p⟩
  | .constant s c => by
      obtain ⟨p⟩ := recheck e h c
      obtain ⟨a⟩ := h.declaration s
      exact ⟨.constant s p a⟩
  | .constSub s c σ => by
      obtain ⟨p⟩ := recheck e h c
      obtain ⟨q⟩ := recheck e h σ
      obtain ⟨a⟩ := h.declaration s
      exact ⟨.constSub s p q a⟩
  | .equation r => by
      obtain ⟨p⟩ := h.law r
      exact ⟨(e r).opening p.equation⟩

namespace Builder

def standard : Inventory := inventory binders

theorem rows : Rows finished.display := ⟨ready.declaration,ready.computation⟩

theorem correspondence (g : Cell) :
    Nonempty (Surface standard g) ↔ Nonempty (Tree finished.display g) :=
  ⟨fun ⟨p⟩ => p.recheck binders rows, fun ⟨p⟩ => ⟨p.surface binders⟩⟩

theorem closed (A : Term) :
    (∃ t, Nonempty (Surface standard (.has [] t A))) ↔
    (∃ t, Nonempty (Tree finished.display (.has [] t A))) :=
  ⟨fun ⟨t,h⟩ => ⟨t,(correspondence _).mp h⟩,
   fun ⟨t,h⟩ => ⟨t,(correspondence _).mpr h⟩⟩

end Builder
end GeneralIIR
