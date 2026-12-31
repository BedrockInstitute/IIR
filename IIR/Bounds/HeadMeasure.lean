module

public import IIR.Judgments.Contradiction

@[expose] public section

set_option autoImplicit false

/-!
Count the heads of the displayed tree, including the premises checking
declarations and laws. Exclude universes introduced only in the proof of
typing after erasure. -/
namespace Stratification.FiniteBounds
open IIR GeneralIIR

abbrev Head := Sum Symbol Rule

def heads {d : Display} {g : Cell} : Tree d g → List Head
  | .empty => []
  | .extend p q => heads p ++ heads q
  | .contextSymm p => heads p
  | .contextTrans p q => heads p ++ heads q
  | .arrowSymm p => heads p
  | .arrowTrans p q => heads p ++ heads q
  | .symm p => heads p
  | .trans p q => heads p ++ heads q
  | .changeEnds p q t => heads p ++ heads q ++ heads t
  | .changeBase p q => heads p ++ heads q
  | .convert p q => heads p ++ heads q
  | .terminal p => heads p
  | .unique p => heads p
  | .identity p => heads p
  | .comp p q t => heads p ++ heads q ++ heads t
  | .leftId p => heads p
  | .rightId p => heads p
  | .assoc p q t => heads p ++ heads q ++ heads t
  | .weaken p => heads p
  | .last p => heads p
  | .snoc p q t => heads p ++ heads q ++ heads t
  | .first p q t => heads p ++ heads q ++ heads t
  | .second p q t => heads p ++ heads q ++ heads t
  | .snocComp p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .snocId p => heads p
  | .subst p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .substId p => heads p
  | .substComp p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .univ _ p => heads p
  | .univSub _ p => heads p
  | .pi p q => heads p ++ heads q
  | .piSub p q t => heads p ++ heads q ++ heads t
  | .lam p q t => heads p ++ heads q ++ heads t
  | .app p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .beta p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .eta p q t => heads p ++ heads q ++ heads t
  | .lamSub p q t u => heads p ++ heads q ++ heads t ++ heads u
  | .constant s p q => [.inl s] ++ heads p ++ heads q
  | .constSub s p q t => [.inl s] ++ heads p ++ heads q ++ heads t
  | .compute r p q t => [.inr r] ++ heads p ++ heads q ++ heads t

/-- A data level counts if the signature permits branching at the full
data level and its output type can live strictly higher. The test concerns
the parameters of the primitive. It never inspects a particular branch. -/
def active (r : Levels) : List Nat :=
  if r.j ≤ r.data ∨ r.i < r.data then [] else [r.data]

/-- Charge the family, introduction, decoding, elimination and the two
associated equations. Signature codes have no charge of their own. -/
def dataLevels : Head → List Nat
  | .inl (.fam r) | .inl (.intro r) | .inl (.out r) | .inl (.elim r _) => active r
  | .inr (.out r) | .inr (.elim r _) => active r
  | _ => []

def Covers (F : Nat → Prop) (l : List Head) :=
  ∀ h ∈ l, ∀ i ∈ dataLevels h, F i

variable {F : Nat → Prop} {p q : List Head}

theorem Covers.left (e : Covers F (p ++ q)) : Covers F p :=
  fun h a => e h (List.mem_append_left q a)

theorem Covers.right (e : Covers F (p ++ q)) : Covers F q :=
  fun h a => e h (List.mem_append_right p a)

theorem allowed {r : Levels} (e : ∀ i ∈ active r, F i) : Thin.Allowed F r := by
  by_cases l : r.j ≤ r.data ∨ r.i < r.data
  · exact .inl l
  · exact .inr (e _ (by simp [active,l]))

theorem permitted {s : Symbol} (e : Covers F [.inl s]) : Thin.permitted F s := by
  have u := e _ (List.mem_singleton_self _)
  cases s <;> first | exact True.intro | exact allowed u

theorem paid {r : Rule} (e : Covers F [.inr r]) : Thin.permittedLaw F r := by
  have u := e _ (List.mem_singleton_self _)
  cases r <;> first | exact True.intro | exact allowed u

theorem whereActive {r : Levels} {i : Nat} : i ∈ active r ↔
    r.i = r.data ∧ r.data < r.j ∧ i = r.data := by
  have hi : r.i ≤ r.data := by
    unfold Levels.data
    cases r.shape <;> simp <;> omega
  by_cases e : r.j ≤ r.data ∨ r.i < r.data <;> simp [active,e] <;> omega

end Stratification.FiniteBounds

/-! Height of all displayed judgements, not just the last term. In
particular the intermediate contexts in substitutions are retained. -/
namespace Stratification.FiniteBounds
open GeneralIIR IIR

mutual
  def term : GeneralIIR.Term → Nat
    | .U i => i
    | .q => 0
    | .const s => s.cut - 2
    | .pi A B => max (term A) (term B)
    | .lam A B t => max (term A) (max (term B) (term t))
    | .app A B f t => max (max (term A) (term B)) (max (term f) (term t))
    | .sub Γ A t σ => max (max (context Γ) (term A)) (max (term t) (arrow σ))
  def arrow : GeneralIIR.Arr → Nat
    | .nil | .id | .p => 0
    | .comp Γ σ τ => max (context Γ) (max (arrow σ) (arrow τ))
    | .snoc A σ t => max (term A) (max (arrow σ) (term t))
  def context : List GeneralIIR.Term → Nat
    | [] => 0
    | A :: r => max (term A) (context r)
end

def endLevels : Cell → Nat
  | .context Γ Δ => max (context Γ) (context Δ)
  | .term Γ t u A => max (max (context Γ) (term A)) (max (term t) (term u))
  | .arrow Γ σ τ Δ => max (max (context Γ) (context Δ)) (max (arrow σ) (arrow τ))

variable {d : Display} {g : Cell}

def annotation {c : Cell} (p : Tree d c) : Nat :=
  max (endLevels c) <| match p with
  | .empty => 0
  | .extend p q => max (annotation p) (max (annotation q) (0))
  | .contextSymm p => max (annotation p) (0)
  | .contextTrans p q => max (annotation p) (max (annotation q) (0))
  | .arrowSymm p => max (annotation p) (0)
  | .arrowTrans p q => max (annotation p) (max (annotation q) (0))
  | .symm p => max (annotation p) (0)
  | .trans p q => max (annotation p) (max (annotation q) (0))
  | .changeEnds p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .changeBase p q => max (annotation p) (max (annotation q) (0))
  | .convert p q => max (annotation p) (max (annotation q) (0))
  | .terminal p => max (annotation p) (0)
  | .unique p => max (annotation p) (0)
  | .identity p => max (annotation p) (0)
  | .comp p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .leftId p => max (annotation p) (0)
  | .rightId p => max (annotation p) (0)
  | .assoc p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .weaken p => max (annotation p) (0)
  | .last p => max (annotation p) (0)
  | .snoc p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .first p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .second p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .snocComp p q t u => max (annotation p) (max (annotation q) (max (annotation t) (max (annotation u) (0))))
  | .snocId p => max (annotation p) (0)
  | .subst p q t u => max (annotation p) (max (annotation q) (max (annotation t) (max (annotation u) (0))))
  | .substId p => max (annotation p) (0)
  | .substComp p q t u => max (annotation p) (max (annotation q) (max (annotation t) (max (annotation u) (0))))
  | .univ _ p => max (annotation p) (0)
  | .univSub _ p => max (annotation p) (0)
  | .pi p q => max (annotation p) (max (annotation q) (0))
  | .piSub p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .lam p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .app p q t u => max (annotation p) (max (annotation q) (max (annotation t) (max (annotation u) (0))))
  | .beta p q t u => max (annotation p) (max (annotation q) (max (annotation t) (max (annotation u) (0))))
  | .eta p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .lamSub p q t u => max (annotation p) (max (annotation q) (max (annotation t) (max (annotation u) (0))))
  | .constant _ p q => max (annotation p) (max (annotation q) (0))
  | .constSub _ p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))
  | .compute _ p q t => max (annotation p) (max (annotation q) (max (annotation t) (0)))

end Stratification.FiniteBounds
