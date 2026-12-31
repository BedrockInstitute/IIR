module

public import IIR.Constructible.Admissibility

@[expose] public section

set_option autoImplicit false

/-!
# Adding V=L to individual stages and to their external union

The statement about provably well-founded relations is pointwise in
the primitive recursive code and does not require linearity.
-/
namespace MahloDomains.Godel
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {T : AxSet} {A : F 0} {D : Type} {M : Model D}

inductive WithL (T : AxSet) : AxSet where
  | base {A : F 0} : T A → WithL T A
  | ax : WithL T axiomL

theorem sameModels (s : Kernel.Stable T) (e : Extensional M) :
    Models M (WithL T) ↔ Models M (Kernel.Augment T) := by
  constructor
  · intro h _ a
    cases a with
    | base t => exact h (.base t)
    | ax => exact (sameAxiom (s.kp fun _ q => h (.base q)) e).mp (h .ax)
  intro h _ a
  cases a with
  | base t => exact h (.base t)
  | ax => exact (sameAxiom (s.kp fun _ q => h (.base q)) e).mpr (h .ax)

theorem derivations (s : Kernel.Stable T) (a : Pure A) :
    Provable (WithL T) A ↔ Provable (Kernel.Augment T) A := by
  have u : ∀ ⦃c⦄, WithL T c → Pure c := by
    intro c b
    cases b with
    | base t => exact s.pure t
    | ax => exact .each dConstructible.valid
  have v : ∀ ⦃c⦄, Kernel.Augment T c → Pure c := by
    intro c b
    cases b with
    | base t => exact s.pure t
    | ax => exact .each Kernel.dMade.valid
  constructor
  · intro h
    apply complete_extensional (.base s.extAx) v a
    intro D M e k
    letI := (s.kp fun _ t => k (.base t)).nonempty
    exact sound ((sameModels s e).mpr k) h
  intro h
  apply complete_extensional (.base s.extAx) u a
  intro D M e k
  letI := (s.kp fun _ t => k (.base t)).nonempty
  exact sound ((sameModels s e).mp k) h

theorem numbers (s : Kernel.Stable T) (c : Numbers.Formula 0) :
    Provable (WithL T) (Numbers.sentence c) ↔ Provable T (Numbers.sentence c) :=
  (derivations s (Numbers.pure_sentence c)).trans (s.numbers c)

theorem codes (s : Kernel.Stable T) (b : Kernel.Pairable T) (q : PR 2) :
    Provable (WithL T) (PR.WF q) ↔ Provable T (PR.WF q) :=
  (derivations s (PR.pure_wf q)).trans (s.codes b q)

theorem value (s : Kernel.Stable T) (b : Kernel.Pairable T) :
    o (WithL T) = o T :=
  le_antisymm (Increment.relation fun q => (codes s b q).mp)
    (Increment.relation fun q => (codes s b q).mpr)

theorem values (i : Nat) :
    o (WithL (stage i)) = o (stage i) ∧
    o (WithL (add KPl i)) = o (add KPl i) ∧
    o (WithL (add KPM i)) = o (add KPM i) ∧
    o (WithL external) = o external :=
  ⟨value (Kernel.stableStage i) (Kernel.twoInStage i),
    value (Kernel.coverBase.added i) (Kernel.twoInLimit.added i),
    value (Kernel.mahloBase.added i) (Kernel.twoInMahlo.added i),
    value Kernel.stableExternal Kernel.twoInExternal⟩

theorem externalCodes (q : PR 2) :
    Provable (WithL external) (PR.WF q) ↔ Provable external (PR.WF q) :=
  codes Kernel.stableExternal Kernel.twoInExternal q

end MahloDomains.Godel

/-!
# A check against unrestricted identification of the two hierarchies

At index one the bounded iteration gives ω+1 and the Gödel hierarchy
gives one. The two continue to differ at every nonzero index through ω.
-/
namespace MahloDomains.Godel
open SetLogic Seven.Graph Stratification.Hierarchy
variable {D : Type} {M : Model D} {w α C X : D}

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem distinct (t : Origin.Ordinal M α) (n : ∃ x, M.mem x α) (s : sub M.mem α w)
    (c : Stage M w α C) (p : Layer M w α X) : C ≠ X := by
  obtain ⟨x,b⟩ := n
  obtain ⟨_,_,r⟩ := c.children e b
  rintro rfl
  exact Origin.no_self k e w (s _ ((height k e o _ t _ p).2.2 _ r.2.2.2.1 o.1.1))

theorem atOne :
    ∃ z a C, empty M.mem z ∧ PR.Follows M z a ∧ Stage M w a C ∧ Layer M w a a ∧
      PR.Follows M w C ∧ C ≠ a := by
  obtain ⟨z,l,r⟩ := Origin.first_member k e o.1
  obtain ⟨a,u,f⟩ := Origin.has_next k e o.1 l
  obtain ⟨C,c⟩ := stages k e w a
  obtain ⟨X,p⟩ := layers k e w a
  have v (x : D) (b : M.mem x a) : x = z :=
    (f.2.2 x b).resolve_left (r x)
  have t : X = a := by
    apply e
    intro x
    constructor
    · intro m
      obtain ⟨i,b,Y,B,h,g,y⟩ := p.origin e m
      obtain rfl := v i b
      have eq : x = i :=
        e _ _ fun j => iff_of_false (fun d => h.initial e r j (Def.subsets g y j d)) (r j)
      exact eq.symm ▸ b
    exact (height k e o _ (o.1.1.lower u) _ p).1 x
  subst X
  obtain ⟨_,_,d⟩ := c.children e f.1
  refine ⟨z,a,C,r,f,c,p,⟨d.2.2.2.1,d.2.2.1,?_⟩,
    distinct k e o (o.1.1.lower u) ⟨z,f.1⟩ (fun _ => o.1.1.1 _ u _) c p⟩
  intro x h
  obtain ⟨i,b,B,g,m⟩ := c.origins e h
  obtain rfl := v i b
  have n : empty M.mem B := by
    intro t q
    obtain ⟨y,l,_⟩ := g.origins e q
    exact r y l
  rcases m with t|rfl|t|t|t|t|t|t
  · exact (n _ t).elim
  · have eq := e _ _ fun j => iff_of_false (n j) (r j)
    exact .inl (eq.symm ▸ l)
  · exact .inl t
  · exact .inr t
  all_goals exact (n _ t.choose_spec.1).elim

end MahloDomains.Godel
