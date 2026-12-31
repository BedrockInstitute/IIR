module

public import IIR.Effective.Enumeration

@[expose] public section

set_option autoImplicit false

/-!
# Checking finite IIR derivations

One tree is read as a list of rows. Each node gives the arguments of one
inference and points to an earlier list of rows. A row adds its conclusion
only if all its premises have already been accepted.
-/
namespace IIR.Effective
open SetLogic.Code (Tree)
open SetLogic.Code.Tree
open Expr Goal

def All : List Goal → Prop
  | [] => True
  | g :: gs => Deriv g ∧ All gs

structure Inference where
  needs : List Goal
  result : Goal
  valid : All needs → Deriv result

@[local simp] theorem digit_lit (n : Nat) : digit (lit n) = n := rfl

def read : Tree → Inference
  | .lit 0 =>
    ⟨[], .ctx [] [],
     fun _ => @IIR.Deriv.empty⟩
  | .fork (.lit 1) (.fork Γ (.fork Δ (.fork A (.fork B i)))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let A := readTerm A
    let B := readTerm B
    let i := digit i
    ⟨[.ctx Γ Δ, .tm Γ A B (.U i)], .ctx (A :: Γ) (B :: Δ),
     fun h => @IIR.Deriv.extend Γ Δ A B i h.1 h.2.1⟩
  | .fork (.lit 2) (.fork Γ Δ) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    ⟨[.ctx Γ Δ], .ctx Δ Γ,
     fun h => @IIR.Deriv.symCtx Γ Δ h.1⟩
  | .fork (.lit 3) (.fork Γ (.fork Δ Θ)) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let Θ := readCtx Θ
    ⟨[.ctx Γ Δ, .ctx Δ Θ], .ctx Γ Θ,
     fun h => @IIR.Deriv.transCtx Γ Δ Θ h.1 h.2.1⟩
  | .fork (.lit 4) (.fork Γ (.fork σ (.fork τ Δ))) =>
    let Γ := readCtx Γ
    let σ := readSub σ
    let τ := readSub τ
    let Δ := readCtx Δ
    ⟨[.sub Γ σ τ Δ], .sub Γ τ σ Δ,
     fun h => @IIR.Deriv.symSub Γ σ τ Δ h.1⟩
  | .fork (.lit 5) (.fork Γ (.fork σ (.fork τ (.fork υ Δ)))) =>
    let Γ := readCtx Γ
    let σ := readSub σ
    let τ := readSub τ
    let υ := readSub υ
    let Δ := readCtx Δ
    ⟨[.sub Γ σ τ Δ, .sub Γ τ υ Δ], .sub Γ σ υ Δ,
     fun h => @IIR.Deriv.transSub Γ σ τ υ Δ h.1 h.2.1⟩
  | .fork (.lit 6) (.fork Γ (.fork t (.fork u A))) =>
    let Γ := readCtx Γ
    let t := readTerm t
    let u := readTerm u
    let A := readTerm A
    ⟨[.tm Γ t u A], .tm Γ u t A,
     fun h => @IIR.Deriv.sym Γ t u A h.1⟩
  | .fork (.lit 7) (.fork Γ (.fork t (.fork u (.fork v A)))) =>
    let Γ := readCtx Γ
    let t := readTerm t
    let u := readTerm u
    let v := readTerm v
    let A := readTerm A
    ⟨[.tm Γ t u A, .tm Γ u v A], .tm Γ t v A,
     fun h => @IIR.Deriv.trans Γ t u v A h.1 h.2.1⟩
  | .fork (.lit 8) (.fork Γ (.fork Γ' (.fork σ (.fork τ (.fork Δ Δ'))))) =>
    let Γ := readCtx Γ
    let Γ' := readCtx Γ'
    let σ := readSub σ
    let τ := readSub τ
    let Δ := readCtx Δ
    let Δ' := readCtx Δ'
    ⟨[.ctx Γ Γ', .ctx Δ Δ', .sub Γ σ τ Δ], .sub Γ' σ τ Δ',
     fun h => @IIR.Deriv.convSub Γ Γ' σ τ Δ Δ' h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 9) (.fork Γ (.fork Δ (.fork t (.fork u A)))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let t := readTerm t
    let u := readTerm u
    let A := readTerm A
    ⟨[.ctx Γ Δ, .tm Γ t u A], .tm Δ t u A,
     fun h => @IIR.Deriv.convCtx Γ Δ t u A h.1 h.2.1⟩
  | .fork (.lit 10) (.fork Γ (.fork t (.fork u (.fork A (.fork B i))))) =>
    let Γ := readCtx Γ
    let t := readTerm t
    let u := readTerm u
    let A := readTerm A
    let B := readTerm B
    let i := digit i
    ⟨[.tm Γ t u A, .tm Γ A B (.U i)], .tm Γ t u B,
     fun h => @IIR.Deriv.conv Γ t u A B i h.1 h.2.1⟩
  | .fork (.lit 11) Γ =>
    let Γ := readCtx Γ
    ⟨[.ctx Γ Γ], .mor Γ .nil [],
     fun h => @IIR.Deriv.terminal Γ h.1⟩
  | .fork (.lit 12) (.fork Γ σ) =>
    let Γ := readCtx Γ
    let σ := readSub σ
    ⟨[.mor Γ σ []], .sub Γ σ .nil [],
     fun h => @IIR.Deriv.unique Γ σ h.1⟩
  | .fork (.lit 13) Γ =>
    let Γ := readCtx Γ
    ⟨[.ctx Γ Γ], .mor Γ .id Γ,
     fun h => @IIR.Deriv.identity Γ h.1⟩
  | .fork (.lit 14) (.fork Γ (.fork Δ (.fork Θ (.fork σ (.fork τ (.fork ρ θ)))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let Θ := readCtx Θ
    let σ := readSub σ
    let τ := readSub τ
    let ρ := readSub ρ
    let θ := readSub θ
    ⟨[.sub Δ σ τ Θ, .sub Γ ρ θ Δ], .sub Γ (.comp σ ρ) (.comp τ θ) Θ,
     fun h => @IIR.Deriv.comp Γ Δ Θ σ τ ρ θ h.1 h.2.1⟩
  | .fork (.lit 15) (.fork Γ (.fork σ Δ)) =>
    let Γ := readCtx Γ
    let σ := readSub σ
    let Δ := readCtx Δ
    ⟨[.mor Γ σ Δ], .sub Γ (.comp .id σ) σ Δ,
     fun h => @IIR.Deriv.leftId Γ σ Δ h.1⟩
  | .fork (.lit 16) (.fork Γ (.fork σ Δ)) =>
    let Γ := readCtx Γ
    let σ := readSub σ
    let Δ := readCtx Δ
    ⟨[.mor Γ σ Δ], .sub Γ (.comp σ .id) σ Δ,
     fun h => @IIR.Deriv.rightId Γ σ Δ h.1⟩
  | .fork (.lit 17) (.fork Γ (.fork Δ (.fork Θ (.fork Ξ (.fork σ (.fork τ ρ)))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let Θ := readCtx Θ
    let Ξ := readCtx Ξ
    let σ := readSub σ
    let τ := readSub τ
    let ρ := readSub ρ
    ⟨[.mor Θ σ Ξ, .mor Δ τ Θ, .mor Γ ρ Δ], .sub Γ (.comp (.comp σ τ) ρ) (.comp σ (.comp τ ρ)) Ξ,
     fun h => @IIR.Deriv.assoc Γ Δ Θ Ξ σ τ ρ h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 18) (.fork Γ (.fork A i)) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let i := digit i
    ⟨[.ty Γ A i], .mor (A :: Γ) .p Γ,
     fun h => @IIR.Deriv.wk Γ A i h.1⟩
  | .fork (.lit 19) (.fork Γ (.fork A i)) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let i := digit i
    ⟨[.ty Γ A i], .has (A :: Γ) .q A.wk,
     fun h => @IIR.Deriv.last Γ A i h.1⟩
  | .fork (.lit 20) (.fork Γ (.fork Δ (.fork A (.fork i (.fork σ (.fork τ (.fork t u))))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let A := readTerm A
    let i := digit i
    let σ := readSub σ
    let τ := readSub τ
    let t := readTerm t
    let u := readTerm u
    ⟨[.ty Δ A i, .sub Γ σ τ Δ, .tm Γ t u (A.sub σ)], .sub Γ (.snoc σ t) (.snoc τ u) (A :: Δ),
     fun h => @IIR.Deriv.snoc Γ Δ A i σ τ t u h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 21) (.fork Γ (.fork Δ (.fork A (.fork i (.fork σ t))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let A := readTerm A
    let i := digit i
    let σ := readSub σ
    let t := readTerm t
    ⟨[.ty Δ A i, .mor Γ σ Δ, .has Γ t (A.sub σ)], .sub Γ (.comp .p (.snoc σ t)) σ Δ,
     fun h => @IIR.Deriv.first Γ Δ A i σ t h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 22) (.fork Γ (.fork Δ (.fork A (.fork i (.fork σ t))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let A := readTerm A
    let i := digit i
    let σ := readSub σ
    let t := readTerm t
    ⟨[.ty Δ A i, .mor Γ σ Δ, .has Γ t (A.sub σ)], .tm Γ (.sub .q (.snoc σ t)) t (A.sub σ),
     fun h => @IIR.Deriv.second Γ Δ A i σ t h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 23) (.fork Γ (.fork Δ (.fork Θ (.fork A (.fork i (.fork σ (.fork τ t))))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let Θ := readCtx Θ
    let A := readTerm A
    let i := digit i
    let σ := readSub σ
    let τ := readSub τ
    let t := readTerm t
    ⟨[.ty Θ A i, .mor Δ σ Θ, .has Δ t (A.sub σ), .mor Γ τ Δ], .sub Γ (.comp (.snoc σ t) τ) (.snoc (.comp σ τ) (t.sub τ)) (A :: Θ),
     fun h => @IIR.Deriv.snocComp Γ Δ Θ A i σ τ t h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
  | .fork (.lit 24) (.fork Γ (.fork A i)) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let i := digit i
    ⟨[.ty Γ A i], .sub (A :: Γ) (.snoc .p .q) .id (A :: Γ),
     fun h => @IIR.Deriv.snocId Γ A i h.1⟩
  | .fork (.lit 25) (.fork Γ (.fork Δ (.fork t (.fork u (.fork A (.fork σ τ)))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let t := readTerm t
    let u := readTerm u
    let A := readTerm A
    let σ := readSub σ
    let τ := readSub τ
    ⟨[.tm Δ t u A, .sub Γ σ τ Δ], .tm Γ (t.sub σ) (u.sub τ) (A.sub σ),
     fun h => @IIR.Deriv.subst Γ Δ t u A σ τ h.1 h.2.1⟩
  | .fork (.lit 26) (.fork Γ (.fork t A)) =>
    let Γ := readCtx Γ
    let t := readTerm t
    let A := readTerm A
    ⟨[.has Γ t A], .tm Γ (t.sub .id) t A,
     fun h => @IIR.Deriv.substId Γ t A h.1⟩
  | .fork (.lit 27) (.fork Γ (.fork Δ (.fork Θ (.fork σ (.fork τ (.fork t A)))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let Θ := readCtx Θ
    let σ := readSub σ
    let τ := readSub τ
    let t := readTerm t
    let A := readTerm A
    ⟨[.has Θ t A, .mor Δ σ Θ, .mor Γ τ Δ], .tm Γ ((t.sub σ).sub τ) (t.sub (.comp σ τ)) (A.sub (.comp σ τ)),
     fun h => @IIR.Deriv.substComp Γ Δ Θ σ τ t A h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 28) (.fork Γ i) =>
    let Γ := readCtx Γ
    let i := digit i
    ⟨[.ctx Γ Γ], .ty Γ (.U i) (i+1),
     fun h => @IIR.Deriv.univ Γ i h.1⟩
  | .fork (.lit 29) (.fork Γ (.fork Δ (.fork σ i))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let σ := readSub σ
    let i := digit i
    ⟨[.mor Γ σ Δ], .tm Γ (.sub (.U i) σ) (.U i) (.U (i+1)),
     fun h => @IIR.Deriv.univSub Γ Δ σ i h.1⟩
  | .fork (.lit 30) (.fork Γ (.fork A (.fork A' (.fork B (.fork B' (.fork i j)))))) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let A' := readTerm A'
    let B := readTerm B
    let B' := readTerm B'
    let i := digit i
    let j := digit j
    ⟨[.tm Γ A A' (.U i), .tm (A :: Γ) B B' (.U j)], .tm Γ (.pi A B) (.pi A' B') (.U (max i j)),
     fun h => @IIR.Deriv.pi Γ A A' B B' i j h.1 h.2.1⟩
  | .fork (.lit 31) (.fork Γ (.fork Δ (.fork A (.fork B (.fork i (.fork j σ)))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let A := readTerm A
    let B := readTerm B
    let i := digit i
    let j := digit j
    let σ := readSub σ
    ⟨[.ty Δ A i, .ty (A :: Δ) B j, .mor Γ σ Δ], .tm Γ (.sub (.pi A B) σ) (.pi (A.sub σ) (B.sub σ.lift)) (.U (max i j)),
     fun h => @IIR.Deriv.piSub Γ Δ A B i j σ h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 32) (.fork Γ (.fork A (.fork B (.fork i (.fork j (.fork t u)))))) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let B := readTerm B
    let i := digit i
    let j := digit j
    let t := readTerm t
    let u := readTerm u
    ⟨[.ty Γ A i, .ty (A :: Γ) B j, .tm (A :: Γ) t u B], .tm Γ (.lam t) (.lam u) (.pi A B),
     fun h => @IIR.Deriv.lam Γ A B i j t u h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 33) (.fork Γ (.fork A (.fork B (.fork f (.fork g (.fork t u)))))) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let B := readTerm B
    let f := readTerm f
    let g := readTerm g
    let t := readTerm t
    let u := readTerm u
    ⟨[.tm Γ f g (.pi A B), .tm Γ t u A], .tm Γ (.app f t) (.app g u) (B.instantiate t),
     fun h => @IIR.Deriv.app Γ A B f g t u h.1 h.2.1⟩
  | .fork (.lit 34) (.fork Γ (.fork A (.fork B (.fork f g)))) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let B := readTerm B
    let f := readTerm f
    let g := readTerm g
    ⟨[.tm Γ f g (.pi A B)], .tm (A :: Γ) f.applyLast g.applyLast B,
     fun h => @IIR.Deriv.applyLast Γ A B f g h.1⟩
  | .fork (.lit 35) (.fork Γ (.fork A (.fork B (.fork i (.fork j (.fork t u)))))) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let B := readTerm B
    let i := digit i
    let j := digit j
    let t := readTerm t
    let u := readTerm u
    ⟨[.ty Γ A i, .ty (A :: Γ) B j, .has (A :: Γ) t B, .has Γ u A], .tm Γ (.app (.lam t) u) (t.instantiate u) (B.instantiate u),
     fun h => @IIR.Deriv.beta Γ A B i j t u h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
  | .fork (.lit 36) (.fork Γ (.fork A (.fork B f))) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let B := readTerm B
    let f := readTerm f
    ⟨[.has Γ f (.pi A B)], .tm Γ (.lam f.applyLast) f (.pi A B),
     fun h => @IIR.Deriv.eta Γ A B f h.1⟩
  | .fork (.lit 37) (.fork Γ (.fork A (.fork B (.fork i (.fork j t))))) =>
    let Γ := readCtx Γ
    let A := readTerm A
    let B := readTerm B
    let i := digit i
    let j := digit j
    let t := readTerm t
    ⟨[.ty Γ A i, .ty (A :: Γ) B j, .has (A :: Γ) t B], .tm (A :: Γ) (Expr.lam t).applyLast t B,
     fun h => @IIR.Deriv.unlam Γ A B i j t h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 38) (.fork Γ (.fork Δ (.fork A (.fork B (.fork i (.fork j (.fork t σ))))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let A := readTerm A
    let B := readTerm B
    let i := digit i
    let j := digit j
    let t := readTerm t
    let σ := readSub σ
    ⟨[.ty Δ A i, .ty (A :: Δ) B j, .has (A :: Δ) t B, .mor Γ σ Δ], .tm Γ (.sub (.lam t) σ) (.lam (t.sub σ.lift)) (.sub (.pi A B) σ),
     fun h => @IIR.Deriv.lamSub Γ Δ A B i j t σ h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
  | .fork (.lit 39) (.fork Γ (.fork Δ (.fork A (.fork B (.fork f (.fork t σ)))))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let A := readTerm A
    let B := readTerm B
    let f := readTerm f
    let t := readTerm t
    let σ := readSub σ
    ⟨[.has Δ f (.pi A B), .has Δ t A, .mor Γ σ Δ], .tm Γ (.sub (.app f t) σ) (.app (f.sub σ) (t.sub σ)) ((B.instantiate t).sub σ),
     fun h => @IIR.Deriv.appSub Γ Δ A B f t σ h.1 h.2.1 h.2.2.1⟩
  | .fork (.lit 40) (.fork Γ s) =>
    let Γ := readCtx Γ
    let s := readSymbol s
    ⟨[.ctx Γ Γ], .has Γ (.const s) s.type,
     fun h => @IIR.Deriv.declared Γ s h.1⟩
  | .fork (.lit 41) (.fork Γ (.fork Δ (.fork σ s))) =>
    let Γ := readCtx Γ
    let Δ := readCtx Δ
    let σ := readSub σ
    let s := readSymbol s
    ⟨[.mor Γ σ Δ], .tm Γ (.sub (.const s) σ) (.const s) s.type,
     fun h => @IIR.Deriv.constSub Γ Δ σ s h.1⟩
  | .fork (.lit 42) (.fork Γ r) =>
    let Γ := readCtx Γ
    let r := readRule r
    ⟨[.ctx Γ Γ], r.law.goal Γ,
     fun h => @IIR.Deriv.computation Γ r h.1⟩
  | _ => ⟨[], .ctx [] [], fun _ => .empty⟩

def accepts (l : Inference) (prev : List Goal) : Bool :=
  l.needs.all fun g => decide (g ∈ prev)

def rows : Tree → List Goal
  | .lit _ => []
  | .fork p t =>
    let a := read p
    let b := rows t
    if accepts a b then a.result :: b else b

theorem all_of_members {l : List Goal} (h : ∀ g ∈ l, Deriv g) : All l := by
  induction l with
  | nil => trivial
  | cons g l ih =>
    exact ⟨h g (.head _),ih fun x hx => h x (.tail _ hx)⟩

theorem test (l : Inference) (prev : List Goal) :
    accepts l prev = true ↔ l.needs ⊆ prev := by
  simp only [accepts,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h _ a => h _ a,fun h _ a => h a⟩

theorem replay (book : Tree) : ∀ g ∈ rows book, Deriv g := by
  induction book with
  | lit n => simp [rows]
  | fork p t _ ih =>
    intro g a
    rw [rows] at a
    split at a
    · rename_i h
      cases a with
      | head => exact (read p).valid (all_of_members fun x hx => ih x ((test ..).mp h hx))
      | tail _ k => exact ih _ k
    · exact ih _ a

def Add (l : List Goal) := ∀ t : Tree, ∃ s, rows t ⊆ rows s ∧ l ⊆ rows s

theorem start : Add [] := fun t => ⟨t,List.Subset.refl _,List.nil_subset _⟩

theorem combine {g l} (h : Add [g]) (r : Add l) : Add (g :: l) := by
  intro t
  obtain ⟨u,p,a⟩ := h t
  obtain ⟨v,q,b⟩ := r u
  refine ⟨v,List.Subset.trans p q,?_⟩
  intro x h
  cases h with
  | head => exact q (a (.head _))
  | tail _ k => exact b k

theorem appendLast {g row} (e : (read row).result = g) (h : Add (read row).needs) :
    Add [g] := by
  intro t
  obtain ⟨u,b,s⟩ := h t
  refine ⟨.fork row u,?_⟩
  rw [rows]
  simp only [ite_eq_left ((test ..).mpr s),e]
  exact ⟨fun _ k => List.mem_cons_of_mem _ (b k),by simp⟩

set_option maxHeartbeats 5000000 in
theorem present {g} (d : Deriv g) : Add [g] := by
  induction d with
  | @empty =>
    refine appendLast (row := (.lit 0)) ?_ ?_
    · rfl
    · exact start
  | @extend Γ Δ A B i _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 1) (.fork (context Γ) (.fork (context Δ) (.fork (term A) (.fork (term B) (lit i))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); show Goal from .ctx (A :: Γ) (B :: Δ)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); [.ctx Γ Δ, .tm Γ A B (.U i)])
      simp
      exact (combine iha (combine ihb start))
  | @symCtx Γ Δ _ iha =>
    refine appendLast (row := (.fork (.lit 2) (.fork (context Γ) (context Δ)))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); show Goal from .ctx Δ Γ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); [.ctx Γ Δ])
      simp
      exact (combine iha start)
  | @transCtx Γ Δ Θ _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 3) (.fork (context Γ) (.fork (context Δ) (context Θ))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); show Goal from .ctx Γ Θ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); [.ctx Γ Δ, .ctx Δ Θ])
      simp
      exact (combine iha (combine ihb start))
  | @symSub Γ σ τ Δ _ iha =>
    refine appendLast (row := (.fork (.lit 4) (.fork (context Γ) (.fork (substitution σ) (.fork (substitution τ) (context Δ)))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let Δ := readCtx (context Δ); show Goal from .sub Γ τ σ Δ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let Δ := readCtx (context Δ); [.sub Γ σ τ Δ])
      simp
      exact (combine iha start)
  | @transSub Γ σ τ υ Δ _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 5) (.fork (context Γ) (.fork (substitution σ) (.fork (substitution τ) (.fork (substitution υ) (context Δ))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let υ := readSub (substitution υ); let Δ := readCtx (context Δ); show Goal from .sub Γ σ υ Δ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let υ := readSub (substitution υ); let Δ := readCtx (context Δ); [.sub Γ σ τ Δ, .sub Γ τ υ Δ])
      simp
      exact (combine iha (combine ihb start))
  | @sym Γ t u A _ iha =>
    refine appendLast (row := (.fork (.lit 6) (.fork (context Γ) (.fork (term t) (.fork (term u) (term A)))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let t := readTerm (term t); let u := readTerm (term u); let A := readTerm (term A); show Goal from .tm Γ u t A) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let t := readTerm (term t); let u := readTerm (term u); let A := readTerm (term A); [.tm Γ t u A])
      simp
      exact (combine iha start)
  | @trans Γ t u v A _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 7) (.fork (context Γ) (.fork (term t) (.fork (term u) (.fork (term v) (term A))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let t := readTerm (term t); let u := readTerm (term u); let v := readTerm (term v); let A := readTerm (term A); show Goal from .tm Γ t v A) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let t := readTerm (term t); let u := readTerm (term u); let v := readTerm (term v); let A := readTerm (term A); [.tm Γ t u A, .tm Γ u v A])
      simp
      exact (combine iha (combine ihb start))
  | @convSub Γ Γ' σ τ Δ Δ' _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 8) (.fork (context Γ) (.fork (context Γ') (.fork (substitution σ) (.fork (substitution τ) (.fork (context Δ) (context Δ')))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Γ' := readCtx (context Γ'); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let Δ := readCtx (context Δ); let Δ' := readCtx (context Δ'); show Goal from .sub Γ' σ τ Δ') = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Γ' := readCtx (context Γ'); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let Δ := readCtx (context Δ); let Δ' := readCtx (context Δ'); [.ctx Γ Γ', .ctx Δ Δ', .sub Γ σ τ Δ])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @convCtx Γ Δ t u A _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 9) (.fork (context Γ) (.fork (context Δ) (.fork (term t) (.fork (term u) (term A))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let t := readTerm (term t); let u := readTerm (term u); let A := readTerm (term A); show Goal from .tm Δ t u A) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let t := readTerm (term t); let u := readTerm (term u); let A := readTerm (term A); [.ctx Γ Δ, .tm Γ t u A])
      simp
      exact (combine iha (combine ihb start))
  | @conv Γ t u A B i _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 10) (.fork (context Γ) (.fork (term t) (.fork (term u) (.fork (term A) (.fork (term B) (lit i)))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let t := readTerm (term t); let u := readTerm (term u); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); show Goal from .tm Γ t u B) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let t := readTerm (term t); let u := readTerm (term u); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); [.tm Γ t u A, .tm Γ A B (.U i)])
      simp
      exact (combine iha (combine ihb start))
  | @terminal Γ _ iha =>
    refine appendLast (row := (.fork (.lit 11) (context Γ))) ?_ ?_
    · change (let Γ := readCtx (context Γ); show Goal from .mor Γ .nil []) = _
      simp
    · change Add (let Γ := readCtx (context Γ); [.ctx Γ Γ])
      simp
      exact (combine iha start)
  | @unique Γ σ _ iha =>
    refine appendLast (row := (.fork (.lit 12) (.fork (context Γ) (substitution σ)))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); show Goal from .sub Γ σ .nil []) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); [.mor Γ σ []])
      simp
      exact (combine iha start)
  | @identity Γ _ iha =>
    refine appendLast (row := (.fork (.lit 13) (context Γ))) ?_ ?_
    · change (let Γ := readCtx (context Γ); show Goal from .mor Γ .id Γ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); [.ctx Γ Γ])
      simp
      exact (combine iha start)
  | @comp Γ Δ Θ σ τ ρ θ _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 14) (.fork (context Γ) (.fork (context Δ) (.fork (context Θ) (.fork (substitution σ) (.fork (substitution τ) (.fork (substitution ρ) (substitution θ))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let ρ := readSub (substitution ρ); let θ := readSub (substitution θ); show Goal from .sub Γ (.comp σ ρ) (.comp τ θ) Θ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let ρ := readSub (substitution ρ); let θ := readSub (substitution θ); [.sub Δ σ τ Θ, .sub Γ ρ θ Δ])
      simp
      exact (combine iha (combine ihb start))
  | @leftId Γ σ Δ _ iha =>
    refine appendLast (row := (.fork (.lit 15) (.fork (context Γ) (.fork (substitution σ) (context Δ))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); let Δ := readCtx (context Δ); show Goal from .sub Γ (.comp .id σ) σ Δ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); let Δ := readCtx (context Δ); [.mor Γ σ Δ])
      simp
      exact (combine iha start)
  | @rightId Γ σ Δ _ iha =>
    refine appendLast (row := (.fork (.lit 16) (.fork (context Γ) (.fork (substitution σ) (context Δ))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); let Δ := readCtx (context Δ); show Goal from .sub Γ (.comp σ .id) σ Δ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let σ := readSub (substitution σ); let Δ := readCtx (context Δ); [.mor Γ σ Δ])
      simp
      exact (combine iha start)
  | @assoc Γ Δ Θ Ξ σ τ ρ _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 17) (.fork (context Γ) (.fork (context Δ) (.fork (context Θ) (.fork (context Ξ) (.fork (substitution σ) (.fork (substitution τ) (substitution ρ))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); let Ξ := readCtx (context Ξ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let ρ := readSub (substitution ρ); show Goal from .sub Γ (.comp (.comp σ τ) ρ) (.comp σ (.comp τ ρ)) Ξ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); let Ξ := readCtx (context Ξ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let ρ := readSub (substitution ρ); [.mor Θ σ Ξ, .mor Δ τ Θ, .mor Γ ρ Δ])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @wk Γ A i _ iha =>
    refine appendLast (row := (.fork (.lit 18) (.fork (context Γ) (.fork (term A) (lit i))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let i := digit (lit i); show Goal from .mor (A :: Γ) .p Γ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let i := digit (lit i); [.ty Γ A i])
      simp
      exact (combine iha start)
  | @last Γ A i _ iha =>
    refine appendLast (row := (.fork (.lit 19) (.fork (context Γ) (.fork (term A) (lit i))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let i := digit (lit i); show Goal from .has (A :: Γ) .q A.wk) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let i := digit (lit i); [.ty Γ A i])
      simp
      exact (combine iha start)
  | @snoc Γ Δ A i σ τ t u _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 20) (.fork (context Γ) (.fork (context Δ) (.fork (term A) (.fork (lit i) (.fork (substitution σ) (.fork (substitution τ) (.fork (term t) (term u)))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let i := digit (lit i); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let t := readTerm (term t); let u := readTerm (term u); show Goal from .sub Γ (.snoc σ t) (.snoc τ u) (A :: Δ)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let i := digit (lit i); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let t := readTerm (term t); let u := readTerm (term u); [.ty Δ A i, .sub Γ σ τ Δ, .tm Γ t u (A.sub σ)])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @first Γ Δ A i σ t _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 21) (.fork (context Γ) (.fork (context Δ) (.fork (term A) (.fork (lit i) (.fork (substitution σ) (term t)))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let i := digit (lit i); let σ := readSub (substitution σ); let t := readTerm (term t); show Goal from .sub Γ (.comp .p (.snoc σ t)) σ Δ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let i := digit (lit i); let σ := readSub (substitution σ); let t := readTerm (term t); [.ty Δ A i, .mor Γ σ Δ, .has Γ t (A.sub σ)])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @second Γ Δ A i σ t _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 22) (.fork (context Γ) (.fork (context Δ) (.fork (term A) (.fork (lit i) (.fork (substitution σ) (term t)))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let i := digit (lit i); let σ := readSub (substitution σ); let t := readTerm (term t); show Goal from .tm Γ (.sub .q (.snoc σ t)) t (A.sub σ)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let i := digit (lit i); let σ := readSub (substitution σ); let t := readTerm (term t); [.ty Δ A i, .mor Γ σ Δ, .has Γ t (A.sub σ)])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @snocComp Γ Δ Θ A i σ τ t _ _ _ _ iha ihb ihc ihd =>
    refine appendLast (row := (.fork (.lit 23) (.fork (context Γ) (.fork (context Δ) (.fork (context Θ) (.fork (term A) (.fork (lit i) (.fork (substitution σ) (.fork (substitution τ) (term t)))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); let A := readTerm (term A); let i := digit (lit i); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let t := readTerm (term t); show Goal from .sub Γ (.comp (.snoc σ t) τ) (.snoc (.comp σ τ) (t.sub τ)) (A :: Θ)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); let A := readTerm (term A); let i := digit (lit i); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let t := readTerm (term t); [.ty Θ A i, .mor Δ σ Θ, .has Δ t (A.sub σ), .mor Γ τ Δ])
      simp
      exact (combine iha (combine ihb (combine ihc (combine ihd start))))
  | @snocId Γ A i _ iha =>
    refine appendLast (row := (.fork (.lit 24) (.fork (context Γ) (.fork (term A) (lit i))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let i := digit (lit i); show Goal from .sub (A :: Γ) (.snoc .p .q) .id (A :: Γ)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let i := digit (lit i); [.ty Γ A i])
      simp
      exact (combine iha start)
  | @subst Γ Δ t u A σ τ _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 25) (.fork (context Γ) (.fork (context Δ) (.fork (term t) (.fork (term u) (.fork (term A) (.fork (substitution σ) (substitution τ))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let t := readTerm (term t); let u := readTerm (term u); let A := readTerm (term A); let σ := readSub (substitution σ); let τ := readSub (substitution τ); show Goal from .tm Γ (t.sub σ) (u.sub τ) (A.sub σ)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let t := readTerm (term t); let u := readTerm (term u); let A := readTerm (term A); let σ := readSub (substitution σ); let τ := readSub (substitution τ); [.tm Δ t u A, .sub Γ σ τ Δ])
      simp
      exact (combine iha (combine ihb start))
  | @substId Γ t A _ iha =>
    refine appendLast (row := (.fork (.lit 26) (.fork (context Γ) (.fork (term t) (term A))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let t := readTerm (term t); let A := readTerm (term A); show Goal from .tm Γ (t.sub .id) t A) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let t := readTerm (term t); let A := readTerm (term A); [.has Γ t A])
      simp
      exact (combine iha start)
  | @substComp Γ Δ Θ σ τ t A _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 27) (.fork (context Γ) (.fork (context Δ) (.fork (context Θ) (.fork (substitution σ) (.fork (substitution τ) (.fork (term t) (term A))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let t := readTerm (term t); let A := readTerm (term A); show Goal from .tm Γ ((t.sub σ).sub τ) (t.sub (.comp σ τ)) (A.sub (.comp σ τ))) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let Θ := readCtx (context Θ); let σ := readSub (substitution σ); let τ := readSub (substitution τ); let t := readTerm (term t); let A := readTerm (term A); [.has Θ t A, .mor Δ σ Θ, .mor Γ τ Δ])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @univ Γ i _ iha =>
    refine appendLast (row := (.fork (.lit 28) (.fork (context Γ) (lit i)))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let i := digit (lit i); show Goal from .ty Γ (.U i) (i+1)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let i := digit (lit i); [.ctx Γ Γ])
      simp
      exact (combine iha start)
  | @univSub Γ Δ σ i _ iha =>
    refine appendLast (row := (.fork (.lit 29) (.fork (context Γ) (.fork (context Δ) (.fork (substitution σ) (lit i)))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let σ := readSub (substitution σ); let i := digit (lit i); show Goal from .tm Γ (.sub (.U i) σ) (.U i) (.U (i+1))) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let σ := readSub (substitution σ); let i := digit (lit i); [.mor Γ σ Δ])
      simp
      exact (combine iha start)
  | @pi Γ A A' B B' i j _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 30) (.fork (context Γ) (.fork (term A) (.fork (term A') (.fork (term B) (.fork (term B') (.fork (lit i) (lit j))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let A' := readTerm (term A'); let B := readTerm (term B); let B' := readTerm (term B'); let i := digit (lit i); let j := digit (lit j); show Goal from .tm Γ (.pi A B) (.pi A' B') (.U (max i j))) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let A' := readTerm (term A'); let B := readTerm (term B); let B' := readTerm (term B'); let i := digit (lit i); let j := digit (lit j); [.tm Γ A A' (.U i), .tm (A :: Γ) B B' (.U j)])
      simp
      exact (combine iha (combine ihb start))
  | @piSub Γ Δ A B i j σ _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 31) (.fork (context Γ) (.fork (context Δ) (.fork (term A) (.fork (term B) (.fork (lit i) (.fork (lit j) (substitution σ))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let σ := readSub (substitution σ); show Goal from .tm Γ (.sub (.pi A B) σ) (.pi (A.sub σ) (B.sub σ.lift)) (.U (max i j))) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let σ := readSub (substitution σ); [.ty Δ A i, .ty (A :: Δ) B j, .mor Γ σ Δ])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @lam Γ A B i j t u _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 32) (.fork (context Γ) (.fork (term A) (.fork (term B) (.fork (lit i) (.fork (lit j) (.fork (term t) (term u))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let t := readTerm (term t); let u := readTerm (term u); show Goal from .tm Γ (.lam t) (.lam u) (.pi A B)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let t := readTerm (term t); let u := readTerm (term u); [.ty Γ A i, .ty (A :: Γ) B j, .tm (A :: Γ) t u B])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @app Γ A B f g t u _ _ iha ihb =>
    refine appendLast (row := (.fork (.lit 33) (.fork (context Γ) (.fork (term A) (.fork (term B) (.fork (term f) (.fork (term g) (.fork (term t) (term u))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let f := readTerm (term f); let g := readTerm (term g); let t := readTerm (term t); let u := readTerm (term u); show Goal from .tm Γ (.app f t) (.app g u) (B.instantiate t)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let f := readTerm (term f); let g := readTerm (term g); let t := readTerm (term t); let u := readTerm (term u); [.tm Γ f g (.pi A B), .tm Γ t u A])
      simp
      exact (combine iha (combine ihb start))
  | @applyLast Γ A B f g _ iha =>
    refine appendLast (row := (.fork (.lit 34) (.fork (context Γ) (.fork (term A) (.fork (term B) (.fork (term f) (term g))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let f := readTerm (term f); let g := readTerm (term g); show Goal from .tm (A :: Γ) f.applyLast g.applyLast B) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let f := readTerm (term f); let g := readTerm (term g); [.tm Γ f g (.pi A B)])
      simp
      exact (combine iha start)
  | @beta Γ A B i j t u _ _ _ _ iha ihb ihc ihd =>
    refine appendLast (row := (.fork (.lit 35) (.fork (context Γ) (.fork (term A) (.fork (term B) (.fork (lit i) (.fork (lit j) (.fork (term t) (term u))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let t := readTerm (term t); let u := readTerm (term u); show Goal from .tm Γ (.app (.lam t) u) (t.instantiate u) (B.instantiate u)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let t := readTerm (term t); let u := readTerm (term u); [.ty Γ A i, .ty (A :: Γ) B j, .has (A :: Γ) t B, .has Γ u A])
      simp
      exact (combine iha (combine ihb (combine ihc (combine ihd start))))
  | @eta Γ A B f _ iha =>
    refine appendLast (row := (.fork (.lit 36) (.fork (context Γ) (.fork (term A) (.fork (term B) (term f)))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let f := readTerm (term f); show Goal from .tm Γ (.lam f.applyLast) f (.pi A B)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let f := readTerm (term f); [.has Γ f (.pi A B)])
      simp
      exact (combine iha start)
  | @unlam Γ A B i j t _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 37) (.fork (context Γ) (.fork (term A) (.fork (term B) (.fork (lit i) (.fork (lit j) (term t)))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let t := readTerm (term t); show Goal from .tm (A :: Γ) (Expr.lam t).applyLast t B) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let t := readTerm (term t); [.ty Γ A i, .ty (A :: Γ) B j, .has (A :: Γ) t B])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @lamSub Γ Δ A B i j t σ _ _ _ _ iha ihb ihc ihd =>
    refine appendLast (row := (.fork (.lit 38) (.fork (context Γ) (.fork (context Δ) (.fork (term A) (.fork (term B) (.fork (lit i) (.fork (lit j) (.fork (term t) (substitution σ)))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let t := readTerm (term t); let σ := readSub (substitution σ); show Goal from .tm Γ (.sub (.lam t) σ) (.lam (t.sub σ.lift)) (.sub (.pi A B) σ)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let B := readTerm (term B); let i := digit (lit i); let j := digit (lit j); let t := readTerm (term t); let σ := readSub (substitution σ); [.ty Δ A i, .ty (A :: Δ) B j, .has (A :: Δ) t B, .mor Γ σ Δ])
      simp
      exact (combine iha (combine ihb (combine ihc (combine ihd start))))
  | @appSub Γ Δ A B f t σ _ _ _ iha ihb ihc =>
    refine appendLast (row := (.fork (.lit 39) (.fork (context Γ) (.fork (context Δ) (.fork (term A) (.fork (term B) (.fork (term f) (.fork (term t) (substitution σ))))))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let B := readTerm (term B); let f := readTerm (term f); let t := readTerm (term t); let σ := readSub (substitution σ); show Goal from .tm Γ (.sub (.app f t) σ) (.app (f.sub σ) (t.sub σ)) ((B.instantiate t).sub σ)) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let A := readTerm (term A); let B := readTerm (term B); let f := readTerm (term f); let t := readTerm (term t); let σ := readSub (substitution σ); [.has Δ f (.pi A B), .has Δ t A, .mor Γ σ Δ])
      simp
      exact (combine iha (combine ihb (combine ihc start)))
  | @declared Γ s _ iha =>
    refine appendLast (row := (.fork (.lit 40) (.fork (context Γ) (writeSymbol s)))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let s := readSymbol (writeSymbol s); show Goal from .has Γ (.const s) s.type) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let s := readSymbol (writeSymbol s); [.ctx Γ Γ])
      simp
      exact (combine iha start)
  | @constSub Γ Δ σ s _ iha =>
    refine appendLast (row := (.fork (.lit 41) (.fork (context Γ) (.fork (context Δ) (.fork (substitution σ) (writeSymbol s)))))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let σ := readSub (substitution σ); let s := readSymbol (writeSymbol s); show Goal from .tm Γ (.sub (.const s) σ) (.const s) s.type) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let Δ := readCtx (context Δ); let σ := readSub (substitution σ); let s := readSymbol (writeSymbol s); [.mor Γ σ Δ])
      simp
      exact (combine iha start)
  | @computation Γ r _ iha =>
    refine appendLast (row := (.fork (.lit 42) (.fork (context Γ) (writeRule r)))) ?_ ?_
    · change (let Γ := readCtx (context Γ); let r := readRule (writeRule r); show Goal from r.law.goal Γ) = _
      simp
    · change Add (let Γ := readCtx (context Γ); let r := readRule (writeRule r); [.ctx Γ Γ])
      simp
      exact (combine iha start)

def checkTerm (A : Expr) : Tree → Bool
  | .lit _ => false
  | .fork w t => decide (Goal.has [] (readTerm w) A ∈ rows t)

theorem inhabited (A : Expr) :
    (∃ c, checkTerm A c = true) ↔ ∃ t, Deriv (.has [] t A) := by
  constructor
  · rintro ⟨c,h⟩
    cases c with
    | lit => contradiction
    | fork w t =>
      exact ⟨_, replay t _ (of_decide_eq_true h)⟩
  · rintro ⟨t,b⟩
    obtain ⟨s,_,u⟩ := present b (.lit 0)
    refine ⟨.fork (term t) s,?_⟩
    simp only [checkTerm,termOK,decide_eq_true_eq]
    exact u (.head _)

def termProof (q : SetLogic.PR 2) := checkTerm (AccAll q)

theorem correct (q : SetLogic.PR 2) (c : Tree) (h : termProof q c = true) : Proves q :=
  (inhabited _).mp ⟨c,h⟩

theorem complete (q : SetLogic.PR 2) (h : Proves q) : ∃ c, termProof q c = true :=
  (inhabited _).mpr h

end IIR.Effective

/-!
# An independent finite proof reader for the external union

The program reads actual formulas and lists. It never calls a truth
predicate and has no embedded recognizer for IIR derivations.
-/
namespace IIR.Effective
open SetLogic SetLogic.Code
open SetLogic.Code.Tree
open RecursiveMahlo

def mahloLeaf : Reader KPM
  | .fork (.lit 0) p => do
      let c ← readKP p
      return ⟨c.val, .base c.property⟩
  | .fork (.lit 1) (.fork (.lit n) (.fork t m)) => do
      let L ← readFragment t
      let A ← readMat (n+2) m
      return ⟨principle L A.val,.reflect L A.val A.property⟩
  | _ => none

theorem allLeaves : Full mahloLeaf := by
  intro C h
  cases h with
  | base h =>
    obtain ⟨p,e⟩ := kp_complete h
    exact ⟨fork (lit 0) p, by simp [mahloLeaf,e]⟩
  | @reflect n L A h =>
    obtain ⟨t,e⟩ := fragment_complete L
    obtain ⟨m,g⟩ := mat_complete h
    exact ⟨fork (lit 1) (fork (lit n) (fork t m)), by simp [mahloLeaf,e,g]⟩

def readTable : Tree → Option Part
  | .lit 0 => some []
  | .fork p t => return (← mahloLeaf p) :: (← readTable t)
  | _ => none

theorem allTables (L : Part) : ∃ t, readTable t = some L := by
  induction L with
  | nil => exact ⟨lit 0,rfl⟩
  | cons c _ ih =>
    obtain ⟨p,e⟩ := allLeaves c.property
    obtain ⟨t,g⟩ := ih
    exact ⟨fork p t, by simp [readTable,e,g]⟩

def axiomAt : Reader external
  | .fork (.lit 0) p => do
      let c ← readKP p
      return ⟨c.val,0,.base c.property⟩
  | .fork (.lit 1) (.fork (.lit n) t) => do
      let L ← readTable t
      return ⟨demand n L,n,.levels L⟩
  | _ => none

theorem allAxioms : Full axiomAt := by
  rintro C ⟨n,h⟩
  cases h with
  | base h =>
    obtain ⟨p,e⟩ := kp_complete h
    exact ⟨fork (lit 0) p, by simp [axiomAt,e]⟩
  | levels L =>
    obtain ⟨t,g⟩ := allTables L
    exact ⟨fork (lit 1) (fork (lit n) t), by simp [axiomAt,g]⟩

def setProof (q : PR 2) (book : Tree) := check axiomAt book [PR.WF q]

theorem validSet {q : PR 2} {b : Tree} (h : setProof q b = true) :
    SetLogic.Deriv external [PR.WF q] := Code.sound axiomAt b _ h

theorem everySet {q : PR 2} (d : SetLogic.Deriv external [PR.WF q]) :
    ∃ b, setProof q b = true :=
  Code.complete axiomAt allAxioms d

end IIR.Effective
