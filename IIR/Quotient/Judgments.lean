module

public import IIR.Quotient.Functions

@[expose] public section

set_option autoImplicit false

/-! Fullness of the projection to any chosen fibre. Names have the original syntactic types. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

theorem contexts :
    Nonempty (Tree d (.context g h)) ↔ ∃ Γ : Ctx d, Name₀ Γ g ∧ Name₀ Γ h := by
  constructor
  · rintro ⟨w⟩
    let e := (cRel d).pack g ⟨w.firstCtx⟩
    have n : Name₀ e g := ⟨_,rfl⟩
    exact ⟨e,n,move n ⟨w⟩⟩
  · rintro ⟨_,p,q⟩
    exact compare p q

theorem arrows (p : Name₀ Γ g) (q : Name₀ Δ h) :
    Nonempty (Tree d (.arrow g s t h)) ↔ ∃ f : Hom Γ Δ, Name₁ f s ∧ Name₁ f t := by
  constructor
  · rintro ⟨w⟩
    let e := (sRel Γ Δ).pack s (homAt p q w.firstMap)
    have n : Name₁ e s := ⟨_,rfl⟩
    exact ⟨e,n,move n (homAt p q w)⟩
  · rintro ⟨_,u,v⟩
    exact compare u v p q

theorem families (p : Name₀ Γ g) :
    Nonempty (Tree d (.term g a b (.U i))) ↔ ∃ A : Family Γ i, Name₂ A a ∧ Name₂ A b := by
  constructor
  · rintro ⟨w⟩
    let n := familyName p ⟨w.left⟩
    exact ⟨_,n,move n (typeAt p w)⟩
  · rintro ⟨_,u,v⟩
    exact compare u v p

theorem values {A : Family Γ i} (p : Name₀ Γ g) (q : Name₂ A a) :
    Nonempty (Tree d (.term g x y a)) ↔ ∃ u : Value A, Name₃ u x ∧ Name₃ u y := by
  constructor
  · rintro ⟨w⟩
    let n := valueName p q ⟨w.left⟩
    exact ⟨_,n,move n (valueAt p q w)⟩
  · rintro ⟨_,u,v⟩
    exact compare u v p q

theorem hasTerm {A : Family Γ i} (p : Name₀ Γ g) (q : Name₂ A a) :
    Nonempty (Value A) ↔ ∃ t, Nonempty (Tree d (.has g t a)) := by
  constructor
  · rintro ⟨v⟩
    obtain ⟨x,u⟩ := witness v
    exact ⟨x,well u p q⟩
  · rintro ⟨t,h⟩
    exact ⟨valueOf p q h⟩

def admits (d : Display) : Cell → Prop
  | .context g h => ∃ Γ : Ctx d, Name₀ Γ g ∧ Name₀ Γ h
  | .arrow g s t h => ∃ (Γ Δ : Ctx d) (f : Hom Γ Δ),
      Name₀ Γ g ∧ Name₀ Δ h ∧ Name₁ f s ∧ Name₁ f t
  | .term g x y a => ∃ (Γ : Ctx d) (i : Nat) (A : Family Γ i) (v : Value A),
      Name₀ Γ g ∧ Name₂ A a ∧ Name₃ v x ∧ Name₃ v y

theorem represented (d : Display) (c : Cell) : admits d c ↔ Nonempty (Tree d c) := by
  cases c with
  | context g h => exact contexts.symm
  | arrow g s t h =>
    constructor
    · rintro ⟨Γ,Δ,f,p,q,u,v⟩
      exact (arrows p q).mpr ⟨f,u,v⟩
    · rintro ⟨w⟩
      obtain ⟨Γ,p,_⟩ := contexts.mp ⟨w.fromCtx⟩
      obtain ⟨Δ,q,_⟩ := contexts.mp ⟨w.toCtx⟩
      obtain ⟨f,u,v⟩ := (arrows p q).mp ⟨w⟩
      exact ⟨Γ,Δ,f,p,q,u,v⟩
  | term g x y a =>
    constructor
    · rintro ⟨Γ,i,A,v,p,q,r,s⟩
      exact (values p q).mpr ⟨v,r,s⟩
    · rintro ⟨w⟩
      obtain ⟨Γ,p,_⟩ := contexts.mp ⟨w.base⟩
      obtain ⟨i,a₀⟩ := w.typeExists
      obtain ⟨A,q,_⟩ := (families p).mp ⟨a₀⟩
      obtain ⟨v,r,s⟩ := (values p q).mp ⟨w⟩
      exact ⟨Γ,i,A,v,p,q,r,s⟩

end GeneralIIR.CwF

/-! All rows at their own grades, using pointwise derivability without selection. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

open GeneralIIR.Builder
abbrev grade (p : Catalogue) (r : IIR.Rule) := (p.laws r).grade

theorem readySorts {p : Catalogue} (h : p.Ready) : Sorted p.display (grade p) := by
  constructor
  · intro r
    exact ((p.laws r).law.ty.ok (h.law r)).has (Γ := []) (x := ()) ⟨.empty⟩
  · intro r
    exact ((p.laws r).law.lhs.ok (h.law r)).has (Γ := []) (x := ()) ⟨.empty⟩
  · intro r
    exact ((p.laws r).law.rhs.ok (h.law r)).has (Γ := []) (x := ()) ⟨.empty⟩

abbrev fixed := finished.display

theorem fixedDomain : Domain fixed := ready.declaration
theorem fixedRows : Sorted fixed (grade finished) := readySorts ready

def named (s : IIR.Symbol) := primitive fixedDomain s

theorem key (r : IIR.Rule) : fixedRows.lhs r = fixedRows.rhs r := fixedRows.compute r

theorem opened {Γ Δ : Ctx fixed} (σ : Hom Γ Δ) (r : IIR.Levels) (l : Nat) :
    action (action (fixedRows.lhs (.elim r l)) (terminal Δ)) σ =
      action (action (fixedRows.rhs (.elim r l)) (terminal Δ)) σ :=
  fixedRows.inContext _ _

theorem catalogue : Domain fixed ∧ Sorted fixed (grade finished) ∧ Matches fixed :=
  ⟨fixedDomain,fixedRows,faithful⟩

end GeneralIIR.CwF

/-! Same binary recursive code. The source has terms in the actual quotient fibre. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

open IIR.RecursiveMahlo
open SetLogic (PR)
attribute [local instance] Annotated.Model.book Annotated.Model.trees

theorem allCells (c : Cell) :
    admits fixed c ↔ Nonempty (Surface Builder.standard c) :=
  (represented _ c).trans (Builder.correspondence _).symm

theorem formed (q : PR 2) : Nonempty (Tree fixed (.ty [] (Annotated.AccAll q) 0)) := by
  obtain ⟨A,e⟩ := Annotated.Wrap.displayed q
  rw [← e]
  exact ⟨A.formed⟩

def test (q : PR 2) : Family (empty fixed) 0 :=
  familyOf (emptyName fixed) (formed q)

theorem testName (q : PR 2) : Name₂ (test q) (Annotated.AccAll q) := familyName _ _

def Closed (q : PR 2) := Nonempty (Value (test q))

theorem representative (q : PR 2) {Γ : Ctx fixed} (p : Name₀ Γ []) {i : Nat}
    {A : Family Γ i} {a : Term} (m : Name₂ A a)
    (e : Nonempty (Tree fixed (.term [] a (Annotated.AccAll q) (.U 0)))) :
    Nonempty (Value A) ↔ Closed q := by
  obtain ⟨v⟩ := e
  rw [hasTerm p m,Closed,hasTerm (emptyName fixed) (testName q)]
  exact ⟨fun ⟨t,⟨h⟩⟩ => ⟨t,⟨h.convert v⟩⟩, fun ⟨t,⟨h⟩⟩ => ⟨t,⟨h.convert v.symm⟩⟩⟩

theorem intrinsic (q : PR 2) : Closed q ↔ Annotated.Wrap.Intrinsic q :=
  (hasTerm (emptyName fixed) (testName q)).trans (Annotated.Wrap.translate q).symm

theorem total (q : PR 2) :
    Closed q ↔ ∃ t, Nonempty (Surface Builder.standard (.has [] t (Annotated.AccAll q))) :=
  (intrinsic q).trans (Annotated.Wrap.intrinsicSurface q)

theorem pointwise (q : PR 2) :
    Closed q ↔ SetLogic.Provable external (PR.WF q) :=
  (intrinsic q).trans (Annotated.Comparison.sameCode q)

theorem judgment (q : PR 2) : Closed q ↔ IIR.Proves q :=
  (intrinsic q).trans (Annotated.Comparison.sameJudgment q)

end GeneralIIR.CwF
