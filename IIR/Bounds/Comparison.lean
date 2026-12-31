module

public import IIR.Audit.Layers
public import IIR.Bounds.Height
public import IIR.Marked.Arithmetic

@[expose] public section

set_option autoImplicit false

/-! External admissible tails over a fixed number of recursively Mahlo
members. All same-code implications in this module concern PR.WF. -/
namespace Stratification.FiniteBounds
open SetLogic SetLogic.Ordinal SetLogic.PR IIR MahloDomains
open RecursiveMahlo (add stage KPl KPM)
variable {k : Nat} {q : PR 2}

theorem belowTails (k : Nat) :
    measured (budget k) < o (Tails.Theory k) ∧
    o (Tails.Theory k) < o (Thin.theory (k+1)) := by
  rw [← Tails.value]
  obtain ⟨a,b,c,d,_⟩ := Intervals.placement k
  exact ⟨lt_of_le (le_lt (tower k).1 a) b,le_lt c d⟩

theorem fromTails (p : Provable (Tails.Theory k) (PR.WF q)) :
    Provable (Thin.theory (k+1)) (PR.WF q) := by
  have u : Provable (add KPl (k+1)) (PR.WF q) :=
    RecursiveMahlo.mono (fun a => Limits.larger false a) ((Tails.weakCodes k q).mpr p)
  apply ((RecursiveMahlo.covered_iff _).mp u).replace
  intro C e
  cases e with
  | base b => exact ax_theorem (.base b)
  | step =>
    apply complete
    intro m t
    have g : TrueIn m (Thin.ax 2) ∧ TrueIn m (FiniteTarget.sentence k) := t .step
    refine ⟨(RecursiveMahlo.coverage Seven.table).mpr ?_, g.2⟩
    intro x
    obtain ⟨d,l,f,_⟩ := (Increment.read m (Thin.ax 1)).mp g.1 x
    exact ⟨d,l,f⟩

theorem intoTails (p : budget k q) : Provable (Tails.Theory k) (PR.WF q) :=
  (Tails.codes k q).mp (Three.wf (RecursiveMahlo.proof_up (Intervals.lift (j:=1) (k:=k)
    (by rw [Intervals.twice]; exact upper p))))

theorem earlierTheories {s : AxSet}
    (sub : ∀ q, Provable s (PR.WF q) → Provable (Thin.theory k) (PR.WF q)) :
    (∀ q, L s q → ∃ f : Nat → Nat, (∀ x, PR.holds (Thin.line k) (f x) 0) ∧
      Function.Injective f ∧
        ∀ y x, PR.holds q y x ↔ PR.holds (Thin.line k) (f y) (f x)) ∧
    ¬Provable s (PR.WF (Thin.line k)) := by
  constructor
  · intro q p
    obtain ⟨f,t,b,h⟩ := Increment.contains (Thin.pure k) p.1 (sub q p.2)
    exact ⟨f,fun x => Increment.top _ _ (t x),b,h⟩
  · obtain ⟨l,w,_⟩ := Thin.separation k
    have c := (bounds _ (Thin.above k) (Increment.top _)
      (Increment.includes (Thin.pure k)) w).1
    exact fun p => lt_not_ge.mp (le_lt c (rank_lt _ _)) (line_le ⟨l,sub _ p⟩ w)

end Stratification.FiniteBounds

/-! The external finite tails are placed between two forced lower
bounds on the number of distinct data levels. This does not compare
the proof rules of a historical LF calculus with the displayed rules. -/
namespace Stratification.FiniteBounds
open SetLogic SetLogic.Ordinal SetLogic.PR IIR MahloDomains
open RecursiveMahlo (stage external)
variable {k : Nat} {q : PR 2}

theorem order (k : Nat) : size k < o (Tails.Theory k) ∧
    o (Tails.Theory k) < o (Thin.theory (k+1)) ∧
    o (Thin.theory (k+1)) < o (stage (k+1)) ∧ o (stage (k+1)) ≤ o external := by
  obtain ⟨a,b⟩ := belowTails k
  exact ⟨le_lt (below k).1 a,b,(tower _).2,
    Increment.relation (fun _ => RecursiveMahlo.lift_stage)⟩

theorem firstOrder :
    size 0 < o Stratification.Finite.Theory ∧ o Stratification.Finite.Theory < o external := by
  rw [← Tails.finiteValue,Tails.value]
  obtain ⟨a,b,c,d⟩ := order 0
  exact ⟨a,lt_of_le b (le_trans (lt_le c) d)⟩

end Stratification.FiniteBounds

/-! The obstruction is invariant under changing the type labels, the
matching declarations and the ambient height. One may choose a different
single exceptional data level after seeing each proof. -/
namespace Stratification.FiniteBounds
open IIR GeneralIIR SetLogic SetLogic.PR SetLogic.Ordinal

def AnyBook (n : Nat) (q : PR 2) :=
  ∃ d : Display, Matches d ∧
    ∃ A : Term, A.erase = IIR.AccAll q ∧ Small d A n

theorem negative (n : Nat) : ¬AnyBook n (Thin.line n) :=
  fun ⟨_,m,_,a,t⟩ => (earlierTheories (k:=n) (s:=Thin.theory n) (fun _ p => p)).2 (result m a t)

theorem budgeted {n q} (u : budget n q) : AnyBook n q :=
  ⟨Builder.finished.display,Builder.faithful,_,Annotated.eraseAccAll q,u⟩

theorem noSingle {d : Display} {A t : Term} (m : Matches d)
    (e : A.erase = IIR.AccAll (Thin.line 1)) (p : Tree d (.term [] t t A)) :
    ∃ i ∈ (heads p).flatMap dataLevels, ∃ j ∈ (heads p).flatMap dataLevels, i < j := by
  let L := (heads p).flatMap dataLevels
  have deny : ∀ l : List Nat, l.length ≤ 1 → L ⊆ l → False :=
    fun l h c => negative 1 ⟨d,m,A,e,t,p,(precise p).mpr ⟨l,h,c⟩⟩
  have ex : ∃ i, i ∈ L := by
    apply Classical.byContradiction
    exact fun h => deny [] (by simp) (fun _ b => False.elim (h ⟨_,b⟩))
  obtain ⟨i,g⟩ := ex
  apply Classical.byContradiction
  intro neg
  apply deny [i] (by simp)
  intro j h
  have ne : j = i := Nat.le_antisymm
    (Nat.le_of_not_lt fun l => neg ⟨i,g,j,h,l⟩)
    (Nat.le_of_not_lt fun l => neg ⟨j,h,i,g,l⟩)
  simp [ne]

end Stratification.FiniteBounds
