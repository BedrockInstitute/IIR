module

public import IIR.Bounds.ChargedLevels

@[expose] public section

set_option autoImplicit false

namespace Stratification.FiniteBounds
open GeneralIIR IIR

variable {d : Display} {g : Cell}

def sizeOfHead : Head → Nat
  | .inl s => s.cut - 2
  | .inr r => r.cut - 2

def top : List Head → Nat
  | [] => 0
  | h :: hs => max (sizeOfHead h) (top hs)

def height (p : Tree d g) := max (annotation p) (top (heads p))

theorem chargedBelow {r : Levels} {i : Nat} (h : i ∈ active r) : i < r.top := by
  have hj : r.j ≤ r.sig := by
    unfold Levels.sig
    cases r.shape <;> simp <;> omega
  obtain ⟨_,le,rfl⟩ := whereActive.mp h
  exact Nat.lt_of_lt_of_le le (Nat.le_trans hj (Nat.le_max_right _ _))

theorem levelBelow {x : Head} {i : Nat} (h : i ∈ dataLevels x) : i < sizeOfHead x := by
  rcases x with s|r
  · cases s <;> simp only [dataLevels,List.not_mem_nil] at h <;> try contradiction
    all_goals have b := chargedBelow h; simp only [sizeOfHead,Symbol.cut]; omega
  · cases r <;> simp only [dataLevels,List.not_mem_nil] at h <;> try contradiction
    all_goals have b := chargedBelow h; simp only [sizeOfHead,Rule.cut]; omega

theorem headBound {u : Head} {l : List Head} (h : u ∈ l) : sizeOfHead u ≤ top l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

theorem counted {n : Nat} (p : Tree d g) (h : height p ≤ n) : Meets n p := by
  refine ⟨List.range n,by simp,?_⟩
  intro x a i e
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le (levelBelow e)
    (Nat.le_trans (headBound a) (Nat.le_trans (Nat.le_max_right _ _) h)))

end Stratification.FiniteBounds

/-! Both the formation tree of the intrinsic type and the derivation of
its inhabitant must fit the height. A larger target world does not supply
either derivation to the object calculus. -/
namespace Stratification.FiniteBounds
open IIR GeneralIIR SetLogic SetLogic.Ordinal
open RecursiveMahlo (stage external)
variable {n m : Nat} {q : PR 2}

def limited (n : Nat) (q : PR 2) :=
  ∃ (A : Ty (Con.nil Builder.finished.display) 0), A.code = Annotated.AccAll q ∧
    ∃ t : Tm A, height A.formed ≤ n ∧ height t.formed ≤ n

theorem cost (u : limited n q) : budget n q := by
  obtain ⟨A,e,t,_,h⟩ := u
  have z : Small Builder.finished.display A.code n := ⟨t.code,t.formed,counted _ h⟩
  rw [e] at z
  exact z

theorem fixed (u : limited n q) : Provable (Thin.theory n) (PR.WF q) :=
  upper (cost u)

theorem enlarge (l : n ≤ m) (u : limited n q) : limited m q := by
  obtain ⟨A,e,t,a,b⟩ := u
  exact ⟨A,e,t,Nat.le_trans a l,Nat.le_trans b l⟩

theorem union (q : PR 2) : Annotated.Wrap.Intrinsic q ↔ ∃ n, limited n q := by
  constructor
  · rintro ⟨A,e,⟨t⟩⟩
    exact ⟨_,A,e,t,Nat.le_max_left _ _,Nat.le_max_right _ _⟩
  · rintro ⟨_,A,e,t,_,_⟩
    exact ⟨A,e,⟨t⟩⟩

noncomputable def size (n : Nat) := measured (limited n)

theorem below (n : Nat) : size n ≤ measured (budget n) ∧ size n < o (stage n) := by
  have b : size n ≤ measured (budget n) := by
    apply sup_le
    intro c
    exact le_sup (fun x : LineFor (budget n) => lineType x.val x.property.1.1 x.property.2)
      ⟨_,⟨c.property.1.1,cost c.property.1.2⟩,c.property.2⟩
  have h := tower n
  exact ⟨b,le_lt (le_trans b h.1) h.2⟩

theorem inc (h : n ≤ m) : size n ≤ size m := by
  apply sup_le
  intro c
  exact le_sup (fun x : LineFor (limited m) => lineType x.val x.property.1.1 x.property.2)
    ⟨_,⟨c.property.1.1,enlarge h c.property.1.2⟩,c.property.2⟩

end Stratification.FiniteBounds

/-! A single closed proof at one finite syntactic height, independent
of the lower-stage program, has a strict initial segment into which
every line proved at that stage embeds. The embeddings are external. -/
namespace Stratification.FiniteBounds
open IIR SetLogic SetLogic.Ordinal SetLogic.PR
open RecursiveMahlo (stage external)
variable {k n : Nat} {Γ : Seq n}

theorem thinNext (p : SetLogic.Deriv (stage k) Γ) : SetLogic.Deriv (Thin.theory (k+1)) Γ := by
  apply ((RecursiveMahlo.same_stage k _).mp p).replace
  intro C a
  cases a with
  | base h => exact ax_theorem (.base h)
  | step =>
    apply SetLogic.complete
    intro N M
    have h : TrueIn N (Thin.requirement (k+1)) := M .step
    exact (show TrueIn N (Thin.ax 2) ∧ TrueIn N (FiniteTarget.sentence k) from h).2

/-- Every source line is mapped into the same strict segment. No claim
that the image of an individual line is itself an initial segment. -/
def Collects (k : Nat) (s : PR 2) :=
  ∀ q : PR 2, L (stage k) q →
    ∃ f : Nat → Nat, (∀ x, PR.holds s (f x) 0) ∧ Function.Injective f ∧
      (∀ y x, PR.holds q y x ↔ PR.holds s (f y) (f x))

theorem contains (k : Nat) : Collects k (Thin.line (k+1)) := by
  intro q p
  obtain ⟨f,t,b,h⟩ := Increment.contains (Thin.pure (k+1)) p.1 (thinNext p.2)
  exact ⟨f,fun x => Increment.top _ _ (t x),b,h⟩

end Stratification.FiniteBounds
