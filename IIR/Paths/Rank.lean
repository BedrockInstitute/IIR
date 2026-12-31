module

public import IIR.Paths.Linearity

@[expose] public section

set_option autoImplicit false

/-! The ordinal obtained from strict PR lines is also the least
bound admitting strict assignments for all admitted PR relations. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.PR SetLogic.Ordinal
variable {C : F 0} {S : AxSet} {α : Ord}

def Fits (S : AxSet) (α : Ord) :=
  ∀ q, Provable S (PR.WF q) → Short (PR.holds q) α

theorem forced (p : Fits S α) : o S ≤ α :=
  o_le (fun q t w => bound (p q t.2) t.1 w)

theorem fits {C : F 0} (a : SetLogic.Pure C) (r : Reliable (Increment.theory C)) :
    Fits (Increment.theory C) (o (Increment.theory C)) := by
  obtain ⟨g,t,e⟩ := (Browse.graphRank a r).1
  rw [← e]
  exact fun _ v => restrict a g t v

theorem cutAt (a : SetLogic.Pure C) (r : Reliable (Increment.theory C)) :
    Fits (Increment.theory C) α ↔ o (Increment.theory C) ≤ α := by
  refine ⟨forced,?_⟩
  intro h q p
  obtain ⟨g,t,e⟩ := fits a r q p
  exact ⟨g,t,fun x => lt_of_le (e x) h⟩

end Stratification.FiniteBounds.Ribbon

/-! Exact rank and unrestricted PR calibration in every finite layer. -/
namespace Stratification.FiniteBounds.Ribbon
open IIR SetLogic SetLogic.Ordinal

theorem rel (m : Nat) : Reliable (Thin.theory m) :=
  fun q r => total ((steps m q).2.1 r.2)

theorem graphValue (m : Nat) : Exact (PR.holds (graph m)) (o (Thin.theory m)) :=
  Browse.graphRank (Thin.pure m) (rel m)

theorem allRelations (m : Nat) (α : Ord) : Fits (Thin.theory m) α ↔ o (Thin.theory m) ≤ α :=
  cutAt (Thin.pure m) (rel m)

end Stratification.FiniteBounds.Ribbon

/-! Truncation is for the external proof only. The displayed
unrestricted order contains the original test on every edge. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse
variable {C : F 0} {L H : B 2} {k u v x y t d j : Nat} {q : PR 2}

def Payable (C : F 0) (H : B 2) :=
  ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w),
    Models M (Increment.theory C) → f.Pays H actionEdge

def Slice (C : F 0) (k : Nat) (H : B 2) :=
  Payable C H ∧ (∀ i t, header H usual i t → header (Increment.approval C) usual i t) ∧
    ∀ i t, i < k → header (Increment.approval C) usual i t → header H usual i t

theorem singleton (C : F 0) (k : Nat) :
    ∃ H, Payable C H ∧
      (∀ i t, header H usual i t → header (Increment.approval C) usual i t) ∧
      ∀ t, header (Increment.approval C) usual k t → header H usual k t := by
  by_cases h : ∃ d, header (Increment.approval C) usual k d
  · obtain ⟨d,e⟩ := h
    refine ⟨.both (Increment.approval C) (only k),?_,fun _ _ p => p.1,
      fun _ r => ⟨r,acceptsSelf _ _⟩⟩
    intro D M w f g i t p
    letI : Nonempty D := f.kp.nonempty
    exact payOne f (SetLogic.sound g (claimOfHeader e)) i t p.2
  · exact ⟨Ribbon.none,fun _ _ _ _ p => (p rfl).elim,fun _ _ p => (p rfl).elim,
      fun d e => (h ⟨d,e⟩).elim⟩

theorem truncate (C : F 0) (k : Nat) : ∃ H, Slice C k H := by
  induction k with
  | zero =>
    exact ⟨Ribbon.none,fun _ _ _ _ p => (p rfl).elim,fun _ _ p => (p rfl).elim,
      fun _ _ g => (Nat.not_lt_zero _ g).elim⟩
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨m,n,o,p⟩ := singleton C k
    refine ⟨.disj a m,?_,?_,?_⟩
    · intro D M w f g i t v
      exact Or.elim v (b f g i t) (n f g i t)
    · intro i t u
      exact Or.elim u (c i t) (o i t)
    · intro i t u r
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with h|rfl
      · exact Or.inl (d i t h r)
      · exact Or.inr (p t r)

def arena (H : B 2) := Graph H actionEdge

def lane (C : F 0) := arena (Increment.approval C)

def schedule (C : F 0) : PR 2 := Browse.code (lane C)

theorem authorized (a : SetLogic.Pure C) (g : Payable C H) :
    Provable (Increment.theory C) (PR.WF (Browse.code (arena H))) :=
  Browse.convert a (Ribbon.derive a _ (fun f p => Ribbon.certify f (g f p)))

theorem covered (a : SetLogic.Pure C) :
    Provable (Increment.theory (Increment.next C)) (PR.WF (schedule C)) :=
  Increment.in_theory (Increment.pure_next a) _
    (fun f p => Browse.realize f (Ribbon.certify f (Increment.funds f a p)))

end Stratification.FiniteBounds.Scale

/-! Any nontrivial walk stays in a single column. The first
digit bounds that column even if later digits are arbitrarily large. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse
variable {C : F 0} {L H : B 2} {k u v x y t d j : Nat} {q : PR 2}

theorem along (s : header (arena H) usual v u) : col v = col u ∧ col u < u := by
  obtain ⟨k,y,d,l,x,t,p,r,e,_⟩ := (readGraph _ _ _ _ _).mp s
  have a : col v = k := p.code ▸ key k y d
  have b : col u = l := r.code ▸ key l x t
  exact ⟨a.trans (e.trans b.symm), b.symm ▸ r.key⟩

theorem change (s : header (arena H) usual v u)
    (g : ∀ i t, i = col u → header H usual i t → header L usual i t) :
    header (arena L) usual v u := by
  obtain ⟨k,y,d,l,x,t,p,r,d_eq,h⟩ := (readGraph _ _ _ _ _).mp s
  have b : col u = l := r.code ▸ key l x t
  refine (readGraph _ _ _ _ _).mpr ⟨k,y,d,l,x,t,p,r,d_eq,?_⟩
  exact h.imp_right fun ⟨a,m,b₁⟩ => ⟨a,g k d (d_eq.trans b.symm) m,b₁⟩

theorem small (m : Slice C k H) (s : header (arena H) usual v u) :
    header (lane C) usual v u :=
  change s (fun i t _ => m.2.1 i t)

theorem large (m : Slice C k H) (s : header (lane C) usual v u) (b : col u < k) :
    header (arena H) usual v u :=
  change s (fun i t r => m.2.2 i t (r.symm ▸ b))

theorem pathMap (p : path H usual u)
    (g : ∀ i x y, cell usual u i x → cell usual u (i+1) y →
      header H usual y x → header L usual y x) :
    path L usual u := by
  obtain ⟨n,a,t,h⟩ := p
  refine ⟨n,a,t,?_⟩
  intro i l
  obtain ⟨x,m,r,q⟩ := h i l
  exact ⟨x,m,r,fun y py => g i x y m py (q y py)⟩

theorem shrinking (m : Slice C k H) (p : path (arena H) usual u) : path (lane C) usual u :=
  pathMap p (fun _ _ _ _ _ => small m)

theorem stays (p : path (arena H) usual u) (s : cell usual u 0 x)
    (e : cell usual u j y) : col y = col x := by
  obtain ⟨n,_,t,_⟩ := (show path (arena H) usual u from p)
  induction j generalizing y with
  | zero => exact congrArg col (p.single s e)
  | succ j ih =>
    obtain ⟨z,c⟩ := p.atIndex t (Nat.le_of_succ_le (t.index e))
    exact (along (p.edge c e)).1.trans (ih c)

theorem beginning (p : path H usual u) : ∃ x, cell usual u 0 x := by
  obtain ⟨n,_,t,_⟩ := (show path H usual u from p)
  exact p.atIndex t (Nat.zero_le n)

theorem retained (m : Slice C k H) (p : path (lane C) usual u)
    (s : cell usual u 0 x) (b : x ≤ k) : path (arena H) usual u := by
  apply pathMap p
  intro i y z a d e
  apply large m e
  rw [stays p s a]
  obtain ⟨n,_,t,_⟩ := (show path (lane C) usual u from p)
  obtain ⟨z₀,q⟩ := p.atIndex t (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (t.index d))
  exact Nat.lt_of_lt_of_le (along (p.edge s q)).2 b

end Stratification.FiniteBounds.Scale
