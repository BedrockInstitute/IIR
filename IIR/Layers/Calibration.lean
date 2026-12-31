module

public import IIR.Layers.FiniteHeight

@[expose] public section

set_option autoImplicit false

/-! A list of k distinct marked levels calls for at most k reflecting domains.
Ordinary levels can occur anywhere, and the list need not be sorted. -/
namespace IIR

namespace Thin

open Table SetLogic SetLogic.PR Numeric IIR.Heights SetLogic.Triple Epoch
variable {D : Type} {M : Model D} {w d x y : D} {n k : Nat}
variable {F : Nat → Prop} {U : D → Prop} {L : List Nat}

def Plan (M : Model D) (w : D) (F : Nat → Prop) : Nat → D → Prop
  | 0, d => Weak M w d ∧ (F 0 → Heights.Domain M d)
  | i+1, d => Weak M w d ∧ (F (i+1) → Heights.Domain M d) ∧
      ∃ y, M.mem y d ∧ Plan M w F i y

theorem takeOne (h : Supply M U k) (l : L.length ≤ k) (p : n ∈ L) :
    ∃ d i, U d ∧ Heights.Domain M d ∧ Supply M (insideD M d) i ∧
      (L.erase n).length ≤ i := by
  have u := List.length_pos_of_mem p
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨d,q,g,b⟩ := openSupply h
    exact ⟨d,k,q,g,b,by rw [List.length_erase_of_mem p]; omega⟩

theorem plan (f : Frame M w) (u : Plenty M w U) (h : Supply M U k)
    (l : L.length ≤ k) (covers : ∀ i ≤ n, F i → i ∈ L) :
    ∃ d, U d ∧ Plan M w F n d := by
  induction n generalizing U k L with
  | zero =>
    by_cases a : F 0
    · obtain ⟨d,_,e,p,_⟩ := takeOne h l (covers _ (Nat.le_refl _) a)
      exact ⟨d,e,(withinDomain f p).1,fun _ => p⟩
    obtain ⟨d,e,_,p⟩ := u.2 w u.1
    exact ⟨d,e,p,fun b => (a b).elim⟩
  | succ n ih =>
    by_cases a : F (n+1)
    · obtain ⟨d,i,e,t,b,j⟩ := takeOne h l (covers _ (Nat.le_refl _) a)
      obtain ⟨y,z,r⟩ := ih (withinDomain f t).2 b j
        (fun x q p => (List.mem_erase_of_ne (by omega)).mpr (covers x (by omega) p))
      exact ⟨d,e,(withinDomain f t).1,fun _ => t,y,z,r⟩
    obtain ⟨y,z,r⟩ := ih u h l fun x q p => covers x (by omega) p
    obtain ⟨d,e,i,t⟩ := u.2 y z
    exact ⟨d,e,t,fun b => (a b).elim,y,i,r⟩

end Thin

end IIR

/-! Preserve the registration relation for earlier universes at every step. Only data
levels specified by the plan need reflection for all requests. -/
namespace IIR

namespace Thin

open Table SetLogic SetLogic.PR Numeric IIR.Heights SetLogic.Triple Epoch
variable {D : Type} {M : Model D} {w d x y : D} {n k : Nat}
variable {F : Nat → Prop} {U : D → Prop} {L : List Nat}

open Arithmetic

theorem strong {m : Machine (Digits M w)} {r : Run M w m} {a : D}
    (g : r.rules = base m (rules m)) (l : Mahlo r a) : AllKeys m (r.state a) := by
  intro p v z
  obtain ⟨b,u,q,x⟩ := l.reflect (requestable m p) (l.allRequests v)
  have c := q.full g p
  have k : Additional m (p.type m z) := Or.inr ⟨_,rfl⟩
  apply r.accept l.ordinal u
  rw [g,Grants,moreYes _ _ _ k,moreRel _ _ _ k,keyValid,keyRelation]
  exact ⟨⟨enoughAtLimit q x,c⟩,c.per z⟩

theorem extendCover {m : Machine (Digits M w)} {S : Predicate (Digits M w)}
    {r : Run M w m} (s : Track m (rules m) n S)
    (v : Covered m S n F) (a : F n → AllKeys m S)
    (y : r.seed = raise m S n) (b : Bench r d) :
    Covered m (r.state d) (n+1) F := by
  obtain ⟨p,e⟩ := extendsBase y b s.checks
  have c : Extends m S (r.state d) := by
    refine ⟨p,?_⟩
    intro z h
    apply Or.inl
    rw [y]
    exact Or.inl h
  intro i l h
  by_cases u : i = n
  · subst i
    exact ⟨S,c,e,a h⟩
  have t : i < n := by omega
  obtain ⟨T,j,k,q⟩ := v i t h
  exact ⟨T,j.chain c,(p ((s.checks.below i).mpr t)).2.symm.trans k,q⟩

theorem build (f : Frame M w) (t : Plan M w F n d) :
    ∃ T, Track (machine f) (rules (machine f)) n T ∧ Storable M w d T ∧
      Covered (machine f) T n F ∧ (F n → AllKeys (machine f) T) := by
  have q : FiniteRules (machine f) (rules (machine f)) := Arithmetic.finite (machine f)
  induction n generalizing d with
  | zero =>
    obtain ⟨⟨u,b⟩,z⟩ := t
    have h := u.zero f
    let r := start f q h (fun {_ _ _} g => False.elim g) (fun {_} g => False.elim g)
    exact ⟨_,.first (r := r) rfl (bench f r q.base h u b) rfl,
      (fun _ i j => exportTable f r q.base h u.trans i j),
      (fun _ c => (Nat.not_lt_zero _ c).elim),
      fun c => strong rfl (reflected f r q.base h (z c))⟩
  | succ n ih =>
    obtain ⟨⟨u,b⟩,z,e,l,t⟩ := t
    obtain ⟨S,v,h,p,a⟩ := ih t
    have y := (h d u l).raise f u n
    have k := v.checks
    let r := start f q y (Clean.raise k.clean n) (raiseSound k.clean k.sound k.fresh)
    have g := bench f r q.base y u b
    exact ⟨_,.next (r := r) v rfl g rfl,
      (fun _ i j => exportTable f r q.base y u.trans i j),
      extendCover v p a rfl g,
      fun c => strong rfl (reflected f r q.base y (z c))⟩

end Thin

end IIR

/-! For k exceptional levels use k reflecting domains and two applications of
parameter coverage. At k = 0 this still gives P₂. -/
namespace IIR

namespace Thin

open Table SetLogic SetLogic.PR Numeric IIR.Heights SetLogic.Triple Epoch
variable {D : Type} {M : Model D} {w d x y : D} {n k : Nat}
variable {F : Nat → Prop} {U : D → Prop} {L : List Nat}

open SetLogic.Ordinal

def requirement : Nat → SetLogic.F 0
  | 0 => ax 2
  | k+1 => .and (ax 2) (FiniteTarget.sentence k)

def theory (k : Nat) := Increment.theory (requirement k)

theorem pure (k : Nat) : SetLogic.Pure (requirement k) := by
  cases k with
  | zero => exact pureAx 2
  | succ k => exact .both (pureAx 2) (FiniteTarget.pure k)

theorem criterion (M : Model D) (k : Nat) :
    TrueIn M (requirement k) ↔ TrueIn M (ax 2) ∧ Supply M (fun _ => True) k := by
  cases k with
  | zero => exact ⟨fun t => ⟨t,trivial⟩,And.left⟩
  | succ k =>
    change TrueIn M (ax 2) ∧ TrueIn M (FiniteTarget.sentence k) ↔ _
    rw [FiniteTarget.meaning]
    exact and_congr_right fun _ => exists_congr fun _ => ⟨fun t => ⟨trivial,t⟩,And.right⟩

def Listed (k : Nat) (F : Nat → Prop) := ∃ L : List Nat, L.length ≤ k ∧ ∀ i, F i → i ∈ L

theorem purchase (h : Listed k F) (f : Frame M w) (t : TrueIn M (requirement k)) (n : Nat) :
    ∃ T, Track (machine f) (rules (machine f)) n T ∧ Covered (machine f) T n F := by
  obtain ⟨L,l,e⟩ := h
  obtain ⟨b,c⟩ := (criterion M k).mp t
  obtain ⟨d,_,u⟩ := plan f (outer f b) c l (n := n) (fun i _ => e i)
  obtain ⟨T,v,_,a,_⟩ := build f u
  exact ⟨T,v,a⟩

def Uses (k : Nat) (q : PR 2) := ∃ F, Listed k F ∧ Proves F q

theorem same {q : PR 2} (h : Uses k q) : Provable (theory k) (PR.WF q) := by
  obtain ⟨F,l,p⟩ := h
  obtain ⟨n,v⟩ := induction p
  apply Increment.in_theory (pure k)
  intro D M w f t
  obtain ⟨T,s,b⟩ := purchase l f t (n+1)
  exact v s (Nat.le_refl _) b

end Thin

end IIR

/-! The theory with a fixed number of marked levels lies strictly between consecutive
theories of reflecting domains. Primitive recursive linear orders witness both gaps
under the same ordinal convention. -/
namespace IIR

namespace Thin

open Table SetLogic SetLogic.PR Numeric IIR.Heights SetLogic.Triple Epoch
variable {D : Type} {M : Model D} {w d x y : D} {n k : Nat}

open SetLogic.Ordinal
theorem higher (f : Frame M w) (h : Nested M k d) :
    Heights.Domain M d ∧ Within M d (requirement k) := by
  cases k with
  | zero => exact ⟨h,localAxioms f h 1⟩
  | succ k =>
    obtain ⟨u,t⟩ := FiniteTarget.inside_previous h
    exact ⟨u,localAxioms f u 1,t⟩

def line (k : Nat) := Increment.order (requirement k)

theorem above (k : Nat) : L (FiniteTarget.theory k) (line k) := by
  refine ⟨Increment.ordered _,Increment.paid (FiniteTarget.pure k) _ _ ?_⟩
  intro D M w f h q cost p
  obtain ⟨d,j⟩ := (FiniteTarget.meaning ..).mp h
  obtain ⟨t,u⟩ := higher f j
  obtain ⟨m,_⟩ := Numeric.holdsDigits f t.1.trans (t.kp f.kp f.ext)
  exact FiniteTarget.funded f t (Increment.pay f ⟨f.kp,f.ext,t.1⟩ (pure k) u m p)

theorem strict (k : Nat) : o (theory k) < o (FiniteTarget.theory k) := by
  have p := above k
  have w := HC.small_reliable Origin.original _ ⟨p.1,Heights.move (FiniteTarget.into p.2)⟩
  exact gap (line k) p (Increment.top _) (Increment.includes (pure k)) w

end Thin

end IIR

/-! Each fixed bound on exceptional levels leaves a well-order unprovable. Removing
the bound recovers the original tests program by program, hence also their ordinal
supremum. -/
namespace IIR

namespace Thin

open SetLogic SetLogic.PR SetLogic.Ordinal
variable {k : Nat} {q : PR 2}

theorem separation (k : Nat) :
    Line.Strict (PR.holds (line k)) ∧ WellFounded (PR.holds (line k)) ∧
    Provable (FiniteTarget.theory k) (PR.WF (line k)) ∧ ¬Uses k (line k) := by
  have p := above k
  have w := HC.small_reliable Origin.original _ ⟨p.1,Heights.move (FiniteTarget.into p.2)⟩
  have b := (bounds _ p (Increment.top _) (Increment.includes (pure k)) w).1
  have c := le_lt b (rank_lt _ _)
  exact ⟨p.1,w,p.2,fun u => lt_not_ge.mp c (line_le ⟨p.1,same u⟩ w)⟩

end Thin

end IIR
