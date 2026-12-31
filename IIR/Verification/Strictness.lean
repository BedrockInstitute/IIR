module

public import IIR.Verification.Transfer

@[expose] public section

set_option autoImplicit false

/-! Prove the original well-foundedness sentence for the uniform linear order. First
take a progressive set, then a transitive model containing it. Account for every
predecessor using the operation table in that model. -/
namespace SetLogic.Uniform
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open Test PR PR.Arith Horn
variable {N : Type} {h w : D}

variable {b : Basis}

theorem in_closed (f : Frame M w) {B : D}
    (cl : Test.Closed f.ops Action.action (fun i => M.mem i.val B))
    {k t y x : Digits M w} (e : Line.edge actionEdge f.ops k t y x) :
    Action.Edge f.ops B k y x :=
  f.read_hit (c := .bounded) (Express.mem (Scope.only _) (Scope.const _ _))
    cl ((read_edge _ _ _ _ _).mp e)

theorem pays (f : Frame M w) (b : Basis) (t : Models M T) :
    f.Pays (permit b) actionEdge := by
  intro k cost p A subA progressive
  obtain ⟨G,g⟩ := f.ops_graph
  obtain ⟨h,z,⟨inside,extra⟩,_⟩ := b.use_models f.ext t (f.pair w (f.pair G A))
  let r : World M h := ⟨f.kp,f.ext,inside⟩
  obtain ⟨hw,v⟩ := r.pair_parts (x := w) (y := f.pair G A) z
  obtain ⟨hg,ha⟩ := r.pair_parts (x := G) (y := A) v
  have l := permit_claim f r extra hw p
  obtain ⟨B,closed,ti⟩ := f.relative_L k (G := G) ⟨rfl,rfl,g⟩ inside.trans hw hg l
  apply ti _ ha subA
  intro x all
  apply progressive x
  rintro y ⟨_,e⟩
  exact all y (in_closed f closed e)

theorem prove_graph (q : PR 2)
    (ind : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w), Models M T →
        SetInduction M w (f.arithmetic.rel q)) :
    Provable T (PR.WF q) :=
  completeT (PR.pure_wf q) fun _ e t =>
    (PR.wf_arithmetic t.kp e q).mpr fun _ f => ind f t

theorem prove_paid (H : Test.B 2) (E : Test.B 4)
    (paid : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w), Models M T → f.Pays H E) :
    Provable T (PR.WF (Algebra.compile (Line.U H E))) :=
  prove_graph (Algebra.compile (Line.U H E)) fun f t => f.program_ti (paid f t)

theorem prove (b : Basis) : Provable T (PR.WF (machine b)) :=
  prove_paid (permit b) actionEdge (fun f => pays f b)

/-- One fixed binary program in the original syntax works for any L and δ specified in
advance. -/
def universal : PR 2 := machine Seven.basis

theorem above_all :
    Line.Strict (PR.holds universal) ∧ Provable T (PR.WF universal) ∧
    (∀ x, x ≠ 0 → PR.holds universal x 0) ∧
    ∀ b (q : PR 2), Line.Strict (PR.holds q) → Provable (S₀ b) (PR.WF q) →
    ∃ f : Nat → Nat, (∀ x, f x ≠ 0) ∧ Function.Injective f ∧
      ∀ y x, PR.holds q y x ↔ PR.holds universal (f y) (f x) :=
  ⟨ordered _,prove _,top _,fun b _ s p => contains s (Seven.strongest b p)⟩

end SetLogic.Uniform

/-! The proper initial segment of the uniform order below 0 is a common upper bound.
External well-foundedness of this order alone implies soundness of the source theory
for all primitive recursive linear orders it proves well-founded. -/
namespace SetLogic.Ordinal
variable {S T : AxSet}

def belowZero (u : PR 2) (l : Line.Strict (PR.holds u)) (w : WellFounded (PR.holds u)) : Ord :=
  rank (line u l w) (0 : Nat)

theorem source_reliable (u : PR 2)
    (allEmbed : ∀ q : PR 2, L S q → ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
      (∀ i j, PR.holds q i j → PR.holds u (f i) (f j)))
    (reliable : WellFounded (PR.holds u)) : Reliable S := by
  intro q h
  obtain ⟨f, _, r⟩ := allEmbed q h
  exact pull_wf reliable f (fun e => r _ _ e)

theorem bounds (u : PR 2) (p : L T u)
    (top : ∀ n, n ≠ 0 → PR.holds u n 0)
    (allEmbed : ∀ q : PR 2, L S q → ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
      (∀ i j, PR.holds q i j → PR.holds u (f i) (f j)))
    (reliable : WellFounded (PR.holds u)) :
    o S ≤ belowZero u p.1 reliable ∧
    belowZero u p.1 reliable < lineType u p.1 reliable ∧
    lineType u p.1 reliable ≤ o T := by
  refine ⟨o_le ?_, rank_lt (line u p.1 reliable) (0 : Nat), line_le p reliable⟩
  intro q h w
  obtain ⟨f, nz, r⟩ := allEmbed q h
  apply le_type.mpr
  exact ⟨fun i => ⟨f i, top (f i) (nz i)⟩, fun e => r _ _ e⟩

theorem gap (u : PR 2) (p : L T u)
    (top : ∀ n, n ≠ 0 → PR.holds u n 0)
    (allEmbed : ∀ q : PR 2, L S q → ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
      (∀ i j, PR.holds q i j → PR.holds u (f i) (f j)))
    (reliable : WellFounded (PR.holds u)) : o S < o T := by
  obtain ⟨x, y, z⟩ := bounds u p top allEmbed reliable
  exact lt_of_le (le_lt x y) z

end SetLogic.Ordinal

/-! Strict ordinal upper bound. Soundness is an external assumption in Lean. Neither
linearity of the uniform order nor derivability of its original graph sentence needs
this assumption. -/
namespace SetLogic.Uniform
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open Test PR PR.Arith Horn
variable {N : Type} {h w : D}

open Ordinal

theorem admitted_line : L T universal := ⟨above_all.1,above_all.2.1⟩

theorem greatest : ∀ x, x ≠ 0 → PR.holds universal x 0 := above_all.2.2.1

theorem embeds (b : Basis) (q : PR 2) (l : L (S₀ b) q) :
    ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
      (∀ i j, PR.holds q i j → PR.holds universal (f i) (f j)) := by
  obtain ⟨f,h,_,s⟩ := above_all.2.2.2 b q l.1 l.2
  exact ⟨f,h,fun i j => (s i j).mp⟩

theorem strict (well : WellFounded (PR.holds universal)) (b : Basis) :
    Reliable (S₀ b) ∧ o (S₀ b) < o T :=
  ⟨source_reliable _ (embeds b) well,gap _ admitted_line greatest (embeds b) well⟩

theorem strict_of_reliable (soundness : Reliable T) (b : Basis) : o (S₀ b) < o T :=
  (strict (soundness _ admitted_line) b).2

end SetLogic.Uniform
