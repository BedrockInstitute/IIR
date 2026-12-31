module

public import IIR.Profiles.Reflection

@[expose] public section

set_option autoImplicit false

/-!
# Checking one rule in a bounded parent

Compositionality uses bounded operations alone. For the foundation
clause the verifier also carries a dual code. Collecting a graph for
one sign at each argument lets bounded induction act on membership
in the resulting table. No induction on an arbitrary truth predicate
in the parent is required.
-/
namespace SetLogic.World
open MahloDomains
variable {D : Type} {M : Model D} {h : D}

/-- Every checking theory supplies the signed step. The unrestricted
KP proof in Verification.Induction is an alternative for the full host. -/
theorem signed_of_bounded {assumptions : Prop} [checking : CheckingTheory M assumptions]
    (w : World M h assumptions) : w.SignedInduction := by
  have floor : Models M Floor.Theory := by
    intro C p
    cases p with
    | extensional => exact (true_ext M).mpr fun _ _ _ e => w.ext _ _ e ▸ id
    | induction A m => exact (true_ind M A).mpr (checking.induction w.base A m)
  have b : Signed.Basis M := ⟨w.ext, floor, checking.col w.base⟩
  intro a na d hd dual
  exact Signed.induction_on_dual b w.paired
    (fun _ _ _ p => w.pair_iff.mp p) (fun _ hx => w.pair_mem hx hd) dual

end SetLogic.World

namespace MahloDomains.Desk
open SetLogic SetLogic.Horn SetLogic.Horn.Rules
variable {D : Type} {M : Model D} {h : D} (r : Desk M h)

abbrev small : Model {x // M.mem x h} := onDomain M h

include r

theorem num_mem (n : Nat) : M.mem (r.world.num n) h := by
  induction n with
  | zero => exact r.world.zero_mem
  | succ n ih => exact r.world.pair_mem r.world.zero_mem ih

theorem compositional : Truth.Tarski M.mem h :=
  r.world.compositional

theorem signed : r.world.SignedInduction := r.world.signed_of_bounded

theorem common_ok {c : Clause} (p : c ∈ common) : r.world.Stable c :=
  r.world.common_ok_of r.signed p

theorem small_ok {b : Basis} (extra : Within M h b.extra) {c : Clause}
    (p : c ∈ Rules.small b) : r.world.Stable c :=
  r.world.small_ok_of r.signed extra p

theorem respects {b : Basis} (extra : Within M h b.extra) (A : D) :
    Respects M.mem A (Rules.small b) (Truth.Invariant M.mem h) :=
  r.world.respects_of r.signed extra A

end MahloDomains.Desk

namespace MahloDomains.Desk
open SetLogic SetLogic.Horn SetLogic.Increment
variable {D : Type} {M : Model D} {h : D} {C : F 0}

theorem keeps (r : Desk M h) (a : SetLogic.Pure C) (e : Within M h C) {c : Clause}
    (m : c ∈ rules C) : r.world.Stable c := by
  simp only [rules,List.mem_append,List.mem_singleton] at m
  rcases m with g | rfl
  · exact r.common_ok g
  · intro v _
    change Truth.Invariant M.mem _ (r.world.fact 14 (r.world.put v (Raw.form C)))
    rw [r.world.put_form]
    exact r.world.q_ax.mpr fun _ hd => (r.world.sentence a hd).mpr e

end MahloDomains.Desk
