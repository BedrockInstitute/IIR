module

public import IIR.Upper.Uniformity

@[expose] public section

set_option autoImplicit false

/-! At a possibly nonstandard level use its witness directly to establish the guard.
Only the code of one standard two-variable matrix is read. Neither the level nor the
program number is decomposed as a standard number. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Horn Uniform Truth

theorem back (r : World M d) {i k : D} (m : M.mem i d) (b : M.mem k d)
    (g : ∃ y, M.mem y d ∧ Heights.Exhibit M i y)
    (v : Eval M.mem d (r.code rule) (r.pair k (r.pair i r.zero))) :
    Scoped M d (Algebra.single k) Action.L := by
  rw [push_scope r pure_rule b (r.pair_mem m r.zero_mem),rule,
    scoped_imp,scoped_wk,scoped_ren] at v
  have u : cons k (Subtype.val ∘ r.projectEnv (n := 1) (r.pair i r.zero)) ∘
      (fun _ : Fin 1 => 0) = Algebra.single k := by
    funext j
    have : j = 0 := by omega
    subst j
    rfl
  rw [u] at v
  apply v
  obtain ⟨y,p,q⟩ := g
  refine ⟨y,p,?_⟩
  let ρ := Subtype.val ∘ r.projectEnv (n := 1) (r.pair i r.zero)
  have t : Members M d ρ := fun a => (r.projectEnv _ a).property
  rw [Heights.dExhibit.valid.absolute r.part.trans (t.extend p),
    Heights.dExhibit.spec M r.ext]
  change Heights.Exhibit M (ρ 0) y
  have a : ρ 0 = i := r.get_zero m r.zero_mem
  exact a.symm ▸ q

end
end IIR.FiniteTarget

/-! Supply descriptions of a level and a program number to a single primitive
recursive linear order, allowing nonstandard indices. Primitive recursion checks the
numerical proof table without decoding nested level formulas of arbitrary depth. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Uniform Horn Test PR.Arith
variable {N : Type} {m : Nat}

def pattern (n k : Pat m) := Raw.derive Raw.z
  (Raw.one (Raw.every (Raw.either n (Raw.every (Raw.either k (Raw.form rule))))))

def stamp (a : Ops N) (n k : N) :=
  (ofPat (pattern (.var 0) (.var 1))).eval a (args n k)

def packStamp (n k : Tm m) :=
  (ofPat (pattern (.var (0 : Fin 2)) (.var 1))).sub (args n k)

theorem pack (a : Ops N) (v : Fin m → N) (i j : Tm m) :
    (packStamp i j).eval a v = stamp a (i.eval a v) (j.eval a v) := by
  rw [packStamp,Tm.eval_sub,Algebra.args_eq (fun q => (args i j q).eval a v)]
  rfl

theorem stamp_nat (i k : Nat) :
    stamp usual (numCode i) (numCode k) = encode (Raw.target [framed i k]) := by
  let v := args (Raw.form (k := 0) (reject (n := 0) i))
    (Raw.form (k := 0) (reject (n := 0) k))
  have e : Horn.eval v (pattern (.var 0) (.var 1)) = Raw.target [framed i k] := by
    simp only [pattern,Raw.target,Raw.derive,Raw.fact,Raw.z,Raw.one,Raw.every,Raw.either,
      Raw.tag,Horn.eval,Rules.eval_lit,Rules.eval_form]
    change pattern (Raw.form (reject (n := 0) i)) (Raw.form (reject (n := 0) k)) =
      pattern (Raw.form (reject (n := 0) i)) (Raw.form (reject (n := 1) k))
    rw [reject_shape 1 k]
  have q := encode_eval v (pattern (.var 0) (.var 1))
  rw [e, Algebra.args_eq (fun j => encode (v j))] at q
  exact q.symm

theorem read_stamp (f : Frame M w) (r : World M d) (i k : Digits M w) :
    f.expand (stamp f.ops i k) = r.fact 15 (r.pair r.zero
      (r.pair (r.tag 6 (r.tag 3 (f.expand i) (r.tag 6
        (r.tag 3 (f.expand k) (r.code rule)) r.zero)) r.zero) r.zero)) := by
  rw [stamp,expanded f r]
  simp only [pattern,Raw.derive,Raw.one,Raw.fact,Raw.every,Raw.either,
    Raw.tag,Raw.z,World.put,World.put_lit,World.put_form]
  rfl

end
end IIR.FiniteTarget

/-! On actual inputs the head test needs only one additional index i and two formula
codes. A finite standard proof for the original order of a fixed target makes the test
succeed at all sufficiently large step bounds. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Uniform Horn Test PR.Arith
variable {N : Type}

def ledger := Increment.book SetLogic.infAx

def pass : Test.B 2 :=
  .some (.var 1) (.some (.var 2) (.some (.var 3)
    (.both (checkpoint quoted (.var 4) (.join (.var 2) (.var 1)))
      (.both (checkpoint quoted (.var 4) (.join (.var 3) (.var 0)))
        (checkpoint ledger (.var 4) (packStamp (.var 1) (.var 0)))))))

theorem read_pass (a : Ops N) (k t : N) :
    Line.header pass a k t ↔
    ∃ i, a.less i t ∧ ∃ u, a.less u t ∧ ∃ v, a.less v t ∧
      (hit quoted).eval a (args t (a.join i u)) ∧
      (hit quoted).eval a (args t (a.join k v)) ∧
      (hit ledger).eval a (args t (stamp a u v)) := by
  rw [Line.header,pass]
  rw [B.eval]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  rw [B.eval]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  rw [B.eval]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  rw [B.eval,B.eval,read_checkpoint,read_checkpoint,read_checkpoint,pack]
  rfl

theorem eventual {i k : Nat} (p : Provable KP (framed i k)) :
    ∃ u, ∀ t ≥ u, Line.header pass usual k t := by
  have h : Provable (Increment.theory SetLogic.infAx) (framed i k) :=
    p.replace fun _ j => ax_theorem (.base j)
  obtain ⟨s,a⟩ := eventually_hit (quote_success i)
  obtain ⟨r,b⟩ := eventually_hit (quote_success k)
  obtain ⟨j,d⟩ := eventually_hit (encoded ((Increment.checker _ [framed i k]).mpr h))
  refine ⟨s+r+j+i+numCode i+numCode k+1, ?_⟩
  intro t l
  apply (read_pass usual k t).mpr
  refine ⟨i, show i < t by omega, numCode i, show numCode i < t by omega,
    numCode k, show numCode k < t by omega, a t (by omega), b t (by omega), ?_⟩
  rw [stamp_nat]
  exact d t (by omega)

end
end IIR.FiniteTarget

/-! Choose the local domain only after reading i from the head certificate. In a
nonstandard model, closure under the primitive recursive verifier suffices for both
numerical guards without external induction on membership. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Uniform Horn Test PR.Arith Truth

variable (f : Frame M w) (r : World M d)

include r in
theorem extract {i k u v t : Digits M w} (m : M.mem w d)
    (q : ∃ y, M.mem y d ∧ Heights.Exhibit M i.val y)
    (b : Within M d SetLogic.infAx)
    (a : (hit quoted).eval f.ops (args t (f.ops.join i u)))
    (j : (hit quoted).eval f.ops (args t (f.ops.join k v)))
    (p : (hit ledger).eval f.ops (args t (stamp f.ops u v))) :
    Scoped M d (Algebra.single k.val) Action.L := by
  have z := f.read_hit (guard_def f r) (guard_closed f r m) a i u rfl
  have z' := f.read_hit (guard_def f r) (guard_closed f r m) j k v rfl
  have y := f.read_hit (stable_def f d)
    (Increment.checked_rules f r (KP.pure .inf) b) p
  rw [StableAt, read_stamp f r] at y
  have top := r.force_head (r.q_seq.mp y) r.zero_mem (r.bad_empty _)
  have mi := r.part.trans m i.property
  have mk := r.part.trans m k.property
  have mm := r.pair_mem mi r.zero_mem
  have x := (r.eval_all r.zero_mem).mp top _ mi
  rw [r.eval_or mm] at x
  have g := (r.eval_all mm).mp (x.resolve_left (z _ r.zero_mem)) _ mk
  rw [r.eval_or (r.pair_mem mk mm)] at g
  exact back r mi mk q (g.resolve_left (z' _ mm))

theorem pays (s : TrueIn M Heights.sentence) : f.Pays pass actionEdge := by
  intro k cost h
  obtain ⟨i,_,u,_,v,_,a,j,p⟩ := (read_pass f.ops k cost).mp h
  obtain ⟨d,l,t⟩ := uniform f s i
  let r : World M d := ⟨f.kp,f.ext,l.1⟩
  obtain ⟨m,_⟩ := Numeric.holdsDigits f l.1.trans (l.kp f.kp f.ext)
  have b : Within M d SetLogic.infAx :=
    (true_domain ..).mp ((kp_rules _).mpr (l.kp f.kp f.ext) .inf)
  exact funded f l (k := k) (extract (t := cost) (u := u) (v := v) (i := i) (k := k) f r m t b a j p)

end
end IIR.FiniteTarget

/-! One primitive recursive linear order has type strictly above the supremum for all
fixed targets. External soundness of S₀ is used only to obtain actual well-foundedness
of this order. The IIR upper bound states its model requirements separately. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Uniform Test PR.Arith Ordinal

def mega := Algebra.compile (Line.U pass actionEdge)

theorem read_mega (u v : Nat) :
    PR.holds mega u v ↔ Line.r pass actionEdge usual u v :=
  (Algebra.eval_compile _ _).trans (Line.eval_U _ _ _ _ _)

theorem linear : Line.Strict (PR.holds mega) := by
  have e : PR.holds mega = Line.r pass actionEdge usual :=
    funext fun u => funext fun v => propext (read_mega u v)
  rw [e]
  exact Line.strict _ _

theorem top (u : Nat) (h : u ≠ 0) : PR.holds mega u 0 :=
  (read_mega _ _).mpr (Line.below_top _ _ _ h)

theorem contains (i : Nat) (q : PR 2) (p : L (theory i) q) :
    ∃ f : Nat → Nat, (∀ u, f u ≠ 0) ∧
      ∀ y x, PR.holds q y x → PR.holds mega (f y) (f x) := by
  obtain ⟨f,h,_,d⟩ := Line.copy pass actionEdge (Action.compile q) (PR.holds q)
    (eventual (front i p.2)) p.1 (edge_iff q)
  exact ⟨f,h,fun y x t => (read_mega ..).mpr ((d y x).mp t)⟩

theorem paid : L Heights.theory mega :=
  ⟨linear,Increment.paid Heights.pure pass actionEdge (fun f => pays f)⟩

theorem externalWF : WellFounded (PR.holds mega) :=
  HC.small_reliable Origin.original _ ⟨paid.1,Heights.move paid.2⟩

theorem common : ceiling ≤ belowZero mega paid.1 externalWF :=
  sup_le fun i => (bounds mega paid top (contains i) externalWF).1

theorem lower : ceiling < lineType mega paid.1 externalWF :=
  le_lt common (rank_lt _ _)

theorem cut : ceiling < o Heights.theory :=
  lt_of_le lower (line_le paid externalWF)

theorem comparison (b : Descent.Build) : ordinal ≤ ceiling ∧ ceiling < o Heights.theory ∧
    o Heights.theory < o (S₀ Origin.original) ∧ o (S₀ Origin.original) < o T :=
  ⟨bounded b,cut,Heights.limits⟩

end
end IIR.FiniteTarget
