module

public import IIR.SetTheory.UniformReflection

@[expose] public section

set_option autoImplicit false

/-! The uniform order allows one specified pure closed sentence as an extra axiom of
the ambient KP theory. Replace only the fixed axiom leaf and preserve the rest of the
encoding. -/
namespace SetLogic.Increment
open Slice Horn Horn.Rules
open PR Uniform
variable {D : Type} {M : Model D} {n m : Nat} {h w : D} {C : F 0}

open Horn.Raw
def theory (C : F 0) := Add KP C
def clause (C : F 0) : Clause := mk0 (axiomOf (form C),[])
def rules (C : F 0) : Program := common ++ [clause C]

theorem accepted {Q : Word → Prop} :
    Horn.Ready Q (clause C) ↔ Q (axiomOf (form C)) := by
  unfold Horn.Ready clause mk0
  dsimp only
  simp only [ready_nil, true_implies, axiomOf, fact, Horn.eval, eval_lit, eval_form]
  exact ⟨fun h => h Fin.elim0, fun h _ => h⟩

theorem criterion {Q : Word → Prop} :
    Closed Q (rules C) ↔ Core Q ∧ Q (axiomOf (form C)) := by
  simp only [rules,Closed.append_iff,core_iff,Closed.cons_iff,Closed.nil_iff,and_true,accepted]

theorem generates {Γ : Seq n} (p : Deriv (theory C) Γ) :
    Generated (rules C) (target Γ) := by
  obtain ⟨L,e⟩ := criterion.mp (generated_closed (rules C))
  refine L.derive_of ?_ p
  intro A r
  cases r with
  | base a => exact L.fromBase _ (L.kp a)
  | step => exact e

theorem checker (C : F 0) (Γ : Seq n) :
    Generated (rules C) (target Γ) ↔ Deriv (theory C) Γ := by
  have f : Closed (Check.value (theory C) Check.ignore) (rules C) :=
    criterion.mpr ⟨Check.checkCore _ _ (fun r => Add.base r),
      (show Check.Axiom (theory C) (form C) from ⟨_,rfl,.step⟩)⟩
  exact ⟨fun p => Check.read_deriv (f.run p),generates⟩

theorem keeps (r : World M h) (a : SetLogic.Pure C) (e : Within M h C) {c : Clause}
    (m : c ∈ rules C) : r.Stable c := by
  simp only [rules,List.mem_append,List.mem_singleton] at m
  rcases m with g | rfl
  · exact r.common_ok g
  · intro v _
    change Truth.Invariant M.mem _ (r.fact 14 (r.put v (Raw.form C)))
    rw [r.put_form]
    exact r.q_ax.mpr fun _ hd => (r.sentence a hd).mpr e

theorem pure (a : SetLogic.Pure C) : ∀ ⦃A⦄, theory C A → SetLogic.Pure A := by
  intro A r
  cases r with
  | base k => exact k.pure
  | step => exact a

theorem base_kp (g : Models M (theory C)) : KPRules M :=
  (kp_rules _).mp fun _ a => g (.base a)

end SetLogic.Increment

/-! Reuse the numerical formula codes, program interpretation and linear order
construction for the uniform order. Only the axiom checking table changes. -/
namespace SetLogic.Increment
open Slice Horn Horn.Rules
open PR Uniform
variable {D : Type} {M : Model D} {n m : Nat} {h w : D} {C : F 0}

open Test PR.Arith
variable {N : Type}

def book (C : F 0) := ofHorn (rules C)
def approval (C : F 0) : Test.B 2 :=
  .some (.var 1) (.both (checkpoint quoted (.var 2) (.join (.var 1) (.var 0)))
    (checkpoint (book C) (.var 2) (packFinish (.var 0))))

def order (C : F 0) := Algebra.compile (Line.U (approval C) actionEdge)

theorem read_approval (C : F 0) (a : Ops N) (k t : N) :
    Line.header (approval C) a k t ↔
    ∃ r, a.less r t ∧ (hit quoted).eval a (args t (a.join k r)) ∧
        (hit (book C)).eval a (args t (finish a r)) := by
  rw [Line.header, approval, B.eval]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  rw [B.eval,read_checkpoint,read_checkpoint,pack_finish]
  exact .rfl

theorem claim_of (a : SetLogic.Pure C) {q : PR 2} (v : Provable (theory C) (PR.WF q)) :
    Provable (theory C) (claim (Action.compile q)) := by
  apply complete_extensional (.base .extAx) (pure a) (pure_claim _)
  intro D M e t
  letI : Nonempty D := (base_kp t).nonempty
  rw [TrueIn, claim, Sat]
  intro x
  rw [Sat]
  by_cases h : Sat M (cons x Fin.elim0) (reject (Action.compile q))
  · exact .inl h
  · exact .inr (Action.wf_L (base_kp t) e q (sound t v) _ fun _ f m => read_reject f _ _ m h)

theorem eventual_permit {k : Nat} (p : Provable (theory C) (claim k)) :
    ∃ u, ∀ t ≥ u, Line.header (approval C) usual k t := by
  obtain ⟨s,a⟩ := eventually_hit (quote_success k)
  obtain ⟨j,d⟩ := eventually_hit (encoded ((checker C [claim k]).mpr p))
  refine ⟨s+j+numCode k+1, ?_⟩
  intro t e
  apply (read_approval C usual k t).mpr
  refine ⟨numCode k, show numCode k < t by omega, a t (by omega), ?_⟩
  rw [finish_nat]
  exact d t (by omega)

theorem reads (C : F 0) (u v : Nat) :
    PR.holds (order C) u v ↔ Line.r (approval C) actionEdge usual u v :=
  (Algebra.eval_compile _ _).trans (Line.eval_U _ _ _ _ _)

theorem ordered (C : F 0) : Line.Strict (PR.holds (order C)) := by
  have e : PR.holds (order C) = Line.r (approval C) actionEdge usual :=
    funext fun u => funext fun v => propext (reads C u v)
  rw [e]
  exact Line.strict _ _

theorem top (C : F 0) (u : Nat) (h : u ≠ 0) : PR.holds (order C) u 0 :=
  (reads _ _ _).mpr (Line.below_top _ _ _ h)

theorem contains (a : SetLogic.Pure C) {q : PR 2} (s : Line.Strict (PR.holds q))
    (p : Provable (theory C) (PR.WF q)) :
    ∃ f : Nat → Nat, (∀ u, f u ≠ 0) ∧ Function.Injective f ∧
      ∀ y x, PR.holds q y x ↔ PR.holds (order C) (f y) (f x) := by
  obtain ⟨f,h,i,d⟩ := Line.copy (approval C) actionEdge (Action.compile q) (PR.holds q)
    (eventual_permit (claim_of a p)) s (edge_iff q)
  exact ⟨f,h,i,fun y x => (d y x).trans (reads C _ _).symm⟩

end SetLogic.Increment

/-! Verify local truth of the new axiom in an arbitrary model. Nonstandard program
indices come from the numerical description of the actual proof table. -/
namespace SetLogic.Increment
open Slice Horn Horn.Rules
open PR Uniform
variable {D : Type} {M : Model D} {n m : Nat} {h w : D} {C : F 0}

open Test PR.Arith Truth
noncomputable section
variable (f : Frame M w) (r : World M h)

include r in
theorem checked_rules (pureC : SetLogic.Pure C) (extra : Within M h C) :
    Test.Closed f.ops (book C) (StableAt f h) := by
  unfold book
  rw [closed_ofHorn]
  intro c p v z
  unfold StableAt at *
  rw [expanded f r v c.out]
  apply keeps r pureC extra p
  intro x a
  rw [← expanded f r]
  exact z x a

theorem pay_claim (pureC : SetLogic.Pure C) (extra : Within M h C) {u t : Digits M w}
    (p : (hit (book C)).eval f.ops (args t (finish f.ops u))) :
    Eval M.mem h (r.tag 6 (r.tag 3 (f.expand u) (r.code Action.L)) r.zero) r.zero := by
  have a := f.read_hit (stable_def f h) (checked_rules f r pureC extra) p
  rw [StableAt, read_end f r] at a
  exact r.force_head (r.q_seq.mp a) r.zero_mem (r.bad_empty _)

include r in
theorem pay (pureC : SetLogic.Pure C) (extra : Within M h C)
    (wIn : M.mem w h) {k t : Digits M w} (v : Line.header (approval C) f.ops k t) :
    Scoped M h (Algebra.single k.val) Action.L := by
  obtain ⟨a,_,q,p⟩ := (read_approval C f.ops k t).mp v
  have z := f.read_hit (guard_def f r) (guard_closed f r wIn) q k a rfl
  have y := pay_claim f r pureC extra p
  have hk := r.part.trans wIn k.property
  have u := (r.eval_all r.zero_mem).mp y _ hk
  rw [r.eval_or (r.pair_mem hk r.zero_mem)] at u
  exact (push_one r Action.pure_L hk r.zero_mem).mp (u.resolve_left (z _ r.zero_mem))

end
end SetLogic.Increment

/-! Covering each parameter by a domain satisfying the seven clauses and a specified
pure sentence C suffices to prove well-foundedness of the uniform order for KP plus C.
The conclusion uses the original graph formula in the original calculus. -/
namespace SetLogic.Increment
open Slice Horn Horn.Rules
open PR Uniform
variable {D : Type} {M : Model D} {n m : Nat} {h w : D} {C : F 0}

def cell (C : F 0) : F 2 := .and (.mem 1 0)
  (.and (inside 0 Seven.table) (restrict 0 (embed C)))
def next (C : F 0) : F 0 := .all (.ex (cell C))

theorem valid (a : SetLogic.Pure C) : Matrix (cell C) :=
  .both .pos (.both (matrix_inside ..) ((a.rename Fin.elim0).within _))

theorem pure_next (a : SetLogic.Pure C) : SetLogic.Pure (next C) := .each (.some (valid a).pure)

theorem read (M : Model D) (C : F 0) :
    TrueIn M (next C) ↔ ∀ x, ∃ h, M.mem x h ∧ Interior M h Seven.table ∧ Within M h C := by
  simp only [TrueIn,next,cell,Sat,sat_inside,sat_restrict,scoped_embed]
  exact Iff.rfl

theorem funds (f : Frame M w) (a : SetLogic.Pure C) (s : TrueIn M (next C)) :
    f.Pays (approval C) actionEdge := by
  intro k cost p A subA progressive
  obtain ⟨G,g⟩ := f.ops_graph
  obtain ⟨h,z,inside,extra⟩ := (read M C).mp s (f.pair w (f.pair G A))
  let r : World M h := ⟨f.kp,f.ext,inside⟩
  obtain ⟨hw,v⟩ := r.pair_parts (x := w) (y := f.pair G A) z
  obtain ⟨hg,ha⟩ := r.pair_parts (x := G) (y := A) v
  have l := pay f r a extra hw p
  obtain ⟨B,closed,ti⟩ := f.relative_L k (G := G) ⟨rfl,rfl,g⟩ inside.trans hw hg l
  apply ti _ ha subA
  intro x all
  apply progressive x
  rintro y ⟨_,e⟩
  exact all y (in_closed f closed e)

theorem in_theory (a : SetLogic.Pure C) (q : PR 2)
    (i : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w), TrueIn M C →
      SetInduction M w (f.arithmetic.rel q)) : Provable (theory C) (PR.WF q) := by
  apply complete_extensional (.base .extAx) (pure a) (pure_wf q)
  intro D M e t
  exact (wf_arithmetic (base_kp t) e q).mpr fun _ f => i f (t .step)

theorem paid (a : SetLogic.Pure C) (H : Test.B 2) (E : Test.B 4)
    (i : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w), TrueIn M C → f.Pays H E) :
    Provable (theory C) (PR.WF (Algebra.compile (Line.U H E))) :=
  in_theory a _ fun f t => f.program_ti (i f t)

theorem from_next (a : SetLogic.Pure C) :
    Provable (theory (next C)) (PR.WF (order C)) :=
  paid (pure_next a) (approval C) actionEdge (fun f => funds f a)

open Ordinal
theorem includes (a : SetLogic.Pure C) (q : PR 2) (p : L (theory C) q) :
    ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
      ∀ i j, PR.holds q i j → PR.holds (order C) (f i) (f j) := by
  obtain ⟨f,g,_,s⟩ := contains a p.1 p.2
  exact ⟨f,g,fun i j => (s i j).mp⟩

end SetLogic.Increment

/-! For a two-block sentence C with bounded matrix, the applications pass from C to
next C both for truth in the hereditarily countable sets and for provability in T. The
ordinal comparison itself needs only transfer of the well-foundedness proofs for each
code q. -/
namespace SetLogic.Increment
open Slice Horn Horn.Rules
open PR Uniform
variable {D : Type} {M : Model D} {n m : Nat} {h w : D} {C : F 0}

open Ordinal

theorem relation {X Y : AxSet} (s : ∀ q, Provable X (WF q) → Provable Y (WF q)) :
    o X ≤ o Y := by
  apply o_le
  intro q p w
  exact line_le (S := Y) ⟨p.1,s q p.2⟩ w

end SetLogic.Increment
