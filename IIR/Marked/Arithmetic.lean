module

public import IIR.Marked.Conservativity

@[expose] public section

set_option autoImplicit false

/-!
# One finite Horn program for every height

A marker (tag 16, private to these four clauses) constrains the shape of the
height instances in a standard derivation. The step also demands the previous
axiom itself and a checked renaming under the new binder. This second demand
allows internal soundness even on nonstandard certificates.
-/
namespace Stratification.Finite
open SetLogic IIR.RecursiveMahlo Horn Horn.Rules Horn.Raw
variable {n m : Nat} {L : Part} {P : Fragment} {Q : Word → Prop}

inductive Scheme (L : Part) (P : Fragment) : AxSet where
  | base {a : F 0} : KP a → Scheme L P a
  | level (i : Nat) : Scheme L P (demandAbove i L P)

theorem specialize {Γ : Seq n} (d : SetLogic.Deriv (Scheme L P) Γ) :
    SetLogic.Deriv Theory Γ := by
  apply d.replace
  intro C h
  cases h with
  | base b => exact ax_theorem (.base b)
  | level i => exact ax_theorem (.top i L P)

theorem compression (Γ : Seq n) :
    SetLogic.Deriv Theory Γ ↔ SetLogic.Deriv (Scheme fixedPart Seven.table) Γ := by
  refine ⟨fun d => d.replace ?_,specialize⟩
  intro C h
  cases h with
  | base b => exact ax_theorem (.base b)
  | top i L P =>
    apply complete_extensional (.base .extAx) (fun _ a => ?_) (pure (.top i L P))
    · intro D M e t
      have k := (kp_rules _).mp (fun _ b => t (.base b))
      obtain ⟨x,u⟩ := (read ..).mp (t (.level i))
      exact (read ..).mpr ⟨x,Tower.map
        (fun _ s => mahlo.supports ((domain_iff k e).mp (sufficient s)))
        (fun _ s => Seven.all_fragments k e s P) u⟩
    · cases a with
      | base g => exact g.pure
      | level i => exact pure (.top i fixedPart Seven.table)

namespace Program

def mark (x : Pat n) : Pat n := fact 16 x
def ticket (x : Pat n) : Pat n := axiomOf (exists₁ x)
def freshBody (P : Fragment) (b : Pat n) : Pat n :=
  both (form (inside (n := 1) 0 P)) (Raw.bex z b)
def register (L : Part) : Clause := mk0 (mark (form (insidePart (n := 1) 0 L)), [])
def extend (P : Fragment) : Clause := mk2 fun a b =>
  (mark (freshBody P b), [mark a,rename (under shift) a b])
def promote (P : Fragment) : Clause := mk2 fun a b =>
  (ticket (freshBody P b), [mark a,ticket a,rename (under shift) a b])
def program (L : Part) (P : Fragment) : Horn.Program :=
  common ++ [register L,Increment.clause (demandAbove 0 L P),extend P,promote P]

theorem reg :
    Ready Q (register L) ↔ Q (mark (form (insidePart (n := 1) 0 L))) := by
  unfold Ready register mk0
  dsimp only
  simp only [ready_nil,true_implies,mark,fact,Horn.eval,eval_lit,eval_form]
  exact ⟨fun h => h Fin.elim0,fun h _ => h⟩

theorem ext :
    Ready Q (extend P) ↔ ∀ a b, Q (mark a) → Q (rename (under shift) a b) →
      Q (mark (freshBody P b)) := by
  unfold Ready extend mk2
  dsimp only
  simp only [List.forall_mem_cons,ready_nil,and_true,and_imp,mark,fact,freshBody,
    both,Raw.bex,tag,Horn.eval,eval_lit,eval_form]
  exact ⟨fun h a b => h (cons a (cons b Fin.elim0)),fun h v => h (v 0) (v 1)⟩

theorem pro :
    Ready Q (promote P) ↔ ∀ a b, Q (mark a) → Q (ticket a) →
      Q (rename (under shift) a b) → Q (ticket (freshBody P b)) := by
  unfold Ready promote mk2
  dsimp only
  simp only [List.forall_mem_cons,ready_nil,and_true,and_imp,mark,fact,freshBody,
    ticket,axiomOf,exists₁,both,Raw.bex,tag,Horn.eval,eval_lit,eval_form]
  exact ⟨fun h a b => h (cons a (cons b Fin.elim0)),fun h v => h (v 0) (v 1)⟩

theorem ready :
    Closed Q (program L P) ↔
    Core Q ∧ Q (mark (form (tower L P 0))) ∧ Q (ticket (form (tower L P 0))) ∧
    (∀ a b, Q (mark a) → Q (rename (under shift) a b) → Q (mark (freshBody P b))) ∧
    (∀ a b, Q (mark a) → Q (ticket a) → Q (rename (under shift) a b) →
      Q (ticket (freshBody P b))) := by
  rw [program,Closed.append_iff,core_iff,Closed.cons_iff,reg,Closed.cons_iff,
    Increment.accepted,Closed.cons_iff,ext,Closed.cons_iff,pro,Closed.nil_iff,and_true]
  rfl

theorem next (i : Nat) :
    freshBody P (form (k := m) (ren (up (Fin.succ : Ren 0 1)) (tower L P i))) =
    form (tower L P (i+1)) := by
  have e : up (Fin.succ : Ren 0 1) = fun _ => 0 := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ t => exact Fin.elim0 t
  rw [e]
  rfl

theorem complete {Γ : Seq n} (d : SetLogic.Deriv (Scheme L P) Γ) :
    Generated (program L P) (target Γ) := by
  obtain ⟨r,b,t,x,y⟩ := ready.mp (generated_closed _)
  apply r.derive_of _ d
  intro C h
  cases h with
  | base g => exact r.fromBase _ (r.kp g)
  | level i =>
    suffices Generated (program L P) (mark (form (tower L P i))) ∧
        Generated (program L P) (ticket (form (tower L P i))) from this.2
    induction i with
    | zero => exact ⟨b,t⟩
    | succ i ih =>
      have f := r.mapped (r.actUnder (r.actShift (n := 0))) (tower L P i)
      rw [← next]
      exact ⟨x _ _ ih.1 f,y _ _ ih.1 ih.2 f⟩

def extra (L : Part) (P : Fragment) : Check.Extra := fun _ a =>
  ∃ i, a = form (tower L P i)

theorem extendShape {a b : Word} (s : extra L P 16 a) (h : Check.Rename (under shift) a b) :
    ∃ i, freshBody P b = form (tower L P i) := by
  obtain ⟨i,rfl⟩ := s
  rw [h (.next .raise) (tower L P i) rfl]
  exact ⟨i+1,next i⟩

theorem sound : Closed (Check.value (Scheme L P) (extra L P)) (program L P) := by
  refine ready.mpr ⟨Check.checkCore _ _ (fun h => Scheme.base h),?_,?_,?_,?_⟩
  · exact (show extra L P 16 (form (tower L P 0)) from ⟨0,rfl⟩)
  · exact (show Check.Axiom (Scheme L P) (form (demandAbove 0 L P)) from ⟨_,rfl,.level 0⟩)
  · intro a b s h
    exact extendShape (a := a) (b := b) (L := L) (P := P) s h
  · intro a b s _ h
    obtain ⟨i,g⟩ := extendShape (a := a) (b := b) (L := L) (P := P) s h
    rw [g]
    exact (show Check.Axiom (Scheme L P) (form (demandAbove i L P)) from ⟨_,rfl,.level i⟩)

theorem check (L : Part) (P : Fragment) (Γ : Seq n) :
    Generated (program L P) (target Γ) ↔ SetLogic.Deriv (Scheme L P) Γ :=
  ⟨fun p => Check.read_deriv (sound.run p),complete⟩

def archive : Horn.Program := program fixedPart Seven.table

theorem certificate (Γ : Seq n) :
    Generated archive (target Γ) ↔ SetLogic.Deriv Theory Γ :=
  (check _ _ Γ).trans (compression Γ).symm

end Program
end Stratification.Finite

/-!
# Validity of the finite program inside a possibly nonstandard KP model

The witness for the next level is chosen only after decoding the witness for
the previous one. No correctness assertion about the marker is needed here.
-/
namespace Stratification.Finite.Program
open SetLogic IIR.RecursiveMahlo Horn Horn.Rules Horn.Raw Truth
variable {D : Type} {M : Model D} {h : D} {P : Fragment} {L : Part}
noncomputable section
variable (w : World M h)

theorem marked (x : D) : Invariant M.mem h (w.fact 16 x) := by
  rw [w.q_fact]
  simp [Verdict,w.numeral_iff,w.num_inj]

def advance (P : Fragment) (b : D) :=
  w.tag 7 (w.tag 2 (w.code (inside (n := 1) 0 P))
    (w.tag 7 (w.tag 2 (w.tag 0 w.zero (w.next w.zero)) b) w.zero)) w.zero

theorem grow (s : TrueIn (onDomain M h) (cover P)) {a b : D}
    (old : Valid M.mem h (w.tag 7 a w.zero))
    (mv : Rename M.mem h (w.pair (w.num 2) w.zero) a b) :
    Valid M.mem h (advance w P b) := by
  intro e he
  obtain ⟨y,hy,v⟩ := (w.eval_ex he).mp (old _ he)
  obtain ⟨x,u,t⟩ := (coverage _).mp s ⟨y,hy⟩
  have hx := x.property
  have he' := w.pair_mem hx he
  have he'' := w.pair_mem hy he'
  refine (w.eval_ex he).mpr ⟨x.val,hx,(w.eval_and he').mpr ⟨?_,
    (w.eval_ex he').mpr ⟨y,hy,(w.eval_and he'').mpr ⟨?_,?_⟩⟩⟩⟩
  · rw [w.agree_pure (matrix_inside ..).pure he',w.project_push he x,sat_inside]
    exact t
  · rw [w.mem_iff he'',w.get_zero hy he',w.get_next _ hy he',w.get_zero hx he]
    exact u
  · exact (mv _ _ (w.move_under hy (w.move_shift hx he))).mp v

theorem stable (s : TrueIn (onDomain M h) (cover P))
    (z : Within M h (demandAbove 0 L P)) {c : Clause} (a : c ∈ program L P) :
    w.Stable c := by
  simp only [program,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with g | rfl | rfl | rfl | rfl
  · exact w.common_ok g
  · intro v _
    exact marked w _
  · exact Increment.keeps w (pure (.top 0 L P)) z
      (List.mem_append_right _ (List.mem_singleton_self _))
  · intro v _
    exact marked w _
  · intro v H
    change Fin 2 → D at v
    change Invariant M.mem h (w.fact 14 (w.tag 7 (w.tag 2
      (w.put v (form (inside (n := 1) 0 P))) (w.tag 7 (w.tag 2
        (w.tag 0 w.zero (w.next w.zero)) (v 1)) w.zero)) w.zero))
    rw [w.put_form]
    exact w.q_ax.mpr (grow w s (a := v 0) (b := v 1)
      (w.q_ax.mp (H _ (.tail _ (.head _))))
      (w.q_rename.mp (H _ (.tail _ (.tail _ (.head _))))))

include w in
theorem respects (s : TrueIn (onDomain M h) (cover P))
    (z : Within M h (demandAbove 0 L P)) (A : D) :
    Respects M.mem A (program L P) (Invariant M.mem h) := by
  intro c hc v _ x _ t p
  rw [w.fits_eq t]
  apply stable w s z hc
  intro r hr
  obtain ⟨y,_,f,u⟩ := p r hr
  rwa [← w.fits_eq f]

include w in
theorem internal (s : TrueIn (onDomain M h) (cover P))
    (z : Within M h (demandAbove 0 L P)) {t : Word}
    (u : TrueIn M (Form.success (program L P) t)) :
    Invariant M.mem h (w.put Fin.elim0 t) := by
  obtain ⟨A,R,c⟩ := (true_success _ _ _).mp u
  obtain ⟨x,_,f,p⟩ := Horn.internal_result ((kp_rules _).mpr w.base)
    w.invariant_formula (respects w s z A) c
  rwa [← w.fits_eq f]

def con : F 0 := neg (Form.success archive refute)

theorem pure_con : SetLogic.Pure con := (Form.pure_success ..).dual

include w in
theorem represented (t : Within M h (covered 1)) {u : Word}
    (s : TrueIn M (Form.success archive u)) :
    Invariant M.mem h (w.put Fin.elim0 u) := by
  have a := (hasCover 1 (ext_domain w.ext w.part.trans)).mpr
    (show Models (onDomain M h) (Increment.theory (covered 1)) from by
      intro _ b
      cases b with
      | base g => exact Seven.all_KP w.base w.ext w.part g
      | step => exact (true_domain ..).mpr t)
  exact internal w (a (.base (.limit Seven.table)))
    ((true_domain ..).mp (show TrueIn (onDomain M h) (demandAbove 0 fixedPart Seven.table)
      from a (.layers rfl fixedPart))) s

include w in
theorem excludes (t : Within M h (covered 1)) :
    TrueIn M con := by
  rw [TrueIn,con,sat_neg]
  intro u
  have a := represented w t (u := refute) u
  change Invariant M.mem h (w.fact 15 (w.pair w.zero w.zero)) at a
  exact w.q_seq.mp a w.zero w.zero_mem (w.bad_empty _)

include w in
theorem reflects (t : Within M h (covered 1)) {A : F 0} (p : SetLogic.Pure A)
    (u : TrueIn M (Horn.box archive A)) : Within M h A := by
  have a := represented w t (u := target [A]) u
  change Invariant M.mem h (w.fact 15 (w.pair w.zero
    (w.pair (w.put Fin.elim0 (form A)) w.zero))) at a
  rw [w.put_form] at a
  exact (w.sentence p w.zero_mem).mp (w.force_head (w.q_seq.mp a) w.zero_mem (w.bad_empty _))

end
end Stratification.Finite.Program

/-!
# A strict ordinal separation by a concrete primitive recursive program

The ambient KP calculus has collection. The proof first works with an arbitrary
number of admissibles above one and the same Mahlo set. A single use of
parameter coverage at the ambient level suffices for each new upper set.
-/
namespace Stratification.Finite
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {Γ : Seq n}

theorem build (t : Models M (add KPl 1)) (L : Part) (P : Fragment) (k : Nat) :
    ∃ x, Tower M (fun y => supports M y L) (fun y => Interior M y P) k x := by
  induction k with
  | zero => exact (read_demand 0 L).mp (t (.layers rfl L))
  | succ k ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨y,p,r⟩ := (coverage P).mp (t (.base (.limit P))) x
    exact ⟨y,r,x,p,h⟩

theorem intoCovered (p : SetLogic.Deriv Theory Γ) : SetLogic.Deriv (add KPl 1) Γ := by
  apply p.replace
  intro _ a
  cases a with
  | base h => exact ax_theorem (.base (.base h))
  | top k L P => exact complete fun _ t => (read ..).mpr (build t L P k)

theorem fromOne (p : SetLogic.Deriv (stage 0) Γ) : SetLogic.Deriv Theory Γ := by
  apply p.replace
  intro _ a
  cases a with
  | base h => exact ax_theorem (.base h)
  | levels L => exact ax_theorem (.top 0 L [])

theorem situated :
    o KPM < o Theory ∧ o Theory ≤ o (add KPl 1) ∧
    o (add KPl 1) < o (add KPM 1) ∧ o (add KPM 1) < o external :=
  ⟨lt_of_le first (Increment.relation fun _ => fromOne),
   Increment.relation fun _ => intoCovered, middle_strict 1, at_limit 1⟩

/-- A program for a strict linear order. Zero is the final element. -/
def separating : PR 2 := Increment.order (covered 1)

theorem authorized : L external separating :=
  ⟨(middle_order 1).1, lift_stage (proof_up (middle_order 1).2)⟩

theorem founded : WellFounded (PR.holds separating) :=
  FiniteTarget.reliable _ ⟨authorized.1, in_bundle authorized.2⟩

theorem embeds (q : PR 2) (p : L Theory q) :
    ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
       ∀ i j, PR.holds q i j → PR.holds separating (f i) (f j) :=
  Increment.includes (pureCovered 1) q
    ⟨p.1,(covered_iff 1).mp (intoCovered p.2)⟩

theorem reliable : Reliable Theory := source_reliable separating embeds founded

theorem explicit :
    o Theory ≤ belowZero separating authorized.1 founded ∧
    belowZero separating authorized.1 founded < lineType separating authorized.1 founded ∧
    lineType separating authorized.1 founded ≤ o external :=
  bounds separating authorized (Increment.top _) embeds founded

theorem strict : o Theory < o external :=
  gap separating authorized (Increment.top _) embeds founded

end Stratification.Finite

/-!
# The actual consistency sentence and its strict separation

A model with two nested Mahlo domains suffices. Construction of the object
proof uses only the nested domains. External reliability is used separately
to discharge the hypothesis of the second incompleteness theorem.
-/
namespace Stratification.Finite.Program
open SetLogic IIR.RecursiveMahlo Horn Horn.Rules Horn.Raw
variable {D : Type} {M : Model D} {h : D} {n : Nat}

theorem included : common ⊆ archive := fun _ h => List.mem_append_left _ h

theorem raised (k : KPRules M) (e : Extensional M)
    (hi : IIR.Heights.Nested M 1 h) :
    Interior M h Seven.table ∧ Within M h (covered 1) := by
  obtain ⟨d,z⟩ := capped_inside hi
  have u : Models (onDomain M h) (compact 1) := by
    intro a b
    cases b with
    | base g => exact Seven.all_KP k e d.1 g
    | step => exact (true_domain ..).mpr z
  have v := (cap_valid _ (ext_domain e d.1.trans)).mpr u
  have p : Models (onDomain M h) (add KPl 1) := by
    letI := (d.kp k e).nonempty
    intro a b
    exact SetLogic.sound v (mono weaker (ax_theorem b))
  exact ⟨d.1,(true_domain ..).mp (((hasCover 1 (ext_domain e d.1.trans)).mp p) .step)⟩

theorem objectProof : Provable (stage 1) con := by
  apply (same_stage ..).mpr
  apply complete_extensional (.base .extAx) (Increment.pure (IIR.FiniteTarget.pure 1)) pure_con
  intro D M e t
  obtain ⟨d,q⟩ := (IIR.FiniteTarget.meaning ..).mp (t .step)
  obtain ⟨h,p⟩ := raised (Increment.base_kp t) e q
  exact excludes ⟨Increment.base_kp t,e,h⟩ p

theorem inE : Provable external con := lift_stage objectProof

theorem realization {Γ : Seq n} (d : SetLogic.Deriv Theory Γ) :
    Provable KP (Form.success archive (target Γ)) :=
  SetLogic.complete fun _ t => Horn.realize ((kp_rules _).mp t) ((certificate Γ).mpr d)

theorem second (c : Consistent Theory) : ¬ Provable Theory con := by
  intro p
  have kp : ∀ {D : Type} {M : Model D}, Models M Theory → KPRules M :=
    fun m => (kp_rules _).mp fun _ g => m (.base g)
  have d : Provable Theory (Diag.sentence archive) :=
    SetLogic.complete fun _ t => (Diag.con_iff (kp t) included).mp (SetLogic.sound t p)
  have no : Provable Theory (neg (Diag.sentence archive)) := by
    apply SetLogic.complete
    intro M t
    rw [TrueIn,sat_neg]
    exact fun a => (Diag.fixed_point (kp t) archive).mp a
      (Horn.realize (kp t) ((certificate _).mpr d))
  exact c (.cut _ d no)

end Stratification.Finite.Program

/-!
# Exact scope of the marked / pure comparison

All pure sequents, even those proved by cuts on marked formulas, have the
same external derivability. The object consistency sentence uses the finite
pure proof presentation. Its correctness for the empty sequent is an external
theorem for arbitrary standard proofs.
-/
namespace Stratification.MarkedTheory
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
open Finite.Program
variable {n : Nat} {Γ : Seq n}

theorem checkPure (h : ∀ a ∈ Γ, Pure a) :
    Horn.Generated archive (Horn.Raw.target Γ) ↔ Deriv Base Γ :=
  (certificate Γ).trans (sequents h).symm

theorem refutations : Horn.Generated archive Horn.Raw.refute ↔ Deriv Base (n := 0) [] :=
  checkPure (Γ := []) (by simp)

theorem realization (h : ∀ a ∈ Γ, Pure a) (p : Deriv Base Γ) :
    Provable KP (Horn.Form.success archive (Horn.Raw.target Γ)) :=
  Finite.Program.realization ((sequents h).mp p)

theorem wfExact (q : PR 2) :
    Provable Base (PR.WF q) ↔ Provable Finite.Theory (PR.WF q) :=
  pureAgreement (PR.pure_wf q)

theorem pto : o Base = o Finite.Theory := Slice.by_proofs wfExact

theorem reliable : Reliable Base :=
  fun q p => Finite.reliable q ⟨p.1,(wfExact q).mp p.2⟩

end Stratification.MarkedTheory
