module

public import IIR.Consistency.Markers
public import IIR.Marked.NamedBounds

@[expose] public section

set_option autoImplicit false

/-!
# Reusing the chart on a primitive recursive certificate tree

The input is the existing checker for full internal proof trees. Child
codes are strictly smaller than the code of the current proof node. Thus
the node code itself can now play the role of the bitmap row number.
-/
namespace Stratification.Reserve
open SetLogic SetLogic.Seven.Graph SetLogic.Formula SetLogic.PR SetLogic.PR.Algebra SetLogic.Test
open SetLogic.Cert SetLogic.Horn SetLogic.Truth SetLogic.Seven.Recode Stratification.Finite.Program
variable {D : Type} {M : Model D} {w h S d : D} {i j k t : Digits M w}

noncomputable section
variable (f : Frame M w) (r : World M h)

def Scheduled (S : D) (t i : Digits M w) :=
  f.ops.less i t → Pass f.arithmetic (ofHorn archive) i →
    Ready f r S i (f.arithmetic.app History.left i)

theorem describe (S : D) (t : Digits M w) :
    Express M .unbounded (Scope.one Subtype.val) (Scheduled f r S t) := by
  unfold Scheduled
  apply Express.imp
  · exact Express.mem (Scope.only _) (Scope.const _ _)
  apply Express.imp
  · exact (pass_def f _ (Named.of_var f.ext (Scope.only _))).pure
  · have p : Named (Scope.one Subtype.val) (fun x => f.arithmetic.app History.left x) :=
      f.name₁ History.left (Named.of_var (s := Scope.one Subtype.val)
        (p := id) f.ext (Scope.only _))
    exact Named.use p (P := fun i z => Ready f r S i z) (define f r S)

theorem advanceNode (g : Base M S) (m : M.mem d h) (u : row M.mem S d t.val)
    (i : Digits M w) (ih : ∀ j, f.ops.less j i → Scheduled f r S t j) :
    Scheduled f r S t i := by
  intro it p
  obtain ⟨l,v,c,rfl,b⟩ := (Cert.view f.tools _ _).mp p
  let z := (ofHorn archive).get l
  change Ready f r S _ (f.arithmetic.app History.left
    (f.arithmetic.pair (z.out.eval (Cert.ops f.arithmetic Frame.smaller) v) _))
  rw [History.left_pair f.tools,same_term]
  have prev (a : Tm z.arity) (y : a ∈ z.args) :
      Seen r S (node (Cert.ops f.arithmetic Frame.smaller) l.val z v c)
        (f.expand (a.eval f.ops v)) := by
    obtain ⟨j,rfl⟩ := List.get_of_mem y
    have u' := (Cert.bounds f.tools l.val z v c).2.2 j
    have old := ih _ u' (f.nat.hereditary _ t.property it u') (b j)
    refine ⟨_,u',?_⟩
    change Ready f r S _ (f.arithmetic.app History.left
      (f.arithmetic.pair ((z.args.get j).eval (Cert.ops f.arithmetic Frame.smaller) v) (c j))) at old
    rwa [History.left_pair f.tools,same_term] at old
  have step (z : Rule) (a : z ∈ ofHorn archive)
      (v : Fin z.arity → Digits M w) (i : Digits M w) (li : f.ops.less i t)
      (q : ∀ b ∈ z.args, Seen r S i (f.expand (b.eval f.ops v))) :
      Ready f r S i (z.out.eval f.ops v) := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp a
    change Fin c.arity → Digits M w at v
    change Paid M h S (r.num 16) i.val (f.expand ((ofPat c.out).eval f.ops v))
    rw [Uniform.expanded f r]
    apply clause f r g m u li hc
    intro p hp
    rw [← Uniform.expanded f r v p]
    exact q _ (List.mem_map_of_mem hp)
  exact step z (List.get_mem ..) v _ it prev

include r in
theorem bounded (g : Base M S) (m : M.mem d h) (u : row M.mem S d t.val)
    (p : Pass f.arithmetic (ofHorn archive) (f.arithmetic.pair i j))
    (l : M.mem (f.arithmetic.pair i j).val t.val) :
    Invariant M.mem h (f.expand i) := by
  have v := (describe f r S t).on_digits f.kp (advanceNode f r g m u) _ l p
  rw [History.left_pair f.tools] at v
  exact v.1

end
end Stratification.Reserve

/-!
# Consistency at the very first internal-height theory

A verifier node code provides the bound after an arbitrary, possibly
nonstandard proof has arrived. The consistency theorem uses the original
finite pure program, both in the set and the numerical presentation.
-/
namespace Stratification.Reserve
open SetLogic SetLogic.PR SetLogic.Truth SetLogic.Horn SetLogic.Horn.Raw SetLogic.Seven.Recode
open Stratification.Finite.Program
variable {D : Type} {M : Model D} {w : D} {u : Horn.Word}

theorem receive (f : Frame M w) (s : TrueIn M (Charts.statement 0))
    (c : TrueIn M (Form.success archive u)) :
    ∃ h, ∃ r : World M h, Invariant M.mem h (r.put Fin.elim0 u) := by
  let i := Cert.position f.ops u
  have p : Cert.Has f.arithmetic (Test.ofHorn archive) i := by
    rw [Cert.iff_proved,show i = Cert.position f.ops u from rfl,
      Cert.env_pos,standard_proved f.kp]
    exact c
  obtain ⟨j,proof⟩ := p
  let k := f.arithmetic.pair i j
  obtain ⟨h,H,_,y,a,d,m,S,_,g,v⟩ :=
    Charts.uniform (IIR.FiniteTarget.matrix 0) f s (f.succ k)
  let r : World M h := ⟨f.kp,f.ext,H⟩
  refine ⟨h,r,?_⟩
  have b := bounded f r g (H.trans a m) v proof (f.follows k).1
  unfold i Cert.position at b
  rw [Uniform.expanded f r,show (fun j : Fin 0 => f.expand (Fin.elim0 j)) = Fin.elim0 from
    funext fun j => Fin.elim0 j] at b
  exact b

theorem sentence (f : Frame M w) (s : TrueIn M (Charts.statement 0)) {C : F 0}
    (p : Pure C) (c : TrueIn M (Horn.box archive C)) :
    ∃ h, Interior M h Seven.table ∧ Within M h C := by
  obtain ⟨h,r,v⟩ := receive f s (u := target [C]) c
  change Invariant M.mem h (r.fact 15 (r.pair r.zero
    (r.pair (r.put Fin.elim0 (form C)) r.zero))) at v
  rw [r.put_form] at v
  exact ⟨h,r.part,(r.sentence p r.zero_mem).mp
    (r.force_head (r.q_seq.mp v) r.zero_mem (r.bad_empty _))⟩

theorem excludes (f : Frame M w) (s : TrueIn M (Charts.statement 0)) :
    TrueIn M con := by
  rw [con,TrueIn,sat_neg]
  intro p
  obtain ⟨h,r,v⟩ := receive f s (u := refute) p
  change Invariant M.mem h (r.fact 15 (r.pair r.zero r.zero)) at v
  exact r.q_seq.mp v r.zero r.zero_mem (r.bad_empty _)

theorem object : Provable (Charts.middle 0) con := by
  apply complete_extensional (.base .extAx) (Increment.pure (Charts.pureStatement 0)) pure_con
  intro D M e t
  have k := Increment.base_kp t
  obtain ⟨w,g⟩ := Origin.has_natural k e
  exact excludes ⟨k,e,g⟩ (t .step)

theorem equivalent {B : AxSet} {A C : F 0}
    (eq : ∀ {U : Type} {N : Model U}, Models N B → (TrueIn N A ↔ TrueIn N C)) :
    Provable B A ↔ Provable B C := by
  constructor
  · exact fun p => SetLogic.complete fun _ t => (eq t).mp (SetLogic.sound t p)
  · exact fun p => SetLogic.complete fun _ t => (eq t).mpr (SetLogic.sound t p)

theorem presentations (P : Horn.Program) {B : AxSet}
    (k : ∀ {U : Type} {N : Model U}, Models N B → KPRules N) :
    Provable B (Cert.consistency P) ↔ Provable B (neg (Form.success P refute)) :=
  equivalent (fun t => Cert.in_KP P (k t))

theorem numeric : Provable (Charts.middle 0) (Cert.consistency archive) :=
  (presentations archive (B := Charts.middle 0) (fun t => Increment.base_kp t)).mpr object

theorem comparison :
    (Provable (Charts.middle 0) con ∧ ¬ Provable MarkedTheory.Base con) ∧
    (Provable (Charts.middle 0) (Cert.consistency archive) ∧
      ¬ Provable MarkedTheory.Base (Cert.consistency archive)) := by
  refine ⟨⟨object,MarkedTheory.strictByCon.2⟩,numeric,fun p => ?_⟩
  exact MarkedTheory.strictByCon.2
    ((presentations archive (B := MarkedTheory.Base)
      (fun t => (kp_rules _).mp (MarkedTheory.ambient t))).mp p)

theorem standard :
    (∃ s, PR.holds (Cert.witness archive refute) s s) ↔
      Deriv MarkedTheory.Base (n := 0) [] :=
  (Cert.standard_witness archive refute).trans MarkedTheory.refutations

end Stratification.Reserve

/-!
# The single additional bound is already sufficient when it is kept

The two tests in Switch are transported without changing the domain.
For the only nontrivial test, restricting z from d to w changes nothing in
the body: the original bounded formula contains no distinguished name.
-/
namespace Stratification.MarkedTheory.Name.Rebind
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {d : D}

theorem reduce {A : F (n+3)}
    (g : ∀ (ρ : Fin n → D) (x y w : D), M.mem w d →
      Sat M (cons y (cons x (cons d ρ))) A → Sat M (cons y (cons x (cons w ρ))) A)
    (c : Call M d (packet A)) : Changed M d (packet A) := by
  intro ρ m p
  obtain ⟨w,i,a,f⟩ := c ρ m p
  refine ⟨w,i,a,fun x j => ?_⟩
  obtain ⟨v,b,q⟩ := f x j
  obtain ⟨k,y,l,r⟩ := (readPacket ..).mp q
  exact ⟨v,b,(readPacket ..).mpr ⟨k,y,l,g ρ x y w i r⟩⟩

theorem lowerOne {A : F (n+3)} (u : Transitive M d)
    (c : Call M d (packet (last A))) : Changed M d (packet (last A)) := by
  refine reduce ?_ c
  intro ρ x y w i p
  exact (lastRead ..).mpr (fun z j => (lastRead ..).mp p z (u i j))

theorem keepTable {P : F 1} (f : Tests P) :
    ∃ Q, Table true Q ∧ ∀ {D : Type} (M : Model D), Models M (Theory true) →
      ∀ d, Sat M (one d) Q → Sat M (one d) P := by
  induction f with
  | basis => exact ⟨_,.basis,fun _ _ _ h => h⟩
  | original a _ ih =>
    obtain ⟨Q,v,h⟩ := ih
    refine ⟨_,.step (.withData _ (fromMatrix a)) v,?_⟩
    intro D M t d s
    refine ⟨(readRule _).mpr (reduce ?_ ((readAsk _).mp s.1)),h M t d s.2⟩
    intro ρ x y w _ p
    simp only [weaken,sat_ren,cons_up] at p ⊢
    exact p
  | extra a _ ih =>
    obtain ⟨Q,v,h⟩ := ih
    refine ⟨_,.step (.free rfl (matrixLast a)) v,?_⟩
    intro D M t d s
    have u := (valid t d (v.mark s.2)).1
    exact ⟨(readRule _).mpr (lowerOne u ((readAsk _).mp s.1)),h M t d s.2⟩

theorem letsRebind (t : Models M (Theory true)) : Models M System := by
  intro C h
  cases h with
  | base a => exact Name.agreement.mpr (lower t) a
  | next f =>
    obtain ⟨Q,r,k⟩ := keepTable f
    obtain ⟨d,p,_⟩ := t (.plus 0 r)
    exact ⟨d,k M t d p⟩

theorem transfer {C : F 0} (p : Provable System C) : Provable (Theory true) C := by
  apply complete
  intro M t
  exact sound (letsRebind t) p

theorem location :
    o KPM < o (Theory false) ∧ o (Theory false) < IIR.ordinal ∧
      IIR.ordinal < o T ∧ o T ≤ o System ∧ o System ≤ o (Theory true) :=
  ⟨interval.1,interval.2,IIR.strictUpper.2,lowerBound,Increment.relation (fun _ => transfer)⟩

end Stratification.MarkedTheory.Name.Rebind
