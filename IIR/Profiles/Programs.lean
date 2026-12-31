module

public import IIR.Profiles.Induction

@[expose] public section

set_option autoImplicit false

/-! Arithmetic decoding in h and semantic testing in the host. -/
namespace MahloDomains.Checks
open SetLogic SetLogic.PR SetLogic.Test SetLogic.Formula SetLogic.Truth SetLogic.Horn
open SetLogic.Uniform SetLogic.Seven SetLogic.Seven.Graph MahloDomains.Fresh
noncomputable section
variable {D X : Type} {M : Model D} {h : D} {w : Digits M h} {s : Scope D X}
variable {n : Nat} (f : Frame (onDomain M h) w) (r : Desk M h)

include r in
theorem real_zero : Graph.empty M.mem (see f.zero) :=
  fun x hx => f.emp ⟨x,r.part.trans f.zero.val.property hx⟩ hx

theorem expanded (v : Fin n → Num M w) (u : Pat n) :
    (f.expand ((ofPat u).eval f.ops v)).val =
      r.world.put (fun i => (f.expand (v i)).val) u := by
  induction u with
  | nil => exact congrArg Subtype.val f.expand_zero |>.trans (r.world.zero_iff.mp (real_zero f r))
  | var i => rfl
  | join a b ha hb =>
    rw [ofPat,Tm.eval,f.expand_join]
    have e := (ordered_domain r.part.trans _ _ _).mp (f.paired
      (f.expand ((ofPat a).eval f.ops v)) (f.expand ((ofPat b).eval f.ops v)))
    rw [r.world.pair_iff.mp e,ha,hb]
    rfl

theorem expand_at (tr : Transitive M h) {u : X → Num M w} {v : X → Digits M h}
    (a : s.available (fun x => see (u x))) (b : s.available (fun x => (v x).val)) :
    Express M .unbounded s (fun x => f.expand (u x) = v x) := by
  apply Express.pure
  apply old tr
  exact f.expand_bounded (u:=u) (v:=v) a b

def StableAt (i : Num M w) := Invariant M.mem h (f.expand i).val

theorem stable_def (tr : Transitive M h) (em : Extensional M) :
    Express M .unbounded (Scope.one see) (StableAt f) := by
  have e : Express M .unbounded (Scope.one see) (fun i : Num M w =>
      ∃ x : Digits M h, f.expand i = x ∧ Invariant M.mem h x.val) := by
    apply Express.bex
    apply Express.and
    · exact expand_at f tr (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
    · apply Express.apply dInvariant em (args (fun _ => h) (fun t : Num M w × Digits M h => t.2.val))
      intro j
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl
      · exact Scope.const _ _
      · exact Scope.extend_last _ _
  exact e.transport fun x => by simp [StableAt]

include r in
theorem checked_rules {C : F 0} (pureC : SetLogic.Pure C) (extra : Within M h C) :
    Test.Closed f.ops (Increment.book C) (StableAt f) := by
  unfold Increment.book
  rw [closed_ofHorn]
  intro c p v z
  unfold StableAt at *
  rw [expanded f r v c.out]
  apply r.keeps pureC extra p
  intro x a
  rw [← expanded f r]
  exact z x a

theorem read_complete (v : Fin n → D) (x : Pat n) :
    r.world.put v (completeCode x) = r.world.fact 15
      (r.world.pair r.world.zero (r.world.pair
        (r.world.tag 6 (r.world.tag 3 (r.world.put v x) (r.world.code Action.L)) r.world.zero)
        r.world.zero)) := by
  simp only [completeCode,Raw.derive,Raw.one,Raw.fact,Raw.every,Raw.either,
    Raw.tag,Raw.z,World.put,World.put_lit,World.put_form]
  rfl

theorem read_end (u : Num M w) :
    (f.expand (finish f.ops u)).val = r.world.fact 15
      (r.world.pair r.world.zero (r.world.pair
        (r.world.tag 6 (r.world.tag 3 (f.expand u).val (r.world.code Action.L)) r.world.zero)
        r.world.zero)) := by
  rw [finish,expanded f r,read_complete r]
  rfl

theorem pay_claim {C : F 0} (ni : Arithmetic M w.val)
    (pureC : SetLogic.Pure C) (extra : Within M h C) {u t : Num M w}
    (p : (hit (Increment.book C)).eval f.ops (args t (finish f.ops u))) :
    Eval M.mem h
      (r.world.tag 6 (r.world.tag 3 (f.expand u).val (r.world.code Action.L)) r.world.zero)
      r.world.zero := by
  have a := accepts f r.part.trans ni (stable_def f r.part.trans r.ext)
    (checked_rules f r pureC extra) p
  rw [StableAt, read_end f r] at a
  exact r.world.force_head (r.world.q_seq.mp a) r.world.zero_mem (r.world.bad_empty _)

end
end MahloDomains.Checks

/-!
# The negative test for the old program

The numerals and expansion function come from the child. The denial
quantifies over its entire domain, and its defining formula is evaluated
in the parent. This is why the row induction in the preceding file
allows arbitrary host parameters.
-/

namespace MahloDomains.Checks
open SetLogic SetLogic.PR SetLogic.Test SetLogic.Formula SetLogic.Truth SetLogic.Horn
open SetLogic.PR.Arith SetLogic.Uniform SetLogic.Seven.Graph MahloDomains.Fresh
noncomputable section
variable {D X : Type} {M : Model D} {h : D} {w : Digits M h}
variable {n : Nat} (f : Frame (onDomain M h) w) (r : Desk M h)
def Denied (k a : Num M w) :=
  ∀ d, M.mem d h → ¬ Eval M.mem h (f.expand a).val (r.world.pair (see k) d)

def Guard (u : Num M w) :=
  ∀ k a, f.ops.join k a = u → Denied f r k a

variable {s : Scope D X}

include r in
theorem observe_def {z x v : X → D} (a : s.available z) (b : s.available x)
    (d : s.available v) : Express M .unbounded s (fun i => Eval M.mem h (z i) (r.world.pair (x i) (v i))) := by
  letI : Nonempty D := ⟨r.world.zero⟩
  have p : Express M .unbounded s (fun i => ∃ y,
      Seven.Graph.ordered M.mem y (x i) (v i) ∧ Eval M.mem h (z i) y) := by
    apply Express.ex
    apply Express.and
    · exact Express.ord r.ext (s.extend_last _) (Scope.extend_prev _ b) (Scope.extend_prev _ d)
    · apply Express.apply dEval r.ext (cons (fun _ => h) (args (fun y => z y.1) Prod.snd))
      intro i
      change Fin 3 at i
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl|rfl|rfl
      · exact Scope.const _ _
      · exact Scope.extend_prev _ a
      · exact Scope.extend_last _ _
  exact p.transport fun i => by simp [r.world.pair_iff]

theorem denied_def {k a : X → Num M w}
    (p : s.available (fun i => see (k i))) (q : s.available (fun i => see (a i))) :
    Express M .unbounded s (fun i => Denied f r (k i) (a i)) := by
  have g : Express M .unbounded s (fun i => ∃ y : Digits M h, f.expand (a i) = y ∧
      ∀ d : Digits M h, ¬Eval M.mem h y.val (r.world.pair (see (k i)) d.val)) := by
    apply Express.bex
    apply Express.and
    · exact expand_at f r.part.trans (Scope.extend_prev _ q) (Scope.extend_last _ _)
    apply Express.ball
    apply Express.not
    exact observe_def r (Scope.extend_prev _ (Scope.extend_last _ _))
      (Scope.extend_prev _ (Scope.extend_prev _ p)) (Scope.extend_last _ _)
  refine g.transport ?_
  intro i
  constructor
  · rintro ⟨y,rfl,b⟩ d hd
    exact b ⟨d,hd⟩
  · exact fun b => ⟨_,rfl,fun d => b _ d.property⟩

theorem guard_def :
    Express M .unbounded (Scope.one see) (Guard f r) := by
  unfold Guard
  apply bounded r.part.trans
  apply bounded r.part.trans
  apply Express.imp
  · apply Express.pure
    apply old r.part.trans
    apply Named.equal
    · apply f.name₂ Algebra.join
      · apply Named.of_var f.ext; exact .inr ⟨_,.inl rfl,fun _ => rfl⟩
      · apply Named.of_var f.ext; exact .inl rfl
    · apply Named.of_var f.ext
      exact .inr ⟨_,.inr ⟨see,Scope.only _,fun _ => rfl⟩,fun _ => rfl⟩
  · exact denied_def f r (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)

theorem push_scope {A : F (n+1)} (p : Pure A) {x d : D} (hx : M.mem x h) (hd : M.mem d h) :
    Eval M.mem h (r.world.code A) (r.world.pair x d) ↔
    Scoped M h (cons x (Subtype.val ∘ r.world.projectEnv d)) A := by
  rw [r.world.agree_pure p (r.world.pair_mem hx hd),sat_domain,
    r.world.project_push (n := n) hd (⟨x,hx⟩ : {z // M.mem z h})]
  have e : Subtype.val ∘ cons (⟨x,hx⟩ : {z // M.mem z h}) (r.world.projectEnv (n := n) d) =
      cons x (Subtype.val ∘ r.world.projectEnv d) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [e]

theorem push_one {A : F 1} (p : Pure A) {x d : D} (hx : M.mem x h) (hd : M.mem d h) :
    Eval M.mem h (r.world.code A) (r.world.pair x d) ↔ Scoped M h (Algebra.single x) A := by
  rw [push_scope r p hx hd,Algebra.single_eq (cons x _)]
  rfl

theorem numeral_link {x y d : D} (hx : M.mem x h) (hy : M.mem y h) (hd : M.mem d h)
    (s : Follows M x y) :
    ¬Eval M.mem h (r.world.code prevForm) (r.world.pair x (r.world.pair y d)) := by
  rw [push_scope r (A := prevForm) mNext.pure.dual hx (r.world.pair_mem hy hd)]
  let ρ := cons x (Subtype.val ∘ r.world.projectEnv (n := 1) (r.world.pair y d))
  have m : Members M h ρ := Members.extend (fun i => (r.world.projectEnv _ i).property) hx
  intro g
  have u := ((mNext (x:=0) (y:=v₁)).dual.absolute r.part.trans m).mp g
  rw [sat_neg, satNext r.ext] at u
  apply u
  have eq : ρ v₁ = y := r.world.get_zero hy hd
  rw [eq]
  exact s

theorem denied_start : Denied f r f.zero (initial f.ops) := by
  have eq : (f.expand (initial f.ops)).val = r.world.code baseForm := by
    rw [initial,expanded f r,r.world.put_form]
  have z : M.mem (see f.zero) h := f.zero.val.property
  intro d hd t
  rw [eq,push_one r (A := baseForm) mEmpty.pure.dual z hd] at t
  have u := ((mEmpty (x := 0)).dual.absolute r.part.trans (ρ := Algebra.single (see f.zero)) (by
    intro i
    have : i = 0 := by omega
    subst i; exact z)).mp t
  rw [sat_neg,satEmpty] at u
  exact u (real_zero f r)

theorem grow_interpret (i a : Num M w) :
    (f.expand (grow f.ops i a)).val =
      r.world.tag 6 (r.world.tag 3 (r.world.code prevForm) (f.expand a).val) r.world.zero := by
  rw [grow, expanded f r]
  simp only [upCode,Raw.every,Raw.either,Raw.tag,Raw.z,World.put,World.put_lit,World.put_form]
  rfl

end
end MahloDomains.Checks

/-!
# Reading the same header in two related models

Arithmetic belongs entirely to the old model. The semantic invariant
and the quantification over partial evaluation diagrams belong to M.
-/
namespace MahloDomains.Checks
open SetLogic SetLogic.PR SetLogic.Test SetLogic.Formula SetLogic.Truth SetLogic.Horn
open SetLogic.PR.Arith SetLogic.Uniform SetLogic.Seven.Graph MahloDomains.Fresh
open IIR.RecursiveMahlo
noncomputable section
variable {D : Type} {M : Model D} {h : D} {w : Digits M h}
variable (f : Frame (onDomain M h) w) (r : Desk M h)

theorem follows (tr : Transitive M h) (i : Num M w) :
    Follows M (see i) (see (f.succ i)) := by
  obtain ⟨a,b,c⟩ := f.follows i
  refine ⟨a,fun z hz => b ⟨z,tr i.val.property hz⟩ hz,?_⟩
  intro z hz
  have v := c ⟨z,tr (f.succ i).val.property hz⟩ hz
  exact v.imp id fun e => congrArg Subtype.val e

theorem denied_step (i a : Num M w) (p : Denied f r i a) :
    Denied f r (f.succ i) (grow f.ops i a) := by
  have u : M.mem (see i) h := i.val.property
  have v : M.mem (see (f.succ i)) h := (f.succ i).val.property
  intro d hd q
  rw [grow_interpret f r,r.world.eval_all (r.world.pair_mem v hd)] at q
  have s := q _ u
  rw [r.world.eval_or (r.world.pair_mem u (r.world.pair_mem v hd))] at s
  exact p _ (r.world.pair_mem v hd) (s.resolve_left (numeral_link r u v hd (follows f r.part.trans i)))

theorem guard_closed : Test.Closed f.ops quoted (Guard f r) := by
  rw [quote_closed]
  constructor
  · intro k a e
    obtain ⟨rfl,rfl⟩ := f.pair_law.inject e
    exact denied_start f r
  · intro i q p k a e
    have s := f.pair_law.inject e
    rw [s.1,s.2]
    exact denied_step f r i q (p i q rfl)

include r in
theorem pay {C : F 0} (ni : Arithmetic M w.val)
    (pureC : SetLogic.Pure C) (extra : Within M h C)
    {k t : Num M w} (v : Line.header (Increment.approval C) f.ops k t) :
    Scoped M h (Algebra.single (see k)) Action.L := by
  obtain ⟨a,_,q,p⟩ := (Increment.read_approval C f.ops k t).mp v
  have z := accepts f r.part.trans ni (guard_def f r) (guard_closed f r) q k a rfl
  have y := pay_claim f r ni pureC extra p
  have hk : M.mem (see k) h := k.val.property
  have u := (r.world.eval_all r.world.zero_mem).mp y _ hk
  rw [r.world.eval_or (r.world.pair_mem hk r.world.zero_mem)] at u
  exact (push_one r Action.pure_L hk r.world.zero_mem).mp (u.resolve_left (z _ r.world.zero_mem))

include f r in
theorem uniform {q : PR 2} (C : F 0) (eq : q = Increment.order C)
    (ni : Arithmetic M w.val) (old : supports M h Fstar)
    (c : SetLogic.Pure C) (extra : Within M h C) : TrueIn M (PR.WF q) :=
  Mixed.uniform C eq r.ext r.si old f fun _ _ p => pay f r ni c extra p

end
end MahloDomains.Checks
