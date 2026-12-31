module

public import IIR.Verification.Unpairing

@[expose] public section

set_option autoImplicit false

/-! Apply the truth invariant of a transitive model to a numerical proof table. Its
heights, formulas and arguments may be nonstandard. -/
namespace SetLogic.Uniform
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open Test PR PR.Arith Horn
variable {N : Type} {h w : D}
noncomputable section
open Truth
variable (f : Frame M w) (r : World M h)

include r in
theorem expanded (v : Fin n → Digits M w) (u : Pat n) :
    f.expand ((ofPat u).eval f.ops v) = r.put (fun i => f.expand (v i)) u := by
  induction u with
  | nil => exact f.expand_zero.trans (r.zero_iff.mp f.emp)
  | var i => rfl
  | join a b ha hb =>
    rw [ofPat,Tm.eval,f.expand_join,ha,hb]
    rfl

def StableAt (h : D) (i : Digits M w) := Invariant M.mem h (f.expand i)

theorem stable_def (h : D) :
    Express M .unbounded (Scope.one Subtype.val) (StableAt f h) := by
  letI : Nonempty D := f.kp.nonempty
  have e : Express M .unbounded (Scope.one Subtype.val) (fun i : Digits M w =>
      ∃ x, f.expand i = x ∧ Invariant M.mem h x) := by
    apply Express.ex
    apply Express.and
    · exact f.expand_def (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
    · apply Express.apply dInvariant f.ext (args (fun _ => h) Prod.snd)
      intro j
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl
      · exact Scope.const _ _
      · exact Scope.extend_last _ _
  exact e.transport fun x => by simp [StableAt]

include r in
theorem stable_closed {b : Basis} (extra : Within M h b.extra) :
    Test.Closed f.ops (entry b) (StableAt f h) := by
  unfold entry
  rw [closed_ofHorn]
  intro c p v z
  unfold StableAt at *
  rw [expanded f r v c.out]
  apply r.small_ok extra p
  intro x a
  rw [← expanded f r]
  exact z x a

theorem read_complete (v : Fin n → D) (x : Pat n) :
    r.put v (completeCode x) = r.fact 15 (r.pair r.zero
      (r.pair (r.tag 6 (r.tag 3 (r.put v x) (r.code Action.L)) r.zero) r.zero)) := by
  simp only [completeCode,Raw.derive,Raw.one,Raw.fact,Raw.every,Raw.either,
    Raw.tag,Raw.z,World.put,World.put_lit,World.put_form]
  rfl

theorem read_end (u : Digits M w) :
    f.expand (finish f.ops u) = r.fact 15 (r.pair r.zero
      (r.pair (r.tag 6 (r.tag 3 (f.expand u) (r.code Action.L)) r.zero) r.zero)) := by
  rw [finish,expanded f r,read_complete]
  rfl

theorem verified_claim {b : Basis} (extra : Within M h b.extra) {u t : Digits M w}
    (p : (hit (entry b)).eval f.ops (args t (finish f.ops u))) :
    Eval M.mem h (r.tag 6 (r.tag 3 (f.expand u) (r.code Action.L)) r.zero) r.zero := by
  have a := f.read_hit (stable_def f h) (stable_closed f r extra) p
  rw [StableAt, read_end f r] at a
  exact r.force_head (r.q_seq.mp a) r.zero_mem (r.bad_empty _)

end
end SetLogic.Uniform

/-! Give a definable row predicate for the rules generating internal numbers. A
successor row needs just one instantiation of the universal statement at the
predecessor of the current number. -/
namespace SetLogic.Uniform
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open Test PR PR.Arith Horn
variable {N : Type} {h w : D}
noncomputable section
open Truth
variable (f : Frame M w) (r : World M h)

def Denied (k a : Digits M w) :=
  ∀ d, M.mem d h → ¬ Eval M.mem h (f.expand a) (r.pair k.val d)

def Guard (u : Digits M w) :=
  ∀ k a, f.ops.join k a = u → Denied f r k a

variable {s : Scope D X}

include r in
theorem observe_def {z x v : X → D} (a : s.available z) (b : s.available x)
    (d : s.available v) : Express M .unbounded s (fun i => Eval M.mem h (z i) (r.pair (x i) (v i))) := by
  letI : Nonempty D := r.base.nonempty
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
  exact p.transport fun i => by simp [r.pair_iff]

theorem denied_def {k a : X → Digits M w}
    (p : s.available (fun i => (k i).val)) (q : s.available (fun i => (a i).val)) :
    Express M .unbounded s (fun i => Denied f r (k i) (a i)) := by
  letI : Nonempty D := r.base.nonempty
  have g : Express M .unbounded s (fun i => ∃ y, f.expand (a i) = y ∧
      ∀ d : Digits M h, ¬Eval M.mem h y (r.pair (k i).val d.val)) := by
    apply Express.ex
    apply Express.and
    · exact f.expand_def (Scope.extend_prev _ q) (Scope.extend_last _ _)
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
    Express M .unbounded (Scope.one Subtype.val) (Guard f r) := by
  unfold Guard
  apply Express.ball
  apply Express.ball
  apply Express.imp
  · apply Express.pure
    apply Named.equal
    · apply f.name₂ Algebra.join
      · apply Named.of_var f.ext; exact (Scope.extend_prev _ (Scope.extend_last _ _))
      · exact Named.of_var f.ext (Scope.extend_last _ _)
    · apply Named.of_var f.ext; exact (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _)))
  · exact denied_def f r (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)

end
end SetLogic.Uniform

/-! For any internal program number k, a successful proof head gives satisfaction of
L(k) in h without unfolding k recursively into an external formula. -/
namespace SetLogic.Uniform
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open Test PR PR.Arith Horn
variable {N : Type} {h w : D}
noncomputable section
open Truth
variable (f : Frame M w) (r : World M h)

theorem push_scope {A : F (n+1)} (p : Pure A) {x d : D} (hx : M.mem x h) (hd : M.mem d h) :
    Eval M.mem h (r.code A) (r.pair x d) ↔
    Scoped M h (cons x (Subtype.val ∘ r.projectEnv d)) A := by
  rw [r.agree_pure p (r.pair_mem hx hd),sat_domain,
    r.project_push (n := n) hd (⟨x,hx⟩ : {z // M.mem z h})]
  have e : Subtype.val ∘ cons (⟨x,hx⟩ : {z // M.mem z h}) (r.projectEnv (n := n) d) =
      cons x (Subtype.val ∘ r.projectEnv d) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [e]

theorem push_one {A : F 1} (p : Pure A) {x d : D} (hx : M.mem x h) (hd : M.mem d h) :
    Eval M.mem h (r.code A) (r.pair x d) ↔ Scoped M h (Algebra.single x) A := by
  rw [push_scope r p hx hd,Algebra.single_eq (cons x _)]
  rfl

theorem denied_start (wIn : M.mem w h) :
    Denied f r f.zero (initial f.ops) := by
  have eq : f.expand (initial f.ops) = r.code baseForm := by
    rw [initial,expanded f r,r.put_form]
  have z := r.part.trans wIn f.zero.property
  intro d hd t
  rw [eq,push_one r (A := baseForm) mEmpty.pure.dual z hd] at t
  have u := ((mEmpty (x := 0)).dual.absolute r.part.trans (ρ := Algebra.single f.zero.val) (by
    intro i
    have : i = 0 := by omega
    subst i; exact z)).mp t
  rw [sat_neg,satEmpty] at u
  exact u f.emp

theorem numeral_link {x y d : D} (hx : M.mem x h) (hy : M.mem y h) (hd : M.mem d h)
    (s : Follows M x y) :
    ¬Eval M.mem h (r.code prevForm) (r.pair x (r.pair y d)) := by
  rw [push_scope r (A := prevForm) mNext.pure.dual hx (r.pair_mem hy hd)]
  let ρ := cons x (Subtype.val ∘ r.projectEnv (n := 1) (r.pair y d))
  have m : Members M h ρ := Members.extend (fun i => (r.projectEnv _ i).property) hx
  intro g
  have u := ((mNext (x:=0) (y:=v₁)).dual.absolute r.part.trans m).mp g
  rw [sat_neg, satNext r.ext] at u
  apply u
  have eq : ρ v₁ = y := r.get_zero hy hd
  rw [eq]
  exact s

theorem grow_interpret (i a : Digits M w) :
    f.expand (grow f.ops i a) = r.tag 6 (r.tag 3 (r.code prevForm) (f.expand a)) r.zero := by
  rw [grow, expanded f r]
  simp only [upCode,Raw.every,Raw.either,Raw.tag,Raw.z,World.put,World.put_lit,World.put_form]
  rfl

theorem denied_step (wIn : M.mem w h) (i a : Digits M w) (p : Denied f r i a) :
    Denied f r (f.succ i) (grow f.ops i a) := by
  have u := r.part.trans wIn i.property
  have v := r.part.trans wIn (f.succ i).property
  intro d hd q
  rw [grow_interpret f r,r.eval_all (r.pair_mem v hd)] at q
  have s := q _ u
  rw [r.eval_or (r.pair_mem u (r.pair_mem v hd))] at s
  exact p _ (r.pair_mem v hd) (s.resolve_left (numeral_link r u v hd (f.follows i)))

theorem guard_closed (wIn : M.mem w h) : Test.Closed f.ops quoted (Guard f r) := by
  rw [quote_closed]
  constructor
  · intro k a e
    obtain ⟨rfl,rfl⟩ := f.pair_law.inject e
    exact denied_start f r wIn
  · intro i q p k a e
    have s := f.pair_law.inject e
    rw [s.1,s.2]
    exact denied_step f r wIn i q (p i q rfl)

include r in
theorem permit_claim {b : Basis} (extra : Within M h b.extra)
    (wIn : M.mem w h) {k t : Digits M w} (v : Line.header (permit b) f.ops k t) :
    Scoped M h (Algebra.single k.val) Action.L := by
  obtain ⟨a,_,q,p⟩ := (read_permit b f.ops k t).mp v
  have z := f.read_hit (guard_def f r) (guard_closed f r wIn) q k a rfl
  have y := verified_claim f r extra p
  have hk := r.part.trans wIn k.property
  have u := (r.eval_all r.zero_mem).mp y _ hk
  rw [r.eval_or (r.pair_mem hk r.zero_mem)] at u
  exact (push_one r Action.pure_L hk r.zero_mem).mp (u.resolve_left (z _ r.zero_mem))

end
end SetLogic.Uniform

/-! Group representatives by numerical program and input coordinate. Membership of all
valid representatives of a group in the given progressive set is a bounded condition
available for separation. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

open Test Line
variable (H : Test.B 2) (E : Test.B 4)

theorem g_def {k i b u : X → Digits M w}
    (p : s.available (fun x => (k x).val)) (q : s.available (fun x => (i x).val))
    (r : s.available (fun x => (b x).val)) (a : s.available (fun x => (u x).val)) :
    Express M .bounded s (fun x => g H E f.ops (k x) (i x) (b x) (u x)) := by
  refine (f.test_def (Line.Good H E) (v := fun x => args4 (k x) (i x) (b x) (u x)) ?_).transport
    (fun _ => Line.eval_Good H E f.ops _ _ _ _)
  intro j
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact p
  · exact q
  · exact r
  · exact a

def Filled (A : D) (k i : Digits M w) :=
  ∀ u b, g H E f.ops k i b u → M.mem u.val A

theorem filled_def {k i : X → Digits M w}
    (p : s.available (fun x => (k x).val)) (q : s.available (fun x => (i x).val)) :
    Express M .bounded s (fun x => f.Filled H E A (k x) (i x)) := by
  unfold Filled
  apply Express.ball
  apply Express.ball
  apply Express.imp
  · apply f.g_def
    · exact Scope.extend_prev _ (Scope.extend_prev _ p)
    · exact Scope.extend_prev _ (Scope.extend_prev _ q)
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
  · exact Express.mem (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.const _ _)

theorem filled_set (A : D) (k : Digits M w) :
    ∃ Y, sub M.mem Y w ∧ ∀ i, M.mem i.val Y ↔ f.Filled H E A k i :=
  (f.filled_def H E (Scope.const _ _) (Scope.only _)).sep f.kp

theorem block_def (A : D) :
    Express M .bounded (Scope.one Subtype.val) (fun k => ∀ i, f.Filled H E A k i) := by
  apply Express.ball
  exact f.filled_def H E (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)

theorem cell_def (A : D) (k i : Digits M w) :
    Express M .bounded (Scope.one Subtype.val)
      (fun u => ∀ b, g H E f.ops k i b u → M.mem u.val A) := by
  apply Express.ball
  apply Express.imp
  · exact f.g_def H E (Scope.const _ _) (Scope.const _ _) (Scope.extend_last _ _)
      (Scope.extend_prev _ (Scope.only _))
  · exact Express.mem (Scope.extend_prev _ (Scope.only _)) (Scope.const _ _)

theorem bad_def (A : D) :
    Express M .bounded (Scope.one Subtype.val)
      (fun u => ¬valid H E f.ops u → u ≠ f.zero → M.mem u.val A) := by
  apply Express.imp
  · apply Express.not
    unfold valid
    apply Express.bex
    apply Express.bex
    apply Express.bex
    apply f.g_def
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _))
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _)))
  apply Express.imp
  · apply Express.not
    exact Named.equal (Named.of_var f.ext (Scope.only _)) (Named.fixed f.ext _)
  exact Express.mem (Scope.only _) (Scope.const _ _)

def Pays := ∀ k t, header H f.ops k t →
  SetInduction M w (fun y x => ∃ b, edge E f.ops k b y x)

def Prog (A : D) := ∀ u : Digits M w, (∀ v, r H E f.ops v u → M.mem v.val A) → M.mem u.val A

end
end Frame
end SetLogic.PR

/-! Derive the original graph sentence by induction along the edges of any admitted
program. First separate the coordinate groups in the progressive set, then induct on
codes of all representatives of a single coordinate. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

open Test Line
variable {H : Test.B 2} {E : Test.B 4}

theorem filled_step (pr : f.Prog H E A) (k : Digits M w)
    (beforeK : ∀ l : Digits M w, M.mem l.val k.val → ∀ m, f.Filled H E A l m)
    (i : Digits M w)
    (beforeI : ∀ j, (∃ b, edge E f.ops k b j i) → f.Filled H E A k j) :
    f.Filled H E A k i := by
  apply (f.cell_def H E A k i).on_digits f.kp
  intro u ih t gu
  apply pr u
  intro v rv
  obtain ⟨l,j,b,gv,h⟩ := good_step gu rv
  rcases h with e|⟨rfl,h⟩
  · exact beforeK l e j v b gv
  rcases h with ⟨rfl,d⟩|d
  · exact ih v d b gv
  · exact beforeI j d v b gv

theorem filled_blocks (all : f.Pays H E) (pr : f.Prog H E A) :
    ∀ k i, f.Filled H E A k i := by
  apply (f.block_def H E A).on_digits f.kp
  intro k ih i u t gu
  obtain ⟨Y,subY,read⟩ := f.filled_set H E A k
  have ti := all k t gu.permit Y subY
  have full : ∀ j : Digits M w, M.mem j.val Y := by
    apply ti
    intro j step
    apply (read j).mpr
    apply f.filled_step pr k ih
    exact fun l e => (read l).mp (step l e)
  exact (read i).mp (full i) u t gu

theorem joined (all : f.Pays H E) : SetInduction M w (r H E f.ops) := by
  intro A _ pr
  have fill := f.filled_blocks all pr
  have good (u) (h : valid H E f.ops u) : M.mem u.val A := by
    obtain ⟨k,n,t,hu⟩ := h
    exact fill k n u t hu
  have bad : ∀ u, ¬valid H E f.ops u → u ≠ f.zero → M.mem u.val A := by
    apply (f.bad_def H E A).on_digits f.kp
    intro u ih invalid nz
    apply pr u
    intro v rv
    obtain ⟨nv,alt⟩ := bad_step invalid nz rv
    by_cases ok : valid H E f.ops v
    · exact good _ ok
    · exact ih v (alt.resolve_left ok) ok nv
  have allNZ (u : Digits M w) (p : u ≠ f.zero) : M.mem u.val A := by
    by_cases h : valid H E f.ops u
    · exact good _ h
    · exact bad u h p
  intro u
  by_cases e : u = f.zero
  · subst u
    exact pr _ fun v h => allNZ v (top_step h)
  · exact allNZ _ e

theorem program_ti (all : f.Pays H E) :
    SetInduction M w (f.arithmetic.rel (Algebra.compile (U H E))) := by
  intro X h p
  apply f.joined all X h
  intro u k
  apply p
  intro v hyp
  exact k _ ((Line.eval_U H E f.ops v u).mp ((f.test_ok (U H E) _).mp hyp))

end
end Frame
end SetLogic.PR
