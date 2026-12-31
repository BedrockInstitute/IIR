module

public import IIR.Paths.Rank

@[expose] public section

set_option autoImplicit false

/-! Given the actual natural endpoint, the identical codes embed
its entire strict segment into a single provably well-founded line.
Additional invalid paths in the target do not have to be excluded. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse
variable {C : F 0} {L H : B 2} {k u v x y t d j : Nat} {q : PR 2}

theorem first_le (p : path L usual v) (r : cmp usual v u) (x₀ : cell usual v 0 x)
    (q : path L usual u) (y₀ : cell usual u 0 y) : x ≤ y := by
  obtain ⟨i,_,d⟩ := r
  rcases d with ⟨m,l,b,a,c,h⟩|⟨_,m,_⟩
  · rcases Nat.eq_zero_or_pos i with e|e
    · subst i
      rw [p.single x₀ a,q.single y₀ c] at h
      exact Nat.le_of_lt h
    · exact Nat.le_of_eq (q.single y₀ (m.1 0 e _ x₀))
  · exact Nat.le_of_eq (q.single y₀ (m.1 0 (Nat.zero_lt_succ _) _ x₀))

theorem within (m : Slice C u H) (l : prior (lane C) usual v u ∨ v = u) :
    path (lane C) usual v ↔ path (arena H) usual v := by
  refine ⟨fun a => ?_,shrinking m⟩
  obtain ⟨x,b⟩ := beginning a
  apply retained m a b
  rcases l with (⟨bad,_⟩|⟨_,p,c⟩)|rfl
  · exact (bad a).elim
  · obtain ⟨y,r⟩ := beginning p
    exact Nat.le_trans (first_le a c b p r) (Nat.le_of_lt r.1)
  · exact Nat.le_of_lt b.1

theorem preserve (m : Slice C k H)
    (s : prior (lane C) usual v k ∨ v = k) (t : prior (lane C) usual u k ∨ u = k)
    (l : prior (lane C) usual v u) : prior (arena H) usual v u := by
  unfold prior
  rw [← within m s,← within m t]
  exact l

theorem target (m : Slice C k H) {u v : Nat}
    (l : PR.holds (schedule C) v u)
    (h : PR.holds (schedule C) u k ∨ u = k) :
    PR.holds (Browse.code (arena H)) v u := by
  have j : PR.holds (schedule C) v k := h.elim (fun t => (Browse.strict (lane C)).trans l t) (fun e => e ▸ l)
  exact (Browse.actual _ _ _).mpr (preserve m (.inl ((Browse.actual _ _ _).mp j))
    (h.imp_left (Browse.actual _ _ _).mp) ((Browse.actual _ _ _).mp l))

def supports (S : AxSet) (r : PR 2) (k : Nat) :=
  ∃ p, SetLogic.Ordinal.L S p ∧ ∀ {u v}, PR.holds r v u → PR.holds r u k ∨ u = k → PR.holds p v u

theorem support (a : SetLogic.Pure C) (k : Nat) :
    supports (Increment.theory C) (schedule C) k := by
  obtain ⟨H,m⟩ := truncate C k
  exact ⟨_,⟨Browse.strict (arena H),authorized a m.1⟩,target m⟩

end Stratification.FiniteBounds.Scale

/-! If every principal segment, including its endpoint, embeds
in some certified comparison, the whole comparison is well-founded
and its type cannot exceed the common supremum. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse
variable {C : F 0} {L H : B 2} {k u v x y t d j : Nat} {q : PR 2}

variable {S : AxSet}
theorem established {r : PR 2} (g : Line.Strict (PR.holds r)) (a : Reliable S)
    (p : ∀ k, supports S r k) : WellFounded (PR.holds r) := by
  constructor
  intro k
  obtain ⟨s,q,h⟩ := p k
  suffices ∀ x, PR.holds r x k ∨ x = k → Acc (PR.holds r) x from this k (.inr rfl)
  intro x
  induction x using (a s q).induction with
  | h x ih =>
    intro b
    apply Acc.intro
    intro y e
    exact ih y (h e b) (.inl (b.elim (fun d => g.trans e d) (fun d => d ▸ e)))

theorem smallRank {r : PR 2} (g : Line.Strict (PR.holds r)) (a : Reliable S)
    (w : WellFounded (PR.holds r)) (p : supports S r k) : rank (line r g w) k < o S := by
  obtain ⟨s,q,h⟩ := p
  have z := a s q
  have b : rank (line r g w) k ≤ rank (line s q.1 z) k := by
    apply le_type.mpr
    exact ⟨fun i => ⟨i.val,h i.property (.inr rfl)⟩,fun {i j} d => h d (.inl j.property)⟩
  exact le_lt b (lt_of_le (rank_lt (line s q.1 z) k) (line_le q z))

theorem caps {r : PR 2} (g : Line.Strict (PR.holds r)) (a : Reliable S)
    (w : WellFounded (PR.holds r)) (p : ∀ k, supports S r k) : lineType r g w ≤ o S := by
  apply le_of_not_gt
  intro h
  obtain ⟨k,e⟩ := SetLogic.Ordinal.realize (A:=line r g w) h
  exact irrefl _ (lt_of_le (smallRank g a w (p k)) (e ▸ le_refl (o S)))

theorem law (C : F 0) : Line.Strict (PR.holds (schedule C)) := Browse.strict (lane C)

theorem soundLine (a : SetLogic.Pure C) (s : Reliable (Increment.theory C)) :
    WellFounded (PR.holds (schedule C)) :=
  established (law C) s (support a)

theorem capsLine (a : SetLogic.Pure C) (s : Reliable (Increment.theory C))
    (w : WellFounded (PR.holds (schedule C))) :
    lineType (schedule C) (law C) w ≤ o (Increment.theory C) :=
  caps (law C) s w (support a)

end Stratification.FiniteBounds.Scale

/-! The unrooted path order contains every licensed PR line.
It has exactly the type of their supremum when those lines are
well-founded. Conversely its well-foundedness implies reliability. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse
variable {C : F 0} {L H : B 2} {k u v x y t d j : Nat} {q : PR 2}

theorem rowEdge (C : F 0)
    (e : PR.holds (master C) u (row k x t)) :
    header (lane C) usual u (row k x t) := by
  apply (readGraph _ _ _ _ _).mpr
  exact ((view ..).mp e).2.resolve_left (positive _ _ _)

theorem edgeTransfer (a : SetLogic.Pure C) (p : Provable (Increment.theory C) (PR.WF q))
    (e : PR.holds q y x) :
    ∃ z, header (lane C) usual (point q y) z ∧ header (lane C) usual z (point q x) := by
  obtain ⟨d,l,h⟩ := Ribbon.move a p e
  unfold point
  rw [address,address]
  exact ⟨_,rowEdge C (returnEdge _ _ _ l),rowEdge C (h 0)⟩

theorem embeds (a : SetLogic.Pure C) (w : WellFounded (PR.holds (schedule C)))
    (p : Provable (Increment.theory C) (PR.WF q)) :
    ∃ f : Nat → Nat, ∀ y x, PR.holds q y x → PR.holds (schedule C) (f y) (f x) := by
  obtain ⟨f,r⟩ := Browse.index (E := lane C) w
  refine ⟨fun i => f (point q i),?_⟩
  intro y x e
  obtain ⟨z,t,u⟩ := edgeTransfer a p e
  exact (law C).trans (r _ _ t) (r _ _ u)

theorem floor (a : SetLogic.Pure C) (w : WellFounded (PR.holds (schedule C))) :
    o (Increment.theory C) ≤ lineType (schedule C) (law C) w := by
  apply o_le
  intro q h _
  obtain ⟨f,r⟩ := embeds a w h.2
  exact le_type.mpr ⟨f,fun l => r _ _ l⟩

theorem exactly (a : SetLogic.Pure C) (w : WellFounded (PR.holds (schedule C))) :
    lineType (schedule C) (law C) w = o (Increment.theory C) := by
  have s : Reliable (Increment.theory C) := by
    intro q h
    obtain ⟨f,r⟩ := embeds a w h.2
    exact pull_wf w f (fun l => r _ _ l)
  exact le_antisymm (capsLine a s w) (floor a w)

theorem allIff (a : SetLogic.Pure C) :
    WellFounded (PR.holds (schedule C)) ↔
      ∀ q, Provable (Increment.theory C) (PR.WF q) → WellFounded (PR.holds q) := by
  refine ⟨fun p q h => ?_,fun r => soundLine a (fun q p => r q p.2)⟩
  obtain ⟨f,r⟩ := embeds a p h
  exact pull_wf p f (fun l => r _ _ l)

theorem reliableIff (a : SetLogic.Pure C) :
    WellFounded (PR.holds (schedule C)) ↔ Reliable (Increment.theory C) :=
  ⟨fun w q p => (allIff a).mp w q p.2,soundLine a⟩

end Stratification.FiniteBounds.Scale

/-! Add a genuine maximum to a coded graph, prior to the
walk comparison. All representatives of one number are cut out
in a single bounded separation instance. -/
namespace Stratification.FiniteBounds.Scale
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse
variable {C : F 0} {L H : B 2} {k u v x y t d j : Nat} {q : PR 2}

variable {D N : Type} {M : Model D} {ω : D} {a : Ops N} {m : Nat}
def raised (L : B 2) (a : Ops N) (u v : N) :=
  ∃ y d, Tag a a.zero y d u ∧ (v = a.zero ∨ ∃ x t, Tag a a.zero x t v ∧ header L a y x)

def goUp (L : B 2) (y v : Tm m) : B m :=
  .disj (.eq v .zero) (Ribbon.find v (.both (.eq p2 .zero) (SetLogic.Line.Head L y.wk.wk.wk p1)))

def upTest (L : B 2) (u v : Tm m) : B m :=
  Ribbon.find u (.both (.eq p2 .zero) (goUp L p1 v.wk.wk.wk))

def plus (L : B 2) : B 2 := upTest L (.var 0) (.var 1)

theorem readUp (L : B 2) (a : Ops N) (ρ : Fin m → N) (y v : Tm m) :
    (goUp L y v).eval a ρ ↔ v.eval a ρ = a.zero ∨
      ∃ x t, Tag a a.zero x t (v.eval a ρ) ∧ header L a (y.eval a ρ) x := by
  simp only [goUp,B.eval,Tm.eval,readFind,eval_Head,p2,p1,Tm.eval_wk,cons_zero,cons_succ]
  apply or_congr Iff.rfl
  exact ⟨fun ⟨_,x,t,h,e,r⟩ => ⟨x,t,e ▸ h,r⟩,fun ⟨x,t,h,r⟩ => ⟨_,x,t,h,rfl,r⟩⟩

theorem readPlus (L : B 2) (a : Ops N) (u v : N) :
    header (plus L) a u v ↔ raised L a u v := by
  suffices ∀ (ρ : Fin 2 → N) (r s : Tm 2),
      (upTest L r s).eval a ρ ↔ raised L a (r.eval a ρ) (s.eval a ρ) from
    this (args u v) (.var 0) (.var 1)
  intro ρ r s
  simp only [upTest,raised,readFind,B.eval,readUp,p2,p1,Tm.eval_wk,Tm.eval,cons_zero,cons_succ]
  exact ⟨fun ⟨_,x,t,h,e,r⟩ => ⟨x,t,e ▸ h,r⟩,fun ⟨x,t,h,r⟩ => ⟨_,x,t,h,rfl,r⟩⟩

theorem insert (f : Frame M ω) (p : SetInduction M ω (header L f.ops)) :
    SetInduction M ω (raised L f.ops) := by
  intro A _ pr
  obtain ⟨Y,s,m⟩ := Ribbon.split f A f.ops.zero
  have all : ∀ x : Digits M ω, M.mem x.val Y := by
    apply p Y s
    intro x ih
    apply (m x).mpr
    intro u d t
    apply pr
    rintro v ⟨y,b,r,h⟩
    rcases h with z|⟨x',e,t',g⟩
    · subst u
      exact (f.tools.irref _ t.key).elim
    · obtain ⟨_,rfl,_⟩ := t.same t'
      exact (m y).mp (ih y g) v b r
  intro u
  exact pr u fun v ⟨y,d,t,_⟩ => (m y).mp (all y) v d t

theorem given (a : SetLogic.Pure C)
    (p : Provable (Increment.theory C) (PR.WF (Algebra.compile L))) :
    Provable (Increment.theory C) (PR.WF (Algebra.compile (plus L))) := by
  apply Ribbon.derive a _
  intro D M ω f t
  letI : Nonempty D := f.kp.nonempty
  have z := (wf_arithmetic f.kp f.ext _).mp (SetLogic.sound t p) ω f
  have g : SetInduction M ω (header L f.ops) := by
    intro X s pr
    apply z X s
    intro i ih
    exact pr i fun j e => ih j ((f.test_ok L _).mpr e)
  intro X s pr
  apply insert f g X s
  intro i ih
  exact pr i fun j e => ih j ((readPlus _ _ _ _).mp ((f.test_ok _ _).mp e))

end Stratification.FiniteBounds.Scale
