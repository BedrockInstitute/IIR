module

public import IIR.Paths.AdmissibleTails

@[expose] public section

set_option autoImplicit false

/-! A genuinely infinite theory may use one numerical gate per
column. Each used gate has to be justified in this very theory,
but a uniform sequence of justifications is unnecessary. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}

structure Issuer (S : AxSet) (H : B 2) : Prop where
  base : ∀ {C}, KP C → S C
  pure : ∀ {C}, S C → SetLogic.Pure C
  read : ∀ {k d}, header H usual k d → Provable S (claim k)
  grant : ∀ {q}, Provable S (PR.WF q) →
    ∃ n, ∀ t ≥ n, header H usual (Action.compile q) t

def Valid (S : AxSet) (L : B 2) :=
  ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w), Models M S → f.Pays L actionEdge

structure TestBelow (H L : B 2) (k : Nat) : Prop where
  up : ∀ i t, header L usual i t → header H usual i t
  down : ∀ i t, i < k → header H usual i t → header L usual i t

theorem select (a : Issuer S H) (k : Nat) :
    ∃ L, Valid S L ∧ (∀ i t, header L usual i t → header H usual i t) ∧
      ∀ t, header H usual k t → header L usual k t := by
  by_cases p : ∃ t, header H usual k t
  · obtain ⟨d,e⟩ := p
    refine ⟨.both H (only k),?_,fun _ _ g => g.1,fun _ g => ⟨g,acceptsSelf ..⟩⟩
    intro D M w f g i t z
    letI := f.kp.nonempty
    exact payOne f (SetLogic.sound g (a.read e)) i t z.2
  · exact ⟨Ribbon.none,fun _ _ _ _ r => (r rfl).elim,fun _ _ r => (r rfl).elim,
      fun d g => (p ⟨d,g⟩).elim⟩

theorem finite (a : Issuer S H) (k : Nat) : ∃ L, Valid S L ∧ TestBelow H L k := by
  induction k with
  | zero =>
    exact ⟨Ribbon.none,fun _ _ _ _ p => (p rfl).elim,
      ⟨fun _ _ p => (p rfl).elim,fun _ _ l => (Nat.not_lt_zero _ l).elim⟩⟩
  | succ k ih =>
    obtain ⟨L,p,b⟩ := ih
    obtain ⟨J,q,u,r⟩ := select a k
    refine ⟨.disj L J,?_,⟨?_,?_⟩⟩
    · intro D M w f g i t c
      exact Or.elim c (p f g i t) (q f g i t)
    · intro i t c
      exact Or.elim c (b.up i t) (u i t)
    · intro i t l c
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|rfl
      · exact Or.inl (b.down i t e c)
      · exact Or.inr (r t c)

def order (H : B 2) := Browse.code (arena H)

theorem linear (H : B 2) : Line.Strict (PR.holds (order H)) := Browse.strict _

theorem realizeWF (a : Issuer S H) (p : PR 2)
    (b : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w),
      Models M S → SetInduction M w (f.arithmetic.rel p)) :
    Provable S (PR.WF p) := by
  apply complete_extensional (a.base .extAx) (fun _ g => a.pure g) (pure_wf p)
  intro D M e t
  have k : KPRules M := (kp_rules M).mp fun _ h => t (a.base h)
  exact (wf_arithmetic k e p).mpr fun _ f => b f t

theorem checked (a : Issuer S H) (b : Valid S L) :
    Provable S (PR.WF (order L)) :=
  realizeWF a _ fun f t => Browse.realize f (Ribbon.certify f (b f t))

end Stratification.FiniteBounds.Series

/-! In a bounded segment, fewer than k columns can be used.
Working with the actual header preserves all invalid codes as well. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}

theorem contract (m : TestBelow H L k) (p : path (arena L) usual u) :
    path (arena H) usual u :=
  pathMap p fun _ _ _ _ _ r => change r (fun _ _ _ => m.up _ _)

theorem expand (m : TestBelow H L k) (p : path (arena H) usual u)
    (s : cell usual u 0 x) (b : x ≤ k) : path (arena L) usual u := by
  apply pathMap p
  intro i y z a d e
  apply change e
  intro j t r
  apply m.down
  rw [r]
  rw [stays p s a]
  obtain ⟨n,_,t,_⟩ := (show path (arena H) usual u from p)
  obtain ⟨z₀,q⟩ := p.atIndex t (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (t.index d))
  exact Nat.lt_of_lt_of_le (along (p.edge s q)).2 b

theorem preserved (m : TestBelow H L u) (l : prior (arena H) usual v u ∨ v = u) :
    path (arena H) usual v ↔ path (arena L) usual v := by
  refine ⟨fun a => ?_,contract m⟩
  obtain ⟨x,b⟩ := beginning a
  apply expand m a b
  rcases l with (⟨bad,_⟩|⟨_,p,c⟩)|rfl
  · exact (bad a).elim
  · obtain ⟨y,r⟩ := beginning p
    exact Nat.le_trans (first_le a c b p r) (Nat.le_of_lt r.1)
  · exact Nat.le_of_lt b.1

theorem narrow (m : TestBelow H L k)
    (s : prior (arena H) usual v k ∨ v = k) (t : prior (arena H) usual u k ∨ u = k)
    (l : prior (arena H) usual v u) : prior (arena L) usual v u := by
  unfold prior
  rw [← preserved m s,← preserved m t]
  exact l

theorem target (m : TestBelow H L k) {u v : Nat}
    (l : PR.holds (order H) v u)
    (h : PR.holds (order H) u k ∨ u = k) :
    PR.holds (Browse.code (arena L)) v u := by
  have j : PR.holds (order H) v k := h.elim (fun t => (Browse.strict (arena H)).trans l t) (fun e => e ▸ l)
  exact (Browse.actual _ _ _).mpr (narrow m (.inl ((Browse.actual _ _ _).mp j))
    (h.imp_left (Browse.actual _ _ _).mp) ((Browse.actual _ _ _).mp l))

theorem localBound (a : Issuer S H) (k : Nat) :
    supports S (order H) k := by
  obtain ⟨L,b,c⟩ := finite a k
  exact ⟨order L,⟨linear L,checked a b⟩,target c⟩

theorem founded (a : Issuer S H) (r : Reliable S) :
    WellFounded (PR.holds (order H)) :=
  established (linear H) r (localBound a)

end Stratification.FiniteBounds.Series

/-! Every certified relation is carried into the walk order, with
a fixed primitive recursive address into its underlying directed graph. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}

theorem pathEdge (a : Issuer S H) (p : Provable S (PR.WF q)) (e : PR.holds q y x) :
    ∃ z, header (arena H) usual (point q y) z ∧ header (arena H) usual z (point q x) := by
  obtain ⟨b,h⟩ := (edge_iff q y x).mp e
  obtain ⟨t,g⟩ := a.grant p
  let k := Action.compile q
  let d := t+b+1
  have nz : d ≠ 0 := Nat.succ_ne_zero _
  unfold point
  rw [address,address]
  exact ⟨row k y d,
    (readGraph ..).mpr ⟨k,y,0,k,y,d,indexed ..,indexed ..,rfl,.inl ⟨rfl,nz,rfl⟩⟩,
    (readGraph ..).mpr ⟨k,y,d,k,x,0,indexed ..,indexed ..,rfl,
      .inr ⟨nz,g d (by unfold d; omega),b,show b < d by unfold d; omega,h⟩⟩⟩

theorem transfer (a : Issuer S H) (w : WellFounded (PR.holds (order H)))
    (p : Provable S (PR.WF q)) :
    ∃ f : Nat → Nat, ∀ y x, PR.holds q y x → PR.holds (order H) (f y) (f x) := by
  obtain ⟨f,r⟩ := Browse.index (E:=arena H) w
  refine ⟨fun i => f (point q i),?_⟩
  intro y x e
  obtain ⟨z,t,u⟩ := pathEdge a p e
  exact (linear H).trans (r _ _ t) (r _ _ u)

theorem exactType (a : Issuer S H) (w : WellFounded (PR.holds (order H))) :
    lineType (order H) (linear H) w = o S := by
  have r : Reliable S := by
    intro q h
    obtain ⟨f,l⟩ := transfer a w h.2
    exact pull_wf w f (fun s => l _ _ s)
  apply le_antisymm (caps (linear H) r w (localBound a))
  apply o_le
  intro q h _
  obtain ⟨f,l⟩ := transfer a w h.2
  exact le_type.mpr ⟨f,fun s => l _ _ s⟩

theorem all (a : Issuer S H) :
    WellFounded (PR.holds (order H)) ↔
      ∀ q, Provable S (PR.WF q) → WellFounded (PR.holds q) := by
  refine ⟨fun w q h => ?_,fun e => founded a (fun q h => e q h.2)⟩
  obtain ⟨f,l⟩ := transfer a w h
  exact pull_wf w f (fun s => l _ _ s)

end Stratification.FiniteBounds.Series

/-!
# Lifting the actual successful bounded tests through two admissible sets

The table returned by a request in d need not belong to its admissible
member a. Inside a, separate the successful bounded tests on the shared
natural numbers. This smaller relation suffices for induction in d.
-/
namespace Stratification.Visible
open SetLogic SetLogic.PR SetLogic.Uniform SetLogic.Test SetLogic.Formula IIR.Numeric IIR.FiniteTarget
variable {D : Type} {M : Model D} {w d a : D}

theorem select (f : Frame M w) (b : Test.B 2) :
    ∃ B, ∀ x : Digits M w, M.mem x.val B ↔ ∃ t, b.eval f.ops (args t x) := by
  have v : Express M .bounded (Scope.one Subtype.val)
      (fun x : Digits M w => ∃ t, b.eval f.ops (args t x)) := by
    apply Express.bex
    apply f.test_def b (v := fun p : Digits M w × Digits M w => args p.2 p.1)
    intro i
    have u : i = 0 ∨ i = 1 := by omega
    rcases u with rfl|rfl
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ (Scope.only _)
  obtain ⟨B,_,p⟩ := v.sep f.kp
  exact ⟨B,p⟩

theorem visible (f : Frame M w) (b : Test.B 2)
    (t : Transitive M a) (h : M.mem w a) (u : Frame (onDomain M a) ⟨w,h⟩) :
    ∃ B, M.mem B a ∧ ∀ x : Digits M w, M.mem x.val B ↔ ∃ t, b.eval f.ops (args t x) := by
  obtain ⟨B,p⟩ := select u b
  have same (i x : Digits M w) :
      b.eval u.ops (args (down t h i) (down t h x)) ↔ b.eval f.ops (args i x) :=
    (u.test_ok b _).symm.trans
      ((IIR.RecursiveMahlo.rel_down f u t (Algebra.compile b) x i).trans (f.test_ok b _))
  refine ⟨B.val,B.property,fun x => (p (down t h x)).trans ?_⟩
  constructor
  · rintro ⟨i,e⟩
    exact ⟨forget i,(same _ _).mp e⟩
  · rintro ⟨i,e⟩
    exact ⟨_,(same _ _).mpr e⟩

def Relation (f : Frame M w) (k y x : Digits M w) :=
  ∃ t, Line.edge actionEdge f.ops k t y x

theorem innerTable (f : Frame M w) (k : Digits M w)
    (t : Transitive M a) (h : M.mem w a) (u : Frame (onDomain M a) ⟨w,h⟩) :
    ∃ B, M.mem B a ∧ Action.Edge f.ops B k = Relation f k := by
  obtain ⟨B,p,r⟩ := visible f (hit Action.action) t h u
  refine ⟨B,p,?_⟩
  funext y x
  apply propext
  exact (r _).trans (exists_congr fun t => (read_edge _ _ t _ _).symm)

theorem lift (f : Frame M w) (k : Digits M w)
    (q : Interior M d Seven.table) (p : M.mem a d) (r : Interior M a Seven.table)
    (z : Scoped M d (Algebra.single k.val) Action.L) :
    SetInduction M w (Relation f k) := by
  obtain ⟨m,u⟩ := holdsDigits f q.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext q))
  obtain ⟨l,v⟩ := holdsDigits f r.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext r))
  obtain ⟨B,j,e⟩ := innerTable f k r.trans l v
  obtain ⟨_,hg,g⟩ := insideGraph f q.trans m u
  obtain ⟨C,cl,ti⟩ := f.relative_L k g q.trans m hg z
  have localTI : ∀ Y, M.mem Y d → Frame.ForSet (Relation f k) Y := by
    intro Y y sub step
    apply ti Y y sub
    intro x prev
    apply step x
    rintro i ⟨_,b⟩
    exact prev i (in_closed f cl b)
  rw [← e] at localTI ⊢
  exact ascend f q.trans m u p r.trans l v (edge_here f B k)
    (edge_there f B k q.trans m u (q.trans p j)) (edge_there f B k r.trans l v j) localTI

end Stratification.Visible
