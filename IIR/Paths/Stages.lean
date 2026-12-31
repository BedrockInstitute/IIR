module

public import IIR.Universal.Simulation

@[expose] public section

set_option autoImplicit false

/-! A single actual column can already be paid in the original theory.
A column whose program is not licensed only has the date-zero move.
No uniform table of internal truth is used. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.Test SetLogic.Line SetLogic.Uniform SetLogic.PR
variable {D : Type} {M : Model D} {w : D} {k : Nat} {C : F 0}

def lit (n : Nat) : Tm 2 :=
  Nat.rec Tm.zero (fun _ t => .succ t) n

def only (k : Nat) : B 2 := .eq (.var 0) (lit k)
def none : B 2 := .neg (.eq .zero .zero)

theorem accepts (f : Frame M w) (k : Nat) (x d : Digits M w) :
    header (only k) f.ops x d ↔ x = f.numeral k := by
  have a : (lit k).eval f.ops (args x d) = f.numeral k := by
    induction k with
    | zero => rfl
    | succ k h =>
      rw [show lit (k+1) = .succ (lit k) from rfl,Tm.eval,h]
      rfl
  exact iff_of_eq (congrArg (Eq x) a)

theorem acceptsSelf (k d : Nat) : header (only k) usual k d := by
  have a : (lit k).eval usual (args k d) = k := by
    generalize args k d = v
    induction k with
    | zero => rfl
    | succ k h =>
      rw [show lit (k+1) = .succ (lit k) from rfl,Tm.eval,h]
      rfl
  exact a.symm

theorem payOne (f : Frame M w) (p : TrueIn M (claim k)) :
    f.Pays (only k) actionEdge := by
  intro i cost t A subA prog
  have a := (accepts f k i cost).mp t
  subst i
  rw [TrueIn,claim,Sat] at p
  have h := p (f.numeral k).val
  rw [Sat] at h
  obtain ⟨G,g⟩ := f.ops_graph
  obtain ⟨B,b,ind⟩ := Action.use_L (h.resolve_left (notRejected f k _)) f f.ops
    rfl rfl f.pair_law G g (f.numeral k).property
  apply ind A subA
  intro x all
  apply prog x
  rintro y ⟨_,r⟩
  exact all y (in_closed f b r)

theorem derive (a : SetLogic.Pure C) (P : PR 2)
    (pay : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w),
      Models M (Increment.theory C) → SetInduction M w (f.arithmetic.rel P)) :
    Provable (Increment.theory C) (PR.WF P) := by
  apply complete_extensional (.base .extAx) (Increment.pure a) (pure_wf _)
  intro D M e g
  exact (wf_arithmetic (Increment.base_kp g) e _).mpr fun _ f => pay f g

theorem pass (a : SetLogic.Pure C) (p : Provable (Increment.theory C) (claim k)) :
    Provable (Increment.theory C) (PR.WF (Algebra.compile (Graph (only k) actionEdge))) := by
  refine derive a _ ?_
  intro D M w f g
  letI : Nonempty D := f.kp.nonempty
  exact certify f (payOne f (SetLogic.sound g p))

theorem idle (a : SetLogic.Pure C) :
    Provable (Increment.theory C) (PR.WF (Algebra.compile (Graph none actionEdge))) :=
  Increment.in_theory a _ (fun f _ => certify f (fun _ _ t => False.elim (t rfl)))

def Contains (C : F 0) (k : Nat) (A : B 2) :=
  ∀ x t v, PR.holds (master C) v (row k x t) →
    ∃ y d, v = row k y d ∧ A.eval usual (args v (row k x t))

theorem column (a : SetLogic.Pure C) (k : Nat) :
    ∃ A : B 2, Provable (Increment.theory C) (PR.WF (Algebra.compile A)) ∧ Contains C k A := by
  suffices ∃ H : B 2, Provable (Increment.theory C) (PR.WF (Algebra.compile (Graph H actionEdge))) ∧
      (∀ d, header (Increment.approval C) usual k d → header H usual k d) by
    obtain ⟨H,v,e⟩ := this
    refine ⟨_,v,?_⟩
    intro x t u h
    obtain ⟨y,d,g,r⟩ := previousRow h
    refine ⟨y,d,g.code,(readGraph _ _ _ _ _).mpr
      ⟨k,y,d,k,x,t,g,indexed _ _ _,rfl,?_⟩⟩
    exact r.imp_right fun ⟨n,l,b⟩ => ⟨n,e _ l,b⟩
  by_cases h : ∃ d, header (Increment.approval C) usual k d
  · obtain ⟨d,e⟩ := h
    exact ⟨_,pass a (claimOfHeader e),fun d _ => acceptsSelf _ _⟩
  · exact ⟨_,idle a,fun d f => False.elim (h ⟨d,f⟩)⟩

end Stratification.FiniteBounds.Ribbon

/-! The top of a graph has rank α precisely when α is the least
possible value there of a strictly increasing ordinal assignment. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.Test SetLogic.PR SetLogic.Ordinal

def Rising (R : Nat → Nat → Prop) (g : Nat → Ord) :=
  ∀ ⦃u v⦄, R u v → g u < g v

def Exact (R : Nat → Nat → Prop) (α : Ord) :=
  (∃ g, Rising R g ∧ g 0 = α) ∧ ∀ g, Rising R g → α ≤ g 0

def Short (R : Nat → Nat → Prop) (α : Ord) :=
  ∃ g, Rising R g ∧ ∀ u, g u < α

theorem unique {R : Nat → Nat → Prop} {α β : Ord} (p : Exact R α) (q : Exact R β) : α = β := by
  obtain ⟨f,u,rfl⟩ := p.1
  obtain ⟨g,v,rfl⟩ := q.1
  exact le_antisymm (p.2 g v) (q.2 f u)

variable {C : F 0} {q : PR 2} {α : Ord}

theorem bound (p : Short (PR.holds q) α) (s : SetLogic.Line.Strict (PR.holds q))
    (w : WellFounded (PR.holds q)) : lineType q s w ≤ α := by
  obtain ⟨h,d,m⟩ := p
  obtain ⟨A,rfl⟩ := exists_type α
  have loc := fun i => realize (m i)
  let f := fun i => (loc i).choose
  have e : ∀ i, h i = rank A (f i) := fun i => (loc i).choose_spec
  refine le_type.mpr ⟨f,?_⟩
  intro i j t
  apply rank_lt_rank.mp
  exact (e i ▸ (e j ▸ (d t : h i < h j)))

theorem restrict (a : SetLogic.Pure C) (g : Nat → Ord)
    (s : Rising (PR.holds (master C)) g)
    (p : Provable (Increment.theory C) (PR.WF q)) :
    Short (PR.holds q) (g 0) := by
  refine ⟨fun x => g (point q x),?_,?_⟩
  · intro y x e
    obtain ⟨z,h,l⟩ := (direct a p y x).mp e
    exact lt_trans (s h) (s l)
  · intro x
    change g (locate.eval (args (Action.compile q) x)) < g 0
    rw [address]
    exact s (lower C _ _ _)

theorem lowerRank (a : SetLogic.Pure C) (g : Nat → Ord) (s : Rising (PR.holds (master C)) g) :
    o (Increment.theory C) ≤ g 0 :=
  o_le fun _ p w => bound (restrict a g s p.2) p.1 w

def col (u : Nat) := (coords (u-1)).1

theorem key (k x t : Nat) : col (row k x t) = k := by
  have h := join_coords (row k x t - 1)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (positive k x t))] at h
  exact (join_inj h).1

def Ranked (S : AxSet) :=
  ∀ A : B 2, Provable S (PR.WF (Algebra.compile A)) →
    Short (PR.holds (Algebra.compile A)) (o S)

theorem component (a : SetLogic.Pure C) (r : Ranked (Increment.theory C)) (k : Nat) :
    ∃ g : Nat → Ord, (∀ x, g x < o (Increment.theory C)) ∧
      ∀ u x t, PR.holds (master C) u (row k x t) → g u < g (row k x t) := by
  obtain ⟨A,b,h⟩ := column a k
  obtain ⟨g,i,j⟩ := r A b
  refine ⟨g,j,?_⟩
  intro u x t e
  obtain ⟨_,_,_,v⟩ := h x t u e
  exact i ((Algebra.eval_compile _ _).mpr v)

theorem topRank (a : SetLogic.Pure C) (r : Ranked (Increment.theory C)) :
    Exact (PR.holds (master C)) (o (Increment.theory C)) := by
  let h := component a r
  let f := fun k => (h k).choose
  let g := fun u => if u = 0 then o (Increment.theory C) else f (col u) u
  refine ⟨⟨g,?_,ite_eq_left rfl⟩,lowerRank a⟩
  intro u v e
  obtain ⟨nu,hv⟩ := (view ..).mp e
  change u ≠ 0 at nu
  unfold g
  rw [ite_eq_right nu]
  rcases hv with z|⟨k,y,d,l,x,t,j,m,p⟩
  · change v = 0 at z
    rw [ite_eq_left z]
    exact (h (col u)).choose_spec.1 u
  · obtain ⟨rfl,_⟩ := p
    have eu : u = row k y d := j.code
    have ev : v = row k x t := m.code
    rw [eu,ev,key,key,ite_eq_right (positive k x t)]
    rw [eu,ev] at e
    exact (h k).choose_spec.2 _ _ _ e

end Stratification.FiniteBounds.Ribbon

/-! Nonempty finite walks. Tests are checked even in nonstandard
frames. Writing a new walk will only be needed over the actual naturals. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR Stratification.FiniteBounds.Ribbon
variable {N : Type} {m : Nat} {a : Ops N} {E : B 2} {u v w i j x y n k d : N}

def tip (a : Ops N) (u i : N) := ∃ n k d, Tag a n k d u ∧ i = n

def cell (a : Ops N) (u i x : N) :=
  a.less x u ∧ ∃ n k d, Tag a n k d u ∧ a.less i (a.succ n) ∧ a.less x k ∧ a.mark d (a.join i x)

def coherent (E : B 2) (a : Ops N) (u i x : N) :=
  cell a u i x ∧ (∀ y, cell a u i y → y = x) ∧
    ∀ y, cell a u (a.succ i) y → header E a y x

def path (E : B 2) (a : Ops N) (u : N) :=
  ∃ n, a.less n u ∧ tip a u n ∧ ∀ i, a.less i (a.succ n) → ∃ x, coherent E a u i x

def Tip (u i : Tm m) : B m := find u (.eq i.wk.wk.wk p2)
def Cell (u i x : Tm m) : B m :=
  .both (.lt x u) (find u (.both (.lt i.wk.wk.wk (.succ p2)) (.both (.lt x.wk.wk.wk p1)
    (.bit p0 (.join i.wk.wk.wk x.wk.wk.wk)))))

def Coherent (E : B 2) (u i x : Tm m) : B m :=
  .both (Cell u i x) (.both
    (.every u (.imply (Cell u.wk i.wk p0) (.eq p0 x.wk)))
    (.every u (.imply (Cell u.wk (.succ i.wk) p0) (SetLogic.Line.Head E p0 x.wk))))

def Walk (E : B 2) (u : Tm m) : B m :=
  .some u (.both (Tip u.wk p0) (.every (.succ p0) (.some u.wk.wk (Coherent E u.wk.wk.wk p1 p0))))

variable (E : B 2) (a : Ops N) (ρ : Fin m → N)

theorem readTip (u i : Tm m) :
    (Tip u i).eval a ρ ↔ tip a (u.eval a ρ) (i.eval a ρ) := by
  simp only [Tip,tip,readFind,B.eval,p2,Tm.eval_wk,Tm.eval,cons_zero,cons_succ]

theorem readCell (u i x : Tm m) :
    (Cell u i x).eval a ρ ↔ cell a (u.eval a ρ) (i.eval a ρ) (x.eval a ρ) := by
  simp only [Cell,cell,readFind,B.eval,p2,p1,p0,Tm.eval_wk,Tm.eval,cons_zero,cons_succ]

theorem allCells (u i : N) (P : N → Prop) :
    (∀ y, a.less y u → cell a u i y → P y) ↔ ∀ y, cell a u i y → P y :=
  ⟨fun h y c => h y c.1 c,fun h y _ => h y⟩

theorem readCoherent (u i x : Tm m) :
    (Coherent E u i x).eval a ρ ↔ coherent E a (u.eval a ρ) (i.eval a ρ) (x.eval a ρ) := by
  simp only [Coherent,coherent,B.eval,readCell,B.eval_every,B.eval_imply,eval_Head,
    p0,Tm.eval_wk,Tm.eval,cons_zero,allCells]

theorem somePoint (u i : N) :
    (∃ y, a.less y u ∧ coherent E a u i y) ↔ ∃ y, coherent E a u i y :=
  ⟨fun ⟨y,_,c⟩ => ⟨y,c⟩,fun ⟨y,c⟩ => ⟨y,c.1.1,c⟩⟩

theorem readWalk (u : Tm m) : (Walk E u).eval a ρ ↔ path E a (u.eval a ρ) := by
  simp only [Walk,path,B.eval,readTip,B.eval_every,readCoherent,p0,p1,Tm.eval_wk,
    Tm.eval,cons_zero,cons_succ,somePoint]

end Stratification.FiniteBounds.Browse

/-! Lexicographic comparison with proper extensions first.
Equal walks are ordered by their actual numbers. Invalid numbers
precede all valid walks, in numerical order. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR Stratification.FiniteBounds.Ribbon
variable {N : Type} {m : Nat} {a : Ops N} {E : B 2} {u v w i j x y n k d : N}

def keeps (a : Ops N) (u v i : N) :=
  ∀ j, a.less j i → ∀ x, cell a u j x → cell a v j x
def matchAt (a : Ops N) (u v i : N) := keeps a u v i ∧ keeps a v u i
def diff (a : Ops N) (v u i : N) :=
  matchAt a v u i ∧ ∃ y x, cell a v i y ∧ cell a u i x ∧ a.less y x
def more (a : Ops N) (v u i : N) :=
  tip a u i ∧ matchAt a v u (a.succ i) ∧
    ((∃ y, cell a v (a.succ i) y) ∨ tip a v i ∧ a.less v u)
def cmp (a : Ops N) (v u : N) :=
  ∃ i, a.less i u ∧ (diff a v u i ∨ more a v u i)
def prior (E : B 2) (a : Ops N) (v u : N) :=
  (¬path E a v) ∧ (path E a u ∨ a.less v u) ∨
  path E a v ∧ path E a u ∧ cmp a v u

def Keeps (u v i : Tm m) : B m :=
  .every i (.every u.wk (.imply (Cell u.wk.wk p1 p0) (Cell v.wk.wk p1 p0)))
def MatchAt (u v i : Tm m) : B m := .both (Keeps u v i) (Keeps v u i)
def Diff (v u i : Tm m) : B m :=
  .both (MatchAt v u i) (.some v (.both (Cell v.wk i.wk p0)
    (.some u.wk (.both (Cell u.wk.wk i.wk.wk p0) (.lt p1 p0)))))
def More (v u i : Tm m) : B m :=
  .both (Tip u i) (.both (MatchAt v u (.succ i))
    (.disj (.some v (Cell v.wk (.succ i.wk) p0)) (.both (Tip v i) (.lt v u))))
def Compare (v u : Tm m) : B m :=
  .some u (.disj (Diff v.wk u.wk p0) (More v.wk u.wk p0))
def tree (E : B 2) : B 2 :=
  .disj (.both (.neg (Walk E (.var 0))) (.disj (Walk E (.var 1)) (.lt (.var 0) (.var 1))))
    (.both (Walk E (.var 0)) (.both (Walk E (.var 1)) (Compare (.var 0) (.var 1))))

variable (E : B 2) (a : Ops N) (ρ : Fin m → N)

theorem readKeeps (u v i : Tm m) :
    (Keeps u v i).eval a ρ ↔ keeps a (u.eval a ρ) (v.eval a ρ) (i.eval a ρ) := by
  simp only [Keeps,keeps,readCell,B.eval_every,B.eval_imply,p0,p1,Tm.eval_wk,
    Tm.eval,cons_zero,cons_succ,allCells]

theorem readMatch (u v i : Tm m) :
    (MatchAt u v i).eval a ρ ↔ matchAt a (u.eval a ρ) (v.eval a ρ) (i.eval a ρ) := by
  simp only [MatchAt,matchAt,B.eval,readKeeps]

theorem readDiff (v u i : Tm m) :
    (Diff v u i).eval a ρ ↔ diff a (v.eval a ρ) (u.eval a ρ) (i.eval a ρ) := by
  simp only [Diff,diff,B.eval,readCell,readMatch,p0,p1,Tm.eval_wk,
    Tm.eval,cons_zero,cons_succ]
  exact and_congr_right fun _ => ⟨fun ⟨y,_,s,x,_,t,h⟩ => ⟨y,x,s,t,h⟩,
    fun ⟨y,x,s,t,h⟩ => ⟨y,s.1,s,x,t.1,t,h⟩⟩

theorem readMore (v u i : Tm m) :
    (More v u i).eval a ρ ↔ more a (v.eval a ρ) (u.eval a ρ) (i.eval a ρ) := by
  simp only [More,more,B.eval,readCell,readMatch,readTip,p0,Tm.eval_wk,Tm.eval,cons_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ Iff.rfl
  exact ⟨fun ⟨y,_,c⟩ => ⟨y,c⟩,fun ⟨y,c⟩ => ⟨y,c.1,c⟩⟩

theorem readCompare (v u : Tm m) : (Compare v u).eval a ρ ↔ cmp a (v.eval a ρ) (u.eval a ρ) := by
  simp only [Compare,cmp,B.eval,readDiff,readMore,p0,Tm.eval_wk,Tm.eval,cons_zero]

theorem readTree (v u : N) : (tree E).eval a (args v u) ↔ prior E a v u := by
  simp only [tree,prior,B.eval,readWalk,readCompare,Tm.eval]
  rfl

end Stratification.FiniteBounds.Browse
