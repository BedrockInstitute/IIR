module

public import IIR.Paths.Stages

@[expose] public section

set_option autoImplicit false

/-! Reading and transporting a prefix does not require any
path-building operation in the model. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR Stratification.FiniteBounds.Ribbon
variable {N : Type} {m : Nat} {a : Ops N} {E : B 2} {u v w i j x y n k d : N}

theorem tip.eq (p : tip a u i) (q : tip a u j) : i = j := by
  obtain ⟨_,_,_,m,rfl⟩ := p
  obtain ⟨_,_,_,l,rfl⟩ := q
  exact (m.same l).1

theorem tip.limit (p : tip a u i) : a.less i u := by
  obtain ⟨_,_,_,m,rfl⟩ := p
  exact m.key

theorem tip.present (p : tip a u n) (e : cell a u i x) : a.less i (a.succ n) := by
  obtain ⟨_,_,_,m,rfl⟩ := p
  obtain ⟨_,_,_,_,l,h,_⟩ := e
  rwa [(m.same l).1]

theorem path.scan (p : path E a u) (t : tip a u n) (h : a.less i (a.succ n)) :
    ∃ x, coherent E a u i x := by
  obtain ⟨_,_,r,g⟩ := p
  exact g i ((t.eq r) ▸ h)

theorem path.read (p : path E a u) (e : cell a u i x) : coherent E a u i x := by
  obtain ⟨_,_,t,g⟩ := p
  obtain ⟨_,r⟩ := g i (t.present e)
  rwa [r.2.1 x e]

theorem path.single (p : path E a u) (e : cell a u i x) (f : cell a u i y) :
    y = x := (p.read e).2.1 y f

theorem path.edge (p : path E a u) (e : cell a u i x) (f : cell a u (a.succ i) y) :
    header E a y x := (p.read e).2.2 y f

theorem matchAt.self (a : Ops N) (u i : N) : matchAt a u u i :=
  ⟨fun _ _ _ p => p, fun _ _ _ p => p⟩

theorem matchAt.symm (p : matchAt a v u i) : matchAt a u v i := ⟨p.2,p.1⟩

theorem matchAt.trans (p : matchAt a w v i) (q : matchAt a v u i) : matchAt a w u i :=
  ⟨fun l h z e => q.1 l h z (p.1 l h z e),fun l h z e => p.2 l h z (q.2 l h z e)⟩

theorem matchAt.limit (p : matchAt a v u i) (h : ∀ l, a.less l j → a.less l i) :
    matchAt a v u j :=
  ⟨fun l r => p.1 l (h l r),fun l r => p.2 l (h l r)⟩

theorem diff.first (p : diff a w v j) (q : matchAt a v u i) (h : a.less j i)
    (m : ∀ l, a.less l j → a.less l i) : diff a w u j := by
  obtain ⟨k,y,x,b,c,d⟩ := p
  exact ⟨k.trans (q.limit m),y,x,b,q.1 j h x c,d⟩

theorem diff.second (p : matchAt a w v i) (q : diff a v u j) (h : a.less j i)
    (m : ∀ l, a.less l j → a.less l i) : diff a w u j := by
  obtain ⟨k,y,x,b,c,d⟩ := q
  exact ⟨(p.limit m).trans k,y,x,p.2 j h y b,c,d⟩

end Stratification.FiniteBounds.Browse

/-! All unary predicates used below for separation and the
four number inductions are bounded in the ambient model. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Formula SetLogic.Seven.Graph
variable {D X : Type} {M : Model D} {w A : D} {s : Scope D X}
  {E : B 2} (f : Frame M w)
noncomputable section

theorem unDef (b : B 1) {P : Digits M w → Prop}
    (e : ∀ u, b.eval f.ops (cons u Fin.elim0) ↔ P u)
    {u : X → Digits M w} (p : s.available (fun x => (u x).val)) :
    Express M .bounded s (fun x => P (u x)) := by
  refine (f.test_def b (v := fun x => cons (u x) Fin.elim0) ?_).transport (fun _ => e _)
  intro i
  have : i = 0 := by omega
  subst i
  exact p

theorem triDef (b : B 3) {P : Digits M w → Digits M w → Digits M w → Prop}
    (e : ∀ u v i, b.eval f.ops (cons u (args v i)) ↔ P u v i)
    {u v i : X → Digits M w} (p : s.available (fun x => (u x).val))
    (q : s.available (fun x => (v x).val)) (r : s.available (fun x => (i x).val)) :
    Express M .bounded s (fun x => P (u x) (v x) (i x)) := by
  refine (f.test_def b (v := fun x => cons (u x) (args (v x) (i x))) ?_).transport
    (fun _ => e _ _ _)
  intro j
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact p
  · exact q
  · exact r

theorem pathDef {u : X → Digits M w} (p : s.available (fun x => (u x).val)) :
    Express M .bounded s (fun x => path E f.ops (u x)) :=
  unDef f (Walk E (.var 0)) (P := path E f.ops)
    (fun k => readWalk E f.ops (cons k Fin.elim0) (.var 0)) p

theorem cellDef {u i x : X → Digits M w} (p : s.available (fun z => (u z).val))
    (q : s.available (fun z => (i z).val)) (r : s.available (fun z => (x z).val)) :
    Express M .bounded s (fun z => cell f.ops (u z) (i z) (x z)) :=
  triDef f (Cell (.var 0) (.var 1) (.var 2)) (P := cell f.ops)
    (fun k l h => readCell f.ops (cons k (args l h)) (.var 0) (.var 1) (.var 2)) p q r

theorem matchDef {u v i : X → Digits M w} (p : s.available (fun z => (u z).val))
    (q : s.available (fun z => (v z).val)) (r : s.available (fun z => (i z).val)) :
    Express M .bounded s (fun z => matchAt f.ops (u z) (v z) (f.ops.succ (i z))) :=
  triDef f (MatchAt (.var 0) (.var 1) (.succ (.var 2)))
    (P := fun u v i => matchAt f.ops u v (f.ops.succ i))
    (fun k l h => readMatch f.ops (cons k (args l h)) (.var 0) (.var 1) (.succ (.var 2))) p q r

theorem diffDef {u v i : X → Digits M w} (p : s.available (fun z => (u z).val))
    (q : s.available (fun z => (v z).val)) (r : s.available (fun z => (i z).val)) :
    Express M .bounded s (fun z => diff f.ops (u z) (v z) (i z)) :=
  triDef f (Diff (.var 0) (.var 1) (.var 2)) (P := diff f.ops)
    (fun k l h => readDiff f.ops (cons k (args l h)) (.var 0) (.var 1) (.var 2)) p q r

theorem leDef {i j : X → Digits M w} (p : s.available (fun z => (i z).val))
    (q : s.available (fun z => (j z).val)) :
    Express M .bounded s (fun z => f.ops.less (i z) (f.ops.succ (j z))) := by
  refine (f.test_def (.lt (.var 0) (.succ (.var 1)) : B 2)
    (v := fun z => args (i z) (j z)) ?_).transport (fun _ => Iff.rfl)
  intro k
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl|rfl
  · exact p
  · exact q

end
end Stratification.FiniteBounds.Browse

/-! Closure above a given prefix depends on previously certified
differences before, or at, its final coordinate. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Formula SetLogic.Seven.Graph
variable {D X : Type} {M : Model D} {w A : D} {s : Scope D X}
  {E : B 2} (f : Frame M w)
noncomputable section

def front (E : B 2) (A : D) (p i : Digits M w) :=
  ∀ (q j : Digits M w), path E f.ops q → f.ops.less j (f.ops.succ i) →
    diff f.ops q p j → M.mem q.val A

def past (E : B 2) (A : D) (p i : Digits M w) :=
  ∀ r, path E f.ops r → matchAt f.ops r p (f.ops.succ i) → M.mem r.val A

def goal (E : B 2) (A : D) (x : Digits M w) :=
  ∀ p i, path E f.ops p → cell f.ops p i x → front f E A p i → past f E A p i

theorem frontDef {p i : X → Digits M w}
    (u : s.available (fun z => (p z).val)) (v : s.available (fun z => (i z).val)) :
    Express M .bounded s (fun z => front f E A (p z) (i z)) := by
  unfold front
  apply Express.ball
  apply Express.ball
  apply Express.imp
  · exact pathDef f (Scope.extend_prev _ (Scope.extend_last _ _))
  apply Express.imp
  · exact leDef f (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_prev _ v))
  apply Express.imp
  · exact diffDef f (Scope.extend_prev _ (Scope.extend_last _ _))
      (Scope.extend_prev _ (Scope.extend_prev _ u)) (Scope.extend_last _ _)
  · exact Express.mem (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.const _ _)

theorem pastDef {p i : X → Digits M w}
    (u : s.available (fun z => (p z).val)) (v : s.available (fun z => (i z).val)) :
    Express M .bounded s (fun z => past f E A (p z) (i z)) := by
  unfold past
  apply Express.ball
  apply Express.imp
  · exact pathDef f (Scope.extend_last _ _)
  apply Express.imp
  · exact matchDef f (Scope.extend_last _ _) (Scope.extend_prev _ u) (Scope.extend_prev _ v)
  · exact Express.mem (Scope.extend_last _ _) (Scope.const _ _)

theorem cut (E : B 2) (A : D) :
    ∃ Z, sub M.mem Z w ∧ ∀ x, M.mem x.val Z ↔ goal f E A x := by
  refine Express.sep (p := goal f E A) ?_ f.kp
  unfold goal
  apply Express.ball
  apply Express.ball
  apply Express.imp
  · exact pathDef f (Scope.extend_prev _ (Scope.extend_last _ _))
  apply Express.imp
  · exact cellDef f (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
      (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _)))
  apply Express.imp
  · exact frontDef f (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
  · exact pastDef f (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)

theorem invalidDef (E : B 2) (A : D) :
    Express M .bounded (Scope.one Subtype.val) (fun u => ¬ path E f.ops u → M.mem u.val A) := by
  apply Express.imp
  · exact (pathDef f (Scope.only _)).not
  · exact Express.mem (Scope.only _) (Scope.const _ _)

theorem aboveDef (E : B 2) (A : D) (p i : Digits M w) :
    Express M .bounded (Scope.one Subtype.val)
      (fun r => path E f.ops r → matchAt f.ops r p (f.ops.succ i) → M.mem r.val A) := by
  apply Express.imp
  · exact pathDef f (Scope.only _)
  apply Express.imp
  · exact matchDef f (Scope.only _) (Scope.const _ _) (Scope.const _ _)
  · exact Express.mem (Scope.only _) (Scope.const _ _)

theorem childrenDef (E : B 2) (A : D) (p i : Digits M w) :
    Express M .bounded (Scope.one Subtype.val)
      (fun y => ∀ r, path E f.ops r → matchAt f.ops r p (f.ops.succ i) →
        cell f.ops r (f.ops.succ i) y → M.mem r.val A) := by
  apply Express.ball
  apply Express.imp
  · exact pathDef f (Scope.extend_last _ _)
  apply Express.imp
  · exact matchDef f (Scope.extend_last _ _) (Scope.const _ _) (Scope.const _ _)
  apply Express.imp
  · exact cellDef f (Scope.extend_last _ _) (Scope.const _ _)
      (Scope.extend_prev _ (Scope.only _))
  · exact Express.mem (Scope.extend_last _ _) (Scope.const _ _)

theorem rootsDef (E : B 2) (A : D) :
    Express M .bounded (Scope.one Subtype.val)
      (fun x => ∀ p, path E f.ops p → cell f.ops p f.ops.zero x → M.mem p.val A) := by
  apply Express.ball
  apply Express.imp
  · exact pathDef f (Scope.extend_last _ _)
  apply Express.imp
  · exact cellDef f (Scope.extend_last _ _) (Scope.const _ _)
      (Scope.extend_prev _ (Scope.only _))
  · exact Express.mem (Scope.extend_last _ _) (Scope.const _ _)

end
end Stratification.FiniteBounds.Browse

/-! No sequence of external choices is used at a nonstandard
position. The induction hypothesis is cut out as a subset of the
model's own digits and reconsidered at every actual prefix. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Formula SetLogic.Seven.Graph
variable {D X : Type} {M : Model D} {w A : D} {s : Scope D X}
  {E : B 2} (f : Frame M w)
noncomputable section

def prog (E : B 2) (A : D) :=
  ∀ u : Digits M w, (∀ v, prior E f.ops v u → M.mem v.val A) → M.mem u.val A

theorem invalid (p : prog f E A) :
    ∀ u, ¬ path E f.ops u → M.mem u.val A := by
  apply (invalidDef f E A).on_digits f.kp
  intro u ih bad
  apply p
  rintro v (⟨q,vh⟩|⟨_,q,_⟩)
  · exact ih v (vh.resolve_left bad) q
  · exact (bad q).elim

theorem cross {p i x : Digits M w}
    (ih : ∀ y, header E f.ops y x → goal f E A y) (e : cell f.ops p i x)
    (h : front f E A p i) :
    ∀ y r, path E f.ops r → matchAt f.ops r p (f.ops.succ i) →
      cell f.ops r (f.ops.succ i) y → M.mem r.val A := by
  apply (childrenDef f E A p i).on_digits f.kp
  intro y smaller r walk share item
  have here : cell f.ops r i x := share.2 i (f.tools.lt_succ i) x e
  apply ih y (walk.edge here item) r (f.ops.succ i) walk item _ r walk (matchAt.self ..)
  intro q j pq hj gap
  rcases f.below.mp hj with l|rfl
  · exact h q j pq l (gap.first share l (fun _ k => f.tools.trans k l))
  · obtain ⟨b,z,t,zp,tp,lt⟩ := gap
    rw [walk.single item tp] at lt
    exact smaller z lt q pq (b.trans share) zp

theorem terminal {p i x : Digits M w}
    (step : prog f E A) (ih : ∀ y, header E f.ops y x → goal f E A y)
    (e : cell f.ops p i x) (h : front f E A p i) : past f E A p i := by
  have extend := cross f ih e h
  apply (aboveDef f E A p i).on_digits f.kp
  intro r smaller walk share
  have here := share.2 i (f.tools.lt_succ i) x e
  by_cases done : M.mem r.val A
  · exact done
  have finish : ∀ j, tip f.ops r j → i = j := by
    intro j jr
    rcases f.below.mp (jr.present here) with l|l
    · obtain ⟨z,g⟩ := walk.scan jr (f.tools.lift l)
      exact (done (extend z r walk share g.1)).elim
    · exact l
  apply step
  rintro q (⟨bad,_⟩|⟨pq,_,j,_,d⟩)
  · exact invalid f step q bad
  · rcases d with gap|⟨jr,b,m⟩
    · obtain ⟨n,_,tn,_⟩ := walk
      obtain rfl := finish n tn
      have l := tn.present gap.2.choose_spec.choose_spec.2.1
      exact h q j pq l (gap.first share l (fun _ k => f.tools.trans k l))
    · obtain rfl := finish j jr
      rcases m with ⟨y,cy⟩|⟨_,lt⟩
      · exact extend y q pq (b.trans share) cy
      · exact smaller q lt pq (b.trans share)

theorem internal (h : SetInduction M w (header E f.ops)) :
    SetInduction M w (prior E f.ops) := by
  intro A _ step
  obtain ⟨Z,s,l⟩ := cut f E A
  have complete : ∀ x : Digits M w, M.mem x.val Z := by
    apply h Z s
    intro x ih
    apply (l x).mpr
    intro p i _ e t
    exact terminal f step (fun y d => (l y).mp (ih y d)) e t
  have roots : ∀ x p, path E f.ops p → cell f.ops p f.ops.zero x → M.mem p.val A := by
    apply (rootsDef f E A).on_digits f.kp
    intro x smaller p walk entry
    apply (l x).mp (complete x) p f.ops.zero walk entry _ p walk (matchAt.self ..)
    intro q j pq bj gap
    have z : j = f.ops.zero := (f.below.mp bj).resolve_left (f.tools.least j)
    subst j
    obtain ⟨_,y,t,r,u,h⟩ := gap
    rw [walk.single entry u] at h
    exact smaller y h q pq r
  intro p
  by_cases ok : path E f.ops p
  · obtain ⟨n,_,t,v⟩ := ok
    have g : f.ops.less f.ops.zero (f.ops.succ n) :=
      f.below.mpr ((f.tools.linear f.ops.zero n).imp_right fun z => z.resolve_right (f.tools.least n))
    obtain ⟨x,r⟩ := v f.ops.zero g
    exact roots x p ⟨n,t.limit,t,v⟩ r.1
  · exact invalid f step p ok

end
end Stratification.FiniteBounds.Browse

/-! Internal conversion of a provable relation with a bounded test
to the order of nonempty finite descending walks. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Formula SetLogic.Seven.Graph
variable {D X : Type} {M : Model D} {w A : D} {s : Scope D X}
  {E : B 2} (f : Frame M w)
noncomputable section

def code (E : B 2) := Algebra.compile (tree E)

theorem actual (E : B 2) (v u : Nat) :
    PR.holds (code E) v u ↔ prior E usual v u :=
  (Algebra.eval_compile (tree E) (args v u)).trans (readTree E usual v u)

theorem realize (h : SetInduction M w (f.arithmetic.rel (Algebra.compile E))) :
    SetInduction M w (f.arithmetic.rel (code E)) := by
  have p : SetInduction M w (header E f.ops) := by
    intro X s r
    apply h X s
    intro i ih
    exact r i fun j l => ih j ((f.test_ok E _).mpr l)
  intro X s r
  apply internal f p X s
  intro i ih
  exact r i fun j l => ih j ((readTree E f.ops _ _).mp ((f.test_ok (tree E) _).mp l))

theorem convert {C : F 0} (a : SetLogic.Pure C)
    (p : Provable (Increment.theory C) (PR.WF (Algebra.compile E))) :
    Provable (Increment.theory C) (PR.WF (code E)) := by
  apply Ribbon.derive a _
  intro D M w f g
  letI : Nonempty D := f.kp.nonempty
  exact realize f ((wf_arithmetic f.kp f.ext _).mp (SetLogic.sound g p) w f)

end
end Stratification.FiniteBounds.Browse
