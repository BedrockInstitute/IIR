module

public import IIR.Judgments.Contradiction

@[expose] public section

set_option autoImplicit false

/-! A column is a program number. Its row at x consists of
all dates d, with 0 as the chosen representative.
Uniqueness is tested in the relation itself even in nonstandard frames. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.Test SetLogic.Line
variable {N : Type} {m : Nat} {a : Ops N} {k x t u l y d : N}

structure Tag (a : Ops N) (k x t u : N) : Prop where
  code : u = a.join k (a.join x t)
  key : a.less k u
  pos : a.less x u
  cost : a.less t u
  only : Line.unique a k x t u

theorem Tag.same (p : Tag a k x t u) (q : Tag a l y d u) : k = l ∧ x = y ∧ t = d :=
  q.only k p.key x p.pos t p.cost p.code

def row (k x t : Nat) := joinNat k (joinNat x t)
def ref (k x : Nat) := row k x 0

theorem indexed (k x t : Nat) : Tag usual k x t (row k x t) := by
  have big := join_right k (joinNat x t)
  refine ⟨rfl,join_left _ _,Nat.lt_trans (join_left _ _) big,
    Nat.lt_trans (join_right _ _) big,?_⟩
  intro i _ j _ s _ eq
  obtain ⟨ei,ej⟩ := join_inj eq.symm
  exact ⟨ei,join_inj ej⟩

theorem one {k x t l y d : Nat} (eq : row k x t = row l y d) :
    k = l ∧ x = y ∧ t = d := by
  obtain ⟨a,b⟩ := join_inj eq
  exact ⟨a,join_inj b⟩

def Form (k x t u : Tm m) : B m :=
  .both (.eq u (.join k (.join x t))) (.both (.lt k u) (.both (.lt x u)
    (.both (.lt t u) (Unique k x t u))))

def Tagged : B 4 := Form (.var 0) (.var 1) (.var 2) (.var 3)

def find (u : Tm m) (p : B (m+3)) : B m :=
  ex3 u (.both (Form p2 p1 p0 u.wk.wk.wk) p)

variable (a : Ops N) (v : Fin m → N)

theorem readForm (k x t u : Tm m) :
    (Form k x t u).eval a v ↔
      Tag a (k.eval a v) (x.eval a v) (t.eval a v) (u.eval a v) := by
  simp only [Form,eval_Unique,B.eval,Tm.eval]
  exact ⟨fun ⟨p,q,r,s,t⟩ => ⟨p,q,r,s,t⟩,fun ⟨p,q,r,s,t⟩ => ⟨p,q,r,s,t⟩⟩

theorem readTag (k x t u : N) :
    Tagged.eval a (args4 k x t u) ↔ Tag a k x t u :=
  readForm a (args4 k x t u) (.var 0) (.var 1) (.var 2) (.var 3)

theorem readFind (u : Tm m) (p : B (m+3)) :
    (find u p).eval a v ↔
      ∃ k x t, Tag a k x t (u.eval a v) ∧ p.eval a (cons t (cons x (cons k v))) := by
  simp only [find,eval_ex3,B.eval,readForm,p0,p1,p2,Tm.eval_wk,Tm.eval,cons_zero,cons_succ]
  exact ⟨fun ⟨k,_,x,_,t,_,p,h⟩ => ⟨k,x,t,p,h⟩,
    fun ⟨k,x,t,p,h⟩ => ⟨k,p.key,x,p.pos,t,p.cost,p,h⟩⟩

end Stratification.FiniteBounds.Ribbon

/-! A licensed edge is witnessed by its actual date on the lower row.
All rows can return to date zero. Every row can also accept new moves. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.Test SetLogic.Line
variable {N : Type} {m : Nat} (H : B 2) (E : B 4) (a : Ops N)

def through (k y d l x t : N) :=
  k = l ∧ ((d = a.zero ∧ t ≠ a.zero ∧ y = x) ∨
    d ≠ a.zero ∧ header H a k d ∧ ∃ b, a.less b d ∧ edge E a k b y x)

def previous (u v : N) :=
  ∃ k y d l x t,
    Tag a k y d u ∧ Tag a l x t v ∧ through H E a k y d l x t

def Through (k y d l x t : Tm m) : B m :=
  .both (.eq k l)
    (.disj (.both (.eq d .zero) (.both (.neg (.eq t .zero)) (.eq y x)))
      (.both (.neg (.eq d .zero)) (.both (SetLogic.Line.Head H k d)
        (.some d (Edge E k.wk p0 y.wk x.wk)))))

def Target (k y d v : Tm m) : B m :=
  find v (Through H E k.wk.wk.wk y.wk.wk.wk d.wk.wk.wk p2 p1 p0)

def TestPair (u v : Tm m) : B m :=
  find u (Target H E p2 p1 p0 v.wk.wk.wk)

def Graph : B 2 := TestPair H E (.var 0) (.var 1)

variable (ρ : Fin m → N)

theorem readThrough (k y d l x t : Tm m) :
    (Through H E k y d l x t).eval a ρ ↔ through H E a
      (k.eval a ρ) (y.eval a ρ) (d.eval a ρ) (l.eval a ρ) (x.eval a ρ) (t.eval a ρ) := by
  simp only [Through,through,Ne,eval_Head,eval_Edge,p0,Tm.eval_wk,B.eval,Tm.eval,cons_zero]

theorem readTarget (k y d v : Tm m) :
    (Target H E k y d v).eval a ρ ↔ ∃ l x t, Tag a l x t (v.eval a ρ) ∧
      through H E a (k.eval a ρ) (y.eval a ρ) (d.eval a ρ) l x t := by
  simp only [Target,readFind,readThrough,p2,p1,p0,Tm.eval_wk,Tm.eval,cons_zero,cons_succ]

theorem readPair (u v : Tm m) :
    (TestPair H E u v).eval a ρ ↔ previous H E a (u.eval a ρ) (v.eval a ρ) := by
  simp only [TestPair,readFind,readTarget,p0,p1,p2,Tm.eval_wk,Tm.eval,cons_zero,cons_succ,previous]
  exact ⟨fun ⟨k,y,d,r,l,x,t,s,u⟩ => ⟨k,y,d,l,x,t,r,s,u⟩,
    fun ⟨k,y,d,l,x,t,r,s,u⟩ => ⟨k,y,d,r,l,x,t,s,u⟩⟩

theorem readGraph (u v : N) : (Graph H E).eval a (PR.args u v) ↔ previous H E a u v :=
  readPair H E a (PR.args u v) (.var 0) (.var 1)

end Stratification.FiniteBounds.Ribbon

/-! The internal domain of digits may be nonstandard. A progressive
set is restricted to a column by bounded separation. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.Seven.Graph SetLogic.Formula SetLogic.PR SetLogic.Test SetLogic.Line
variable {D X : Type} {M : Model D} {w A : D} {s : Scope D X}
  {H : B 2} {E : B 4}
variable (f : Frame M w)
noncomputable section

theorem definable {k i d u : X → Digits M w}
    (p : s.available (fun x => (k x).val)) (q : s.available (fun x => (i x).val))
    (r : s.available (fun x => (d x).val)) (a : s.available (fun x => (u x).val)) :
    Express M .bounded s (fun x => Tag f.ops (k x) (i x) (d x) (u x)) := by
  refine (f.test_def Tagged (v := fun x => args4 (k x) (i x) (d x) (u x)) ?_).transport
    (fun _ => readTag f.ops _ _ _ _)
  intro j
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact p
  · exact q
  · exact r
  · exact a

def Full (A : D) (k i : Digits M w) :=
  ∀ (u d : Digits M w), Tag f.ops k i d u → M.mem u.val A

theorem completeDef {k i : X → Digits M w}
    (p : s.available (fun x => (k x).val)) (q : s.available (fun x => (i x).val)) :
    Express M .bounded s (fun x => Full f A (k x) (i x)) := by
  unfold Full
  apply Express.ball
  apply Express.ball
  apply Express.imp
  · apply definable
    · exact Scope.extend_prev _ (Scope.extend_prev _ p)
    · exact Scope.extend_prev _ (Scope.extend_prev _ q)
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
  · exact Express.mem (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.const _ _)

theorem split (A : D) (k : Digits M w) :
    ∃ Y, sub M.mem Y w ∧ ∀ i, M.mem i.val Y ↔ Full f A k i :=
  (completeDef f (Scope.const _ _) (Scope.only _)).sep f.kp

def Progressive (H : B 2) (E : B 4) (A : D) :=
  ∀ x : Digits M w, (∀ y, previous H E f.ops y x → M.mem y.val A) → M.mem x.val A

theorem settle (p : Progressive f H E A) (k i : Digits M w)
    (h : ∀ y d, header H f.ops k d → (∃ b, edge E f.ops k b y i) → Full f A k y) :
    Full f A k i := by
  have first : ∀ u, Tag f.ops k i f.ops.zero u → M.mem u.val A := by
    intro u t
    apply p
    rintro v ⟨j,y,d,l,x,s,q,r,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := t.same r
    rcases e with ⟨rfl,⟨_,falsum,_⟩|⟨_,g,b,_,z⟩⟩
    · exact False.elim (falsum rfl)
    · exact h y d g ⟨b,z⟩ v d q
  intro u t tu
  apply p
  rintro v ⟨j,y,d,l,x,s,q,r,e⟩
  obtain ⟨rfl,rfl,rfl⟩ := tu.same r
  rcases e with ⟨rfl,⟨rfl,_,rfl⟩|⟨_,g,b,_,z⟩⟩
  · exact first v q
  · exact h y d g ⟨b,z⟩ v d q

theorem each (a : f.Pays H E) (p : Progressive f H E A) (k i : Digits M w) :
    Full f A k i := by
  apply settle f p
  intro y d license _
  obtain ⟨Y,subY,read⟩ := split f A k
  apply (read y).mp
  apply a k d license Y subY
  intro j ih
  exact (read j).mpr (settle f p k j fun l _ _ step => (read l).mp (ih l step))

theorem valid (a : f.Pays H E) : SetInduction M w (previous H E f.ops) := by
  intro A _ p x
  apply p
  rintro v ⟨k,y,d,_,_,_,q,_⟩
  exact each f a p k y v d q

theorem certify (a : f.Pays H E) :
    SetInduction M w (f.arithmetic.rel (Algebra.compile (Graph H E))) := by
  intro A s p
  apply valid f a A s
  intro u ih
  apply p
  intro v e
  exact ih _ ((readGraph H E f.ops v u).mp ((f.test_ok (Graph H E) _).mp e))

end
end Stratification.FiniteBounds.Ribbon

/-! The new origin dominates every representative. The validity
argument works even when the operations have not been identified
with the standard natural number operations. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.Seven.Graph SetLogic.Formula SetLogic.PR SetLogic.Test SetLogic.Line
variable {D N : Type} {M : Model D} {w : D} (H : B 2) (E : B 4)

def StrictRoot (a : Ops N) (u v : N) :=
  u ≠ a.zero ∧ (v = a.zero ∨ previous H E a u v)

def Root : B 2 :=
  .both (.neg (.eq (.var 0) .zero)) (.disj (.eq (.var 1) .zero) (Graph H E))

theorem readRoot (a : Ops N) (u v : N) :
    (Root H E).eval a (PR.args u v) ↔ StrictRoot H E a u v :=
  and_congr Iff.rfl (or_congr Iff.rfl (readGraph H E a u v))

variable {H E} (f : Frame M w)

theorem augmented (A : D) :
    Express M .bounded (Scope.one Subtype.val)
      (fun u : Digits M w => u ≠ f.ops.zero → M.mem u.val A) := by
  apply Express.imp
  · apply Express.not
    exact Named.equal (Named.of_var f.ext (Scope.only _)) (Named.fixed f.ext _)
  · exact Express.mem (Scope.only _) (Scope.const _ _)

theorem rooted (a : f.Pays H E) : SetInduction M w (StrictRoot H E f.ops) := by
  intro A _ pr
  obtain ⟨Y,sy,e⟩ := (augmented f A).sep f.kp
  have h : ∀ u : Digits M w, M.mem u.val Y := by
    apply valid f a Y sy
    intro u ih
    apply (e u).mpr
    intro n
    apply pr
    rintro v ⟨q,z|step⟩
    · exact False.elim (n z)
    · exact (e v).mp (ih v step) q
  exact fun x => pr x fun y e' => (e y).mp (h y) e'.1

theorem well (a : f.Pays H E) :
    SetInduction M w (f.arithmetic.rel (Algebra.compile (Root H E))) := by
  intro A s p
  apply rooted f a A s
  intro u ih
  apply p
  intro v e
  exact ih _ ((readRoot H E f.ops v u).mp ((f.test_ok (Root H E) _).mp e))

open SetLogic.Uniform
def master (C : F 0) := Algebra.compile (Root (Increment.approval C) actionEdge)

theorem view (C : F 0) (u v : Nat) :
    PR.holds (master C) u v ↔ StrictRoot (Increment.approval C) actionEdge usual u v :=
  (Algebra.eval_compile _ _).trans (readRoot _ _ _ _ _)

theorem above {C : F 0} (a : SetLogic.Pure C) :
    Provable (Increment.theory (Increment.next C)) (PR.WF (master C)) :=
  Increment.in_theory (Increment.pure_next a) _
    (fun h v => well h (Increment.funds h a v))

end Stratification.FiniteBounds.Ribbon
