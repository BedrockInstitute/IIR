module

public import IIR.Upper.Accessibility

@[expose] public section

set_option autoImplicit false

/-! Construct a rank table using the actual primitive recursive relation on internal
numbers. Its definition also covers nonstandard inputs of the model. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

theorem check {R : A → A → Prop} (p : Basic v R) : Check v (required R) := by
  intro X s P i e l
  unfold required
  apply Seen.all
  exact (((p.any s).down.use (Seen.new ..)).use l.down).imp (e.down.use (Seen.new ..))

theorem ask {R : A → A → Prop} (p : Basic v R) (x : A) :
    Arithmetic.Select v (fun y P => R y x → P y) := by
  intro X s P i e l
  exact (((p.any s).use e).use (.fixed ..)).imp (l.use e)

variable {R : Digits M w → Digits M w → Prop} (f : Frame M w)
variable (t : Transitive M d) (h : M.mem w d) (k : KPRules (onDomain M d))

include f

theorem real (q : PR 2) : Basic (actual f) (f.arithmetic.rel q) := by
  apply seen2
  intro X s x y i j
  exact Counting.visible_order f q i j

theorem inside (q : PR 2) (u : Frame (onDomain M d) ⟨w,h⟩) :
    Basic (within f t h u) (f.arithmetic.rel q) := by
  apply seen2
  intro X s x y i j
  refine ⟨(Named.equal (s := s) (w := ⟨w,h⟩)
    (p := fun z => u.arithmetic.apply₂ q (down t h (x z)) (down t h (y z)))
    (q := fun _ => down t h f.arithmetic.zero)
    (u.name₂ q (p := down t h ∘ x) (r := down t h ∘ y) i.ok j.ok) (Named.fixed u.ext (down t h f.arithmetic.zero))).transport ?_⟩
  intro z
  have a := sameRun f u t q (PR.args (x z) (y z))
  rw [args_down] at a
  change u.arithmetic.run q (PR.args (down t h (x z)) (down t h (y z))) = _ ↔ _
  rw [a,(down_inj t).eq_iff]
  rfl

theorem pointBook (b : Basic (actual f) R) (e : Origin.Ordinal M a) :
    ∃ p : Book M w R, ∀ x, p.ready x ↔ U M (required R) a x := by
  have v : Bounded M w (required R) := parent f (check b)
  obtain ⟨T,r⟩ := v.ranks f e
  let p : Book M w R := {
    bound := a
    node := fun i x => Point M T x i
    bounded := fun i x g => ((r.point f v).mp g).1
    visible := fun {_ _ _ _} h u => (pointE f.ext T h u).pure
    next := fun i x g y k => (r.earlier f v e g).mp (((r.point f v).mp g).2.new y k) }
  exact ⟨p,fun _ => (r.total f v e).symm⟩

end
end Access

end IIR

/-! Obtain both a progressive set available in the ambient domain and strictly
decreasing ranks, without specifying an external well-order. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

variable {R : Digits M w → Digits M w → Prop} (f : Frame M w)
variable (t : Transitive M d) (h : M.mem w d) (k : KPRules (onDomain M d))

def Settled (R : A → A → Prop) (G : A → Prop) := ∀ x, required R G x → G x

include f
theorem available (q : PR 2) (t : Transitive M d) (h : M.mem w d)
    (k : KPRules (onDomain M d)) :
    ∃ p : Book M w (f.arithmetic.rel q),
      Basic (actual f) p.ready ∧ Settled (f.arithmetic.rel q) p.ready := by
  let R := f.arithmetic.rel q
  let a := height f d
  have b := real f q
  have e := ordinal_height f t
  have u := inside f t h q (localFrame t h f k)
  have v : Bounded M w (required R) := parent f (check b)
  obtain ⟨p,g⟩ := pointBook f b e
  have same : p.ready = U M (required R) a := funext fun x => propext (g x)
  refine ⟨p,?_⟩
  rw [same]
  refine ⟨Seen.table (actual f) (v.within f e (Scope.const _ a) (fun _ => .inr rfl)),?_⟩
  exact close f t h k v (child f t h _ (check u)) (fun x => subject f t h _ (ask u x))

end
end Access

end IIR

/-! The object accessibility tree has a numerical field, a family of actual
predecessors and a terminal field carrying the original index. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Table Counting Write Realize
variable {n d₀ : Nat} {e x y z : A}

def origin (m : Machine A) (d : Nat) (e : A) (q : PR 2) : Key A :=
  ⟨m.succ m.zero,numberCode m d e,
    argAt m (numberCode m d e) (bundle m d e (Counting.node q))⟩

def endField (m : Machine A) (d : Nat) (e : A) (t : Write.Term) :=
  bundle m d e (fun _ => acc.stop t (star 0))

def branchAt (m : Machine A) (d : Nat) (e : A) (q : PR 2) (t : Write.Term) :=
  recAt m (earlierCode m d e q t) (projection m d e q t) (endField m d e t)

variable (h : m.Exact)
include h

theorem eval_end (d : Nat) (e x u : A) :
    m.ap (endField m (d+1) (m.pair e x) (bound d)) u =
      some (stopAt m x m.zero) := by
  rw [endField,bundle_run _ _ _ _ h]
  simp only [acc,Write.Params.stop,Write.Params.tag,Write.Params.atIndex,Write.star,Realize.star,
    Ordinary.eval_app h,Ordinary.eval_const,code,stop,eval_numbers h,bundle_eval,call_first,
    drop_index,drop_output,stop_index,stop_end h,Ordinary.eval_older h (Nat.lt_succ_self d),
    Ordinary.eval_bound]

theorem eval_node (d : Nat) (e x : A) (q : PR 2) :
    m.ap (bundle m d e (Counting.node q)) x =
      some (branchAt m (d+1) (m.pair e x) q (bound d)) := by
  rw [bundle_run _ _ _ _ h]
  simp only [Counting.node,acc,Write.Params.recField,Write.Params.tag,Write.Params.atIndex,
    Ordinary.eval_app h,Ordinary.eval_const,code,recField,eval_numbers h,eval_earlier h,
    bundle_eval,call_first,drop_index,drop_output,rec_at,rec_index,rec_end h]
  rfl

theorem eval_tree (d : Nat) (e : A) (q : PR 2) :
    Ordinary.Eval m d e (tree q) = some (origin m d e q).root := by
  simp only [tree,acc,Write.Params.arg,Write.Params.tag,Write.Params.atIndex,
    Ordinary.eval_app h,Ordinary.eval_const,code,arg,eval_numbers h,bundle_eval,call_first,
    drop_index,drop_output,arg_at,arg_end h]
  rfl

theorem eval_point {t : Write.Term} (q : PR 2)
    (g : Ordinary.Eval m d₀ e t = some x) :
    Ordinary.Eval m d₀ e (atPoint q t) = some ((origin m d₀ e q).type m x) := by
  rw [atPoint,Write.Params.family,Write.Params.tag]
  simp only [acc,Write.Params.atIndex,Ordinary.eval_app h,Ordinary.eval_const,code,
    eval_tree h,eval_numbers h,bundle_eval,g,call_first,markedFam_index,
    markedFam_output,markedFam_signature h,fam_end h]
  rfl

end
end Access

end IIR

/-! Check the payload in three places. For the recursive field it suffices to supply
an actual branch argument for each genuine predecessor. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Table
variable {T S G : Predicate A} {N R : Relation A} {p : Key A}
variable {x y z u i j l r b a o k t : A}

def Good (N : Relation A) (G : Predicate A) (z : A) := ∀ i, N i z → G i

def Lists (m : Machine A) (T : Predicate A) (N R : Relation A) (a j i : A) :=
  ∀ k, R k i → ∃ y u, N k y ∧ Q m T a u u ∧ m.ap j u = some y

def certifies (m : Machine A) (T : Predicate A) (N R : Relation A)
    (G : Predicate A) (p : Key A) : Table.Motive A where
  visit _ := True
  payload t z _ _ :=
    (t = p.root → Good N G z) ∧
    (∀ y, t = stopAt m y m.zero → Q m T p.index y z) ∧
    (∀ a j b x i, t = recAt m a j b → N i x → Lists m T N R a j i →
      (∀ u, m.ap b u = some (stopAt m x m.zero)) → Good N G z)
  atNode z _ _ := Good N G z

theorem good_visible {X : Type} {s : Scope D X} {z : X → A}
    (h : Basic v N) (p : Basic v G) (a : Seen v s z) :
    Seen v s (fun x => Good N G (z x)) := by
  unfold Good
  apply Seen.all
  exact (((h.any s).down.use (Seen.new ..)).use a.down).imp
    ((p.any s).down.use (Seen.new ..))

theorem lists_visible {X : Type} {s : Scope D X} {a j i : X → A}
    (e : Basic v T) (h : Basic v N) (q : Basic v R)
    (l : Seen v s a) (r : Seen v s j) (t : Seen v s i) :
    Seen v s (fun x => Lists m T N R (a x) (j x) (i x)) := by
  unfold Lists
  have u := e.any s
  apply Seen.all
  refine ((((q.any s).down.use (Seen.new ..)).use t.down).imp ?_)
  apply Seen.ex
  have a₀ := ((h.any s).down.down.use (Seen.new ..).down).use (Seen.new ..)
  apply Seen.ex
  exact a₀.down.and ((u.down.down.down.rel l.down.down.down (Seen.new ..) (Seen.new ..)).and
    (r.down.down.down.act (Seen.new ..) (Seen.new ..).down))

theorem visible (e : Basic v T) (h : Basic v N) (q : Basic v R) (u : Basic v G) (p : Key A) :
    MotiveOK v (certifies m T N R G p) := by
  refine ⟨?_,?_,?_⟩
  · apply seen1
    intro X s a _
    exact Seen.truth ..
  · apply seen4
    intro X s a b c d t z _ _
    have k := e.any s
    have n := h.any s
    simp only [certifies,stopAt,recAt,Table.mark]
    repeat' first | apply good_visible h u | apply lists_visible e h q
                  | apply Seen.rel | arithmetic_fact | apply Seen.use
  apply seen3
  intro X s a b c o _ _
  exact good_visible h u o

end
end Access

end IIR

/-! Reading the tree requires only its actual signature, uniqueness of the represented
number and an argument for each genuine predecessor. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Table
variable {T S G : Predicate A} {N R : Relation A} {p : Key A}
variable {x y z u i j l r b a o k t : A}

structure Fits (m : Machine A) (T : Predicate A) (N R : Relation A) (p : Key A) : Prop where
  unique : ∀ {i j x}, N i x → N j x → i = j
  index : Q m T p.index = Counting.Same N
  form : ∃ b, p.root = argAt m p.index b ∧
    ∀ x i, N i x → ∃ a j c, m.ap b x = some (recAt m a j c) ∧
      Lists m T N R a j i ∧ ∀ u, m.ap c u = some (stopAt m x m.zero)

theorem lastField (d : Extends m S T) (v : PayStep m S p (stopAt m i o) z x y) :
    Q m T p.index i z := by
  rcases v with ⟨u,w,e,k,_⟩|⟨u,w,s,f,t,_,_,e,_⟩
  · obtain ⟨rfl,rfl⟩ := (show i = u ∧ o = w by simpa [stopAt,markEq,pairEq] using e)
    exact d.grows k
  simp [Field,stopAt,argAt,recAt,markEq] at e

theorem recursiveField (v : PayStep m S p (recAt m a j b) z x y) :
    Has m S a ∧ ∃ f g u w t, Many m S (Node m S p) a j f g ∧
      m.ap b (Realize.V m p.root f) = some t ∧ Pay m S p t z u w := by
  rcases v with ⟨u,w,e,_⟩|⟨f,g,u,w,t,_,_,e,k⟩
  · simp [stopAt,recAt,markEq] at e
  simp [Field,argAt,recAt,markEq,pairEq,and_assoc] at e
  exact ⟨e.1,f,g,u,w,t,e.2.1,e.2.2,k⟩

theorem ordinaryField (v : PayStep m S p (argAt m a b) z x y) :
    ∃ f g u w t, Q m S a f g ∧ m.ap b f = some t ∧ Pay m S p t z u w := by
  rcases v with ⟨u,w,e,_⟩|⟨f,g,u,w,t,_,_,e,k⟩
  · simp [stopAt,argAt,markEq] at e
  simp [Field,argAt,recAt,markEq,pairEq,and_assoc] at e
  exact ⟨f,g,u,w,t,e.2.1,e.2.2,k⟩

end
end Access

end IIR

/-! Transfer sufficiency from the final table to an earlier one through the actual
branch domain. This places all constructed nodes in a given progressive set. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Table
variable {T S G : Predicate A} {N R : Relation A} {p : Key A}
variable {x y z u i j l r b a o k t : A}

namespace Fits
variable (c : Fits m T N R p) (d : Extends m S T)
variable (ih : Covers m S p (certifies m T N R G p))
include c

theorem change (e : Q m T p.index x z) (u : Good N G x) : Good N G z := by
  rw [c.index] at e
  obtain ⟨i,b,h⟩ := e
  intro j t
  exact c.unique h t ▸ u _ b

include d ih

theorem move (v : NodeStep m S p z x y) : Good N G z := by
  rcases v with e|e|⟨u,e,_⟩|⟨u,w,e⟩
  · exact (ih.2.1 _ _ _ _ e).1 rfl
  · exact ih.2.2 _ _ _ e
  · exact ih.2.2 _ _ _ e
  exact c.change (d.grows w) (ih.2.2 _ _ _ e)

theorem take (v : PayStep m S p p.root z x y) : Good N G z := by
  obtain ⟨b,k,q⟩ := c.form
  rw [k] at v
  obtain ⟨f,g,u,w,t,l,e,r⟩ := ordinaryField v
  have a : Q m T p.index f g := d.grows l
  rw [c.index] at a
  obtain ⟨i,h,_⟩ := a
  obtain ⟨a,j,b',e',s,w'⟩ := q _ _ h
  exact (ih.2.1 _ _ _ _ r).2.2 _ _ _ _ _ (Option.some.inj (e.symm.trans e')) h s w'

theorem lower (s : Settled R G) (v : PayStep m S p (recAt m a j b) z u y)
    (n : N i x) (l : Lists m T N R a j i) (endAt : ∀ w, m.ap b w = some (stopAt m x m.zero)) :
    Good N G z := by
  obtain ⟨h,f,g,u',w,t,q,e,r⟩ := recursiveField v
  have endEq := Option.some.inj (e.symm.trans (endAt _))
  refine c.change (G := G) ((ih.2.1 _ _ _ _ r).2.1 x endEq) ?_
  intro k a'
  obtain rfl := c.unique n a'
  apply s i
  intro p' lt
  obtain ⟨y',o,b',i,j₁⟩ := l _ lt
  rw [← (d.stable h).2] at i
  obtain ⟨z',j₂,v₁,v₂,_,_,k⟩ := q _ _ i
  obtain rfl := Option.some.inj (j₂.symm.trans j₁)
  exact ih.2.2 _ _ _ k _ b'

theorem step (s : Settled R G) :
    Needed m S p (certifies m T N R G p) := by
  refine ⟨fun _ _ => True.intro,?_,fun _ _ _ => c.move d ih⟩
  intro l z x y v
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact c.take d ih v
  · rintro u rfl
    exact lastField d v
  rintro a j b u i rfl n g q
  exact c.lower d ih s v n g q
end Fits

end
end Access

end IIR

/-! Every genuine primitive recursive predecessor can be queried in the original
inductive family. Progressivity therefore covers the indices of all nodes. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Counting Write Table
variable {T G : Predicate (Digits M w)} {n d₀ : Nat}
variable {e x y z i j : Digits M w} {f : Frame M w}
variable (s : Series (machine f) (rules (machine f)) n T)

include s
theorem fits (q : PR 2) (d : Nat) (e : Digits M w) :
    Fits (machine f) T (Num f) (f.arithmetic.rel q) (origin (machine f) d e q) := by
  refine ⟨fun {_ _ _} => num_unique f,number_relation s d e,_,rfl,?_⟩
  intro x i h
  have ex : (machine f).Exact := exactMachine f
  refine ⟨_,_,_,eval_node ex d e x q,?_,eval_end ex d e x⟩
  intro j g
  obtain ⟨u,t,l⟩ := issue_prior g
  have a := earlier_read s q (constant_rep (Schema.Present.last (e := e) (d := d) ex) h)
  exact ⟨_,_,t,a.2.symm ▸ l,run_projection ex ..⟩

theorem cover (q : PR 2) (v : Basic (actual f) G)
    (u : Settled (f.arithmetic.rel q) G) (p : Num f i z)
    (a : Node (machine f) T (origin (machine f) d₀ e q) z x y) : G i := by
  have h := visible s.basic (num_basic f) (real f q) v (origin (machine f) d₀ e q)
  have c := fits s q d₀ e
  have t := jointly s h (fun _ g k => c.step g k u)
  exact t.2.2 _ _ _ a i p

end
end Access

end IIR
