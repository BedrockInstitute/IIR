module

public import IIR.Upper.Collection

@[expose] public section

set_option autoImplicit false

/-! The justification for first issuing an ordinary code survives extension of the
table. No assumption is made that every carrier already has a code. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable (m : Machine A) (T : Predicate A)

structure Ordinary : Prop where
  unit : Has m T (pt m) → Q m T (pt m) = Apart m.zero
  bit : Has m T (two m) → Q m T (two m) = Boolean m
  product : ∀ a b, Has m T (arrow m a b) → Ready m T a b ∧ Q m T (arrow m a b) = Pi m T a b
  sigma : ∀ a b, Has m T (sum m a b) → Ready m T a b ∧ Q m T (sum m a b) = Sigma m T a b
  identity : ∀ a x y, Has m T (path m a x y) →
    Has m T a ∧ Q m T a x x ∧ Q m T a y y ∧
    Q m T (path m a x y) = Identity m T a x y

/-- Finding a preceding witness table for each issued code other than a universe code
suffices to transfer all five criteria for ordinary codes. -/
def Witness (r : Rules A) :=
  ∀ a, (¬ ∃ i, a = tower m i) → Has m T a → ∃ S, Stable m S T ∧ (base m r).valid S a ∧
    Q m T a = (base m r).relation S a

variable {m T} {r₀ : Rules A}

theorem Witness.correct (e : Witness m T r₀) : Ordinary m T where
  unit p := by
    obtain ⟨S,_,_,q⟩ := e _ (by simp [pt,tower,markEq]) p
    exact q.trans (ptRel ..)
  bit p := by
    obtain ⟨S,_,_,q⟩ := e _ (by simp [two,tower,markEq]) p
    exact q.trans (twoRel ..)
  product a b p := by
    obtain ⟨S,i,j,q⟩ := e _ (by simp [arrow,tower,markEq]) p
    have u := (piYes ..).mp j
    exact ⟨i.ready u,q.trans ((arrowRel ..).trans (i.pi u))⟩
  sigma a b p := by
    obtain ⟨S,i,j,q⟩ := e _ (by simp [sum,tower,markEq]) p
    have u := (sumYes ..).mp j
    exact ⟨i.ready u,q.trans ((sumRel ..).trans (i.sigma u))⟩
  identity a x y p := by
    obtain ⟨S,i,j,q⟩ := e _ (by simp [path,tower,markEq]) p
    obtain ⟨k,l,t⟩ := (pathYes ..).mp j
    refine ⟨(i k).1,?_,?_,q.trans ((pathRel ..).trans (i.ident k x y))⟩
    · rw [← (i k).2]; exact l
    · rw [← (i k).2]; exact t

end Table

end IIR

/-! At each stage a unique first registration determines the decoding. Level tags are
added only at transitions between levels. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {r₀ : Rules (Digits M w)}
namespace Run
variable (r : Run M w m)

theorem tower_iff (g : r.rules = base m r₀) (e : Origin.Ordinal M a) (n : Nat) :
    Has m (r.state a) (tower m n) ↔ Has m r.seed (tower m n) := by
  rw [r.has e]
  refine ⟨?_,Or.inl⟩
  rintro (u|⟨i,_,h⟩)
  · exact u
  have p := h.2.1
  rw [g] at p
  exact False.elim (noTower _ _ _ _ p)

theorem witness (g : r.rules = base m r₀) (s : Witness m r.seed r₀) (e : Origin.Ordinal M a) :
    Witness m (r.state a) r₀ := by
  intro k p h
  rcases (r.has e k).mp h with v|⟨i,w,h⟩
  · obtain ⟨S,f,u,t⟩ := s k p v
    exact ⟨S,Stable.chain f (r.before e),u,(r.before e v).2.symm.trans t⟩
  refine ⟨r.state i,r.keep e w,?_,?_⟩
  · rw [← g]; exact h.2.1
  rw [← g]
  exact r.decode e w h

end Run

end
end Table

end IIR

/-! Express partial equivalence, first registration and union as bounded checks. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A} {x : X → A}

theorem Seen.badge (u : Seen v s R) (a : Seen v s x) :
    Seen v s (fun t => Has m (R t) (x t)) := by
  unfold Has Table.badge mark
  check_arithmetic

theorem Seen.rel {y z : X → A} (u : Seen v s R) (a : Seen v s x)
    (b : Seen v s y) (c : Seen v s z) :
    Seen v s (fun t => Q m (R t) (x t) (y t) (z t)) := by
  unfold Q edge mark
  check_arithmetic

theorem Seen.unite (u : Seen v s R) (a : Seen v s S) :
    Seen v s (fun t => Table.join (R t) (S t)) := by
  apply Seen.lam
  intro Y t π b j h
  exact ((u.map b).use h).or ((a.map b).use h)

theorem Seen.per {p : X → Relation A} (h : ∀ {Y : Type} {t : Scope D Y} {π : Y → X}
    {i j : Y → A}, s.map t π → Seen v t i → Seen v t j →
      Seen v t (fun y => p (π y) (i y) (j y))) : Seen v s (fun x => Per (p x)) := by
  let q := fun t => (∀ a b, p t a b → p t b a) ∧
     (∀ a b c, p t a b → p t b c → p t a c)
  have d : Seen v s q := by
    unfold q
    have g : Seen v s p := by
      apply Seen.lam
      intro Y t π a i e
      apply Seen.lam
      intro Z u τ b j f
      exact h (Scope.chain a b) (e.map b) f
    repeat' first | arithmetic_fact | apply Seen.use
  exact ⟨d.atFact.transport fun _ =>
    ⟨fun r => ⟨fun {_ _} => r.1 _ _,fun {_ _ _} => r.2 _ _ _⟩,
      fun r => ⟨fun _ _ => r.rev,fun _ _ _ => r.comp⟩⟩⟩

structure Local (v : View m M w) (r : Rules A) : Prop where
  valid : Check v r.valid
  rel : ∀ {X : Type} {s : Scope D X} {T : X → Predicate A} {k x y : X → A},
    Seen v s T → Seen v s k → Seen v s x → Seen v s y →
    Seen v s (fun z => r.relation (T z) (k z) (x z) (y z))
  more : Check v r.more

variable {r : Rules A}

theorem Local.add (g : Local v r) (u : Seen v s R) (k : Seen v s x) :
    Seen v s (fun t => Adds m r (R t) (x t)) := by
  refine (u.badge k).not.and ((g.valid u k).and (Seen.per ?_))
  intro Y t π i j a b c
  exact g.rel (u.map a) (k.map a) b c

theorem Local.next (g : Local v r) : Check v (new m r) := by
  intro X s T k t n
  unfold new badge edge mark
  repeat' first | apply g.add | apply g.rel | apply g.more | arithmetic_fact

theorem Local.step (g : Local v r) {T : Predicate A} (a : Basic v T) :
    Check v (Table.step m r T) := by
  intro X s R i h u
  exact g.next ((a.any s).unite h) u

end
end Arithmetic

end IIR

/-! Read codes, equality of relations for registered types and the fibre conditions in
the current numerical table. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

theorem Seen.onCode (q : Seen v s R) (g : Seen v s a) :
    Seen v s (fun t => Q m (R t) (a t)) := by
  apply Seen.lam
  intro Y t π k i p
  apply Seen.lam
  intro Z u τ l j r
  exact (q.map (Scope.chain k l)).rel (g.map (Scope.chain k l)) (p.map l) r

theorem Seen.domain (q : Seen v s R) (g : Seen v s a) :
    Seen v s (fun t => Domain m (R t) (a t)) := by
  refine (q.badge g).and (Seen.per ?_)
  intro Y t π i j k p r
  exact (q.map k).rel (g.map k) p r

theorem Seen.types (q : Seen v s R) (g : Seen v s a) (f : Seen v s b) :
    Seen v s (fun t => TypeEq m (R t) (a t) (b t)) := by
  refine (q.badge g).and ((q.badge f).and ?_)
  have e : Seen v s (fun t => ∀ x y, Q m (R t) (a t) x y ↔ Q m (R t) (b t) x y) := by
    repeat' first | apply Seen.rel | arithmetic_fact
  exact ⟨e.atFact.transport fun t => ⟨fun r => funext fun x => funext fun y => propext (r x y),
    fun r x y => by rw [r]⟩⟩

theorem Seen.over (q : Seen v s R) (g : Seen v s a) (f : Seen v s b) (n : Seen v s d) :
    Seen v s (fun t => Over m (R t) (a t) (b t) (d t)) := by
  unfold Over
  repeat' first | apply Seen.rel | apply Seen.types | arithmetic_fact

theorem Seen.ready (q : Seen v s R) (g : Seen v s a) (f : Seen v s b) :
    Seen v s (fun t => Ready m (R t) (a t) (b t)) :=
  (q.domain g).and (q.over g f f)

theorem Seen.fiber (q : Seen v s R) (f : Seen v s b) (k : Seen v s x)
    (n : Seen v s i) (p : Seen v s j) :
    Seen v s (fun t => Fiber m (R t) (b t) (x t) (i t) (j t)) := by
  unfold Fiber
  repeat' first | apply Seen.rel | arithmetic_fact

theorem Seen.product (q : Seen v s R) (g : Seen v s a) (f : Seen v s b)
    (n : Seen v s i) (p : Seen v s j) :
    Seen v s (fun t => Pi m (R t) (a t) (b t) (i t) (j t)) := by
  unfold Pi LiftRel
  repeat' first | apply Seen.rel | apply Seen.fiber | arithmetic_fact

theorem Seen.sum (q : Seen v s R) (g : Seen v s a) (f : Seen v s b)
    (n : Seen v s i) (p : Seen v s j) :
    Seen v s (fun t => Table.Sigma m (R t) (a t) (b t) (i t) (j t)) := by
  unfold Table.Sigma
  repeat' first | apply Seen.rel | apply Seen.fiber | arithmetic_fact

end
end Arithmetic

end IIR

/-! Include the rules for issuing ordinary type codes and decoding their entries in
the same bounded operator as signatures and carriers. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

theorem Seen.addition (h : Seen v s x) :
    Seen v s (fun t => Additional m (x t)) := by
  unfold Additional mark
  check_arithmetic

theorem Local.basic {r : Rules A} (g : Local v r) : Local v (base m r) where
  valid := by
    intro X s T k t n
    simp only [base,arrow,Table.sum,path,mark]
    repeat' first | apply g.valid | apply Seen.ready | apply Seen.rel | apply Seen.badge | apply Seen.addition | arithmetic_fact
  rel := by
    intro X s T k x y h i a b
    simp only [base,arrow,Table.sum,path,mark,Apart,Boolean,Identity]
    repeat' first | apply g.rel | apply Seen.product | apply Seen.sum | apply Seen.rel | apply Seen.addition | arithmetic_fact
  more := g.more

end
end Arithmetic

end IIR

/-! Local collection requires only a test boundedly definable in the inner domain. The
test need not be monotone. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic

def Algorithm {A : Type} (m : Machine A) (P : A → Predicate A → Prop) :=
  ∀ {D : Type} {M : Model D} {w : D} (v : View m M w), Select v P

structure Limit (r : Run M w m) (a : D) : Prop where
  ordinal : Origin.Ordinal M a
  some : ∃ i, M.mem i a
  rise : ∀ {i}, M.mem i a → ∃ j, M.mem j a ∧ M.mem i j
  collect : ∀ {H : Digits M w → Predicate (Digits M w) → Prop}, Algorithm m H →
    (∀ x, ∃ i, M.mem i a ∧ H x (r.state i)) →
    ∃ j, M.mem j a ∧ ∀ x, ∃ i, M.mem i j ∧ H x (r.state i)

variable (f : Frame M w)
variable (r : Run M w (Numeric.machine f)) (t : Transitive M d) (h : M.mem w d)
    (k₀ : KPRules (onDomain M d))

def localView (f : Frame M w) {d : D} (t : Transitive M d) (h : M.mem w d)
    (k₀ : KPRules (onDomain M d)) :=
  Arithmetic.within f t h (localFrame t h f k₀)

theorem fullLimit (v : Check (localView f t h k₀) (step (Numeric.machine f) r.rules r.seed))
    (u : Basic (localView f t h k₀) r.seed) : Limit r (height f d) where
  ordinal := ordinal_height f t
  some := by
    refine ⟨f.zero.val,(mem_height f).mpr ⟨t h f.zero.property,?_,?_⟩⟩
    · exact fun _ p => False.elim (f.emp _ p)
    exact fun _ p => False.elim (f.emp _ p)
  rise := by
    intro i p
    obtain ⟨g,e⟩ := (mem_height f).mp p
    obtain ⟨b,o,l,q⟩ := advance f.ext t k₀ g e
    exact ⟨b,(mem_height f).mpr ⟨o,l⟩,q⟩
  collect := by
    intro H alg ready
    let G x S := H x (join r.seed S)
    have b : Select (localView f t h k₀) G := by
      intro X s R i n p
      exact alg _ n ((u.any s).unite p)
    have c := gatherDigits t h f k₀ (child f t h _ v) (subject f t h _ b) h (fun _ j => j)
    obtain ⟨j,l,q,s⟩ := c (by
      intro x _
      obtain ⟨i,g,hit⟩ := ready x
      exact ⟨i,((mem_height f).mp g).1,((mem_height f).mp g).2,hit⟩)
    exact ⟨j,(mem_height f).mpr ⟨l,q⟩,fun x => s x x.property⟩

end
end Table

end IIR

/-! For any relation on internal numbers, the accessibility operator yields a
progressive set at the ordinal height of the KP subdomain. Collection covers all
internal numbers. -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

def required (R : A → A → Prop) (P : A → Prop) (x : A) := ∀ y, R y x → P y

variable {R : Digits M w → Digits M w → Prop} (f : Frame M w)
variable (t : Transitive M d) (h : M.mem w d) (k : KPRules (onDomain M d))

include f k

theorem close (v : Bounded M w (required R))
    (b : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h (required R)))
    (ask : ∀ x, Screen (onDomain M d) ⟨w,h⟩
      (inScreen t h (fun y P => R y x → P y))) (x : Digits M w)
    (step : required R (U M (required R) (height f d)) x) :
    U M (required R) (height f d) x := by
  have e := ordinal_height f t
  have atTop := v.top f t k
  rw [← atTop] at step
  have p (y : Digits M w) (_ : M.mem y.val w) :
      ∃ a, M.mem a d ∧ Origin.Ordinal M a ∧ (R y x → U M (required R) a y) := by
    by_cases l : R y x
    · obtain ⟨a,m,g,q⟩ := step y l
      exact ⟨a,m,g,fun _ => q⟩
    refine ⟨f.zero.val,t h f.zero.property,⟨?_,?_⟩,fun r => False.elim (l r)⟩
    · exact fun _ g => False.elim (f.emp _ g)
    exact fun _ g => False.elim (f.emp _ g)
  obtain ⟨j,g,z,l⟩ := gatherDigits t h f k b (ask x) h (fun _ u => u) p
  refine (v.stage f e _).mpr ⟨j,(mem_height f).mpr ⟨g,z⟩,?_⟩
  intro y r
  obtain ⟨a,m,n⟩ := l y y.property
  exact v.later f z m (n r)

omit k in
theorem least (v : Bounded M w (required R)) (z : Origin.Ordinal M a)
    (step : ∀ x, required R (Lookup M X) x → M.mem x.val X) :
    ∀ x : Digits M w, U M (required R) a x → M.mem x.val X := by
  let P := fun (_ : D) (S : Digits M w → Prop) => ∀ x, S x → M.mem x.val X
  refine v.induction f P ?_ ?_ a z
  · intro Y s i R _ g
    unfold P
    apply Express.ball
    apply Express.imp
    · exact (E.use (g.under _) (Named.of_var f.ext (Scope.extend_last _ _))).pure
    exact Express.mem (Scope.extend_last _ _) (Scope.const _ _)
  intro i u ih x e
  obtain ⟨j,g,c⟩ := (v.stage f u x).mp e
  exact step x fun y h => ih j g y (c y h)

end
end Access

end IIR
