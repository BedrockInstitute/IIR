module

public import IIR.Layers.Translation

@[expose] public section

set_option autoImplicit false

/-! When limits with collection are cofinal below the domain height, first-class
signatures impose no further conditions. Stabilization of the table is equivalent to
an earlier response segment for each registered key with no cofinal recursive field
there. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {r₁ : Run M w (machine f)}

def Regular (r : Run M w m) (a : D) :=
  ∀ b, M.mem b a → ∃ c, M.mem b c ∧ M.mem c a ∧ Limit r c

end Slice

end
end IIR.Reduce

/-! Coverage for single parameters inside d gives the required cofinality. It supplies
a transitive KP domain without specifying a two-block reflection matrix to preserve. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

def Ladder (M : Model D) (w d : D) :=
  ∀ x, M.mem x d → ∃ y, M.mem y d ∧ M.mem x y ∧ Place M w y

variable {r₁ : Run M w (machine f)} (g : r₁.rules = base (machine f) (rules (machine f)))
    (u : Place M w d) (s : Stored M d r₁.seed) (l : Ladder M w d)
include g u s l

theorem collection : Regular r₁ (height f d) := by
  intro b v
  obtain ⟨m,o⟩ := (mem_height f).mp v
  obtain ⟨B,i,z⟩ := s
  obtain ⟨x,h,t⟩ := u.rules.pair ⟨b,m⟩ ⟨B,i⟩
  obtain ⟨y,r,a,e⟩ := l x.val x.property
  have w : M.mem (height f y) d :=
    sameHeight u.trans u.owner f u.rules ⟨y,r⟩ ▸
      (height (localFrame u.trans u.owner f u.rules) ⟨y,r⟩).property
  exact ⟨height f y,(mem_height f).mpr ⟨e.trans a h,o⟩,
    (mem_height f).mpr ⟨w,ordinal_height f e.trans⟩,
    localLimit f r₁ (alg g) ⟨B,e.trans a t,z⟩ e⟩

end Slice

end
end IIR.Reduce

/-! The finite model covers for ordinary levels follow successively by two-block
reflection with the same list of seven axioms. -/
namespace IIR

namespace Thin
open SetLogic SetLogic.PR SetLogic.Ordinal SetLogic.Triple SetLogic.Increment IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {i k : Nat} {C : F 0}

def ax : Nat → F 0
  | 0 => SetLogic.ext
  | k+1 => next (ax k)
def reflector := theory universal.rule

theorem pureAx (k : Nat) : SetLogic.Pure (ax k) := by
  induction k with
  | zero => exact KP.pure .extAx
  | succ _ h => exact pure_next h

theorem reflects (h : TrueIn M universal.rule) (v : KPRules M) (e : Extensional M) :
    Reflects M :=
  fun {B} p => Seven.Version.single.asks Seven.supplies_table v e h ⟨Seven.table,B,p⟩

def firstTwo : Ren 2 3 := fun i => ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩

theorem liftMatrix (h : Matrix (cell C)) (r : Reflects M)
    (a : TrueIn M (next C)) : TrueIn M (next (next C)) := by
  apply (read ..).mpr
  intro x
  have v (y z : D) :
      Sat M (cons z (cons y (one x))) (ren firstTwo (cell C)) ↔
      Sat M (cons z (one y)) (cell C) := by
    rw [sat_ren]
    have eq : cons z (cons y (one x)) ∘ firstTwo = cons z (one y) := by
      funext i
      rcases i with ⟨i,b⟩
      match i with
      | 0 | 1 => rfl
      | n+2 => omega
    rw [eq]
  obtain ⟨d,b,u,c⟩ := reflects_one r (h.rename firstTwo) x
    (fun y => (exists_congr (v y)).mpr (a y))
  refine ⟨d,u,b,?_⟩
  intro y hy
  obtain ⟨z,hz,m⟩ := c y hy
  exact ⟨z,hz,(h.absolute b.trans ((members_one hy).extend hz)).mpr ((v y z).mp m)⟩

end Thin

end IIR

/-! The fixed theory of two-block reflection proves each finite number of model
covers. The second cover gives KP subdomains with parameters. -/
namespace IIR

namespace Thin
open SetLogic SetLogic.PR SetLogic.Ordinal SetLogic.Triple SetLogic.Increment IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {i k : Nat} {C : F 0}

theorem oneMore (r : Reflects M) (k : KPRules M) (e : Extensional M) :
    TrueIn M (ax 1) := by
  apply (read M SetLogic.ext).mpr
  intro x
  let m : Matrix (n := 3) (.or (.mem 0 1) (.nmem 0 1)) := .either .pos .negated
  obtain ⟨d,b,u,_⟩ := reflects_one r m x fun y => ⟨y,Classical.em (M.mem y y)⟩
  exact ⟨d,u,b,(true_domain ..).mp (Seven.all_KP k e b .extAx)⟩

theorem many (r : Reflects M) (v : KPRules M) (e : Extensional M) (k : Nat) :
    TrueIn M (ax (k+1)) := by
  induction k with
  | zero => exact oneMore r v e
  | succ j ih => exact liftMatrix (valid (pureAx j)) r ih

theorem supports (k : Nat) : Provable reflector (ax (k+1)) := by
  apply complete_extensional (.base .extAx) (pure universal.pure_rule) (pureAx _)
  intro D M e t
  have b := base_kp t
  exact many (reflects (t .step) b e) b e k

theorem ladder (f : Frame M w) (h : Interior M d Seven.table) (v : Within M d (ax 1)) :
    Reduce.Slice.Ladder M w d := by
  intro x p
  obtain ⟨y,q,s⟩ := v x p
  have t := (valid (pureAx 0)).absolute h.trans ((members_one p).extend q)
  have e : Sat M (cons y (one x)) (cell (ax 0)) := t.mp s
  simp only [cell,Sat,sat_inside] at e
  exact ⟨y,q,e.1,Table.inside f e.2.1⟩

end Thin

end IIR

/-! Every family of actual codes collected inside a transitive KP domain has appeared
by a common stage below its height. The family may include unused codes provided it
covers the actual requests and stays inside the old table. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {r₁ : Run M w (machine f)} {B : Predicate (Digits M w)}

theorem localAt (u : Place M w d) {F : Operator (Digits M w)}
    (h : Arithmetic.Check (u.view f) F) (i : M.mem b (height f d)) :
    Basic (u.view f) (U M F b) := by
  obtain ⟨z,o⟩ := (mem_height f).mp i
  let k := localFrame u.trans u.owner f u.rules
  let y : Digits M d := ⟨b,z⟩
  have j : Bounded (onDomain M d) ⟨w,u.owner⟩ (toInner u.trans u.owner F) := child f u.trans u.owner k h
  have q := (ord_inside f.ext u.trans y).mpr o
  have e : E (Scope.fixed _) (fun _ => U (onDomain M d) (toInner u.trans u.owner F) y) :=
    Bounded.within (s := Scope.fixed _) k j q (α := fun _ => y)
    (Scope.const _ y) (fun _ => Or.inr rfl)
  rw [← sameStage u.trans u.owner f u.rules j y o]
  exact Seen.table (s := Scope.fixed _) (R := fun _ => U (onDomain M d) (toInner u.trans u.owner F) y) (u.view f) e

theorem here (g : FiniteRules (machine f) r₁.rules) (u : Place M w d)
    (s : Stored M d r₁.seed) (i : M.mem b (height f d)) :
    Basic (u.view f) (r₁.state b) :=
  let h := s.localize f u
  h.union (localAt u (Local.step (g _) h) i)

theorem already (g : FiniteRules (machine f) r₁.rules) (u : Place M w d)
    (s : Stored M d r₁.seed) (v : Basic (u.view f) B)
    (h : ∀ x, B x → Has (machine f) (r₁.state (height f d)) x) :
    ∃ b, M.mem b (height f d) ∧ ∀ x, B x → Has (machine f) (r₁.state b) x := by
  let k := localFrame u.trans u.owner f u.rules
  let m := machine f
  let P x S := Has m (join r₁.seed S) x
  have q := s.localize f u
  have seen : Arithmetic.Select (u.view f) P := by
    intro X σ R x n t
    exact ((q.any _).unite t).badge n
  have e : Bounded (onDomain M d) ⟨w,u.owner⟩ (toInner u.trans u.owner (step m r₁.rules r₁.seed)) := child f u.trans u.owner k (Local.step (g _) q)
  have l := localLimit f r₁ g s u
  obtain ⟨C,j,r⟩ := v.store
  have a := gatherDigits u.trans u.owner f u.rules e
    (subject f u.trans u.owner k seen) C.property (fun i b => j ⟨i,u.trans C.property b⟩ b)
  obtain ⟨b,y,o,t⟩ := a (fun i z => by
    obtain ⟨a,n,v⟩ := (l.badge i).early (h _ ((r i).mp z))
    exact ⟨a,((mem_height f).mp n).1,((mem_height f).mp n).2,v⟩)
  refine ⟨b,(mem_height f).mpr ⟨y,o⟩,?_⟩
  intro x w
  obtain ⟨a,t,h⟩ := t _ ((r x).mpr w)
  exact r₁.later o t h

end Slice

end
end IIR.Reduce

/-! A carrier code appears exactly when the domain can represent a set of domain codes
covering the actual uses of that key. For sufficiency any genuine subtable covering
those requests will do. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {A : Type} {μ : Machine A} {q : Key A} {T B : Predicate A}

def Orders (μ : Machine A) (q : Key A) (X : Predicate A) (x : A) :=
  x = q.index ∨ ∃ s, X s ∧ Request μ s x

def Need (μ : Machine A) (q : Key A) (T : Predicate A) :=
  Orders μ q (Reached μ T q)

theorem ordersSeen {v : View μ M w} (h : Basic v B) :
    Basic v (Orders μ q B) := by
  unfold Basic
  apply Seen.lam
  intro X σ π _ x m
  have t := h.any σ
  unfold Orders
  repeat' first | apply Seen.ask | key_fact

variable {r₁ : Run M w (machine f)}
    (g : r₁.rules = base (machine f) (rules (machine f))) (u : Place M w d)
    (s : Stored M d r₁.seed)
include g u s

theorem byCover (e : Regular r₁ (height f d)) {A₀ : Predicate (Digits M w)}
    (h : Basic (u.view f) A₀)
    (i : ∀ x, Need (machine f) p (r₁.state (height f d)) x → A₀ x)
    (j : ∀ x, A₀ x → Has (machine f) (r₁.state (height f d)) x) (z) :
    Has (machine f) (r₁.state (height f d)) (p.type (machine f) z) := by
  obtain ⟨b,y,q⟩ := already (alg g) u s h j
  obtain ⟨c,t,x,w⟩ := e b y
  have enough : Sufficient (machine f) (r₁.state c) p :=
    ⟨r₁.later w.ordinal t (q _ (i _ (.inl rfl))),fun a k r h =>
      r₁.later w.ordinal t
        (q _ (i _ (.inr ⟨a,r₁.later (ordinal_height f u.trans) x r,h⟩)))⟩
  exact keyRelease g (ordinal_height f u.trans) x ⟨enough,w.full g _⟩ z

end Slice

end
end IIR.Reduce

/-! Record addresses visited along the original run by reading it without changing any
entry or its first stage of appearance. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {A : Type} {μ : Machine A} {v : View μ M w}
abbrev Relay (A : Type) := Predicate A → Predicate A → Predicate A

def port (μ : Machine A) (n : Nat) (S : Predicate A) : Predicate A :=
  fun z => S (mark μ n z)

def tie (μ : Machine A) (F : Operator A) (H : Relay A) (S : Predicate A) (z : A) :=
  (∃ x, z = mark μ 0 x ∧ F (port μ 0 S) x) ∨
  (∃ x, z = mark μ 1 x ∧ H (port μ 0 S) (port μ 1 S) x)

def Tame (v : View μ M w) (H : Relay A) :=
  ∀ {Y : Type} {σ : Scope D Y} {S T : Y → Predicate A} {x : Y → A},
    Seen v σ S → Seen v σ T → Seen v σ x → Seen v σ (fun i => H (S i) (T i) (x i))

variable {F : Operator A} {H : Relay A}

theorem portView {σ : Scope D X} {S : X → Predicate A}
    (b : Seen v σ S) (n : Nat) : Seen v σ (fun x => port μ n (S x)) := by
  apply Seen.lam
  intro Y t π c x h
  exact (b.map c).use (Seen.mark _ h)

theorem tieView (f : Arithmetic.Check v F) (h : Tame v H) :
    Arithmetic.Check v (tie μ F H) := by
  intro X σ T z t w
  have l := portView t 0
  have r := portView t 1
  unfold tie
  apply Seen.or
  · apply Seen.ex
    exact (w.down.eq (Seen.mark 0 (Seen.new _ _))).and (f l.down (Seen.new _ _))
  apply Seen.ex
  exact (w.down.eq (Seen.mark 1 (Seen.new _ _))).and (h l.down r.down (Seen.new _ _))

theorem tieLeft (T : Predicate A) (x : A) :
    tie μ F H T (mark μ 0 x) ↔ F (port μ 0 T) x := by
  simp [tie,markEq]

theorem tieRight (T : Predicate A) (x : A) :
    tie μ F H T (mark μ 1 x) ↔ H (port μ 0 T) (port μ 1 T) x := by
  simp [tie,markEq]

variable {F₀ : Operator (Digits M w)} {H₀ : Relay (Digits M w)}
    (e : Bounded M w F₀) (h : Bounded M w (tie (machine f) F₀ H₀))
include e h

theorem unchanged (o : Origin.Ordinal M a) :
    port (machine f) 0 (U M (tie (machine f) F₀ H₀) a) = U M F₀ a := by
  let P i S := ∀ z, port (machine f) 0 S z ↔ U M F₀ i z
  suffices P a (U M (tie (machine f) F₀ H₀) a) from funext fun z => propext (this z)
  apply Bounded.induction f h P _ _ _ o
  · intro X σ i T t y
    have w : Seen (actual f) σ T := Seen.table _ y
    unfold P
    apply Express.ball
    have l := ((portView w 0).down.use (Seen.new _ _)).atFact.pure
    have r := Bounded.read f.ext e (Scope.extend_prev _ t)
      (z := fun y => y.2) (Named.of_var f.ext (Scope.extend_last _ _))
    exact Express.iff l r
  intro i k ih z
  unfold port
  rw [Bounded.stage f h k,Bounded.stage f e k]
  apply exists_congr
  intro j
  apply and_congr_right
  intro l
  rw [tieLeft]
  rw [show port (machine f) 0 (U M (tie (machine f) F₀ H₀) j) = U M F₀ j from
    funext fun y => propext (ih j l y)]

def visits (f : Frame M w) (F : Operator (Digits M w)) (H : Relay (Digits M w)) (a : D) :=
  port (machine f) 1 (U M (tie (machine f) F H) a)

theorem visited (o : Origin.Ordinal M a) (z) :
    visits f F₀ H₀ a z ↔
      ∃ i, M.mem i a ∧ H₀ (U M F₀ i) (visits f F₀ H₀ i) z := by
  unfold visits port
  rw [Bounded.stage f h o]
  exact exists_congr fun i => and_congr_right fun j => by
    rw [tieRight,unchanged e h (o.lower j)]
    rfl

end Slice

end
end IIR.Reduce
