module

public import IIR.Bounds.Examples

@[expose] public section

/-! A column now records both the program and the date certifying
its proof. The verification time of an individual comparison is free. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

def stamped (H : B 2) : B 2 :=
  Ribbon.find (.var 0) (.both (.eq p0 .zero) (SetLogic.Line.Head H p2 p1))

def dispatch : B 4 :=
  Ribbon.find (.var 0) (.both (.eq p0 .zero) (Edge actionEdge p2 (.var 4) (.var 5) (.var 6)))

theorem stamp (H : B 2) (a : Ops N) (l b : N) :
    header (stamped H) a l b ↔ ∃ k d, Tag a k d a.zero l ∧ header H a k d := by
  unfold header stamped
  rw [readFind]
  simp only [B.eval,eval_Head,p2,p1,p0,Tm.eval,cons_zero,cons_succ]
  exact ⟨fun ⟨k,d,_,e,rfl,p⟩ => ⟨k,d,e,p⟩,fun ⟨k,d,e,p⟩ => ⟨k,d,_,e,rfl,p⟩⟩

theorem deliver (a : Ops N) (l b y x : N) :
    edge dispatch a l b y x ↔ ∃ k d, Tag a k d a.zero l ∧ edge actionEdge a k b y x := by
  unfold edge dispatch
  rw [readFind]
  simp only [B.eval,eval_Edge,p2,p0,Tm.eval,cons_zero,cons_succ]
  exact ⟨fun ⟨k,d,_,e,rfl,p⟩ => ⟨k,d,e,p⟩,fun ⟨k,d,e,p⟩ => ⟨k,d,_,e,rfl,p⟩⟩

def allowed (H : B 2) (n : Nat) : B 2 := .both (stamped H) (.lt (.var 0) (lit n))
def graph (H : B 2) := Graph (stamped H) dispatch
def partialGraph (H : B 2) (n : Nat) := Graph (allowed H n) dispatch
def whole (H : B 2) := Browse.code (graph H)
def partialLine (H : B 2) (n : Nat) := Browse.code (partialGraph H n)

theorem linearity (H : B 2) : Line.Strict (PR.holds (whole H)) := Browse.strict _

theorem readLit (f : Frame M w) (n : Nat) (ρ : Fin 2 → Digits M w) :
    (lit n).eval f.ops ρ = f.numeral n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [show lit (n+1) = .succ (lit n) from rfl,Tm.eval,h]
    rfl

theorem plainLit (n : Nat) (ρ : Fin 2 → Nat) : (lit n).eval usual ρ = n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [show lit (n+1) = .succ (lit n) from rfl,Tm.eval,h]
    rfl

end Stratification.FiniteBounds.Capped

/-! A standard bound on the column forces both components to be
standard. A model of S therefore pays for the entire bounded graph. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

variable (f : Frame M w) {l k' d' : Digits M w}

theorem standard {x : Digits M w} (n : Nat) (h : f.ops.less x (f.numeral n)) :
    ∃ i, x = f.numeral i := by
  induction n with
  | zero => exact (f.tools.least x h).elim
  | succ n ih => exact (f.below.mp h).elim ih fun e => ⟨_,e⟩

theorem denotation (n : Nat) : f.numeral n = f.arithmetic.numeral n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [Frame.numeral,Algebra.numeral,h]
    rfl

theorem reflects (H : B 2) (k d : Nat) :
    header H f.ops (f.numeral k) (f.numeral d) ↔ header H usual k d := by
  rw [denotation,denotation]
  exact (f.test_ok H _).symm.trans
    ((f.correct.holds_numerals (Algebra.compile H) k d).trans (Algebra.eval_compile H _))

theorem fixed {l k d : Digits M w} (t : Tag f.ops k d f.ops.zero l)
    (h : SetInduction M w (fun y x => ∃ b, edge actionEdge f.ops k b y x)) :
    SetInduction M w (fun y x => ∃ b, edge dispatch f.ops l b y x) := by
  intro A e step
  apply h A e
  intro x ih
  apply step
  rintro y ⟨b,r⟩
  obtain ⟨i,j,r',p⟩ := (deliver ..).mp r
  obtain ⟨rfl,_,_⟩ := t.same r'
  exact ih y ⟨b,p⟩

theorem unrestricted (p : f.Pays H actionEdge) : f.Pays (stamped H) dispatch := by
  intro i j h
  obtain ⟨k,d,t,g⟩ := (stamp ..).mp h
  exact fixed f t (p k d g)

theorem restricted (p : Issuer S H) (t : Models M S) (n : Nat) :
    f.Pays (allowed H n) dispatch := by
  intro l b h
  letI := f.kp.nonempty
  have m : f.ops.less l (f.numeral n) := (readLit f n (args l b)) ▸ h.2
  obtain ⟨k,d,r,g⟩ := (stamp H f.ops l b).mp h.1
  obtain ⟨i,rfl⟩ := standard f n (f.tools.trans r.key m)
  obtain ⟨j,rfl⟩ := standard f n (f.tools.trans r.pos m)
  exact fixed f r (payOne f (SetLogic.sound t (p.read ((reflects f H i j).mp g))) _ b
    ((accepts f i _ _).mpr rfl))

theorem payable (a : Issuer S H) (n : Nat) : Provable S (PR.WF (partialLine H n)) :=
  realizeWF a _ fun f t => Browse.realize f (Ribbon.certify f (restricted f a t n))

end Stratification.FiniteBounds.Capped

/-! A path of any internal length has a single column.
Only bounded induction over the original number object is used. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

open SetLogic.Formula
variable {v' u' x' y' l b i' : N}

theorem smaller (p : path (graph H) a v')
    (c : ∀ i x k j d b, cell a v' i x → Tag a k j d x → a.less k ((lit n).eval a (args k b))) :
    path (partialGraph H n) a v' := by
  obtain ⟨m,g,t,h⟩ := p
  refine ⟨m,g,t,?_⟩
  intro j e
  obtain ⟨x,q,r,d⟩ := h j e
  refine ⟨x,q,r,?_⟩
  intro y u
  obtain ⟨k,z,v,l',w,p',s,r',rfl,t⟩ := (readGraph ..).mp (d y u)
  refine (readGraph ..).mpr ⟨k,z,v,k,w,p',s,r',rfl,?_⟩
  refine t.imp_right fun ⟨nn,a',g⟩ => ⟨nn,⟨a',?_⟩,g⟩
  exact c j x k w p' v q r'

theorem larger (p : path (partialGraph H n) a v') : path (graph H) a v' := by
  obtain ⟨m,g,t,h⟩ := p
  refine ⟨m,g,t,?_⟩
  intro j e
  obtain ⟨x,q,r,d⟩ := h j e
  refine ⟨x,q,r,?_⟩
  intro y u
  obtain ⟨k,z,v,l',w,p',s,r',rfl,t⟩ := (readGraph ..).mp (d y u)
  exact (readGraph ..).mpr ⟨k,z,v,k,w,p',s,r',rfl,
    t.imp_right fun ⟨nn,a',g⟩ => ⟨nn,a'.1,g⟩⟩

variable (f : Frame M w) {p r x₀ : Digits M w}

theorem keepsTag (p l r : Digits M w) :
    Express M .bounded (Scope.one Subtype.val)
      (fun i => ∀ y j d, cell f.ops p i y → Tag f.ops l j d y → f.ops.less l r) := by
  apply Express.ball
  apply Express.ball
  apply Express.ball
  apply Express.imp
  · exact cellDef f (Scope.const _ _)
      (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))))
      (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _)))
  apply Express.imp
  · exact Ribbon.definable f (Scope.const _ _) (Scope.extend_prev _ (Scope.extend_last _ _))
      (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _)))
  · exact Express.mem (Scope.const _ _) (Scope.const _ _)

theorem maintains (g : path (graph H) f.ops p) (h : cell f.ops p f.ops.zero x₀)
    (b : f.ops.less x₀ r) (l : Digits M w) :
    ∀ i y j d, cell f.ops p i y → Tag f.ops l j d y → f.ops.less l r := by
  apply (keepsTag f p l r).on_digits f.kp
  intro i ih y j d q s
  rcases f.cases i with rfl|⟨u,rfl⟩
  · rw [g.single h q] at s
    exact f.tools.trans s.key b
  · obtain ⟨m,_,t,_⟩ := (show path (graph H) f.ops p from g)
    obtain ⟨z,c,_⟩ := g.scan t (f.tools.trans (f.tools.lt_succ u) (t.present q))
    obtain ⟨k,x,t',l',x',t'',s',z',e,_⟩ := (readGraph ..).mp (g.edge c q)
    rw [← e,← (s.same s').1] at z'
    exact ih u (f.tools.lt_succ u) _ _ _ c z'

end Stratification.FiniteBounds.Capped

/-! All paths up to a standard endpoint are checked identically
by the whole and the paid graph, even with nonstandard walk codes. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

variable (f : Frame M w) {p r x₀ : Digits M w}

theorem fromZero (i : Digits M w) : f.ops.less f.ops.zero (f.ops.succ i) :=
  f.below.mpr ((f.tools.linear f.ops.zero i).imp_right fun z => z.resolve_right (f.tools.least i))

theorem opens (g : path H f.ops p) : ∃ x, cell f.ops p f.ops.zero x := by
  obtain ⟨i,_,_,h⟩ := g
  obtain ⟨x,c,_⟩ := h f.ops.zero (fromZero f i)
  exact ⟨x,c⟩

theorem boundedFirst (g : path H f.ops p) (h : cell f.ops p f.ops.zero x₀)
    (b : prior H f.ops p r ∨ p = r) : f.ops.less x₀ r := by
  rcases b with (⟨bad,_⟩|⟨_,t,i,_,d⟩)|rfl
  · exact (bad g).elim
  · rcases d with ⟨m,l,q,u,v,y⟩|⟨_,m,_⟩
    · rcases f.tools.linear f.ops.zero i with b|b|b
      · exact (m.1 _ b x₀ h).1
      · subst i
        rw [g.single h u] at y
        exact f.tools.trans y v.1
      · exact (f.tools.least _ b).elim
    · exact (m.1 _ (fromZero f i) x₀ h).1
  · exact h.1

theorem unchanged (b : prior (graph H) f.ops p (f.numeral n) ∨ p = f.numeral n) :
    path (graph H) f.ops p ↔ path (partialGraph H n) f.ops p := by
  refine ⟨fun h => ?_,larger⟩
  obtain ⟨x,e⟩ := opens f h
  apply smaller h
  intro i y k j d v c t
  rw [readLit]
  exact maintains f h e (boundedFirst f h e b) k i y j d c t

theorem agrees (b : prior (graph H) f.ops p (f.numeral n) ∨ p = f.numeral n)
    (e : prior (graph H) f.ops r (f.numeral n) ∨ r = f.numeral n) :
    prior (graph H) f.ops p r ↔ prior (partialGraph H n) f.ops p r := by
  unfold prior
  rw [unchanged f b, unchanged f e]

end Stratification.FiniteBounds.Capped
