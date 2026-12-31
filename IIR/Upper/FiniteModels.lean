module

public import IIR.Semantics.Fundamental

@[expose] public section

set_option autoImplicit false

/-! Compare reflection with arbitrarily many parameters and one uniform two-block
axiom model by model. The original parameter encoding works even with nonstandard
natural numbers. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

theorem from_unary (k : KPRules M) (e : Extensional M)
    (r : TrueIn M Triple.universal.rule) : reflects M := by
  intro n A a ρ t
  obtain ⟨p,u⟩ := Move.make k a ρ
  obtain ⟨d,g⟩ := (Seven.sat_action _).mp r p ((u.eq k e).mpr t)
  obtain ⟨i,I,l⟩ := (Seven.sat_conclusion _).mp g
  obtain ⟨m,w⟩ := u.lower e I.trans i
  have b := Seven.all_KP k e I
  exact ⟨d,⟨I.trans,b⟩,m,(w.eq ((kp_rules _).mp b) (ext_domain e I.trans)).mp l⟩

theorem unary (r : reflects M) (b : Basis) : TrueIn M b.rule := by
  apply (Seven.sat_action b).mpr
  intro p t
  obtain ⟨d,I,m,g⟩ := r b.delta b.bounded (one p) t
  refine ⟨d,(Seven.sat_conclusion _).mpr ⟨m 0,I.interior _,?_⟩⟩
  have a : Slice.down m = one (⟨p,m 0⟩ : {z // M.mem z d}) :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [a] at g
  exact g

theorem single (k : KPRules M) (e : Extensional M) :
    TrueIn M Triple.universal.rule ↔ Models M KPM :=
  ⟨fun h => (models e).mpr ⟨(kp_rules M).mpr k,from_unary k e h⟩,
   fun h => unary ((models e).mp h).2 _⟩

theorem domain_iff (k : KPRules M) (e : Extensional M) :
    Heights.Domain M d ↔ mahlo M d := by
  constructor
  · intro u
    exact ⟨u.1.trans,(single (u.kp k e) (ext_domain e u.1.trans)).mp
      ((true_domain ..).mpr u.2)⟩
  · intro u
    have a : admissible M d := ⟨u.1,fun _ b => u.2 (.base b)⟩
    exact ⟨a.interior _,(true_domain ..).mp ((single ((kp_rules _).mp a.2)
      (ext_domain e u.1)).mpr u.2)⟩

end RecursiveMahlo

end IIR

/-! The nth target is KP plus one existential sentence. The initial domain counts as a
level, so even n = 0 requires a transitive domain satisfying the seven clauses and the
fixed two-block reflection sentence. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

def base : F 1 := .and (inside 0 Seven.table) (restrict 0 (embed universal.rule))
def layers : Nat → F 1
  | 0 => base
  | i+1 => .and base (bex 0 (ren (fun _ => 0) (layers i)))

def sentence (i : Nat) : F 0 := .ex (layers i)
def theory (i : Nat) := Increment.theory (sentence i)

theorem matrix_base : Matrix base :=
  .both (matrix_inside ..) ((universal.pure_rule.rename Fin.elim0).within 0)

theorem matrix (i : Nat) : Matrix (layers i) := by
  induction i with
  | zero => exact matrix_base
  | succ i h => exact .both matrix_base (.some (h.rename _))

theorem pure (i : Nat) : SetLogic.Pure (sentence i) := .some (matrix i).pure

theorem read_base (M : Model D) (x : D) :
    Sat M (cons x Fin.elim0) base ↔ Heights.Domain M x := by
  rw [base,Sat,sat_inside,sat_restrict,scoped_embed]
  rfl

theorem read (M : Model D) (n : Nat) (d : D) :
    Sat M (cons d Fin.elim0) (layers n) ↔ Heights.Nested M n d := by
  induction n generalizing d with
  | zero => exact read_base M d
  | succ i h =>
    rw [layers,Sat,read_base,sat_bex,Heights.Nested]
    apply and_congr_right
    intro _
    apply exists_congr
    intro x
    rw [sat_ren]
    have p : cons x (cons d Fin.elim0) ∘ (fun _ : Fin 1 => 0) = cons x Fin.elim0 := by
      funext a
      have : a = 0 := by omega
      subst a
      rfl
    rw [p,h]
    rfl

theorem meaning (M : Model D) (n : Nat) :
    TrueIn M (sentence n) ↔ ∃ d, Heights.Nested M n d :=
  exists_congr (read M n)

theorem subdomain (t : Transitive M d) (v : M.mem a d) :
    Heights.Nested (onDomain M d) n ⟨a,v⟩ ↔ Heights.Nested M n a := by
  let p := cons (⟨a,v⟩ : {x // M.mem x d}) Fin.elim0
  rw [← read,← read]
  have e := (sat_domain M d p (layers n)).trans
    ((matrix n).absolute t fun i => (p i).property)
  have b : Subtype.val ∘ p = cons a Fin.elim0 := by
    funext i
    have : i = 0 := by omega
    subst i; rfl
  rw [b] at e
  exact e

theorem inside_previous (w : Heights.Nested M (n+1) d) :
    Heights.Domain M d ∧ Within M d (sentence n) := by
  obtain ⟨h,y,z,p⟩ := w
  exact ⟨h,(true_domain ..).mp ((meaning ..).mpr ⟨⟨y,z⟩,(subdomain h.1.trans z).mpr p⟩)⟩

end
end IIR.FiniteTarget

/-! A single fixed finite table of KPM axioms suffices for all the individual external
axioms. The external height can be any standard natural number. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

theorem mahlo.supports {L : Part} (v : mahlo M d) : supports M d L :=
  ⟨admissible.interior ⟨v.1,fun _ a => v.2 (.base a)⟩ [],fun a _ => v.2 a.property⟩

def fromKP (a : {c : F 0 // KP c}) : {c : F 0 // KPM c} := ⟨a.val,.base a.property⟩
def instanceOf (b : Basis) : {c : F 0 // KPM c} :=
  ⟨principle b.table b.delta,.reflect b.table b.delta b.bounded⟩
def test (b : Basis) (L : Fragment) : Part := instanceOf b :: L.map fromKP

theorem tested (b : Basis) (L : Fragment) (v : supports M d (test b L)) :
    Interior M d L ∧ TrueIn (onDomain M d) b.rule := by
  constructor
  · refine ⟨v.1.1,v.1.2.1,fun a e => (true_domain ..).mp ?_⟩
    exact v.2 (fromKP a) (List.mem_cons_of_mem _ (List.mem_map_of_mem e))
  · have t := (read_principle b.table b.delta).mp (v.2 (instanceOf b) (List.mem_cons_self ..))
    apply (Seven.sat_action b).mpr
    intro p h
    obtain ⟨x,I,m,g⟩ := t (one p) h
    refine ⟨x,(Seven.sat_conclusion _).mpr ⟨m 0,I,?_⟩⟩
    have u : Slice.down m = one (⟨p,m 0⟩ : {z // (onDomain M d).mem z x}) :=
      funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [u] at g
    exact g

def fixedPart := test Triple.universal Seven.table

theorem sufficient (r : supports M d fixedPart) : Heights.Domain M d :=
  let ⟨h,t⟩ := tested _ _ r
  ⟨h,(true_domain ..).mp t⟩

theorem chain.map {P Q : D → Prop} {k : Nat}
    (f : ∀ d, P d → Q d) (s : chain M P k d) : chain M Q k d := by
  induction k generalizing d with
  | zero => exact f d s
  | succ k ih =>
    obtain ⟨p,x,m,t⟩ := s
    exact ⟨f d p,x,m,ih t⟩

theorem nested (k : Nat) :
    chain M (Heights.Domain M) k d ↔ Heights.Nested M k d := by
  induction k generalizing d with
  | zero => exact Iff.rfl
  | succ k h =>
    exact and_congr_right' (exists_congr fun _ => and_congr_right' h)

theorem complete_stage (k : Nat) (u : KPRules M) (e : Extensional M) :
    TrueIn M (FiniteTarget.sentence k) ↔ ∃ d, chain M (mahlo M) k d := by
  rw [FiniteTarget.meaning]
  exact exists_congr fun _ => (nested k).symm.trans
    ⟨chain.map (fun _ => (domain_iff u e).mp),chain.map (fun _ => (domain_iff u e).mpr)⟩

theorem to_old (k : Nat) (v : TrueIn M (demand k fixedPart)) :
    TrueIn M (FiniteTarget.sentence k) := by
  obtain ⟨x,t⟩ := (read_demand ..).mp v
  exact (FiniteTarget.meaning ..).mpr ⟨x,(nested k).mp (chain.map (fun _ => sufficient) t)⟩

theorem to_list (k : Nat) (u : KPRules M) (e : Extensional M)
    (v : TrueIn M (FiniteTarget.sentence k)) (L : Part) :
    TrueIn M (demand k L) := by
  obtain ⟨x,t⟩ := (complete_stage k u e).mp v
  exact (read_demand ..).mpr ⟨x,chain.map (fun _ => mahlo.supports) t⟩

end RecursiveMahlo

end IIR

/-! The level count of a proof fixes the external finite target. The semantic table
may be chosen after inspecting the program index and depth. Different programs need
not share one table. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Ordinal

theorem toward {a b : Nat} (l : a ≤ b) (g : TrueIn M (sentence b)) :
    TrueIn M (sentence a) := by
  induction l with
  | refl => exact g
  | step _ ih =>
    apply ih
    obtain ⟨d,_,z,_,p⟩ := (meaning ..).mp g
    exact (meaning ..).mpr ⟨z,p⟩

theorem step {a b : Nat} {Γ : Seq n} (l : a ≤ b) (p : SetLogic.Deriv (theory a) Γ) :
    SetLogic.Deriv (theory b) Γ := by
  apply p.replace
  intro A r
  cases r with
  | base k => exact ax_theorem (.base k)
  | step =>
    apply complete
    intro M g
    exact toward l (g .step)

theorem climb (i : Nat) : Provable Heights.theory (sentence i) := by
  apply complete_extensional (.base .extAx) (Increment.pure Heights.pure) (pure i)
  intro D M e t
  have k := Increment.base_kp t
  obtain ⟨w,g⟩ := Origin.has_natural k e
  exact (meaning ..).mpr (Heights.layers ⟨k,e,g⟩ (t .step) i)

theorem into {i : Nat} {Γ : Seq n} (p : SetLogic.Deriv (theory i) Γ) :
    SetLogic.Deriv Heights.theory Γ := by
  apply p.replace
  intro A r
  cases r with
  | base k => exact ax_theorem (.base k)
  | step => exact climb i

def Local := ∀ (n : Nat) (q : PR 2), ∃ k : Nat,
  ∀ {D : Type} {M : Model D} {w d : D} (f : Frame M w), Heights.Nested M k d →
    ∃ V : Space (Digits M w), V.Laws n ∧ Nonempty (Descent.Reading f V q)

theorem weaken (b : Descent.Build) : Local := by
  intro n q
  obtain ⟨j,p⟩ := b n
  refine ⟨j,?_⟩
  intro D M w d f h
  obtain ⟨V,l,v⟩ := p f h
  exact ⟨V,l,v q⟩

theorem same {q : PR 2} (b : Local) (g : Proves q) :
    ∃ i, Provable (theory i) (PR.WF q) := by
  obtain ⟨t,r⟩ := g
  obtain ⟨n,s⟩ := r.sound
  obtain ⟨k,u⟩ := b n q
  refine ⟨k,Increment.in_theory (pure k) q ?_⟩
  intro D M w f h
  obtain ⟨d,v⟩ := (meaning ..).mp h
  obtain ⟨V,a,⟨l⟩⟩ := u f v
  exact Descent.read l (s V (Nat.le_refl _) a)

noncomputable def stage (i : Nat) := o (theory i)
noncomputable def ceiling := sup stage

theorem above (b : Local) : ordinal ≤ ceiling := by
  apply sup_le
  intro c
  obtain ⟨k,l⟩ := same b c.property.1.2
  exact Ordinal.le_trans (line_le ⟨c.property.1.1,l⟩ c.property.2) (le_sup stage k)

theorem bounded (b : Descent.Build) : ordinal ≤ ceiling := above (weaken b)

end
end IIR.FiniteTarget

/-! Tags and addresses for the numerical table. Registration tables, type codes and
data payloads have separate tag spaces. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

abbrev Predicate (A : Type) := A → Prop
abbrev Relation (A : Type) := A → A → Prop

variable (m)
def label : Nat → A
  | 0 => m.zero
  | n+1 => m.succ (label n)

def mark (n : Nat) (a : A) := m.pair (label m n) a

def tower (i : Nat) := mark m 0 (label m i)
def arrow (a b : A) := mark m 1 (m.pair a b)
def sum (a b : A) := mark m 2 (m.pair a b)
def pt := mark m 3 m.zero
def two := mark m 4 m.zero
def path (a x y : A) := mark m 5 (m.pair a (m.pair x y))
def schema (i a b : A) := mark m 6 (m.pair i (m.pair a b))
def family (p x : A) := mark m 7 (m.pair p x)

def badge (a : A) := mark m 0 a
def edge (a x y : A) := mark m 1 (m.pair a (m.pair x y))

def Has (T : Predicate A) (a : A) := T (badge m a)
def Q (T : Predicate A) (a x y : A) := T (edge m a x y)

variable {m}

theorem pairEq {a b c d} : m.pair a b = m.pair c d ↔ a = c ∧ b = d :=
  ⟨m.pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem labels {n l : Nat} : label m n = label m l ↔ n = l := by
  constructor
  · induction n generalizing l with
    | zero =>
      cases l with
      | zero => exact fun _ => rfl
      | succ l => exact fun e => False.elim (m.nonzero _ e.symm)
    | succ n ih =>
      cases l with
      | zero => exact fun e => False.elim (m.nonzero _ e)
      | succ l =>
        intro h
        have t := m.dec (label m n)
        rw [label,label] at h
        rw [h,m.dec] at t
        exact congrArg Nat.succ (ih (Option.some.inj t).symm)
  · rintro rfl
    rfl

theorem markEq {n l : Nat} : mark m n a = mark m l b ↔ n = l ∧ a = b := by
  rw [mark,mark,pairEq,labels]

end Table

end IIR

/-! Require an output only on the valid domain. The two programs may give different
codes for the fibres. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

structure Per (R : Relation A) : Prop where
  rev : ∀ {x y}, R x y → R y x
  comp : ∀ {x y z}, R x y → R y z → R x z

theorem Per.left {R : Relation A} (p : Per R) (e : R x y) : R x x :=
  p.comp e (p.rev e)

theorem Per.right {R : Relation A} (p : Per R) (e : R x y) : R y y :=
  p.left (p.rev e)

def Apart (x : A) : Relation A := fun a b => a = x ∧ b = x

theorem single (x : A) : Per (Apart x) where
  rev h := h.symm
  comp h k := ⟨h.1,k.2⟩

variable (m T)

def TypeEq (a b : A) := Has m T a ∧ Has m T b ∧ Q m T a = Q m T b
def Domain (a : A) := Has m T a ∧ Per (Q m T a)
def Same (a b : A) := TypeEq m T a b ∧ Per (Q m T a)
def Fiber (b x : A) : Relation A := fun u v =>
  ∃ c, m.ap b x = some c ∧ Q m T c u v
def Over (a b d : A) := ∀ x y, Q m T a x y →
  ∃ i j, m.ap b x = some i ∧ m.ap d y = some j ∧ TypeEq m T i j
def Ready (a b : A) := Domain m T a ∧ Over m T a b b

def Pi (a b : A) : Relation A := fun f g =>
  ∀ x y, Q m T a x y → LiftRel (Fiber m T b x) (m.ap f x) (m.ap g y)

def Sigma (a b : A) : Relation A := fun p q =>
  ∃ x y u v, p = m.pair x u ∧ q = m.pair y v ∧ Q m T a x y ∧ Fiber m T b x u v

def Identity (a x y : A) : Relation A := fun e f =>
  Q m T a x y ∧ Apart m.zero e f
def Boolean : Relation A := fun x y => x = y ∧ (x = m.zero ∨ x = m.succ m.zero)

def Sound := ∀ {a : A}, Has m T a → Per (Q m T a)
def Stable (S : Predicate A) := ∀ {a : A}, Has m T a → Has m S a ∧ Q m T a = Q m S a

variable {m T}

theorem typeEqPer (m : Machine A) (T : Predicate A) : Per (TypeEq m T) where
  rev h := ⟨h.2.1,h.1,h.2.2.symm⟩
  comp h k := ⟨h.1,k.2.1,h.2.2.trans k.2.2⟩

theorem Over.fiber (e : Over m T a b d) (r : Q m T a x y) :
    Fiber m T b x = Fiber m T d y := by
  obtain ⟨i,j,h,k,z⟩ := e _ _ r
  funext u v
  simp [Fiber,h,k,z.2.2]

theorem Ready.per (h : Ready m T a b) (s : Sound m T) (r : Q m T a x x) :
    Per (Fiber m T b x) := by
  obtain ⟨i,j,e,_,z⟩ := h.2 _ _ r
  have k : Fiber m T b x = Q m T i := by funext u v; simp [Fiber,e]
  rw [k]
  exact s z.1

theorem pathPer (m : Machine A) (T : Predicate A) (a x y : A) :
    Per (Identity m T a x y) where
  rev h := ⟨h.1,h.2.symm⟩
  comp h k := ⟨h.1,h.2.1,k.2.2⟩

theorem boolPer (m : Machine A) : Per (Boolean m) where
  rev h := ⟨h.1.symm,h.1 ▸ h.2⟩
  comp h k := ⟨h.1.trans k.1,h.2⟩

end Table

end IIR
