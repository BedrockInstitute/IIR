import IIR.Semantics.Part02

set_option autoImplicit false

section
/-! 把任意多参数的反射与一个统一二段公理逐模型比较。用原始参数编码，允许模型的自然数非标准。 -/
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

end

section
/-! 第 n 个靶取 KP 加一条存在句。首域计一层，所以 n 为零时
仍要求一座传递七项域并在该域中满足固定的二段反射原句。 -/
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

end
end IIR.FiniteTarget

end

section
/-! 存在一张固定有限 KPM 公理表，已经能够保证外部逐个公理的全体。外部高度仍是任意标准数。 -/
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

end

section
/-! 一份证明选定层数后即可固定外部有限靶。语义表本身可在
已看到程序号及深度之后另选，不要求所有程序共用一张表。 -/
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

end
end IIR.FiniteTarget

end

section
/-! 数表的标签与地址。每份登记表、类型码和数据载荷各有自己的标签空间。 -/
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

end

section
/-! 只对有效域要求有输出，两个程序的纤维可以不同码。 -/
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

end

section
/-! 解码与纤维的自然性。普通码只查确实适用的自变量。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

theorem Ready.pi (h : Ready m T a b) (s : Sound m T) : Per (Pi m T a b) where
  rev e x y r := by
    obtain ⟨u,v,i,j,t⟩ := e _ _ (h.1.2.rev r)
    rw [← h.2.fiber r] at t
    exact ⟨v,u,j,i,(h.per s (h.1.2.left r)).rev t⟩
  comp e k x y r := by
    obtain ⟨u,v,i,j,t⟩ := e _ _ (h.1.2.left r)
    obtain ⟨v',w,j',p,z⟩ := k _ _ r
    obtain rfl := Option.some.inj (j.symm.trans j')
    exact ⟨u,w,i,p,(h.per s (h.1.2.left r)).comp t z⟩

theorem Ready.sigma (h : Ready m T a b) (s : Sound m T) : Per (Sigma m T a b) where
  rev e := by
    obtain ⟨x,y,u,v,rfl,rfl,r,t⟩ := e
    rw [h.2.fiber r] at t
    exact ⟨y,x,v,u,rfl,rfl,h.1.2.rev r,(h.per s (h.1.2.right r)).rev t⟩
  comp e k := by
    obtain ⟨x,y,u,v,rfl,rfl,r,t⟩ := e
    obtain ⟨y',z,v',w,j,rfl,q,l⟩ := k
    obtain ⟨rfl,rfl⟩ := pairEq.mp j
    rw [← h.2.fiber r] at l
    exact ⟨x,z,u,w,rfl,rfl,h.1.2.comp r q,(h.per s (h.1.2.left r)).comp t l⟩

theorem Over.flip (h : Over m T a b d) (p : Per (Q m T a)) : Over m T a d b := by
  intro x y r
  obtain ⟨i,j,m',n,z⟩ := h _ _ (p.rev r)
  exact ⟨j,i,n,m',(typeEqPer m T).rev z⟩

theorem Over.chain (h : Over m T a b d) (g : Over m T a d e) (p : Per (Q m T a)) :
    Over m T a b e := by
  intro x y r
  obtain ⟨i,j,f,k,t⟩ := h _ _ (p.left r)
  obtain ⟨j',l,k',u,v⟩ := g _ _ r
  obtain rfl := Option.some.inj (k.symm.trans k')
  exact ⟨i,l,f,u,(typeEqPer m T).comp t v⟩

theorem Over.left (h : Over m T a b d) (p : Domain m T a) : Ready m T a b :=
  ⟨p,h.chain (h.flip p.2) p.2⟩

theorem Over.right (h : Over m T a b d) (p : Same m T a c) : Ready m T c d := by
  refine ⟨⟨p.1.2.1,p.1.2.2 ▸ p.2⟩,?_⟩
  unfold Over
  rw [← p.1.2.2]
  exact (h.flip p.2).chain h p.2

theorem Over.pi (h : Over m T a b d) (p : Same m T a c) :
    Pi m T a b = Pi m T c d := by
  funext f g
  unfold Pi
  rw [← p.1.2.2]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  rw [h.fiber (p.2.left r)]

theorem Over.sigma (h : Over m T a b d) (p : Same m T a c) :
    Sigma m T a b = Sigma m T c d := by
  funext f g
  unfold Sigma
  rw [← p.1.2.2]
  apply propext
  refine exists_congr fun x => exists_congr fun y => exists_congr fun u =>
    exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun r => ?_
  rw [h.fiber (p.2.left r)]

end Table

end IIR

end

section
/-! 发过的类型码沿阶段不改解码，已成形的依赖积与和因此不会改变。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

theorem Stable.domain (h : Stable m T S) (p : Domain m T a) : Domain m S a :=
  ⟨(h p.1).1,(h p.1).2 ▸ p.2⟩

theorem Stable.eq (h : Stable m T S) (p : TypeEq m T a b) : TypeEq m S a b :=
  ⟨(h p.1).1,(h p.2.1).1,((h p.1).2.symm.trans p.2.2).trans (h p.2.1).2⟩

theorem Stable.over (h : Stable m T S) (q : Has m T a) (p : Over m T a b d) :
    Over m S a b d := by
  intro x y r
  rw [← (h q).2] at r
  obtain ⟨u,v,i,j,k⟩ := p _ _ r
  exact ⟨u,v,i,j,h.eq k⟩

theorem Stable.ready (h : Stable m T S) (p : Ready m T a b) : Ready m S a b :=
  ⟨h.domain p.1,h.over p.1.1 p.2⟩

theorem Stable.fiber (h : Stable m T S) (p : Ready m T a b) (r : Q m T a x y) :
    Fiber m T b x = Fiber m S b x := by
  obtain ⟨i,j,m',_,p⟩ := p.2 _ _ r
  funext u v
  simp [Fiber,m',(h p.1).2]

theorem Stable.pi (h : Stable m T S) (p : Ready m T a b) :
    Pi m T a b = Pi m S a b := by
  funext f g
  unfold Pi
  rw [← (h p.1.1).2]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  rw [h.fiber p r]

theorem Stable.sigma (h : Stable m T S) (p : Ready m T a b) :
    Sigma m T a b = Sigma m S a b := by
  funext f g
  unfold Sigma
  rw [← (h p.1.1).2]
  apply propext
  refine exists_congr fun x => exists_congr fun y => exists_congr fun u =>
    exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun r => ?_
  rw [h.fiber p r]

theorem Stable.ident (h : Stable m T S) (p : Has m T a) (x y : A) :
    Identity m T a x y = Identity m S a x y := by
  unfold Identity
  rw [(h p).2]

theorem Stable.chain (h : Stable m T S) (k : Stable m S H) : Stable m T H :=
  fun {_} p => ⟨(k (h p).1).1,(h p).2.trans (k (h p).1).2⟩

end Table

end IIR

end

section
/-! 第一次登记一个码时，同时存入关系的全部正位。以后只读这份解码。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

structure Rules (A : Type) where
  valid : Predicate A → A → Prop
  relation : Predicate A → A → Relation A
  more : Predicate A → A → Prop

variable (m : Machine A) (r₀ : Rules A) (T : Predicate A)

def Aux (T : Predicate A) (a : A) := T (mark m 2 a)

/-- 只有确实是部分等价关系时才发码，含有坏程序的候选可以不发。 -/
def Grants (a : A) := r₀.valid T a ∧ Per (r₀.relation T a)
def Adds (a : A) := ¬ Has m T a ∧ Grants r₀ T a

def new (z : A) :=
  (∃ a, z = badge m a ∧ Adds m r₀ T a) ∨
  (∃ a x y, z = edge m a x y ∧ Adds m r₀ T a ∧ r₀.relation T a x y) ∨
  (∃ a, z = mark m 2 a ∧ r₀.more T a)

def Clean := ∀ {a x y}, Q m T a x y → Has m T a

def Empty : Predicate A := fun _ => False
def join (T S : Predicate A) : Predicate A := fun z => T z ∨ S z

def step (m : Machine A) (r₀ : Rules A) (T S : Predicate A) :=
  new m r₀ (join T S)

theorem badgeNew {a : A} : Has m (new m r₀ T) a ↔ Adds m r₀ T a := by
  simp only [Has,new,badge,edge,markEq]
  simp

theorem edgeNew {a x y : A} :
    Q m (new m r₀ T) a x y ↔ Adds m r₀ T a ∧ r₀.relation T a x y := by
  simp only [Q,new,badge,edge,markEq,pairEq]
  simp
  constructor
  · rintro ⟨i,j,k,⟨rfl,rfl,rfl⟩,v⟩
    exact v
  exact fun h => ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩

theorem auxNew {a : A} : Aux m (new m r₀ T) a ↔ r₀.more T a := by
  simp only [Aux,new,badge,edge,markEq]
  simp

end Table

end IIR

end

section
/-! 将任一有界可表达的一步运算按模型内数字高度展开。递归时只能读到严格较小的行。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

abbrev Operator (N : Type) := (N → Prop) → N → Prop
variable (f : Frame M w)

def Mark (R : D) (i z : Digits M w) := M.mem (f.ops.join i z).val R
def Earlier (R : D) (i z : Digits M w) :=
  ∃ j : Digits M w, M.mem j.val i.val ∧ Mark f R j z

def Segment (F : Operator (Digits M w)) (R : D) (k : Digits M w) :=
  ∀ i : Digits M w, M.mem i.val k.val →
    ∀ z, Mark f R i z ↔ F (Earlier f R i) z

def Full (F : Operator (Digits M w)) (R : D) :=
  ∀ i z, Mark f R i z ↔ F (Earlier f R i) z

def Visible (F : Operator (Digits M w)) : Prop :=
  ∀ {X : Type} {s : Scope D X} {R : X → D} {i z : X → Digits M w},
    s.available R → Named s i → Named s z →
    Express M .bounded s (fun x => F (Earlier f (R x) (i x)) (z x))

theorem namedJoin {i z : X → Digits M w} (hi : Named s i) (hz : Named s z) :
    Named s (fun x => f.ops.join (i x) (z x)) := f.name₂ Algebra.join hi hz

theorem visibleMark {R : X → D} {i z : X → Digits M w}
    (hR : s.available R) (hi : Named s i) (hz : Named s z) :
    Express M .bounded s (fun x => Mark f (R x) (i x) (z x)) := by
  apply Named.use (namedJoin f hi hz) (P := fun x u => M.mem u.val (R x))
  exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ hR)

theorem visibleEarlier {R : X → D} {i z : X → Digits M w}
    (hR : s.available R) (hi : Named s i) (hz : Named s z) :
    Express M .bounded s (fun x => Earlier f (R x) (i x) (z x)) := by
  unfold Earlier
  apply Express.bex
  apply Express.and
  · exact Named.lower (Named.of_var f.ext (Scope.extend_last _ _)) (hi.under _)
  · exact visibleMark f (Scope.extend_prev _ hR)
      (Named.of_var f.ext (Scope.extend_last _ _)) (hz.under _)

variable {f} {F : Operator (Digits M w)}
theorem Visible.segment (v : Visible f F) {R : X → D} {k : X → Digits M w}
    (hR : s.available R) (hk : Named s k) :
    Express M .bounded s (fun x => Segment f F (R x) (k x)) := by
  unfold Segment
  apply Express.ball
  apply Express.imp
  · exact Named.lower (Named.of_var f.ext (Scope.extend_last _ _)) (hk.under _)
  apply Express.ball
  apply Express.iff
  · apply visibleMark
    · exact Scope.extend_prev _ (Scope.extend_prev _ hR)
    · apply Named.of_var f.ext
      exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Named.of_var f.ext (Scope.extend_last _ _)
  · apply v
    · exact Scope.extend_prev _ (Scope.extend_prev _ hR)
    · apply Named.of_var f.ext
      exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Named.of_var f.ext (Scope.extend_last _ _)

variable {i j k l : Digits M w} {R S : D}

theorem sameEarlier (p : ∀ j : Digits M w, M.mem j.val i.val →
    ∀ z, Mark f R j z ↔ Mark f S j z) : Earlier f R i = Earlier f S i := by
  funext z
  exact propext (exists_congr fun _ => and_congr_right fun h => p _ h z)

theorem Segment.agree (p : Segment f F R k) (q : Segment f F S l)
    (a : M.mem i.val k.val) (b : M.mem i.val l.val) :
    ∀ z, Mark f R i z ↔ Mark f S i z := by
  let P (u : Digits M w) :=
    M.mem u.val k.val → M.mem u.val l.val → ∀ z, Mark f R u z ↔ Mark f S u z
  have d : Express M .bounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.imp (Express.mem (Scope.only _) (Scope.const _ _))
    apply Express.imp (Express.mem (Scope.only _) (Scope.const _ _))
    apply Express.ball
    apply Express.iff <;> apply visibleMark
    all_goals first | exact Scope.const _ _
                      | apply Named.of_var f.ext; exact Scope.extend_prev _ (Scope.only _)
                      | exact Named.of_var f.ext (Scope.extend_last _ _)
  suffices ∀ u, P u from this i a b
  apply d.on_digits f.kp
  intro u ih c d z
  rw [p u c z,q u d z]
  rw [sameEarlier (f := f) (R := R) (S := S) (i := u)
        (fun j m => ih j m (f.nat.hereditary _ k.property c m)
          (f.nat.hereditary _ l.property d m))]

/-- 任意关于两个内数的有界谓词都能收成一张配对位表。 -/
theorem chart (f : Frame M w) (P : Digits M w → Digits M w → Prop)
    (e : ∀ {X : Type} {s : Scope D X} {i z : X → Digits M w},
      Named s i → Named s z → Express M .bounded s (fun x => P (i x) (z x))) :
    ∃ R, ∀ i z, Mark f R i z ↔ P i z := by
  let Q (x : Digits M w) := ∃ i z, f.ops.join i z = x ∧ P i z
  have q : Express M .bounded (Scope.one Subtype.val) Q := by
    unfold Q
    apply Express.bex
    apply Express.bex
    apply Express.and
    · apply Named.equal
      · apply namedJoin
        · apply Named.of_var f.ext
          exact Scope.extend_prev _ (Scope.extend_last _ _)
        · exact Named.of_var f.ext (Scope.extend_last _ _)
      · apply Named.of_var f.ext
        exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
    · apply e
      · apply Named.of_var f.ext
        exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Named.of_var f.ext (Scope.extend_last _ _)
  obtain ⟨U,_,u⟩ := q.sep f.kp
  refine ⟨U,fun i z => (u (f.ops.join i z)).trans ⟨?_,fun h => ⟨i,z,rfl,h⟩⟩⟩
  rintro ⟨j,t,b,c⟩
  obtain ⟨rfl,rfl⟩ := f.pair_law.inject b
  exact c

theorem Visible.succ (v : Visible f F) (p : Segment f F R k) :
    ∃ S, Segment f F S (f.succ k) := by
  let P (i z : Digits M w) :=
    (M.mem i.val k.val ∧ Mark f R i z) ∨ (i = k ∧ F (Earlier f R k) z)
  obtain ⟨S,c⟩ := chart f P (by
    intro X s i z hi hz
    unfold P
    have hk := @Named.fixed D X M w s f.ext k
    exact ((Named.lower hi hk).and (visibleMark f (s.const _) hi hz)).or
      ((Named.equal hi hk).and (v (s.const _) hk hz)))
  have old (i : Digits M w) (a : M.mem i.val k.val) (z) : Mark f R i z ↔ Mark f S i z := by
    have b : i ≠ k := fun q => f.no_self _ (q ▸ a)
    rw [c]
    simp only [P,a,b,true_and,false_and,or_false]
  refine ⟨S,?_⟩
  intro i d z
  rcases f.below.mp d with a|rfl
  · rw [← old i a,p i a,sameEarlier (f := f) (R := R) (S := S) (i := i)
        (fun j b => old j (f.nat.hereditary _ k.property a b))]
  · rw [c,← sameEarlier old]
    simp only [P,f.no_self,false_and,true_and,false_or]

end
end IIR.Numeric

end
