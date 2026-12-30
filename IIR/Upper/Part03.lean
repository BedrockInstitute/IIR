import IIR.Upper.Part02

set_option autoImplicit false

section
/-! 在有共同内数域的两个模型之间逐张搬移履历。只在小域中要求算子有界可表达，
将所得结果同母域履历比较时，母域只用成员归纳和外延。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {d : D} (t : Transitive M d) (h : M.mem w d)
variable {F : Operator (Digits M w)}

def toOuter (R : Inner M h → Prop) (z : Digits M w) := R (down t h z)
def toInner (F : Operator (Digits M w)) : Operator (Inner M h) :=
  fun R z => F (toOuter t h R) (forget z)

def inQuestion (G : D → (Digits M w → Prop) → Prop) :
    Digits M d → (Inner M h → Prop) → Prop :=
  fun i R => G i.val (toOuter t h R)

def inCondition (P : (Digits M w → Prop) → (Digits M w → Prop) → Prop) :
    (Inner M h → Prop) → (Inner M h → Prop) → Prop :=
  fun R S => P (toOuter t h R) (toOuter t h S)

theorem sameEntry (R i : Digits M d) (z : Digits M w) :
    Entry (onDomain M d) R i (down t h z) ↔ Entry M R.val i.val z := by
  constructor
  · rintro ⟨p,m,b⟩
    exact ⟨p.val,m,(Seven.ordered_domain t p i (down t h z).val).mp b⟩
  · rintro ⟨p,m,b⟩
    exact ⟨⟨p,t R.property m⟩,m,(Seven.ordered_domain t _ i (down t h z).val).mpr b⟩

theorem samePrior (R a : Digits M d) :
    toOuter t h (Prior (onDomain M d) R a) = Prior M R.val a.val := by
  funext z
  apply propext
  constructor
  · rintro ⟨i,l,c⟩
    exact ⟨i.val,l,(sameEntry t h R i z).mp c⟩
  · rintro ⟨i,l,c⟩
    exact ⟨⟨i,t a.property l⟩,l,(sameEntry t h R ⟨i,t a.property l⟩ z).mpr c⟩

theorem Record.outside {R a : Digits M d}
    (r : Record (onDomain M d) (toInner t h F) R a) : Record M F R.val a.val := by
  intro i m z
  let j : Digits M d := ⟨i,t a.property m⟩
  rw [← sameEntry t h R j z,r j m]
  unfold toInner
  rw [samePrior]
  rfl

variable (f : Frame M w) (k : KPRules (onDomain M d))
include t f k in
theorem localFrame : Frame (onDomain M d) (⟨w,h⟩ : Digits M d) :=
  ⟨k,ext_domain f.ext t,(Arith.satNatSet (ext_domain f.ext t) (cons ⟨w,h⟩ Fin.elim0) 0).mp
    ((matrix_same (A := Arith.NatSet 0) Arith.mNatSet t (cons ⟨w,h⟩ Fin.elim0)).mpr
      ((Arith.satNatSet f.ext _ _).mpr f.nat))⟩

include f k in
theorem sameStage (v : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h F))
    (a : Digits M d) (e : Origin.Ordinal M a.val) :
    toOuter t h (U (onDomain M d) (toInner t h F) a) = U M F a.val := by
  let u := localFrame t h f k
  have b := (ord_inside f.ext t a).mpr e
  obtain ⟨R,r⟩ := v.records u a b
  rw [← r.prior u b,samePrior,(r.outside t h).prior f e]

end
end IIR.Epoch

end

section
/-! 把共同严格界的存在带回母域。输入集须为 d 的成员，算子及检验按 d 内读取。
不要求 d 含全部外部参数，也没有把外部全体子集代入收集。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {d I : D} (t : Transitive M d) (h : M.mem w d)
variable (f : Frame M w) (k : KPRules (onDomain M d))
variable {F : Operator (Digits M w)}
variable {G : D → (Digits M w → Prop) → Prop}
include f k

theorem gatherInside (v : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h F))
    (g : Question (onDomain M d) ⟨w,h⟩ (inQuestion t h G)) (l : M.mem I d)
    (p : ∀ i, M.mem i I → ∃ a, M.mem a d ∧ Origin.Ordinal M a ∧ G i (U M F a)) :
    ∃ b, M.mem b d ∧ Origin.Ordinal M b ∧
      ∀ i, M.mem i I → ∃ a, M.mem a b ∧ G i (U M F a) := by
  let u := localFrame t h f k
  obtain ⟨b,e,q⟩ := v.gather u g (I := ⟨I,l⟩) (by
    intro i m
    obtain ⟨a,r,o,z⟩ := p i.val m
    refine ⟨⟨a,r⟩,(ord_inside f.ext t _).mpr o,?_⟩
    unfold inQuestion
    rw [sameStage t h f k v _ o]
    exact z)
  refine ⟨b.val,b.property,(ord_inside f.ext t _).mp e,?_⟩
  intro i m
  obtain ⟨a,r,z⟩ := q ⟨i,t l m⟩ m
  refine ⟨a.val,r,?_⟩
  unfold inQuestion at z
  rw [sameStage t h f k v a ((ord_inside f.ext t a).mp (e.lower r))] at z
  exact z

omit f k in
def Screen {D : Type} (M : Model D) (w : D) (G : Digits M w → (Digits M w → Prop) → Prop) :=
  ∀ {X : Type} {s : Scope D X} {i : X → Digits M w} {R : X → Digits M w → Prop},
    Named s i → E s R → Express M .bounded s (fun x => G (i x) (R x))

variable {H : Digits M w → (Digits M w → Prop) → Prop}

omit f k in
def over (M : Model D) {w : D} (H : Digits M w → (Digits M w → Prop) → Prop) :=
  fun i R => ∃ z : Digits M w, i = z.val ∧ H z R

omit f k in
theorem overE (e : Extensional M) (g : Screen M w H) : Question M w (over M H) := by
  intro X s i R a b
  unfold over
  apply Express.bex
  apply Express.and
  · exact Express.eq e (Scope.extend_prev _ a) (Scope.extend_last _ _)
  · apply g
    · exact Named.of_var e (Scope.extend_last _ _)
    · exact b.under _

omit f k in
def inScreen (H : Digits M w → (Digits M w → Prop) → Prop) :
    Inner M h → (Inner M h → Prop) → Prop :=
  fun i R => H (forget i) (toOuter t h R)

theorem gatherDigits (v : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h F))
    (g : Screen (onDomain M d) ⟨w,h⟩ (inScreen t h H)) (l : M.mem I d)
    (c : Seven.Graph.sub M.mem I w)
    (p : ∀ i : Digits M w, M.mem i.val I →
      ∃ a, M.mem a d ∧ Origin.Ordinal M a ∧ H i (U M F a)) :
    ∃ b, M.mem b d ∧ Origin.Ordinal M b ∧
      ∀ i : Digits M w, M.mem i.val I → ∃ a, M.mem a b ∧ H i (U M F a) := by
  have good : Question (onDomain M d) ⟨w,h⟩ (inQuestion t h (over M H)) := by
    intro X s i R a b
    refine (overE (ext_domain f.ext t) g a b).transport ?_
    intro x
    constructor
    · rintro ⟨z,q,r⟩
      exact ⟨forget z,congrArg Subtype.val q,r⟩
    · rintro ⟨z,q,r⟩
      exact ⟨down t h z,Subtype.ext q,r⟩
  obtain ⟨b,m,e,a⟩ := gatherInside t h f k v good l (by
    intro i y
    obtain ⟨j,n,o,r⟩ := p ⟨i,c i y⟩ y
    exact ⟨j,n,o,⟨i,c i y⟩,rfl,r⟩)
  refine ⟨b,m,e,?_⟩
  intro z y
  obtain ⟨j,n,u,q,r⟩ := a z.val y
  obtain rfl := (show z = u from Subtype.ext q)
  exact ⟨j,n,r⟩

end
end IIR.Epoch

end

section
/-! 同一个数值算子在母域和传递子域中的有界性。反射和收集使用同一组参数。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Epoch

def Check (v : View m M w) (F : Operator A) :=
  ∀ {X : Type} {s : Scope D X} {R : X → A → Prop} {i : X → A},
    Seen v s R → Seen v s i → Seen v s (fun x => F (R x) (i x))

def Dual (v : View m M w) (P : (A → Prop) → (A → Prop) → Prop) :=
  ∀ {X : Type} {s : Scope D X} {R S : X → A → Prop},
    Seen v s R → Seen v s S → Seen v s (fun x => P (R x) (S x))

def Select (v : View m M w) (P : A → (A → Prop) → Prop) :=
  ∀ {X : Type} {s : Scope D X} {R : X → A → Prop} {i : X → A},
    Seen v s i → Seen v s R → Seen v s (fun x => P (i x) (R x))

theorem reader (v : View m M w) {i : X → Digits M w} (a : Named s i) :
    Seen v s (fun x => v.read (i x)) := by
  constructor
  show Term v _ _
  unfold Term
  simp only [v.forth]
  exact @a

theorem translate (v : View m M w) {F : Operator A} (h : Check v F) :
    Bounded M w (fun r z => F (fun x => r (v.code x)) (v.read z)) := by
  intro X s R i a b
  exact (h (Seen.table v a) (reader v b)).atFact

theorem test (v : View m M w) {P} (h : Dual v P) :
    Condition M w (fun r q => P (fun x => r (v.code x)) (fun x => q (v.code x))) := by
  intro X s R S a b
  exact (h (Seen.table v a) (Seen.table v b)).atFact

theorem sample (v : View m M w) {P} (h : Select v P) :
    Screen M w (fun z r => P (v.read z) (fun x => r (v.code x))) := by
  intro X s i R a b
  exact (h (reader v a) (Seen.table v b)).atFact

variable (f : Frame M w) {d : D} (l : Transitive M d) (e : M.mem w d)
  (u : Frame (onDomain M d) ⟨w,e⟩) {F : Operator (Digits M w)}

theorem parent (h : Check (actual f) F) : Bounded M w F := translate _ h

theorem child (h : Check (within f l e u) F) :
    Bounded (onDomain M d) ⟨w,e⟩ (toInner l e F) := translate _ h

theorem request {P} (h : Dual (within f l e u) P) :
    Condition (onDomain M d) ⟨w,e⟩ (inCondition l e P) := test _ h

theorem subject {P} (h : Select (within f l e u) P) :
    Screen (onDomain M d) ⟨w,e⟩ (inScreen l e P) := sample _ h

end
end Arithmetic

end IIR

end

section
/-! 在真实模型中的任意序数处合并底表与早阶段登记。每个新码只有唯一一次登记。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

structure Run (M : Model D) (w : D) (m : Machine (Digits M w)) where
  frame : Frame M w
  rules : Rules (Digits M w)
  seed : Predicate (Digits M w)
  clean : Clean m seed
  sound : Sound m seed
  shown : Bounded M w (step m rules seed)

namespace Run
variable (r : Run M w m)

def state (a : D) := join r.seed (U M (step m r.rules r.seed) a)
def award (a : D) := Adds m r.rules (r.state a)

theorem row (e : Origin.Ordinal M a) (x : Digits M w) :
    r.state a x ↔ r.seed x ∨ ∃ i, M.mem i a ∧ new m r.rules (r.state i) x :=
  or_congr Iff.rfl (Bounded.stage r.frame r.shown e x)

theorem later (e : Origin.Ordinal M a) (u : M.mem i a) {x} (v : r.state i x) :
    r.state a x :=
  v.imp id (Bounded.later r.frame r.shown e u)

theorem has (e : Origin.Ordinal M a) (k : Digits M w) :
    Has m (r.state a) k ↔ Has m r.seed k ∨ ∃ i, M.mem i a ∧ r.award i k :=
  (r.row e _).trans (or_congr Iff.rfl (exists_congr fun _ =>
    and_congr Iff.rfl (badgeNew ..)))

theorem links (e : Origin.Ordinal M a) (k x y : Digits M w) :
    Q m (r.state a) k x y ↔ Q m r.seed k x y ∨
      ∃ i, M.mem i a ∧ r.award i k ∧ r.rules.relation (r.state i) k x y :=
  (r.row e _).trans (or_congr Iff.rfl (exists_congr fun _ =>
    and_congr Iff.rfl (edgeNew ..)))

theorem extra (e : Origin.Ordinal M a) (k : Digits M w) :
    Aux m (r.state a) k ↔ Aux m r.seed k ∨ ∃ i, M.mem i a ∧ r.rules.more (r.state i) k :=
  (r.row e _).trans (or_congr Iff.rfl (exists_congr fun _ =>
    and_congr Iff.rfl (auxNew ..)))

theorem unique (e : Origin.Ordinal M i) (l : Origin.Ordinal M j)
    (p : r.award i k) (q : r.award j k) : i = j := by
  rcases Origin.compare r.frame.kp r.frame.ext _ _ e l with s|s|s
  · exact False.elim (q.1 ((r.has l k).mpr (.inr ⟨i,s,p⟩)))
  · exact s
  · exact False.elim (p.1 ((r.has e k).mpr (.inr ⟨j,s,q⟩)))

end Run
end
end Table

end IIR

end

section
/-! 各码的解码在底表和任一后续阶段之间严格一致。只比较实有登记的序数。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

namespace Run
variable (r : Run M w m)

theorem before (e : Origin.Ordinal M a) : Stable m r.seed (r.state a) := by
  intro k p
  refine ⟨Or.inl p,?_⟩
  funext x y
  rw [r.links e]
  apply propext
  refine ⟨Or.inl,?_⟩
  rintro (h|⟨i,_,v,_⟩)
  · exact h
  exact False.elim (v.1 (Or.inl p))

theorem decode (e : Origin.Ordinal M a) (p : M.mem i a) (v : r.award i k) :
    Q m (r.state a) k = r.rules.relation (r.state i) k := by
  funext x y
  rw [r.links e]
  apply propext
  refine ⟨?_,fun h => Or.inr ⟨i,p,v,h⟩⟩
  rintro (h|⟨j,g,z,l⟩)
  · exact False.elim (v.1 (Or.inl (r.clean h)))
  obtain rfl := r.unique (e.lower p) (e.lower g) v z
  exact l

theorem keep (e : Origin.Ordinal M a) (l : M.mem b a) :
    Stable m (r.state b) (r.state a) := by
  intro k p
  refine ⟨r.later e l p,?_⟩
  rcases (r.has (e.lower l) k).mp p with z|⟨i,g,v⟩
  · exact (r.before (e.lower l) z).2.symm.trans (r.before e z).2
  rw [r.decode (e.lower l) g v,r.decode e (e.1 _ l _ g) v]

theorem cleanAt (e : Origin.Ordinal M a) : Clean m (r.state a) := by
  intro k x y h
  apply (r.has e _).mpr
  rcases (r.links e _ _ _).mp h with p|⟨i,g,v,_⟩
  · exact Or.inl (r.clean p)
  exact Or.inr ⟨i,g,v⟩

theorem soundAt (e : Origin.Ordinal M a) : Sound m (r.state a) := by
  intro k p
  rcases (r.has e k).mp p with z|⟨i,g,v⟩
  · rw [← (r.before e z).2]
    exact r.sound z
  rw [r.decode e g v]
  exact v.2.2

theorem accept (e : Origin.Ordinal M a) (l : M.mem b a)
    (h : Grants r.rules (r.state b) k) : Has m (r.state a) k := by
  by_cases p : Has m (r.state b) k
  · exact r.later e l p
  exact (r.has e _).mpr (.inr ⟨b,l,p,h⟩)

end Run

end
end Table

end IIR

end

section
/-! 普通类型构造的发码判据和解码。签名与载体保留独立的两个首标签。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable (m)
def Additional (k : A) := (∃ u, k = mark m 6 u) ∨ ∃ u, k = mark m 7 u
def base (r : Rules A) : Rules A where
  valid T k :=
    k = pt m ∨ k = two m ∨
    (∃ a b, k = arrow m a b ∧ Ready m T a b) ∨
    (∃ a b, k = sum m a b ∧ Ready m T a b) ∨
    (∃ a x y, k = path m a x y ∧ Has m T a ∧ Q m T a x x ∧ Q m T a y y) ∨
    Additional m k ∧ r.valid T k
  relation T k x y :=
    k = pt m ∧ Apart m.zero x y ∨ k = two m ∧ Boolean m x y ∨
    (∃ a b, k = arrow m a b ∧ Pi m T a b x y) ∨
    (∃ a b, k = sum m a b ∧ Sigma m T a b x y) ∨
    (∃ a u v, k = path m a u v ∧ Identity m T a u v x y) ∨
    Additional m k ∧ r.relation T k x y
  more := r.more

variable (r₀ : Rules A) (T : Predicate A)

theorem noTower (i : Nat) : ¬(base m r₀).valid T (tower m i) := by
  simp [base,pt,two,Additional,arrow,sum,path,tower,markEq]

theorem ptYes : (base m r₀).valid T (pt m) := .inl rfl
theorem twoYes : (base m r₀).valid T (two m) := .inr (.inl rfl)

theorem piYes (a b : A) :
    (base m r₀).valid T (arrow m a b) ↔ Ready m T a b := by
  simp [base,pt,two,Additional,arrow,sum,path,markEq,pairEq,and_assoc]

theorem sumYes (a b : A) :
    (base m r₀).valid T (sum m a b) ↔ Ready m T a b := by
  simp [base,pt,two,Additional,arrow,sum,path,markEq,pairEq,and_assoc]

theorem pathYes (a x y : A) : (base m r₀).valid T (path m a x y) ↔
    Has m T a ∧ Q m T a x x ∧ Q m T a y y := by
  simp [base,pt,two,Additional,arrow,sum,path,markEq,pairEq,and_assoc]

theorem ptRel : (base m r₀).relation T (pt m) = Apart m.zero := by
  funext u v
  simp [base,pt,two,Additional,arrow,sum,path,markEq]

theorem twoRel : (base m r₀).relation T (two m) = Boolean m := by
  funext u v
  simp [base,pt,two,Additional,arrow,sum,path,markEq]

theorem arrowRel (a b : A) : (base m r₀).relation T (arrow m a b) = Pi m T a b := by
  funext u v
  simp [base,pt,two,Additional,arrow,sum,path,markEq,pairEq,and_assoc]

theorem sumRel (a b : A) : (base m r₀).relation T (sum m a b) = Sigma m T a b := by
  funext u v
  simp [base,pt,two,Additional,arrow,sum,path,markEq,pairEq,and_assoc]

theorem pathRel (a x y : A) : (base m r₀).relation T (path m a x y) = Identity m T a x y := by
  funext u v
  simp [base,pt,two,Additional,arrow,sum,path,markEq,pairEq,and_assoc]

theorem moreYes {k : A} (e : Additional m k) :
    (base m r₀).valid T k ↔ r₀.valid T k := by
  rcases e with ⟨w,rfl⟩|⟨w,rfl⟩ <;> simp [base,pt,two,Additional,arrow,sum,path,markEq]

theorem moreRel {k : A} (e : Additional m k) :
    (base m r₀).relation T k = r₀.relation T k := by
  funext x y
  rcases e with ⟨w,rfl⟩|⟨w,rfl⟩ <;> simp [base,pt,two,Additional,arrow,sum,path,markEq]

end Table

end IIR

end

section
/-! 普通码的首发理由在扩表后仍成立。这里没有全体载体均已发码的假设。 -/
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

/-- 只需在每个已发码上找到先行表，普通码的五个判据就同时可以搬运。 -/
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

end

section
/-! 各阶段解码有唯一首发依据，层标增添留到层间交接。 -/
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

end

section
/-! 把部分等价关系、首次登记和取并译为有界检查。 -/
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

end

section
/-! 码、已注册类型的关系相等及纤维条件可在当前数字表内读取。 -/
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

end
