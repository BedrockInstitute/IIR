module

public import IIR.Upper.Epochs

@[expose] public section

set_option autoImplicit false

/-! The height of a transitive domain d is the set of ordinals in d. If d satisfies
KP, each of its ordinals has its successor in d. Thus U at that height agrees
pointwise on numbers with the union of the earlier stages U in d. -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph Seven.Recode
variable (f : Frame M w) {F : Operator (Digits M w)} {a b d : D}

def During (M : Model D) {w : D} (F : Operator (Digits M w)) (d : D) (z : Digits M w) :=
  ∃ a, M.mem a d ∧ Origin.Ordinal M a ∧ U M F a z

def height (f : Frame M w) (d : D) : D :=
  ((Origin.dOrdinal .bounded).sep f.kp f.ext Fin.elim0 d).choose

theorem mem_height : M.mem a (height f d) ↔ M.mem a d ∧ Origin.Ordinal M a :=
  ((Origin.dOrdinal .bounded).sep f.kp f.ext Fin.elim0 d).choose_spec a

theorem ordinal_height (t : Transitive M d) : Origin.Ordinal M (height f d) := by
  constructor
  · intro i h j m
    obtain ⟨u,e⟩ := (mem_height f).mp h
    exact (mem_height f).mpr ⟨t u m,e.lower m⟩
  · intro i h
    exact ((mem_height f).mp h).2.1

theorem ord_inside (e : Extensional M) (t : Transitive M d) (x : Digits M d) :
    Origin.Ordinal (onDomain M d) x ↔ Origin.Ordinal M x.val :=
  Seven.Recode.absolute (Origin.dOrdinal .bounded) e t (cons x Fin.elim0)

theorem successor (k : KPRules M) (e : Extensional M) (x : Origin.Ordinal M a) :
    ∃ b, Origin.Ordinal M b ∧ M.mem a b ∧ ∀ y, M.mem y b → M.mem y a ∨ y = a := by
  obtain ⟨b,p,i,c⟩ := add (kp_valid k) e a a
  refine ⟨b,⟨?_,?_⟩,i,c⟩
  · intro u m z l
    rcases c u m with v|rfl
    · exact p z (x.1 _ v _ l)
    · exact p z l
  · intro u m
    rcases c u m with v|rfl
    · exact x.2 u v
    · exact x.1

theorem advance (e : Extensional M) (t : Transitive M d) (k : KPRules (onDomain M d))
    (u : M.mem a d) (x : Origin.Ordinal M a) :
    ∃ b, M.mem b d ∧ Origin.Ordinal M b ∧ M.mem a b := by
  obtain ⟨b,z,q,_⟩ := successor k (ext_domain e t)
    ((ord_inside e t ⟨a,u⟩).mpr x)
  exact ⟨b.val,b.property,(ord_inside e t b).mp z,q⟩

theorem Bounded.top (h : Bounded M w F) (t : Transitive M d) (k : KPRules (onDomain M d)) :
    During M F d = U M F (height f d) := by
  funext z
  apply propext
  have e := ordinal_height f t
  constructor
  · rintro ⟨i,u,b,g⟩
    exact h.later f e ((mem_height f).mpr ⟨u,b⟩) g
  · intro p
    obtain ⟨i,u,b⟩ := (h.stage f e z).mp p
    obtain ⟨v,g⟩ := (mem_height f).mp u
    obtain ⟨j,m,l,r⟩ := advance f.ext t k v g
    exact ⟨j,m,l,(h.stage f l z).mpr ⟨i,r,b⟩⟩

end
end IIR.Epoch

/-! In a single model, collect witnesses for the members of any given input set to
obtain a strict common bound. For a nonmonotone test the successes remain at their
respective earlier ordinals and need not hold at the common bound. -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph
variable (f : Frame M w) {F : Operator (Digits M w)} {a b d I : D}

def Question {D : Type} (M : Model D) (w : D)
    (G : D → (Digits M w → Prop) → Prop) :=
  ∀ {X : Type} {s : Scope D X} {i : X → D} {R : X → Digits M w → Prop},
    s.available i → E s R → Express M .bounded s (fun x => G (i x) (R x))

def Receipt (M : Model D) {w : D} (F : Operator (Digits M w))
    (G : D → (Digits M w → Prop) → Prop) (i y : D) :=
  ∃ a, M.mem a y ∧ Origin.Ordinal M a ∧ ∃ R, M.mem R y ∧
    Record M F R a ∧ G i (Prior M R a)

variable {G : D → (Digits M w → Prop) → Prop}

theorem receiptE (e : Extensional M) (h : Bounded M w F) (g : Question M w G)
    {i y : X → D} (u : s.available i) (v : s.available y) :
    Express M .bounded s (fun x => Receipt M F G (i x) (y x)) := by
  letI : Nonempty D := ⟨w⟩
  unfold Receipt
  apply Express.some v
  apply Express.and (ordinalE e (Scope.extend_last _ _))
  apply Express.some (Scope.extend_prev _ v)
  apply Express.and
  · exact recordE e h (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_last _ _))
  · apply g (Scope.extend_prev _ (Scope.extend_prev _ u))
    exact priorE e (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_last _ _))

include f

theorem Bounded.receipt (h : Bounded M w F) {i : D}
    (p : ∃ a, Origin.Ordinal M a ∧ G i (U M F a)) : ∃ y, Receipt M F G i y := by
  obtain ⟨a,e,u⟩ := p
  obtain ⟨R,r⟩ := h.records f a e
  obtain ⟨y,m,k⟩ := f.kp.pair a R
  rw [← r.prior f e] at u
  exact ⟨y,a,m,e,R,k,r,u⟩

theorem upper (Y : D) :
    ∃ b, Origin.Ordinal M b ∧ ∀ a, M.mem a Y → Origin.Ordinal M a → M.mem a b := by
  obtain ⟨B,t⟩ := (Origin.dOrdinal .bounded).sep f.kp f.ext Fin.elim0 Y
  obtain ⟨b,p,r⟩ := Origin.ordinal_bound f.kp f.ext B
    (fun a u => ((t a).mp u).2)
  exact ⟨b,p,fun a m e => r _ ((t a).mpr ⟨m,e⟩)⟩

theorem Bounded.gather (h : Bounded M w F) (g : Question M w G)
    (p : ∀ i, M.mem i I → ∃ a, Origin.Ordinal M a ∧ G i (U M F a)) :
    ∃ b, Origin.Ordinal M b ∧ ∀ i, M.mem i I → ∃ a, M.mem a b ∧ G i (U M F a) := by
  letI := f.kp.nonempty
  have r : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun x : Digits M I × D => Receipt M F G x.1.val x.2) :=
    receiptE f.ext h g (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
  obtain ⟨B,u⟩ := Express.collect r f.kp
    (fun j => h.receipt f (p j.val j.property))
  obtain ⟨Y,k⟩ := f.kp.union B
  obtain ⟨b,v,c⟩ := upper f Y
  refine ⟨b,v,?_⟩
  intro i m
  obtain ⟨y,l,a,o,e,R,_,q,r⟩ := u ⟨i,m⟩
  rw [q.prior f e] at r
  exact ⟨a,c a (k y l a o) e,r⟩

end
end IIR.Epoch

/-! Transfer histories individually between two models with the same internal numbers.
Only the smaller domain needs a bounded definition of the operator. Comparison with
the ambient history uses just membership induction and extensionality in the ambient
model. -/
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

/-! Return the existence of a strict common bound to the ambient model. The input set
belongs to d, where the operator and the test are interpreted. This requires neither
all external parameters in d nor collection over all external subsets. -/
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

/-! Establish bounded definability of the same numerical operator in the ambient model
and a transitive subdomain. Reflection and collection use the same parameters. -/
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

/-! At any ordinal of the model, combine the base table with earlier registrations.
Each new code is registered exactly once. -/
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

/-! Each code has exactly the same decoding in the base table and at every later stage
where it occurs. Compare only ordinals witnessing actual registrations. -/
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

/-! Criteria for issuing and decoding ordinary type codes. Signatures and carriers
retain two distinct leading tags. -/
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
