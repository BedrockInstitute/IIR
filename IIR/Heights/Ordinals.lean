module

public import IIR.Constructible.Admissibility

@[expose] public section

set_option autoImplicit false

/-!
# Calibration against the two reflection definitions

We use the parameterized ∀x ∃y Δ₀ convention here. Dybjer and Setzer,
Induction-Recursion and Initial Algebras, §6.1, first use reflection
to arbitrary lower layers, then to admissible ones. At neither step
do we assume KP of the original layer in the definition of the test.
-/
namespace MahloDomains.Godel.DS
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α X : D}

def Regular (M : Model D) (w α : D) :=
  Origin.Ordinal M α ∧ ∃ X, Layer M w α X ∧ Basic M w α X

def Inaccessible (M : Model D) (w α : D) :=
  Regular M w α ∧ ∀ γ, M.mem γ α → ∃ β, M.mem β α ∧ M.mem γ β ∧ Regular M w β

def Test (P : D → Prop) (M : Model D) (w α X : D) :=
  (∃ ξ, M.mem ξ α) ∧ ∀ {n} (A : F (n+2)), Matrix A →
    ∀ ρ, Members M X ρ → Parameters.answers M X A ρ →
      ∃ β, M.mem β α ∧ P β ∧
        ∃ Y, Layer M w β Y ∧ Members M Y ρ ∧ Parameters.answers M Y A ρ

def Recursive (M : Model D) (w α : D) :=
  Origin.Ordinal M α ∧ ∃ X, Layer M w α X ∧ Test (Regular M w) M w α X

def Strong (M : Model D) (w α : D) :=
  Origin.Ordinal M α ∧ ∃ X, Layer M w α X ∧ Test (Inaccessible M w) M w α X

theorem basic {P : D → Prop} (h : Test P M w α X) : Basic M w α X := by
  refine ⟨h.1,?_⟩
  intro n A b ρ v t
  obtain ⟨β,l,_,r⟩ := h.2 A b ρ v t
  exact ⟨β,l,r⟩

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem regular : Regular M w α ↔ Degree M w 0 α := by
  constructor
  · rintro ⟨t,X,p,h⟩
    exact ⟨X,h.admissible k e o t p⟩
  rintro ⟨X,h⟩
  exact ⟨h.1,X,h.2.1,h.basic k e o⟩

theorem inaccessible : Inaccessible M w α ↔ Degree M w 1 α := by
  rw [Inaccessible,Degree]
  apply and_congr (regular k e o)
  exact forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => regular k e o

theorem matchTest (P : D → Prop) (i : Nat) (g : ∀ β, P β ↔ Degree M w i β)
    (p : Layer M w α X) (t : Origin.Ordinal M α) :
    Test P M w α X ↔ mahlo M X := by
  constructor
  · intro u
    have a := (basic u).admissible k e o t p
    apply (mahloSet k e o a).mp
    apply (targets k e o a i).mpr
    intro n A b ρ v r
    obtain ⟨β,l,q,Y,h,d⟩ := u.2 A b ρ v r
    have j := (g β).mp q
    have s := j
    rw [degrees k e o] at s
    obtain ⟨Z,z⟩ := s.base
    have eq := h.unique k e ((atAdmissible k e o).mpr z).2.1
    exact ⟨β,l,j,Y,eq.symm ▸ (atAdmissible k e o).mpr z,d⟩
  intro u
  have a : Admissible M w α X := ⟨t,p,u.1,fun _ b => u.2 (.base b)⟩
  refine ⟨(a.basic k e o).1,?_⟩
  intro n A b ρ v r
  obtain ⟨β,l,y,Y,h,d⟩ := (targets k e o a i).mp ((mahloSet k e o a).mpr u) A b ρ v r
  exact ⟨β,l,(g _).mpr y,Y,h.2.1,d⟩

theorem recursive : Recursive M w α ↔ Mahlo M w α := by
  constructor
  · rintro ⟨t,_,p,r⟩
    exact (onOrdinal k e o t p).mpr
      ((matchTest k e o _ 0 (fun _ => regular k e o) p t).mp r)
  rintro ⟨X,a,r⟩
  exact ⟨a.1,X,a.2.1,(matchTest k e o _ 0 (fun _ => regular k e o) a.2.1 a.1).mpr
    ((mahloSet k e o a).mp r)⟩

theorem strong : Strong M w α ↔ Recursive M w α := by
  rw [recursive k e o]
  constructor
  · rintro ⟨t,_,p,r⟩
    exact (onOrdinal k e o t p).mpr
      ((matchTest k e o _ 1 (fun _ => inaccessible k e o) p t).mp r)
  rintro ⟨X,a,r⟩
  exact ⟨a.1,X,a.2.1,(matchTest k e o _ 1 (fun _ => inaccessible k e o) a.2.1 a.1).mpr
    ((mahloSet k e o a).mp r)⟩

theorem predicate : Recursive M w = Mahlo M w :=
  funext fun _ => propext (recursive k e o)

theorem point (α : D) (n : Nat) :
    Sat M (one α) (Stages.domains n) ↔ chain M (Recursive M w) n α := by
  rw [predicate k e o,specified k e o]

theorem stageAt (n : Nat) : Models M (stage n) ↔ ∃ α, chain M (Recursive M w) n α := by
  rw [predicate k e o,row k e o]

theorem allStages : Models M external ↔ ∀ n, ∃ α, chain M (Recursive M w) n α := by
  rw [predicate k e o,series k e o]

end MahloDomains.Godel.DS

/-!
# Intervals long enough to hold all smaller ordinals

Iterating the least ordinal containing both arguments with one
argument fixed at a gives a strictly increasing sequence above a.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Godel Godel.Processor
variable {D : Type} {M : Model D} {n : Nat} {a b x y z : D}

def Higher (M : Model D) (a b y : D) :=
  Origin.Ordinal M y ∧ M.mem a y ∧ M.mem b y

def Bump (M : Model D) (a b y : D) :=
  Higher M a b y ∧ ∀ z, M.mem z y → ¬ Higher M a b z

def dHigher : Defines .bounded (n := 3)
    (fun _ M ρ => Higher M (ρ 1) (ρ 2) (ρ 0)) := by
  unfold Higher
  repeat' first | apply Origin.atOrdinal | formula_step

def dBump {u v w : Val n} (i : Formula.Index u) (j : Formula.Index v) (l : Formula.Index w) :
    Defines .bounded (n := n)
      (fun D M ρ => Bump M (u D M ρ) (v D M ρ) (w D M ρ)) := by
  apply at3 (P := fun _ => Bump) _ i j l
  unfold Bump Higher
  repeat' first | apply Origin.atOrdinal | formula_step

def rowStep : Processor where
  relates M a _ b y _ := (¬ Origin.Ordinal M b ∧ y = a) ∨
    (Origin.Ordinal M b ∧ Bump M a b y)
  bounded := by repeat' first | apply dBump | apply Origin.atOrdinal | formula_step

variable (k : KPRules M) (e : Extensional M)
include k e

theorem bump (p : Origin.Ordinal M a) (q : Origin.Ordinal M b) : ∃ z, Bump M a b z := by
  apply Origin.minimal k e dHigher (cons a (one b))
  obtain ⟨s,u,v⟩ := k.pair a b
  obtain ⟨t,o,r⟩ := aboveAny k e s
  exact ⟨t,o,r a u p,r b v q⟩

theorem Bump.unique (p : Bump M a b y) (q : Bump M a b z) : y = z := by
  rcases Origin.compare k e y z p.1.1 q.1.1 with h|h|h
  · exact (q.2 _ h p.1).elim
  · exact h
  exact (p.2 _ h q.1).elim

theorem higherRow (p : Origin.Ordinal M a) : rowStep.Advances M a a := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x
    by_cases t : Origin.Ordinal M x
    · obtain ⟨z,u⟩ := bump k e p t
      exact ⟨z,z,.inr ⟨t,u⟩⟩
    exact ⟨a,a,.inl ⟨t,rfl⟩⟩
  · rintro b y z ⟨_,s⟩ ⟨_,t⟩
    rcases s with ⟨g,rfl⟩|⟨g,h⟩ <;> rcases t with ⟨v,rfl⟩|⟨v,u⟩
    · rfl
    · exact (g v).elim
    · exact (v g).elim
    exact h.unique k e u
  · rintro b z ⟨_,s⟩
    rcases s with ⟨_,rfl⟩|⟨_,q⟩
    · exact p
    exact q.1.1
  rintro b z ⟨_,s⟩ t
  exact (s.resolve_left fun h => h.1 t).2.1.2.2

theorem rowHigh (p : Origin.Ordinal M a) (r : rowStep.Output M a a x y) : M.mem a y := by
  obtain ⟨b,h,_,v⟩ := r.source e
  have t := h.ordinal e (higherRow k e p) k
  exact (v.resolve_left fun g => g.1 t).2.1.2.1

end MahloDomains.OrdinalCode

/-!
# Ordinal-indexed intervals with room below their right endpoints

Each earlier index lies below the next starting point. We need
set induction only for a definable property of the input value.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Godel Godel.Processor
variable {D : Type} {M : Model D} {n : Nat} {a b w x y z : D}

def Shows (F : Processor) (M : Model D) (p i B W : D) :=
  ∃ R, M.mem R W ∧ ∃ U, M.mem U W ∧ F.Record M p p R U ∧ row M.mem R i B

def dShows (F : Processor) {a b c d : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (l : Formula.Index c) (h : Formula.Index d) :
    Defines .bounded (n := n) (fun D M ρ =>
      Shows F M (a D M ρ) (b D M ρ) (c D M ρ) (d D M ρ)) := by
  apply at4 (P := fun _ => Shows F) _ i j l h
  unfold Shows
  repeat' first | apply F.onRecord | apply dRow | formula_step

theorem Shows.extract {F : Processor} (s : Shows F M a b y z) : F.Output M a a b y := by
  obtain ⟨R,_,U,_,r,h⟩ := s
  exact ⟨R,U,r,h⟩

theorem showable (k : KPRules M) {F : Processor} (g : F.Output M a a b y) :
    ∃ z, Shows F M a b y z := by
  obtain ⟨R,U,r,h⟩ := g
  obtain ⟨z,v,u⟩ := k.pair R U
  exact ⟨z,R,v,U,u,r,h⟩

def spanStep : Processor where
  relates M w _ a b z := (¬ Origin.Ordinal M a ∧ b = w) ∨
    (Origin.Ordinal M a ∧ Shows rowStep M a a b z)
  bounded := by repeat' first | apply dShows | apply Origin.atOrdinal | formula_step

def dFits : Defines .unbounded (n := 2)
    (fun _ M ρ => Origin.Ordinal M (ρ 0) →
      ∀ z, spanStep.Input M (ρ 1) (ρ 1) (ρ 0) z → sub M.mem (ρ 0) z) := by
  unfold sub
  repeat' first | apply spanStep.onInput | apply Origin.atOrdinal | formula_step

variable (k : KPRules M) (e : Extensional M) (o : Origin.Ordinal M w)

include k in
theorem span_read (t : Origin.Ordinal M a) :
    spanStep.Gives M w w a b ↔ rowStep.Output M a a a b := by
  constructor
  · rintro ⟨_,p⟩
    exact (p.resolve_left (fun h => h.1 t)).2.extract
  intro g
  obtain ⟨z,h⟩ := showable k g
  exact ⟨z,.inr ⟨t,h⟩⟩

include k e o

theorem advances : spanStep.Advances M w w := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a
    by_cases t : Origin.Ordinal M a
    · obtain ⟨b,v⟩ := existsOutput k e (higherRow k e t).law a
      exact ⟨b,(span_read k t).mpr v⟩
    exact ⟨w,w,.inl ⟨t,rfl⟩⟩
  · intro a b c s t
    by_cases g : Origin.Ordinal M a
    · exact deterministic e k (higherRow k e g).law _ _ _
        ((span_read k g).mp s) ((span_read k g).mp t)
    obtain ⟨_,s⟩ := s
    obtain ⟨_,t⟩ := t
    exact (s.resolve_right fun h => g h.1).2.trans (t.resolve_right fun h => g h.1).2.symm
  · rintro a b ⟨_,s⟩
    rcases s with ⟨_,rfl⟩|⟨t,r⟩
    · exact o
    exact r.extract.ordinal e (higherRow k e t)
  exact fun v t => rowHigh k e t ((span_read k t).mp v)

theorem fits : ∀ a, Origin.Ordinal M a → ∀ z, spanStep.Input M w w a z → sub M.mem a z := by
  apply dFits.induction k e (one w)
  intro i ih s A r j l
  obtain ⟨B,t,q⟩ := r.child l
  obtain ⟨C,b,d⟩ := t.source e
  have f := s.lower l
  have g := b.ordinal e (advances k e o) k
  have h := (advances k e o).grows d g
  rcases Origin.compare k e j C f g with p|p|p
  · exact q _ ((t.ordinal e (advances k e o)).1 _ h _ p)
  · exact q _ (p.symm ▸ h)
  exact (Origin.no_self k e _ (ih j l f C b C p)).elim

end MahloDomains.OrdinalCode

/-!
# A certified class injection on the lower triangle of the ordinals

The first argument indexes a disjoint interval, the second picks a
slot in it. Both arguments are strictly smaller than the output.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Godel Godel.Processor
variable {D : Type} {M : Model D} {n : Nat} {a b c d w x y z v : D}

def Triangle (M : Model D) (w a b y z : D) :=
  Origin.Ordinal M a ∧ M.mem b a ∧
    ∃ A, M.mem A z ∧ ∃ R, M.mem R z ∧ spanStep.Certificate M w w a A R ∧
    ∃ U, M.mem U z ∧ Shows rowStep M A b y U

def dTriangle {a b c d f : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (l : Formula.Index c) (h : Formula.Index d) (t : Formula.Index f) :
    Defines .bounded (n := n)
    (fun D M ρ => Triangle M (a D M ρ) (b D M ρ) (c D M ρ) (d D M ρ) (f D M ρ)) := by
  apply at5 (P := fun _ => Triangle) _ i j l h t
  unfold Triangle
  repeat' first | apply Origin.atOrdinal | apply spanStep.checked | apply dShows | formula_step

variable (k : KPRules M) (e : Extensional M) (o : Origin.Ordinal M w)
include k e o

theorem triangle (p : Origin.Ordinal M a) (m : M.mem b a) :
    ∃ y z, Triangle M w a b y z := by
  obtain ⟨A,h⟩ := existsInput e k (advances k e o).law a
  obtain ⟨R,r⟩ := h.certify k
  obtain ⟨y,t⟩ := existsOutput k e (higherRow k e (h.ordinal e (advances k e o) k)).law b
  obtain ⟨U,u⟩ := showable k t
  let H := Horn.modelStock k
  let xs := [A,R,U]
  exact ⟨y,H.finite xs,p,m,A,H.member (xs := xs) (.head _),
    R,H.member (xs := xs) (.tail _ (.head _)),r,
    U,H.member (xs := xs) (.tail _ (.tail _ (.head _))),u⟩

omit k e o in
theorem Triangle.extract (t : Triangle M w a b y z) :
    ∃ A, spanStep.Input M w w a A ∧ rowStep.Output M A A b y := by
  obtain ⟨_,_,A,_,_,_,r,_,_,u⟩ := t
  exact ⟨A,r.input,u.extract⟩

theorem Triangle.bounds (t : Triangle M w a b y z) :
    Origin.Ordinal M y ∧ M.mem a y ∧ M.mem b y := by
  obtain ⟨A,r,u⟩ := t.extract
  have g := r.ordinal e (advances k e o) k
  have h := u.ordinal e (higherRow k e g)
  have l := rowHigh k e g u
  refine ⟨h,?_,h.1 _ l _ (fits k e o _ t.1 _ r _ t.2.1)⟩
  rcases Origin.compare k e a A t.1 g with v|v|v
  · exact h.1 _ l _ v
  · exact v.symm ▸ l
  exact (Origin.no_self k e _ (fits k e o _ t.1 _ r _ v)).elim

theorem Triangle.separate (p : Triangle M w a b y z) (q : Triangle M w c d x v)
    (m : M.mem a c) : M.mem y x := by
  obtain ⟨A,r,u⟩ := p.extract
  obtain ⟨C,s,t⟩ := q.extract
  have g := r.ordinal e (advances k e o) k
  obtain ⟨B,f,j⟩ := s.child m
  have b := (span_read k g).mp (r.result e k (advances k e o).law f)
  have l := u.strict e (higherRow k e g) k (fits k e o _ p.1 _ r _ p.2.1) b
  exact (q.bounds k e o).1.1 _ (rowHigh k e (s.ordinal e (advances k e o) k) t) _ (j _ l)

theorem Triangle.injective (p : Triangle M w a b y z) (q : Triangle M w c d y v) :
    a = c ∧ b = d := by
  have h : a = c := by
    rcases Origin.compare k e a c p.1 q.1 with g|g|g
    · exact (Origin.no_self k e _ (p.separate k e o q g)).elim
    · exact g
    exact (Origin.no_self k e _ (q.separate k e o p g)).elim
  subst c
  refine ⟨rfl,?_⟩
  obtain ⟨A,r,u⟩ := p.extract
  obtain ⟨C,s,t⟩ := q.extract
  obtain rfl := r.unique e k (advances k e o).law s
  have g := higherRow k e (r.ordinal e (advances k e o) k)
  rcases Origin.compare k e b d (p.1.lower p.2.1) (q.1.lower q.2.1) with l|l|l
  · exact (Origin.no_self k e _ (u.strict e g k l t)).elim
  · exact l
  exact (Origin.no_self k e _ (t.strict e g k l u)).elim

end MahloDomains.OrdinalCode

/-!
# Pair two arbitrary ordinals by two strictly increasing coding steps

The larger bound c need not be recovered when decoding an address.
Only injectivity in the two arguments is required.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {a b c d w x y z v : D}

def Pair (M : Model D) (w a b y z : D) :=
  ∃ c, M.mem c z ∧ M.mem b c ∧ ∃ t, M.mem t z ∧
    (∃ r, M.mem r z ∧ Triangle M w c a t r) ∧
    ∃ s, M.mem s z ∧ Triangle M w t b y s

def dPair {a b c d f : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (l : Formula.Index c) (h : Formula.Index d) (t : Formula.Index f) :
    Defines .bounded (n := n)
    (fun D M ρ => Pair M (a D M ρ) (b D M ρ) (c D M ρ) (d D M ρ) (f D M ρ)) := by
  apply at5 (P := fun _ => Pair) _ i j l h t
  unfold Pair
  repeat' first | apply dTriangle | formula_step

variable (k : KPRules M) (e : Extensional M) (o : Origin.Ordinal M w)
include k e o

theorem pair (p : Origin.Ordinal M a) (q : Origin.Ordinal M b) :
    ∃ y z, Pair M w a b y z := by
  obtain ⟨c,⟨g,l,u⟩,_⟩ := bump k e p q
  obtain ⟨t,r,h⟩ := triangle k e o g l
  obtain ⟨f,d,_⟩ := h.bounds k e o
  obtain ⟨y,s,m⟩ := triangle k e o f (f.1 _ d _ u)
  let H := Horn.modelStock k
  let xs := [c,t,r,s]
  exact ⟨y,H.finite xs,c,H.member (xs := xs) (.head _),u,t,
    H.member (xs := xs) (.tail _ (.head _)),
    ⟨r,H.member (xs := xs) (.tail _ (.tail _ (.head _))),h⟩,
    s,H.member (xs := xs) (.tail _ (.tail _ (.tail _ (.head _)))),m⟩

theorem Pair.bounds (t : Pair M w a b y z) :
    Origin.Ordinal M y ∧ M.mem a y ∧ M.mem b y := by
  obtain ⟨_,_,_,_,_,⟨_,_,r⟩,_,_,s⟩ := t
  obtain ⟨g,p,q⟩ := s.bounds k e o
  exact ⟨g,g.1 _ p _ (r.bounds k e o).2.2,q⟩

theorem Pair.injective (p : Pair M w a b y z) (q : Pair M w c d y v) :
    a = c ∧ b = d := by
  obtain ⟨_,_,_,_,_,⟨_,_,r⟩,_,_,s⟩ := p
  obtain ⟨_,_,_,_,_,⟨_,_,u⟩,_,_,t⟩ := q
  obtain ⟨rfl,l⟩ := s.injective k e o t
  exact ⟨(r.injective k e o u).2,l⟩

end MahloDomains.OrdinalCode
