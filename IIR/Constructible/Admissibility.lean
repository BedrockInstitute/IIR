module

public import IIR.Constructible.Collection

@[expose] public section

set_option autoImplicit false

/-!
# Admissibility by reflection to arbitrary smaller Gödel levels

For a positive ordinal the reflection criterion is equivalent to KP
in the corresponding level. In the forward construction a nonzero
limit target always suffices.
-/
namespace MahloDomains.Godel
open SetLogic Formula IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α X : D}
variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem Admissible.constructibility (h : Admissible M w α X) : TrueIn (onDomain M X) axiomL := by
  have a := h.2.2
  have t := (atAdmissible k e o).mp h
  exact (sameAxiom ((kp_rules _).mp a.2) (ext_domain e a.1)).mpr
    ((Kernel.fixed k e o a).mpr (Stages.marked k e o t))

theorem Admissible.withLimit (h : Admissible M w α X) {n : Nat} (A : F (n+2))
    (f : Matrix A) (ρ : Fin n → D) (m : Members M X ρ) (g : Parameters.answers M X A ρ) :
    ∃ β, M.mem β α ∧ Origin.Limit M β ∧
      ∃ Y, Layer M w β Y ∧ Members M Y ρ ∧ Parameters.answers M Y A ρ := by
  have a := h.2.2
  let u : {x // M.mem x X} := ⟨w,Stratification.Hierarchy.omegaIn k e a o⟩
  have ou := (Origin.absolute_omega e a.1 u).mpr o
  have es := ext_domain e a.1
  obtain ⟨β,t,Y,r,d,b⟩ := Cost.lower ((kp_rules _).mp a.2) es ou
    (h.constructibility k e o) f ((Parameters.inner a.1 f m).mpr g)
  have v : Origin.Limit M β.val :=
    (Seven.Recode.absolute (Origin.dLimit .bounded) e a.1 (one β)).mp t
  have z : Layer M w β.val Y.val := transportSet e a r
  have tr := transitive k e o _ _ z
  have s : Transitive (onDomain M X) Y := fun _ _ x y => tr x y
  exact ⟨β.val,(height k e o _ h.1 _ h.2.1).2.2 _ β.property v.1,v,Y.val,z,d,
    (nested a.1 Y tr A f (Slice.down m) d).mp ((Parameters.inner s f d).mpr b)⟩

theorem Admissible.basic (h : Admissible M w α X) : Basic M w α X := by
  refine ⟨⟨w,aboveOmega k e o h.2.2 (height k e o _ h.1 _ h.2.1)⟩,?_⟩
  intro n A f ρ m g
  obtain ⟨β,r,_,v⟩ := h.withLimit k e o A f ρ m g
  exact ⟨β,r,v⟩

theorem criterion (t : Origin.Ordinal M α) (p : Layer M w α X) :
    Basic M w α X ↔ admissible M X :=
  ⟨fun r => (r.admissible k e o t p).2.2,fun i => Admissible.basic k e o ⟨t,p,i⟩⟩

end MahloDomains.Godel

/-!
# Canonical witnesses for the external finite lengths

The external map j ↦ f j is defined by a unique-witness property.
Its image is an initial segment of the recursively Mahlo ordinals. This
does not put a single graph of all these witnesses inside the model.
-/
namespace MahloDomains.Stages
open SetLogic Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α a : D} {f g : Nat → D} {n j : Nat}

def Starting (M : Model D) (w : D) (f g : Nat → D) :=
  ∀ i, First M w i (f i) ∧ Level M w (f i) (g i) ∧ Reflects M w (f i) (g i)

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem firstList : Models M external ↔ ∃ f g : Nat → D, Starting M w f g := by
  rw [←familyEquiv,extMeaning k e o]
  constructor
  · intro v
    have h (i : Nat) : ∃ α, ∃ a, First M w i α ∧ Level M w α a ∧ Reflects M w α a := by
      obtain ⟨α,u⟩ := first k e o (v i)
      obtain ⟨a,p⟩ := firstMark u.1
      exact ⟨α,a,u,p⟩
    let f := fun i => Classical.choose (h i)
    have u := fun i => Classical.choose_spec (h i)
    exact ⟨f,fun i => Classical.choose (u i),fun i => Classical.choose_spec (u i)⟩
  rintro ⟨f,g,h⟩ i
  exact ⟨_,(h i).1.1⟩

omit o in
theorem Starting.unique {f' g' : Nat → D} (p : Starting M w f g) (q : Starting M w f' g') :
    f = f' ∧ g = g' := by
  have r : f = f' := funext fun i => (p i).1.unique k e (q i).1
  subst f'
  exact ⟨rfl,funext fun i => deterministic k e _ _ _ _ (p i).2.1.1.2 (q i).2.1.1.2⟩

theorem Starting.before (p : Starting M w f g) (n : Nat) (α : D) :
    M.mem α (f n) ∧ Recursive M w α ↔ ∃ j, j < n ∧ f j = α := by
  rw [(p n).1.initial k e o]
  exact exists_congr fun j => and_congr_right fun _ =>
    ⟨fun q => (p j).1.unique k e q,fun eq => eq ▸ (p j).1⟩

theorem Starting.order (p : Starting M w f g) (h : j < n) :
    M.mem (f j) (f n) ∧ M.mem (g j) (g n) := by
  have l := ((p.before k e o n _).mpr ⟨j,h,rfl⟩).1
  exact ⟨l,((p j).2.1.1.less k e (p n).2.1.1).mp l⟩

theorem Starting.precise (p : Starting M w f g) (n : Nat) (a : D) :
    M.mem a (g n) ∧ Marked M a ∧ mahlo M a ↔ ∃ j, j < n ∧ g j = a := by
  constructor
  · rintro ⟨r,m,u⟩
    obtain ⟨α,v,l⟩ := (inner k e o (p n).2.1).mpr ⟨r,m⟩
    obtain ⟨j,h,eq⟩ := (p.before k e o n α).mp
      ⟨v,a,l,(reflectOrdinary k e o l).mpr u⟩
    subst α
    exact ⟨j,h,deterministic k e w _ _ _ (p j).2.1.1.2 l.1.2⟩
  rintro ⟨j,h,rfl⟩
  exact ⟨(p.order k e o h).2,marked k e o (p j).2.1,
    (reflectOrdinary k e o (p j).2.1).mp (p j).2.2⟩

theorem Starting.oneRegister (p : Starting M w f g) (n : Nat) :
    ∃ R, Register M w R ∧ ∀ j, j ≤ n → Line M R j (f j) (g j) := by
  obtain ⟨R,r,t⟩ := (p n).2.1.1.2
  refine ⟨R,r,?_⟩
  intro j l
  have v : Seven.Recode.row M.mem R (f j) (g j) := by
    rcases Nat.lt_or_eq_of_le l with h|rfl
    · obtain ⟨b,_,q,_⟩ := (Rows.elim r e t).1 _ (p.order k e o h).1
      obtain rfl := deterministic k e w (f j) b (g j) ⟨R,r,q⟩ (p j).2.1.1.2
      exact q
    · exact t
  exact (readLine k e o r v).mpr (p j).1.1

end MahloDomains.Stages

/-!
# The ordinal function criterion on Gödel layers

The closure test asks only that the function carry β into β. In
particular its witnesses and parameters are allowed to lie outside Lβ.
The smaller layer can be required to be recursively inaccessible.
-/
namespace MahloDomains.Godel
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α X : D}

def Degree (M : Model D) (w : D) : Nat → D → Prop
  | 0, β => ∃ Y, Admissible M w β Y
  | d+1, β => (∃ Y, Admissible M w β Y) ∧ ∀ γ, M.mem γ β →
      ∃ ξ, M.mem ξ β ∧ M.mem γ ξ ∧ Degree M w d ξ

def Cut (M : Model D) (w α X : D) (i : Nat) :=
  ∀ {n} (A : F (n+3)), Matrix A → ∀ ρ, Graphs.Map A (onDomain M X) ρ →
    ∃ β, M.mem β α ∧ Degree M w i β ∧ Graphs.Below A M X β ρ

def One (M : Model D) (w α X : D) (i : Nat) :=
  ∀ p, Graphs.Total (onDomain M X) p →
    ∃ β, M.mem β α ∧ Degree M w i β ∧ Graphs.Below Graphs.generator M X β (one p)

def Reflect (M : Model D) (w α X : D) (i : Nat) :=
  ∀ {n} (A : F (n+2)), Matrix A → ∀ ρ, Members M X ρ → Parameters.answers M X A ρ →
    ∃ β, M.mem β α ∧ Degree M w i β ∧ ∃ Y, Admissible M w β Y ∧
      Members M Y ρ ∧ Parameters.answers M Y A ρ

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem degrees (i : Nat) : Degree M w i = Stages.Degrees M w i := by
  induction i with
  | zero => exact funext fun _ => propext (exists_congr fun _ => atAdmissible k e o)
  | succ i ih =>
    apply funext
    intro β
    rw [Degree,Stages.Degrees,ih]
    exact propext (and_congr_left' (exists_congr fun _ => atAdmissible k e o))

theorem functions (l : Admissible M w α X) (i : Nat) :
    Cut M w α X i ↔ Reflection M w α X := by
  unfold Cut
  rw [degrees k e o,usual k e o l]
  have a := (atAdmissible k e o).mp l
  exact ⟨Graphs.back k e o i a,Graphs.enoughCuts k e o i a⟩

theorem oneFunction (l : Admissible M w α X) (i : Nat) :
    One M w α X i ↔ Reflection M w α X := by
  unfold One
  rw [degrees k e o,usual k e o l]
  exact Graphs.cutTest k e o ((atAdmissible k e o).mp l) i

theorem ordinalVersion (i : Nat) :
    Mahlo M w α ↔ ∃ X, Admissible M w α X ∧ Cut M w α X i :=
  exists_congr fun _ => and_congr_right fun l => (functions k e o l i).symm

theorem targets (l : Admissible M w α X) (i : Nat) :
    Reflection M w α X ↔ Reflect M w α X i := by
  have L := (atAdmissible k e o).mp l
  rw [usual k e o l,← Stages.reflection k e o i L]
  unfold Reflect
  rw [degrees k e o]
  constructor
  · intro r n A a ρ v t
    obtain ⟨β,g,d,b,h,m,u⟩ := r A a (Slice.down v) ((Parameters.inner l.2.2.1 a v).mpr t)
    exact ⟨β,g,d,b.val,(atAdmissible k e o).mpr h,m,
      (nested l.2.2.1 b h.2.1 A a _ m).mp u⟩
  intro r n A a ρ t
  have v : Members M X (Subtype.val ∘ ρ) := fun j => (ρ j).property
  obtain ⟨β,g,d,Y,h,m,u⟩ := r A a _ v ((Parameters.inner l.2.2.1 a v).mp t)
  let b : {x // M.mem x X} := ⟨Y,l.2.1.below k e o h.2.1 g⟩
  exact ⟨β,g,d,b,(atAdmissible k e o).mp h,m,(nested l.2.2.1 b h.2.2.1 A a ρ m).mpr u⟩

end MahloDomains.Godel

/-!
# External lengths count the first recursively Mahlo ordinals

This is a statement about every standard length. It neither uses nor
obtains a model-internal graph with a row for every integer at once.
-/
namespace MahloDomains.Godel
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α X : D} {n : Nat}

def Least (M : Model D) (w : D) (n : Nat) (α : D) :=
  chain M (Mahlo M w) n α ∧ ∀ β, M.mem β α → ¬ chain M (Mahlo M w) n β

def ListOf (M : Model D) (w : D) (f g : Nat → D) :=
  ∀ i, Least M w i (f i) ∧ Layer M w (f i) (g i) ∧ mahlo M (g i)

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem mahloPredicate : Mahlo M w = Stages.Recursive M w :=
  funext fun _ => propext (exactly k e o)

theorem specified (α : D) (n : Nat) :
    Sat M (one α) (Stages.domains n) ↔ chain M (Mahlo M w) n α := by
  rw [mahloPredicate k e o,←Stages.readRoot k e o,Stages.atIndex k e]

theorem check (α : D) (n : Nat) :
    Sat M (one α) (Graphs.request n) ↔ chain M (Mahlo M w) n α := by
  rw [mahloPredicate k e o,Graphs.readRequest k e o]

theorem row (i : Nat) :
    Models M (stage i) ↔ ∃ α, chain M (Mahlo M w) i α := by
  rw [mahloPredicate k e o,Kernel.stageCriterion k e o]

theorem series :
    Models M external ↔ ∀ i, ∃ α, chain M (Mahlo M w) i α := by
  rw [mahloPredicate k e o,←Stages.familyEquiv,Stages.extMeaning k e o]

theorem lists {f g : Nat → D} : ListOf M w f g ↔ Stages.Starting M w f g := by
  have eq (i : Nat) : Least M w i (f i) ↔ Stages.First M w i (f i) := by
    rw [Least,mahloPredicate k e o]
    rfl
  constructor
  · intro h i
    obtain ⟨l,q,m⟩ := h i
    have u := (eq i).mp l
    have g : Admissible M w (f i) (g i) := ⟨Stages.asOrdinal u.1,q,m.1,fun _ a => m.2 (.base a)⟩
    have p := (atAdmissible k e o).mp g
    exact ⟨u,p,(Stages.reflectOrdinary k e o p).mpr m⟩
  intro h i
  obtain ⟨l,p,r⟩ := h i
  exact ⟨(eq i).mpr l,((atAdmissible k e o).mpr p).2.1,(Stages.reflectOrdinary k e o p).mp r⟩

theorem initial :
    Models M external ↔ ∃ f g : Nat → D, ListOf M w f g :=
  (Stages.firstList k e o).trans (exists_congr fun _ =>
    exists_congr fun _ => (lists k e o).symm)

theorem ListOf.exact {f g : Nat → D} (p : ListOf M w f g) (i : Nat) (α : D) :
    M.mem α (f i) ∧ Mahlo M w α ↔ ∃ j, j < i ∧ f j = α := by
  rw [mahloPredicate k e o]
  exact ((lists k e o).mp p).before k e o i α

theorem ListOf.unique {f g f' g' : Nat → D} (p : ListOf M w f g) (q : ListOf M w f' g') :
    f = f' ∧ g = g' :=
  ((lists k e o).mp p).unique k e ((lists k e o).mp q)

end MahloDomains.Godel
