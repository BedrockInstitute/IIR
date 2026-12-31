module

public import IIR.Constructible.Separation

@[expose] public section

set_option autoImplicit false

/-!
# The two definitions of the least KP inner class agree

For any inner class containing all ordinals, reconstruct the same levels
in that class. A bounded check transports the reconstruction outwards.
In particular KP proves that each *set* occurs in the bounded hierarchy
if and only if it occurs in the constructible hierarchy.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {X : D → Prop} {x : D}

theorem transport (e : Extensional M) (t : Section.closed M X)
    (s : KPRules (Section.model M X)) {w α B : Subtype X}
    (p : Layer (Section.model M X) w α B) : Layer M w.val α.val B.val := by
  obtain ⟨Z,u⟩ := Processor.Input.certify s p
  exact Processor.Certificate.input
    ((Kernel.atClass e t defineStep.dCertificate (cons w (cons w (cons α (cons B (one Z)))))).mp u)

variable (k : KPRules M) (e : Extensional M)
include k e

theorem smallest (t : Kernel.Inner M X) (p : Constructible M x) : X x := by
  obtain ⟨w,o,i,r,B,g,l⟩ := p
  let v : Subtype X := ⟨w,t.2.2 _ o.1.1⟩
  let z : Subtype X := ⟨i,t.2.2 _ r⟩
  obtain ⟨A,h⟩ := layers t.2.1 (Arithmetic.subext t.1 e) v z
  have eq : B = A.val := g.unique k e (transport e t.1 t.2.1 h)
  exact t.1 A.property (eq ▸ l)

theorem sameClass : Constructible M = Kernel.Made M := by
  have f := Kernel.least e k
  exact funext fun x => propext ⟨smallest k e f.1,f.2 _ (inner k e) x⟩

theorem sameAxiom : TrueIn M axiomL ↔ TrueIn M Kernel.complete := by
  rw [readL e,Kernel.readComplete e,sameClass k e]

theorem identifies (t : Kernel.Inner M X) :
    TrueIn (Section.model M X) axiomL ↔ X = Constructible M := by
  rw [sameAxiom t.2.1 (Arithmetic.subext t.1 e),sameClass k e]
  exact Kernel.unique e k t

theorem innerAxiom : TrueIn (innerWorld M) axiomL :=
  (identifies k e (inner k e)).mpr rfl

omit k e in
theorem provableL :
    Provable KP (imp axiomL Kernel.complete) ∧
    Provable KP (imp Kernel.complete axiomL) := by
  have a : Pure axiomL := .each dConstructible.valid
  have b : Pure Kernel.complete := .each Kernel.dMade.valid
  constructor
  · apply completeKP (a.imp b)
    intro D M e k
    exact (sat_imp ..).mpr (sameAxiom k e).mp
  · apply completeKP (b.imp a)
    intro D M e k
    exact (sat_imp ..).mpr (sameAxiom k e).mpr

omit k e in
theorem provablePoint :
    Provable KP (close (imp dConstructible.form Kernel.dMade.form)) ∧
    Provable KP (close (imp Kernel.dMade.form dConstructible.form)) := by
  have a : Pure dConstructible.form := dConstructible.valid
  have b : Pure Kernel.dMade.form := Kernel.dMade.valid
  have f {D : Type} (M : Model D) (e : Extensional M) (k : KPRules M) (ρ : Fin 1 → D) :
      Sat M ρ dConstructible.form ↔ Sat M ρ Kernel.dMade.form := by
    rw [dConstructible.spec _ e,Kernel.dMade.spec _ e,sameClass k e]
  constructor
  · apply completeKP (a.imp b).closed
    intro D M e k
    exact (sat_close ..).mpr fun ρ => (sat_imp ..).mpr (f M e k ρ).mp
  · apply completeKP (b.imp a).closed
    intro D M e k
    exact (sat_close ..).mpr fun ρ => (sat_imp ..).mpr (f M e k ρ).mpr

end MahloDomains.Godel

/-!
# Coincidence at admissible heights

At height α of an arbitrary transitive KP member h, its internal class
of constructible sets exhausts exactly the ambient Lα. This proves the
identity of the two sets at α. Inclusion in h alone would not suffice.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w h X C α : D}

theorem transportSet (e : Extensional M) (i : admissible M h)
    {w j Y : {x // M.mem x h}} (p : Layer (onDomain M h) w j Y) :
    Layer M w.val j.val Y.val :=
  transport (X := fun x => M.mem x h) e (fun _ _ u t => i.1 u t) ((kp_rules _).mp i.2) p

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem aboveOmega (i : admissible M h) (g : Stages.Height M h α) : M.mem w α :=
  g.2.2 _ (Stratification.Hierarchy.omegaIn k e i o) o.1.1

theorem limiting (i : admissible M h) (g : Stages.Height M h α) : Origin.Limit M α := by
  refine ⟨g.2.1,⟨w,aboveOmega k e o i g⟩,fun j l => ?_⟩
  let j' : {x // M.mem x h} := ⟨j,g.1 _ l⟩
  have t : Origin.Ordinal (onDomain M h) j' :=
    (absolute (Origin.dOrdinal .bounded) e i.1 (one j')).mpr (g.2.1.lower l)
  obtain ⟨u,q,m⟩ := next ((kp_rules _).mp i.2) (ext_domain e i.1) t
  exact ⟨u.val,g.2.2 _ u.property ((absolute (Origin.dOrdinal .bounded) e i.1 (one u)).mp q),m⟩

theorem computed (i : admissible M h) (g : Stages.Height M h α)
    (p : Layer M w α X) (x : D) :
    M.mem x X ↔ ∃ t : M.mem x h, Constructible (onDomain M h) ⟨x,t⟩ := by
  let v : {x // M.mem x h} := ⟨w,Stratification.Hierarchy.omegaIn k e i o⟩
  have ov := (Origin.absolute_omega e i.1 v).mpr o
  have r := (kp_rules _).mp i.2
  have z := ext_domain e i.1
  rw [p.limit k e o (limiting k e o i g)]
  constructor
  · rintro ⟨j,l,Y,b,m⟩
    let j' : {x // M.mem x h} := ⟨j,g.1 _ l⟩
    have t : Origin.Ordinal (onDomain M h) j' :=
      (absolute (Origin.dOrdinal .bounded) e i.1 (one j')).mpr (g.2.1.lower l)
    obtain ⟨A,s⟩ := layers r z v j'
    have d : M.mem x A.val := (b.unique k e (transportSet e i s)) ▸ m
    exact ⟨i.1 A.property d,v,ov,j',t,A,s,d⟩
  rintro ⟨_,a⟩
  obtain ⟨j,t,Y,b,m⟩ := a.index r z ov
  exact ⟨j.val,g.2.2 _ j.property ((absolute (Origin.dOrdinal .bounded) e i.1 (one j)).mp t),
    Y.val,transportSet e i b,m⟩

theorem coincide (i : admissible M h) (g : Stages.Height M h α)
    (p : Layer M w α X) (q : Stages.Index M w α C) : X = C := by
  apply e
  intro x
  rw [computed k e o i g p,Kernel.classAt k e o i g q,
    sameClass ((kp_rules _).mp i.2) (ext_domain e i.1)]

def Admissible (M : Model D) (w α X : D) :=
  Origin.Ordinal M α ∧ Layer M w α X ∧ admissible M X

theorem realized (i : admissible M h) (g : Stages.Height M h α)
    (p : Layer M w α X) : admissible M X ∧ sub M.mem X h := by
  obtain ⟨C,q,m⟩ := Stages.realizes k e o i g
  obtain rfl := coincide k e o i g p q.1
  exact ⟨q.2,m⟩

theorem atAdmissible : Admissible M w α X ↔ Stages.Level M w α X := by
  constructor
  · rintro ⟨t,p,i⟩
    obtain ⟨C,q,_⟩ := Stages.realizes k e o i (height k e o _ t _ p)
    obtain rfl := coincide k e o i (height k e o _ t _ p) p q.1
    exact q
  intro q
  obtain ⟨Y,p⟩ := layers k e w α
  obtain rfl := coincide k e o q.2 (Stages.levelHeight k e o q) p q.1
  exact ⟨q.1.1,p,q.2⟩

end MahloDomains.Godel

/-!
# Reflection from Lα to smaller Lβ

All parameters are actual members of Lα. A target must contain every
parameter, and must be admissible. Both matrices are read in the ambient
structure, using the same parameter tuple. Bounded absoluteness connects
this formulation to the earlier one with twice relativized formulas.
-/
namespace MahloDomains.Godel
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α X : D} {n : Nat}

def Reflection (M : Model D) (w α X : D) :=
  ∀ {n} (A : F (n+2)), Matrix A → ∀ ρ, Members M X ρ → Parameters.answers M X A ρ →
    ∃ β, M.mem β α ∧ ∃ Y, Admissible M w β Y ∧
      Members M Y ρ ∧ Parameters.answers M Y A ρ

def Mahlo (M : Model D) (w α : D) :=
  ∃ X, Admissible M w α X ∧ Reflection M w α X

theorem nested (t : Transitive M X) (b : {x // M.mem x X}) (s : Transitive M b.val)
    (A : F (n+2)) (a : Matrix A) (ρ : Fin n → {x // M.mem x X})
    (m : Members (onDomain M X) b ρ) :
    Move.ForAll A (onDomain (onDomain M X) b) (Slice.down m) ↔
    Parameters.answers M b.val A (Subtype.val ∘ ρ) := by
  rw [Parameters.inner (show Transitive (onDomain M X) b from fun _ _ p q => s p q) a m]
  have abs (y x : {x // M.mem x X}) :
      Sat (onDomain M X) (cons y (cons x ρ)) A ↔
      Sat M (cons y.val (cons x.val (Subtype.val ∘ ρ))) A := by
    rw [boundedAt t a,Horn.cons_map,Horn.cons_map]
  constructor
  · intro q x hx
    let u : {x // M.mem x X} := ⟨x,t b.property hx⟩
    obtain ⟨y,hy,p⟩ := q u hx
    exact ⟨y.val,hy,(abs y u).mp p⟩
  intro q x hx
  obtain ⟨y,hy,p⟩ := q x.val hx
  let v : {x // M.mem x X} := ⟨y,t b.property hy⟩
  exact ⟨v,hy,(abs v x).mpr p⟩

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem usual (l : Admissible M w α X) :
    Reflection M w α X ↔ Stages.Reflects M w α X := by
  constructor
  · intro r n A a ρ t
    have v : Members M X (Subtype.val ∘ ρ) := fun j => (ρ j).property
    obtain ⟨β,g,Y,h,m,u⟩ := r A a _ v ((Parameters.inner l.2.2.1 a v).mp t)
    let b : {x // M.mem x X} := ⟨Y,l.2.1.below k e o h.2.1 g⟩
    exact ⟨β,g,b,(atAdmissible k e o).mp h,m,(nested l.2.2.1 b h.2.2.1 A a ρ m).mpr u⟩
  intro r n A a ρ v t
  obtain ⟨β,g,b,h,m,u⟩ := r A a (Slice.down v) ((Parameters.inner l.2.2.1 a v).mpr t)
  exact ⟨β,g,b.val,(atAdmissible k e o).mpr h,m,
    (nested l.2.2.1 b h.2.1 A a _ m).mp u⟩

theorem exactly : Mahlo M w α ↔ Stages.Recursive M w α := by
  apply exists_congr
  intro X
  rw [←atAdmissible k e o]
  exact and_congr_right (usual k e o)

theorem atHeight :
    Mahlo M w α ↔ ∃ h, mahlo M h ∧ Stages.Height M h α :=
  (exactly k e o).trans (Stages.recursiveHeight k e o)

theorem mahloSet (l : Admissible M w α X) :
    Reflection M w α X ↔ mahlo M X :=
  (usual k e o l).trans (Stages.reflectOrdinary k e o ((atAdmissible k e o).mp l))

theorem onOrdinal (r : Origin.Ordinal M α) (g : Layer M w α X) :
    Mahlo M w α ↔ mahlo M X := by
  constructor
  · rintro ⟨Y,h,p⟩
    obtain rfl := g.unique k e h.2.1
    exact (mahloSet k e o h).mp p
  intro m
  have l : Admissible M w α X := ⟨r,g,m.1,fun _ a => m.2 (.base a)⟩
  exact ⟨X,l,(mahloSet k e o l).mpr m⟩

end MahloDomains.Godel

/-!
# Reflection to arbitrary lower Gödel layers forces a large limit

This uses only positive height and the preservation of parameter tuples.
The reflecting target of the test x ∈ y must itself be a nonempty
limit. This rules out the otherwise problematic height ω.
-/
namespace MahloDomains.Godel
open SetLogic Formula
variable {D : Type} {M : Model D} {w α X : D} {n : Nat}

/-- The target β is not required to be admissible. -/
def Basic (M : Model D) (w α X : D) :=
  (∃ ξ, M.mem ξ α) ∧
  ∀ {n} (A : F (n+2)), Matrix A → ∀ ρ, Members M X ρ → Parameters.answers M X A ρ →
    ∃ β, M.mem β α ∧ ∃ Y, Layer M w β Y ∧
      Members M Y ρ ∧ Parameters.answers M Y A ρ

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem Layer.infinite (t : Origin.Ordinal M α) (p : Layer M w α X) :
    Infinite M X ↔ Origin.Limit M α := by
  constructor
  · rintro ⟨⟨x,hx⟩,u⟩
    obtain ⟨ξ,b,_⟩ := p.origin e hx
    refine ⟨t,⟨ξ,b⟩,fun j l => ?_⟩
    obtain ⟨Y,v⟩ := layers k e w j
    obtain ⟨z,a,f⟩ := u Y (p.below k e o v l)
    obtain ⟨i,m,A,B,r,g,s⟩ := p.origin e a
    exact ⟨i,m,(v.strict k e o r (t.lower l) (t.lower m)).mpr (Def.subsets g s _ f)⟩
  intro d
  have y := d.2.1
  refine ⟨⟨y.choose,(height k e o _ t _ p).1 _ y.choose_spec⟩,fun x hx => ?_⟩
  obtain ⟨i,g,Y,r,h⟩ := (p.limit k e o d _).mp hx
  exact ⟨Y,p.below k e o r g,h⟩

theorem Basic.limit (t : Origin.Ordinal M α) (p : Layer M w α X) (r : Basic M w α X) :
    Origin.Limit M α := by
  refine ⟨t,r.1,fun i m => ?_⟩
  obtain ⟨Y,h⟩ := layers k e w i
  let a := one Y
  have l : Members M X a := by
    intro u
    exact Fin.cases (p.below k e o h m) (fun v => Fin.elim0 v) u
  let h0 : F 3 := .nmem 0 0
  have b : Parameters.answers M X h0 a := fun x hx => ⟨x,hx,Origin.no_self k e x⟩
  obtain ⟨j,f,Z,c,z,_⟩ := r.2 h0 .negated a l b
  exact ⟨j,f,(h.strict k e o c (t.lower m) (t.lower f)).mpr (z 0)⟩

theorem Basic.aboveOmega (t : Origin.Ordinal M α) (p : Layer M w α X)
    (r : Basic M w α X) : M.mem w α := by
  obtain ⟨⟨x,h⟩,q⟩ := (p.infinite k e o t).mpr (r.limit k e o t p)
  have s : Members M X (one x) := by
    intro u
    exact Fin.cases h (fun v => Fin.elim0 v) u
  have b : Parameters.answers M X (.mem 1 0) (one x) := q
  obtain ⟨j,g,Y,l,v,u⟩ := r.2 _ .pos _ s b
  have f := (l.infinite k e o (t.lower g)).mp ⟨⟨x,v 0⟩,u⟩
  rcases Origin.smallest k e o f with rfl|m
  · exact g
  exact t.1 _ g _ m

end MahloDomains.Godel

/-!
# Low-target reflection already pays the elementary axioms

Every finite tuple has a strictly lower layer containing it. Separation
uses a definable cut of that layer. The answer belongs to the original
level even when the next ordinal is the original index.
-/
namespace MahloDomains.Godel
open SetLogic Formula
variable {D : Type} {M : Model D} {w α X : D} {n : Nat}

namespace Basic
variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e

theorem bound (p : Basic M w α X) (ρ : Fin n → {x // M.mem x X}) :
    ∃ β, M.mem β α ∧ ∃ Y, Layer M w β Y ∧ Members M Y (Subtype.val ∘ ρ) := by
  let b : F (n+2) := .nmem 0 0
  have ok : Parameters.answers M X b (Subtype.val ∘ ρ) :=
    fun x h => ⟨x,h,Origin.no_self k e x⟩
  obtain ⟨β,r,Y,a,m,_⟩ := p.2 b .negated _ (fun j => (ρ j).property) ok
  exact ⟨β,r,Y,a,m⟩

include o

theorem pair (p : Basic M w α X) (l : Layer M w α X) : PairBound (onDomain M X) := by
  intro x y
  obtain ⟨β,r,Y,a,m⟩ := p.bound k e (cons x (one y))
  exact ⟨⟨Y,l.below k e o a r⟩,m 0,m 1⟩

theorem unionBound (p : Basic M w α X) (l : Layer M w α X) :
    UnionBound (onDomain M X) := by
  intro x
  obtain ⟨β,r,Y,a,m⟩ := p.bound k e (one x)
  have t := transitive k e o _ _ a
  exact ⟨⟨Y,l.below k e o a r⟩,fun _ s _ f => t (t (m 0) s) f⟩

theorem infinity (p : Basic M w α X) (t : Origin.Ordinal M α) (l : Layer M w α X) :
    ∃ v, Infinite (onDomain M X) v := by
  let u : {x // M.mem x X} := ⟨w,(height k e o _ t _ l).1 _ (p.aboveOmega k e o t l)⟩
  exact ⟨u,((Origin.absolute_omega e (transitive k e o _ _ l) u).mpr o).1.2⟩

theorem separation (p : Basic M w α X) (l : Layer M w α X)
    (q : F (n+1)) (m : Matrix q) (ρ : Env M X n) :
    CanSeparate (onDomain M X) (fun z => Sat (onDomain M X) (cons z ρ) q) := by
  intro x
  obtain ⟨β,r,Y,a,b⟩ := p.bound k e (cons x ρ)
  obtain ⟨y,g⟩ := k.sep q m (Subtype.val ∘ ρ) x.val
  have u : Definable M Y y := cutsBounded (transitive k e o _ _ a) (b 0)
    (ρ := Subtype.val ∘ ρ) (fun j => b j.succ) m g
  obtain ⟨Z,z⟩ := (definition k e w).total Y
  refine ⟨⟨y,l.includes k e a r z _ (Def.containsDefinable e k o z u)⟩,fun v => ?_⟩
  change M.mem v.val y ↔ M.mem v.val x.val ∧ Sat (onDomain M X) (cons v ρ) q
  rw [boundedAt (transitive k e o _ _ l) m,Horn.cons_map]
  exact g v.val

end Basic
end MahloDomains.Godel
