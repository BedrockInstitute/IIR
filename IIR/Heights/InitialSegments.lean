module

public import IIR.Heights.InnerModels

@[expose] public section

set_option autoImplicit false

/-!
# Every internal ordinal belongs to the class, and the class recognizes itself

At a hypothetical missing ordinal α whose predecessors are all present,
apply the ambient collection argument to its predecessors. The ordinal
part of the resulting bound inside the class must equal α.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {w a α : D}

def complete : F 0 := .all dMade.form

theorem readComplete (e : Extensional M) : TrueIn M complete ↔ ∀ x, Made M x :=
  forall_congr' (spec e)

variable (k : KPRules M) (e : Extensional M)
include k e

theorem ordinal (a : Entry M) : Origin.Ordinal (world M) a ↔ Origin.Ordinal M a.val :=
  absolute k e (Origin.dOrdinal .bounded) (one a)

theorem allOrdinals : ∀ α, Origin.Ordinal M α → Made M α := by
  apply ((Origin.dOrdinal .unbounded).implies dMade).induction k e Fin.elim0
  intro α prior h
  apply Classical.byContradiction
  intro lost
  obtain ⟨v,g⟩ := Origin.exists_omega k e
  obtain ⟨b,m,u⟩ := cover k e g (x := α) (fun s p => prior s p (h.lower p))
  let b' : Entry M := ⟨b,m⟩
  obtain ⟨q,s⟩ := (Origin.dOrdinal .bounded).sep (rules k e)
    (extensional k e) Fin.elim0 b'
  have equal : q.val = α := by
    apply e
    intro x
    constructor
    · intro t
      let x' : Entry M := ⟨x,closed k e q.property t⟩
      have r := (ordinal k e x').mp ((s x').mp t).2
      rcases Origin.compare k e x α r h with z|z|z
      · exact z
      · exact (lost (z ▸ x'.property)).elim
      · exact (lost (closed k e x'.property z)).elim
    · intro t
      exact (s ⟨x,prior x t (h.lower t)⟩).mpr
        ⟨u x t,(ordinal k e _).mpr (h.lower t)⟩
  exact lost (equal ▸ q.property)

theorem outward {w x y : Entry M} (r : Stage (world M) w x y) :
    Stage M w.val x.val y.val := by
  obtain ⟨R,g⟩ := r
  exact ⟨R.val,(absolute k e dTrace (cons w (cons R (cons x (cons y Fin.elim0))))).mp g⟩

theorem covered (o : Origin.Omega M w) :
    Graphs.Covered (world M) ⟨w,natural k e o⟩ := by
  intro x
  obtain ⟨i,a,p,m⟩ := level k e o x.property
  obtain ⟨α,r,U,V,l,y,b⟩ := Stages.bounded k e w i
  obtain rfl := deterministic k e _ _ _ _ p l
  let α' : Entry M := ⟨α,allOrdinals k e _ r⟩
  let w' : Entry M := ⟨w,natural k e o⟩
  obtain ⟨c,d⟩ := stages (rules k e) (extensional k e) w' α'
  have equal : V = c.val := deterministic k e _ _ _ _ y (outward k e d)
  exact ⟨α',c,⟨(ordinal k e _).mpr r,d⟩,show M.mem x.val c.val from equal ▸ b _ m⟩

theorem inside : TrueIn (world M) complete := by
  obtain ⟨v,g⟩ := Origin.exists_omega k e
  apply (readComplete (extensional k e)).mpr
  intro x
  obtain ⟨i,b,r,m⟩ := covered k e g x
  exact ⟨_,omega k e g,i,b,r.2,m⟩

end MahloDomains.Kernel

/-!
# The least transitive subclass satisfying KP with all the old ordinals

Every such subclass computes exactly the same class of constructed sets.
The subclass need not have an ambient definition. Both inclusions compare
actual membership, even in externally ill-founded models.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {X : D → Prop} {x : D} {n : Nat}

def Inner (M : Model D) (X : D → Prop) :=
  Section.closed M X ∧ KPRules (Section.model M X) ∧ ∀ α, Origin.Ordinal M α → X α

variable (e : Extensional M)
include e

theorem atClass (t : Section.closed M X) {P : Rel n}
    (a : Defines .bounded P) (ρ : Fin n → Subtype X) :
    P _ (Section.model M X) ρ ↔ P _ M (Subtype.val ∘ ρ) := by
  rw [←a.spec _ (Arithmetic.subext t e),←a.spec M e,Section.same t a.valid]

theorem preserve (t : Section.closed M X) {w i y : Subtype X}
    (p : Stage (Section.model M X) w i y) :
    Stage M w.val i.val y.val := by
  obtain ⟨R,g⟩ := p
  exact ⟨R.val,(atClass e t dTrace (cons w (cons R (cons i (cons y Fin.elim0))))).mp g⟩

theorem outwardClass (t : Section.closed M X) {x : Subtype X}
    (r : Made (Section.model M X) x) : Made M x.val := by
  obtain ⟨w,q,i,b,p,m⟩ := r
  exact ⟨w.val,(atClass e t (Origin.dOmega .bounded) (one w)).mp q,
    i.val,b.val,preserve e t p,m⟩

variable (k : KPRules M)
include k

theorem inwardClass (t : Inner M X) (p : Made M x) :
    ∃ m : X x, Made (Section.model M X) ⟨x,m⟩ := by
  obtain ⟨w,o,i,a,s,g⟩ := p
  obtain ⟨β,b,A,B,l,y,r⟩ := Stages.bounded k e w i
  obtain rfl := deterministic k e _ _ _ _ l s
  let v : Subtype X := ⟨w,t.2.2 _ o.1.1⟩
  let z : Subtype X := ⟨β,t.2.2 _ b⟩
  obtain ⟨c,d⟩ := stages t.2.1 (Arithmetic.subext t.1 e) v z
  have eq : B = c.val := deterministic k e _ _ _ _ y (preserve e t.1 d)
  have j : M.mem x c.val := eq ▸ r _ g
  exact ⟨t.1 c.property j,v,(atClass e t.1 (Origin.dOmega .bounded) (one v)).mpr o,
    z,c,d,j⟩

theorem computes (t : Inner M X) (x : Subtype X) :
    Made (Section.model M X) x ↔ Made M x.val := by
  refine ⟨outwardClass e t.1,fun p => ?_⟩
  obtain ⟨_,g⟩ := inwardClass e k t p
  exact g

theorem least : Inner M (Made M) ∧ ∀ Y, Inner M Y → ∀ x, Made M x → Y x :=
  ⟨⟨closed k e,rules k e,allOrdinals k e⟩,
    fun _ t _ p => (inwardClass e k t p).choose⟩

theorem unique (t : Inner M X) :
    TrueIn (Section.model M X) complete ↔ X = Made M := by
  rw [readComplete (Arithmetic.subext t.1 e)]
  constructor
  · intro u
    exact funext fun x => propext ⟨fun v => outwardClass e t.1 (u ⟨x,v⟩),
      (least e k).2 X t x⟩
  rintro rfl
  exact (readComplete (extensional k e)).mp (inside k e)

end MahloDomains.Kernel

/-!
# The class computed inside an admissible set

Relative to a transitive KP member of height α, its own class of all
constructed sets agrees exactly with the registered output at α.
The original set can have additional elements.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy Stages IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w h a α : D}
variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem within (i : admissible M h) (q : Stage M w h a) (x : {x // M.mem x h}) :
    Made (onDomain M h) x ↔ M.mem x.val a := by
  let v : {x // M.mem x h} := ⟨w,omegaIn k e i o⟩
  have ov := (Origin.absolute_omega e i.1 v).mpr o
  constructor
  · rintro ⟨u,p,j,b,t,m⟩
    obtain rfl := Origin.omega_unique ((kp_rules _).mp i.2) (ext_domain e i.1) p ov
    exact (q.below k e (trace_up e i.1 t) j.property).1 _ m
  intro m
  obtain ⟨j,r,b,g,t,R,s,l⟩ := q.runs k e i o m
  exact ⟨v,ov,⟨j,r⟩,⟨b,g⟩,⟨⟨R,s⟩,(trace_iff e i.1 v ⟨R,s⟩ ⟨j,r⟩ ⟨b,g⟩).mpr l⟩,t⟩

theorem classAt (i : admissible M h) (g : Height M h α) (p : Index M w α a) (x : D) :
    M.mem x a ↔ ∃ t : M.mem x h, Made (onDomain M h) ⟨x,t⟩ := by
  obtain ⟨b,r⟩ := stages k e w h
  obtain rfl := deterministic k e _ _ _ _ p.2 (atHeight k e o i g r)
  exact ⟨fun m => ⟨r.sub k e i o _ m,(within k e o i r _).mpr m⟩,
    fun ⟨t,q⟩ => (within k e o i r ⟨x,t⟩).mp q⟩

theorem fixed (i : admissible M h) : TrueIn (onDomain M h) complete ↔ Marked M h := by
  rw [readComplete (ext_domain e i.1)]
  constructor
  · intro f
    obtain ⟨b,r⟩ := stages k e w h
    have u := e b h fun y => Iff.intro (r.sub k e i o y) fun m =>
      (within k e o i r ⟨y,m⟩).mp (f _)
    subst b
    exact r.mark k e i o (i.interior _)
  exact fun m x => (within k e o i (m.fixed k e o) x).mpr x.property

theorem characterized (g : Height M h α) :
    Stages.Level M w α h ↔ admissible M h ∧ TrueIn (onDomain M h) complete :=
  ⟨fun p => ⟨p.2,(fixed k e o p.2).mpr (marked k e o p)⟩,
    fun ⟨i,t⟩ => levelOfMarked k e o ((fixed k e o i).mp t) g⟩

end MahloDomains.Kernel

/-!
# Inner transitive structures and recursive Mahlo ordinals

For an arbitrary inner structure with all the ordinals, the four bounded
queries determining the canonical member and its properties are absolute.
The witnesses needed for the converse already belong to the smallest one.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy Stages IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {X : D → Prop} {w : D}
    {v α a : Subtype X} {n : Nat}
variable (k : KPRules M) (e : Extensional M) (t : Inner M X)
include e t

theorem smallMark (a : Subtype X) : Marked (Section.model M X) a ↔ Marked M a.val :=
  atClass e t.1 dMarked (one a)

theorem smallHeight (a α : Subtype X) :
    Height (Section.model M X) a α ↔ Height M a.val α.val :=
  atClass e t.1 dHeight (cons α (one a))

theorem smallOmega (v : Subtype X) :
    Origin.Omega (Section.model M X) v ↔ Origin.Omega M v.val :=
  atClass e t.1 (Origin.dOmega .bounded) (one v)

include k

theorem smallLevel (o : Origin.Omega M v.val) :
    Stages.Level (Section.model M X) v α a ↔ Stages.Level M v.val α.val a.val := by
  have r := Arithmetic.subext t.1 e
  have f := (smallOmega e t v).mpr o
  constructor
  · intro p
    exact levelOfMarked k e o ((smallMark e t a).mp (marked t.2.1 r f p))
      ((smallHeight e t a α).mp (levelHeight t.2.1 r f p))
  intro p
  exact levelOfMarked t.2.1 r f ((smallMark e t a).mpr (marked k e o p))
    ((smallHeight e t a α).mpr (levelHeight k e o p))

theorem smallReflection (o : Origin.Omega M v.val)
    (p : Stages.Level M v.val α.val a.val) :
    Reflects (Section.model M X) v α a ↔ Reflects M v.val α.val a.val := by
  have r := Arithmetic.subext t.1 e
  have f := (smallOmega e t v).mpr o
  have h := (smallLevel (α := α) (a := a) k e t o).mpr p
  have a' := Section.sameOne t.1 a Graphs.matrixRequirement
  rw [Graphs.readRequirement r,Graphs.readRequirement e,Graphs.markedTest t.2.1 r f h,
    Graphs.markedTest k e o p,and_iff_right (marked t.2.1 r f h),
    and_iff_right (marked k e o p)] at a'
  exact a'

theorem smallLevelExists (o : Origin.Omega M v.val) :
    (∃ a, Stages.Level (Section.model M X) v α a) ↔
    ∃ a, Stages.Level M v.val α.val a := by
  constructor
  · rintro ⟨a,p⟩
    exact ⟨a.val,(smallLevel k e t o).mp p⟩
  rintro ⟨a,p⟩
  have l := (least e k).2 X t a (madeStage k e o p.1.2)
  exact ⟨⟨a,l⟩,(smallLevel k e t o).mpr p⟩

theorem smallRecursive (o : Origin.Omega M v.val) :
    Recursive (Section.model M X) v α ↔ Recursive M v.val α.val := by
  constructor
  · rintro ⟨a,p,r⟩
    have h := (smallLevel (α := α) (a := a) k e t o).mp p
    exact ⟨a.val,h,(smallReflection k e t o h).mp r⟩
  rintro ⟨a,p,r⟩
  have l := (least e k).2 X t a (madeStage k e o p.1.2)
  let a' : Subtype X := ⟨a,l⟩
  exact ⟨a',(smallLevel k e t o).mpr p,(smallReflection (α := α) (a := a') k e t o p).mpr r⟩

theorem smallChain (o : Origin.Omega M v.val) :
    chain (Section.model M X) (Recursive (Section.model M X) v) n α ↔
    chain M (Recursive M v.val) n α.val := by
  induction n generalizing α with
  | zero => exact smallRecursive k e t o
  | succ i ih =>
    rw [chain,chain,smallRecursive k e t o]
    apply and_congr_right'
    constructor
    · rintro ⟨b,u,f⟩
      exact ⟨b.val,u,ih.mp f⟩
    rintro ⟨b,u,f⟩
    exact ⟨⟨b,t.1 α.property u⟩,u,ih.mpr f⟩

end MahloDomains.Kernel

/-!
# Invariance under inner structures, including nonstandard ordinals

Changing the enclosing structure to a transitive KP class containing all
the ordinals leaves each marked row test and every standard length unchanged.
In particular the same ordinals occupy the first places.
-/
namespace MahloDomains.Kernel
open SetLogic Stratification.Hierarchy Stages IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {X : D → Prop} {n : Nat}
    {v α : Subtype X} {w : D}

theorem stageCriterion (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w) :
    Models M (stage n) ↔ ∃ α, chain M (Recursive M w) n α := by
  rw [← Graphs.rowModel,← Graphs.readDemand k e o]
  constructor
  · exact fun h => h .step
  intro u C h
  cases h with
  | base f => exact (kp_rules _).mpr k f
  | step => exact u

variable (k : KPRules M) (e : Extensional M) (t : Inner M X)
include k e t

theorem smallFirst (o : Origin.Omega M v.val) :
    First (Section.model M X) v n α ↔ First M v.val n α.val := by
  rw [First,First,smallChain k e t o]
  apply and_congr_right'
  constructor
  · intro a b l c
    let b' : Subtype X := ⟨b,t.1 α.property l⟩
    exact a b' l ((smallChain k e t o).mpr c)
  exact fun a b l c => a b.val l ((smallChain k e t o).mp c)

theorem smallStage (n : Nat) :
    Models (Section.model M X) (stage n) ↔ Models M (stage n) := by
  obtain ⟨v,g⟩ := Origin.exists_omega t.2.1 (Arithmetic.subext t.1 e)
  have h := (smallOmega e t v).mp g
  rw [stageCriterion t.2.1 (Arithmetic.subext t.1 e) g,stageCriterion k e h]
  constructor
  · rintro ⟨α,m⟩
    exact ⟨α.val,(smallChain k e t h).mp m⟩
  rintro ⟨α,m⟩
  exact ⟨⟨α,t.2.2 α (asOrdinal m)⟩,(smallChain k e t h).mpr m⟩

theorem smallUnion : Models (Section.model M X) external ↔ Models M external := by
  constructor
  · rintro s _ ⟨n,h⟩
    exact (smallStage k e t n).mp (fun _ f => s ⟨n,f⟩) h
  rintro s _ ⟨n,h⟩
  exact (smallStage k e t n).mpr (fun _ f => s ⟨n,f⟩) h

omit t in
theorem retained (n : Nat) : Models (world M) (stage n) ↔ Models M (stage n) :=
  smallStage k e (least e k).1 n

omit t in
theorem retainedAll : Models (world M) external ↔ Models M external :=
  smallUnion k e (least e k).1

end MahloDomains.Kernel
