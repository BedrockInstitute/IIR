module

public import IIR.Constructible.Truth

@[expose] public section

set_option autoImplicit false

/-!
# Gödel layers

At i take the union of all Def outputs at earlier indices. At ordinals
this is the ordinary successor and limit recursion. The operation at a
successor is not assumed monotone for arbitrary substructures.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X Y Z i j x y A B : D}

def Layer (M : Model D) (w i A : D) := defineStep.Input M w w i A

def onLayer {a b c : Val n} (s : Formula.Index a) (t : Formula.Index b)
    (u : Formula.Index c) :
    Defines .unbounded (n := n)
      (fun D M ρ => Layer M (a D M ρ) (b D M ρ) (c D M ρ)) :=
  defineStep.onInput s s t u

def dTransitive : Defines .unbounded (n := 2)
    (fun _ M ρ => ∀ A, Layer M (ρ 1) (ρ 0) A → Origin.closed M A) := by
  unfold Origin.closed
  repeat' first | apply onLayer | formula_step

theorem Def.subsets (g : Def M w X Y) (m : M.mem x Y) : sub M.mem x X := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := g.at m
  exact fun _ t => (h.1 _ t).1

variable (k : KPRules M) (e : Extensional M)
include k e

theorem layers (w i : D) : ∃ X, Layer M w i X :=
  Processor.existsInput e k (definition k e w) i

theorem Layer.unique (p : Layer M w i X) (q : Layer M w i Y) : X = Y :=
  Processor.Input.unique e k (definition k e w) p q

omit k in
theorem Layer.origin (p : Layer M w i X) (u : M.mem y X) :
    ∃ j, M.mem j i ∧ ∃ A B, Layer M w j A ∧ Def M w A B ∧ M.mem y B := by
  obtain ⟨j,m,B,r,t⟩ := Processor.Input.fromChild p u
  obtain ⟨A,a,d⟩ := r.source e
  exact ⟨j,m,A,B,a,d,t⟩

theorem Layer.includes (p : Layer M w i X) (q : Layer M w j A)
    (l : M.mem j i) (g : Def M w A B) : sub M.mem B X :=
  Processor.Input.below e k (definition k e w) p l
    (Processor.Input.equation e k (definition k e w) q g)

theorem Layer.monotone (p : Layer M w i X) (q : Layer M w j Y)
    (s : sub M.mem i j) : sub M.mem X Y :=
  Processor.Input.mono e k (definition k e w) p q s

omit k in
theorem Layer.initial (p : Layer M w i X) (u : empty M.mem i) : empty M.mem X := by
  intro z m
  obtain ⟨j,l,_⟩ := p.origin e m
  exact u j l

variable (o : Origin.Omega M w)
include o

theorem Def.self (d : Def M w A B) : M.mem A B := by
  let q := F.or (.mem 0 0) (.nmem 0 0) (n := 1)
  refine d.containsDefinable e k o ⟨0,q,.join .pos .negative,Fin.elim0,?_⟩
  intro z
  exact ⟨fun m => ⟨m,Classical.em _⟩,fun m => m.choose⟩

theorem Def.extend (d : Def M w A B) (t : Transitive M A) : sub M.mem A B := by
  intro z m
  refine d.containsDefinable e k o ⟨1,.mem 0 1,.pos,one ⟨z,m⟩,?_⟩
  intro y
  exact ⟨fun l => ⟨t m l,l⟩,fun ⟨_,l⟩ => l⟩

theorem transitive : ∀ i X, Layer M w i X → Transitive M X := by
  suffices ∀ i X, Layer M w i X → Origin.closed M X by
    exact fun i X p _ _ m t => this i X p _ m _ t
  apply dTransitive.induction k e (one w)
  intro i ih X p x m y h
  obtain ⟨j,u,A,B,r,s,t⟩ := Layer.origin e p m
  have a : Transitive M A := fun _ _ v t => ih _ u _ r _ v _ t
  exact Layer.includes k e p r u s _ (Def.extend k e o s a _ (Def.subsets s t _ h))

theorem Layer.below (p : Layer M w i X) (q : Layer M w j Y) (g : M.mem j i) :
    M.mem Y X := by
  obtain ⟨B,s⟩ := (definition k e w).total Y
  exact p.includes k e q g s _ (Def.self k e o s)

theorem Layer.successor (p : Layer M w i X) (q : Layer M w j Y) (g : PR.Follows M j i) :
    Def M w Y X := by
  obtain ⟨B,s⟩ := (definition k e w).total Y
  have eq : X = B := by
    apply e
    intro z
    refine ⟨fun h => ?_,p.includes k e q g.1 s _⟩
    obtain ⟨l,m,A,C,r,u,b⟩ := p.origin e h
    rcases g.2.2 _ m with a|rfl
    · exact Def.extend k e o s (transitive k e o _ _ q) _ (q.includes k e r a u _ b)
    obtain rfl := r.unique k e q
    exact (definition k e w).unique u s ▸ b
  exact eq.symm ▸ s

theorem Layer.limit (p : Layer M w i X) (l : Origin.Limit M i) (z : D) :
    M.mem z X ↔ ∃ j, M.mem j i ∧ ∃ Y, Layer M w j Y ∧ M.mem z Y := by
  constructor
  · intro m
    obtain ⟨j,b,A,B,r,u,t⟩ := p.origin e m
    obtain ⟨y,g,f⟩ := l.2.2 j b
    obtain ⟨Y,q⟩ := layers k e w y
    exact ⟨y,g,Y,q,q.includes k e r f u _ t⟩
  rintro ⟨j,m,Y,q,g⟩
  exact transitive k e o i X p (p.below k e o q m) g

theorem Layer.definable (p : Layer M w i X) (q : Layer M w j Y)
    (g : PR.Follows M j i) (s : Standard M w) :
    ∀ A, M.mem A X ↔ Definable M Y A :=
  (exactDef e k o s).mp (p.successor k e o q g)

end MahloDomains.Godel

/-!
# The ordinals in the Gödel layer at i form i

This applies to all internal ordinals without assuming external
well-foundedness. It uses just the ordinary bounded test for an ordinal.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {w X Y Z i j : D}

def dMeasured : Defines .unbounded (n := 2)
    (fun _ M ρ => Origin.Ordinal M (ρ 0) → ∀ X, Layer M (ρ 1) (ρ 0) X →
      Stages.Height M X (ρ 0)) := by
  unfold Stages.Height sub
  repeat' first | apply onLayer | apply Origin.atOrdinal | formula_step

theorem ordinalDefinition (e : Extensional M) (t : Transitive M X)
    (p : Stages.Height M X i) : Definable M X i := by
  let a := Origin.dOrdinal .bounded
  refine ⟨0,a.form,a.valid.isPure,Fin.elim0,fun z => ?_⟩
  rw [p.exact]
  have r (m : M.mem z X) :
      Sat (onDomain M X) (one ⟨z,m⟩) a.form ↔ Origin.Ordinal M z :=
    (a.spec _ (ext_domain e t) _).trans (Seven.Recode.absolute a e t _)
  exact ⟨fun h => ⟨h.1,(r h.1).mpr h.2⟩,fun ⟨m,h⟩ => ⟨m,(r m).mp h⟩⟩

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem height : ∀ i, Origin.Ordinal M i → ∀ X, Layer M w i X → Stages.Height M X i := by
  apply dMeasured.induction k e (one w)
  intro i ih t X p
  refine ⟨?_,t,?_⟩
  · intro j m
    obtain ⟨Y,r⟩ := layers k e w j
    obtain ⟨B,s⟩ := (definition k e w).total Y
    have v := ordinalDefinition e (transitive k e o _ _ r) (ih _ m (t.lower m) _ r)
    exact Layer.includes k e p r m s _ (Def.containsDefinable e k o s v)
  · intro z m r
    obtain ⟨j,f,A,B,u,g,a⟩ := Layer.origin e p m
    have h := ih _ f (t.lower f) _ u
    rcases Origin.compare k e z j r (t.lower f) with b|b|b
    · exact t.1 _ f _ b
    · exact b.symm ▸ f
    · exact (Origin.no_self k e j (h.2.2 _ (Def.subsets g a _ b) (t.lower f))).elim

theorem Layer.index (p : Layer M w i X) (q : Layer M w j X)
    (g : Origin.Ordinal M i) (h : Origin.Ordinal M j) : i = j :=
  (height k e o _ g _ p).unique e (height k e o _ h _ q)

theorem Layer.strict (p : Layer M w i X) (q : Layer M w j Y)
    (g : Origin.Ordinal M i) (h : Origin.Ordinal M j) : M.mem i j ↔ M.mem X Y := by
  refine ⟨q.below k e o p,fun t => ?_⟩
  rcases Origin.compare k e i j g h with m|rfl|m
  · exact m
  · obtain rfl := p.unique k e q
    exact (Origin.no_self k e _ t).elim
  · exact (Origin.no_self k e _ (transitive k e o _ _ p (p.below k e o q m) t)).elim

omit o in
theorem aboveAny (z : D) : ∃ i, Origin.Ordinal M i ∧
    ∀ j, M.mem j z → Origin.Ordinal M j → M.mem j i := by
  obtain ⟨a,r⟩ := (Origin.dOrdinal .bounded).sep k e Fin.elim0 z
  obtain ⟨i,t,h⟩ := Origin.ordinal_bound k e a fun _ g => ((r _).mp g).2
  exact ⟨i,t,fun j m b => h _ ((r j).mpr ⟨m,b⟩)⟩

omit o in
theorem next (t : Origin.Ordinal M i) : ∃ j, Origin.Ordinal M j ∧ M.mem i j := by
  obtain ⟨a,m,_⟩ := k.pair i i
  obtain ⟨j,b,h⟩ := aboveAny k e a
  exact ⟨j,b,h i m t⟩

end MahloDomains.Godel

/-!
# The class of constructible sets in a model

Only ordinal indices are used. In particular, a transmitter for collection
will have to supply genuine ordinal labels, even in an ill-founded model.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X Y i j x y : D}

def Constructible (M : Model D) (x : D) :=
  ∃ w, Origin.Omega M w ∧ ∃ i, Origin.Ordinal M i ∧ ∃ X, Layer M w i X ∧ M.mem x X

abbrev Object (M : Model D) := Subtype (Constructible M)
abbrev innerWorld (M : Model D) := Section.model M (Constructible M)

def dConstructible : Defines .unbounded (n := 1) (fun _ M ρ => Constructible M (ρ 0)) := by
  unfold Constructible
  repeat' first | apply onLayer | apply Origin.atOrdinal |
      (apply Defines.weaken; apply Stratification.Hierarchy.onOmega) | formula_step

def axiomL : F 0 := .all dConstructible.form

theorem introL (e : Extensional M) (x : D) :
    Sat M (one x) dConstructible.form ↔ Constructible M x :=
  dConstructible.spec M e (one x)

theorem readL (e : Extensional M) : TrueIn M axiomL ↔ ∀ x, Constructible M x :=
  forall_congr' (introL e)

variable (k : KPRules M) (e : Extensional M)
include k e

theorem closed : Section.closed M (Constructible M) := by
  rintro s t ⟨w,u,i,r,A,p,m⟩ l
  exact ⟨w,u,i,r,A,p,transitive k e u i A p m l⟩

theorem extensional : Extensional (innerWorld M) := Arithmetic.subext (closed k e) e

theorem inductionRule (A : F (n+1)) (a : Pure A) (ρ : Fin n → Object M) :
    SetInd (innerWorld M) (fun x => Sat (innerWorld M) (cons x ρ) A) :=
  Section.inductionRule (introL e) dConstructible.valid k (closed k e) A a ρ

variable (o : Origin.Omega M w)
include o

theorem containsOrdinal (x : D) (r : Origin.Ordinal M x) : Constructible M x := by
  obtain ⟨i,t,b⟩ := next k e r
  obtain ⟨X,a⟩ := layers k e w i
  exact ⟨w,o,i,t,X,a,(height k e o i t X a).1 _ b⟩

theorem Layer.belongs (t : Origin.Ordinal M i) (a : Layer M w i X) : Constructible M X := by
  obtain ⟨j,r,m⟩ := next k e t
  obtain ⟨Y,c⟩ := layers k e w j
  exact ⟨w,o,j,r,Y,c,c.below k e o a m⟩

theorem Constructible.index (m : Constructible M x) :
    ∃ i, Origin.Ordinal M i ∧ ∃ X, Layer M w i X ∧ M.mem x X := by
  obtain ⟨v,a,d⟩ := m
  exact Origin.omega_unique k e a o ▸ d

omit o in
theorem larger (t : Origin.Ordinal M i) (r : Origin.Ordinal M j) :
    ∃ l, Origin.Ordinal M l ∧ M.mem i l ∧ M.mem j l := by
  obtain ⟨a,b,c⟩ := k.pair i j
  obtain ⟨l,d,u⟩ := aboveAny k e a
  exact ⟨l,d,u _ b t,u _ c r⟩

theorem together (ρ : Fin n → Object M) :
    ∃ i, Origin.Ordinal M i ∧ ∃ X, Layer M w i X ∧ Members M X (Subtype.val ∘ ρ) := by
  induction n with
  | zero =>
    obtain ⟨X,a⟩ := layers k e w w
    exact ⟨w,o.1.1,X,a,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨i,t,X,b,r⟩ := (ρ 0).property.index k e o
    obtain ⟨j,u,Y,c,s⟩ := ih (ρ ∘ Fin.succ)
    obtain ⟨l,g,z,f⟩ := larger k e t u
    obtain ⟨A,a⟩ := layers k e w l
    have p := transitive k e o l A a
    refine ⟨l,g,A,a,fun x => ?_⟩
    cases x using Fin.cases with
    | zero => exact p (a.below k e o b z) r
    | succ x => exact p (a.below k e o c f) (s x)

theorem pair : PairBound (innerWorld M) := by
  intro x y
  obtain ⟨i,t,X,b,r⟩ := together k e o (cons x (one y))
  exact ⟨⟨X,b.belongs k e o t⟩,r 0,r 1⟩

theorem unionBound : UnionBound (innerWorld M) := by
  intro x
  obtain ⟨i,t,X,b,r⟩ := x.property.index k e o
  have m := transitive k e o i X b
  exact ⟨⟨X,b.belongs k e o t⟩,fun _ a _ v => m (m r a) v⟩

theorem infinity : ∃ x, Infinite (innerWorld M) x := by
  let a : Object M := ⟨w,containsOrdinal k e o _ o.1.1⟩
  have r : Origin.Omega (innerWorld M) a :=
    (Kernel.atClass e (closed k e) (Origin.dOmega .bounded) (one a)).mpr o
  exact ⟨a,r.1.2⟩

end MahloDomains.Godel

/-!
# Bounded separation in the union of the Gödel layers

Put the domain and parameters at a common ordinal level. Its successor
contains the actual cut, by the positive direction for ordinary formulas.
We do not need the converse about standard integers here.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X Y i j x y : D}

def narrowed (q : F (n+1)) : F (n+2) := .and (.mem 0 1) (ren (up Fin.succ) q)

theorem cutIn {x : {x // M.mem x X}} {ρ : Env M X n} (q : F (n+1))
    (z : {x // M.mem x X}) :
    Sat (onDomain M X) (cons z (cons x ρ)) (narrowed q) ↔
      M.mem z.val x.val ∧ Sat (onDomain M X) (cons z ρ) q := by
  rw [narrowed,Sat,sat_ren,cons_up]
  rfl

theorem boundedAt (t : Transitive M X) {q : F n} (m : Matrix q) (ρ : Env M X n) :
    Sat (onDomain M X) ρ q ↔ Sat M (Subtype.val ∘ ρ) q :=
  Section.same (M := M) (X := fun x => M.mem x X) (fun {_ _} i j => t i j) m ρ

theorem cutsBounded (t : Transitive M X)
    (a : M.mem x X) {ρ : Fin n → D} (s : Members M X ρ)
    {q : F (n+1)} (m : Matrix q)
    (g : ∀ z, M.mem z y ↔ M.mem z x ∧ Sat M (cons z ρ) q) :
    Definable M X y := by
  refine ⟨n+1,narrowed q,.both .pos (m.pure.rename _),cons ⟨x,a⟩ (Slice.down s),fun z => ?_⟩
  have read (h : M.mem z X) :
      Sat (onDomain M X) (cons ⟨z,h⟩ (cons ⟨x,a⟩ (Slice.down s))) (narrowed q) ↔
        M.mem z x ∧ Sat M (cons z ρ) q := by
    rw [cutIn q,boundedAt t m,Horn.cons_map]
    rfl
  rw [g]
  exact ⟨fun v => ⟨t a v.1,(read _).mpr v⟩,fun ⟨h,v⟩ => (read h).mp v⟩

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem Layer.successors (t : Origin.Ordinal M i) (a : Layer M w i X)
    (d : Definable M X y) : Constructible M y := by
  obtain ⟨j,b,l⟩ := next k e t
  obtain ⟨Y,v⟩ := layers k e w j
  obtain ⟨B,g⟩ := (definition k e w).total X
  exact ⟨w,o,j,b,Y,v,v.includes k e a l g _ (Def.containsDefinable e k o g d)⟩

theorem separation (q : F (n+1)) (m : Matrix q) (ρ : Fin n → Object M) :
    CanSeparate (innerWorld M) (fun z => Sat (innerWorld M) (cons z ρ) q) := by
  intro x
  obtain ⟨i,t,X,a,l⟩ := together k e o (cons x ρ)
  obtain ⟨y,g⟩ := k.sep q m (Subtype.val ∘ ρ) x.val
  have p : Constructible M y := a.successors k e o t
    (cutsBounded (transitive k e o _ _ a) (l 0)
       (ρ := Subtype.val ∘ ρ) (fun i => l i.succ) m g)
  refine ⟨⟨y,p⟩,fun z => ?_⟩
  change M.mem z.val y ↔ M.mem z.val x.val ∧ Sat (Section.model M (Constructible M)) (cons z ρ) q
  rw [Section.same (closed k e) m,Horn.cons_map]
  exact g z.val

end MahloDomains.Godel

/-!
# Collecting answers in one constructible layer

The ambient instance collects packets certifying the ordinal and the
computed level of each witness. Their indices have one ordinal bound.
The packets themselves need not be constructible.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w : D}

def Packed (q : F (n+2)) (M : Model D) (w x Z : D) (ρ : Fin n → D) :=
  ∃ i, M.mem i Z ∧ Origin.Ordinal M i ∧ ∃ X, M.mem X Z ∧
    (∃ W, M.mem W Z ∧ defineStep.Certificate M w w i X W) ∧
    ∃ y, M.mem y X ∧ Sat M (cons y (cons x ρ)) q

def dPacked (q : F (n+2)) (m : Matrix q) : Defines .bounded (n := n+3)
    (fun _ M ρ => Packed q M (ρ 2) (ρ 1) (ρ 0) (fun i => ρ i.succ.succ.succ)) := by
  unfold Packed
  repeat' first | apply Origin.atOrdinal | apply defineStep.checked | formula_step
  let d : Defines .bounded (n := n+2) (fun _ M ρ => Sat M ρ q) :=
    ⟨q,m,fun _ _ _ => Iff.rfl⟩
  let z : Ren (n+2) (n+6) := cons 0 (cons 4 (fun i => i.succ.succ.succ.succ.succ.succ))
  apply (d.place z).change
  intro D M _ ρ
  simp only [z,Horn.cons_map]
  rfl

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem gather (q : F (n+2)) (m : Matrix q) {x : D} (ρ : Fin n → D)
    (h : ∀ s, M.mem s x → ∃ y, Constructible M y ∧ Sat M (cons y (cons s ρ)) q) :
    ∃ j, Origin.Ordinal M j ∧ ∃ Y, Layer M w j Y ∧
      ∀ s, M.mem s x → ∃ y, M.mem y Y ∧ Sat M (cons y (cons s ρ)) q := by
  have t (s : D) (l : M.mem s x) : ∃ Z, Packed q M w s Z ρ := by
    obtain ⟨y,g,r⟩ := h s l
    obtain ⟨i,v,X,a,p⟩ := g.index k e o
    obtain ⟨W,f⟩ := Processor.Input.certify k a
    let H := Horn.modelStock k
    let xs := [i,X,W]
    exact ⟨H.finite xs,i,H.member (xs := xs) (.head _),v,
      X,H.member (xs := xs) (.tail _ (.head _)),
      ⟨W,H.member (xs := xs) (.tail _ (.tail _ (.head _))),f⟩,y,p,r⟩
  obtain ⟨S,l⟩ := (dPacked q m).col k e (cons w ρ) x t
  obtain ⟨U,u⟩ := k.union S
  obtain ⟨j,v,b⟩ := aboveAny k e U
  obtain ⟨Y,p⟩ := layers k e w j
  refine ⟨j,v,Y,p,fun s h => ?_⟩
  obtain ⟨Z,hz,i,hi,oi,X,_,⟨_,_,q'⟩,y,g,r⟩ := l s h
  exact ⟨y,transitive k e o _ _ p (p.below k e o q'.input (b i (u _ hz _ hi) oi)) g,r⟩

theorem collection (q : F (n+2)) (m : Matrix q) (ρ : Fin n → Object M) :
    CanCollect (innerWorld M) (fun x y => Sat (innerWorld M) (cons y (cons x ρ)) q) := by
  intro a h
  have abs (x y : Object M) : Sat (innerWorld M) (cons y (cons x ρ)) q ↔
      Sat M (cons y.val (cons x.val (Subtype.val ∘ ρ))) q := by
    rw [Section.same (closed k e) m,Horn.cons_map,Horn.cons_map]
  have t (s : D) (l : M.mem s a.val) :
      ∃ y, Constructible M y ∧ Sat M (cons y (cons s (Subtype.val ∘ ρ))) q := by
    let x : Object M := ⟨s,closed k e a.property l⟩
    obtain ⟨y,b⟩ := h x l
    exact ⟨y.val,y.property,(abs x y).mp b⟩
  obtain ⟨j,v,Y,p,f⟩ := gather k e o q m _ t
  refine ⟨⟨Y,p.belongs k e o v⟩,fun x b => ?_⟩
  obtain ⟨y,g,r⟩ := f x.val b
  let y' : Object M := ⟨y,closed k e (p.belongs k e o v) g⟩
  exact ⟨y',g,(abs x y').mpr r⟩

omit o in
theorem rules : KPRules (innerWorld M) := by
  obtain ⟨u,r⟩ := Origin.exists_omega k e
  exact ⟨fun x y _ eq => extensional k e x y eq ▸ id,pair k e r,unionBound k e r,
    infinity k e r,fun A => inductionRule k e A,fun A => separation k e r A,
    fun A => collection k e r A⟩

omit o in
theorem inner : Kernel.Inner M (Constructible M) := by
  obtain ⟨u,r⟩ := Origin.exists_omega k e
  exact ⟨closed k e,rules k e,containsOrdinal k e r⟩

end MahloDomains.Godel
