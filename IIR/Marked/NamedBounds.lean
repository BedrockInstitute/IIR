module

public import IIR.Marked.AtomicParameters

@[expose] public section

set_option autoImplicit false

/-!
# A conditional lower bound for the reading with an unrestricted named bound

Each external proof chooses a finite table before a model is supplied.
The same distinguished domain validates all the leaves and one additional
benchmark. The latter lets us transport WF to the ambient model.
-/
namespace Stratification.MarkedTheory.Name
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
variable {n : Nat} {Γ : Seq n}

theorem combine {P Q : F 1} (p : Table true P) (q : Table true Q) :
    ∃ R, Table true R ∧ ∀ {D : Type} (M : Model D) (d : D),
      Sat M (one d) R → Sat M (one d) P ∧ Sat M (one d) Q := by
  induction p with
  | basis => exact ⟨_,q,fun _ _ a => ⟨q.mark a,a⟩⟩
  | step a _ ih =>
    obtain ⟨R,g,f⟩ := ih
    refine ⟨_,.step a g,?_⟩
    intro D M d h
    obtain ⟨r,s⟩ := f M d h.2
    exact ⟨⟨h.1,r⟩,s⟩

def Tested (Γ : Seq n) :=
  ∃ P, Table true P ∧ ∀ {D : Type} (M : Model D), Extensional M →
    Models M (Theory true) → ∀ d, Sat M (one d) P → Deriv (TrueIn (onDomain M d)) Γ

theorem finiteProof (p : Deriv T Γ) : Tested Γ := by
  induction p with
  | init A => exact ⟨_,.basis,fun _ _ _ _ _ => .init A⟩
  | ax c =>
    cases c with
    | base h =>
      exact ⟨_,.basis,fun _ e t _ q => .ax ((adequate e (oldBase t) q).2 h)⟩
    | reflect L A f =>
      refine ⟨_,.step (oneCall (.each f.pure)) .basis,?_⟩
      intro D M e t d q
      exact .ax (three e t q.2 L ((readAsk _).mp q.1))
  | sub a _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .sub a (h M e t d q)⟩
  | cut A _ _ i j =>
    obtain ⟨P,u,h⟩ := i
    obtain ⟨Q,v,k⟩ := j
    obtain ⟨R,w,f⟩ := combine u v
    refine ⟨R,w,?_⟩
    intro D M e t d q
    exact .cut A (h M e t d (f M d q).1) (k M e t d (f M d q).2)
  | and _ _ i j =>
    obtain ⟨P,u,h⟩ := i
    obtain ⟨Q,v,k⟩ := j
    obtain ⟨R,w,f⟩ := combine u v
    refine ⟨R,w,?_⟩
    intro D M e t d q
    exact .and (h M e t d (f M d q).1) (k M e t d (f M d q).2)
  | or _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .or (h M e t d q)⟩
  | all _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .all (h M e t d q)⟩
  | ex A j _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .ex A j (h M e t d q)⟩
  | fresh _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .fresh (h M e t d q)⟩

theorem atOneDomain {C : F 0} (p : Provable T C) {D : Type} (M : Model D)
    (e : Extensional M) (t : Models M (Theory true)) :
    ∃ d, mahlo M d ∧ TrueIn (onDomain M d) C := by
  obtain ⟨P,b,h⟩ := finiteProof p
  obtain ⟨d,⟨r,s⟩,_⟩ := t (.plus 0 (.step (oneCall Triple.universal.bounded.pure) b))
  have a := benchmark e t (b.mark s) ((readAsk _).mp r)
  letI := ((kp_rules _).mp (adequate e (oldBase t) (b.mark s)).2).nonempty
  exact ⟨d,a,sound (fun _ h => h) (h M e t d s)⟩

theorem sameCode (q : PR 2) (p : Provable T (PR.WF q)) :
    Provable (Theory true) (PR.WF q) := by
  apply completeTheory
  intro D M e t
  obtain ⟨d,h,c⟩ := atOneDomain p M e t
  exact upward ((kp_rules _).mp (ambient (oldBase t))) e h c

theorem lowerBound : o T ≤ o (Theory true) :=
  Increment.relation sameCode

theorem alternatives :
    o KPM < o (Theory false) ∧ o (Theory false) < IIR.ordinal ∧
      IIR.ordinal < o T ∧ o T ≤ o (Theory true) :=
  ⟨interval.1,interval.2,IIR.strictUpper.2,lowerBound⟩

end Stratification.MarkedTheory.Name

/-!
# What if the distinguished bound also changes in the consequent?

It suffices to use the new bound once in front of an ordinary bounded
matrix. The tests in this file are pure and the original pack operation
does not require any parameters to be in the returned set.
-/
namespace Stratification.MarkedTheory.Name.Rebind
open SetLogic IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {d : D}

def Changed (M : Model D) (d : D) (A : F (n+3)) :=
  ∀ ρ : Fin n → D, Members M d ρ →
    (∀ x, M.mem x d → ∃ y, M.mem y d ∧ Sat M (cons y (cons x (cons d ρ))) A) →
    ∃ w, M.mem w d ∧ M.ad w ∧
      ∀ x, M.mem x w → ∃ y, M.mem y w ∧ Sat M (cons y (cons x (cons w ρ))) A

def turn : Ren (n+1) (n+2) := cons 0 (fun i => i.succ.succ)

def rule (A : F (n+3)) : F 1 :=
  closeAt (imp (ball 0 (bex 1 A))
    (bex 0 (.and (.ad 0) (ball 0 (bex 1 (ren (up (up turn)) A))))))

theorem readRule (A : F (n+3)) :
    Sat M (one d) (rule A) ↔ Changed M d A := by
  rw [rule,closed]
  have t (w : D) (ρ : Fin n → D) : cons w (cons d ρ) ∘ turn = cons w ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  simp only [sat_imp,sat_ball,sat_bex,Sat,cons_zero,sat_ren,cons_up,t]
  exact Iff.rfl

def last (B : F (n+3)) : F (n+3) := ball 2 (ren (up (up (up Fin.succ))) B)

theorem matrixLast {B : F (n+3)} (h : Matrix B) : Matrix (packet (last B)) :=
  packetPure (.every (h.rename _))

theorem lastRead (B : F (n+3)) (ρ : Fin n → D) (d x y : D) :
    Sat M (cons y (cons x (cons d ρ))) (last B) ↔
      ∀ z, M.mem z d → Sat M (cons z (cons y (cons x ρ))) B := by
  simp only [last,sat_ball,sat_ren,cons_up]
  exact Iff.rfl

theorem applyRule (e : Extensional M) (t : Models M Base) (a : M.ad d)
    {A : F (n+3)} (c : Changed M d (packet A)) (ρ : Fin n → D) (m : Members M d ρ)
    (g : ∀ x, M.mem x d → ∃ y, M.mem y d ∧ Sat M (cons y (cons x (cons d ρ))) A) :
    ∃ w, M.mem w d ∧ M.ad w ∧ Members M w ρ ∧
      ∀ x, M.mem x w → ∃ y, M.mem y w ∧ Sat M (cons y (cons x (cons w ρ))) A := by
  have h := adequate e t a
  have k := (kp_rules _).mp h.2
  obtain ⟨w,i,b,f⟩ := c ρ m (by
    intro x j
    obtain ⟨y,l,p⟩ := g x j
    obtain ⟨u,q⟩ := bundle k.pair k.union k.nonempty (cons ⟨y,l⟩ (Slice.down m))
    exact ⟨u.val,u.property,(readPacket ..).mpr ⟨fun i => q i.succ,y,q 0,p⟩⟩)
  have v := adequate e t b
  obtain ⟨x,j⟩ := (v.interior []).inhabited
  obtain ⟨u,l,p⟩ := f x j
  have q := ((readPacket ..).mp p).1
  refine ⟨w,i,b,fun z => v.1 l (q z),fun z m => ?_⟩
  obtain ⟨s,j,p⟩ := f z m
  obtain ⟨_,y,l,p⟩ := (readPacket ..).mp p
  exact ⟨y,v.1 j l,p⟩

theorem ordinary {R : F (n+2)}
    (f : Changed M d (packet (weaken R))) : Call M d (packet (weaken R)) := by
  intro ρ m g
  obtain ⟨w,i,a,s⟩ := f ρ m g
  refine ⟨w,i,a,fun x j => ?_⟩
  obtain ⟨u,l,z⟩ := s x j
  refine ⟨u,l,?_⟩
  rw [readPacket] at z ⊢
  simp only [weaken,sat_ren,cons_up] at z ⊢
  exact z

theorem three (e : Extensional M) (t : Models M Base) (a : M.ad d)
    (L : Fragment) {B : F (n+3)} (h : Matrix B)
    (f : Changed M d (packet (last B))) :
    TrueIn (onDomain M d) (close (SetLogic.reflection L B)) := by
  have s := (adequate e t a).1
  apply (sat_close ..).mpr
  intro ρ
  apply (Slice.reflects ..).mpr
  intro g
  have m : Members M d (Subtype.val ∘ ρ) := fun i => (ρ i).property
  have q : Slice.Ask B (onDomain M d) (Slice.down m) := g
  have r := (Slice.relative B h s m).mp q
  obtain ⟨w,i,b,j,k⟩ := applyRule e t a f _ m (by
    intro x l
    obtain ⟨y,z,v⟩ := r x l
    exact ⟨y,z,(lastRead ..).mpr v⟩)
  refine ⟨⟨w,i⟩,interiorBelow (x := ⟨w,i⟩) e t s b L,j,fun x u => ?_⟩
  obtain ⟨y,l,p⟩ := k x.val u
  let v : InSet M d := ⟨y,s i l⟩
  refine ⟨v,l,fun z u => ?_⟩
  have r := (lastRead ..).mp p z.val u
  have z₀ := Seven.absolute_expr s (cons z (cons v (cons x ρ))) ⟨B,h⟩
  rw [Horn.cons_map,Horn.cons_map,Horn.cons_map] at z₀
  exact z₀.mpr r

end Stratification.MarkedTheory.Name.Rebind

/-!
# Finite-proof transfer for rebinding

For this lower bound even the new tables can omit their upper chains.
The older variable-bound instances still supply the weak base. The new
requests use only a dummy coordinate or a single final universal bound.
-/
namespace Stratification.MarkedTheory.Name.Rebind
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
variable {n : Nat} {Γ : Seq n}

inductive Tests : F 1 → Prop where
  | basis : Tests (.ad 0)
  | original {k : Nat} {P : F 1} {A : F (k+2)} :
      Matrix A → Tests P → Tests (.and (rule (packet (weaken A))) P)
  | extra {k : Nat} {P : F 1} {A : F (k+3)} :
      Matrix A → Tests P → Tests (.and (rule (packet (last A))) P)

theorem Tests.mark {P : F 1} (v : Tests P)
    {D : Type} {M : Model D} {d : D} (s : Sat M (one d) P) : M.ad d := by
  induction v with
  | basis => exact s
  | original _ _ ih | extra _ _ ih => exact ih s.2

inductive System : AxSet where
  | base {C : F 0} : Theory false C → System C
  | next {P : F 1} : Tests P → System (.ex P)

theorem prior {D : Type} {M : Model D} (s : Models M System) : Models M Base :=
  oldBase (b := false) fun _ a => s (.base a)

theorem completeSystem {C : F 0}
    (h : ∀ {D : Type} (M : Model D), Extensional M → Models M System → TrueIn M C) :
    Provable System C := by
  apply complete
  intro M t
  obtain ⟨e,c⟩ := equality (t (.base .ext))
  exact (quotientTruth e c _).mp
    (h _ (show Extensional (quotient M) from Collapse.ext M e)
      fun _ a => (quotientTruth e c _).mpr (t a))

theorem combine {P Q : F 1} (p : Tests P) (q : Tests Q) :
    ∃ R, Tests R ∧ ∀ {D : Type} (M : Model D) (d : D),
      Sat M (one d) R → Sat M (one d) P ∧ Sat M (one d) Q := by
  induction p with
  | basis => exact ⟨_,q,fun _ _ a => ⟨q.mark a,a⟩⟩
  | original a _ ih =>
    obtain ⟨R,g,f⟩ := ih
    refine ⟨_,.original a g,?_⟩
    intro D M d h
    obtain ⟨r,s⟩ := f M d h.2
    exact ⟨⟨h.1,r⟩,s⟩
  | extra a _ ih =>
    obtain ⟨R,g,f⟩ := ih
    refine ⟨_,.extra a g,?_⟩
    intro D M d h
    obtain ⟨r,s⟩ := f M d h.2
    exact ⟨⟨h.1,r⟩,s⟩

def Tested (Γ : Seq n) :=
  ∃ P, Tests P ∧ ∀ {D : Type} (M : Model D), Extensional M →
    Models M System → ∀ d, Sat M (one d) P → Deriv (TrueIn (onDomain M d)) Γ

theorem finiteProof (p : Deriv T Γ) : Tested Γ := by
  induction p with
  | init A => exact ⟨_,.basis,fun _ _ _ _ _ => .init A⟩
  | ax c =>
    cases c with
    | base h =>
      exact ⟨_,.basis,fun _ e t _ q => .ax ((adequate e (prior t) q).2 h)⟩
    | reflect L A f =>
      refine ⟨_,.extra f .basis,?_⟩
      intro D M e t d q
      exact .ax (three e (prior t) q.2 L f ((readRule _).mp q.1))
  | sub a _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .sub a (h M e t d q)⟩
  | cut A _ _ i j =>
    obtain ⟨P,u,h⟩ := i
    obtain ⟨Q,v,k⟩ := j
    obtain ⟨R,w,f⟩ := combine u v
    refine ⟨R,w,?_⟩
    intro D M e t d q
    exact .cut A (h M e t d (f M d q).1) (k M e t d (f M d q).2)
  | and _ _ i j =>
    obtain ⟨P,u,h⟩ := i
    obtain ⟨Q,v,k⟩ := j
    obtain ⟨R,w,f⟩ := combine u v
    refine ⟨R,w,?_⟩
    intro D M e t d q
    exact .and (h M e t d (f M d q).1) (k M e t d (f M d q).2)
  | or _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .or (h M e t d q)⟩
  | all _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .all (h M e t d q)⟩
  | ex A j _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .ex A j (h M e t d q)⟩
  | fresh _ i =>
    obtain ⟨P,b,h⟩ := i
    exact ⟨P,b,fun M e t d q => .fresh (h M e t d q)⟩

theorem atOneDomain {C : F 0} (p : Provable T C) {D : Type} (M : Model D)
    (e : Extensional M) (t : Models M System) :
    ∃ d, mahlo M d ∧ TrueIn (onDomain M d) C := by
  obtain ⟨P,b,h⟩ := finiteProof p
  obtain ⟨d,r,s⟩ := t (.next (.original Triple.universal.bounded b))
  have u := prior t
  have a := b.mark s
  have f := adequate e u a
  have g : Models M (Theory false) := fun _ q => t (.base q)
  have c := ordinary ((readRule _).mp r)
  have l := obtainParameters g a c (readsWeaken f.1 (fromMatrix Triple.universal.bounded))
  have v := bottom e u a ((relClosed f.1 _).mpr l)
  letI := ((kp_rules _).mp f.2).nonempty
  exact ⟨d,v,sound (fun _ h => h) (h M e t d s)⟩

theorem sameCode (q : PR 2) (p : Provable T (PR.WF q)) :
    Provable System (PR.WF q) := by
  apply completeSystem
  intro D M e t
  obtain ⟨d,h,c⟩ := atOneDomain p M e t
  exact upward ((kp_rules _).mp (ambient (prior t))) e h c

theorem lowerBound : o T ≤ o System := Increment.relation sameCode

theorem bothReadings :
    o KPM < o (Theory false) ∧ o (Theory false) < IIR.ordinal ∧
      IIR.ordinal < o T ∧ o T ≤ o (Theory true) ∧ o T ≤ o System :=
  ⟨interval.1,interval.2,IIR.strictUpper.2,Name.lowerBound,lowerBound⟩

end Stratification.MarkedTheory.Name.Rebind
