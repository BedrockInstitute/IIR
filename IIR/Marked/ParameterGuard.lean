module

public import IIR.Marked.EmptyDomain
public import IIR.Marked.NamedBounds

@[expose] public section

set_option autoImplicit false

/-! Keep only transitivity in the first marked-domain axiom. Allow the
usual inductive-set axiom in the ambient theory. Parameter retention is
a condition on the *returned* object and is independent of Ad.1. -/
namespace MahloDomains.MatrixBounds.Mark
open SetLogic Stratification Stratification.MarkedTheory Stratification.MarkedTheory.Name
open IIR.RecursiveMahlo (admissible mahlo)
variable {D : Type} {M : Model D} {C : F 0} {P : F 1} {d : D}

inductive Fragment (Requests : F 1 → Prop) : AxSet where
  | ext : Fragment Requests Stratification.MarkedTheory.ext
  | ind {n : Nat} (A : F (n+1)) : Fragment Requests (close (found A))
  | global {C : F 0} : Closure C → Fragment Requests C
  | tranAx : Fragment Requests weak1
  | line : Fragment Requests ad₂
  | local {C : F 0} : Closure C → Fragment Requests (ad₃ C)
  | infinite : Fragment Requests MahloDomains.infinity
  | plus {P : F 1} (k : Nat) : Requests P → Fragment Requests (.ex (.and P (chain k 0)))

abbrev Retain := Fragment Rich.Inputs

theorem fragment {J} (t : Models M (Fragment J))
    (f : ∀ {P}, Table false P →
     ∃ Q, J Q ∧ ∀ d, Transitive M d → Sat M (one d) Q → Sat M (one d) P)
    (m : ∀ {P}, J P → ∀ d, Sat M (one d) P → M.ad d) :
    Models M (Rules false) := by
  intro A a
  cases a with
  | ext => exact t .ext
  | ind v => exact t (.ind v)
  | global v => exact t (.global v)
  | tranAx => exact t .tranAx
  | live g => cases g
  | line => exact t .line
  | «local» v => exact t (.local v)
  | infinite => exact MahloDomains.forgetInfinity (t .infinite)
  | plus j v =>
    obtain ⟨Q,u,w⟩ := f v
    obtain ⟨x,b,s⟩ := t (.plus j u)
    exact ⟨x,w _ ((sat_tran ..).mp ((sat_imp ..).mp (t .tranAx x) (m u x b))) b,s⟩

theorem retainBase (t : Models M Retain) : Models M (Rules false) := by
  apply fragment t
  · intro P p
    induction p with
    | basis => exact ⟨_,.basis,fun _ _ h => h⟩
    | step f _ ih =>
      obtain ⟨Q,q,h⟩ := ih
      obtain ⟨R,r,j⟩ := lowerTest f
      refine ⟨_,.step R r q,?_⟩
      intro x tr u
      refine ⟨(readAsk _).mpr ?_,h x tr u.2⟩
      intro ρ m g
      have l := j M x tr
      have b : Move.ForAll R (onDomain M x) (Slice.down m) := by
        intro z
        obtain ⟨y,i,v⟩ := g z.val z.property
        exact ⟨⟨y,i⟩,(l _ z ⟨y,i⟩).mp v⟩
      obtain ⟨w,a,_,s⟩ := (readReflect _).mp ((relClosed tr _).mp u.1) _ b
      refine ⟨w.val,w.property,a,fun z i => ?_⟩
      let z' : InSet M x := ⟨z,tr w.property i⟩
      obtain ⟨y,r,f⟩ := s z' i
      exact ⟨y.val,r,(l (Slice.down m) z' y).mpr f⟩
  · intro P h d
    induction h with
    | basis => exact fun p => p
    | step _ _ _ ih => exact fun p => ih p.2

theorem retainUpper (t : Models M (Theory false)) : Models M Retain := by
  have h := weakening false t
  intro A a
  cases a with
  | ext => exact h .ext
  | ind v => exact h (.ind v)
  | global v => exact h (.global v)
  | tranAx => exact h .tranAx
  | line => exact h .line
  | «local» v => exact h (.local v)
  | infinite =>
    letI := ((kp_rules _).mp (mother h)).nonempty
    exact sound (mother h) MahloDomains.buildsInfinity
  | plus k v => exact (Name.agreement.mp t) (.plus k v)

/-- The zero-parameter request rules out d itself being empty. The
one-parameter request puts an inhabited marked object inside d. -/
def oneMore : F 3 := .or (.mem 2 2) (.nmem 2 2)

def inside (P : F 1) {n : Nat} (A : F (n+2)) : F 1 :=
  .and (rel 0 (wk (close (reflect A)))) P

def session : F 1 := inside (inside (inside (.ad 0) question) oneMore) seed

theorem asInput : Rich.Inputs session :=
  .step seed (.either .mem .nmem) (.step oneMore (.either .mem .nmem)
    (.step question (fromMatrix (MahloDomains.Parameters.matrix_load Triple.universal.bounded)) .basis))

theorem initial (t : Models M (Rules false)) (h : Sat M (one d) session) : admissible M d := by
  obtain ⟨z,p,_,a⟩ := h
  have tr := trans t (d := d) a
  obtain ⟨x,_,_,_⟩ := (readReflect seed).mp ((relClosed tr _).mp z) Fin.elim0
    (fun x => ⟨x,Classical.em (M.mem x.val x.val)⟩)
  obtain ⟨w,g,m,_⟩ := (readReflect oneMore).mp ((relClosed tr _).mp p) (one x)
    (fun y => ⟨y,Classical.em (M.mem x.val x.val)⟩)
  exact admits t a ⟨w.val,w.property,unbounded t g ⟨x.val,m 0⟩⟩

end MahloDomains.MatrixBounds.Mark

/-! Explicit retention replaces the missing global condition on marked
sets even when some marked sets in the model are empty. -/
namespace MahloDomains.MatrixBounds.Mark
open SetLogic Stratification Stratification.MarkedTheory Stratification.MarkedTheory.Name
open IIR.RecursiveMahlo (admissible mahlo)
variable {D : Type} {M : Model D} {C : F 0} {d : D}

theorem paid (r : Models M (Rules false)) (h : Sat M (one d) session) : mahlo M d := by
  have a₀ := initial r (d := d) h
  have ans := (readReflect question).mp ((relClosed a₀.1 _).mp h.2.2.1)
  refine ⟨a₀.1,(MahloDomains.oneRule a₀.2).mp ((Seven.sat_action _).mpr ?_)⟩
  intro p₀ g
  have k := (kp_rules _).mp a₀.2
  obtain ⟨w,c,m₀,z⟩ := ans (one p₀) (MahloDomains.Parameters.giveMore k g)
  have tr : Transitive (onDomain M d) w := fun {_ _} i j => trans r (d := w.val) c i j
  have ne : ∃ x, (onDomain M d).mem x w := by
    exact ⟨p₀,m₀ 0⟩
  obtain ⟨u,m,y⟩ := MahloDomains.Parameters.extract (A := Triple.universal.delta)
    (ρ := one p₀) tr ne z
  obtain ⟨b,i,⟨t,j⟩,s⟩ := u
  have hi : Infinite M b.val := by
    refine ⟨⟨t.val,j⟩,?_⟩
    intro x h
    obtain ⟨y,l,v⟩ := s ⟨x,a₀.1 b.property h⟩ h
    exact ⟨y.val,l,v⟩
  have ok := admits r (d := w.val) c ⟨b.val,i,hi⟩
  have valid : Interior (onDomain M d) w Seven.table := by
    have eq := Seven.absolute_expr a₀.1 (one w) ⟨SetLogic.inside 0 Seven.table,matrix_inside ..⟩
    exact (sat_inside ..).mp (eq.mpr ((sat_inside ..).mpr (ok.interior _)))
  have reply := (MahloDomains.Parameters.inner tr Triple.universal.bounded m).mpr y
  have eq : Slice.down m = one (⟨p₀,m 0⟩ : InSet (onDomain M d) w) :=
    funext fun j => Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [eq] at reply
  exact ⟨w,(Seven.sat_conclusion _).mpr ⟨m 0,valid,reply⟩⟩

theorem retainLower (t : Models M Retain) :
    Models M Stratification.Finite.Theory := by
  have r := retainBase t
  intro C f
  cases f with
  | base h => exact mother r h
  | top k L R =>
    obtain ⟨d,q,h⟩ := t (.plus k asInput)
    have p := paid r (d := d) q
    have a := q.2.2.2
    obtain ⟨x,m,_⟩ := ((initial r (d := d) q).interior []).2.1
    have i := unbounded r (d := d) a ⟨x,m⟩
    obtain ⟨v,s⟩ := liftChain (P := mahlo M) r a i p k h
    exact (Stratification.Finite.read ..).mpr ⟨v,Stratification.Finite.Tower.map
      (fun _ b => b.supports) (fun _ u => u.interior R) s⟩

theorem pureRetain (h : Pure C) :
    Provable Retain C ↔ Provable Finite.Theory C := by
  constructor
  · intro p
    apply (Name.pureAgreement h).mp
    apply complete
    intro D t
    exact sound (retainUpper t) p
  · intro p
    apply complete
    intro D t
    exact sound (retainLower t) p

end MahloDomains.MatrixBounds.Mark

/-! In contrast, arbitrary formulas at the response site cannot
replace parameter retention. Closure schemes keep their original
syntax, with no additional bound for the distinguished name. -/
namespace MahloDomains.MatrixBounds.Mark
open SetLogic SetLogic.Ordinal Stratification Stratification.Hierarchy Stratification.MarkedTheory Stratification.MarkedTheory.Name
open IIR.RecursiveMahlo (admissible)
variable {D : Type} {M : Model D} {C : F 0} {P : F 1} {d : D}

inductive Every : F 1 → Prop where
  | basis : Every (.ad 0)
  | step {n : Nat} {P : F 1} (A : F (n+3)) : Every P → Every (.and (ask A) P)
  | change {n : Nat} {P : F 1} (A : F (n+3)) : Every P → Every (.and (Rebind.rule A) P)

abbrev NoRetain := Fragment Every

theorem everyMark (g : Every P) (u : Sat M (one d) P) : M.ad d := by
  induction g with
  | basis => exact u
  | step _ _ ih | change _ _ ih => exact ih u.2

theorem everyBase (t : Models M NoRetain) : Models M (Rules false) := by
  apply fragment t
  · intro Q p
    have h : Every Q := by
      induction p with
      | basis => exact .basis
      | step _ _ ih => exact .step _ ih
    exact ⟨Q,h,fun _ _ u => u⟩
  · exact fun q _ h => everyMark q h

theorem allRequests (k : KPRules M) (e : Extensional M) (p : Every P) (a : Marked M d) :
    Sat (enlarged M) (one d) P := by
  obtain ⟨x,v⟩ := existsEmpty k
  have i := emptyBelow e v (a.admissibleProof k e)
  induction p with
  | basis => exact Or.inl a
  | step _ _ ih =>
    exact ⟨(readAsk _).mpr (fun _ _ _ => ⟨x,i,Or.inr v,fun y h => (v y h).elim⟩),ih⟩
  | change _ _ ih =>
    exact ⟨(Rebind.readRule _).mpr (fun _ _ _ => ⟨x,i,Or.inr v,fun y h => (v y h).elim⟩),ih⟩

theorem expansionAll (e : Extensional M) (t : Models M MahloDomains.Bare.family) :
    Models (enlarged M) NoRetain := by
  have g := enlargement e t
  intro A s
  cases s with
  | ext => exact g .ext
  | ind u => exact g (.ind u)
  | global p => exact g (.global p)
  | tranAx => exact g .tranAx
  | line => exact g .line
  | «local» p => exact g (.local p)
  | infinite =>
    letI := ((kp_rules _).mp (mother g)).nonempty
    exact sound (mother g) MahloDomains.buildsInfinity
  | plus i p =>
    obtain ⟨h,q⟩ := MahloDomains.Bare.meaning.mp t
    have k := (kp_rules _).mp h
    obtain ⟨w,o⟩ := Origin.exists_omega k e
    obtain ⟨d,u⟩ := q i
    have l : admissible M d := by
      cases i with
      | zero => exact u
      | succ _ => exact u.1
    obtain ⟨a,f,m⟩ := image k e o l
    obtain ⟨b,r,s⟩ := descend k e o u f.stage 0 (Or.inl m)
    exact ⟨b,allRequests k e p r,s⟩

theorem pureEvery (h : Pure C) :
    Provable NoRetain C ↔ Provable MahloDomains.Bare.family C := by
  constructor
  · intro p
    apply complete_extensional ⟨0,.base .extAx⟩ (fun _ x => MahloDomains.Bare.pure x) h
    intro D M e t
    letI := ((kp_rules _).mp (MahloDomains.Bare.meaning.mp t).1).nonempty
    have q := (meaning e Fin.elim0 C).mp (sound (expansionAll e t) p)
    rwa [untouched h] at q
  · intro p
    apply complete
    intro D v
    exact sound (strips (everyBase v)) p

theorem effect :
    o NoRetain = o MahloDomains.Bare.family ∧
    o NoRetain < o IIR.RecursiveMahlo.KPM ∧
    o IIR.RecursiveMahlo.KPM < o Retain ∧
    o Retain = o (Theory false) ∧ o Retain < IIR.ordinal := by
  have h : o NoRetain = o MahloDomains.Bare.family :=
    Slice.by_proofs fun q => pureEvery (PR.pure_wf q)
  have v : o Retain = o (Theory false) :=
    (Slice.by_proofs fun q => pureRetain (PR.pure_wf q)).trans Name.pto.symm
  have j := h.trans bounds.1.symm
  exact ⟨h,j.symm ▸ bounds.2.2.1,v.symm ▸ Name.interval.1,v,v.symm ▸ Name.interval.2⟩

end MahloDomains.MatrixBounds.Mark
