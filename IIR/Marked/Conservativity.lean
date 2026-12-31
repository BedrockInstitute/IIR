module

public import IIR.Marked.Iteration

@[expose] public section

set_option autoImplicit false

/-!
# Interpreting the finite-chain axioms over the original membership relation

Each axiom receives one bottom set for all the reflection instances in it,
and a single marked upper chain of the specified length.
-/
namespace Stratification.MarkedTheory
open SetLogic Hierarchy IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {d w a : D}

def Replies (M : Model D) (A : F (n+2)) (ρ : Fin n → D) (d : D) :=
  ∀ x, M.mem x d → ∃ y, M.mem y d ∧ Sat M (cons y (cons x ρ)) A

theorem readReflect (A : F (n+2)) :
    TrueIn M (close (reflect A)) ↔
      ∀ ρ, Move.ForAll A M ρ → ∃ d, M.ad d ∧ Members M d ρ ∧ Replies M A ρ d := by
  simp only [reflect,sat_close,sat_imp,Sat,sat_parameters,sat_ball,sat_bex,sat_ren,cons_up,
    Move.ForAll,Replies]
  exact Iff.rfl

theorem replies {A : F (n+2)} (f : Matrix A) (t : Transitive M d)
    {ρ : Fin n → D} (m : Members M d ρ) :
    Move.ForAll A (onDomain M d) (Slice.down m) ↔ Replies M A ρ d := by
  have same (y x : {u // M.mem u d}) :
      Sat (onDomain M d) (cons y (cons x (Slice.down m))) A ↔
      Sat M (cons y.val (cons x.val ρ)) A := by
    have e := Seven.absolute_expr t (cons y (cons x (Slice.down m))) ⟨A,f⟩
    rw [Horn.cons_map,Horn.cons_map] at e
    exact e
  constructor
  · intro h x i
    obtain ⟨y,r⟩ := h ⟨x,i⟩
    exact ⟨y.val,y.property,(same y ⟨x,i⟩).mp r⟩
  · intro h x
    obtain ⟨y,i,r⟩ := h x.val x.property
    exact ⟨⟨y,i⟩,(same ⟨y,i⟩ x).mpr r⟩

theorem reflection (k : KPRules M) (e : Extensional M) (s : Full M)
    {A : F (n+2)} (f : Matrix A) : TrueIn (expand M) (close (reflect A)) := by
  apply (readReflect A).mpr
  intro ρ g
  have r : Move.ForAll A M ρ := by
    intro x
    obtain ⟨y,t⟩ := g x
    exact ⟨y,(pureSat e _ f.pure).mp t⟩
  obtain ⟨b,h,l,p⟩ := s A f ρ r
  refine ⟨b,h,l,fun x t => ?_⟩
  obtain ⟨y,m,i⟩ := (replies f (h.admissibleProof k e).1 l).mp p x t
  exact ⟨y,m,(pureSat e _ f.pure).mpr i⟩

theorem instances (k : KPRules M) (e : Extensional M) (h : Marked M a)
    (g : Full (onDomain M a)) {P : F 1} (s : Instances P) :
    Sat (expand M) (one a) P := by
  have t := h.admissibleProof k e
  induction s with
  | basis => exact h
  | step _ f _ ih =>
    exact ⟨(under e t.1).mpr (reflection ((kp_rules _).mp t.2) (ext_domain e t.1) g f),ih⟩

theorem chainRead (i : Fin n) (ρ : Fin n → D) (k : Nat) :
    Sat M ρ (chain k i) ↔ Sat M (one (ρ i)) (chain k 0) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [chain,Sat,cons_succ,cons_zero]
    refine exists_congr fun x => ?_
    exact and_congr_right' (and_congr_right'
      ((ih 0 (cons x ρ)).trans (ih 0 (cons x (one (ρ i)))).symm))

theorem nextChain {k : Nat} {b : D}
    (u : M.mem b a) (g : M.ad a) (p : Sat M (one a) (chain k 0)) :
    Sat M (one b) (chain (k+1) 0) := by
  refine ⟨a,u,g,?_⟩
  exact (chainRead 0 (cons a (one b)) k).mpr p

theorem continueChain (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    {i : Nat} (p : Finite.Tower M (mahlo M) (admissible M) i d)
    (q : Stage M w d a) (j : Nat) (u : Sat (expand M) (one a) (chain j 0)) :
    ∃ b, Marked M b ∧ Full (onDomain M b) ∧ Sat (expand M) (one b) (chain (i+j) 0) := by
  induction i generalizing d a j with
  | zero =>
    have t : mahlo M d := p
    have v : Context M w d a := ⟨k,e,o,⟨t.1,fun _ h => t.2 (.base h)⟩,q⟩
    rw [Nat.zero_add j]
    exact ⟨a,v.marked,v.full t,u⟩
  | succ i ih =>
    obtain ⟨h,x,m,f⟩ := p
    have v : Context M w d a := ⟨k,e,o,h,q⟩
    obtain ⟨b,g,t⟩ := q.children e m
    rw [Nat.succ_add,← Nat.add_succ]
    exact ih f g (j+1) (nextChain t.2.1 v.marked u)

theorem towerFirst {i : Nat} (t : Finite.Tower M (mahlo M) (admissible M) i d) :
    admissible M d := by
  cases i with
  | zero =>
    have h : mahlo M d := t
    exact ⟨h.1,fun _ a => h.2 (.base a)⟩
  | succ _ => exact t.1

theorem plus (e : Extensional M) (t : Models M Finite.Theory) {P : F 1}
    (i : Nat) (p : Instances P) : TrueIn (expand M) (.ex (.and P (chain i 0))) := by
  have k := (kp_rules _).mp (show Models M KP from fun _ b => t (.base b))
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨x,u⟩ := (Finite.read ..).mp (t (.top i fixedPart Seven.table))
  have v := Finite.Tower.map (fun _ s => (domain_iff k e).mp (sufficient s))
    (fun _ s => show admissible M _ from ⟨s.trans,Seven.all_KP k e s⟩) u
  obtain ⟨a,f,g⟩ := image k e o (towerFirst v)
  obtain ⟨b,h,r,l⟩ := continueChain k e o v f.stage 0 g
  exact ⟨b,instances k e h r p,l⟩

theorem expansion (e : Extensional M) (t : Models M Finite.Theory) :
    Models (expand M) Base := by
  have k := (kp_rules _).mp (show Models M KP from fun _ b => t (.base b))
  intro C c
  cases c with
  | ext => exact extensional e
  | ind A => exact foundation k e A
  | global p => exact closure k e p
  | first => exact first k e
  | line => exact line k e
  | «local» p => exact localClosure k e p
  | natural => exact natural k e
  | plus i p => exact plus e t i p

theorem eliminate {C : F 0} (p : Provable Base C) : Provable Finite.Theory (translate C) := by
  apply complete_extensional (.base .extAx) (fun _ a => Finite.pure a) (clean C)
  intro D M e t
  letI := ((kp_rules _).mp (show Models M KP from fun _ b => t (.base b))).nonempty
  exact (read e _ _).mp (sound (expansion e t) p)

theorem pureEliminate {C : F 0} (c : Pure C) (p : Provable Base C) :
    Provable Finite.Theory C := noChange c ▸ eliminate p

end Stratification.MarkedTheory

/-!
# The equality convention for the marked language

The marked extension axiom gives invariance of Ad on sets with the same
members. Thus the usual extensional quotient preserves all formulas, including
negative Ad under arbitrarily many binders.
-/
namespace Stratification.MarkedTheory
open SetLogic
variable {D : Type} {M : Model D} {n : Nat}

def Congruent (M : Model D) := ∀ x y, Same M x y → M.ad x → M.ad y

theorem equality (a : TrueIn M ext) : BaseExt M ∧ Congruent M := by
  have f (x y z : D) (r : Same M x y) :
      (M.mem x z → M.mem y z) ∧ (M.ad x → M.ad y) := by
    have u := a x y z
    rw [sat_imp,sat_eqv,Sat,sat_imp,sat_imp] at u
    exact u r
  exact ⟨fun x y z s => (f x y z s).1,fun x y s => (f x y x s).2⟩

def quotient (M : Model D) : Model (Collapse.Domain M) where
  mem := (Collapse.model M).mem
  ad x := M.ad (Collapse.rep M x)

theorem quotientSat (e : BaseExt M) (c : Congruent M)
    (A : F n) (ρ : Fin n → D) :
    Sat (quotient M) (Collapse.proj M ∘ ρ) A ↔ Sat M ρ A := by
  have h (x : D) : (quotient M).ad (Collapse.proj M x) ↔ M.ad x :=
    ⟨c _ _ (Collapse.same_rep M x),c _ _ (fun z => (Collapse.same_rep M x z).symm)⟩
  have coord {k : Nat} (σ : Fin k → D) (x : D) :
      cons (Collapse.proj M x) (Collapse.proj M ∘ σ) = Collapse.proj M ∘ cons x σ := by
    funext i
    cases i using Fin.cases <;> rfl
  induction A with
  | mem i j => exact Collapse.faithful M e _ _
  | nmem i j => exact not_congr (Collapse.faithful M e _ _)
  | ad i => exact h _
  | nad i => exact not_congr (h _)
  | and _ _ p q => exact and_congr (p ρ) (q ρ)
  | or _ _ p q => exact or_congr (p ρ) (q ρ)
  | all A ih =>
    rw [Sat,Sat]
    constructor
    · intro g x
      exact (ih (cons x ρ)).mp (by rw [← coord]; exact g _)
    · intro g u
      obtain ⟨x,rfl⟩ := Collapse.proj_surj M u
      rw [coord]
      exact (ih _).mpr (g x)
  | ex A ih =>
    rw [Sat,Sat]
    constructor
    · rintro ⟨u,r⟩
      obtain ⟨x,rfl⟩ := Collapse.proj_surj M u
      rw [coord] at r
      exact ⟨x,(ih _).mp r⟩
    · rintro ⟨x,r⟩
      exact ⟨_,by rw [coord]; exact (ih _).mpr r⟩

theorem quotientTruth (e : BaseExt M) (c : Congruent M) (C : F 0) :
    TrueIn (quotient M) C ↔ TrueIn M C := by
  have a := quotientSat e c C Fin.elim0
  have z : Collapse.proj M ∘ (Fin.elim0 : Fin 0 → D) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [z] at a
  exact a

theorem completeBase {C : F 0}
    (h : ∀ {D : Type} (M : Model D), Extensional M → Models M Base → TrueIn M C) :
    Provable Base C := by
  apply complete
  intro M t
  obtain ⟨e,c⟩ := equality (t .ext)
  exact (quotientTruth e c _).mp
    (h _ (show Extensional (quotient M) from Collapse.ext M e)
      fun _ a => (quotientTruth e c _).mpr (t a))

end Stratification.MarkedTheory

/-!
# Each marked set satisfies KP

The proof uses Ad.1 and the local closure axioms. Pure induction is inherited
from ambient foundation. It does not require Ad.2 or a global limit axiom.
-/
namespace Stratification.MarkedTheory
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {d : D}

theorem fromMatrix {A : F n} (a : Matrix A) : Bounded A := by
  induction a with
  | pos => exact .mem
  | negated => exact .nmem
  | both _ _ p q => exact .both p q
  | either _ _ p q => exact .either p q
  | every _ p => exact .every p
  | some _ p => exact .some p

theorem transitive (t : Models M Base) (a : M.ad d) :
    Transitive M d ∧ ∃ x, M.mem x d ∧ Infinite M x := by
  have h := t .first d
  rw [sat_imp,Sat,Sat,sat_tran,sat_bex] at h
  have ⟨r,x,v,w⟩ := h a
  exact ⟨r,x,v,(sat_infinite ..).mp w⟩

theorem ambient (t : Models M Base) : Models M KP := by
  intro C h
  cases h with
  | extAx => exact (true_ext M).mpr (equality (t .ext)).1
  | ind A _ => exact t (.ind A)
  | pairAx => exact t (.global .pair)
  | union => exact t (.global .union)
  | inf =>
    obtain ⟨x,a,_⟩ := t (.plus 0 .basis)
    obtain ⟨y,_,h⟩ := (transitive t (d := x) a).2
    exact (true_inf M).mpr ⟨y,h⟩
  | sep A p => exact t (.global (.sep A (fromMatrix p)))
  | col A p => exact t (.global (.col A (fromMatrix p)))

theorem below (t : Models M Base) (a : M.ad d) {C : F 0} (h : Closure C) :
    TrueIn (onDomain M d) C := by
  have q := t (.local h) d
  rw [sat_imp] at q
  exact (relClosed (transitive t a).1 C).mp (q a)

theorem adequate (e : Extensional M) (t : Models M Base) (a : M.ad d) :
    admissible M d := by
  obtain ⟨r,x,m,⟨y,i⟩,s⟩ := transitive t a
  refine ⟨r,?_⟩
  intro C h
  cases h with
  | extAx => exact (true_ext _).mpr fun u v _ h => ext_domain e r u v h ▸ id
  | ind A f =>
    exact (true_ind _ _).mpr (Seven.inherit_induction ((kp_rules _).mp (ambient t)) r f)
  | pairAx => exact below t a .pair
  | union => exact below t a .union
  | inf =>
    refine (true_inf _).mpr ⟨⟨x,m⟩,⟨⟨y,r m i⟩,i⟩,fun z h => ?_⟩
    obtain ⟨v,p,q⟩ := s z.val h
    exact ⟨⟨v,r m p⟩,p,q⟩
  | sep A p => exact below t a (.sep A (fromMatrix p))
  | col A p => exact below t a (.col A (fromMatrix p))

end Stratification.MarkedTheory

/-!
# Recovering every pure tower from a single marked reflection instance

The universal matrix is used inside the bottom set, with its reflected
parameter in the smaller marked domain. Ad.3 applies at the original ambient
level. The smaller domain's finite table is read downward by bounded absoluteness.
-/
namespace Stratification.MarkedTheory
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {d : D}

theorem interiorBelow (e : Extensional M) (t : Models M Base)
    (h : Transitive M d) {x : {a // M.mem a d}} (a : (onDomain M d).ad x) (L : Fragment) :
    Interior (onDomain M d) x L := by
  have q := Seven.absolute_expr h (one x) ⟨inside 0 L,matrix_inside ..⟩
  change Sat (onDomain M d) (one x) (inside 0 L) ↔
    Sat M (Subtype.val ∘ one x) (inside 0 L) at q
  rw [sat_inside,sat_inside] at q
  exact q.mpr ((adequate e t (d := x.val) a).interior L)

theorem bottom (e : Extensional M) (t : Models M Base) (u : M.ad d)
    (g : Sat M (one d) (rel 0 (wk (close (reflect Triple.universal.delta))))) :
    mahlo M d := by
  have a := adequate e t u
  have r := (readReflect _).mp ((relClosed a.1 _).mp g)
  apply (domain_iff ((kp_rules _).mp (ambient t)) e).mp
  refine ⟨a.interior _,(true_domain ..).mp ((Seven.sat_action _).mpr ?_)⟩
  intro p h
  obtain ⟨x,b,m,z⟩ := r (one p) h
  have i := interiorBelow e t a.1 b Triple.universal.table
  have o := (replies Triple.universal.bounded i.trans m).mpr z
  refine ⟨x,(Seven.sat_conclusion _).mpr ⟨m 0,i,?_⟩⟩
  have eq : Slice.down m = one (⟨p,m 0⟩ : {y // (onDomain M d).mem y x}) :=
    funext fun j => Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [eq] at o
  exact o

theorem above (e : Extensional M) (t : Models M Base) (i j : Nat)
    (v : Finite.Tower M (mahlo M) (admissible M) i d)
    (u : Sat M (one d) (chain j 0)) :
    ∃ x, Finite.Tower M (mahlo M) (admissible M) (i+j) x := by
  induction j generalizing d i with
  | zero => exact ⟨d,v⟩
  | succ j ih =>
    obtain ⟨a,m,u,q⟩ := u
    have z : Sat M (one a) (chain j 0) := (chainRead 0 (cons a (one d)) j).mp q
    rw [Nat.add_succ i j,← Nat.succ_add i j]
    exact ih (d := a) (i+1) ⟨adequate e t u,d,m,v⟩ z

theorem levels (e : Extensional M) (t : Models M Base) (i : Nat) :
    ∃ x, Finite.Tower M (mahlo M) (admissible M) i x := by
  obtain ⟨x,⟨r,a⟩,q⟩ := t (.plus i (.step _ Triple.universal.bounded .basis))
  simpa only [Nat.zero_add] using (above e t (d := x) 0 i (bottom e t a r) q)

theorem forget (e : Extensional M) (t : Models M Base) : Models M Finite.Theory := by
  intro C c
  cases c with
  | base p => exact ambient t p
  | top i L P =>
    obtain ⟨x,q⟩ := levels e t i
    exact (Finite.read ..).mpr ⟨x,Finite.Tower.map (fun _ u => mahlo.supports u)
      (fun _ u => u.interior _) q⟩

theorem restore {Γ : Seq n} (p : Deriv Finite.Theory Γ) : Deriv Base Γ :=
  p.replace fun _ c => completeBase fun _ e t => forget e t c

theorem pureAgreement {C : F 0} (c : Pure C) :
    Provable Base C ↔ Provable Finite.Theory C :=
  ⟨pureEliminate c,restore⟩

end Stratification.MarkedTheory

/-!
# A uniform formula substitution on open sequents

The replacement of Ad is fixed once as a formula in one free variable.
Derivation transport is structural after the axiom cases. The individual
translated axioms are obtained by first-order completeness.
-/
namespace Stratification.MarkedTheory
open SetLogic
variable {n m : Nat} {D : Type} {M : Model D}

def send : {n : Nat} → F n → F n
  | _, .mem i j => .mem i j
  | _, .nmem i j => .nmem i j
  | _, .ad i => ren (fun _ : Fin 1 => i) (atom 0)
  | _, .nad i => neg (ren (fun _ : Fin 1 => i) (atom 0))
  | _, .and A B => .and (send A) (send B)
  | _, .or A B => .or (send A) (send B)
  | _, .all A => .all (send A)
  | _, .ex A => .ex (send A)

theorem sendPure (A : F n) : Pure (send A) := by
  induction A with
  | mem => exact .pos
  | nmem => exact .negative
  | ad i => exact ((matrix 0).rename _).pure
  | nad i => exact ((matrix 0).rename _).pure.dual
  | and _ _ a b => exact .both a b
  | or _ _ a b => exact .join a b
  | all _ p => exact .each p
  | ex _ p => exact .some p

theorem sendRead (e : Extensional M) (A : F n) (ρ : Fin n → D) :
    Sat (expand M) ρ A ↔ Sat M ρ (send A) := by
  induction A with
  | mem | nmem => rfl
  | ad i =>
    rw [send,sat_ren]
    exact read e (ρ ∘ fun _ : Fin 1 => i) (.ad 0)
  | nad i =>
    rw [send,sat_neg,sat_ren]
    exact not_congr (read e (ρ ∘ fun _ : Fin 1 => i) (.ad 0))
  | and _ _ a b => exact and_congr (a ρ) (b ρ)
  | or _ _ a b => exact or_congr (a ρ) (b ρ)
  | all _ p => exact forall_congr' fun x => p (cons x ρ)
  | ex _ p => exact exists_congr fun x => p (cons x ρ)

theorem sendAxiom {C : F 0} (a : Base C) : Provable Finite.Theory (send C) :=
  complete_extensional (.base .extAx) (fun _ p => Finite.pure p) (sendPure _)
    fun _ e t => (sendRead e _ _).mp (expansion e t a)

theorem sendNeg (A : F n) : send (neg A) = neg (send A) := by
  induction A <;> simp only [neg,send,neg_neg, *]

theorem sendRen (f : Ren n m) (A : F n) : send (ren f A) = ren f (send A) := by
  induction A generalizing m <;> simp only [ren,send,ren_neg,ren_comp, *] <;> rfl

theorem sendLift (Γ : Seq n) :
    (lift Γ).map send = lift (Γ.map send) := by
  simp only [lift,List.map_map]
  exact congrArg (fun f => Γ.map f) (funext fun x => sendRen Fin.succ x)

theorem transport {Γ : Seq n} (p : Deriv Base Γ) : Deriv Finite.Theory (Γ.map send) := by
  induction p with
  | init A => simpa only [List.map_cons,List.map_nil,sendNeg] using
      (Deriv.init (Ax := Finite.Theory) (send A))
  | @ax n C a =>
    have d : Deriv Finite.Theory [send C] := sendAxiom a
    simpa only [List.map_cons,List.map_nil,embed,sendRen] using
      d.rename (Fin.elim0 : Ren 0 n)
  | sub i _ ih => exact .sub (List.map_subset _ i) ih
  | cut A _ _ ih jh =>
    rw [List.map_cons,sendNeg] at jh
    exact .cut (send A) ih jh
  | and _ _ ih jh => exact .and ih jh
  | or _ ih => exact .or ih
  | all _ ih =>
    rw [List.map_cons,sendLift] at ih
    exact .all ih
  | ex A i _ ih =>
    rw [List.map_cons,inst,sendRen] at ih
    exact .ex (send A) i ih
  | fresh _ ih =>
    rw [sendLift] at ih
    exact .fresh ih

theorem unchanged {A : F n} (p : Pure A) : send A = A := by
  induction p <;> simp only [send, *]

theorem sequents {Γ : Seq n} (p : ∀ a ∈ Γ, Pure a) :
    Deriv Base Γ ↔ Deriv Finite.Theory Γ := by
  have e : Γ.map send = Γ := by
    simpa only [List.map_id] using
      (List.map_congr_left (l := Γ) (f := send) (g := id) fun x h => unchanged (p x h))
  exact ⟨fun d => e ▸ transport d,restore⟩

end Stratification.MarkedTheory
