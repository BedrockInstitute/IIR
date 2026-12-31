module

public import IIR.Calibration.NoMahloMember
public import IIR.Marked.Names

@[expose] public section

set_option autoImplicit false

/-! Vary only the strength of the first marked-domain axiom. The ambient
theory keeps bounded collection and infinity throughout this test. -/
namespace MahloDomains.MatrixBounds.Mark
open SetLogic Stratification.MarkedTheory Stratification.MarkedTheory.Name
open IIR.RecursiveMahlo (admissible mahlo)
variable {D : Type} {M : Model D} {d w : D} {n : Nat} {b : Bool}

def weak1 : F 0 := .all (imp (.ad 0) (tran 0))
def hasMember : F 0 := .all (imp (.ad 0) (bex 0 (subeq 0 0)))

inductive Rules (b : Bool) : AxSet where
  | ext : Rules b Stratification.MarkedTheory.ext
  | ind {n : Nat} (A : F (n+1)) : Rules b (close (found A))
  | global {C : F 0} : Closure C → Rules b C
  | tranAx : Rules b weak1
  | live : b = true → Rules b hasMember
  | line : Rules b ad₂
  | local {C : F 0} : Closure C → Rules b (ad₃ C)
  | infinite : Rules b infAx
  | plus {P : F 1} (k : Nat) : Table false P → Rules b (.ex (.and P (chain k 0)))

theorem mother (r : Models M (Rules b)) : Models M KP := by
  intro C h
  cases h with
  | extAx => exact (true_ext M).mpr (equality (r .ext)).1
  | ind A _ => exact r (.ind A)
  | pairAx => exact r (.global .pair)
  | union => exact r (.global .union)
  | inf => exact r .infinite
  | sep A p => exact r (.global (.sep A (fromMatrix p)))
  | col A p => exact r (.global (.col A (fromMatrix p)))

theorem trans (r : Models M (Rules b)) (a : M.ad d) : Transitive M d :=
  (sat_tran ..).mp ((sat_imp ..).mp (r .tranAx d) a)

theorem child (r : Models M (Rules true)) (a : M.ad d) : ∃ x, M.mem x d := by
  obtain ⟨x,i,_⟩ := (sat_bex ..).mp ((sat_imp ..).mp (r (.live rfl) d) a)
  exact ⟨x,i⟩

theorem below (r : Models M (Rules b)) (a : M.ad d)
    {C : F 0} (p : Closure C) : TrueIn (onDomain M d) C :=
  (relClosed (trans r a) C).mp ((sat_imp ..).mp (r (.local p) d) a)

/-- A marked nonempty object is infinite in the weak sense as a set.
This assertion by itself does not put an infinite member inside it. -/
theorem unbounded (r : Models M (Rules b)) (a : M.ad d) (h : ∃ x, M.mem x d) :
    Infinite M d := by
  refine ⟨h,?_⟩
  intro x i
  obtain ⟨p,u,_⟩ := (true_pair ..).mp (below r a .pair) ⟨x,i⟩ ⟨x,i⟩
  exact ⟨p.val,p.property,u⟩

theorem admits (r : Models M (Rules b)) (a : M.ad d)
    (h : ∃ w, M.mem w d ∧ Infinite M w) : admissible M d := by
  have op : MahloDomains.Parameters.Operations (onDomain M d) :=
    ⟨below r a .pair,below r a .union,fun A v => below r a (.sep A (fromMatrix v)),
      fun A v => below r a (.col A (fromMatrix v))⟩
  exact (MahloDomains.admits (mother r)).mp ⟨trans r a,h,fun c m =>
    (true_domain ..).mp (MahloDomains.Parameters.entries op c m)⟩

/-- Convert an upward chain syntactically marked at each new step to a
tower viewed from the top, preserving every edge and the given base. -/
theorem liftChain {P : D → Prop} (r : Models M (Rules b))
    (a : M.ad d) (g : Infinite M d) (x : P d) (j : Nat) (q : Sat M (one d) (chain j 0)) :
    ∃ y, Stratification.Finite.Tower M P (admissible M) j y := by
  have h (i j : Nat) {d : D} (a : M.ad d) (g : Infinite M d)
      (v : Stratification.Finite.Tower M P (admissible M) i d) (q : Sat M (one d) (chain j 0)) :
      ∃ y, Stratification.Finite.Tower M P (admissible M) (i+j) y := by
    induction j generalizing i d with
    | zero => exact ⟨d,v⟩
    | succ j ih =>
      obtain ⟨w,m,t,k⟩ := q
      have f := admits r (d := w) t ⟨d,m,g⟩
      rw [show i + j.succ = i+1+j by omega]
      exact ih (i+1) t (unbounded r t ⟨d,m⟩) ⟨f,d,m,v⟩ ((chainRead ..).mp k)
  simpa only [Nat.zero_add] using h 0 j a g x q

theorem strips (r : Models M (Rules b)) : Models M MahloDomains.Bare.family := by
  refine MahloDomains.Bare.meaning.mpr ⟨mother r,?_⟩
  intro n
  obtain ⟨x,_,y,m,a,z,h,c,q⟩ := r (.plus (n+2) .basis)
  have yInf := unbounded r (d := y) a ⟨x,m⟩
  have zInf := unbounded r (d := z) c ⟨y,h⟩
  have j := admits r (d := z) c ⟨y,h,yInf⟩
  obtain ⟨v,s⟩ := liftChain (P := admissible M) r c zInf j n ((chainRead ..).mp q)
  have same {v} (n : Nat) : Stratification.Finite.Tower M (admissible M) (admissible M) n v →
      IIR.RecursiveMahlo.chain M (admissible M) n v := by
    induction n generalizing v with
    | zero => exact id
    | succ n ih =>
      rintro ⟨t,x,i,u⟩
      exact ⟨t,x,i,ih u⟩
  exact ⟨v,same n s⟩

end MahloDomains.MatrixBounds.Mark

/-! Two requests on the same d suffice when marked objects are required
to be inhabited. Use the first one before presuming d has any infinity. -/
namespace MahloDomains.MatrixBounds.Mark
open SetLogic Stratification.MarkedTheory Stratification.MarkedTheory.Name
open IIR.RecursiveMahlo (admissible mahlo)
variable {D : Type} {M : Model D} {d : D}

def seed : F 2 := .or (.mem 0 0) (.nmem 0 0)
def question : F 3 := MahloDomains.Parameters.load Triple.universal.delta
def requests : F 1 :=
  .and (Name.ask (weaken seed)) (.and (Name.ask (packet (weaken question))) (.ad 0))

theorem permitted : Table false requests :=
  .step (.ordinary seed (.either .mem .nmem))
    (.step (.withData question (fromMatrix (MahloDomains.Parameters.matrix_load Triple.universal.bounded))) .basis)

theorem infiniteMember (r : Models M (Rules true)) (h : Call M d (weaken seed)) :
    ∃ w, M.mem w d ∧ Infinite M w := by
  obtain ⟨w,m,a,_⟩ := h Fin.elim0 (fun i => Fin.elim0 i)
    (fun x i => ⟨x,i,Classical.em (M.mem x x)⟩)
  exact ⟨w,m,unbounded r a (child r a)⟩

theorem bottom (r : Models M (Rules true))
    (h : Sat M (one d) requests) : mahlo M d := by
  obtain ⟨p,q,a⟩ := h
  have a₀ := admits r (d := d) a (infiniteMember r ((readAsk _).mp p))
  have hq : Bounded question := fromMatrix (MahloDomains.Parameters.matrix_load Triple.universal.bounded)
  have ans := packed (fun w b => ⟨trans r b,child r b⟩)
    ((true_pair _).mp (below r (d := d) a .pair))
    ((true_union _).mp (below r (d := d) a .union)) a
    ((readAsk _).mp q) (readsWeaken a₀.1 hq)
  refine ⟨a₀.1,(MahloDomains.oneRule a₀.2).mp ((Seven.sat_action _).mpr ?_)⟩
  intro p₀ g
  have k := (kp_rules _).mp a₀.2
  obtain ⟨w,c,_,z⟩ := ans (one p₀) (MahloDomains.Parameters.giveMore k g)
  have tr : Transitive (onDomain M d) w := fun {_ _} i j => trans r (d := w.val) c i j
  have ne : ∃ x, (onDomain M d).mem x w := by
    obtain ⟨x,i⟩ := child r (d := w.val) c
    exact ⟨⟨x,a₀.1 w.property i⟩,i⟩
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
    have eq := Seven.absolute_expr a₀.1 (one w) ⟨inside 0 Seven.table,matrix_inside ..⟩
    exact (sat_inside ..).mp (eq.mpr ((sat_inside ..).mpr (ok.interior _)))
  have reply := (MahloDomains.Parameters.inner tr Triple.universal.bounded m).mpr y
  have eq : Slice.down m = one (⟨p₀,m 0⟩ : InSet (onDomain M d) w) :=
    funext fun j => Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [eq] at reply
  exact ⟨w,(Seven.sat_conclusion _).mpr ⟨m 0,valid,reply⟩⟩

theorem recovery (r : Models M (Rules true)) :
    Models M Stratification.Finite.Theory := by
  intro C f
  cases f with
  | base h => exact mother r h
  | top k L R =>
    obtain ⟨d,q,h⟩ := r (.plus k permitted)
    have p := bottom r (d := d) q
    have i := unbounded r (d := d) q.2.2 (child r q.2.2)
    obtain ⟨v,s⟩ := liftChain (P := mahlo M) r q.2.2 i p k h
    exact (Stratification.Finite.read ..).mpr ⟨v,Stratification.Finite.Tower.map
      (fun _ b => b.supports) (fun _ u => u.interior R) s⟩

end MahloDomains.MatrixBounds.Mark

/-! Extend the comparable family by a genuine empty set. All occurrences
of the new predicate, with either sign and under any binder, are interpreted. -/
namespace MahloDomains.MatrixBounds.Mark
open SetLogic Stratification Stratification.MarkedTheory Stratification.Hierarchy
variable {D : Type} {M : Model D} {d : D} {n : Nat}

def vac (M : Model D) (d : D) := ∀ x, ¬ M.mem x d
def enlarged (M : Model D) : Model D := { M with ad := fun d => Marked M d ∨ vac M d }

def vacant (i : Fin n) : F n := ball i (.nmem 0 i.succ)

theorem voidAt (ρ : Fin n → D) (i : Fin n) :
    Sat M ρ (vacant i) ↔ vac M (ρ i) := by
  rw [vacant,sat_ball]
  exact ⟨fun h x p => h x p p,fun h x _ => h x⟩

def substitute : {n : Nat} → F n → F n
  | _, .mem x y => .mem x y
  | _, .nmem x y => .nmem x y
  | _, .ad x => .or (atom x) (vacant x)
  | _, .nad x => neg (.or (atom x) (vacant x))
  | _, .and A B => .and (substitute A) (substitute B)
  | _, .or A B => .or (substitute A) (substitute B)
  | _, .all A => .all (substitute A)
  | _, .ex A => .ex (substitute A)

theorem asMatrix (x : Fin n) : Matrix (.or (atom x) (vacant x)) :=
  .either (Stratification.MarkedTheory.matrix x) (.every .negated)

theorem plain (A : F n) : Pure (substitute A) := by
  induction A with
  | mem => exact .pos
  | nmem => exact .negative
  | ad x => exact (asMatrix x).pure
  | nad x => exact (asMatrix x).pure.dual
  | and _ _ p q => exact .both p q
  | or _ _ p q => exact .join p q
  | all _ a => exact .each a
  | ex _ a => exact .some a

theorem untouched {A : F n} (p : Pure A) : substitute A = A := by
  induction p <;> simp only [substitute, *]

theorem staysBounded {A : F n} (a : Bounded A) : Matrix (substitute A) := by
  induction a with
  | mem => exact .pos
  | nmem => exact .negated
  | ad => exact asMatrix _
  | nad => exact (asMatrix _).dual
  | both _ _ p q => exact .both p q
  | either _ _ p q => exact .either p q
  | every _ p => exact .every p
  | some _ p => exact .some p

theorem meaning (e : Extensional M) (ρ : Fin n → D) (A : F n) :
    Sat (enlarged M) ρ A ↔ Sat M ρ (substitute A) := by
  induction A with
  | mem | nmem => rfl
  | ad i =>
    have z : Marked M (ρ i) ↔ Sat M ρ (atom i) := read e ρ (.ad i)
    exact or_congr z (voidAt ρ i).symm
  | nad i =>
    have z : Marked M (ρ i) ↔ Sat M ρ (atom i) := read e ρ (.ad i)
    rw [substitute,sat_neg]
    exact not_congr (or_congr z (voidAt ρ i).symm)
  | and _ _ p q => exact and_congr (p ρ) (q ρ)
  | or _ _ p q => exact or_congr (p ρ) (q ρ)
  | all _ p => exact forall_congr' fun x => p (cons x ρ)
  | ex _ p => exact exists_congr fun x => p (cons x ρ)

theorem inherited (e : Extensional M) (k : KPRules M)
    {C : F 0} (p : Closure C) : TrueIn (enlarged M) C := by
  cases p with
  | pair => exact (true_pair ..).mpr k.pair
  | union => exact (true_union ..).mpr k.union
  | sep A h =>
    apply (true_sep ..).mpr
    intro ρ
    simp only [meaning e]
    exact k.sep _ (staysBounded h) ρ
  | col A h =>
    apply (true_col ..).mpr
    intro ρ
    simp only [meaning e]
    exact k.col _ (staysBounded h) ρ

theorem restrict (e : Extensional M) (t : Transitive M d) :
    onDomain (enlarged M) d = enlarged (onDomain M d) := by
  have v (x : {a // M.mem a d}) : vac M x.val ↔ vac (onDomain M d) x :=
    ⟨fun p y => p y.val,fun p y l => p ⟨y,t x.property l⟩ l⟩
  have f : (onDomain (enlarged M) d).ad = (enlarged (onDomain M d)).ad :=
    funext fun x => propext (or_congr (marked_iff e t x).symm (v x))
  exact congrArg (Model.mk (onDomain M d).mem) f

theorem lower (e : Extensional M) (k : KPRules M) {C : F 0} (p : Closure C) :
    TrueIn (enlarged M) (ad₃ C) := by
  intro x
  rw [sat_imp]
  intro a
  rcases (show Marked M x ∨ vac M x from a) with h|v
  · have f := h.admissibleProof k e
    apply (relClosed (M := enlarged M) (d := x) f.1 _).mpr
    rw [restrict e f.1]
    exact inherited (ext_domain e f.1) ((kp_rules _).mp f.2) p
  · have t : Transitive (enlarged M) x := fun {_ _} i _ => (v _ i).elim
    apply (relClosed t _).mpr
    cases p with
    | pair => exact (true_pair ..).mpr fun y => (v y.val y.property).elim
    | union => exact (true_union ..).mpr fun y => (v y.val y.property).elim
    | sep A _ => exact (true_sep ..).mpr fun _ y => (v y.val y.property).elim
    | col A _ => exact (true_col ..).mpr fun _ y => (v y.val y.property).elim

end MahloDomains.MatrixBounds.Mark

/-! The new predicate includes an empty set, which can be returned for
every request at a nonempty stage, independently of all its parameters. -/
namespace MahloDomains.MatrixBounds.Mark
open SetLogic Stratification Stratification.MarkedTheory Stratification.Hierarchy
open IIR.RecursiveMahlo (admissible)
variable {D : Type} {M : Model D} {d w a : D}

theorem existsEmpty (k : KPRules M) : ∃ x, vac M x := by
  obtain ⟨z,_⟩ := k.inf
  obtain ⟨x,p⟩ := k.sep (.and (.mem 0 0) (.nmem 0 0) : F 1) (.both .pos .negated) Fin.elim0 z
  exact ⟨x,fun y i => let h := ((p y).mp i).2; h.2 h.1⟩

theorem emptyBelow (e : Extensional M) {x : D} (u : vac M x) (q : admissible M w) :
    M.mem x w := by
  obtain ⟨z,h⟩ := existsEmpty ((kp_rules _).mp q.2)
  have a : x = z.val := e x z.val fun y =>
    ⟨fun p => (u y p).elim,fun p => (h ⟨y,q.1 z.property p⟩ p).elim⟩
  rw [a]
  exact z.property

theorem enlargedLine (k : KPRules M) (e : Extensional M) :
    TrueIn (enlarged M) ad₂ := by
  intro x y
  rw [sat_imp,Sat,Sat,Sat,Sat,Sat,Sat,sat_eqv]
  rintro ⟨p,q⟩
  rcases (show Marked M x ∨ vac M x from p) with h|v <;>
    rcases (show Marked M y ∨ vac M y from q) with g|u
  · rcases Marked.comparable k e h g with r|r|r
    · exact .inl r
    · subst y
      exact .inr (.inl fun _ => Iff.rfl)
    · exact .inr (.inr r)
  · exact .inr (.inr (emptyBelow e u (h.admissibleProof k e)))
  · exact .inl (emptyBelow e v (g.admissibleProof k e))
  · exact .inr (.inl fun z => ⟨fun t => (v z t).elim,fun t => (u z t).elim⟩)

theorem requestsVoid (k : KPRules M) (e : Extensional M)
    {P : F 1} (p : Name.Table false P) (a : Marked M d) :
    Sat (enlarged M) (one d) P := by
  obtain ⟨x,v⟩ := existsEmpty k
  have i := emptyBelow e v (a.admissibleProof k e)
  induction p with
  | basis => exact Or.inl a
  | step _ _ ih =>
    exact ⟨(Name.readAsk _).mpr (fun _ _ _ => ⟨x,i,Or.inr v,fun y h => (v y h).elim⟩),ih⟩

theorem descend (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    {i : Nat} (p : IIR.RecursiveMahlo.chain M (admissible M) i d)
    (q : Stage M w d a) (j : Nat) (u : Sat (enlarged M) (one a) (chain j 0)) :
    ∃ b, Marked M b ∧ Sat (enlarged M) (one b) (chain (i+j) 0) := by
  induction i generalizing d a j with
  | zero =>
    have v : Context M w d a := ⟨k,e,o,p,q⟩
    rw [Nat.zero_add j]
    exact ⟨a,v.marked,u⟩
  | succ i ih =>
    obtain ⟨h,x,m,f⟩ := p
    have v : Context M w d a := ⟨k,e,o,h,q⟩
    obtain ⟨b,g,t⟩ := q.children e m
    rw [Nat.succ_add,← Nat.add_succ]
    exact ih f g (j+1) (nextChain (M:=enlarged M) t.2.1 (Or.inl v.marked) u)

theorem enlargedPlus (e : Extensional M) (t : Models M MahloDomains.Bare.family) {P : F 1}
    (i : Nat) (p : Name.Table false P) : TrueIn (enlarged M) (.ex (.and P (chain i 0))) := by
  obtain ⟨h,q⟩ := MahloDomains.Bare.meaning.mp t
  have k := (kp_rules _).mp h
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨d,u⟩ := q i
  have l : admissible M d := by
    cases i with
    | zero => exact u
    | succ _ => exact u.1
  obtain ⟨a,f,g⟩ := image k e o l
  obtain ⟨b,r,s⟩ := descend k e o u f.stage 0 (Or.inl g)
  exact ⟨b,requestsVoid k e p r,s⟩

theorem enlargement (e : Extensional M) (t : Models M MahloDomains.Bare.family) :
    Models (enlarged M) (Rules false) := by
  have k := (kp_rules _).mp (MahloDomains.Bare.meaning.mp t).1
  intro C c
  cases c with
  | ext =>
    intro x y z
    rw [sat_imp,sat_eqv]
    intro h
    obtain rfl := e x y h
    rw [Sat,sat_imp,sat_imp]
    exact ⟨id,id⟩
  | ind A =>
    apply (true_ind ..).mpr
    intro ρ
    simp only [meaning e]
    exact k.induction _ (plain A) ρ
  | global p => exact inherited e k p
  | tranAx =>
    intro d
    rw [sat_imp,sat_tran]
    intro a
    rcases (show Marked M d ∨ vac M d from a) with u|v
    · exact (u.admissibleProof k e).1
    · exact fun {_ _} i _ => (v _ i).elim
  | live h => cases h
  | line => exact enlargedLine k e
  | «local» p => exact lower e k p
  | infinite => exact (true_inf ..).mpr k.inf
  | plus i p => exact enlargedPlus e t i p

end MahloDomains.MatrixBounds.Mark

/-! With all other rules held fixed, admitting the empty set as a marked
object can remove the entire Mahlo requirement for pure consequences. -/
namespace MahloDomains.MatrixBounds.Mark
open SetLogic SetLogic.Ordinal Stratification Stratification.MarkedTheory Stratification.MarkedTheory.Name
variable {D : Type} {M : Model D} {C : F 0}

theorem pureDegenerate (h : Pure C) :
    Provable (Rules false) C ↔ Provable MahloDomains.Bare.family C := by
  constructor
  · intro p
    apply complete_extensional ⟨0,.base .extAx⟩ (fun _ x => MahloDomains.Bare.pure x) h
    intro D M e t
    letI := ((kp_rules _).mp (MahloDomains.Bare.meaning.mp t).1).nonempty
    have q := (meaning e Fin.elim0 C).mp (sound (enlargement e t) p)
    rwa [untouched h] at q
  · intro p
    apply complete
    intro D v
    exact sound (strips v) p

theorem weakening (b : Bool) (t : Models M (Theory false)) : Models M (Rules b) := by
  intro A h
  cases h with
  | ext => exact t .ext
  | ind x => exact t (.ind x)
  | global p => exact t (.global p)
  | tranAx =>
    intro d
    rw [sat_imp,sat_tran]
    exact fun a => (valid t d a).1
  | live _ =>
    intro d
    rw [sat_imp,sat_bex]
    intro a
    obtain ⟨x,m⟩ := (valid t d a).2
    exact ⟨x,m,(sat_subeq ..).mpr (fun _ => id)⟩
  | line => exact t .line
  | «local» p => exact t (.local p)
  | infinite => exact t .infinite
  | plus i p => exact t (.plus i p)

theorem pureLive (h : Pure C) :
    Provable (Rules true) C ↔ Provable Finite.Theory C := by
  constructor
  · intro p
    apply (Name.pureAgreement h).mp
    apply complete
    intro D t
    exact sound (weakening true t) p
  · intro p
    apply complete
    intro D t
    exact sound (recovery t) p

theorem bounds :
    o (Rules false) = o MahloDomains.Bare.family ∧
    o (Rules false) ≤ o IIR.RecursiveMahlo.KPl ∧
    o (Rules false) < o IIR.RecursiveMahlo.KPM ∧ o IIR.RecursiveMahlo.KPM < o (Rules true) ∧
    o (Rules true) = o (Theory false) ∧ o (Rules true) < IIR.ordinal := by
  have h : o (Rules false) = o MahloDomains.Bare.family :=
    Slice.by_proofs fun q => pureDegenerate (PR.pure_wf q)
  have l : o (Rules true) = o (Theory false) :=
    (Slice.by_proofs fun q => pureLive (PR.pure_wf q)).trans Name.pto.symm
  have u : o (Rules false) ≤ o IIR.RecursiveMahlo.KPl := by
    rw [h,← MahloDomains.Bare.value]
    exact Increment.relation fun _ p => p.replace fun _ r => MahloDomains.Three.intoKPl r
  exact ⟨h,u,le_lt u IIR.RecursiveMahlo.base_strict,
    l.symm ▸ Name.interval.1,l,l.symm ▸ Name.interval.2⟩

end MahloDomains.MatrixBounds.Mark
