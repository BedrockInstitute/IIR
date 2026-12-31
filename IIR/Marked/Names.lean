module

public import IIR.Height.Corollaries

@[expose] public section

/-!
# Bounded reflection with a predicate for admissibles

The matrix may use either polarity of Ad. All its quantifier bounds are
variables, not the distinguished domain. Each finite table has one witness,
including for the reflection clauses with Ad.
-/
namespace Stratification.MarkedTheory.Rich
open SetLogic Stratification.Hierarchy IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {a : D}

inductive Inputs : F 1 → Prop where
  | basis : Inputs (.ad 0)
  | step {k : Nat} {P : F 1} (A : F (k+2)) : Bounded A → Inputs P →
      Inputs (.and (rel 0 (wk (close (reflect A)))) P)

inductive Wide : AxSet where
  | old {C : F 0} : Base C → Wide C
  | plus {P : F 1} (k : Nat) : Inputs P → Wide (.ex (.and P (chain k 0)))

theorem reflection (k : KPRules M) (e : Extensional M) (s : Full M)
    {A : F (n+2)} (f : Bounded A) : TrueIn (expand M) (close (reflect A)) := by
  apply (readReflect A).mpr
  intro ρ g
  have r : Move.ForAll (translate A) M ρ := by
    intro x
    obtain ⟨y,t⟩ := g x
    exact ⟨y,(read e _ A).mp t⟩
  obtain ⟨b,h,l,p⟩ := s (translate A) f.translated ρ r
  refine ⟨b,h,l,fun x t => ?_⟩
  obtain ⟨y,m,i⟩ := (replies f.translated (h.admissibleProof k e).1 l).mp p x t
  exact ⟨y,m,(read e _ A).mpr i⟩

theorem instances (k : KPRules M) (e : Extensional M) (h : Marked M a)
    (g : Full (onDomain M a)) {P : F 1} (s : Inputs P) :
    Sat (expand M) (one a) P := by
  have t := h.admissibleProof k e
  induction s with
  | basis => exact h
  | step _ f _ ih =>
    exact ⟨(under e t.1).mpr (reflection ((kp_rules _).mp t.2) (ext_domain e t.1) g f),ih⟩

theorem plus (e : Extensional M) (t : Models M Finite.Theory) {P : F 1}
    (i : Nat) (p : Inputs P) : TrueIn (expand M) (.ex (.and P (chain i 0))) := by
  have k := (kp_rules _).mp (show Models M KP from fun _ b => t (.base b))
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨x,u⟩ := (Finite.read ..).mp (t (.top i fixedPart Seven.table))
  have v := Finite.Tower.map (fun _ s => (domain_iff k e).mp (sufficient s))
    (fun _ s => show admissible M _ from ⟨s.trans,Seven.all_KP k e s⟩) u
  obtain ⟨a,f,g⟩ := image k e o (towerFirst v)
  obtain ⟨b,h,r,l⟩ := continueChain k e o v f.stage 0 g
  exact ⟨b,instances k e h r p,l⟩

theorem expansion (e : Extensional M) (t : Models M Finite.Theory) :
    Models (expand M) Wide := by
  intro C c
  cases c with
  | old h => exact MarkedTheory.expansion e t h
  | plus i p => exact plus e t i p

theorem pureAgreement {C : F 0} (c : Pure C) :
    Provable Wide C ↔ Provable Base C := by
  constructor
  · intro p
    apply restore
    apply complete_extensional (.base .extAx) (fun _ a => Finite.pure a) c
    intro D M e t
    letI := ((kp_rules _).mp (show Models M KP from fun _ b => t (.base b))).nonempty
    exact (pureSat e _ c).mp (sound (expansion e t) p)
  · intro p
    exact p.replace fun _ h => ax_theorem (.old h)

theorem pto : Ordinal.o Wide = Ordinal.o Base :=
  Slice.by_proofs fun q => pureAgreement (PR.pure_wf q)

theorem interval : Ordinal.o KPM < Ordinal.o Wide ∧ Ordinal.o Wide < IIR.ordinal := by
  rw [pto]
  exact MarkedTheory.location

end Stratification.MarkedTheory.Rich

/-!
# Packing all parameters into the returned witness

A Call keeps the distinguished domain at index 2 and makes no demand that
the returned set contain the parameters. The packet argument is internal
to the distinguished domain, and also works when the model is ill-founded.
-/
namespace Stratification.MarkedTheory

open SetLogic IIR.RecursiveMahlo
variable {n m : Nat}

theorem Bounded.rename {A : F n} (f : Bounded A) (r : Ren n m) : Bounded (ren r A) := by
  induction f generalizing m with
  | mem => exact .mem
  | nmem => exact .nmem
  | ad => exact .ad
  | nad => exact .nad
  | both _ _ p q => exact .both (p r) (q r)
  | either _ _ p q => exact .either (p r) (q r)
  | every _ p => exact .every (p (up r))
  | some _ p => exact .some (p (up r))

theorem Bounded.fixed {A : F n} (f : Bounded A) (i : Fin n) : rel i A = A := by
  induction f with
  | mem | nmem | ad | nad => rfl
  | both _ _ p q | either _ _ p q => simp only [rel,p,q]
  | every _ p => rw [relAll,p]
  | some _ p => rw [relEx,p]

namespace Name
variable {D : Type} {M : Model D} {d : D}

def Call (M : Model D) (d : D) (A : F (n+3)) :=
  ∀ ρ : Fin n → D, Members M d ρ →
    (∀ x, M.mem x d → ∃ y, M.mem y d ∧ Sat M (cons y (cons x (cons d ρ))) A) →
    ∃ w, M.mem w d ∧ M.ad w ∧
      ∀ x, M.mem x w → ∃ y, M.mem y w ∧ Sat M (cons y (cons x (cons d ρ))) A

def packet (A : F (n+3)) : F (n+3) :=
  parameters (n := n) (fun i => i.succ.succ.succ) 0
    (bex 0 (ren (up Fin.succ) A))

theorem isBounded (r : Ren m n) (u : Fin n) {A : F n} (h : Bounded A) :
    Bounded (parameters r u A) := by
  induction m with
  | zero => exact h
  | succ m ih => exact .both .mem (ih _)

theorem packetBounded {A : F (n+3)} (f : Bounded A) : Bounded (packet A) :=
  isBounded _ _ (.some (f.rename _))

theorem packetPure {A : F (n+3)} (f : Matrix A) : Matrix (packet A) :=
  Slice.matched _ _ (.some (f.rename _))

theorem readPacket (A : F (n+3)) (ρ : Fin n → D) (d x u : D) :
    Sat M (cons u (cons x (cons d ρ))) (packet A) ↔
      Members M u ρ ∧ ∃ y, M.mem y u ∧ Sat M (cons y (cons x (cons d ρ))) A := by
  rw [packet,sat_parameters,sat_bex]
  simp only [sat_ren,cons_up]
  exact Iff.rfl

theorem bundle (p : PairBound M) (v : UnionBound M) (z : Nonempty D)
    (ρ : Fin n → D) : ∃ u, Members M u ρ := by
  induction n with
  | zero => exact ⟨Classical.choice z, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih (ρ ∘ Fin.succ)
    obtain ⟨b,i,_⟩ := p (ρ 0) (ρ 0)
    obtain ⟨q,j,l⟩ := p b s
    obtain ⟨u,w⟩ := v q
    refine ⟨u,fun a => ?_⟩
    cases a using Fin.cases with
    | zero => exact w b j _ i
    | succ t => exact w s l _ (h t)

abbrev InSet (M : Model D) (d : D) := {x : D // M.mem x d}

def Reads (M : Model D) (d : D) (A : F (n+3)) (R : F (n+2)) :=
  ∀ (ρ : Fin n → InSet M d) (x y : InSet M d),
    Sat M (cons y.val (cons x.val (cons d (Subtype.val ∘ ρ)))) A ↔
      Sat (onDomain M d) (cons y (cons x ρ)) R

theorem packed {A : F (n+3)} {R : F (n+2)}
    (valid : ∀ w, M.ad w → Transitive M w ∧ ∃ x, M.mem x w)
    (pair : PairBound (onDomain M d)) (union : UnionBound (onDomain M d))
    (a : M.ad d) (c : Call M d (packet A)) (r : Reads M d A R)
    (ρ : Fin n → InSet M d) (g : Move.ForAll R (onDomain M d) ρ) :
    ∃ w, (onDomain M d).ad w ∧ Members (onDomain M d) w ρ ∧ Replies (onDomain M d) R ρ w := by
  have h := valid d a
  have m : Members M d (Subtype.val ∘ ρ) := fun i => (ρ i).property
  obtain ⟨w,i,b,f⟩ := c _ m (by
    intro x j
    obtain ⟨y,p⟩ := g ⟨x,j⟩
    obtain ⟨u,l⟩ := bundle pair union ⟨y⟩ (cons y ρ)
    exact ⟨u.val,u.property,(readPacket ..).mpr
      ⟨fun a => l a.succ,y.val,l 0,(r _ ⟨x,j⟩ y).mpr p⟩⟩)
  have v := valid w b
  obtain ⟨x,j⟩ := v.2
  obtain ⟨u,l,p⟩ := f x j
  have q := ((readPacket ..).mp p).1
  refine ⟨⟨w,i⟩,b,fun a => v.1 l (q a),fun z m => ?_⟩
  obtain ⟨s,j,p⟩ := f z.val m
  obtain ⟨_,y,l,p⟩ := (readPacket ..).mp p
  have yw := v.1 j l
  exact ⟨⟨y,h.1 i yw⟩,yw,(r ρ z _).mp p⟩

end Name
end Stratification.MarkedTheory

/-!
# The finite, unnamed presentations of two readings

A constant is represented by one free coordinate. Quantifier closure over
the remaining parameters does not close this coordinate. A finite table of
calls and the required upper chain always use exactly the same coordinate.
-/
namespace Stratification.MarkedTheory.Name
open SetLogic IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {d : D}

def swap : Ren (n+2) (n+2) :=
  cons 1 (cons 0 (fun i => i.succ.succ))

def closeAt : {n : Nat} → F (n+1) → F 1
  | 0, A => A
  | _+1, A => closeAt (ball 0 (ren swap A))

theorem both (x d : D) (ρ : Fin n → D) :
    cons x (cons d ρ) ∘ swap = cons d (cons x ρ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem closed (A : F (n+1)) (d : D) :
    Sat M (one d) (closeAt A) ↔
    ∀ ρ : Fin n → D, Members M d ρ → Sat M (cons d ρ) A := by
  induction n with
  | zero =>
    constructor
    · intro h ρ _
      have p : ρ = Fin.elim0 := funext fun i => Fin.elim0 i
      exact p.symm ▸ h
    · exact fun h => h Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [closeAt,ih]
    simp only [sat_ball,cons_zero,sat_ren,both]
    constructor
    · intro h ρ m
      have q := h (ρ ∘ Fin.succ) (fun i => m i.succ) (ρ 0) (m 0)
      rwa [Slice.env] at q
    · exact fun h ρ m x i => h (cons x ρ) (m.extend i)

def ask (A : F (n+3)) : F 1 :=
  closeAt (imp (ball 0 (bex 1 A))
    (bex 0 (.and (.ad 0) (ball 0 (bex 1 (ren (up (up Fin.succ)) A))))))

theorem readAsk (A : F (n+3)) :
    Sat M (one d) (ask A) ↔ Call M d A := by
  rw [ask,closed]
  simp only [sat_imp,sat_ball,sat_bex,Sat,cons_zero,sat_ren,cons_up]
  exact Iff.rfl

def weaken (A : F (n+2)) : F (n+3) := ren (up (up Fin.succ)) A

/-- The first two constructors never inspect the distinguished coordinate.
    The third one permits that coordinate in an arbitrary pure bounded test. -/
inductive Permit (b : Bool) : {n : Nat} → F (n+3) → Prop where
  | ordinary {n : Nat} (A : F (n+2)) : Bounded A → Permit b (weaken A)
  | withData {n : Nat} (A : F (n+2)) : Bounded A → Permit b (packet (weaken A))
  | free {n : Nat} {A : F (n+3)} : b = true → Matrix A → Permit b A

inductive Table (b : Bool) : F 1 → Prop where
  | basis : Table b (.ad 0)
  | step {n : Nat} {P : F 1} {A : F (n+3)} :
      Permit b A → Table b P → Table b (.and (ask A) P)

inductive Theory (b : Bool) : AxSet where
  | ext : Theory b MarkedTheory.ext
  | ind {n : Nat} (A : F (n+1)) : Theory b (close (found A))
  | global {C : F 0} : Closure C → Theory b C
  | first : Theory b ad₁
  | line : Theory b ad₂
  | local {C : F 0} : Closure C → Theory b (ad₃ C)
  | infinite : Theory b infAx
  | plus {P : F 1} (k : Nat) : Table b P → Theory b (.ex (.and P (chain k 0)))

variable {b : Bool}

theorem completeTheory {C : F 0}
    (h : ∀ {D : Type} (M : Model D), Extensional M → Models M (Theory b) → TrueIn M C) :
    Provable (Theory b) C := by
  apply complete
  intro M t
  obtain ⟨e,c⟩ := equality (t .ext)
  exact (quotientTruth e c _).mp
    (h _ (show Extensional (quotient M) from Collapse.ext M e)
      fun _ a => (quotientTruth e c _).mpr (t a))

end Stratification.MarkedTheory.Name

/-!
# Recovering the parameter clause without presupposing any Mahlo axiom

Before obtaining a marked instance we use only Ad.1 and the pair and
union cases of Ad.3. The selected domain and the entire upper chain stay
unchanged throughout the recovery.
-/
namespace Stratification.MarkedTheory.Name
open SetLogic IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {d : D} {b : Bool}

theorem valid (t : Models M (Theory b)) (w : D) (a : M.ad w) :
    Transitive M w ∧ ∃ x, M.mem x w := by
  have h := t .first w
  rw [sat_imp,Sat,Sat,sat_tran,sat_bex] at h
  obtain ⟨r,x,m,_⟩ := h a
  exact ⟨r,x,m⟩

theorem inherited (t : Models M (Theory b)) (a : M.ad d) {C : F 0} (h : Closure C) :
    TrueIn (onDomain M d) C := by
  have q := t (.local h) d
  rw [sat_imp] at q
  exact (relClosed (valid t d a).1 C).mp (q a)

theorem obtainParameters {A : F (n+3)} {R : F (n+2)} (t : Models M (Theory b))
    (a : M.ad d) (c : Call M d (packet A)) (r : Reads M d A R) :
    TrueIn (onDomain M d) (close (reflect R)) :=
  (readReflect _).mpr (packed (valid t)
    ((true_pair _).mp (inherited t a .pair)) ((true_union _).mp (inherited t a .union))
      a c r)

theorem readsWeaken (t : Transitive M d) {A : F (n+2)} (h : Bounded A) :
    Reads M d (weaken A) A := by
  intro ρ x y
  let ξ := cons y.val (cons x.val (cons d (Subtype.val ∘ ρ)))
  have q : WithinOrSelf M d ξ := by
    apply WithinOrSelf.cons _ y.property
    apply WithinOrSelf.cons _ x.property
    intro i
    cases i using Fin.cases with
    | zero => exact .inr rfl
    | succ j => exact .inl (ρ j).property
  have s := relative 2 (weaken A) t (ρ := ξ) rfl q
  have v : Bounded (weaken A) := h.rename _
  rw [v.fixed 2] at s
  refine s.trans ?_
  rw [sat_domain,Horn.cons_map,Horn.cons_map]
  simp only [weaken,scoped_ren,ξ,cons_up]
  exact Iff.rfl

theorem Table.mark {P : F 1} (g : Table b P) (u : Sat M (one d) P) : M.ad d := by
  induction g with
  | basis => exact u
  | step _ _ ih => exact ih u.2

theorem compileTable {P : F 1} (l : Rich.Inputs P) :
    ∃ Q, Table b Q ∧ ∀ {D : Type} (M : Model D), Models M (Theory b) →
      ∀ d, Sat M (one d) Q → Sat M (one d) P := by
  induction l with
  | basis => exact ⟨_,.basis,fun _ _ _ h => h⟩
  | step A f _ ih =>
    obtain ⟨Q,g,k⟩ := ih
    refine ⟨_,.step (.withData A f) g,?_⟩
    intro D M t d u
    have a : M.ad d := g.mark u.2
    have s := (valid t d a).1
    exact ⟨(relClosed s _).mpr (obtainParameters t a ((readAsk _).mp u.1)
      (readsWeaken s f)),k M t d u.2⟩

theorem ambientWeak (t : Models M (Theory b)) : Models M KP := by
  intro C h
  cases h with
  | extAx => exact (true_ext M).mpr (equality (t .ext)).1
  | ind A _ => exact t (.ind A)
  | pairAx => exact t (.global .pair)
  | union => exact t (.global .union)
  | inf => exact t .infinite
  | sep A p => exact t (.global (.sep A (fromMatrix p)))
  | col A p => exact t (.global (.col A (fromMatrix p)))

theorem deriveOmega : Provable KP omega := by
  apply complete_extensional .extAx (fun _ h => h.pure) (.some PR.Arith.mNatSet.pure)
  intro D M e t
  obtain ⟨w,o⟩ := Origin.has_natural ((kp_rules _).mp t) e
  exact ⟨w,(PR.Arith.satNatSet e _ _).mpr o⟩

theorem lower (t : Models M (Theory b)) : Models M Rich.Wide := by
  have add {P : F 1} (i : Nat) (h : Rich.Inputs P) :
      TrueIn M (.ex (.and P (chain i 0))) := by
    obtain ⟨Q,g,k⟩ := compileTable (b := b) h
    obtain ⟨d,c,u⟩ := t (.plus i g)
    exact ⟨d,k M t d c,u⟩
  intro C c
  cases c with
  | plus i h => exact add i h
  | old p =>
    cases p with
    | ext => exact t .ext
    | ind A => exact t (.ind A)
    | global h => exact t (.global h)
    | first => exact t .first
    | line => exact t .line
    | «local» h => exact t (.local h)
    | natural =>
      letI := ((kp_rules _).mp (ambientWeak t)).nonempty
      exact sound (ambientWeak t) deriveOmega
    | plus i h =>
      apply add i
      induction h with
      | basis => exact .basis
      | step A f _ ih => exact .step A (fromMatrix f) ih

theorem oldBase (t : Models M (Theory b)) : Models M Base :=
  fun _ h => lower t (.old h)

end Stratification.MarkedTheory.Name

/-!
# The variable-bound reading is conservative

The proof compiles a whole table in both directions. It does not choose
a separate domain for each parameter or for each entry in the table.
-/
namespace Stratification.MarkedTheory.Name
open SetLogic IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {d : D}

def carry (A : F (n+2)) : F (n+2) :=
  parameters (n := n) (fun i => i.succ.succ) 0
    (bex 0 (ren (up Fin.succ) A))

theorem readsPacket (s : Transitive M d) {A : F (n+3)} {R : F (n+2)}
    (r : Reads M d A R) : Reads M d (packet A) (carry R) := by
  intro ρ x u
  rw [readPacket,carry,sat_parameters,sat_bex]
  simp only [sat_ren,cons_up]
  constructor
  · rintro ⟨m,y,j,p⟩
    exact ⟨m,⟨y,s u.property j⟩,j,(r ρ x _).mp p⟩
  · rintro ⟨m,y,j,p⟩
    exact ⟨m,y.val,j,(r ρ x y).mpr p⟩

theorem lowerTest {A : F (n+3)} (v : Permit false A) :
    ∃ R : F (n+2), Bounded R ∧ ∀ {D : Type} (M : Model D) (d : D),
      Transitive M d → Reads M d A R := by
  cases v with
  | ordinary R h => exact ⟨R,h,fun _ _ t => readsWeaken t h⟩
  | withData R h =>
    exact ⟨carry R,isBounded _ _ (.some (h.rename _)),
      fun _ _ t => readsPacket t (readsWeaken t h)⟩
  | free e => contradiction

theorem readBack {A : F (n+3)} {R : F (n+2)}
    (t : Models M Base) (a : M.ad d) (r : Reads M d A R)
    (s : TrueIn (onDomain M d) (close (reflect R))) : Call M d A := by
  intro ρ m h
  have u : Move.ForAll R (onDomain M d) (Slice.down m) := by
    intro x
    obtain ⟨y,j,p⟩ := h x.val x.property
    exact ⟨⟨y,j⟩,(r _ x ⟨y,j⟩).mp p⟩
  obtain ⟨w,b,_,q⟩ := (readReflect _).mp s _ u
  refine ⟨w.val,w.property,b,fun x j => ?_⟩
  let z : InSet M d := ⟨x,(transitive t a).1 w.property j⟩
  obtain ⟨y,l,p⟩ := q z j
  exact ⟨y.val,l,(r (Slice.down m) z y).mpr p⟩

theorem unwind {Q : F 1} (v : Table false Q) :
    ∃ P, Rich.Inputs P ∧ ∀ {D : Type} (M : Model D), Models M Base →
      ∀ d, Sat M (one d) P → Sat M (one d) Q := by
  induction v with
  | basis => exact ⟨_,.basis,fun _ _ _ h => h⟩
  | step f _ ih =>
    obtain ⟨P,g,k⟩ := ih
    obtain ⟨R,h,r⟩ := lowerTest f
    refine ⟨_,.step R h g,?_⟩
    intro D M t d z
    have w := k M t d z.2
    have a : M.ad d := by
      have mark {Q : F 1} (f : Rich.Inputs Q) (y : Sat M (one d) Q) : M.ad d := by
        induction f with
        | basis => exact y
        | step _ _ _ j => exact j y.2
      exact mark g z.2
    have l := (transitive t a).1
    exact ⟨(readAsk _).mpr (readBack t a (r M d l) ((relClosed l _).mp z.1)),w⟩

theorem agreement : Models M (Theory false) ↔ Models M Rich.Wide := by
  refine ⟨lower,?_⟩
  intro t C h
  have v : Models M Base := fun _ g => t (.old g)
  cases h with
  | ext => exact v .ext
  | ind A => exact v (.ind A)
  | global a => exact v (.global a)
  | first => exact v .first
  | line => exact v .line
  | «local» a => exact v (.local a)
  | infinite => exact ambient v .inf
  | plus i p =>
    obtain ⟨P,g,k⟩ := unwind p
    obtain ⟨d,w,q⟩ := t (.plus i g)
    exact ⟨d,k M v d w,q⟩

theorem exactAgreement {C : F 0} :
    Provable (Theory false) C ↔ Provable Rich.Wide C := by
  constructor
  · intro q
    apply complete
    intro M t
    exact sound (agreement.mpr t) q
  · intro q
    apply complete
    intro M t
    exact sound (agreement.mp t) q

theorem pureAgreement {C : F 0} (c : Pure C) :
    Provable (Theory false) C ↔ Provable Finite.Theory C :=
  exactAgreement.trans ((Rich.pureAgreement c).trans (MarkedTheory.pureAgreement c))

theorem pto : Ordinal.o (Theory false) = Ordinal.o Finite.Theory :=
  Slice.by_proofs fun q => pureAgreement (PR.pure_wf q)

theorem interval :
    Ordinal.o KPM < Ordinal.o (Theory false) ∧ Ordinal.o (Theory false) < IIR.ordinal := by
  rw [pto]
  exact Finite.location

end Stratification.MarkedTheory.Name
