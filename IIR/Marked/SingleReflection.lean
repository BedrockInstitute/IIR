module

public import IIR.Marked.NamedBounds

@[expose] public section

set_option autoImplicit false

/-! A fixed, external four-variable test. No common upper chain is imposed on
the new witness. No assumption on the external well-foundedness of models. -/
namespace MahloDomains.MatrixBounds
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo Stratification.MarkedTheory Stratification.MarkedTheory.Name
variable {D : Type} {M : Model D} {d : D} {n : Nat}

/-- Forget the last, dummy quantifier. For the reverse direction of the
dummy test we may use the very input x, even without a global choice. -/
theorem forgetLast (t : Models M T) : Models M KPM := by
  intro C a
  cases a with
  | base k => exact t (.base k)
  | reflect L A h =>
    apply (read_principle ..).mpr
    intro ρ g
    have z : TrueIn M (close (SetLogic.reflection L (wk A))) :=
      t (.reflect L _ (h.rename Fin.succ))
    have p := (Slice.reflects ..).mp ((sat_close ..).mp z ρ)
    obtain ⟨u,j,m,w⟩ := p (by
      intro x
      obtain ⟨y,r⟩ := g x
      exact ⟨y,fun a => (sat_wk ..).mpr r⟩)
    refine ⟨u,j,m,(Stratification.MarkedTheory.replies h j.trans m).mpr ?_⟩
    intro x ix
    obtain ⟨y,iy,s⟩ := w x ix
    exact ⟨y,iy,(sat_wk ..).mp (s x ix)⟩

/-- Only the final bounded universal changes at w. The comprehension
of packages and every parameter are kept unchanged. -/
theorem oldToNew (t : Models M Base) (a : M.ad d) {B : F (n+3)}
    (h : Call M d (packet (Rebind.last B))) :
    Rebind.Changed M d (packet (Rebind.last B)) := by
  intro ρ m p
  obtain ⟨w,iw,b,v⟩ := h ρ m p
  refine ⟨w,iw,b,fun x ix => ?_⟩
  obtain ⟨u,iu,s⟩ := v x ix
  obtain ⟨q,y,iy,r⟩ := (readPacket ..).mp s
  exact ⟨u,iu,(readPacket ..).mpr ⟨q,y,iy,(Rebind.lastRead ..).mpr
    (fun z iz => (Rebind.lastRead ..).mp r z ((transitive t a).1 iw iz))⟩⟩

/-- The only new axiom. false keeps d, true switches to w. -/
def point (switch : Bool) : F 0 :=
  let A := packet (Rebind.last Slice.fixed)
  .ex (.and (if switch then Rebind.rule A else Name.ask A) (.ad 0))

theorem point_to_domain (e : Extensional M) (t : Models M Base)
    {b : Bool} (h : TrueIn M (point b)) :
    ∃ d, mahlo M d ∧ Models (onDomain M d) T := by
  obtain ⟨d,p,a⟩ := h
  have q : Rebind.Changed M d (packet (Rebind.last Slice.fixed)) := by
    cases b
    · exact oldToNew t a ((readAsk _).mp p)
    · exact (Rebind.readRule _).mp p
  have k := adequate e t a
  have z : TrueIn (onDomain M d) (Slice.leaf Seven.table) :=
    Rebind.three e t a Seven.table Slice.fixed_mat q
  letI := ((kp_rules _).mp k.2).nonempty
  have s : Models (onDomain M d) T := by
    intro C j
    cases j with
    | base l => exact k.2 l
    | reflect L A f => exact (sat_imp ..).mp (sound k.2 (Slice.all_reflection f L)) z
  exact ⟨d,⟨k.1,forgetLast s⟩,s⟩

end MahloDomains.MatrixBounds

/-! A minimal trigger in each of the two readings. It is important that
the witness for this additional *one* request need not reflect all tables. -/
namespace MahloDomains.MatrixBounds
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo Stratification.MarkedTheory Stratification.MarkedTheory.Name

abbrev Once (b : Bool) := Slice.Add (Theory false) (point b)

theorem singleCode (b : Bool) (q : PR 2) (p : Provable T (PR.WF q)) :
    Provable (Once b) (PR.WF q) := by
  apply complete
  intro M t
  obtain ⟨e,c⟩ := equality (t (.base .ext))
  have k : Models (quotient M) Base :=
    oldBase (b := false) (fun _ a => (quotientTruth e c _).mpr (t (.base a)))
  have ex : Extensional (quotient M) := Collapse.ext M e
  obtain ⟨d,h,v⟩ := point_to_domain ex k
    (b := b) ((quotientTruth e c _).mpr (t .step))
  haveI := ((kp_rules _).mp (show Models (onDomain _ d) KP from fun _ a => v (.base a))).nonempty
  exact (quotientTruth e c _).mp
    (upward ((kp_rules _).mp (ambient k)) ex h (sound v p))

theorem fixedWitness : Provable (Theory true) (point false) := by
  apply complete
  intro M t
  obtain ⟨x,h,_⟩ := t (.plus 0 (.step (.free rfl (Rebind.matrixLast Slice.fixed_mat)) .basis))
  exact ⟨x,h⟩

theorem movingWitness : Provable Rebind.System (point true) :=
  ax_theorem (.next (.extra Slice.fixed_mat .basis))

theorem stronger : ∀ ⦃C : F 0⦄, Theory false C → Theory true C := by
  intro C h
  cases h with
  | ext => exact .ext
  | ind A => exact .ind A
  | global c => exact .global c
  | first => exact .first
  | line => exact .line
  | «local» c => exact .local c
  | infinite => exact .infinite
  | plus i l =>
    apply Theory.plus i
    induction l with
    | basis => exact .basis
    | step v _ h =>
      apply Table.step _ h
      cases v with
      | ordinary A g => exact .ordinary A g
      | withData A g => exact .withData A g
      | free h => contradiction

theorem directly (q : PR 2) (p : Provable T (PR.WF q)) :
    Provable (Theory true) (PR.WF q) ∧ Provable Rebind.System (PR.WF q) := by
  constructor
  · apply (singleCode false q p).replace
    intro C h
    cases h with
    | base v => exact ax_theorem (stronger v)
    | step => exact fixedWitness
  · apply (singleCode true q p).replace
    intro C h
    cases h with
    | base v => exact ax_theorem (.base v)
    | step => exact movingWitness

theorem cost (b : Bool) : o T ≤ o (Once b) := Increment.relation (singleCode b)

end MahloDomains.MatrixBounds

/-! A separation by a single reflected matrix.
No implicit identification of nominal and pure theories on marked sentences. -/
namespace MahloDomains.MatrixBounds
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo Stratification.MarkedTheory Stratification.MarkedTheory.Name

/-- A single, concrete upper code works for both conventions and exceeds
even the supremum of all the IIR codes. -/
theorem high :
    let q := IIR.FiniteTarget.mega
    Line.Strict q.holds ∧ WellFounded q.holds ∧
    (∀ b, Provable (Once b) q.WF) ∧ Provable (Theory true) q.WF ∧
    Provable Rebind.System q.WF ∧ ¬ IIR.Proves q ∧
    IIR.ordinal < lineType q IIR.FiniteTarget.linear IIR.FiniteTarget.externalWF := by
  obtain ⟨s,h,p,a,l⟩ := IIR.separator
  have k := Origin.original.lift_proof (IIR.Heights.move p)
  exact ⟨s,h,fun b => singleCode b _ k,(directly _ k).1,(directly _ k).2,a,l⟩

theorem bounds (b : Bool) :
    o (Theory false) < IIR.ordinal ∧ IIR.ordinal < o (Once b) :=
  ⟨Name.interval.2,lt_of_le IIR.strictUpper.2 (cost b)⟩

/-- A countermodel can be taken on N with a potentially nonstandard
membership relation. Each *individual* fixed point axiom fails to follow. -/
theorem omission (b : Bool) :
    ∃ M : Model Nat, Models M (Theory false) ∧ ¬ TrueIn M (point b) := by
  apply Classical.byContradiction
  intro z
  have p : Provable (Theory false) (point b) :=
    complete (fun M h => Classical.byContradiction (fun n => z ⟨M,h,n⟩))
  have l : o (Once b) ≤ o (Theory false) := by
    apply Increment.relation
    intro q k
    apply k.replace
    intro C a
    cases a with
    | base y => exact ax_theorem y
    | step => exact p
  exact lt_not_ge.mp (lt_trans (bounds b).1 (bounds b).2) l

end MahloDomains.MatrixBounds

/-! Joint countermodel, and the direction of implication at a single d. -/
namespace MahloDomains.MatrixBounds
open SetLogic Stratification.MarkedTheory Stratification.MarkedTheory.Name

theorem atPoint {D : Type} {M : Model D} (t : Models M (Theory false))
    (h : TrueIn M (point false)) : TrueIn M (point true) := by
  obtain ⟨d,s,a⟩ := h
  exact ⟨d,(Rebind.readRule _).mpr (oldToNew (oldBase t) a ((readAsk _).mp s)),a⟩

theorem joint :
    ∃ M : Model Nat, Models M (Theory false) ∧ (∀ b, ¬ TrueIn M (point b)) := by
  obtain ⟨M,h,k⟩ := omission true
  refine ⟨M,h,?_⟩
  intro b t
  cases b with
  | false => exact k (atPoint h t)
  | true => exact k t

theorem jointExtensional :
    ∃ (D : Type) (M : Model D), Extensional M ∧ Models M (Theory false) ∧
      (∀ b, ¬ TrueIn M (point b)) := by
  obtain ⟨M,h,k⟩ := joint
  obtain ⟨e,c⟩ := equality (h .ext)
  exact ⟨_,quotient M,Collapse.ext M e,fun _ a => (quotientTruth e c _).mpr (h a),
    fun b v => k b ((quotientTruth e c _).mp v)⟩

end MahloDomains.MatrixBounds

/-! The obstruction is semantic. Even a variable-bound translation for
the one relevant packed formula at all marked sets would suffice. -/
namespace MahloDomains.MatrixBounds.Atoms
open SetLogic Stratification.MarkedTheory Stratification.MarkedTheory.Name

theorem noLocalRead :
    ∃ (D : Type) (M : Model D), Extensional M ∧ Models M (Theory false) ∧
      ∀ R : F 3, Bounded R → ∃ d, M.ad d ∧
        (TrueIn (onDomain M d) (close (reflect R)) ∧
          ¬ Reads M d (packet (Rebind.last Slice.fixed)) R) := by
  obtain ⟨D,M,e,t,bad⟩ := jointExtensional
  refine ⟨D,M,e,t,?_⟩
  intro R h
  obtain ⟨d,⟨r,a⟩,_⟩ := Name.lower t (.plus 0 (.step R h .basis))
  have z := (relClosed (transitive (oldBase t) (d := d) a).1 _).mp r
  refine ⟨d,a,z,?_⟩
  intro s
  exact bad false ⟨d,(readAsk _).mpr (readBack (oldBase t) a s z),a⟩

theorem beyond :
    ¬ Permitted (packet (Rebind.last Slice.fixed)) := by
  intro f
  obtain ⟨D,M,e,t,k⟩ := noLocalRead
  obtain ⟨R,h,r⟩ := flatten f
  obtain ⟨d,a,_,s⟩ := k R h
  exact s (r M e (oldBase t) a)

theorem proper (b : Bool) : ¬ Provable Enriched (point b) := by
  intro p
  obtain ⟨M,t,bad⟩ := omission b
  exact bad (sound t (sameSequents.mp p))

end MahloDomains.MatrixBounds.Atoms
