module

public import IIR.Intermediate.InternalTables

@[expose] public section

set_option autoImplicit false

/-!
# A strictly smaller separating line

The chart theory proves every standard tower instance and has a single
axiom over KP. The theory with ambient KP and the limit axiom covers
a transitive model of the chart sentence above each parameter.
-/
namespace Stratification.Charts
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat}

theorem towers (e : Extensional M) (t : Models M (middle 0)) :
    Models M Finite.Theory := by
  intro C c
  cases c with
  | base p => exact t (.base p)
  | top i L P =>
    obtain ⟨x,g⟩ := external t e i
    exact (Finite.read ..).mpr ⟨x,Finite.Tower.map
      (fun _ h => mahlo.supports h) (fun _ h => h.interior _) g⟩

theorem realize {Γ : Seq n} (p : Deriv Finite.Theory Γ) : Deriv (middle 0) Γ :=
  p.replace fun _ h => complete_extensional (.base .extAx) (Increment.pure (pureStatement 0))
    (Finite.pure h) fun _ e t => towers e t h

theorem accepts (q : PR 2) (p : Provable MarkedTheory.Base (PR.WF q)) :
    Provable (middle 0) (PR.WF q) :=
  realize ((MarkedTheory.wfExact q).mp p)

theorem includes (q : PR 2) (p : L MarkedTheory.Base q) :
    ∃ f : Nat → Nat, (∀ i, f i ≠ 0) ∧
      ∀ i j, PR.holds q i j → PR.holds (bound 0) (f i) (f j) :=
  Increment.includes (pureStatement 0) q ⟨p.1,accepts q p.2⟩

theorem separated :
    Provable (add KPl 1) (PR.WF (bound 0)) ∧ ¬ Provable MarkedTheory.Base (PR.WF (bound 0)) := by
  refine ⟨(paid 0).2,fun h => ?_⟩
  have g := bounds (bound 0) (paid 0) (Increment.top _) includes (founded 0)
  exact lt_not_ge.mp (le_lt g.1 g.2.1) (line_le ⟨(paid 0).1,h⟩ (founded 0))

theorem chain :
    o KPM < o MarkedTheory.Base ∧ o MarkedTheory.Base ≤ o (middle 0) ∧
    o (middle 0) < o (add KPl 1) ∧ o (add KPl 1) < o (add KPM 1) ∧
    o (add KPM 1) < IIR.ordinal :=
  ⟨MarkedTheory.location.1,Increment.relation accepts,strict 0,MarkedTheory.interval.2.2⟩

theorem markedGap : o MarkedTheory.Base < o (add KPl 1) :=
  le_lt chain.2.1 (strict 0)

theorem pureGap : o Finite.Theory < o (add KPl 1) :=
  MarkedTheory.pto ▸ markedGap

end Stratification.Charts

/-!
# A strict intermediate ordinal at every nonzero Mahlo height

All the hypotheses on the bottom formula have now been discharged.
An internal height ranging over the entire number domain produces a
strict increase over the union indexed by standard heights.
-/
namespace Stratification.Tails
open SetLogic SetLogic.Ordinal IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {Γ : Seq n}

def standard (i : Nat) := theory (IIR.FiniteTarget.layers i)
def separator (i : Nat) := mega (IIR.FiniteTarget.matrix i)

theorem reliable (i : Nat) : Reliable (Charts.middle i) :=
  source_reliable (Charts.bound i) (Increment.includes (Charts.pureStatement i))
    (Charts.founded i)

theorem solid (i : Nat) : WellFounded (PR.holds (separator i)) :=
  reliable i _ (paid (IIR.FiniteTarget.matrix i))

theorem rise (i : Nat) : o (standard i) < o (Charts.middle i) :=
  strict (IIR.FiniteTarget.matrix i) (solid i)

theorem spread (i : Nat) :
    Provable (Charts.middle i) (PR.WF (separator i)) ∧
    ¬ Provable (standard i) (PR.WF (separator i)) :=
  separates (IIR.FiniteTarget.matrix i) (solid i)

theorem truth (i : Nat) (e : Extensional M) :
    Models M (standard i) ↔ Models M KP ∧
      ∀ j, ∃ d, Finite.Tower M (chain M (mahlo M) i) (admissible M) j d := by
  constructor
  · intro h
    have p : Models M KP := fun _ g => h ⟨0,.base g⟩
    have k := (kp_rules _).mp p
    refine ⟨p,fun j => ?_⟩
    obtain ⟨d,u⟩ := (meaning ..).mp (h ⟨j,.step⟩)
    refine ⟨d,Finite.Tower.map (fun _ g => ?_) (fun _ g => ⟨g.trans,Seven.all_KP k e g⟩) u⟩
    exact chain.map (fun _ y => (domain_iff k e).mp y)
      ((nested ..).mpr ((IIR.FiniteTarget.read ..).mp g))
  · rintro ⟨p,h⟩ C ⟨j,c⟩
    cases c with
    | base g => exact p g
    | step =>
      obtain ⟨d,u⟩ := h j
      refine (meaning ..).mpr ⟨d,Finite.Tower.map (fun _ g => ?_) (fun _ g => g.interior _) u⟩
      exact (IIR.FiniteTarget.read ..).mpr ((nested ..).mp
        (chain.map (fun _ y => (domain_iff ((kp_rules _).mp p) e).mpr y) g))

theorem real (e : Extensional M) :
    Models M (standard 0) ↔ Models M Finite.Theory := by
  rw [truth 0 e]
  constructor
  · rintro ⟨p,h⟩ C c
    cases c with
    | base g => exact p g
    | top j L P =>
      obtain ⟨x,l⟩ := h j
      exact (Finite.read ..).mpr ⟨x,Finite.Tower.map
        (fun _ t => mahlo.supports t) (fun _ t => t.interior _) l⟩
  · intro t
    have p : Models M KP := fun _ g => t (.base g)
    have k := (kp_rules _).mp p
    refine ⟨p,fun j => ?_⟩
    obtain ⟨d,b⟩ := (Finite.read ..).mp (t (.top j fixedPart Seven.table))
    exact ⟨d,Finite.Tower.map (fun _ g => (domain_iff k e).mp (sufficient g))
      (fun _ g => ⟨g.trans,Seven.all_KP k e g⟩) b⟩

theorem pureTransfer : Deriv Finite.Theory Γ ↔ Deriv (standard 0) Γ := by
  constructor
  · intro p
    exact p.replace fun _ a => complete_extensional ⟨0,.base .extAx⟩
      (fun _ t => pure (IIR.FiniteTarget.matrix 0) t) (Finite.pure a)
      (fun _ e h => (real e).mp h a)
  · intro p
    exact p.replace fun _ a => complete_extensional (.base .extAx)
      (fun _ t => Finite.pure t) (pure (IIR.FiniteTarget.matrix 0) a)
      (fun _ e h => (real e).mpr h a)

theorem value : o MarkedTheory.Base = o (standard 0) := by
  rw [MarkedTheory.pto]
  exact le_antisymm (Increment.relation fun _ => pureTransfer.mp)
    (Increment.relation fun _ => pureTransfer.mpr)

theorem original :
    Provable (Charts.middle 0) (PR.WF (separator 0)) ∧
    ¬ Provable MarkedTheory.Base (PR.WF (separator 0)) :=
  ⟨(spread 0).1,fun p => (spread 0).2 (pureTransfer.mp ((MarkedTheory.wfExact _).mp p))⟩

theorem location :
    o KPM < o MarkedTheory.Base ∧ o MarkedTheory.Base < o (Charts.middle 0) ∧
    o (Charts.middle 0) < o (add KPl 1) ∧ o (add KPl 1) < o (add KPM 1) ∧
    o (add KPM 1) < IIR.ordinal :=
  ⟨Charts.chain.1,value.symm ▸ rise 0,Charts.chain.2.2⟩

end Stratification.Tails

/-! Verifying each standard gate on each finite chain. The second
assertion permits a bounded bottom test implying admissibility. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}
open IIR SetLogic.Formula SetLogic.Rank
variable (f : Frame M w) {A : F 1} {d₀ : D}

def mark (M : Model D) (d a : D) := Sat M (two d a) (Increment.cell Triple.universal.rule)

theorem level (g : Heights.Nested M i d₀) : Sequence M w f (mark M) i d₀ := by
  have fix (x : D) (b : Heights.Domain M x) (n : Nat) :
      mark M x (f.numeral n).val := by
    obtain ⟨h,_⟩ := Numeric.holdsDigits f b.1.trans (b.kp f.kp f.ext)
    exact (cell_read ..).mpr ⟨b.1.trans h (f.numeral n).property,b⟩
  induction i generalizing d₀ with
  | zero => exact fix d₀ g 0
  | succ n h =>
    obtain ⟨p,a,t,r⟩ := g
    exact ⟨fix d₀ p (n+1),p.1.trans,a,t,h r⟩

theorem atLevel (g : TrueIn M (FiniteTarget.sentence i)) :
    Sat M (one (f.numeral i).val) FiniteTarget.gate := by
  obtain ⟨d,h⟩ := (FiniteTarget.meaning ..).mp g
  exact (FiniteTarget.gate_read f.ext _).mpr (packed f (level f h))

def stated (M : Model D) (A : F 1) (d a : D) := Sat M (two d a) (Charts.entry A)

theorem foundation (i : Nat) {x : D} (g : Sat M (one x) (FiniteTarget.layers i)) :
    Interior M x Seven.table := by
  have h := (FiniteTarget.read ..).mp g
  cases i with
  | zero => exact h.1
  | succ j => exact h.1.1

theorem tail (g : Stratification.Finite.Tower M
    (fun d => Sat M (one d) (FiniteTarget.layers j)) (fun d => Interior M d Seven.table) i d₀) :
    Sequence M w f (stated M (FiniteTarget.layers j)) i d₀ := by
  induction i generalizing d₀ with
  | zero => exact (Charts.readEntry ..).mpr ⟨foundation j g,fun _ => g⟩
  | succ n h =>
    obtain ⟨p,a,t,r⟩ := g
    have nonempty : ¬ Seven.Graph.empty M.mem (f.numeral (n+1)).val :=
      fun u => u _ (f.follows (f.numeral n)).1
    exact ⟨(Charts.readEntry ..).mpr ⟨p,fun e => (nonempty e).elim⟩,p.trans,a,t,h r⟩

theorem atTail (g : TrueIn M (Tails.demand (FiniteTarget.layers j) i)) :
    Sat M (one (f.numeral i).val) (Tails.gate (FiniteTarget.matrix j)) := by
  obtain ⟨d,h⟩ := (Tails.meaning ..).mp g
  exact (Tails.gate_read _ f.ext _).mpr (packed f (tail f h))

end Stratification.FiniteBounds.Series
