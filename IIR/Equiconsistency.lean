import IIR.Exact

/-!
Equiconsistency at the original judgments.

The constant-zero code represents the relation that relates every pair.
Its accessibility principle implies the impossible Boolean identity.
In the set calculus, induction for this relation fails on the empty set.
-/

set_option autoImplicit false

namespace SetLogic

def Consistent (Ax : AxSet) := ¬ Deriv Ax (n := 0) []

theorem completeKP {C : F 0} (c : Pure C)
    (h : ∀ {D : Type} (M : Model D), Extensional M → KPRules M → TrueIn M C) :
    Provable KP C :=
  complete_extensional .extAx (fun _ a => a.pure) c fun M e k => h M e ((kp_rules M).mp k)

end SetLogic

namespace IIR

namespace RecursiveMahlo
open SetLogic

def leProof (B C : AxSet) := ∀ {a : F 0}, B a → Provable C a

end RecursiveMahlo

/- A derivation at the empty context can be used in any base by substitution. -/
namespace Script
open Write

abbrev fixed (t : Expr) : Obj Unit := fun _ _ => t

namespace Arithmetic
open Counting
variable {X : Type} {A : Expr} {i : Nat}

def Instantiated (a : Term) := ∃ t, Deriv (.has [] t (run a))

theorem expand {a : Term} (p : Form point (K a) i)
    (t : Deriv (.has [] A (run a))) :
    TermAt point (fixed (A.sub .nil)) (K a) := by
  constructor
  · intro Γ x h
    let k : point.link Γ x [] () .nil := ⟨h,.empty,.terminal h⟩
    exact (t.subst (point.typing k)).conv (p.sub k)
  · intro Γ x Δ y σ r
    let m := Deriv.terminal (point.valid (point.snd r))
    let n := point.typing r
    let d := Deriv.comp m n
    let w : point.link Γ x [] () (.comp .nil σ) := ⟨point.fst r,.empty,d⟩
    exact ((t.substComp m n).trans (t.subst (.unique d))).conv (p.sub w)

theorem sectionIff {a : Term} (p : Form point (K a) i) :
    Instantiated a ↔ Have point (K a) := by
  constructor
  · rintro ⟨_,u⟩
    exact given (expand p u)
  · rintro ⟨_,u⟩
    exact ⟨_,u.has (x := ()) Deriv.empty⟩

theorem liftTo {a : Term} (p : Form point (K a) i) (w : Instantiated a) (E : Base X) :
    Have E (K a) := by
  let r : Arrow E point (fun _ => ()) :=
    ⟨fun h => E.valid h,fun h => ⟨E.valid (E.fst h), E.valid (E.snd h), E.typing h⟩⟩
  exact ((sectionIff p).mp w).pull r

theorem total (q : SetLogic.PR 2) (E : Base X) : Form E (K (allPoints q)) 0 :=
  makePi (nat E) (member q (nat E).var)

namespace Transfinite
variable {E : Base X} {D : Family X} {l : Nat} {q : SetLogic.PR 2}

theorem conclusion (p : Over E D l) (w : Proves q) (g : Have E (progressive q D)) :
    Have E (prod (K ℕᵢ) D) := by
  let u := liftTo (total q point) w E
  let a := nat E
  let b := a.bind
  let f : Have b (K (allPoints q)) := u.pull a.drop
  let y := Have.atArg f (nat b) (familyOfProofs b q) a.var
  exact abstractArg a p (onProof (reindex p a.drop) (g.pull a.drop) a.var y)

end Transfinite
end Arithmetic
end Script

namespace Mahlo
open Write Script Script.Arithmetic

namespace Direct

/-- A closed proof of the identity of the two Boolean constructors. -/
def Crashes := Instantiated (ident 0 Write.bool yes no)

theorem fromLoop (p : Proves .null) : Crashes := by
  let d : Over point VTree.contradiction 0 := VTree.contraTy (nat point).bind
  have a : Have point (progressive .null VTree.contradiction) := by
    apply byStep .null d
    intro X E m n r x e
    exact examine (reindex d r) x e x (given (Script.reflexive (nat E) (start E)))
  have t := Transfinite.conclusion d p a
  exact (sectionIff (a := ident 0 Write.bool yes no) (VTree.contraTy point)).mpr
    (Have.atArg t (nat point) d (start point))

theorem everything {t : Term} {i : Nat} (h : Crashes) (a : Form point (K t) i) :
    Instantiated t := by
  obtain ⟨y,s⟩ := (sectionIff (a := ident 0 Write.bool yes no) (VTree.contraTy point)).mp h
  exact (sectionIff a).mpr (VTree.impossible (i:=0) a s)

theorem allCodes (h : Crashes) (q : SetLogic.PR 2) : Proves q :=
  everything h (total q point)

theorem criterion : Crashes ↔ Proves .null :=
  ⟨fun h => allCodes h .null, fromLoop⟩

open SetLogic
variable {T : AxSet}

theorem noEmpty (h : ¬Crashes) (t : (SetLogic.Provable T (PR.WF .null)) → Proves .null) :
    Consistent T :=
  fun p => h (fromLoop (t (.sub (by simp) p)))

theorem lowerCon (h : ¬Crashes) : Consistent RecursiveMahlo.external :=
  noEmpty h fromExternal

/-- Even the base theory refutes well-foundedness of the total relation. -/
theorem kill : Provable KP (neg (PR.WF .null)) := by
  apply completeKP (PR.pure_wf .null).dual
  intro D M e k
  rw [TrueIn,sat_neg]
  intro h
  obtain ⟨w,nat⟩ := Origin.has_natural k e
  let f : PR.Frame M w := ⟨k,e,nat⟩
  let a := f.arithmetic
  have g : Seven.Graph.empty M.mem a.zero.val := f.correct.first
  exact g a.zero.val (((PR.wf_arithmetic k e .null).mp h w f) a.zero.val
    (fun z h => (g z h).elim) (fun i p => p i (a.null _)) a.zero)

theorem safer {T : SetLogic.AxSet} (b : RecursiveMahlo.leProof KP T)
    (t : Proves .null → Provable T (PR.WF .null)) (h : Consistent T) :
    ¬Crashes := by
  intro a
  apply h
  exact .cut (PR.WF .null) (t (allCodes a .null)) (kill.replace fun _ r => b r)

open RecursiveMahlo

/-- Equiconsistency of the explicit IIR calculus and the external union. -/
theorem equalCon : (¬Crashes) ↔ Consistent external :=
  ⟨lowerCon, safer (fun r => ax_theorem ⟨0,.base r⟩) (Calibration.sameCode .null).mp⟩

#print axioms criterion
#print axioms lowerCon
#print axioms kill
#print axioms equalCon

end Direct
end Mahlo
end IIR
