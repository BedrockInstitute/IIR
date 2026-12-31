module

public import IIR.Calibration.FourSentences
public import IIR.Effective.Checking

@[expose] public section

set_option autoImplicit false

/-!
# Effective transfer on finite certificates

An input with the wrong conclusion is rejected. For a valid input the
search for an output is total. This is a general recursive translation.
No primitive-recursive or feasible bound on the search is claimed.
-/
namespace IIR.Effective
open SetLogic (PR)
open SetLogic.Code (Tree)

def upward (q : PR 2) (c : Tree) (h : termProof q c = true) :
    {b : Tree // setProof q b = true} :=
  search (setProof q) (everySet (Calibration.toExternal (correct q c h)))

def downward (q : PR 2) (b : Tree) (h : setProof q b = true) :
    {c : Tree // termProof q c = true} :=
  search (termProof q) (complete q (Calibration.toIIR (validSet h)))

def toSet (q : PR 2) (c : Tree) : Option Tree :=
  if h : termProof q c = true then some (upward q c h).val else none

def toType (q : PR 2) (b : Tree) : Option Tree :=
  if h : setProof q b = true then some (downward q b h).val else none

theorem forward (q : PR 2) (c : Tree) :
    termProof q c = true ↔ ∃ b, toSet q c = some b ∧ setProof q b = true := by
  unfold toSet
  split
  · rename_i h
    exact ⟨fun _ => ⟨_,rfl,(upward q c h).property⟩,fun _ => h⟩
  · rename_i h
    exact ⟨fun e => False.elim (h e),fun ⟨_,e,_⟩ => by contradiction⟩

theorem backward (q : PR 2) (b : Tree) :
    setProof q b = true ↔ ∃ c, toType q b = some c ∧ termProof q c = true := by
  unfold toType
  split
  · rename_i h
    exact ⟨fun _ => ⟨_,rfl,(downward q b h).property⟩,fun _ => h⟩
  · rename_i h
    exact ⟨fun e => False.elim (h e),fun ⟨_,e,_⟩ => by contradiction⟩

end IIR.Effective

/-!
# A proof compiler for the reduced four-sentence theories

The first field of the certificate records the external height. In the
body every nonlogical leaf is selected by a tag from zero to three.
Proof search is justified by the corresponding transfer theorem.
-/
namespace IIR.Effective.Finite
open SetLogic SetLogic.Code
open RecursiveMahlo MahloDomains

def axiomAt (i : Nat) : Reader (Three.Four i)
  | .lit 0 => some ⟨ext, .base .extensional⟩
  | .lit 1 => some ⟨Three.regular, .base .foundation⟩
  | .lit 2 => some ⟨Three.together, .base .joint⟩
  | .lit 3 => some ⟨demand i Fstar, .demand⟩
  | _ => none

theorem full (i : Nat) : Full (axiomAt i) := by
  intro c h
  cases h with
  | base a =>
    cases a with
    | extensional => exact ⟨.lit 0,rfl⟩
    | foundation => exact ⟨.lit 1,rfl⟩
    | joint => exact ⟨.lit 2,rfl⟩
  | demand => exact ⟨.lit 3,rfl⟩

def certificate (C : F 0) : Tree → Bool
  | .fork (.lit n) d => check (axiomAt n) d [C]
  | _ => false

theorem meaning (C : F 0) :
    (∃ c, certificate C c = true) ↔ ∃ i, Provable (Three.Four i) C := by
  constructor
  · rintro ⟨b,h⟩
    cases b with
    | lit => contradiction
    | fork u d =>
      cases u with
      | fork => contradiction
      | lit n => exact ⟨n,Code.sound (axiomAt n) d [C] h⟩
  · rintro ⟨i,p⟩
    obtain ⟨d,e⟩ := Code.complete _ (full i) p
    exact ⟨.fork (.lit i) d,e⟩

def Matches (A : Expr) (C : F 0) :=
  (∃ t, IIR.Deriv (.has [] t A)) ↔ ∃ i, Provable (Three.Four i) C

theorem accessibility (q : PR 2) : Matches (AccAll q) (PR.WF q) :=
  (Calibration.sameCode q).trans (Three.sameFloor q)

variable {A : Expr} {C : F 0}

theorem conversion (e : Matches A C) :
    (∃ t, checkTerm A t = true) ↔ ∃ d, certificate C d = true :=
  (inhabited A).trans (e.trans (meaning C).symm)

def send (e : Matches A C) (c : Tree) : Option Tree :=
  if h : checkTerm A c = true then some (search _ ((conversion e).mp ⟨c,h⟩)).val
  else none

def receive (e : Matches A C) (c : Tree) : Option Tree :=
  if h : certificate C c = true then some (search _ ((conversion e).mpr ⟨c,h⟩)).val
  else none

theorem success (e : Matches A C) (c : Tree) :
    (checkTerm A c = true ↔ ∃ d, send e c = some d ∧ certificate C d = true) ∧
    (certificate C c = true ↔ ∃ d, receive e c = some d ∧ checkTerm A d = true) := by
  constructor
  · unfold send
    split
    · rename_i h
      exact ⟨fun _ => ⟨_,rfl,(search _ ((conversion e).mp ⟨c,h⟩)).property⟩, fun _ => h⟩
    · rename_i h
      exact ⟨fun r => False.elim (h r), fun ⟨_,a,_⟩ => by contradiction⟩
  · unfold receive
    split
    · rename_i h
      exact ⟨fun _ => ⟨_,rfl,(search _ ((conversion e).mpr ⟨c,h⟩)).property⟩, fun _ => h⟩
    · rename_i h
      exact ⟨fun r => False.elim (h r), fun ⟨_,a,_⟩ => by contradiction⟩

end IIR.Effective.Finite
