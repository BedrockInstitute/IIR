module

public import IIR.Judgments.OpenRules
public import IIR.Induction.ClosedQueries
public import IIR.Trees.Elimination
public import IIR.Semantics.Stability

@[expose] public section

set_option autoImplicit false

/-! F is the actual signature fold, with its output family as motive. -/
namespace Annotated.Write.Params
open GeneralIIR.Builder
variable (p : Params)

def foldOutput (T v : Term) : Term :=
  match p.r.shape with
  | .plain =>
    (Plain.Algebra.sample ⟨p.r.i,p.r.j⟩).outputProgram.methods.fold.code ((((),p.O),T),v)
  | .indexed k =>
    (Indexed.Algebra.sample ⟨p.r.i,p.r.j,k⟩).outputProgram.methods.fold.code (((((),p.I),p.O),T),v)

def give (T v S z : Term) := p.shapeType T v S z ⟶ p.output z

def F (T v S : Term) : Term :=
  let W := U (max p.r.data p.r.j)
  let body := fn p.sig W (fun u => p.bindIx (p.give T v u))
  app p.sig (fun u => val p.sig W body u) (p.foldOutput T v) S

def evaluate (T v S z t : Term) :=
  val (p.shapeType T v S z) (p.output z) (p.atIx (p.give T v S) (p.F T v S) z) t

def endingValue (y o z t : Term) : Term :=
  match p.r.shape with
  | .plain => o
  | .indexed k =>
    let A := ident k p.I y z
    let c := SumTy.mk k p.r.i A (fn A (U p.r.i) (fun _ => unit p.r.i))
    transport k p.r.j p.I p.O y z (c.fst t) o

end Annotated.Write.Params

/-!
No choice of a global family of type-formation derivations is needed
to state the question about the intrinsic syntax. Each valid presentation
of the target, or any one judgementally equal to it, has the same answer.
-/
namespace Annotated.Wrap
open IIR.RecursiveMahlo
open SetLogic (PR)
open GeneralIIR (Con Ty Tm)
attribute [local instance] Model.book Model.trees

abbrev ClosedType := Ty (Con.nil Model.book.display) 0

def Intrinsic (q : PR 2) : Prop :=
  ∃ A : ClosedType, A.code = AccAll q ∧ Nonempty (Tm A)

theorem displayed (q : PR 2) : ∃ A : ClosedType, A.code = AccAll q := by
  obtain ⟨h⟩ := Script.Arithmetic.wellFormed q
  exact ⟨⟨_,h⟩,rfl⟩

theorem atRepresentative {A : ClosedType} {q : PR 2} (e : A.code = AccAll q) :
    Nonempty (Tm A) ↔ Model.Derives (AccAll q) := by
  rw [← e]
  exact ⟨fun ⟨u⟩ => ⟨u.code,⟨u.formed⟩⟩,fun ⟨u,⟨p⟩⟩ => ⟨⟨u,p⟩⟩⟩

theorem translate (q : PR 2) :
    Intrinsic q ↔ Model.Derives (AccAll q) := by
  constructor
  · exact fun ⟨_,e,h⟩ => (atRepresentative e).mp h
  · obtain ⟨A,e⟩ := displayed q
    exact fun h => ⟨A,e,(atRepresentative e).mpr h⟩

theorem intrinsicSurface (q : PR 2) :
    Intrinsic q ↔ ∃ t, Nonempty (GeneralIIR.Surface GeneralIIR.Builder.standard (.has [] t (AccAll q))) :=
  (translate q).trans (GeneralIIR.Builder.closed _).symm

theorem allRepresentatives (q : PR 2) : Intrinsic q ↔
    ∀ A B : ClosedType, A.code = AccAll q → A.Path B → Nonempty (Tm B) := by
  constructor
  · intro h A B e p
    obtain ⟨u⟩ := (atRepresentative e).mpr ((translate q).mp h)
    exact ⟨u.cast p⟩
  · intro h
    obtain ⟨A,e⟩ := displayed q
    exact ⟨A,e,h A A e A.formed⟩

theorem forget (q : PR 2) :
    (∃ t, Nonempty (GeneralIIR.Surface GeneralIIR.Builder.standard (.has [] t (AccAll q)))) →
    IIR.Proves q := by
  intro p
  obtain ⟨t,⟨h⟩⟩ := (GeneralIIR.Builder.closed _).mp p
  refine ⟨t.erase,?_⟩
  rw [← eraseAccAll]
  exact h.erase GeneralIIR.Builder.faithful

end Annotated.Wrap

/-! Erasing a typed closed query preserves its program. -/
namespace Annotated.Comparison
open IIR.RecursiveMahlo
open SetLogic (PR)
open Wrap (Intrinsic)

theorem upper {q : PR 2} (p : Intrinsic q) : SetLogic.Provable external (PR.WF q) :=
  GeneralIIR.rawUpper (Wrap.forget q ((Wrap.intrinsicSurface q).mp p))

end Annotated.Comparison

namespace IIR.Calibration
open SetLogic RecursiveMahlo

theorem toExternal {q : PR 2} (p : Proves q) : Provable external (PR.WF q) :=
  GeneralIIR.rawUpper p

end IIR.Calibration
