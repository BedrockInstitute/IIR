module

public import IIR.Constructors.IndexedReduction
public import IIR.Constructors.OrdinaryAction

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 1000000

/-! Instantiating the marked eliminator at an open task. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

namespace Task

abbrev prev (b : Includes H Elimination) : Includes H Outputs := fun d => (b d).toOutputs

def place (t : Task E r l) (b : Includes H Elimination) :=
  (t.A.p.instantiate (prev b)).snoc (problem r) t.A.S

def locate (t : Task E r l) (b : Includes H Elimination) :=
  (t.place b).snoc (predicateAt r l) t.P

theorem restored (t : Task E r l) (b : Includes H Elimination) :
    (duty r l).over (t.locate b) = t := rfl

def useSig (t : Task E r l) (b : Includes H Elimination) :=
  let f := t.A.p.use (prev b) (decl r l) (.elim r.cfg l) (fun d => (b d).reduce r l)
  (t.A.p.instantiate (prev b)).apply (problem r) (taskType r l) f t.A.S

def usePred (t : Task E r l) (b : Includes H Elimination) :=
  (t.place b).apply (predicateAt r l) (duty r l).conclusion (t.useSig b) t.P

end Task
end GeneralIIR.Builder.Plain

/-! Spelling the full marked algebra in the four input words, the
signature, and the motive. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section Words
variable {l : Nat}

def DecoderData.construct (p : DecoderData r) (S : Word) : Word :=
  let g := Indexed.appCode ((introTy r).code ()) (cst (.intro r.cfg)) p.O
  Indexed.appCode ((introBody r).code ((),p.O)) g S

def DecoderData.build (p : DecoderData r) (S t : Word) : Word :=
  atArg (p.input S) p.X (p.construct S) t

def DecoderData.atPred (p : DecoderData r) (l : Nat) (P t : Word) : Word := atArg p.X (U l) P t

def DecoderData.cell (p : DecoderData r) (l : Nat) (P S t : Word) : Word :=
  fn (p.hyp l P S t) (p.atPred l P (p.build S t))

def DecoderData.proof (p : DecoderData r) (l : Nat) (P S : Word) : Word :=
  pi (p.input S ) (p.cell l P S )
theorem Instance.buildWords (a : Instance E r) (x : X) :
    a.build.code x = (a.q.ink x).construct (a.S.code x) := rfl

theorem Instance.makeWords (a : Instance E r) (t : Value a.input) (x : X) :
    (a.make t).code x = (a.q.ink x).build (a.S.code x) (t.code x) := by
  unfold DecoderData.build
  rw [←a.buildWords x]
  rfl

theorem Pred.testWords (m : Pred E r l)
    (v : Value m.q.D.x.el) (x : X) :
    (m.atData v).code x = (m.q.ink x).atPred l (m.f.code x) (v.code x) := rfl

namespace Task

theorem stepWords (t : Task E r l) (v : Value t.A.input) (x : X) :
    (t.method v).code x = (t.A.q.ink x).cell l (t.P.code x) (t.A.S.code x)
      (v.code x) := by
  change fn ((t.m.hyp t.A.S v).code x) ((t.m.atData (t.A.make v)).code x) = _
  erw [t.m.hypWords t.A.S v x,t.m.testWords (t.A.make v) x,t.A.makeWords v x]
  rfl

theorem allWords (t : Task E r l) (x : X) :
    (t.algebra ).code x = (t.A.q.ink x).proof l (t.P.code x) (t.A.S.code x) := by
  let I := t.A.input
  have e : (fun u => t.tail |>.code (x,u)) =
      (t.A.q.ink x).cell l (t.P.code x) (t.A.S.code x) :=
    funext fun u => (t.up I).stepWords I.var (x,u)
  unfold DecoderData.proof
  erw [←e,←t.A.q.inkInput t.A.S x]
  rfl

end Task
end GeneralIIR.Builder.Plain

/-! Consuming the method and applying the resulting section. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

namespace Task

theorem across (t : Task F r l) (s : Bridge E F) (x : X) :
    t.algebra.code (s.fn x) = (t.over s).algebra.code x := by
  rw [allWords,allWords]
  rfl

theorem relabel (t : Task E r l) (b : Includes H Elimination) (x : X) :
    (duty r l).algebra.code ((t.locate b).fn x) = t.algebra.code x := by
  rw [across,restored]

def execute (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra) :
    Value t.m.success :=
  let u := t.locate b
  let d := duty r l
  let w := h.retype (d.algebra.over u) (fun x => (t.relabel b x).symm)
  (d.algebra.over u).call (d.m.success.over u) (t.usePred b) w

def action (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra) :
    Action E r l := ⟨t.m,t.execute b h⟩

def result (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (x : Value t.A.input) :
    Value (t.m.atData (t.A.make x)) :=
  t.m.applySection (t.execute b h) (t.A.make x)

def recovered (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (x : Value t.A.input) :
    Value (t.m.hyp t.A.S x) :=
  ((t.action b h).get t.A.S x).cast (t.m.agree t.A.S x)

def expected (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (x : Value t.A.input) :
    Value (t.m.atData (t.A.make x)) :=
  (t.m.hyp t.A.S x).call (t.m.atData (t.A.make x))
    (t.response h x) (t.recovered b h x)

def rule (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (x : Value t.A.input) : Clause E l :=
  ⟨t.m.atData (t.A.make x),t.result b h x,t.expected b h x⟩

end Task
end GeneralIIR.Builder.Plain

/-! The final primitive judgment. Its signature remains an arbitrary
variable and can never be scrutinized in constructing this clause. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

namespace Task

def liftMethod (t : Task F r l) (f : Bridge E F) (h : Value t.algebra) :
    Value (t.over f).algebra :=
  (h.over f).retype _ (t.across f)

def conditions (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra) :=
  let B := t.A.input
  let s := B.drop.asBridge
  B.close ((t.up B).rule (fun u => b u) (t.liftMethod s h) B.var)

def law (t : Task E r l) (b : Includes H Elimination) :=
  let B := t.algebra
  let v := B.var.retype (t.up B).algebra (t.across B.drop.asBridge)
  B.close ((t.up B).conditions b v)

end Task

abbrev paid : Includes Elimination Outputs := Elimination.toOutputs

def scopeAt (r : Rank) :=
  (formal Elimination r).sig (CoreSig (previous (readyData paid)))

def SAt (r : Rank) : Instance (scopeAt r).bind r :=
  ⟨(formal Elimination r).up (scopeAt r),readyData paid,(scopeAt r).var⟩

def propAt (r : Rank) (l : Nat) := (SAt r).q.predicate l

def subject (r : Rank) (l : Nat) : Task (propAt r l).bind r l :=
  ⟨(SAt r).up (propAt r l),(propAt r l).var⟩

def finalLaw (r : Rank) (l : Nat) :=
  quantify Elimination r ((scopeAt r).close ((propAt r l).close ((subject r l).law id)))

structure Complete (d : Display) : Prop extends Elimination d where
  compute (r : Rank) (l : Nat) : (finalLaw r l).claim (.elim r.cfg l) d

theorem exactFinal (r : Rank) (l : Nat) :
    ((finalLaw r l).ty.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).ty ∧
    ((finalLaw r l).lhs.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).lhs ∧
    ((finalLaw r l).rhs.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).rhs :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Builder.Plain

/-! The complete display. Before a clause is enabled its two sides have
already been checked using a shorter list of rules. -/
namespace GeneralIIR.Builder

def tail : Catalogue where
  types
    | .fam ⟨.plain,i,j⟩ => (Plain.famTy ⟨i,j⟩).entry
    | .fam ⟨.indexed k,i,j⟩ => (Indexed.famTy ⟨i,j,k⟩).entry
    | .out ⟨.plain,i,j⟩ => (Plain.outTy ⟨i,j⟩).entry
    | .out ⟨.indexed k,i,j⟩ => (Indexed.outTy ⟨i,j,k⟩).entry
    | .intro ⟨.plain,i,j⟩ => (Plain.introTy ⟨i,j⟩).entry
    | .intro ⟨.indexed k,i,j⟩ => (Indexed.introTy ⟨i,j,k⟩).entry
    | .elim ⟨.plain,i,j⟩ l => (Plain.elimType ⟨i,j⟩ l).entry
    | .elim ⟨.indexed k,i,j⟩ l => (Indexed.elimType ⟨i,j,k⟩ l).entry
    | s => emptyExtension.types s
  laws
    | .out ⟨.plain,i,j⟩ => (Plain.outputLaw ⟨i,j⟩).equation
    | .out ⟨.indexed k,i,j⟩ => (Indexed.outputLaw ⟨i,j,k⟩).equation
    | .elim ⟨.plain,i,j⟩ l => (Plain.finalLaw ⟨i,j⟩ l).equation
    | .elim ⟨.indexed k,i,j⟩ l => (Indexed.finalLaw ⟨i,j,k⟩ l).equation
    | r => emptyExtension.laws r

def finished := leading tail

theorem basic : Plain.Complete finished.display where
  toCore := hasCore tail
  declared _ := ⟨rfl,rfl⟩
  decoded _ := ⟨rfl,rfl⟩
  build _ := ⟨rfl,rfl⟩
  actionEq _ := ⟨rfl,rfl,rfl⟩
  reduce _ _ := ⟨rfl,rfl⟩
  compute _ _ := ⟨rfl,rfl,rfl⟩

theorem general : Indexed.Complete finished.display where
  toCore := hasCore tail
  declared _ := ⟨rfl,rfl⟩
  decoded _ := ⟨rfl,rfl⟩
  build _ := ⟨rfl,rfl⟩
  actionEq _ := ⟨rfl,rfl,rfl⟩
  reduce _ _ := ⟨rfl,rfl⟩
  compute _ _ := ⟨rfl,rfl,rfl⟩

theorem ready : finished.Ready := by
  apply leadingReady
  · intro s h e
    cases s <;> first | (cases h; done) | skip
    all_goals cases ‹IIR.Levels›
    all_goals cases ‹IIR.Shape›
    all_goals first | (cases e; done) | skip
    all_goals first
      | exact basic.toCore
      | exact basic.toFamilies
      | exact general.toFamilies
      | exact basic.toReading
      | exact general.toReading
      | exact basic.toOutputs
      | exact general.toOutputs
  · intro c h e
    cases c <;> first | (cases h; done) | skip
    all_goals cases ‹IIR.Levels›
    all_goals cases ‹IIR.Shape›
    all_goals first | (cases e; done) | skip
    all_goals first
      | exact basic.toConstructors
      | exact general.toConstructors
      | exact basic.toElimination
      | exact general.toElimination

noncomputable def legal : Legal finished.display := ready.legal

end GeneralIIR.Builder

/-! No judgement is checked by erasing annotations. This comparison
only takes place after assembly of all declarations and both sides. -/
namespace GeneralIIR.Builder

theorem faithful : Matches finished.display := by
  apply leadingMatches
  · intro s h e
    cases s <;> first | (cases h; done) | skip
    case fam r =>
      rcases r with ⟨_|k,i,j⟩
      · exact (Plain.exactData ⟨i,j⟩).1
      · exact (Indexed.exactData ⟨i,j,k⟩).1
    case intro r =>
      rcases r with ⟨_|k,i,j⟩
      · exact Plain.exactIntro ⟨i,j⟩
      · exact Indexed.exactIntro ⟨i,j,k⟩
    case out r =>
      rcases r with ⟨_|k,i,j⟩
      · exact (Plain.exactData ⟨i,j⟩).2
      · exact (Indexed.exactData ⟨i,j,k⟩).2
    case elim r l =>
      rcases r with ⟨_|k,i,j⟩
      · exact Plain.exactElim ⟨i,j⟩ l
      · exact Indexed.exactElim ⟨i,j,k⟩ l
    all_goals cases ‹IIR.Levels›
    all_goals cases ‹IIR.Shape› <;> cases e
  · intro s h e
    cases s <;> first | (cases h; done) | skip
    case out r =>
      rcases r with ⟨_|k,i,j⟩
      · exact Plain.exactOutput ⟨i,j⟩
      · exact Indexed.exactOutput ⟨i,j,k⟩
    case elim r l =>
      rcases r with ⟨_|k,i,j⟩
      · exact Plain.exactFinal ⟨i,j⟩ l
      · exact Indexed.exactFinal ⟨i,j,k⟩ l
    all_goals cases ‹IIR.Levels›
    all_goals cases ‹IIR.Shape› <;> cases e

theorem checked :
    (∀ s, Section.Check finished.display (.ty [] (finished.display.type s) (finished.display.level s))) ∧
    (∀ c, Nonempty (Side finished.display c)) ∧ Matches finished.display :=
  ⟨ready.declaration,ready.computation,faithful⟩

end GeneralIIR.Builder
