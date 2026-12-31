module

public import IIR.Tight.IndexedHypotheses

@[expose] public section

set_option autoImplicit false

/-! Explicit labels of the dependent signature fold. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section Words
variable {l k : Nat} [Fits l] [Fits (l+1)]

namespace DecoderData

def place (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) : Word :=
  let c := U (max r.data (r.ih l))
  atArg p.sig c (lam p.sig (fun _ => c) (p.all l P)) S

def sectionFold (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g : Word) : Word :=
  (Action.sample r l).program.methods.fold.code (((((((),p.I),p.O),p.X),p.v),P),g)

def program (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g S : Word) : Word :=
  ap p.sig (p.place l P) (p.sectionFold l P g) S

def serve (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S f z t : Word) : Word :=
  let h := ap p.I (p.method l P S) f z
  ap (p.input S z) (p.hyp l P S z) h t

def output (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g S z t : Word) : Word :=
  p.serve l P S (p.program l P g S) z t
end DecoderData

namespace Action

theorem feedWords (a : Action E r l) (S : Value a.q.sig) (f : Value (a.target.expect S))
    (z : Value a.q.p.I) (t : Value (a.q.input S z)) (x : X) :
    (a.feed S f z t).code x =
    (a.q.ink x).serve l (a.m.f.code x) (S.code x) (f.code x) (z.code x) (t.code x) := rfl

theorem mapWords (a : Action E r l) (S : Value a.q.sig) (x : X) :
    (a.applyTo S).code x =
    (a.q.ink x).program l (a.m.f.code x) (a.g.code x) (S.code x) := rfl

theorem outputWords (a : Action E r l) (S : Value a.q.sig)
    (z : Value a.q.p.I) (t : Value (a.q.input S z)) (x : X) :
    (a.get S z t).code x = (a.q.ink x).output l (a.m.f.code x) (a.g.code x)
      (S.code x) (z.code x) (t.code x) := by
  unfold get DecoderData.output
  rw [feedWords,mapWords]

end Action
end GeneralIIR.Tight.Builder.Indexed

/-! Instantiating the marked eliminator at an open task. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

variable {l : Nat} [Fits l] [Fits (l+1)]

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
end GeneralIIR.Tight.Builder.Indexed

/-! Spelling the full marked algebra in the four input words, the
signature, and the motive. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

open GeneralIIR.Section Words
variable {l : Nat} [Fits l] [Fits (l+1)]

def DecoderData.construct (p : DecoderData r) (S : Word) : Word :=
  let Z := TypeAt.U (root Reading) r.k
  let B := Z.var.el.family r.j
  let h := appCode (introTy r |>.code ()) (cst (.intro r.cfg)) p.I
  let g := appCode ((B.pi (introBody r)).code ((),p.I)) h p.O
  appCode ((introBody r).code (((),p.I),p.O)) g S

def DecoderData.build (p : DecoderData r) (S z t : Word) : Word :=
  let k := ap p.I (fun b => fn (p.input S b) (p.items b)) (p.construct S) z
  atArg (p.input S z) (p.items z) k t

def DecoderData.cell (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S z t : Word) : Word :=
  fn (p.hyp l P S z t) (p.atPred l P z (p.build S z t))

def DecoderData.course (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S z : Word) : Word :=
  pi (p.input S z) (p.cell l P S z)
def DecoderData.proof (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) := pi p.I (p.course l P S)

theorem Instance.buildWords (a : Instance E r) (x : X) :
    a.build.code x = (a.q.ink x).construct (a.S.code x) := rfl

theorem Instance.makeWords (a : Instance E r) (z : Value a.p.I) (t : Value (a.input z)) (x : X) :
    (a.make z t).code x = (a.q.ink x).build (a.S.code x) (z.code x) (t.code x) := by
  unfold DecoderData.build
  rw [←a.buildWords x]
  rfl

omit [Permit r.cfg] in
theorem Pred.testWords (m : Pred E r l) (z : Value m.q.p.I)
    (v : Value (m.q.D.atIndex z)) (x : X) :
    (m.atData z v).code x = (m.q.ink x).atPred l (m.f.code x) (z.code x) (v.code x) := rfl

namespace Task

theorem stepWords (t : Task E r l) (z : Value t.A.p.I) (v : Value (t.A.input z)) (x : X) :
    (t.method z v).code x = (t.A.q.ink x).cell l (t.P.code x) (t.A.S.code x)
      (z.code x) (v.code x) := by
  change fn ((t.m.hyp t.A.S z v).code x) ((t.m.atData z (t.A.make z v)).code x) = _
  erw [t.m.hypWords t.A.S z v x,t.m.testWords z (t.A.make z v) x,t.A.makeWords z v x]
  rfl

theorem columnWords (t : Task E r l) (z : Value t.A.p.I) (x : X) :
    (t.course z).code x = (t.A.q.ink x).course l (t.P.code x) (t.A.S.code x) (z.code x) := by
  let I := t.A.input z
  have e : (fun u => t.tail z |>.code (x,u)) =
      (t.A.q.ink x).cell l (t.P.code x) (t.A.S.code x) (z.code x) :=
    funext fun u => (t.up I).stepWords (z.pull I.drop) I.var (x,u)
  unfold DecoderData.course
  erw [←e,←t.A.q.inkInput t.A.S z x]
  rfl

theorem allWords (t : Task E r l) (x : X) :
    t.algebra.code x = (t.A.q.ink x).proof l (t.P.code x) (t.A.S.code x) := by
  let I := t.A.p.I
  have e : (fun u => t.cases.code (x,u)) =
      (t.A.q.ink x).course l (t.P.code x) (t.A.S.code x) :=
    funext fun u => (t.up I).columnWords I.var (x,u)
  unfold DecoderData.proof
  rw [←e]
  rfl

end Task
end GeneralIIR.Tight.Builder.Indexed

/-! Consuming the method and applying the resulting section. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

variable {l : Nat} [Fits l] [Fits (l+1)]

namespace Task

def answerAt (t : Task E r l) (h : Value t.algebra) (z : Value t.A.p.I) :
    Value (t.course z) :=
  (t.A.p.I.cut t.cases h z).retype _ (fun x =>
    ((t.up t.A.p.I).columnWords t.A.p.I.var (x,z.code x)).trans (t.columnWords z x).symm)

def response (t : Task E r l) (h : Value t.algebra) (z : Value t.A.p.I)
    (x : Value (t.A.input z)) : Value (t.method z x) :=
  let B := t.A.input z
  (B.cut (t.tail z) (t.answerAt h z) x).retype _ (fun u =>
    ((t.up B).stepWords (z.pull B.drop) B.var (u,x.code u)).trans (t.stepWords z x u).symm)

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
    (z : Value t.A.p.I) (x : Value (t.A.input z)) :
    Value (t.m.atData z (t.A.make z x)) :=
  t.m.applySection (t.execute b h) z (t.A.make z x)

def recovered (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (x : Value (t.A.input z)) :
    Value (t.m.hyp t.A.S z x) :=
  ((t.action b h).get t.A.S z x).cast (t.m.agree t.A.S z x)

def expected (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (x : Value (t.A.input z)) :
    Value (t.m.atData z (t.A.make z x)) :=
  (t.m.hyp t.A.S z x).call (t.m.atData z (t.A.make z x))
    (t.response h z x) (t.recovered b h z x)

def rule (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (x : Value (t.A.input z)) : Clause E l :=
  ⟨t.m.atData z (t.A.make z x),t.result b h z x,t.expected b h z x⟩

end Task
end GeneralIIR.Tight.Builder.Indexed

/-! The final primitive judgment. Its signature remains an arbitrary
variable and can never be scrutinized in constructing this clause. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

variable {l : Nat} [Fits l] [Fits (l+1)]

namespace Task

def liftMethod (t : Task F r l) (f : Bridge E F) (h : Value t.algebra) :
    Value (t.over f).algebra :=
  (h.over f).retype _ (t.across f)

def inner (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) :=
  let B := t.A.input z
  let s := B.drop.asBridge
  B.close ((t.up B).rule (fun u => b u) (t.liftMethod s h) (z.pull B.drop) B.var)

def conditions (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra) :=
  let I := t.A.p.I
  I.close ((t.up I).inner (fun u => b u) (t.liftMethod I.drop.asBridge h) I.var)

def law (t : Task E r l) (b : Includes H Elimination) :=
  let B := t.algebra
  let v := B.var.retype (t.up B).algebra (t.across B.drop.asBridge)
  B.close ((t.up B).conditions b v)

end Task

abbrev paid : Includes Elimination Outputs := Elimination.toOutputs

def scopeAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  (formal Elimination r).sig (CoreSig (previous (readyData paid)))

def SAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] : Instance (scopeAt r).bind r :=
  ⟨(formal Elimination r).up (scopeAt r),readyData paid,(scopeAt r).var⟩

def propAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := (SAt r).q.predicate l

def subject (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] : Task (propAt r l).bind r l :=
  ⟨(SAt r).up (propAt r l),(propAt r l).var⟩

def finalLaw (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :=
  quantify Elimination r ((scopeAt r).close ((propAt r l).close ((subject r l).law id)))

structure Complete (d : Display) : Prop extends Elimination d where
  compute (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] : (finalLaw r l).claim (.elim r.cfg l) d

set_option maxHeartbeats 1250000 in
theorem exactFinal (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    ((finalLaw r l).ty.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).ty ∧
    ((finalLaw r l).lhs.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).lhs ∧
    ((finalLaw r l).rhs.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).rhs :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder.Indexed

/-! Specialization of the eliminator equation under an arbitrary substitution. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

set_option maxHeartbeats 950000
variable {l : Nat} [Fits l] [Fits (l+1)]

namespace Task

def fills (t : Task E r l) (b : Includes H Elimination) :=
  ((t.A.p.instantiate b).snoc (scopeAt r) t.A.S).snoc (propAt r l) t.P

theorem openFinal (t : Task E r l) (b : Includes H Elimination) (h : Includes H Complete) :
    (((subject r l).law id).over (t.fills b)).holds := by
  let c := (propAt r l).close ((subject r l).law id)
  have v : (((scopeAt r).close c).over (t.A.p.instantiate b)).holds :=
    t.A.p.openLaw b _ (.elim r.cfg l) (fun p => (h p).compute r l)
  have w : (c.over ((t.A.p.instantiate b).snoc (scopeAt r) t.A.S)).holds := (t.A.p.instantiate b).feed (scopeAt r) c t.A.S v
  intro d a
  exact ((t.A.p.instantiate b).snoc (scopeAt r) t.A.S).feed
    (propAt r l) ((subject r l).law id) t.P w a

def seeded (d : Task F r l) : Value (d.up d.algebra).algebra :=
  d.algebra.var.retype _ (d.across d.algebra.drop.asBridge)

def line (d : Task F r l) :=
  let q := d.up d.algebra
  let I := q.A.p.I
  let e := q.up I
  let j := q.liftMethod I.drop.asBridge d.seeded
  let B := e.A.input I.var
  let s := B.drop.asBridge
  fun b : Includes J Elimination =>
    (e.up B).rule b (e.liftMethod s j) (I.var.pull B.drop) B.var

def load (d : Task F r l) (u : Bridge E F) (m : Value (d.algebra.over u))
    (z : Value (d.A.p.I.over u)) (x : Value ((d.over u).A.input z)) :=
  let q := d.up d.algebra
  let I := q.A.p.I
  let e := q.up I
  let B := e.A.input I.var
  (((u.snoc d.algebra m).snoc I z).snoc B x)

theorem select (d : Task F r l) (b : Includes J Elimination)
    (u : Bridge E F) (w : ((d.law b).over u).holds) (m : Value (d.algebra.over u))
    (z : Value (d.A.p.I.over u)) (x : Value ((d.over u).A.input z)) :
    ((d.line b).over (d.load u m z x)).holds := by
  let V := d.algebra
  let q := d.up V
  let k := u.snoc V m
  have h : ((q.conditions b d.seeded).over k).holds := u.feed V (q.conditions b d.seeded) m w
  let I := q.A.p.I
  let e := q.up I
  let B := e.A.input I.var
  have p : ((B.close (d.line b)).over (k.snoc I z)).holds := k.feed I _ z h
  intro d₀ a
  exact (k.snoc I z).feed B (d.line b) x p a

end Task
end GeneralIIR.Tight.Builder.Indexed
