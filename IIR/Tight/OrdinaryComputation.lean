module

public import IIR.Tight.OrdinaryHypotheses

@[expose] public section

set_option autoImplicit false

/-! Explicit labels of the dependent signature fold. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section Words
variable {l k : Nat} [Fits l] [Fits (l+1)]

namespace DecoderData

def place (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) : Word :=
  let c := U (max r.data (r.ih l))
  atArg p.sig c (lam p.sig (fun _ => c) (p.all l P)) S

def sectionFold (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g : Word) : Word :=
  (Action.sample r l).program.methods.fold.code ((((((),p.O),p.X),p.v),P),g)

def program (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g S : Word) : Word :=
  ap p.sig (p.place l P) (p.sectionFold l P g) S

def serve (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S f t : Word) : Word :=
  ap (p.input S) (p.hyp l P S) f t

def output (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g S t : Word) : Word :=
  p.serve l P S (p.program l P g S) t
end DecoderData

namespace Action

theorem feedWords (a : Action E r l) (S : Value a.q.sig) (f : Value (a.target.expect S))
    (t : Value (a.q.input S)) (x : X) :
    (a.feed S f t).code x =
    (a.q.ink x).serve l (a.m.f.code x) (S.code x) (f.code x) (t.code x) := rfl

theorem mapWords (a : Action E r l) (S : Value a.q.sig) (x : X) :
    (a.applyTo S).code x =
    (a.q.ink x).program l (a.m.f.code x) (a.g.code x) (S.code x) := rfl

theorem outputWords (a : Action E r l) (S : Value a.q.sig)
    (t : Value (a.q.input S)) (x : X) :
    (a.get S t).code x = (a.q.ink x).output l (a.m.f.code x) (a.g.code x)
      (S.code x) (t.code x) := by
  unfold get DecoderData.output
  rw [feedWords,mapWords]

end Action
end GeneralIIR.Tight.Builder.Plain

/-! Instantiating the marked eliminator at an open task. -/
namespace GeneralIIR.Tight.Builder.Plain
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
end GeneralIIR.Tight.Builder.Plain

/-! Spelling the full marked algebra in the four input words, the
signature, and the motive. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

open GeneralIIR.Section Words
variable {l : Nat} [Fits l] [Fits (l+1)]

def DecoderData.construct (p : DecoderData r) (S : Word) : Word :=
  let g := Indexed.appCode ((introTy r).code ()) (cst (.intro r.cfg)) p.O
  Indexed.appCode ((introBody r).code ((),p.O)) g S

def DecoderData.build (p : DecoderData r) (S t : Word) : Word :=
  atArg (p.input S) p.X (p.construct S) t

def DecoderData.atPred (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P t : Word) : Word := atArg p.X (U l) P t

def DecoderData.cell (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S t : Word) : Word :=
  fn (p.hyp l P S t) (p.atPred l P (p.build S t))

def DecoderData.proof (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) : Word :=
  pi (p.input S ) (p.cell l P S )
theorem Instance.buildWords (a : Instance E r) (x : X) :
    a.build.code x = (a.q.ink x).construct (a.S.code x) := rfl

theorem Instance.makeWords (a : Instance E r) (t : Value a.input) (x : X) :
    (a.make t).code x = (a.q.ink x).build (a.S.code x) (t.code x) := by
  unfold DecoderData.build
  rw [←a.buildWords x]
  rfl

omit [Permit r.cfg] in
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
end GeneralIIR.Tight.Builder.Plain

/-! Consuming the method and applying the resulting section. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

variable {l : Nat} [Fits l] [Fits (l+1)]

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
end GeneralIIR.Tight.Builder.Plain

/-! The final primitive judgment. Its signature remains an arbitrary
variable and can never be scrutinized in constructing this clause. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

variable {l : Nat} [Fits l] [Fits (l+1)]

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

theorem exactFinal (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    ((finalLaw r l).ty.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).ty ∧
    ((finalLaw r l).lhs.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).lhs ∧
    ((finalLaw r l).rhs.code () []).erase = IIR.Write.run (IIR.Write.elimEq r.cfg l).rhs :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder.Plain

/-! Specialization of the eliminator equation under an arbitrary substitution. -/
namespace GeneralIIR.Tight.Builder.Plain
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
  let B := q.A.input
  let s := B.drop.asBridge
  fun b : Includes J Elimination =>
    (q.up B).rule b (q.liftMethod s d.seeded) B.var

def load (d : Task F r l) (u : Bridge E F) (m : Value (d.algebra.over u))
    (x : Value (d.A.input.over u)) :=
  let q := d.up d.algebra
  (u.snoc d.algebra m).snoc q.A.input x

theorem select (d : Task F r l) (b : Includes J Elimination)
    (u : Bridge E F) (w : ((d.law b).over u).holds) (m : Value (d.algebra.over u))
    (x : Value (d.A.input.over u)) :
    ((d.line b).over (d.load u m x)).holds := by
  let V := d.algebra
  let q := d.up V
  let k := u.snoc V m
  have h : ((q.conditions b d.seeded).over k).holds := u.feed V (q.conditions b d.seeded) m w
  intro d₀ a
  exact k.feed q.A.input (d.line b) x h a

end Task
end GeneralIIR.Tight.Builder.Plain

/-! Equality of the full marked words before any binders are closed. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
variable {H : Requirement} {J : GeneralIIR.Builder.Requirement} {X : Type} {i j k l : Nat}
  {E : Stage H X} {F : GeneralIIR.Builder.Stage J X}

structure Agrees (a : GeneralIIR.Builder.Clause F k) (b : Clause E l) : Prop where
  type : a.ty.code = b.ty.code
  left : a.lhs.code = b.lhs.code
  right : a.rhs.code = b.rhs.code

theorem link {A : GeneralIIR.Builder.TypeAt F i} {B : TypeAt E j}
    {a : GeneralIIR.Builder.Clause A.bind k} {b : Clause B.bind l}
    (q : A.code = B.code) (p : Agrees a b) : Agrees (A.close a) (B.close b) := by
  constructor
  · change GeneralIIR.Section.prod A.code a.ty.code = GeneralIIR.Section.prod B.code b.ty.code
    rw [q,p.type]
  · change GeneralIIR.Section.abs A.code a.ty.code a.lhs.code =
      GeneralIIR.Section.abs B.code b.ty.code b.lhs.code
    rw [q,p.type,p.left]
  · change GeneralIIR.Section.abs A.code a.ty.code a.rhs.code =
      GeneralIIR.Section.abs B.code b.ty.code b.rhs.code
    rw [q,p.type,p.right]

theorem toClaim {a : GeneralIIR.Builder.Clause (GeneralIIR.Builder.root J) k}
    {b : Clause (root H) l} {d : Display} {r : IIR.Rule}
    (e : Agrees a b) (h : a.claim r d) (p : (frame d).Permits (.inr r)) :
    b.claim r d := by
  refine ⟨?_,p⟩
  change d.lawType r = a.ty.code () [] ∧ d.lhs r = a.lhs.code () [] ∧
    d.rhs r = a.rhs.code () [] at h
  rw [e.type,e.left,e.right] at h
  exact h

end GeneralIIR.Tight.Builder
