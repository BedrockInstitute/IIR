module

public import IIR.Constructors.IndexedElimination

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 1000000

namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

namespace Algebra
theorem projections (q : Algebra E r) : Includes H Projections :=
  fun h => (q.rules h).pairs.toProjections
theorem pairing (q : Algebra E r) : Includes H Pairs :=
  fun h => (q.rules h).pairs.toPairs
def left (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (t : Value (q.input (q.p.arg (CoreFields q.rules) A R) )) : Value A :=
  A.first (q.argTail A R ) q.pairing ((t.cast (q.inputArg A R )).retype _ (fun _ => rfl))

def right (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (t : Value (q.input (q.p.arg (CoreFields q.rules) A R) )) :
    Value (q.input (A.call q.sig R (q.left A R t)) ) :=
  A.second (q.argTail A R ) q.projections ((t.cast (q.inputArg A R )).retype _ (fun _ => rfl))

def letter (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig))
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A R) )) : Value (q.field A) :=
  (q.field A).first (q.recTail A R ) q.pairing
    ((t.cast (q.inputRec A R )).retype _ (fun _ => rfl))

def key (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig))
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A R) )) :
    Value (q.p.outputs A) := q.values A (q.letter A R t)

def rest (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig))
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A R) )) :
    Value (q.input ((q.p.outputs A).call q.sig R (q.key A R t)) ) :=
  (q.field A).second (q.recTail A R ) q.projections
    ((t.cast (q.inputRec A R )).retype _ (fun _ => rfl))

end Algebra
end GeneralIIR.Builder.Plain

namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat}

structure Answer (E : Stage H X) (r : Rank) (l : Nat) where
  q : Algebra E r
  tail : TypeAt E l

namespace Answer

def over (m : Answer F r l) (s : Bridge E F) : Answer E r l :=
  ⟨m.q.over s,m.tail.over s⟩

def up (m : Answer E r l) {k} (a : TypeAt E k) := m.over a.drop.asBridge

def tag (m : Answer E r l) (S : Value m.q.sig) := (m.q.input S).arrow m.tail

def target (m : Answer E r l) : Target E r (max r.data l) :=
  ⟨m.q,(m.up m.q.sig).tag m.q.sig.var⟩

def feed (m : Answer E r l) (S : Value m.q.sig) (g : Value (m.target.expect S))
    (t : Value (m.q.input S)) : Value m.tail :=
  (m.q.input S).call m.tail g t

def next (m : Answer E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (u : Value A)
    (t : Value (m.q.input (A.call m.q.sig R u) )) : Value m.tail :=
  m.feed (A.call m.q.sig R u) (m.target.assume A R h u) t

def ordinary (m : Answer E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) )) : Value m.tail :=
  m.next A R h (m.q.left A R t) (m.q.right A R t)

def recursive (m : Answer E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A) R))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R) )) :
    Value m.tail :=
  m.next (m.q.p.outputs A) R h (m.q.key A R t) (m.q.rest A R t)

def close (m : Answer E r l) (S : Value m.q.sig)
    (f : Value (m.tail.pull (m.q.input S).drop)) : Value (m.target.expect S) :=
  (m.q.input S).lam f

end Answer
end GeneralIIR.Builder.Plain

/-! Binding the index and position of the two nonterminal clauses. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
namespace Answer

def argResult (m : Answer E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) :
    Value (m.target.expect (m.q.p.arg (CoreFields m.q.rules) A R)) :=
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let T := m.q.input S
  let q := m.up T
  let u := T.drop
  m.close S (q.ordinary (A.pull u) (R.pull u) (h.pull u) T.var)

def recResult (m : Answer E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A) R)) :
    Value (m.target.expect (m.q.p.recField (CoreFields m.q.rules) A R)) :=
  let S := m.q.p.recField (CoreFields m.q.rules) A R
  let T := m.q.input S
  let u := T.drop
  m.close S ((m.up T).recursive (A.pull u) (R.pull u) (h.pull u) T.var)

def argBody (m : Answer E r l) : Value m.target.ordinary.need :=
  let w := m.target
  let U := w.domains
  let R := w.choices
  let B := w.ordinary.premise
  let v := ((U.drop.comp R.drop).comp B.drop).asBridge
  (m.over v).argResult ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

def recBody (m : Answer E r l) : Value m.target.recursive.need :=
  let w := m.target
  let U := w.domains
  let R := w.responses
  let B := w.recursive.premise
  let v := ((U.drop.comp R.drop).comp B.drop).asBridge
  (m.over v).recResult ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

end Answer
namespace Algebra

def reply (q : Algebra E r) : Answer E r r.j := ⟨q,q.p.O⟩
def endReply (q : Algebra E r) (o : Value q.p.O) :
    Value (q.reply.target.expect (q.p.stop (CoreFields q.rules) o)) :=
  let S := q.p.stop (CoreFields q.rules) o
  q.reply.close S (o.pull (q.input S).drop)

def endBody (q : Algebra E r) : Value q.reply.target.endTarget :=
  (q.up q.p.O).endReply q.p.O.var

def outputProgram (q : Algebra E r) : Program E r (max r.data r.j) :=
  ⟨q.reply.target,q.endBody,q.reply.argBody,q.reply.recBody⟩

def computing (q : Algebra E r) : Value q.reply.target.motive.replies :=
  (sample r).outputProgram.methods.fold.over q.frame

def valuesAt (q : Algebra E r) (S : Value q.sig) : Value (q.reply.target.expect S) :=
  q.reply.target.receive S (q.sig.cut q.reply.target.motive.endpoint q.computing S)

def provide (q : Algebra E r) (S : Value q.sig) (t : Value (q.input S)) :
    Value q.p.O :=
  q.reply.feed S (q.valuesAt S) t

end Algebra
end GeneralIIR.Builder.Plain

/-! The first computation. Its signature argument may be neutral,
and it is not subjected to inspection by the typing argument. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

def Instance.decodeLaw (a : Instance E r) (x : Value a.input) : Clause E r.j :=
  ⟨a.p.O,a.q.decode (a.make x),a.q.provide a.S x⟩

def Instance.law (a : Instance E r) :=
  a.input.close ((a.up a.input).decodeLaw a.input.var)

def arbitrary (r : Rank) :=
  let p := formal Constructors r
  p.sig (CoreSig (previous id))

def actual (r : Rank) : Instance (arbitrary r).bind r :=
  ⟨(formal Constructors r).up (arbitrary r),id,(arbitrary r).var⟩

def outputLaw (r : Rank) :=
  quantify Constructors r ((arbitrary r).close (actual r).law)

structure Outputs (d : Display) : Prop extends Constructors d where
  actionEq (r : Rank) : (outputLaw r).claim (.out r.cfg) d

theorem exactOutput (r : Rank) :
    ((outputLaw r).ty.code () []).erase = IIR.Write.run (IIR.Write.outEq r.cfg).ty ∧
    ((outputLaw r).lhs.code () []).erase = IIR.Write.run (IIR.Write.outEq r.cfg).lhs ∧
    ((outputLaw r).rhs.code () []).erase = IIR.Write.run (IIR.Write.outEq r.cfg).rhs :=
  ⟨rfl,rfl,rfl⟩

def Instance.locate (a : Instance E r) :=
  (a.p.instantiate a.h).snoc (arbitrary r) a.S

theorem Instance.openOutput (a : Instance E r) (h : Includes H Outputs) :
    ((actual r).law.over a.locate).holds := by
  let c := (arbitrary r).close (actual r).law
  have v : (c.over (a.p.instantiate a.h)).holds :=
    a.p.openLaw a.h c (.out r.cfg) (fun p => (h p).actionEq r)
  intro d p Γ x u
  exact (a.p.instantiate a.h).feed (arbitrary r) (actual r).law a.S v p u

theorem Instance.unfoldOutput (a : Instance E r) (h : Includes H Outputs)
    (x : Value a.input) : (a.decodeLaw x).holds := by
  let d := actual r
  let B := d.input
  let c := (d.up B).decodeLaw B.var
  intro d₀ t Γ y p
  exact a.locate.feed B c x (a.openOutput h) t p

end GeneralIIR.Builder.Plain

/-! The type of a motive and its algebra in ordinary IR. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
abbrev Rank.ih (r : Rank) (l : Nat) := max r.i l

def Algebra.predicate (q : Algebra E r) (l : Nat) := q.D.x.el.family l

structure Pred (E : Stage H X) (r : Rank) (l : Nat) where
  q : Algebra E r
  f : Value (q.predicate l)

namespace Pred
def over (m : Pred F r l) (s : Bridge E F) : Pred E r l := ⟨m.q.over s,m.f.over s⟩
def up (m : Pred E r l) {k} (A : TypeAt E k) := m.over A.drop.asBridge

def atData (m : Pred E r l) (x : Value m.q.D.x.el) :=
  m.q.D.x.el.fibre l m.f x

def here (m : Pred E r l) := (m.up m.q.D.x.el).atData m.q.D.x.el.var
def success (m : Pred E r l) := m.q.D.x.el.pi m.here

def applySection (m : Pred E r l) (g : Value m.success)
    (x : Value m.q.D.x.el) : Value (m.atData x) :=
  m.q.D.x.el.cut m.here g x

def slice (m : Pred E r l) (A : TypeAt E r.i)
    (f : Value (m.q.field A)) : Value (m.q.up A).D.x.el :=
  (A.pull A.drop).call (m.q.up A).D.x.el
    ((f.pull A.drop).retype _ (fun _ => rfl)) A.var

def branchIH (m : Pred E r l) (A : TypeAt E r.i)
    (f : Value (m.q.field A)) : TypeAt E (r.ih l) :=
  A.pi ((m.up A).atData (m.slice A f))

def mapped (m : Pred E r l) (g : Value m.success) (A : TypeAt E r.i)
    (f : Value (m.q.field A)) : Value (m.branchIH A f) :=
  A.lam ((m.up A).applySection (g.pull A.drop) (m.slice A f))

abbrev L (_m : Pred E r l) := r.ih l
def ask (m : Pred E r l) : Answer E r (r.ih l+1) := ⟨m.q,TypeAt.U E (r.ih l)⟩
abbrev node (m : Pred E r l) := m.ask.target

def more (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A) R))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :=
  (m.ask.recursive A R h t).el

def both (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A) R))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :=
  Indexed.smallPair (m.branchIH A (m.q.letter A R t)) (m.more A R h t) m.q.pairs

end Pred
end GeneralIIR.Builder.Plain

/-! Ordinary recursive hypotheses, rendered at the open four-parameter
template O, X, v, P. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

namespace Pred

def atEnd (m : Pred E r l) (o : Value m.q.p.O) :
    Value (m.node.expect (m.q.p.stop (CoreFields m.q.rules) o)) :=
  let S := m.q.p.stop (CoreFields m.q.rules) o
  m.ask.close S ((one E m.q.atoms m.L).name.pull (m.q.input S).drop)

def endBody (m : Pred E r l) : Value m.node.endTarget :=
  (m.up m.q.p.O).atEnd m.q.p.O.var

def atRec (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A) R)) :
    Value (m.node.expect (m.q.p.recField (CoreFields m.q.rules) A R)) :=
  let S := m.q.p.recField (CoreFields m.q.rules) A R
  let T := m.q.input S
  let n := m.up T
  m.ask.close S (n.both (A.pull T.drop) (R.pull T.drop) (h.pull T.drop) T.var).name

def recBody (m : Pred E r l) : Value m.node.recursive.need :=
  let w := m.node
  let U := w.domains
  let R := w.responses
  let B := w.recursive.premise
  let v := ((U.drop.comp R.drop).comp B.drop).asBridge
  (m.over v).atRec ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

def ihProgram (m : Pred E r l) : Program E r (max r.data (m.L+1)) :=
  ⟨m.node,m.endBody,m.ask.argBody,m.recBody⟩

def sample (r : Rank) (l : Nat) : Pred ((Algebra.sample r).predicate l).bind r l :=
  let w := (Algebra.sample r).predicate l
  ⟨(Algebra.sample r).up w,w.var⟩

def frame (m : Pred E r l) :=
  m.q.frame.snoc ((Algebra.sample r).predicate l) m.f

theorem rebound (m : Pred E r l) : (sample r l).over m.frame = m := rfl

def handle (m : Pred E r l) : Value m.node.motive.replies :=
  (sample r l).ihProgram.methods.fold.over m.frame

def IH (m : Pred E r l) (S : Value m.q.sig) : Value (m.node.expect S) :=
  m.node.receive S (m.q.sig.cut m.node.motive.endpoint m.handle S)

def hyp (m : Pred E r l) (S : Value m.q.sig) (x : Value (m.q.input S)) :=
  (m.ask.feed S (m.IH S) x).el

end Pred
end GeneralIIR.Builder.Plain

/-! The type of induction for an arbitrary, possibly neutral plain signature.
The section is dependent on the actual node after induction. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

theorem readyData (h : Includes H Outputs) : Includes H Constructors := fun x => (h x).toConstructors

structure Task (E : Stage H X) (r : Rank) (l : Nat) where
  A : Instance E r
  P : Value (A.q.predicate l)

namespace Task

abbrev m (t : Task E r l) : Pred E r l := ⟨t.A.q,t.P⟩

def over (t : Task F r l) (u : Bridge E F) : Task E r l := ⟨t.A.over u,t.P.over u⟩

def up (t : Task E r l) {k} (B : TypeAt E k) := t.over B.drop.asBridge

def method (t : Task E r l) (x : Value (t.A.input)) :=
  (t.m.hyp t.A.S x).arrow (t.m.atData (t.A.make x))

def tail (t : Task E r l) :=
  let B := t.A.input
  (t.up B).method B.var

def algebra (t : Task E r l) := t.A.input.pi t.tail

set_option maxHeartbeats 720000 in
def response (t : Task E r l) (h : Value t.algebra)
    (x : Value t.A.input) : Value (t.method x) :=
  t.A.input.cut t.tail h x

def conclusion (t : Task E r l) := t.algebra.arrow t.m.success

end Task

def problem (r : Rank) :=
  (formal Outputs r).sig (CoreSig (previous (readyData id)))

def taskBase (r : Rank) : Instance (problem r).bind r :=
  ⟨(formal Outputs r).up (problem r),readyData id,(problem r).var⟩

def predicateAt (r : Rank) (l : Nat) := (taskBase r).q.predicate l

def duty (r : Rank) (l : Nat) : Task (predicateAt r l).bind r l :=
  ⟨(taskBase r).up (predicateAt r l),(predicateAt r l).var⟩

def taskType (r : Rank) (l : Nat) := (predicateAt r l).pi (duty r l).conclusion
def decl (r : Rank) (l : Nat) := (problem r).pi (taskType r l)
def elimType (r : Rank) (l : Nat) := outer Outputs r (decl r l)

structure Elimination (d : Display) : Prop extends Outputs d where
  reduce (r : Rank) (l : Nat) : (elimType r l).row (.elim r.cfg l) d

theorem exactElim (r : Rank) (l : Nat) :
    ((elimType r l).code () []).erase = (IIR.Symbol.elim r.cfg l).type := rfl

end GeneralIIR.Builder.Plain
