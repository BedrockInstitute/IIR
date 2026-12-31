module

public import IIR.Tight.OrdinaryOutput

@[expose] public section

set_option autoImplicit false

/-! Families of motives at the data family and their sections. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
abbrev Rank.ih (r : Rank) (l : Nat) : Nat := max r.i l

instance budgetIH (r : Rank) (l : Nat) [Fits (l+1)] : Fits (r.ih l + 1) := by
  have u := Fits.tall (i := l+1)
  have v := r.enough
  constructor
  unfold Rank.ih
  omega

namespace Algebra

def propAt (q : Algebra E r) (l : Nat) [Fits l] [Fits (l+1)] (z : Value q.p.I) := (q.D.atIndex z).family l
def propTail (q : Algebra E r) (l : Nat) [Fits l] [Fits (l+1)] := (q.up q.p.I).propAt l q.p.I.var
def predicate (q : Algebra E r) (l : Nat) [Fits l] [Fits (l+1)] := q.p.I.pi (q.propTail l)

def hypotheses (q : Algebra E r) (l : Nat) [Fits l] [Fits (l+1)] : Answer E r (r.ih l + 1) :=
  ⟨q,TypeAt.U _ (r.ih l)⟩

end Algebra

structure Pred (E : Stage H X) (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] [Fits (l+1)] where
  q : Algebra E r
  f : Value (q.predicate l)

namespace Pred

def over (m : Pred F r l) (s : Bridge E F) : Pred E r l := ⟨m.q.over s,m.f.over s⟩
def up (m : Pred E r l) {k} (A : TypeAt E k) := m.over A.drop.asBridge

def atIndex (m : Pred E r l) (z : Value m.q.p.I) := m.q.p.I.cut (m.q.propTail l) m.f z

def atData (m : Pred E r l) (z : Value m.q.p.I) (x : Value (m.q.D.atIndex z)) :=
  (m.q.D.atIndex z).fibre l (m.atIndex z) x

def here (m : Pred E r l) (z : Value m.q.p.I) :=
  let A := m.q.D.atIndex z
  (m.up A).atData (z.pull A.drop) A.var

def goal (m : Pred E r l) (z : Value m.q.p.I) := (m.q.D.atIndex z).pi (m.here z)

def rest (m : Pred E r l) := (m.up m.q.p.I).goal m.q.p.I.var
def success (m : Pred E r l) := m.q.p.I.pi m.rest

def applySection (m : Pred E r l) (g : Value m.success) (z : Value m.q.p.I)
    (x : Value (m.q.D.atIndex z)) : Value (m.atData z x) :=
  (m.q.D.atIndex z).cut (m.here z) (m.q.p.I.cut m.rest g z) x

def slice (m : Pred E r l) (A : TypeAt E r.i) (idx : Value (m.q.p.maps A))
    (f : Value (m.q.field A idx)) : Value ((m.q.up A).D.atIndex (m.q.branch A idx)) :=
  (A.pull A.drop).cut ((m.q.up A).slot (A.pull A.drop) (idx.pull A.drop))
    ((f.pull A.drop).retype _ (fun _ => rfl)) A.var

def branchIH (m : Pred E r l) (A : TypeAt E r.i) (idx : Value (m.q.p.maps A))
    (f : Value (m.q.field A idx)) : TypeAt E (r.ih l) :=
  A.pi ((m.up A).atData (m.q.branch A idx) (m.slice A idx f))

def mapped (m : Pred E r l) (g : Value m.success) (A : TypeAt E r.i)
    (idx : Value (m.q.p.maps A)) (f : Value (m.q.field A idx)) :
    Value (m.branchIH A idx f) :=
  A.lam ((m.up A).applySection (g.pull A.drop) (m.q.branch A idx) (m.slice A idx f))

abbrev ask (m : Pred E r l) := m.q.hypotheses l
abbrev node (m : Pred E r l) := m.ask.target
abbrev L (_m : Pred E r l) := r.ih l

end Pred
end GeneralIIR.Tight.Builder.Indexed

/-! The terminal and recursive clauses of the fold defining IH. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

def times {k} [Fits k] (A B : TypeAt E k) (h : Includes H Sums) :=
  A.pairing (B.pull A.drop) h

def smallPair {k} [Fits k] (A B : TypeAt E k) (h : Includes H Sums) : TypeAt E k :=
  (times A B h).grade (Nat.max_self _)

def together {k} [Fits k] (A B : TypeAt E k) (h : Includes H Pairs)
    (x : Value A) (y : Value B) : Value (smallPair A B (fun a => (h a).toSums)) :=
  (A.cons (B.pull A.drop) h x y).retype _ (fun _ => rfl)

omit [Fits 0] in
theorem smallPairCongr {k} [Fits k] (A B C : TypeAt E k) (h : Includes H Sums) (e : B.Path C) :
    (smallPair A B h).Path (smallPair A C h) :=
  TypeAt.Path.grade (Nat.max_self _)
    (A.pairingCongr (b := B.pull A.drop) (c := C.pull A.drop) h
      (TypeAt.Path.over e A.drop.asBridge))

variable {l : Nat} [Fits l] [Fits (l+1)]

namespace Pred

def more (m : Pred E r l) (A : TypeAt E r.i) (idx : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A idx).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A idx) R)) (y : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A idx R) y)) :
    TypeAt E m.L :=
  (m.ask.recursive A idx R h y t).el

def both (m : Pred E r l) (A : TypeAt E r.i) (idx : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A idx).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A idx) R)) (y : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A idx R) y)) :
    TypeAt E m.L :=
  smallPair (m.branchIH A idx (m.q.letter A idx R y t)) (m.more A idx R h y t) m.q.pairs

def bothOver (m : Pred F r l) (u : Bridge E F) (A : TypeAt F r.i) (idx : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A idx).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A idx) R))
    (y : Value (m.q.p.I.over u))
    (t : Value ((m.q.over u).input ((m.q.p.recField (CoreFields m.q.rules) A idx R).over u) y)) :
    TypeAt E m.L :=
  (m.over u).both (A.over u) (idx.over u) (R.over u) (h.over u) y t

def recResult (m : Pred E r l) (A : TypeAt E r.i) (idx : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A idx).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A idx) R)) :
    Value (m.node.expect (m.q.p.recField (CoreFields m.q.rules) A idx R)) :=
  let S := m.q.p.recField (CoreFields m.q.rules) A idx R
  let Y := m.q.p.I
  let T := m.ask.stage S
  let u := Y.drop.comp T.drop
  m.ask.close S (m.bothOver u.asBridge A idx R h (Y.var.pull T.drop) T.var).name

def baseResult (m : Pred E r l) (z : Value m.q.p.I) (o : Value (m.q.p.out z)) :
    Value (m.node.expect (m.q.p.stop (CoreFields m.q.rules) z o)) :=
  m.ask.close _ (one _ m.q.atoms m.L).name

end Pred
end GeneralIIR.Tight.Builder.Indexed

/-! The type of a motive and its algebra in ordinary IR. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
abbrev Rank.ih (r : Rank) (l : Nat) := max r.i l

instance budgetIH (r : Rank) (l : Nat) [Fits (l+1)] : Fits (r.ih l + 1) := by
  have u := Fits.tall (i := l+1)
  have v := r.enough
  constructor
  unfold Rank.ih
  omega

def Algebra.predicate (q : Algebra E r) (l : Nat) [Fits l] [Fits (l+1)] := q.D.x.el.family l

structure Pred (E : Stage H X) (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] [Fits (l+1)] where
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
end GeneralIIR.Tight.Builder.Plain

/-! The induction hypothesis is a second signature fold. The recursive
factor uses the whole vector of calls at its declared level. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Pred

def atEnd (m : Pred F r l) (u : Bridge E F) (z : Value (m.q.p.I.over u))
    (o : Value ((m.q.over u).p.out z)) :
    Value ((m.node.over u).expect
      ((m.q.over u).p.stop (CoreFields (m.q.over u).rules) z o)) :=
  (m.over u).baseResult z o

def endBody (m : Pred E r l) : Value m.node.endTarget :=
  let t := m.node
  let u := (t.atoms.drop.comp t.payload.drop).asBridge
  m.atEnd u (t.atoms.var.pull t.payload.drop) t.payload.var

def atRec (m : Pred F r l) (u : Bridge E F) (A : TypeAt E r.i)
    (idx : Value ((m.q.over u).p.maps A))
    (R : Value (((m.q.over u).p.outputs A idx).arrow (m.q.over u).sig))
    (h : Value ((m.node.over u).motive.hypothesis ((m.q.over u).p.outputs A idx) R)) :
    Value ((m.node.over u).expect
      ((m.q.over u).p.recField (CoreFields (m.q.over u).rules) A idx R)) :=
  (m.over u).recResult A idx R h

def recBody (m : Pred E r l) : Value m.node.recursive.need :=
  let w := m.node
  let U := w.domains
  let G := w.routes
  let R := w.responses
  let B := w.recursive.premise
  let v := (((U.drop.comp G.drop).comp R.drop).comp B.drop).asBridge
  m.atRec v (((U.var.el.pull G.drop).pull R.drop).pull B.drop)
    ((G.var.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

def ihProgram (m : Pred E r l) : Program E r (max r.data (m.L+1)) :=
  ⟨m.node,m.endBody,m.ask.argBody,m.recBody⟩

def rawIH (m : Pred E r l) (S : Value m.q.sig) (z : Value m.q.p.I)
    (t : Value (m.q.input S z)) : TypeAt E m.L :=
  (m.ask.feed S (m.ihProgram.eval S) z t).el

def sample (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] [Fits (l+1)] : Pred ((Algebra.sample r).predicate l).bind r l :=
  let T := (Algebra.sample r).predicate l
  ⟨(Algebra.sample r).up T,T.var⟩

def frame (m : Pred E r l) :=
  m.q.frame.snoc ((Algebra.sample r).predicate l) m.f

theorem rebound (m : Pred E r l) : (sample r l).over m.frame = m := rfl

def handle (m : Pred E r l) : Value m.node.motive.replies :=
  (sample r l).ihProgram.methods.fold.over m.frame

def IH (m : Pred E r l) (S : Value m.q.sig) : Value (m.node.expect S) :=
  m.node.receive S (m.q.sig.cut m.node.motive.endpoint m.handle S)

def hyp (m : Pred E r l) (S : Value m.q.sig) (z : Value m.q.p.I)
    (t : Value (m.q.input S z)) : TypeAt E m.L :=
  (m.ask.feed S (m.IH S) z t).el

end Pred
end GeneralIIR.Tight.Builder.Indexed

/-! Ordinary recursive hypotheses, rendered at the open four-parameter
template O, X, v, P. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]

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

def sample (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] [Fits (l+1)] : Pred ((Algebra.sample r).predicate l).bind r l :=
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
end GeneralIIR.Tight.Builder.Plain

/-! The type of induction for an arbitrary, possibly neutral signature.
The section is dependent on the actual node after induction. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

variable {l : Nat} [Fits l] [Fits (l+1)]

theorem readyData (h : Includes H Outputs) : Includes H Constructors := fun x => (h x).toConstructors

structure Task (E : Stage H X) (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] where
  A : Instance E r
  P : Value (A.q.predicate l)

namespace Task

abbrev m (t : Task E r l) : Pred E r l := ⟨t.A.q,t.P⟩

def over (t : Task F r l) (u : Bridge E F) : Task E r l := ⟨t.A.over u,t.P.over u⟩

def up (t : Task E r l) {k} (B : TypeAt E k) := t.over B.drop.asBridge

def method (t : Task E r l) (z : Value t.A.p.I) (x : Value (t.A.input z)) :=
  (t.m.hyp t.A.S z x).arrow (t.m.atData z (t.A.make z x))

def tail (t : Task E r l) (z : Value t.A.p.I) :=
  let B := t.A.input z
  (t.up B).method (z.pull B.drop) B.var

def course (t : Task E r l) (z : Value t.A.p.I) := (t.A.input z).pi (t.tail z)

def cases (t : Task E r l) := (t.up t.A.p.I).course t.A.p.I.var

def algebra (t : Task E r l) := t.A.p.I.pi t.cases

def conclusion (t : Task E r l) := t.algebra.arrow t.m.success

end Task

def problem (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  (formal Outputs r).sig (CoreSig (previous (readyData id)))

def taskBase (r : Rank) [Fits (r.data+1)] [Permit r.cfg] : Instance (problem r).bind r :=
  ⟨(formal Outputs r).up (problem r),readyData id,(problem r).var⟩

def predicateAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := (taskBase r).q.predicate l

def duty (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] : Task (predicateAt r l).bind r l :=
  ⟨(taskBase r).up (predicateAt r l),(predicateAt r l).var⟩

def taskType (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := (predicateAt r l).pi (duty r l).conclusion
def decl (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := (problem r).pi (taskType r l)
def elimType (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := outer Outputs r (decl r l)

structure Elimination (d : Display) : Prop extends Outputs d where
  reduce (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] : (elimType r l).row (.elim r.cfg l) d

theorem exactElim (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    ((elimType r l).code () []).erase = (IIR.Symbol.elim r.cfg l).type := rfl

end GeneralIIR.Tight.Builder.Indexed

/-! The type of induction for an arbitrary, possibly neutral plain signature.
The section is dependent on the actual node after induction. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

variable {l : Nat} [Fits l] [Fits (l+1)]

theorem readyData (h : Includes H Outputs) : Includes H Constructors := fun x => (h x).toConstructors

structure Task (E : Stage H X) (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] where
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

def problem (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  (formal Outputs r).sig (CoreSig (previous (readyData id)))

def taskBase (r : Rank) [Fits (r.data+1)] [Permit r.cfg] : Instance (problem r).bind r :=
  ⟨(formal Outputs r).up (problem r),readyData id,(problem r).var⟩

def predicateAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := (taskBase r).q.predicate l

def duty (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] : Task (predicateAt r l).bind r l :=
  ⟨(taskBase r).up (predicateAt r l),(predicateAt r l).var⟩

def taskType (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := (predicateAt r l).pi (duty r l).conclusion
def decl (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := (problem r).pi (taskType r l)
def elimType (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] := outer Outputs r (decl r l)

structure Elimination (d : Display) : Prop extends Outputs d where
  reduce (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] : (elimType r l).row (.elim r.cfg l) d

theorem exactElim (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    ((elimType r l).code () []).erase = (IIR.Symbol.elim r.cfg l).type := rfl

end GeneralIIR.Tight.Builder.Plain

/-! Elimination at exactly one level below the highest folding level. -/
namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds GeneralIIR.Tight.Builder
section
variable [room : Panel]
theorem payElim {r : Levels} [Permit r] (p : r.top+1 ≤ room.cap)
    (l : Nat) [Fits l] : (frame master).Permits (.inl (.elim r l)) := by
  exact ⟨by simp only [sizeOfHead, Symbol.cut, frame, Nat.add_sub_cancel]
            have u := Fits.tall (i := l)
            omega, Permit.paid (r := r)⟩
variable [Fits 0]

namespace Builder.Plain
set_option maxHeartbeats 950000 in
theorem allElimination : Elimination master where
  toOutputs := allOutputs
  reduce r _ _ l _ _ := ⟨⟨rfl,rfl⟩,payElim (topBound r) l⟩

theorem elimAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    admitted (Builder.frame master) (.elim r.cfg l) :=
  takeRow (elimType r l) allOutputs (allElimination.reduce r l)
end Builder.Plain

namespace Builder.Indexed
set_option maxHeartbeats 3500000 in
theorem allElimination : Elimination master where
  toOutputs := allOutputs
  reduce r _ _ l _ _ := ⟨⟨rfl,rfl⟩,payElim (topBound r) l⟩

theorem elimAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    admitted (Builder.frame master) (.elim r.cfg l) :=
  takeRow (elimType r l) allOutputs (allElimination.reduce r l)
end Builder.Indexed

end

theorem eliminate (r : Levels) (h l : Nat) (c : Nat → Prop)
    (p : r.top+1 ≤ h) (u : r.data+2 ≤ h) (z : l+2 ≤ h) (q : ∀ t ∈ active r, c t) :
    admitted ⟨master,h,c⟩ (.elim r l) := by
  letI : Panel := ⟨h,c⟩
  letI : Fits l := ⟨Nat.le_of_succ_le z⟩
  letI : Fits (l+1) := ⟨z⟩
  rcases r with ⟨(_|k),i,j⟩
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Plain.Rank := ⟨i,j,by change max (i+1) j + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    letI : Fits (a.data+1) := ⟨u⟩
    exact Plain.elimAt a l
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Indexed.Rank := ⟨i,j,k,by change max (max (i+1) j) k + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    letI : Fits (a.data+1) := ⟨u⟩
    exact Indexed.elimAt a l

theorem lowElim (i : Nat) :
    admitted ⟨master,i+2,fun x => x = i⟩ (.elim ⟨.plain,i,i+1⟩ i) := by
  apply eliminate
  · simp [Levels.top,Levels.sig,Levels.data]
  · simp [Levels.data]
  · exact Nat.le_refl _
  · simp [active,Levels.data]

end GeneralIIR.Tight
