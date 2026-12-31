module

public import IIR.Constructors.Constructors

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 1000000

/-! Supplying a previously checked constructor declaration and its
associated family of outputs at a given signature. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

namespace Algebra
def computing (q : Algebra E r) : Value q.reply.target.motive.replies :=
  (sample r).outputProgram.methods.fold.over q.frame

def valuesAt (q : Algebra E r) (S : Value q.sig) : Value (q.reply.target.expect S) :=
  q.reply.target.receive S (q.sig.cut q.reply.target.motive.endpoint q.computing S)

def provide (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) (t : Value (q.input S z)) :
    Value (q.p.out z) :=
  q.reply.feed S (q.valuesAt S) z t

end Algebra

theorem readEarlier (h : Includes H Constructors) : Includes H Reading :=
  fun p => (h p).toReading

theorem previous (h : Includes H Constructors) : Includes H Core :=
  fun p => (h p).toCore

structure Instance (E : Stage H X) (r : Rank) where
  p : Params E r
  h : Includes H Constructors
  S : Value (p.sig (CoreSig (previous h)))

namespace Instance
abbrev q (a : Instance E r) := a.p.actual (readEarlier a.h) a.S
def input (a : Instance E r) := a.q.input a.S

def over (a : Instance F r) (u : Bridge E F) : Instance E r :=
  ⟨a.p.over u,fun p => a.h (u.pre p),a.S.over u⟩

def up (a : Instance E r) {k} (A : TypeAt E k) := a.over A.drop.asBridge

def place (a : Instance E r) :=
  (a.p.instantiate (readEarlier a.h)).snoc (actualSig r) a.S

def build (a : Instance E r) : Value (a.q.introSpine a.S) :=
  let v := a.p.use (readEarlier a.h) (introBody r) (.intro r.cfg) (fun p => (a.h p).build r)
  (a.p.instantiate (readEarlier a.h)).apply (actualSig r) (introSeries r) v a.S

def make (a : Instance E r) (z : Value a.p.I) (x : Value (a.input z)) :
    Value (a.q.D.atIndex z) :=
  let f := a.p.I.cut (a.q.introTail a.S) a.build z
  (a.input z).call (a.q.D.atIndex z) f x

def decodeLaw (a : Instance E r) (z : Value a.p.I) (x : Value (a.input z)) :
    Clause E r.j :=
  ⟨a.p.out z,a.q.decode z (a.make z x),a.q.provide a.S z x⟩

def stepAt (a : Instance E r) (z : Value a.p.I) :=
  let b := a.input z
  b.close ((a.up b).decodeLaw (z.pull b.drop) b.var)

def law (a : Instance E r) :=
  a.p.I.close ((a.up a.p.I).stepAt a.p.I.var)

end Instance
end GeneralIIR.Builder.Indexed

/-! The first computation. Its signature argument may be neutral,
and it is not subjected to inspection by the typing argument. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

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

theorem Instance.unfoldOutput (a : Instance E r) (h : Includes H Outputs) (z : Value a.p.I)
    (x : Value (a.input z)) : (a.decodeLaw z x).holds := by
  let d := actual r
  let I := d.p.I
  let C := d.up I
  let B := C.input I.var
  let c := (C.up B).decodeLaw (I.var.pull B.drop) B.var
  have w : ((B.close c).over (a.locate.snoc I z)).holds :=
    a.locate.feed I (B.close c) z (a.openOutput h)
  intro d₀ t Γ y p
  exact (a.locate.snoc I z).feed B c x w t p

end GeneralIIR.Builder.Indexed

/-! Families of motives at the data family and their sections. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
abbrev Rank.ih (r : Rank) (l : Nat) : Nat := max r.i l

namespace Algebra

def propAt (q : Algebra E r) (l : Nat) (z : Value q.p.I) := (q.D.atIndex z).family l
def propTail (q : Algebra E r) (l : Nat) := (q.up q.p.I).propAt l q.p.I.var
def predicate (q : Algebra E r) (l : Nat) := q.p.I.pi (q.propTail l)

def hypotheses (q : Algebra E r) (l : Nat) : Answer E r (r.ih l + 1) :=
  ⟨q,TypeAt.U _ (r.ih l)⟩

end Algebra

structure Pred (E : Stage H X) (r : Rank) (l : Nat) where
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
end GeneralIIR.Builder.Indexed

/-! The terminal and recursive clauses of the fold defining IH. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

def times {k} (A B : TypeAt E k) (h : Includes H Sums) :=
  A.pairing (B.pull A.drop) h

def smallPair {k} (A B : TypeAt E k) (h : Includes H Sums) : TypeAt E k :=
  (times A B h).grade (Nat.max_self _)

def together {k} (A B : TypeAt E k) (h : Includes H Pairs)
    (x : Value A) (y : Value B) : Value (smallPair A B (fun a => (h a).toSums)) :=
  (A.cons (B.pull A.drop) h x y).retype _ (fun _ => rfl)

theorem smallPairCongr {k} (A B C : TypeAt E k) (h : Includes H Sums) (e : B.Path C) :
    (smallPair A B h).Path (smallPair A C h) :=
  TypeAt.Path.grade (Nat.max_self _)
    (A.pairingCongr (b := B.pull A.drop) (c := C.pull A.drop) h
      (TypeAt.Path.over e A.drop.asBridge))

variable {l : Nat}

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
end GeneralIIR.Builder.Indexed

/-! The induction hypothesis is a second signature fold. The recursive
factor uses the whole vector of calls at its declared level. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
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

def sample (r : Rank) (l : Nat) : Pred ((Algebra.sample r).predicate l).bind r l :=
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
end GeneralIIR.Builder.Indexed

/-! The type of induction for an arbitrary, possibly neutral signature.
The section is dependent on the actual node after induction. -/
namespace GeneralIIR.Builder.Indexed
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

end GeneralIIR.Builder.Indexed
