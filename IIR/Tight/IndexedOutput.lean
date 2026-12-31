module

public import IIR.Tight.Introduction

@[expose] public section

set_option autoImplicit false

/-! Projecting a position in the three computed extension families.
Conversion at a type equality leaves the annotated word intact. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

namespace Algebra
theorem projections (q : Algebra E r) : Includes H Projections :=
  fun h => (q.rules h).pairs.toProjections
theorem pairing (q : Algebra E r) : Includes H Pairs :=
  fun h => (q.rules h).pairs.toPairs
theorem paths (q : Algebra E r) : Includes H Paths :=
  fun h => (q.rules h).toPaths

def endIndex (q : Algebra E r) (z y : Value q.p.I)
    (t : Value (q.lastTy z y)) : Value (q.equal z y) :=
  let b := q.equal z y
  b.first ((one E q.atoms r.i).pull b.drop) q.pairing (t.retype _ (fun _ => rfl))

variable [Fits (r.data+1)]

def lastValue (q : Algebra E r) (z : Value q.p.I) (o : Value (q.p.out z))
    (y : Value q.p.I) (t : Value (q.input (q.p.stop (CoreFields q.rules) z o) y)) :
    Value (q.p.out y) :=
  let e := q.endIndex z y (t.cast (q.inputEnd z o y))
  (Mark.mk q.p.I z).carry q.paths q.p.O y e o

def left (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) (y : Value q.p.I)
    (t : Value (q.input (q.p.arg (CoreFields q.rules) A R) y)) : Value A :=
  A.first (q.argTail A R y) q.pairing ((t.cast (q.inputArg A R y)).retype _ (fun _ => rfl))

def right (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) (y : Value q.p.I)
    (t : Value (q.input (q.p.arg (CoreFields q.rules) A R) y)) :
    Value (q.input (A.call q.sig R (q.left A R y t)) y) :=
  A.second (q.argTail A R y) q.projections ((t.cast (q.inputArg A R y)).retype _ (fun _ => rfl))

def letter (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (y : Value q.p.I)
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A idx R) y)) : Value (q.field A idx) :=
  (q.field A idx).first (q.recTail A idx R y) q.pairing
    ((t.cast (q.inputRec A idx R y)).retype _ (fun _ => rfl))

def key (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (y : Value q.p.I)
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A idx R) y)) :
    Value (q.p.outputs A idx) := q.values A idx (q.letter A idx R y t)

def rest (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (y : Value q.p.I)
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A idx R) y)) :
    Value (q.input ((q.p.outputs A idx).call q.sig R (q.key A idx R y t)) y) :=
  (q.field A idx).second (q.recTail A idx R y) q.projections
    ((t.cast (q.inputRec A idx R y)).retype _ (fun _ => rfl))

end Algebra
end GeneralIIR.Tight.Builder.Indexed

/-! Motives depending on the input position through its index. These
cover F and IH. The map into IH has a further dependence on the input. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l k : Nat} [Fits l]

structure Answer (E : Stage H X) (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] where
  q : Algebra E r
  tail : TypeAt q.p.I.bind l

namespace Answer

def over (m : Answer F r l) (s : Bridge E F) : Answer E r l :=
  ⟨m.q.over s,m.tail.over (s.lift m.q.p.I)⟩

def up (m : Answer E r l) {k} (a : TypeAt E k) := m.over a.drop.asBridge

def result (m : Answer E r l) (y : Value m.q.p.I) := m.tail.pull y.insert

def member (m : Answer E r l) (S : Value m.q.sig) (y : Value m.q.p.I) :=
  (m.q.input S y).arrow (m.result y)

def entry (m : Answer E r l) (S : Value m.q.sig) :=
  let Y := m.q.p.I
  (m.up Y).member (S.pull Y.drop) Y.var

def series (m : Answer E r l) (S : Value m.q.sig) :=
  m.q.p.I.pi (m.entry S)

def tag (m : Answer E r l) (S : Value m.q.sig) : TypeAt E (max r.data l) :=
  (m.series S).grade (Nat.max_eq_right
    (Nat.le_trans (Nat.le_max_right r.i r.k) (Nat.le_max_left r.data l)))

def target (m : Answer E r l) : Target E r (max r.data l) :=
  ⟨m.q,(m.up m.q.sig).tag m.q.sig.var⟩

def specialize (m : Answer E r l) (S : Value m.q.sig)
    (g : Value (m.target.expect S)) : Value (m.series S) :=
  g.retype _ (fun _ => rfl)

def feed (m : Answer E r l) (S : Value m.q.sig) (g : Value (m.target.expect S))
    (y : Value m.q.p.I) (t : Value (m.q.input S y)) : Value (m.result y) :=
  let f := m.q.p.I.cut (m.entry S) (m.specialize S g) y
  (m.q.input S y).call (m.result y) f t

def next (m : Answer E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (u : Value A) (y : Value m.q.p.I)
    (t : Value (m.q.input (A.call m.q.sig R u) y)) : Value (m.result y) :=
  m.feed (A.call m.q.sig R u) (m.target.assume A R h u) y t

def ordinary (m : Answer E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (y : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) y)) : Value (m.result y) :=
  m.next A R h (m.q.left A R y t) y (m.q.right A R y t)

def recursive (m : Answer E r l) (A : TypeAt E r.i) (idx : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A idx).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A idx) R)) (y : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A idx R) y)) :
    Value (m.result y) :=
  m.next (m.q.p.outputs A idx) R h (m.q.key A idx R y t) y (m.q.rest A idx R y t)

def stage (m : Answer E r l) (S : Value m.q.sig) :=
  (m.q.up m.q.p.I).input (S.pull m.q.p.I.drop) m.q.p.I.var

def close (m : Answer E r l) (S : Value m.q.sig)
    (f : Value (((m.up m.q.p.I).up (m.stage S)).result (m.q.p.I.var.pull (m.stage S).drop))) :
    Value (m.target.expect S) :=
  (m.q.p.I.lam ((m.stage S).lam f)).retype _ (fun _ => rfl)

end Answer
end GeneralIIR.Tight.Builder.Indexed

/-! Binding the index and position of the two nonterminal clauses. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l]
namespace Answer

def argResult (m : Answer E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) :
    Value (m.target.expect (m.q.p.arg (CoreFields m.q.rules) A R)) :=
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let Y := m.q.p.I
  let T := m.stage S
  let q := (m.up Y).up T
  let u := Y.drop.comp T.drop
  m.close S (q.ordinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var)

def recAbove (m : Answer F r l) (u : Bridge E F) (A : TypeAt F r.i) (idx : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A idx).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A idx) R))
    (y : Value (m.q.p.I.over u))
    (t : Value ((m.q.over u).input ((m.q.p.recField (CoreFields m.q.rules) A idx R).over u) y)) :
    Value ((m.over u).result y) :=
  (m.over u).recursive (A.over u) (idx.over u) (R.over u) (h.over u) y t

def recResult (m : Answer E r l) (A : TypeAt E r.i) (idx : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A idx).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A idx) R)) :
    Value (m.target.expect (m.q.p.recField (CoreFields m.q.rules) A idx R)) :=
  let S := m.q.p.recField (CoreFields m.q.rules) A idx R
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  m.close S (m.recAbove u.asBridge A idx R h (Y.var.pull T.drop) T.var)

def atArg (m : Answer F r l) (u : Bridge E F) (A : TypeAt E r.i)
    (R : Value (A.arrow (m.q.over u).sig))
    (h : Value ((m.target.over u).motive.hypothesis A R)) :
    Value ((m.target.over u).expect ((m.q.over u).p.arg (CoreFields (m.q.over u).rules) A R)) :=
  (m.over u).argResult A R h

def atRec (m : Answer F r l) (u : Bridge E F) (A : TypeAt E r.i)
    (idx : Value ((m.q.over u).p.maps A))
    (R : Value (((m.q.over u).p.outputs A idx).arrow (m.q.over u).sig))
    (h : Value ((m.target.over u).motive.hypothesis ((m.q.over u).p.outputs A idx) R)) :
    Value ((m.target.over u).expect
      ((m.q.over u).p.recField (CoreFields (m.q.over u).rules) A idx R)) :=
  (m.over u).recResult A idx R h

def argBody (m : Answer E r l) : Value m.target.ordinary.need :=
  let w := m.target
  let U := w.domains
  let R := w.choices
  let B := w.ordinary.premise
  let v := ((U.drop.comp R.drop).comp B.drop).asBridge
  m.atArg v ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

def recBody (m : Answer E r l) : Value m.target.recursive.need :=
  let w := m.target
  let U := w.domains
  let G := w.routes
  let R := w.responses
  let B := w.recursive.premise
  let v := (((U.drop.comp G.drop).comp R.drop).comp B.drop).asBridge
  m.atRec v (((U.var.el.pull G.drop).pull R.drop).pull B.drop)
    ((G.var.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

end Answer
end GeneralIIR.Tight.Builder.Indexed

/-! The output family F. Its terminal case uses the actual path out of
the last position, without assuming the two indices equal. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

namespace Algebra

def reply (q : Algebra E r) : Answer E r r.j :=
  ⟨q,(q.up q.p.I).p.out q.p.I.var⟩

def endReply (q : Algebra E r) (z : Value q.p.I) (o : Value (q.p.out z)) :
    Value (q.reply.target.expect (q.p.stop (CoreFields q.rules) z o)) :=
  let S := q.p.stop (CoreFields q.rules) z o
  let Y := q.p.I
  let T := q.reply.stage S
  let u := Y.drop.comp T.drop
  let v := q.pull u
  q.reply.close S (v.lastValue (z.pull u) (o.pull u) (Y.var.pull T.drop) T.var)

def endReplyOver (q : Algebra F r) (u : Bridge E F) (z : Value (q.p.I.over u))
    (o : Value ((q.over u).p.out z)) :
    Value ((q.reply.target.over u).expect
      ((q.over u).p.stop (CoreFields (q.over u).rules) z o)) :=
  (q.over u).endReply z o

def endBody (q : Algebra E r) : Value q.reply.target.endTarget :=
  let t := q.reply.target
  let u := (t.atoms.drop.comp t.payload.drop).asBridge
  q.endReplyOver u (t.atoms.var.pull t.payload.drop) t.payload.var

def outputProgram (q : Algebra E r) : Program E r (max r.data r.j) :=
  ⟨q.reply.target,q.endBody,q.reply.argBody,q.reply.recBody⟩

def resultMap (q : Algebra E r) (S : Value q.sig) := q.outputProgram.eval S

def response (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) (t : Value (q.input S z)) :
    Value (q.p.out z) :=
  q.reply.feed S (q.resultMap S) z t

end Algebra
end GeneralIIR.Tight.Builder.Indexed

/-! Supplying a previously checked constructor declaration and its
associated family of outputs at a given signature. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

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
end GeneralIIR.Tight.Builder.Indexed

/-! The first computation. Its signature argument may be neutral,
and it is not subjected to inspection by the typing argument. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

def arbitrary (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  let p := formal Constructors r
  p.sig (CoreSig (previous id))

def actual (r : Rank) [Fits (r.data+1)] [Permit r.cfg] : Instance (arbitrary r).bind r :=
  ⟨(formal Constructors r).up (arbitrary r),id,(arbitrary r).var⟩

def outputLaw (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  quantify Constructors r ((arbitrary r).close (actual r).law)

structure Outputs (d : Display) : Prop extends Constructors d where
  actionEq (r : Rank) [Fits (r.data+1)] [Permit r.cfg] : (outputLaw r).claim (.out r.cfg) d

theorem exactOutput (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :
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

set_option maxHeartbeats 750000 in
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

end GeneralIIR.Tight.Builder.Indexed
