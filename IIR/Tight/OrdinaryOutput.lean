module

public import IIR.Tight.IndexedOutput

@[expose] public section

set_option autoImplicit false

/-! Supplying a previously checked constructor declaration and its
associated family of outputs at a given signature. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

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

def make (a : Instance E r) (x : Value a.input) : Value a.q.D.x.el :=
  a.input.call a.q.D.x.el a.build x

end Instance
end GeneralIIR.Tight.Builder.Plain

namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

namespace Algebra
omit [Fits (r.data+1)] in
theorem projections (q : Algebra E r) : Includes H Projections :=
  fun h => (q.rules h).pairs.toProjections
omit [Fits (r.data+1)] in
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
end GeneralIIR.Tight.Builder.Plain

namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l k : Nat} [Fits l]

structure Answer (E : Stage H X) (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] where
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
end GeneralIIR.Tight.Builder.Plain

/-! Binding the index and position of the two nonterminal clauses. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l]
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
end GeneralIIR.Tight.Builder.Plain

/-! The first computation. Its signature argument may be neutral,
and it is not subjected to inspection by the typing argument. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)] [Permit r.cfg]

def Instance.decodeLaw (a : Instance E r) (x : Value a.input) : Clause E r.j :=
  ⟨a.p.O,a.q.decode (a.make x),a.q.provide a.S x⟩

def Instance.law (a : Instance E r) :=
  a.input.close ((a.up a.input).decodeLaw a.input.var)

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

theorem Instance.unfoldOutput (a : Instance E r) (h : Includes H Outputs)
    (x : Value a.input) : (a.decodeLaw x).holds := by
  let d := actual r
  let B := d.input
  let c := (d.up B).decodeLaw B.var
  intro d₀ t Γ y p
  exact a.locate.feed B c x (a.openOutput h) t p

end GeneralIIR.Tight.Builder.Plain

/-! Exact operational output threshold. Both sides are the original terms
with all labels, at the original output type. -/
namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds GeneralIIR.Tight.Builder
section
variable [room : Panel] [Fits 0]

namespace Builder.Plain
set_option maxHeartbeats 1600000 in
theorem allOutputs : Outputs master where
  toConstructors := allBuilders
  actionEq r _ _ := ⟨⟨rfl,rfl,rfl⟩,payData (topBound r)⟩

theorem outputAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :
    reduces (Builder.frame master) (.out r.cfg) :=
  (outputLaw r).verify allBuilders (allOutputs.actionEq r)
end Builder.Plain

namespace Builder.Indexed
set_option maxHeartbeats 1600000 in
theorem allOutputs : Outputs master where
  toConstructors := allBuilders
  actionEq r _ _ := ⟨⟨rfl,rfl,rfl⟩,payData (topBound r)⟩

theorem outputAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :
    reduces (Builder.frame master) (.out r.cfg) :=
  (outputLaw r).verify allBuilders (allOutputs.actionEq r)
end Builder.Indexed

end

theorem output (r : Levels) (h : Nat) (c : Nat → Prop)
    (p : r.top+1 ≤ h) (u : r.data+2 ≤ h) (q : ∀ t ∈ active r, c t) :
    reduces ⟨master,h,c⟩ (.out r) := by
  letI : Panel := ⟨h,c⟩
  rcases r with ⟨(_|k),i,j⟩
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Plain.Rank := ⟨i,j,by change max (i+1) j + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    letI : Fits (a.data+1) := ⟨u⟩
    exact Plain.outputAt a
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Indexed.Rank := ⟨i,j,k,by change max (max (i+1) j) k + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    letI : Fits (a.data+1) := ⟨u⟩
    exact Indexed.outputAt a

theorem lowCompute (i : Nat) :
    reduces ⟨master,i+2,fun x => x = i⟩ (.out ⟨.plain,i,i+1⟩) := by
  apply output
  · simp [Levels.top,Levels.sig,Levels.data]
  · simp [Levels.data]
  · simp [active,Levels.data]

end GeneralIIR.Tight
