module

public import IIR.Constructors.ParameterTypes

@[expose] public section

set_option autoImplicit false

/-! Building a signature fold from its displayed motive and its three
open terms. We preserve the literal lambda of the supplied motive. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

structure Target (E : Stage H X) (r : Rank) (l : Nat) where
  alg : Algebra E r
  body : TypeAt alg.sig.bind l

namespace Target

def motive (q : Target E r l) : Motive E r l :=
  ⟨q.alg.p,CoreFields q.alg.rules,q.alg.sig.lam q.body.name⟩

def over (q : Target F r l) (u : Bridge E F) : Target E r l :=
  ⟨q.alg.over u,q.body.over (u.lift q.alg.sig)⟩

def pull {G : Stage H Y} (q : Target G r l) (u : Move E G) := q.over u.asBridge
def up (q : Target E r l) {k} (a : TypeAt E k) := q.pull a.drop

def expect (q : Target E r l) (S : Value q.alg.sig) := q.body.pull S.insert

theorem compute (q : Target E r l) (S : Value q.alg.sig) :
    (q.motive.result S).Path (q.expect S) := q.alg.sig.fibreBeta q.body S

def give (q : Target E r l) (S : Value q.alg.sig) (w : Value (q.expect S)) :
    Value (q.motive.result S) :=
  w.cast (TypeAt.Path.swap (q.compute S))

def receive (q : Target E r l) (S : Value q.alg.sig) (v : Value (q.motive.result S)) :
    Value (q.expect S) :=
  v.cast (q.compute S)

def assume (q : Target E r l) {k} (A : TypeAt E k) (S : Value (A.arrow q.alg.sig))
    (w : Value (q.motive.hypothesis A S)) (x : Value A) :
    Value (q.expect (A.call q.alg.sig S x)) :=
  q.receive _ (A.cut (q.motive.hypothesisBody A S) w x)

end Target

namespace Motive

def asEnd (m : Motive E r l) (x : Value m.endCase) :
    Value ((generic r l).endCase.over m.place) := x

def asArg (m : Motive E r l) (x : Value m.argCase) :
    Value ((generic r l).argCase.over m.place) := x

def asRec (m : Motive E r l) (x : Value m.recCase) :
    Value ((generic r l).recCase.over m.place) :=
  x

def collect (m : Motive E r l) (h : Includes H Folds)
    (i : Value m.endCase) (s : Value m.argCase) (d : Value m.recCase) : Methods E r l :=
  ⟨m,h,m.asEnd i,m.asArg s,m.asRec d⟩

end Motive

end GeneralIIR.Builder.Plain

/-! Check the three methods at canonical argument telescopes. The last
argument of each nonterminal method is the genuine induction hypothesis. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat}

structure Fork (E : Stage H X) (r : Rank) (l k : Nat) where
  t : Target E r l
  carrier : TypeAt E k
  next : Value (carrier.arrow t.alg.sig)
  node : Value t.alg.sig

namespace Fork

def premise (s : Fork E r l k) := s.t.motive.hypothesis s.carrier s.next

def need (s : Fork E r l k) :=
  (s.t.up s.premise).expect (s.node.pull s.premise.drop)

def accept (s : Fork E r l k) (v : Value s.need) :
    Value (s.premise.arrow (s.t.motive.result s.node)) :=
  s.premise.lam ((s.t.up s.premise).give (s.node.pull s.premise.drop) v)

end Fork
namespace Target

def payload (q : Target E r l) := q.alg.p.O
def finish (q : Target E r l) :=
  let b := q.alg.up q.payload
  b.p.stop (CoreFields b.rules) q.payload.var
def endTarget (q : Target E r l) :=
  (q.up q.payload).expect q.finish
def endMethod (q : Target E r l) (v : Value q.endTarget) : Value q.motive.endCase :=
  q.payload.lam ((q.up q.payload).give q.finish v)

def domains (_q : Target E r l) := TypeAt.U E r.i

def choices (q : Target E r l) := q.domains.var.el.arrow (q.alg.up q.domains).sig

def ordinary (q : Target E r l) : Fork q.choices.bind r l r.i :=
  let v := (q.up q.domains).up q.choices
  let A := q.domains.var.el.pull q.choices.drop
  ⟨v,A,q.choices.var,v.alg.p.arg (CoreFields v.alg.rules) A q.choices.var⟩

def argMethod (q : Target E r l) (v : Value q.ordinary.need) : Value q.motive.argCase :=
  q.domains.lam (q.choices.lam (q.ordinary.accept v))

def obtained (q : Target E r l) :=
  (q.alg.up q.domains).p.outputs q.domains.var.el

def responses (q : Target E r l) := q.obtained.arrow (q.alg.up q.domains).sig

def recursive (q : Target E r l) : Fork q.responses.bind r l (max r.i r.j) :=
  let v := (q.up q.domains).up q.responses
  let A := q.domains.var.el.pull q.responses.drop
  ⟨v,q.obtained.pull q.responses.drop,q.responses.var,
    v.alg.p.recField (CoreFields v.alg.rules) A q.responses.var⟩

def recMethod (q : Target E r l) (v : Value q.recursive.need) : Value q.motive.recCase :=
  q.domains.lam (q.responses.lam (q.recursive.accept v))

end Target
end GeneralIIR.Builder.Plain

/-! Reduction of a spine of dependent lambdas after a change of base. -/
namespace GeneralIIR.Builder
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y}
    {i j : Nat}

theorem Bridge.beta (f : Bridge E F) (a : TypeAt F i) {b : TypeAt a.bind j}
    (body : Value b) (t : Value (a.over f)) :
    (f.apply a b ((a.lam body).over f) t).Path (body.over (f.snoc a t)) := by
  intro d h Γ x p
  exact (a.over f).beta (body.over (f.lift a)) t h p

theorem Bridge.reduce (f : Bridge E F) (a : TypeAt F i) {b : TypeAt a.bind j}
    {v : Value ((a.pi b).over f)} (body : Value b) (t : Value (a.over f))
    (e : v.Path ((a.lam body).over f)) :
    (f.apply a b v t).Path (body.over (f.snoc a t)) := by
  exact Value.Path.trans (Value.Path.atArg (a := a.over f) (b := b.over (f.lift a))
    (f := v) (g := (a.lam body).over f) e t) (f.beta a body t)

theorem TypeAt.atLambda (a : TypeAt E i) {b : TypeAt a.bind j}
    {v : Value (a.pi b)} (body : Value b) (t : Value a) (h : v.Path (a.lam body)) :
    (v.app t).Path (body.pull t.insert) :=
  Value.Path.trans (Value.Path.atArg (f := v) (g := a.lam body) h t) (a.beta body t)

end GeneralIIR.Builder

/-! A signature-algebra program and computation at the terminal node. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat}

structure Program (E : Stage H X) (r : Rank) (l : Nat) where
  t : Target E r l
  endValue : Value t.endTarget
  argValue : Value t.ordinary.need
  recValue : Value t.recursive.need

namespace Program

def methods (p : Program E r l) :=
  p.t.motive.collect (fun a => (p.t.alg.rules a).plain.toFolds)
    (p.t.endMethod p.endValue) (p.t.argMethod p.argValue) (p.t.recMethod p.recValue)

def eval (p : Program E r l) (S : Value p.t.alg.sig) : Value (p.t.expect S) :=
  p.t.receive S (p.methods.read S)

def onEnd (p : Program E r l) (o : Value p.t.alg.p.O) :=
  p.eval (p.t.alg.p.stop (CoreFields p.t.alg.rules) o)

theorem endBeta (p : Program E r l) (o : Value p.t.alg.p.O) :
    (p.onEnd o).Path (p.endValue.pull o.insert) := by
  let t := p.t.up p.t.payload
  let g := t.give p.t.finish p.endValue
  intro d a Γ x w
  obtain ⟨e⟩ := p.methods.forEnd (fun y => (p.t.alg.rules y).plain) o a w
  obtain ⟨b⟩ := p.t.payload.beta g o a w
  obtain ⟨c⟩ := p.t.compute (p.t.alg.p.stop (CoreFields p.t.alg.rules) o) a w
  exact ⟨(e.trans b).convert c⟩

theorem descendBeta (p : Program E r l) (A : TypeAt E k)
    (R : Value (A.arrow p.t.alg.sig)) (x : Value A) :
    (p.t.assume A R (p.methods.descend A R) x).Path
      (p.eval (A.call p.t.alg.sig R x)) := by
  let q := p.methods.up A
  let f := q.read ((A.pull A.drop).call q.m.sig (R.pull A.drop) A.var)
  intro d a Γ y w
  obtain ⟨b⟩ := A.beta f x a w
  obtain ⟨c⟩ := p.t.compute (A.call p.t.alg.sig R x) a w
  exact ⟨b.convert c⟩

end Program
end GeneralIIR.Builder.Plain

/-! Both branch equations instantiated with the actual continuation
and its induced hypotheses. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
namespace Program

def argArgs (p : Program E r l) (A : TypeAt E r.i) (R : Value (A.arrow p.t.alg.sig)) :=
  let f := A.name.insert.snoc p.t.choices R
  f.snoc p.t.ordinary.premise (p.methods.descend A R)

def onArg (p : Program E r l) (A : TypeAt E r.i) (R : Value (A.arrow p.t.alg.sig)) :=
  p.eval (p.t.alg.p.arg (CoreFields p.t.alg.rules) A R)

theorem argBeta (p : Program E r l) (A : TypeAt E r.i) (R : Value (A.arrow p.t.alg.sig)) :
    (p.onArg A R).Path (p.argValue.pull (p.argArgs A R)) := by
  let s := p.t.ordinary
  let v := (s.t.up s.premise).give (s.node.pull s.premise.drop) p.argValue
  let f := p.t.choices.lam (s.accept p.argValue)
  let u := A.name.insert.asBridge
  let h := p.methods.descend A R
  have first := @TypeAt.beta H X E _ _ p.t.domains _ f A.name
  have mid := @Bridge.reduce H H X _ E _ _ _ u p.t.choices _ _ (s.accept p.argValue) R first
  have last := @Bridge.reduce H H X _ E _ _ _ (u.snoc p.t.choices R) s.premise _ _ v h mid
  intro d a Γ x w
  obtain ⟨e⟩ := p.methods.forArg (fun y => (p.t.alg.rules y).plain) A R a w
  obtain ⟨b⟩ := last a w
  obtain ⟨c⟩ := p.t.compute (p.t.alg.p.arg (CoreFields p.t.alg.rules) A R) a w
  exact ⟨(e.trans b).convert c⟩

def recRecs (p : Program E r l) (A : TypeAt E r.i) (R : Value ((p.t.alg.p.outputs A).arrow p.t.alg.sig)) :=
  let f := A.name.insert.snoc p.t.responses R
  f.snoc p.t.recursive.premise (p.methods.descend (p.t.alg.p.outputs A) R)

def onRec (p : Program E r l) (A : TypeAt E r.i) (R : Value ((p.t.alg.p.outputs A).arrow p.t.alg.sig)) :=
  p.eval (p.t.alg.p.recField (CoreFields p.t.alg.rules) A R)

theorem recBeta (p : Program E r l) (A : TypeAt E r.i) (R : Value ((p.t.alg.p.outputs A).arrow p.t.alg.sig)) :
    (p.onRec A R).Path (p.recValue.pull (p.recRecs A R)) := by
  let s := p.t.recursive
  let v := (s.t.up s.premise).give (s.node.pull s.premise.drop) p.recValue
  let f := p.t.responses.lam (s.accept p.recValue)
  let u := A.name.insert.asBridge
  let h := p.methods.descend (p.t.alg.p.outputs A) R
  have first := @TypeAt.beta H X E _ _ p.t.domains _ f A.name
  have mid := @Bridge.reduce H H X _ E _ _ _ u p.t.responses _ _ (s.accept p.recValue) R first
  have last := @Bridge.reduce H H X _ E _ _ _ (u.snoc p.t.responses R) s.premise _ _ v h mid
  intro d a Γ x w
  obtain ⟨e⟩ := p.methods.forRec (fun y => (p.t.alg.rules y).plain) A R a w
  obtain ⟨b⟩ := last a w
  obtain ⟨c⟩ := p.t.compute (p.t.alg.p.recField (CoreFields p.t.alg.rules) A R) a w
  exact ⟨(e.trans b).convert c⟩

end Program
end GeneralIIR.Builder.Plain

/-! E in the ordinary case. The terminal value is the small unit
and the recursive field is the plain product A → X. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

theorem marked {k} {a : TypeAt E k} {x y : Value a} (e : x.code = y.code) : x = y := by
  cases x
  cases y
  cases e
  rfl

namespace Algebra

theorem pairs (q : Algebra E r) : Includes H Sums := fun p => (q.rules p).pairs.toSums
theorem atoms (q : Algebra E r) : Includes H Atoms := fun p => (q.rules p).toAtoms

def lastTy (q : Algebra E r) := one E q.atoms r.i

def inputTarget (q : Algebra E r) : Target E r (r.data+1) :=
  ⟨q,q.p.universe.pull q.sig.drop⟩

def endShape (q : Algebra E r) : Value q.inputTarget.endTarget :=
  (q.lastTy.pull q.inputTarget.payload.drop).name

def argFamily (q : Algebra E r) (A : TypeAt E r.i) (S : Value (A.arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis A S)) :=
  let v := q.up A
  let b := A.pull A.drop
  (v.inputTarget.assume b (S.pull A.drop) (h.pull A.drop) A.var).el

def argAt (q : Algebra E r) (A : TypeAt E r.i) (S : Value (A.arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis A S)) : TypeAt E r.data :=
  (A.pairing (q.argFamily A S h) q.pairs).grade (Nat.max_self _)

def argShape (q : Algebra E r) : Value q.inputTarget.ordinary.need :=
  let w := q.inputTarget
  let U := w.domains
  let R := w.choices
  let B := w.ordinary.premise
  let v := ((q.up U).up R).up B
  (v.argAt ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var).name

def recFamily (q : Algebra E r) (A : TypeAt E r.i)
    (S : Value ((q.p.outputs A).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A) S)) :=
  let C := q.field A
  let v := q.up C
  let a := A.pull C.drop
  let O := v.p.outputs a
  let t := v.values a C.var
  (v.inputTarget.assume O (S.pull C.drop) (h.pull C.drop) t).el

def recAt (q : Algebra E r) (A : TypeAt E r.i)
    (S : Value ((q.p.outputs A).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A) S)) : TypeAt E r.data :=
  ((q.field A).pairing (q.recFamily A S h) q.pairs).grade (Nat.max_self _)

def recShape (q : Algebra E r) : Value q.inputTarget.recursive.need :=
  let w := q.inputTarget
  let U := w.domains
  let R := w.responses
  let B := w.recursive.premise
  let v := ((q.up U).up R).up B
  (v.recAt ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var).name

def shapeProgram (q : Algebra E r) : Program E r (r.data+1) :=
  ⟨q.inputTarget,q.endShape,q.argShape,q.recShape⟩

def model (r : Rank) :=
  let p := formal Core r
  let b := p.universe
  Data.mk (p.up b) b.var

def sample (r : Rank) : Algebra (model r).readType.bind r :=
  let v := (model r).readType
  ⟨(model r).up v,id,v.var⟩

def frame (q : Algebra E r) : Bridge E (model r).readType.bind :=
  let f := q.p.instantiate q.rules
  (f.snoc (formal Core r).universe q.D.x).snoc (model r).readType q.out

theorem rebound (q : Algebra E r) : (sample r).over q.frame = q := rfl

def runner (q : Algebra E r) : Value q.inputTarget.motive.replies :=
  (sample r).shapeProgram.methods.fold.over q.frame

def pack (q : Algebra E r) (S : Value q.sig) : Value q.p.universe :=
  q.inputTarget.receive S (q.sig.cut q.inputTarget.motive.endpoint q.runner S)

def input (q : Algebra E r) (S : Value q.sig) := (q.pack S).el

set_option maxHeartbeats 800000 in
theorem readFold (q : Algebra E r) : q.shapeProgram.methods.fold.code = q.runner.code := rfl

theorem packed (q : Algebra E r) (S : Value q.sig) : q.shapeProgram.eval S = q.pack S := by
  have e : (q.shapeProgram.eval S).code = (q.pack S).code :=
    congrArg (fun f => Section.act q.sig.code q.inputTarget.motive.endpoint.code f S.code) q.readFold
  exact marked e

end Algebra
end GeneralIIR.Builder.Plain
