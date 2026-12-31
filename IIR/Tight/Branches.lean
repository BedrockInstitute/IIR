module

public import IIR.Tight.DerivedRules

@[expose] public section

set_option autoImplicit false

/-! Check the three methods at canonical argument telescopes. The last
argument of each nonterminal method is the genuine induction hypothesis. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat} [Fits l]

structure Fork (E : Stage H X) (r : Rank) (l k : Nat) [Fits l] where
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

def atoms (q : Target E r l) := q.alg.p.I
def payload (q : Target E r l) :=
  (q.alg.up q.atoms).p.out q.atoms.var
def finish (q : Target E r l) :=
  let a := q.alg.up q.atoms
  let b := a.up q.payload
  b.p.stop (CoreFields b.rules) (q.atoms.var.pull q.payload.drop) q.payload.var
def endTarget (q : Target E r l) :=
  ((q.up q.atoms).up q.payload).expect q.finish
def endMethod (q : Target E r l) (v : Value q.endTarget) : Value q.motive.endCase :=
  let u := (q.up q.atoms).up q.payload
  q.atoms.lam (q.payload.lam (u.give q.finish v))

def domains (_q : Target E r l) := TypeAt.U E r.i

def choices (q : Target E r l) := q.domains.var.el.arrow (q.alg.up q.domains).sig

def ordinary (q : Target E r l) : Fork q.choices.bind r l r.i :=
  let v := (q.up q.domains).up q.choices
  let A := q.domains.var.el.pull q.choices.drop
  ⟨v,A,q.choices.var,v.alg.p.arg (CoreFields v.alg.rules) A q.choices.var⟩

def argMethod (q : Target E r l) (v : Value q.ordinary.need) : Value q.motive.argCase :=
  q.domains.lam (q.choices.lam (q.ordinary.accept v))

def routes (q : Target E r l) := (q.alg.up q.domains).p.maps q.domains.var.el
def obtained (q : Target E r l) :=
  let p := ((q.alg.up q.domains).up q.routes).p
  p.outputs (q.domains.var.el.pull q.routes.drop) q.routes.var
def responses (q : Target E r l) :=
  q.obtained.arrow ((q.alg.up q.domains).up q.routes).sig

def recursive (q : Target E r l) : Fork q.responses.bind r l (max r.i r.j) :=
  let v := ((q.up q.domains).up q.routes).up q.responses
  let A := (q.domains.var.el.pull q.routes.drop).pull q.responses.drop
  let u := q.routes.var.pull q.responses.drop
  ⟨v,q.obtained.pull q.responses.drop,q.responses.var,
    v.alg.p.recField (CoreFields v.alg.rules) A u q.responses.var⟩

def recMethod (q : Target E r l) (v : Value q.recursive.need) : Value q.motive.recCase :=
  q.domains.lam (q.routes.lam (q.responses.lam (q.recursive.accept v)))
end Target
end GeneralIIR.Tight.Builder.Indexed

/-! Check the three methods at canonical argument telescopes. The last
argument of each nonterminal method is the genuine induction hypothesis. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat} [Fits l]

structure Fork (E : Stage H X) (r : Rank) (l k : Nat) [Fits l] where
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
end GeneralIIR.Tight.Builder.Plain

/-! A signature-algebra program and computation at the terminal node. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat} [Fits l]

structure Program (E : Stage H X) (r : Rank) (l : Nat) [Fits l] where
  t : Target E r l
  endValue : Value t.endTarget
  argValue : Value t.ordinary.need
  recValue : Value t.recursive.need

namespace Program

def methods (p : Program E r l) :=
  p.t.motive.collect (fun a => (p.t.alg.rules a).indexed.toFolds)
    (p.t.endMethod p.endValue) (p.t.argMethod p.argValue) (p.t.recMethod p.recValue)

def eval (p : Program E r l) (S : Value p.t.alg.sig) : Value (p.t.expect S) :=
  p.t.receive S (p.methods.read S)

def endArgs (p : Program E r l) (z : Value p.t.atoms) (o : Value (p.t.alg.p.out z)) :=
  z.insert.snoc p.t.payload o

def onEnd (p : Program E r l) (z : Value p.t.atoms) (o : Value (p.t.alg.p.out z)) :=
  p.eval (p.t.alg.p.stop (CoreFields p.t.alg.rules) z o)

theorem endBeta (p : Program E r l) (z : Value p.t.atoms) (o : Value (p.t.alg.p.out z)) :
    (p.onEnd z o).Path (p.endValue.pull (p.endArgs z o)) := by
  let t := (p.t.up p.t.atoms).up p.t.payload
  let g := t.give p.t.finish p.endValue
  let f := p.t.payload.lam g
  let u := z.insert.asBridge
  have first := @TypeAt.beta room H X E _ _ p.t.atoms _ f z
  have later := @Bridge.reduce room H H X _ E _ _ _ u p.t.payload _ _ g o first
  intro d a Γ x w
  obtain ⟨e⟩ := p.methods.forEnd (fun y => (p.t.alg.rules y).indexed) z o a w
  obtain ⟨b⟩ := later a w
  obtain ⟨c⟩ := p.t.compute (p.t.alg.p.stop (CoreFields p.t.alg.rules) z o) a w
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
end GeneralIIR.Tight.Builder.Indexed

/-! A signature-algebra program and computation at the terminal node. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat} [Fits l]

structure Program (E : Stage H X) (r : Rank) (l : Nat) [Fits l] where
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
end GeneralIIR.Tight.Builder.Plain

/-! Structural comparison of annotations when a recursive method is
read from the formal telescope at an actual assignment. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open GeneralIIR.Section
variable {l : Nat} [Fits l]

namespace Motive

def varType (_m : Motive E r l) := TypeAt.U E r.i
def nextMap (m : Motive E r l) := (m.up m.varType).par.maps m.varType.var.el
def head (m : Motive E r l) := (m.up m.varType).up m.nextMap
def varA (m : Motive E r l) := m.varType.var.el.pull m.nextMap.drop
def readout (m : Motive E r l) := m.head.par.outputs m.varA m.nextMap.var
def items (m : Motive E r l) := m.readout.arrow m.head.sig
def need (m : Motive E r l) := m.head.recursiveBody m.varA m.nextMap.var
def calls (m : Motive E r l) := m.head.recursiveStep m.varA m.nextMap.var
def gate (m : Motive E r l) := (m.up m.varType).recursiveMap m.varType.var.el

theorem needSpell (m : Motive E r l) (y : X) (A I R : Word) :
    m.need.code (((y,A),I),R) =
    (generic r l).need.code (((m.place.fn y,A),I),R) := by
  let n := generic r l
  let v := m.head.up m.items
  let u := n.head.up n.items
  let V₁ := m.varA.pull m.items.drop
  let V₂ := n.varA.pull n.items.drop
  let g₁ := m.nextMap.var.pull m.items.drop
  let g₂ := n.nextMap.var.pull n.items.drop
  exact spellFn (x := (((y,A),I),R)) (y := (((m.place.fn y,A),I),R))
    (A := v.hypothesis (v.par.outputs V₁ g₁) m.items.var)
    (B := u.hypothesis (u.par.outputs V₂ g₂) n.items.var)
    (a := v.result (v.par.recField v.ready V₁ g₁ m.items.var))
    (b := u.result (u.par.recField u.ready V₂ g₂ n.items.var)) rfl rfl

theorem callSpell (m : Motive E r l) (y : X) (A I : Word) :
    m.gate.code ((y,A),I) =
    (generic r l).gate.code ((m.place.fn y,A),I) :=
  spellPi (x := ((y,A),I)) (y := ((m.place.fn y,A),I))
    (A := m.items) (B := (generic r l).items)
    (a := m.need) (b := (generic r l).need) rfl (m.needSpell y A I)

theorem seedSpell (m : Motive E r l) (y : X) (A : Word) :
    m.recursiveSeed.code (y,A) =
    (generic r l).recursiveSeed.code (m.place.fn y,A) :=
  spellPi (x := (y,A)) (y := (m.place.fn y,A))
    (A := m.nextMap) (B := (generic r l).nextMap)
    (a := m.gate) (b := (generic r l).gate) rfl (m.callSpell y A)

theorem caseSpell (m : Motive E r l) (y : X) :
    m.recCase.code y = (generic r l).recCase.code (m.place.fn y) :=
  spellPi (x := y) (y := m.place.fn y) (A := m.varType) (B := (generic r l).varType)
    (a := m.recursiveSeed) (b := (generic r l).recursiveSeed) rfl (m.seedSpell y)

end Motive

def appCode (q f a : Word) : Word := fun Γ => match q Γ with
  | .pi D B => .app D B (f Γ) (a Γ)
  | _ => f Γ

def spine (q u v w f a b c h : Word) : Word :=
  appCode w (appCode v (appCode u (appCode q f a) b) c) h

theorem align (m : Motive E r l) (x : X) (A I R S h : Word) :
    let y := m.place.fn x
    let n := generic r l
    spine (n.recCase.code y) (n.recursiveSeed.code (y,A)) (n.gate.code ((y,A),I))
      (m.need.code (((x,A),I),R)) S A I R h =
    spine (m.recCase.code x) (m.recursiveSeed.code (x,A)) (m.gate.code ((x,A),I))
      (m.need.code (((x,A),I),R)) S A I R h := by
  dsimp only
  rw [m.caseSpell x, m.seedSpell x A, m.callSpell x A I]

end GeneralIIR.Tight.Builder.Indexed

/-! Both branch equations instantiated with the actual continuation
and its induced hypotheses. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat} [Fits l]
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
  have first := @TypeAt.beta room H X E _ _ p.t.domains _ f A.name
  have mid := @Bridge.reduce room H H X _ E _ _ _ u p.t.choices _ _ (s.accept p.argValue) R first
  have last := @Bridge.reduce room H H X _ E _ _ _ (u.snoc p.t.choices R) s.premise _ _ v h mid
  intro d a Γ x w
  obtain ⟨e⟩ := p.methods.forArg (fun y => (p.t.alg.rules y).indexed) A R a w
  obtain ⟨b⟩ := last a w
  obtain ⟨c⟩ := p.t.compute (p.t.alg.p.arg (CoreFields p.t.alg.rules) A R) a w
  exact ⟨(e.trans b).convert c⟩

def recArgs (p : Program E r l) (A : TypeAt E r.i) (idx : Value (p.t.alg.p.maps A))
    (R : Value ((p.t.alg.p.outputs A idx).arrow p.t.alg.sig)) :=
  let f := A.name.insert.snoc p.t.routes idx
  let g := f.snoc p.t.responses R
  g.snoc p.t.recursive.premise (p.methods.descend (p.t.alg.p.outputs A idx) R)

def onRec (p : Program E r l) (A : TypeAt E r.i) (idx : Value (p.t.alg.p.maps A))
    (R : Value ((p.t.alg.p.outputs A idx).arrow p.t.alg.sig)) :=
  p.eval (p.t.alg.p.recField (CoreFields p.t.alg.rules) A idx R)

def linked {d : Window} {Γ : Context} {a b c y u : Term}
    (e : Tree d (.term Γ a b u)) (p : b = c) (f : Tree d (.term Γ c y u)) :
    Tree d (.term Γ a y u) := by
  cases p
  exact e.trans f

set_option maxHeartbeats 600000 in
theorem recBeta (p : Program E r l) (A : TypeAt E r.i) (idx : Value (p.t.alg.p.maps A))
    (R : Value ((p.t.alg.p.outputs A idx).arrow p.t.alg.sig)) :
    (p.onRec A idx R).Path (p.recValue.pull (p.recArgs A idx R)) := by
  let s := p.t.recursive
  let v := (s.t.up s.premise).give (s.node.pull s.premise.drop) p.recValue
  let g := p.t.responses.lam (s.accept p.recValue)
  let f := p.t.routes.lam g
  let u := A.name.insert.asBridge
  let z := u.snoc p.t.routes idx
  let h := p.methods.descend (p.t.alg.p.outputs A idx) R
  have fir := @TypeAt.beta room H X E _ _ p.t.domains _ f A.name
  have sec := @Bridge.reduce room H H X _ E _ _ _ u p.t.routes _ _ g idx fir
  have mid := @Bridge.reduce room H H X _ E _ _ _ z p.t.responses _ _ (s.accept p.recValue) R sec
  have last := @Bridge.reduce room H H X _ E _ _ _ (z.snoc p.t.responses R) s.premise _ _ v h mid
  intro d a Γ x w
  obtain ⟨e⟩ := p.methods.forRec (fun y => (p.t.alg.rules y).indexed) A idx R a w
  obtain ⟨b⟩ := last a w
  obtain ⟨c⟩ := p.t.compute (p.t.alg.p.recField (CoreFields p.t.alg.rules) A idx R) a w
  have relation := congrFun (align p.t.motive x (A.code x) (idx.code x) (R.code x)
    (p.methods.atRec.code x) (h.code x)) Γ
  exact ⟨(linked e relation b).convert c⟩

end Program
end GeneralIIR.Tight.Builder.Indexed

/-! Both branch equations instantiated with the actual continuation
and its induced hypotheses. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat} [Fits l]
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
  have first := @TypeAt.beta room H X E _ _ p.t.domains _ f A.name
  have mid := @Bridge.reduce room H H X _ E _ _ _ u p.t.choices _ _ (s.accept p.argValue) R first
  have last := @Bridge.reduce room H H X _ E _ _ _ (u.snoc p.t.choices R) s.premise _ _ v h mid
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
  have first := @TypeAt.beta room H X E _ _ p.t.domains _ f A.name
  have mid := @Bridge.reduce room H H X _ E _ _ _ u p.t.responses _ _ (s.accept p.recValue) R first
  have last := @Bridge.reduce room H H X _ E _ _ _ (u.snoc p.t.responses R) s.premise _ _ v h mid
  intro d a Γ x w
  obtain ⟨e⟩ := p.methods.forRec (fun y => (p.t.alg.rules y).plain) A R a w
  obtain ⟨b⟩ := last a w
  obtain ⟨c⟩ := p.t.compute (p.t.alg.p.recField (CoreFields p.t.alg.rules) A R) a w
  exact ⟨(e.trans b).convert c⟩

end Program
end GeneralIIR.Tight.Builder.Plain
