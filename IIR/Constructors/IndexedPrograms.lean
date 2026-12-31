module

public import IIR.Constructors.OrdinaryPrograms

@[expose] public section

set_option autoImplicit false

/-! Building a signature fold from its displayed motive and its three
open terms. We preserve the literal lambda of the supplied motive. -/
namespace GeneralIIR.Builder.Indexed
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
  x.retype _ fun y => spellPi (x := y) (y := m.place.fn y)
    (A := TypeAt.U E r.i) (B := TypeAt.U (motiveAt r l).bind r.i)
    (a := m.recursiveSeed) (b := (generic r l).recursiveSeed) rfl fun A =>
      let T := TypeAt.U E r.i
      let V := TypeAt.U (motiveAt r l).bind r.i
      let a := m.up T
      let b := (generic r l).up V
      let g := a.par.maps T.var.el
      let h := b.par.maps V.var.el
      spellPi (x := (y,A)) (y := (m.place.fn y,A)) (A := g) (B := h)
        (a := a.recursiveMap T.var.el) (b := b.recursiveMap V.var.el) rfl fun I =>
          let z := a.up g
          let w := b.up h
          let U := T.var.el.pull g.drop
          let W := V.var.el.pull h.drop
          spellPi (x := ((y,A),I)) (y := ((m.place.fn y,A),I))
            (A := (z.par.outputs U g.var).arrow z.sig)
            (B := (w.par.outputs W h.var).arrow w.sig)
            (a := z.recursiveBody U g.var) (b := w.recursiveBody W h.var) rfl fun R =>
              let C := (z.par.outputs U g.var).arrow z.sig
              let D := (w.par.outputs W h.var).arrow w.sig
              let v := z.up C
              let u := w.up D
              let V₁ := U.pull C.drop
              let V₂ := W.pull D.drop
              let g₁ := g.var.pull C.drop
              let g₂ := h.var.pull D.drop
              spellFn (x := (((y,A),I),R)) (y := (((m.place.fn y,A),I),R))
                (A := v.hypothesis (v.par.outputs V₁ g₁) C.var)
                (B := u.hypothesis (u.par.outputs V₂ g₂) D.var)
                (a := v.result (v.par.recField v.ready V₁ g₁ C.var))
                (b := u.result (u.par.recField u.ready V₂ g₂ D.var)) rfl rfl

def collect (m : Motive E r l) (h : Includes H Folds)
    (i : Value m.endCase) (s : Value m.argCase) (d : Value m.recCase) : Methods E r l :=
  ⟨m,h,m.asEnd i,m.asArg s,m.asRec d⟩

end Motive

end GeneralIIR.Builder.Indexed

/-! Check the three methods at canonical argument telescopes. The last
argument of each nonterminal method is the genuine induction hypothesis. -/
namespace GeneralIIR.Builder.Indexed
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
end GeneralIIR.Builder.Indexed

/-! A signature-algebra program and computation at the terminal node. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat}

structure Program (E : Stage H X) (r : Rank) (l : Nat) where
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
  have first := @TypeAt.beta H X E _ _ p.t.atoms _ f z
  have later := @Bridge.reduce H H X _ E _ _ _ u p.t.payload _ _ g o first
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
end GeneralIIR.Builder.Indexed

/-! The displayed extension E at an arbitrary index. The recursive case
binds an entire family and passes its pointwise decoded values. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

namespace Algebra

theorem pairs (q : Algebra E r) : Includes H Sums := fun p => (q.rules p).pairs.toSums
theorem identities (q : Algebra E r) : Includes H Idents := fun p => (q.rules p).toIdents
theorem atoms (q : Algebra E r) : Includes H Atoms := fun p => (q.rules p).toAtoms

def equal (q : Algebra E r) (z y : Value q.p.I) := q.p.I.eqTyAt q.identities z y

def lastTy (q : Algebra E r) (z y : Value q.p.I) : TypeAt E r.data :=
  let D := q.equal z y
  let U := one E q.atoms r.i
  (D.pairing (U.pull D.drop) q.pairs).grade (Nat.max_comm _ _)

def endTerm (q : Algebra E r) (z : Value q.p.I) : Value q.p.universe :=
  let A := q.p.I
  A.lam ((q.up A).lastTy (z.pull A.drop) A.var).name

def inputTarget (q : Algebra E r) : Target E r (r.data+1) :=
  let p := q.p.universe.grade (j := r.data+1) (Nat.max_eq_right
    (Nat.le.step (Nat.le_max_right r.i r.k)))
  ⟨q,p.pull q.sig.drop⟩

def endShape (q : Algebra E r) : Value q.inputTarget.endTarget :=
  let w := q.inputTarget
  let v := (q.up w.atoms).up w.payload
  (v.endTerm (w.atoms.var.pull w.payload.drop)).retype _ (fun _ => rfl)

def argFamily (q : Algebra E r) (A : TypeAt E r.i) (S : Value (A.arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis A S)) (z : Value q.p.I) :=
  let v := q.up A
  let b := A.pull A.drop
  let g := v.inputTarget.assume b (S.pull A.drop) (h.pull A.drop) A.var
  v.p.I.fibre r.data (g.retype _ (fun _ => rfl)) (z.pull A.drop)

def argAt (q : Algebra E r) (A : TypeAt E r.i) (S : Value (A.arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis A S)) (z : Value q.p.I) : TypeAt E r.data :=
  (A.pairing (q.argFamily A S h z) q.pairs).grade (Nat.max_eq_right (Nat.le_max_left _ _))

def argTerm (q : Algebra E r) (A : TypeAt E r.i) (S : Value (A.arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis A S)) : Value q.p.universe :=
  let B := q.p.I
  B.lam ((q.up B).argAt (A.pull B.drop) (S.pull B.drop) (h.pull B.drop) B.var).name

def argShape (q : Algebra E r) : Value q.inputTarget.ordinary.need :=
  let w := q.inputTarget
  let U := w.domains
  let R := w.choices
  let B := w.ordinary.premise
  let v := ((q.up U).up R).up B
  (v.argTerm ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var).retype _ (fun _ => rfl)

def recFamily (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (S : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) S)) (z : Value q.p.I) :=
  let C := q.field A idx
  let v := q.up C
  let a := A.pull C.drop
  let b := idx.pull C.drop
  let O := v.p.outputs a b
  let t := v.values a b C.var
  let g := v.inputTarget.assume O (S.pull C.drop) (h.pull C.drop) t
  v.p.I.fibre r.data (g.retype _ (fun _ => rfl)) (z.pull C.drop)

def recAt (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (S : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) S))
    (z : Value q.p.I) : TypeAt E r.data :=
  ((q.field A idx).pairing (q.recFamily A idx S h z) q.pairs).grade
    (Nat.max_self _)

def recTerm (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (S : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) S)) : Value q.p.universe :=
  let B := q.p.I
  B.lam ((q.up B).recAt (A.pull B.drop) (idx.pull B.drop) (S.pull B.drop)
    (h.pull B.drop) B.var).name

def recShape (q : Algebra E r) : Value q.inputTarget.recursive.need :=
  let w := q.inputTarget
  let U := w.domains
  let G := w.routes
  let R := w.responses
  let B := w.recursive.premise
  let v := (((q.up U).up G).up R).up B
  (v.recTerm (((U.var.el.pull G.drop).pull R.drop).pull B.drop)
    ((G.var.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var).retype _ (fun _ => rfl)

def shapeProgram (q : Algebra E r) : Program E r (r.data+1) :=
  ⟨q.inputTarget,q.endShape,q.argShape,q.recShape⟩

def extension (q : Algebra E r) (S : Value q.sig) : Value q.p.universe :=
  (q.shapeProgram.eval S).retype _ (fun _ => rfl)

def shape (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) : TypeAt E r.data :=
  q.p.I.fibre r.data (q.extension S) z

end Algebra
end GeneralIIR.Builder.Indexed

/-! Structural comparison of annotations when a recursive method is
read from the formal telescope at an actual assignment. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section
variable {l : Nat}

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

end GeneralIIR.Builder.Indexed

/-! Both branch equations instantiated with the actual continuation
and its induced hypotheses. -/
namespace GeneralIIR.Builder.Indexed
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

def linked {d : Display} {Γ : Context} {a b c y u : Term}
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
  have fir := @TypeAt.beta H X E _ _ p.t.domains _ f A.name
  have sec := @Bridge.reduce H H X _ E _ _ _ u p.t.routes _ _ g idx fir
  have mid := @Bridge.reduce H H X _ E _ _ _ z p.t.responses _ _ (s.accept p.recValue) R sec
  have last := @Bridge.reduce H H X _ E _ _ _ (z.snoc p.t.responses R) s.premise _ _ v h mid
  intro d a Γ x w
  obtain ⟨e⟩ := p.methods.forRec (fun y => (p.t.alg.rules y).indexed) A idx R a w
  obtain ⟨b⟩ := last a w
  obtain ⟨c⟩ := p.t.compute (p.t.alg.p.recField (CoreFields p.t.alg.rules) A idx R) a w
  have relation := congrFun (align p.t.motive x (A.code x) (idx.code x) (R.code x)
    (p.methods.atRec.code x) (h.code x)) Γ
  exact ⟨(linked e relation b).convert c⟩

end Program
end GeneralIIR.Builder.Indexed

/-! Equations of E before application to the last index. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

namespace Algebra

theorem extensionEnd (q : Algebra E r) (z : Value q.p.I) (o : Value (q.p.out z)) :
    (q.extension (q.p.stop (CoreFields q.rules) z o)).Path (q.endTerm z) := by
  intro d u Γ x t
  exact q.shapeProgram.endBeta z o u t

theorem extensionArg (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) :
    (q.extension (q.p.arg (CoreFields q.rules) A R)).Path
      (q.argTerm A R (q.shapeProgram.methods.descend A R)) := by
  intro d u Γ x t
  exact q.shapeProgram.argBeta A R u t

theorem extensionRec (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) :
    (q.extension (q.p.recField (CoreFields q.rules) A idx R)).Path
      (q.recTerm A idx R (q.shapeProgram.methods.descend (q.p.outputs A idx) R)) := by
  intro d u Γ x t
  exact q.shapeProgram.recBeta A idx R u t

theorem shapeEnd (q : Algebra E r) (z : Value q.p.I) (o : Value (q.p.out z))
    (y : Value q.p.I) :
    (q.shape (q.p.stop (CoreFields q.rules) z o) y).Path (q.lastTy z y) := by
  let A := q.p.I
  intro d u Γ x t
  exact A.atLambda (v := q.extension (q.p.stop (CoreFields q.rules) z o))
    ((q.up A).lastTy (z.pull A.drop) A.var).name y (q.extensionEnd z o) u t

theorem shapeArgIn (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (y : Value q.p.I) :
    (q.shape (q.p.arg (CoreFields q.rules) A R) y).Path
      (q.argAt A R (q.shapeProgram.methods.descend A R) y) := by
  let B := q.p.I
  let h := q.shapeProgram.methods.descend A R
  intro d u Γ x t
  exact B.atLambda (v := q.extension (q.p.arg (CoreFields q.rules) A R))
    ((q.up B).argAt (A.pull B.drop) (R.pull B.drop) (h.pull B.drop) B.var).name
      y (q.extensionArg A R) u t

theorem shapeRecIn (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (y : Value q.p.I) :
    (q.shape (q.p.recField (CoreFields q.rules) A idx R) y).Path
      (q.recAt A idx R (q.shapeProgram.methods.descend (q.p.outputs A idx) R) y) := by
  let B := q.p.I
  let h := q.shapeProgram.methods.descend (q.p.outputs A idx) R
  intro d u Γ x t
  exact B.atLambda (v := q.extension (q.p.recField (CoreFields q.rules) A idx R))
    ((q.up B).recAt (A.pull B.drop) (idx.pull B.drop) (R.pull B.drop) (h.pull B.drop)
      B.var).name y (q.extensionRec A idx R) u t

end Algebra
end GeneralIIR.Builder.Indexed
