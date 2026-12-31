module

public import IIR.Tight.Branches

@[expose] public section

set_option autoImplicit false

/-! The displayed extension E at an arbitrary index. The recursive case
binds an entire family and passes its pointwise decoded values. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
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

variable [Fits (r.data+1)]

def inputTarget (q : Algebra E r) : Target E r (r.data+1) :=
  let p := q.p.universe.grade (j := r.data+1) (Nat.max_eq_right
    (Nat.le.step (Nat.le_max_right r.i r.k)))
  ⟨q,p.pull q.sig.drop⟩

def moveInput {k a} (q : Algebra E r) (B : TypeAt E a) (A : TypeAt E k)
    (R : Value (A.arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis A R)) :
    Value ((q.up B).inputTarget.motive.hypothesis (A.pull B.drop) (R.pull B.drop)) :=
  (h.pull B.drop).retype _ (fun _ => rfl)

def freshInput {k} (q : Algebra E r) (A : TypeAt E k)
    (R : Value (A.arrow q.sig)) :
    let B := q.inputTarget.motive.hypothesis A R
    Value ((q.up B).inputTarget.motive.hypothesis (A.pull B.drop) (R.pull B.drop)) :=
  let B := q.inputTarget.motive.hypothesis A R
  B.var.retype _ (fun _ => rfl)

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
  B.lam ((q.up B).argAt (A.pull B.drop) (S.pull B.drop) (q.moveInput B A S h) B.var).name

def argShape (q : Algebra E r) : Value q.inputTarget.ordinary.need :=
  let w := q.inputTarget
  let U := w.domains
  let R := w.choices
  let B := w.ordinary.premise
  let a := (q.up U).up R
  let v := a.up B
  let h := a.freshInput (U.var.el.pull R.drop) R.var
  (v.argTerm ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) h).retype _ (fun _ => rfl)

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
    (q.moveInput B (q.p.outputs A idx) S h) B.var).name

def recShape (q : Algebra E r) : Value q.inputTarget.recursive.need :=
  let w := q.inputTarget
  let U := w.domains
  let G := w.routes
  let R := w.responses
  let B := w.recursive.premise
  let a := ((q.up U).up G).up R
  let v := a.up B
  let h := a.freshInput (w.obtained.pull R.drop) R.var
  (v.recTerm (((U.var.el.pull G.drop).pull R.drop).pull B.drop)
    ((G.var.pull R.drop).pull B.drop) (R.var.pull B.drop) h).retype _ (fun _ => rfl)

def shapeProgram (q : Algebra E r) : Program E r (r.data+1) :=
  ⟨q.inputTarget,q.endShape,q.argShape,q.recShape⟩

def extension (q : Algebra E r) (S : Value q.sig) : Value q.p.universe :=
  (q.shapeProgram.eval S).retype _ (fun _ => rfl)

def shape (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) : TypeAt E r.data :=
  q.p.I.fibre r.data (q.extension S) z

end Algebra
end GeneralIIR.Tight.Builder.Indexed

/-! E in the ordinary case. The terminal value is the small unit
and the recursive field is the plain product A → X. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

omit [Fits 0] in
theorem marked {k} {a : TypeAt E k} {x y : Value a} (e : x.code = y.code) : x = y := by
  cases x
  cases y
  cases e
  rfl

namespace Algebra

theorem pairs (q : Algebra E r) : Includes H Sums := fun p => (q.rules p).pairs.toSums
theorem atoms (q : Algebra E r) : Includes H Atoms := fun p => (q.rules p).toAtoms

def lastTy (q : Algebra E r) := one E q.atoms r.i

variable [Fits (r.data+1)]

def inputTarget (q : Algebra E r) : Target E r (r.data+1) :=
  ⟨q,q.p.universe.pull q.sig.drop⟩

def freshInput {k} (q : Algebra E r) (A : TypeAt E k)
    (R : Value (A.arrow q.sig)) :
    let B := q.inputTarget.motive.hypothesis A R
    Value ((q.up B).inputTarget.motive.hypothesis (A.pull B.drop) (R.pull B.drop)) :=
  let B := q.inputTarget.motive.hypothesis A R
  B.var.retype _ (fun _ => rfl)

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
  let a := (q.up U).up R
  let v := a.up B
  let h := a.freshInput (U.var.el.pull R.drop) R.var
  (v.argAt ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) h).name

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
  let a := (q.up U).up R
  let v := a.up B
  let h := a.freshInput (w.obtained.pull R.drop) R.var
  (v.recAt ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) h).name

def shapeProgram (q : Algebra E r) : Program E r (r.data+1) :=
  ⟨q.inputTarget,q.endShape,q.argShape,q.recShape⟩

def model (r : Rank) [Fits (r.data+1)] :=
  let p := formal Core r
  let b := p.universe
  Data.mk (p.up b) b.var

def sample (r : Rank) [Fits (r.data+1)] : Algebra (model r).readType.bind r :=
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
    congrArg (fun f => GeneralIIR.Section.act q.sig.code q.inputTarget.motive.endpoint.code f S.code) q.readFold
  exact marked e

end Algebra
end GeneralIIR.Tight.Builder.Plain

/-! Equations of E before application to the last index. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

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
    ((q.up B).argAt (A.pull B.drop) (R.pull B.drop) (q.moveInput B A R h) B.var).name
      y (q.extensionArg A R) u t

theorem shapeRecIn (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (y : Value q.p.I) :
    (q.shape (q.p.recField (CoreFields q.rules) A idx R) y).Path
      (q.recAt A idx R (q.shapeProgram.methods.descend (q.p.outputs A idx) R) y) := by
  let B := q.p.I
  let h := q.shapeProgram.methods.descend (q.p.outputs A idx) R
  intro d u Γ x t
  exact B.atLambda (v := q.extension (q.p.recField (CoreFields q.rules) A idx R))
    ((q.up B).recAt (A.pull B.drop) (idx.pull B.drop) (R.pull B.drop) (q.moveInput B (q.p.outputs A idx) R h)
      B.var).name y (q.extensionRec A idx R) u t

end Algebra
end GeneralIIR.Tight.Builder.Indexed

/-! The argument vector of an indexed signature fold. The product words
here come from the already formed declaration. This is a comparison
of displayed terms, so both annotations of every application count. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open GeneralIIR.Section
variable {l : Nat} [Fits l]

namespace Methods

def tagCode (r : Rank) (l : Nat) [Fits l] (a b : Word) : Word :=
  let m := generic r l
  let B := motiveAt r l
  let Z := TypeAt.U (root Fields) r.k
  let G := Z.var.el.family r.j
  let Y := B.pi m.clauses
  appCode (G.pi Y |>.code ((),a))
    (appCode (Z.pi (G.pi Y) |>.code ())
      (cst (.fold r.cfg l)) a) b

def matrix (r : Rank) (l : Nat) [Fits l] (a b P z s h : Word) : Word :=
  let n := generic r l
  let t := ((((),a),b),P)
  spine (((motiveAt r l).pi n.clauses).code (((),a),b)) (n.clauses.code t)
    (n.middleClause.code t) (n.lastClause.code t) (tagCode r l a b) P z s h

theorem spell (p : Methods E r l) (x : X) :
    p.fold.code x =
    matrix r l (p.m.par.I.code x) (p.m.par.O.code x) (p.m.demand.code x)
      (p.atEnd.code x) (p.atArg.code x) (p.atRec.code x) := rfl

end Methods

end GeneralIIR.Tight.Builder.Indexed

/-! Reading all annotations on the branch lambdas from the telescope.
The final three entries use the actual open method bodies. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open GeneralIIR.Section
variable {l : Nat} [Fits l]

def source (t : Word) : Word := fun Γ => match t Γ with
  | .pi a _ => a
  | _ => t Γ

def lamCode (t : Word) (f : Word → Word) : Word := fun Γ =>
  match t Γ with
  | .pi a b => .lam a b (f (bound (source t) Γ.length) (a :: Γ))
  | _ => t Γ

namespace Program

def last (p : Program E r l) (x : X) : Word :=
  let m := generic r l
  let y := p.t.motive.place.fn x
  lamCode (m.endCase.code y) fun z =>
    lamCode (m.finalBody.code (y,z)) fun o => p.endValue.code ((x,z),o)

def first (p : Program E r l) (x : X) : Word :=
  let m := generic r l
  let y := p.t.motive.place.fn x
  lamCode (m.argCase.code y) fun A =>
    lamCode (m.nonrecSeed.code (y,A)) fun R =>
      lamCode (((m.up m.varType).nonrecBody m.varType.var.el).code ((y,A),R)) fun h =>
        p.argValue.code (((x,A),R),h)

def roll (p : Program E r l) (x : X) : Word :=
  let m := p.t.motive
  lamCode (m.recCase.code x) fun A =>
    lamCode (m.recursiveSeed.code (x,A)) fun I =>
      lamCode (m.gate.code ((x,A),I)) fun R =>
        lamCode (m.need.code (((x,A),I),R)) fun h =>
          p.recValue.code ((((x,A),I),R),h)

def fixed (p : Program E r l) (x : X) : Word :=
  let m := generic r l
  let y := p.t.motive.place.fn x
  lamCode (m.recCase.code y) fun A =>
    lamCode (m.recursiveSeed.code (y,A)) fun I =>
      lamCode (m.gate.code ((y,A),I)) fun R =>
        lamCode (m.need.code (((y,A),I),R)) fun h =>
          p.recValue.code ((((x,A),I),R),h)

theorem lastOk (p : Program E r l) (x : X) : p.methods.atEnd.code x = p.last x := rfl
theorem firstOk (p : Program E r l) (x : X) : p.methods.atArg.code x = p.first x := rfl
theorem rolled (p : Program E r l) (x : X) : p.methods.atRec.code x = p.roll x := rfl

theorem fixedOk (p : Program E r l) (x : X) : p.methods.atRec.code x = p.fixed x := by
  rw [p.rolled x]
  dsimp only [roll,fixed]
  simp only [Motive.caseSpell p.t.motive, Motive.seedSpell p.t.motive,
    Motive.callSpell p.t.motive, Motive.needSpell p.t.motive]

theorem spell (p : Program E r l) (x : X) :
    p.methods.fold.code x =
    Methods.matrix r l (p.t.alg.p.I.code x) (p.t.alg.p.O.code x) (p.t.motive.demand.code x)
      (p.last x) (p.first x) (p.fixed x) := by
  rw [Methods.spell,p.lastOk,p.firstOk,p.fixedOk]
  rfl

end Program

end GeneralIIR.Tight.Builder.Indexed

/-! A uniform spelling of the two applications of the sum symbol. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
open GeneralIIR.Section Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {i j : Nat} [Fits i] [Fits j]

def pairWord (i j : Nat) [Fits i] [Fits j] (A B : Word) : Word :=
  let Z := TypeAt.U (root empty) i
  let E := (Z.var.el.family j).arrow (TypeAt.U Z.bind (max i j))
  appCode (E.code ((),A)) (appCode ((Z.pi E).code ()) (cst (.sigma i j)) A) B

theorem pairSpelling (A : TypeAt E i) (b : TypeAt A.bind j) (s : Includes H Sums) (x : X) :
    (A.pairing b s).code x = pairWord i j (A.code x) ((A.lam b.name).code x) := rfl

theorem spellPair {x : X} {y : Y} {A : TypeAt E i} {B : TypeAt F i}
    {a : TypeAt A.bind j} {b : TypeAt B.bind j}
    (r : Includes H Sums) (s : Includes J Sums) (h : A.code x = B.code y)
    (p : ∀ t, a.code (x,t) = b.code (y,t)) :
    (A.pairing a r).code x = (B.pairing b s).code y := by
  have w : (A.lam a.name).code x = (B.lam b.name).code y :=
    spellLambda (x := x) (y := y) (A := A) (B := B) (v := a.name) (w := b.name)
      h (fun _ => rfl) p
  rw [pairSpelling,pairSpelling,h,w]

end GeneralIIR.Tight.Builder

/-! Application labels in the recursive branch before instantiation. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section
namespace Algebra

def passed (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (S : Value ((q.p.outputs A idx).arrow q.sig)) :=
  q.inputTarget.motive.hypothesis (q.p.outputs A idx) S

theorem spelling (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (S : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) S))
    (z : Value q.p.I) (x : X) (V : Word) :
    let C := q.field A idx
    let v := q.up C
    let a := A.pull C.drop
    let b := idx.pull C.drop
    let t := v.values a b C.var
    (q.recFamily A idx S h z).code (x,V) =
    appCode (q.p.universe.code x) (appCode ((v.passed a b (S.pull C.drop)).code (x,V))
      (h.code x) (t.code (x,V))) (z.code x) := rfl

theorem expansion (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (S : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) S))
    (z : Value q.p.I) (x : X) (V : Word) :
    let C := q.field A idx
    let v := q.up C
    let a := A.pull C.drop
    let b := idx.pull C.drop
    let t := v.values a b C.var
    (q.recFamily A idx S h z).code (x,V) =
    appCode (q.p.universe.code x) (appCode ((q.passed A idx S).code x)
      (h.code x) (t.code (x,V))) (z.code x) := by
  rw [spelling]
  rfl

end Algebra
end GeneralIIR.Tight.Builder.Indexed

/-! The branch expression is invariant under reindexing all open data. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section
namespace Algebra

def moveAcross {k} (q : Algebra F r) (s : Bridge E F) (A : TypeAt F k)
    (R : Value (A.arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis A R)) :
    Value ((q.over s).inputTarget.motive.hypothesis (A.over s) (R.over s)) :=
  (h.over s).retype _ (fun _ => rfl)

theorem moveFamily (q : Algebra F r) (s : Bridge E F) (A : TypeAt F r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R))
    (z : Value q.p.I) (x : X) (V : Word) :
    ((q.over s).recFamily (A.over s) (idx.over s) (R.over s) (q.moveAcross s (q.p.outputs A idx) R h) (z.over s)).code (x,V) =
    (q.recFamily A idx R h z).code (s.fn x,V) := by
  have e := (q.over s).expansion (A.over s) (idx.over s) (R.over s) (q.moveAcross s (q.p.outputs A idx) R h) (z.over s) x V
  refine e.trans (Eq.trans ?_ (q.expansion A idx R h z (s.fn x) V).symm)
  rfl

theorem moveTerm (q : Algebra F r) (s : Bridge E F) (A : TypeAt F r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R)) (x : X) :
    ((q.over s).recTerm (A.over s) (idx.over s) (R.over s) (q.moveAcross s (q.p.outputs A idx) R h)).code x =
    (q.recTerm A idx R h).code (s.fn x) := by
  let e := (q.over s).p.I
  let b := q.p.I
  let v := (q.up b)
  let t := s.lift b
  let W := (v.over t)
  let C := A.pull b.drop
  let I := idx.pull b.drop
  let T := R.pull b.drop
  let L := q.moveInput b (q.p.outputs A idx) R h
  exact spellLambda (x := x) (y := s.fn x) (A := e) (B := b)
    (a := (TypeAt.U _ r.data).pull e.drop) (b := (TypeAt.U _ r.data).pull b.drop)
    (v := (W.recAt (C.over t) (I.over t) (T.over t) (v.moveAcross t (v.p.outputs C I) T L) (b.var.over t)).name)
    (w := (v.recAt C I T L b.var).name)
    rfl (fun _ => rfl) fun z =>
      spellPair (x := (x,z)) (y := (s.fn x,z)) (A := W.field (C.over t) (I.over t))
        (B := v.field C I)
        (a := W.recFamily (C.over t) (I.over t) (T.over t) (v.moveAcross t (v.p.outputs C I) T L) (b.var.over t))
        (b := v.recFamily C I T L b.var)
        W.pairs v.pairs rfl (v.moveFamily t C I T L b.var (x,z))

end Algebra
end GeneralIIR.Tight.Builder.Indexed

/-! Fully displayed words of a fold at two assignments. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section
variable {l : Nat} [Fits l]

omit [Fits (r.data+1)] in
theorem Program.same (p : Program E r l) (x : X) (q : Program F r l) (y : Y)
    (a : p.t.alg.p.I.code x = q.t.alg.p.I.code y)
    (b : p.t.alg.p.O.code x = q.t.alg.p.O.code y)
    (c : p.t.motive.demand.code x = q.t.motive.demand.code y)
    (e : ∀ z o, p.endValue.code ((x,z),o) = q.endValue.code ((y,z),o))
    (s : ∀ A R h, p.argValue.code (((x,A),R),h) = q.argValue.code (((y,A),R),h))
    (d : ∀ A I R h, p.recValue.code ((((x,A),I),R),h) = q.recValue.code ((((y,A),I),R),h)) :
    p.methods.fold.code x = q.methods.fold.code y := by
  have z : p.t.motive.place.fn x = q.t.motive.place.fn y := by
    change ((((),p.t.alg.p.I.code x),p.t.alg.p.O.code x),p.t.motive.demand.code x) =
           ((((),q.t.alg.p.I.code y),q.t.alg.p.O.code y),q.t.motive.demand.code y)
    rw [a,b,c]
  rw [p.spell x,q.spell y,a,b,c]
  dsimp only [last,first,fixed]
  simp only [z,e,s,d]

theorem Algebra.unshiftEnd (q : Algebra F r) (s : Bridge E F) (x : X) (z o : Word) :
    (q.over s).endShape.code ((x,z),o) = q.endShape.code ((s.fn x,z),o) := rfl

theorem Algebra.unshiftArg (q : Algebra F r) (s : Bridge E F) (x : X) (A R h : Word) :
    (q.over s).argShape.code (((x,A),R),h) = q.argShape.code (((s.fn x,A),R),h) := rfl

namespace Algebra

def model (r : Rank) [Fits (r.data+1)] :=
  let p := formal Core r
  let b := p.universe
  Data.mk (p.up b) b.var

def sample (r : Rank) [Fits (r.data+1)] : Algebra (model r).readType.bind r :=
  let v := (model r).readType
  ⟨(model r).up v,id,v.var⟩

def frame (q : Algebra E r) : Bridge E (model r).readType.bind :=
  let f := q.p.instantiate q.rules
  (f.snoc (formal Core r).universe q.D.x).snoc (model r).readType q.out

theorem rebound (q : Algebra E r) : (sample r).over q.frame = q := rfl

end Algebra

def Algebra.slotCode (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R))
    (x : X) : Word := (q.recTerm A idx R h).code x

theorem Algebra.moveSlot (q : Algebra F r) (s : Bridge E F) (A : TypeAt F r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R)) (x : X) :
    (q.over s).slotCode (A.over s) (idx.over s) (R.over s) (q.moveAcross s (q.p.outputs A idx) R h) x =
    q.slotCode A idx R h (s.fn x) := q.moveTerm s A idx R h x

def kit (r : Rank) [Fits (r.data+1)] (I O X v A i f h : Word) : Word :=
  (Algebra.sample r).recShape.code (((((((((),I),O),X),v),A),i),f),h)

theorem Algebra.recordSlot (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R)) (x : X) :
    q.slotCode A idx R h x = kit r (q.p.I.code x) (q.p.O.code x)
      (q.D.x.code x) (q.out.code x) (A.code x) (idx.code x) (R.code x) (h.code x) := by
  let p := sample r
  let v := p.inputTarget
  let B := v.recursive.premise
  let w := (((p.up v.domains).up v.routes).up v.responses).up B
  let T := ((v.domains.var.el.pull v.routes.drop).pull v.responses.drop).pull B.drop
  let Z := (v.routes.var.pull v.responses.drop).pull B.drop
  let a := q.frame.snoc v.domains A.name
  let b := a.snoc v.routes idx
  let c := b.snoc v.responses R
  let s := c.snoc B h
  let y := ((p.up v.domains).up v.routes).up v.responses
  exact w.moveSlot s T Z (v.responses.var.pull B.drop) (y.freshInput (v.obtained.pull v.responses.drop) v.responses.var) x

theorem Algebra.slotSpelling (q : Algebra E r) (x : X) (A I R h : Word) :
      q.recShape.code ((((x,A),I),R),h) =
    kit r (q.p.I.code x) (q.p.O.code x) (q.D.x.code x) (q.out.code x) A I R h := by
  let v := q.inputTarget
  let B := v.recursive.premise
  let b := (((q.up v.domains).up v.routes).up v.responses).up B
  let T := ((v.domains.var.el.pull v.routes.drop).pull v.responses.drop).pull B.drop
  let Z := (v.routes.var.pull v.responses.drop).pull B.drop
  let y := ((q.up v.domains).up v.routes).up v.responses
  exact b.recordSlot T Z (v.responses.var.pull B.drop) (y.freshInput (v.obtained.pull v.responses.drop) v.responses.var) ((((x,A),I),R),h)

theorem Algebra.unshiftRec (q : Algebra F r) (s : Bridge E F) (x : X) (A I R h : Word) :
    (q.over s).recShape.code ((((x,A),I),R),h) = q.recShape.code ((((s.fn x,A),I),R),h) := by
  rw [Algebra.slotSpelling,Algebra.slotSpelling]
  rfl

theorem Algebra.unshift (q : Algebra F r) (s : Bridge E F) (x : X) :
    (q.over s).shapeProgram.methods.fold.code x = q.shapeProgram.methods.fold.code (s.fn x) :=
  Program.same _ x _ (s.fn x) rfl rfl rfl (q.unshiftEnd s x) (q.unshiftArg s x) (q.unshiftRec s x)

end GeneralIIR.Tight.Builder.Indexed
