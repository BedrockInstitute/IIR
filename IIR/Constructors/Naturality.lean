module

public import IIR.Constructors.IndexedPrograms

@[expose] public section

set_option autoImplicit false

/-! The argument vector of an indexed signature fold. The product words
here come from the already formed declaration. This is a comparison
of displayed terms, so both annotations of every application count. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section
variable {l : Nat}

namespace Methods

def tagCode (r : Rank) (l : Nat) (a b : Word) : Word :=
  let m := generic r l
  let B := motiveAt r l
  let Z := TypeAt.U (root Fields) r.k
  let G := Z.var.el.family r.j
  let Y := B.pi m.clauses
  appCode (G.pi Y |>.code ((),a))
    (appCode (Z.pi (G.pi Y) |>.code ())
      (cst (.fold r.cfg l)) a) b

def matrix (r : Rank) (l : Nat) (a b P z s h : Word) : Word :=
  let n := generic r l
  let t := ((((),a),b),P)
  spine (((motiveAt r l).pi n.clauses).code (((),a),b)) (n.clauses.code t)
    (n.middleClause.code t) (n.lastClause.code t) (tagCode r l a b) P z s h

theorem spell (p : Methods E r l) (x : X) :
    p.fold.code x =
    matrix r l (p.m.par.I.code x) (p.m.par.O.code x) (p.m.demand.code x)
      (p.atEnd.code x) (p.atArg.code x) (p.atRec.code x) := rfl

end Methods

end GeneralIIR.Builder.Indexed

/-! Reading all annotations on the branch lambdas from the telescope.
The final three entries use the actual open method bodies. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section
variable {l : Nat}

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

end GeneralIIR.Builder.Indexed

/-! A uniform spelling of the two applications of the sum symbol. -/
namespace GeneralIIR.Builder
open Section Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {i j : Nat}

def pairWord (i j : Nat) (A B : Word) : Word :=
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

end GeneralIIR.Builder

/-! Application labels in the recursive branch before instantiation. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section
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
end GeneralIIR.Builder.Indexed

/-! The branch expression is invariant under reindexing all open data. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section
namespace Algebra

theorem moveFamily (q : Algebra F r) (s : Bridge E F) (A : TypeAt F r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R))
    (z : Value q.p.I) (x : X) (V : Word) :
    ((q.over s).recFamily (A.over s) (idx.over s) (R.over s) (h.over s) (z.over s)).code (x,V) =
    (q.recFamily A idx R h z).code (s.fn x,V) := by
  have e := (q.over s).expansion (A.over s) (idx.over s) (R.over s) (h.over s) (z.over s) x V
  refine e.trans (Eq.trans ?_ (q.expansion A idx R h z (s.fn x) V).symm)
  rfl

theorem moveTerm (q : Algebra F r) (s : Bridge E F) (A : TypeAt F r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R)) (x : X) :
    ((q.over s).recTerm (A.over s) (idx.over s) (R.over s) (h.over s)).code x =
    (q.recTerm A idx R h).code (s.fn x) := by
  let e := (q.over s).p.I
  let b := q.p.I
  let v := (q.up b)
  let t := s.lift b
  let W := (v.over t)
  let C := A.pull b.drop
  let I := idx.pull b.drop
  let T := R.pull b.drop
  let L := h.pull b.drop
  exact spellLambda (x := x) (y := s.fn x) (A := e) (B := b)
    (a := (TypeAt.U _ r.data).pull e.drop) (b := (TypeAt.U _ r.data).pull b.drop)
    (v := (W.recAt (C.over t) (I.over t) (T.over t) (L.over t) (b.var.over t)).name)
    (w := (v.recAt C I T L b.var).name)
    rfl (fun _ => rfl) fun z =>
      spellPair (x := (x,z)) (y := (s.fn x,z)) (A := W.field (C.over t) (I.over t))
        (B := v.field C I)
        (a := W.recFamily (C.over t) (I.over t) (T.over t) (L.over t) (b.var.over t))
        (b := v.recFamily C I T L b.var)
        W.pairs v.pairs rfl (v.moveFamily t C I T L b.var (x,z))

end Algebra
end GeneralIIR.Builder.Indexed

/-! Fully displayed words of a fold at two assignments. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section
variable {l : Nat}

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

end Algebra

def Algebra.slotCode (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R))
    (x : X) : Word := (q.recTerm A idx R h).code x

theorem Algebra.moveSlot (q : Algebra F r) (s : Bridge E F) (A : TypeAt F r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig))
    (h : Value (q.inputTarget.motive.hypothesis (q.p.outputs A idx) R)) (x : X) :
    (q.over s).slotCode (A.over s) (idx.over s) (R.over s) (h.over s) x =
    q.slotCode A idx R h (s.fn x) := q.moveTerm s A idx R h x

def kit (r : Rank) (I O X v A i f h : Word) : Word :=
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
  exact w.moveSlot s T Z (v.responses.var.pull B.drop) B.var x

theorem Algebra.slotSpelling (q : Algebra E r) (x : X) (A I R h : Word) :
      q.recShape.code ((((x,A),I),R),h) =
    kit r (q.p.I.code x) (q.p.O.code x) (q.D.x.code x) (q.out.code x) A I R h := by
  let v := q.inputTarget
  let B := v.recursive.premise
  let b := (((q.up v.domains).up v.routes).up v.responses).up B
  let T := ((v.domains.var.el.pull v.routes.drop).pull v.responses.drop).pull B.drop
  let Z := (v.routes.var.pull v.responses.drop).pull B.drop
  exact b.recordSlot T Z (v.responses.var.pull B.drop) B.var ((((x,A),I),R),h)

theorem Algebra.unshiftRec (q : Algebra F r) (s : Bridge E F) (x : X) (A I R h : Word) :
    (q.over s).recShape.code ((((x,A),I),R),h) = q.recShape.code ((((s.fn x,A),I),R),h) := by
  rw [Algebra.slotSpelling,Algebra.slotSpelling]
  rfl

theorem Algebra.unshift (q : Algebra F r) (s : Bridge E F) (x : X) :
    (q.over s).shapeProgram.methods.fold.code x = q.shapeProgram.methods.fold.code (s.fn x) :=
  Program.same _ x _ (s.fn x) rfl rfl rfl (q.unshiftEnd s x) (q.unshiftArg s x) (q.unshiftRec s x)

end GeneralIIR.Builder.Indexed

/-! A single template for all occurrences of a shape. Substitution
therefore changes just the four words supplied to the template. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section

namespace Algebra

def folded (r : Rank) (I O A v : Word) : Word :=
  (sample r).shapeProgram.methods.fold.code (((((),I),O),A),v)

def run (q : Algebra E r) : Obj X :=
  fun x => folded r (q.p.I.code x) (q.p.O.code x) (q.D.x.code x) (q.out.code x)

theorem readFold (q : Algebra E r) : q.shapeProgram.methods.fold.code = q.run := by
  funext x
  have e := (sample r).unshift q.frame x
  rw [rebound] at e
  exact e

def runner (q : Algebra E r) : Value q.inputTarget.motive.replies :=
  ⟨q.run,fun h => by rw [← q.readFold]; exact q.shapeProgram.methods.fold.ok h⟩

def pack (q : Algebra E r) (S : Value q.sig) : Value q.p.universe :=
  (q.inputTarget.receive S (q.sig.cut q.inputTarget.motive.endpoint q.runner S)).retype _
    (fun _ => rfl)

def input (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) :=
  q.p.I.fibre r.data (q.pack S) z

theorem packed (q : Algebra E r) (S : Value q.sig) : (q.extension S).code = (q.pack S).code := by
  exact congrArg (fun f => act q.sig.code q.inputTarget.motive.endpoint.code f S.code) q.readFold

theorem inputWords (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) :
    (q.shape S z).code = (q.input S z).code :=
  congrArg (fun f => act q.p.I.code ((TypeAt.U E r.data).pull q.p.I.drop).code f z.code)
    (q.packed S)

theorem toInput (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) :
    (q.shape S z).Path (q.input S z) := by
  intro d u
  change EqAt _ (q.shape S z).code (q.input S z).code _
  rw [q.inputWords]
  exact ((q.input S z).ok u).same

end Algebra
end GeneralIIR.Builder.Indexed

/-! Expose the application of the recursive fold in either branch. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

theorem marked {k} {a : TypeAt E k} {x y : Value a} (e : x.code = y.code) : x = y := by
  cases x
  cases y
  cases e
  rfl

namespace Algebra
variable {k : Nat}

/-- The hypothesis whose head is the common displayed template. -/
def recurse (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) :
    Value (q.inputTarget.motive.hypothesis A R) :=
  let a := A.pull A.drop
  let v := q.up A
  let t := a.call v.sig (R.pull A.drop) A.var
  A.lam (v.sig.cut v.inputTarget.motive.endpoint v.runner t)

theorem recurseAt (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) (x : X) :
    (q.shapeProgram.methods.descend A R).code x = (q.recurse A R).code x := by
  let a := A.pull A.drop
  let v := q.up A
  let t := a.call v.sig (R.pull A.drop) A.var
  let b := v.inputTarget.motive.endpoint
  let f := v.sig.cut b (q.shapeProgram.methods.fold.pull A.drop) t
  let g := v.sig.cut b v.runner t
  exact spellLambda (x := x) (y := x) (A := A) (B := A) (v := f) (w := g) rfl
    (fun _ => rfl) fun s =>
      congrArg (fun F => Section.act v.sig.code b.code F t.code (x,s))
        (show (q.shapeProgram.methods.fold.pull A.drop).code = v.runner.code from
          congrArg (fun G => G ∘ A.drop.fn) q.readFold)

theorem recurseEq (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) :
    q.shapeProgram.methods.descend A R = q.recurse A R := by
  have e := funext (q.recurseAt A R)
  exact marked e

theorem descendEquation (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig))
    (x : Value A) (z : Value q.p.I) :
    (q.p.I.fibre r.data ((q.inputTarget.assume A R (q.recurse A R) x).retype
      q.p.universe (fun _ => rfl)) z).Path (q.input (A.call q.sig R x) z) := by
  let g := q.inputTarget.assume A R (q.recurse A R) x
  let y := g.retype q.p.universe (fun _ => rfl)
  have hv : y.Path (q.pack (A.call q.sig R x)) := by
    let v := q.up A
    let t := (A.pull A.drop).call v.sig (R.pull A.drop) A.var
    intro d u Γ b w
    obtain ⟨a⟩ := A.beta (v.sig.cut v.inputTarget.motive.endpoint v.runner t) x u w
    obtain ⟨e⟩ := q.inputTarget.compute (A.call q.sig R x) u w
    exact ⟨a.convert e⟩
  intro d u Γ b w
  exact Value.Path.atArg (a := q.p.I) (b := (TypeAt.U E r.data).pull q.p.I.drop)
    (f := y) (g := q.pack (A.call q.sig R x)) hv z u w

end Algebra
end GeneralIIR.Builder.Indexed

/-! Reducing the recursive hypothesis under the binder of the sum.
The displayed dependent family has to agree at every open argument. -/
namespace GeneralIIR.Builder
theorem TypeAt.Path.grade {H : Requirement} {X : Type} {E : Stage H X} {i j}
    {a b : TypeAt E i} (p : i = j) (e : a.Path b) : (a.grade p).Path (b.grade p) := by
  cases p
  exact e
end GeneralIIR.Builder
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

namespace Algebra

def argTail (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) :=
  let u := q.up A
  let t := (A.pull A.drop).call u.sig (R.pull A.drop) A.var
  u.input t (z.pull A.drop)

def normalPair (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) : TypeAt E r.data :=
  (A.pairing (q.argTail A R z) q.pairs).grade (Nat.max_eq_right (Nat.le_max_left _ _))

def recTail (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (z : Value q.p.I) :=
  let C := q.field A idx
  let a := A.pull C.drop
  let b := idx.pull C.drop
  let u := q.up C
  let t := (u.p.outputs a b).call u.sig (R.pull C.drop) (u.values a b C.var)
  u.input t (z.pull C.drop)

def recPair (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (z : Value q.p.I) : TypeAt E r.data :=
  ((q.field A idx).pairing (q.recTail A idx R z) q.pairs).grade
    (Nat.max_self _)

theorem argTailEq (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) :
    (q.argFamily A R (q.recurse A R) z).Path (q.argTail A R z) := by
  intro d u Γ b w
  exact (q.up A).descendEquation (A.pull A.drop) (R.pull A.drop) A.var (z.pull A.drop) u w

theorem recTailEq (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (z : Value q.p.I) :
    (q.recFamily A idx R (q.recurse (q.p.outputs A idx) R) z).Path (q.recTail A idx R z) := by
  let C := q.field A idx
  let a := A.pull C.drop
  let b := idx.pull C.drop
  let u := q.up C
  intro d y Γ x w
  exact u.descendEquation (u.p.outputs a b) (R.pull C.drop) (u.values a b C.var)
    (z.pull C.drop) y w

theorem inputEnd (q : Algebra E r) (z : Value q.p.I) (o : Value (q.p.out z))
    (y : Value q.p.I) :
    (q.input (q.p.stop (CoreFields q.rules) z o) y).Path (q.lastTy z y) :=
  TypeAt.Path.trans (TypeAt.Path.swap (q.toInput _ _)) (q.shapeEnd z o y)

theorem inputArg (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) :
    (q.input (q.p.arg (CoreFields q.rules) A R) z).Path (q.normalPair A R z) := by
  have a := @shapeArgIn H X E r q A R z
  erw [q.recurseEq A R] at a
  apply TypeAt.Path.trans (TypeAt.Path.swap (q.toInput _ _))
  apply TypeAt.Path.trans a
  exact TypeAt.Path.grade _ (A.pairingCongr q.pairs (q.argTailEq A R z))

theorem inputRec (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (z : Value q.p.I) :
    (q.input (q.p.recField (CoreFields q.rules) A idx R) z).Path (q.recPair A idx R z) := by
  have a := @shapeRecIn H X E r q A idx R z
  erw [q.recurseEq (q.p.outputs A idx) R] at a
  apply TypeAt.Path.trans (TypeAt.Path.swap (q.toInput _ _))
  apply TypeAt.Path.trans a
  exact TypeAt.Path.grade _ ((q.field A idx).pairingCongr q.pairs (q.recTailEq A idx R z))

end Algebra
end GeneralIIR.Builder.Indexed
