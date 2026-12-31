module

public import IIR.Constructors.Naturality

@[expose] public section

set_option autoImplicit false

/-! Normalized sums for ordinary E. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

namespace Algebra
variable {k : Nat}

def argTail (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) :=
  let u := q.up A
  let t := (A.pull A.drop).call u.sig (R.pull A.drop) A.var
  u.input t

def normalPair (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) : TypeAt E r.data :=
  (A.pairing (q.argTail A R) q.pairs).grade (Nat.max_self _)

def recTail (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) :=
  let C := q.field A
  let a := A.pull C.drop
  let u := q.up C
  let t := (u.p.outputs a).call u.sig (R.pull C.drop) (u.values a C.var)
  u.input t

def recPair (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) : TypeAt E r.data :=
  ((q.field A).pairing (q.recTail A R) q.pairs).grade (Nat.max_self _)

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
    q.shapeProgram.methods.descend A R = q.recurse A R := marked (funext (q.recurseAt A R))

theorem descendEquation (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig))
    (x : Value A) :
    (q.inputTarget.assume A R (q.recurse A R) x).Path (q.pack (A.call q.sig R x)) := by
  let v := q.up A
  let t := (A.pull A.drop).call v.sig (R.pull A.drop) A.var
  intro d u Γ b w
  obtain ⟨a⟩ := A.beta (v.sig.cut v.inputTarget.motive.endpoint v.runner t) x u w
  obtain ⟨e⟩ := q.inputTarget.compute (A.call q.sig R x) u w
  exact ⟨a.convert e⟩

theorem argTailEq (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) :
    (q.argFamily A R (q.recurse A R)).Path (q.argTail A R) := by
  intro d u Γ b w
  exact (q.up A).descendEquation (A.pull A.drop) (R.pull A.drop) A.var u w

theorem recTailEq (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) :
    (q.recFamily A R (q.recurse (q.p.outputs A) R)).Path (q.recTail A R) := by
  let C := q.field A
  let a := A.pull C.drop
  let u := q.up C
  intro d y Γ x w
  exact u.descendEquation (u.p.outputs a) (R.pull C.drop) (u.values a C.var) y w

end Algebra
end GeneralIIR.Builder.Plain

/-! Ordinary extension equations and data constructor. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

namespace Algebra

theorem inputEnd (q : Algebra E r) (o : Value q.p.O) :
    (q.input (q.p.stop (CoreFields q.rules) o)).Path q.lastTy := by
  have e := @Program.endBeta H X E r _ q.shapeProgram o
  unfold Program.onEnd at e
  erw [q.packed] at e
  intro d h Γ x w
  exact e h w

theorem inputArg (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) :
    (q.input (q.p.arg (CoreFields q.rules) A R)).Path (q.normalPair A R) := by
  have e : (q.shapeProgram.onArg A R).Path
      (q.argAt A R (q.shapeProgram.methods.descend A R)).name := by
    intro d h Γ x w
    exact q.shapeProgram.argBeta A R h w
  unfold Program.onArg at e
  erw [q.packed,q.recurseEq] at e
  apply TypeAt.Path.trans (B := q.argAt A R (q.recurse A R))
  case k => exact TypeAt.Path.grade _ (A.pairingCongr q.pairs (q.argTailEq A R))
  intro d h Γ x w
  exact e h w

theorem inputRec (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) :
    (q.input (q.p.recField (CoreFields q.rules) A R)).Path (q.recPair A R) := by
  have e : (q.shapeProgram.onRec A R).Path
      (q.recAt A R (q.shapeProgram.methods.descend (q.p.outputs A) R)).name := by
    intro d h Γ x w
    exact q.shapeProgram.recBeta A R h w
  unfold Program.onRec at e
  erw [q.packed,q.recurseEq] at e
  apply TypeAt.Path.trans (B := q.recAt A R (q.recurse (q.p.outputs A) R))
  case k => exact TypeAt.Path.grade _ ((q.field A).pairingCongr q.pairs (q.recTailEq A R))
  intro d h Γ x w
  exact e h w

def introSpine (q : Algebra E r) (S : Value q.sig) :=
  (q.input S).arrow q.D.x.el

end Algebra

def actualSig (r : Rank) :=
  (formal Reading r).sig (CoreSig (fun h => h.toCore))

def actualData (r : Rank) :=
  ((formal Reading r).up (actualSig r)).actual id (actualSig r).var

def introSeries (r : Rank) :=
  (actualData r).introSpine (actualSig r).var

def introBody (r : Rank) := (actualSig r).pi (introSeries r)
def introTy (r : Rank) := outer Reading r (introBody r)

structure Constructors (d : Display) : Prop extends Reading d where
  build (r : Rank) : (introTy r).row (.intro r.cfg) d

theorem exactIntro (r : Rank) :
    ((introTy r).code () []).erase = (IIR.Symbol.intro r.cfg).type := rfl

end GeneralIIR.Builder.Plain

/-! Supplying a previously checked constructor declaration and its
associated family of outputs at a given signature. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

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
end GeneralIIR.Builder.Plain

/-! The marked family constructor at its genuine index. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

def Algebra.inputArrow (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) :=
  (q.input S z).arrow (q.D.atIndex z)

def Algebra.introTail (q : Algebra E r) (S : Value q.sig) :=
  let B := q.p.I
  (q.up B).inputArrow (S.pull B.drop) B.var

def Algebra.introSpine (q : Algebra E r) (S : Value q.sig) :=
  q.p.I.pi (q.introTail S)

def actualSig (r : Rank) :=
  (formal Reading r).sig (CoreSig (fun h => h.toCore))

def actualData (r : Rank) :=
  ((formal Reading r).up (actualSig r)).actual id (actualSig r).var

def introSeries (r : Rank) :=
  (actualData r).introSpine (actualSig r).var

def introBody (r : Rank) := (actualSig r).pi (introSeries r)
def introTy (r : Rank) := outer Reading r (introBody r)

structure Constructors (d : Display) : Prop extends Reading d where
  build (r : Rank) : (introTy r).row (.intro r.cfg) d

theorem exactIntro (r : Rank) :
    ((introTy r).code () []).erase = (IIR.Symbol.intro r.cfg).type := rfl

end GeneralIIR.Builder.Indexed

/-! Path transport used at the end of an indexed description. -/
namespace GeneralIIR.Builder

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat}

namespace Mark
def invariant (m : Mark E i) (h : Includes H Reflections) (P : Value (m.base.family j)) :
    Value (m.motive h j) :=
  let a := m.base
  let t := (a.pull a.drop).fibre j (P.pull a.drop) a.var
  let b := m.joint h
  a.lam (b.lam (t.name.pull b.drop))

theorem fixed (m : Mark E i) (h : Includes H Reflections) (P : Value (m.base.family j))
    (y : Value m.base) (p : Value (m.same h y)) :
    (m.result h j (m.invariant h P) y p).Path (m.base.fibre j P y) := by
  let a := m.base
  let t := (a.pull a.drop).fibre j (P.pull a.drop) a.var
  let b := m.joint h
  let f := b.lam (t.name.pull b.drop)
  have first := @TypeAt.beta H X E _ _ a _ f y
  intro d u Γ x w
  exact y.insert.asBridge.reduce b (t.name.pull b.drop) p first u w

def carry (m : Mark E i) (h : Includes H Paths) (P : Value (m.base.family j))
    (y : Value m.base) (p : Value (m.same (underlying h) y))
    (t : Value (m.base.fibre j P m.elem)) : Value (m.base.fibre j P y) :=
  let s : Includes H Reflections := underlying h
  let x := t.cast (TypeAt.Path.swap (m.fixed s P m.elem (m.refl s)))
  (m.eliminate h j (m.invariant s P) x y p).cast (m.fixed s P y p)

end Mark
end GeneralIIR.Builder

/-! Projecting a position in the three computed extension families.
Conversion at a type equality leaves the annotated word intact. -/
namespace GeneralIIR.Builder.Indexed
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
end GeneralIIR.Builder.Indexed

/-! Motives depending on the input position through its index. These
cover F and IH. The map into IH has a further dependence on the input. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat}

structure Answer (E : Stage H X) (r : Rank) (l : Nat) where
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
end GeneralIIR.Builder.Indexed

/-! Binding the index and position of the two nonterminal clauses. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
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
end GeneralIIR.Builder.Indexed

/-! The output family F. Its terminal case uses the actual path out of
the last position, without assuming the two indices equal. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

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
end GeneralIIR.Builder.Indexed
