module

public import IIR.Tight.Opening

@[expose] public section

set_option autoImplicit false

/-!
## Indexed signatures

The parameter telescope contains I and O, with independent levels k and j.
The domain level i need not coincide with either. An instance of the
telescope supplies the original two arguments and all their labels.
-/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]

structure Rank where
  i : Nat
  j : Nat
  k : Nat
  enough : max (max (i+1) j) k + 1 ≤ room.cap

instance lowRank (r : Rank) : Fits r.i := ⟨by have := r.enough; omega⟩
instance outRank (r : Rank) : Fits r.j := ⟨by have := r.enough; omega⟩
instance indexRank (r : Rank) : Fits r.k := ⟨by have := r.enough; omega⟩

def Rank.cfg (r : Rank) : IIR.Levels := ⟨.indexed r.k,r.i,r.j⟩
abbrev Rank.data (r : Rank) : Nat := max r.i r.k
abbrev Rank.sig (r : Rank) : Nat := max (max (r.i+1) r.j) r.k

instance signatureRank (r : Rank) : Fits r.sig := ⟨r.enough⟩

variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

structure Params (E : Stage H X) (r : Rank) where
  I : TypeAt E r.k
  O : Value (I.family r.j)

def Params.out (p : Params E r) (z : Value p.I) := p.I.fibre r.j p.O z

def Params.over (p : Params F r) (m : Bridge E F) : Params E r :=
  ⟨p.I.over m,p.O.over m⟩

def Params.pull {D : Stage H Y} (p : Params D r) (m : Move E D) : Params E r :=
  p.over m.asBridge

def Params.up (p : Params E r) {l} (A : TypeAt E l) : Params A.bind r := p.pull A.drop

abbrev scope (J : Requirement) (r : Rank) := parameters (root J) r.k r.j

def formal (J : Requirement) (r : Rank) : Params (scope J r) r :=
  let p := skeleton (root J) r.k r.j
  ⟨p.base,p.sort⟩

def outer (J : Requirement) (r : Rank) {l} (a : TypeAt (scope J r) l) :=
  bindBoth (root J) r.k r.j a

def quantify (J : Requirement) (r : Rank) {l} (a : Clause (scope J r) l) :=
  closeBoth (root J) r.k r.j a

def Params.instantiate (p : Params E r) (s : Includes H J) : Bridge E (scope J r) :=
  let T := TypeAt.U (root J) r.k
  ((Bridge.top E s).snoc T p.I.name).snoc (T.var.el.family r.j) p.O

def Params.use (p : Params E r) (s : Includes H J) {l} (a : TypeAt (scope J r) l)
    (c : IIR.Symbol) (w : Includes H ((outer J r a).row c)) :
    Value (a.over (p.instantiate s)) :=
  let T := TypeAt.U (root J) r.k
  let B := T.var.el.family r.j
  let u := (outer J r a).symbol E c s w
  let f := Bridge.top E s
  let v := f.apply T (B.pi a) u p.I.name
  (f.snoc T p.I.name).apply B a v p.O

theorem Params.openLaw (p : Params E r) (s : Includes H J) {l} (q : Clause (scope J r) l)
    (c : IIR.Rule) (w : Includes H ((quantify J r q).claim c)) :
    (q.over (p.instantiate s)).holds := by
  let T := TypeAt.U (root J) r.k
  let B := T.var.el.family r.j
  let f := Bridge.top E s
  have ok : ((T.close (B.close q)).over f).holds :=
    Bridge.start E s (quantify J r q) c w
  have v : ((B.close q).over (f.snoc T p.I.name)).holds :=
    f.feed T (B.close q) p.I.name ok
  intro d h Γ x z
  exact (f.snoc T p.I.name).feed B q p.O v h z

def family (r : Rank) := TypeAt.U (scope empty r) r.sig
def sigTy (r : Rank) := outer empty r (family r)

structure Signature (d : Display) : Prop where
  declaration (r : Rank) : (sigTy r).row (.sig r.cfg) d

def Params.sig (p : Params E r) (h : Includes H Signature) : TypeAt E r.sig :=
  (p.use (J := empty) (fun _ => True.intro) (family r)
    (.sig r.cfg) (fun a => (h a).declaration r)).el

theorem exactSig (r : Rank) : ((sigTy r).code () []).erase = (IIR.Symbol.sig r.cfg).type := rfl

end GeneralIIR.Tight.Builder.Indexed

/-! The three signature constructors with both the ordinary family
and the dependent vector of decoded recursive outputs. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

def Params.stopTail (p : Params E r) (h : Includes H Signature) (z : Value p.I) :=
  (p.out z).arrow (p.sig h)

def Params.stopBody (p : Params E r) (h : Includes H Signature) :=
  (p.up p.I).stopTail h p.I.var

def stopTy (r : Rank) :=
  let p := formal Signature r
  outer Signature r (p.I.pi (p.stopBody id))

def Params.source (p : Params E r) (h : Includes H Signature) (A : TypeAt E r.i) :=
  A.arrow (p.sig h)

def Params.argTail (p : Params E r) (h : Includes H Signature) (A : TypeAt E r.i) :=
  (p.source h A).arrow (p.sig h)

def Params.argBody (p : Params E r) (h : Includes H Signature) :=
  let T := TypeAt.U E r.i
  (p.up T).argTail h T.var.el

def argTy (r : Rank) :=
  let p := formal Signature r
  let T := TypeAt.U (scope Signature r) r.i
  outer Signature r (T.pi (p.argBody id))

def Params.maps (p : Params E r) (A : TypeAt E r.i) := A.arrow p.I

def Params.outputs (p : Params E r) (A : TypeAt E r.i) (g : Value (p.maps A)) :=
  let f := (A.pull A.drop).call (p.up A).I (g.pull A.drop) A.var
  A.pi ((p.up A).out f)

def Params.series (p : Params E r) (h : Includes H Signature) (A : TypeAt E r.i)
    (g : Value (p.maps A)) := (p.outputs A g).arrow (p.sig h)

def Params.recTail (p : Params E r) (h : Includes H Signature) (A : TypeAt E r.i)
    (g : Value (p.maps A)) := (p.series h A g).arrow (p.sig h)

def Params.recMap (p : Params E r) (h : Includes H Signature) (A : TypeAt E r.i) :=
  let G := p.maps A
  (p.up G).recTail h (A.pull G.drop) G.var

def Params.recBody (p : Params E r) (h : Includes H Signature) :=
  let T := TypeAt.U E r.i
  let q := p.up T
  (q.maps T.var.el).pi (q.recMap h T.var.el)

def recTy (r : Rank) :=
  let p := formal Signature r
  let T := TypeAt.U (scope Signature r) r.i
  outer Signature r (T.pi (p.recBody id))

structure Fields (d : Display) : Prop extends Signature d where
  stop (r : Rank) : (stopTy r).row (.stop r.cfg) d
  arg (r : Rank) : (argTy r).row (.arg r.cfg) d
  recField (r : Rank) : (recTy r).row (.recField r.cfg) d

theorem visible (h : Includes H Fields) : Includes H Signature := fun a => (h a).toSignature

def Params.stop (p : Params E r) (h : Includes H Fields) (z : Value p.I)
    (o : Value (p.out z)) : Value (p.sig (visible h)) :=
  let q := formal Signature r
  let b := q.stopBody id
  let x := p.use (visible h) (q.I.pi b) (.stop r.cfg) (fun a => (h a).stop r)
  let f := p.instantiate (visible h)
  let y := f.apply q.I b x z
  (p.out z).call (p.sig (visible h)) y o

def Params.arg (p : Params E r) (h : Includes H Fields) (A : TypeAt E r.i)
    (R : Value (p.source (visible h) A)) : Value (p.sig (visible h)) :=
  let b := (formal Signature r).argBody id
  let T := TypeAt.U (scope Signature r) r.i
  let x := p.use (visible h) (T.pi b) (.arg r.cfg) (fun a => (h a).arg r)
  let f := p.instantiate (visible h)
  let y := f.apply T b x A.name
  (p.source (visible h) A).call (p.sig (visible h)) y R

def Params.recField (p : Params E r) (h : Includes H Fields) (A : TypeAt E r.i)
    (idx : Value (p.maps A))
    (R : Value (p.series (visible h) A idx)) : Value (p.sig (visible h)) :=
  let T := TypeAt.U (scope Signature r) r.i
  let q := formal Signature r
  let b := q.recBody id
  let x := p.use (visible h) (T.pi b) (.recField r.cfg) (fun a => (h a).recField r)
  let f := p.instantiate (visible h)
  let y := f.apply T b x A.name
  let q₀ := q.up T
  let a := T.var.el
  let z := (f.snoc T A.name).apply (q₀.maps a) (q₀.recMap id a) y idx
  (p.series (visible h) A idx).call (p.sig (visible h)) z R

theorem exactFields (r : Rank) :
    ((stopTy r).code () []).erase = (IIR.Symbol.stop r.cfg).type ∧
    ((argTy r).code () []).erase = (IIR.Symbol.arg r.cfg).type ∧
    ((recTy r).code () []).erase = (IIR.Symbol.recField r.cfg).type :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder.Indexed

/-! Induction hypotheses for a continuator are indexed by its actual
domain. In the last case this is the whole product of output values. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat} [Fits l]

structure Motive (E : Stage H X) (r : Rank) (l : Nat) [Fits l] where
  par : Params E r
  ready : Includes H Fields
  demand : Value ((par.sig (visible ready)).family l)

namespace Motive

def sig (m : Motive E r l) := m.par.sig (visible m.ready)
def result (m : Motive E r l) (t : Value m.sig) := m.sig.fibre l m.demand t

def pull {G : Stage H Y} (m : Motive G r l) (u : Move E G) : Motive E r l :=
  ⟨m.par.pull u,m.ready,m.demand.pull u⟩

def up (m : Motive E r l) {k} (a : TypeAt E k) := m.pull a.drop

def outputEq (m : Motive E r l) (z : Value m.par.I) :=
  let B := m.par.out z
  let n := m.up B
  n.result (n.par.stop n.ready (z.pull B.drop) B.var)

def finalAt (m : Motive E r l) (z : Value m.par.I) :=
  (m.par.out z).pi (m.outputEq z)

def finalBody (m : Motive E r l) := (m.up m.par.I).finalAt m.par.I.var

def endCase (m : Motive E r l) := m.par.I.pi m.finalBody

def hypothesisBody (m : Motive E r l) {k} (a : TypeAt E k) (R : Value (a.arrow m.sig)) :=
  let n := m.up a
  n.result ((a.pull a.drop).call n.sig (R.pull a.drop) a.var)

def hypothesis (m : Motive E r l) {k} (a : TypeAt E k) (R : Value (a.arrow m.sig)) :=
  a.pi (m.hypothesisBody a R)

def nonrecAt (m : Motive E r l) (A : TypeAt E r.i)
    (R : Value (A.arrow m.sig)) :=
  (m.hypothesis A R).arrow (m.result (m.par.arg m.ready A R))

def nonrecBody (m : Motive E r l) (A : TypeAt E r.i) :=
  let S := A.arrow m.sig
  (m.up S).nonrecAt (A.pull S.drop) S.var

def nonrecStep (m : Motive E r l) (A : TypeAt E r.i) :=
  (A.arrow m.sig).pi (m.nonrecBody A)

def nonrecSeed (m : Motive E r l) :=
  let T := TypeAt.U E r.i
  (m.up T).nonrecStep T.var.el

def argCase (m : Motive E r l) := (TypeAt.U E r.i).pi m.nonrecSeed

def recursiveAt (m : Motive E r l) (A : TypeAt E r.i) (idx : Value (m.par.maps A))
    (R : Value ((m.par.outputs A idx).arrow m.sig)) :=
  (m.hypothesis (m.par.outputs A idx) R).arrow (m.result (m.par.recField m.ready A idx R))

def recursiveBody (m : Motive E r l) (A : TypeAt E r.i) (idx : Value (m.par.maps A)) :=
  let S := (m.par.outputs A idx).arrow m.sig
  (m.up S).recursiveAt (A.pull S.drop) (idx.pull S.drop) S.var

def recursiveStep (m : Motive E r l) (A : TypeAt E r.i) (idx : Value (m.par.maps A)) :=
  ((m.par.outputs A idx).arrow m.sig).pi (m.recursiveBody A idx)

def recursiveMap (m : Motive E r l) (A : TypeAt E r.i) :=
  let D := m.par.maps A
  (m.up D).recursiveStep (A.pull D.drop) D.var

def recursiveGate (m : Motive E r l) (A : TypeAt E r.i) :=
  (m.par.maps A).pi (m.recursiveMap A)

def recursiveSeed (m : Motive E r l) :=
  let T := TypeAt.U E r.i
  (m.up T).recursiveGate T.var.el

def recCase (m : Motive E r l) := (TypeAt.U E r.i).pi m.recursiveSeed

def endpoint (m : Motive E r l) := (m.up m.sig).result m.sig.var
def replies (m : Motive E r l) := m.sig.pi m.endpoint

def lastClause (m : Motive E r l) := m.recCase.arrow m.replies
def middleClause (m : Motive E r l) := m.argCase.arrow m.lastClause
def clauses (m : Motive E r l) := m.endCase.arrow m.middleClause

end Motive

def Params.motive (p : Params E r) (h : Includes H Fields) (l : Nat) [Fits l] :=
  (p.sig (visible h)).family l

def motiveAt (r : Rank) (l : Nat) [Fits l] :=
  let p := formal Fields r
  p.motive id l

def generic (r : Rank) (l : Nat) [Fits l] : Motive (motiveAt r l).bind r l :=
  let D := motiveAt r l
  ⟨(formal Fields r).up D,id,D.var⟩

def foldTy (r : Rank) (l : Nat) [Fits l] :=
  outer Fields r ((motiveAt r l).pi (generic r l).clauses)

structure Folds (d : Display) : Prop extends Fields d where
  scheme (r : Rank) (l : Nat) [Fits l] : (foldTy r l).row (.fold r.cfg l) d

theorem exactFold (r : Rank) (l : Nat) [Fits l] :
    ((foldTy r l).code () []).erase = (IIR.Symbol.fold r.cfg l).type := rfl

end GeneralIIR.Tight.Builder.Indexed

/-! A single checked fold at an arbitrary first-class signature. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat} [Fits l]

def Motive.place (m : Motive E r l) :=
  let f := m.par.instantiate m.ready
  f.snoc (motiveAt r l) m.demand

structure Methods (E : Stage H X) (r : Rank) (l : Nat) [Fits l] where
  m : Motive E r l
  auth : Includes H Folds
  atEnd : Value ((generic r l).endCase.over m.place)
  atArg : Value ((generic r l).argCase.over m.place)
  atRec : Value ((generic r l).recCase.over m.place)

def useArrow (f : Bridge E F) {i j} (a : TypeAt F i) (b : TypeAt F j)
    (u : Value ((a.arrow b).over f)) (x : Value (a.over f)) : Value (b.over f) :=
  f.apply a (b.pull a.drop) u x

namespace Methods

def pull {G : Stage H Y} (m : Methods G r l) (u : Move E G) : Methods E r l :=
  ⟨m.m.pull u,m.auth,m.atEnd.pull u,m.atArg.pull u,m.atRec.pull u⟩

def up (m : Methods E r l) {i} (a : TypeAt E i) := m.pull a.drop

def start (g : Methods E r l) : Value ((generic r l).clauses.over g.m.place) :=
  let b := motiveAt r l
  let q := (generic r l).clauses
  let h := g.m.par.use g.m.ready (b.pi q) (.fold r.cfg l)
    (fun p => (g.auth p).scheme r l)
  (g.m.par.instantiate g.m.ready).apply b q h g.m.demand

def endStep (g : Methods E r l) : Value ((generic r l).middleClause.over g.m.place) :=
  let m := generic r l
  useArrow g.m.place m.endCase m.middleClause g.start g.atEnd

def argStep (g : Methods E r l) : Value ((generic r l).lastClause.over g.m.place) :=
  let m := generic r l
  useArrow g.m.place m.argCase m.lastClause g.endStep g.atArg

def fold (g : Methods E r l) : Value g.m.replies :=
  let m := generic r l
  useArrow g.m.place m.recCase m.replies g.argStep g.atRec

def read (g : Methods E r l) (S : Value g.m.sig) : Value (g.m.result S) :=
  g.m.sig.cut g.m.endpoint g.fold S

def descend (g : Methods E r l) {k} (a : TypeAt E k) (R : Value (a.arrow g.m.sig)) :
    Value (g.m.hypothesis a R) :=
  let v := g.up a
  a.lam (v.read ((a.pull a.drop).call v.m.sig (R.pull a.drop) a.var))

def finish (g : Methods E r l) (z : Value g.m.par.I) (o : Value (g.m.par.out z)) :
    Value (g.m.result (g.m.par.stop g.m.ready z o)) :=
  let m := generic r l
  let f := g.m.place
  let v := f.apply m.par.I m.finalBody g.atEnd z
  let n := m.up m.par.I
  (f.snoc m.par.I z).apply (n.par.out m.par.I.var) (n.outputEq m.par.I.var) v o

def plain (g : Methods E r l) (A : TypeAt E r.i) (S : Value (A.arrow g.m.sig)) :
    Value (g.m.result (g.m.par.arg g.m.ready A S)) :=
  let m := generic r l
  let φ := g.m.place
  let U := TypeAt.U (motiveAt r l).bind r.i
  let v := φ.apply U m.nonrecSeed g.atArg A.name
  let f := φ.snoc U A.name
  let n := m.up U
  let T := U.var.el
  let w := f.apply (T.arrow n.sig) (n.nonrecBody T) v S
  (g.m.hypothesis A S).call (g.m.result (g.m.par.arg g.m.ready A S)) w (g.descend A S)

def recursive (g : Methods E r l) (A : TypeAt E r.i) (idx : Value (g.m.par.maps A))
    (S : Value ((g.m.par.outputs A idx).arrow g.m.sig)) :
    Value (g.m.result (g.m.par.recField g.m.ready A idx S)) :=
  let m := generic r l
  let φ := g.m.place
  let U := TypeAt.U (motiveAt r l).bind r.i
  let v := φ.apply U m.recursiveSeed g.atRec A.name
  let f := φ.snoc U A.name
  let n := m.up U
  let G := n.par.maps U.var.el
  let w := f.apply G (n.recursiveMap U.var.el) v idx
  let b := f.snoc G idx
  let k := n.up G
  let T := U.var.el.pull G.drop
  let I := k.par.outputs T G.var
  let z := b.apply (I.arrow k.sig) (k.recursiveBody T G.var) w S
  let B := g.m.par.outputs A idx
  (g.m.hypothesis B S).call (g.m.result (g.m.par.recField g.m.ready A idx S)) z (g.descend B S)

end Methods
end GeneralIIR.Tight.Builder.Indexed

/-! A shared formal context for the three signature equations. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l j : Nat} [Fits l]

namespace Formals

def predicate (r : Rank) (l : Nat) [Fits l] :=
  (formal Folds r).motive Folds.toFields l

def query (r : Rank) (l : Nat) [Fits l] : Motive (predicate r l).bind r l :=
  let A := predicate r l
  ⟨(formal Folds r).up A,Folds.toFields,A.var⟩

def first (r : Rank) (l : Nat) [Fits l] :=
  (generic r l).endCase.over (query r l).place

def second (r : Rank) (l : Nat) [Fits l] :=
  let u := (query r l).up (first r l)
  (generic r l).argCase.over u.place

def third (r : Rank) (l : Nat) [Fits l] :=
  let u := ((query r l).up (first r l)).up (second r l)
  (generic r l).recCase.over u.place

abbrev level (r : Rank) (l : Nat) [Fits l] := (third r l).bind

def method (r : Rank) (l : Nat) [Fits l] : Methods (level r l) r l :=
  let a := first r l
  let b := second r l
  let c := third r l
  let u := (((query r l).up a).up b).up c
  ⟨u,id,(a.var.pull b.drop).pull c.drop,b.var.pull c.drop,c.var⟩

def wrap (c : Clause (level r l) j) :=
  (predicate r l).close ((first r l).close ((second r l).close ((third r l).close c)))

def close (c : Clause (level r l) j) := quantify Folds r (wrap c)

def provide (g : Methods E r l) : Bridge E (level r l) :=
  let f := g.m.par.instantiate g.auth
  let u := f.snoc (predicate r l) g.m.demand
  let v := u.snoc (first r l) g.atEnd
  let w := v.snoc (second r l) g.atArg
  w.snoc (third r l) g.atRec

theorem acquire (g : Methods E r l) (c : Clause (level r l) j) (x : IIR.Rule)
    (w : Includes H ((close c).claim x)) : (c.over (provide g)).holds := by
  let f := g.m.par.instantiate g.auth
  let A := predicate r l
  let B := first r l
  let C := second r l
  let D := third r l
  let u := f.snoc A g.m.demand
  let v := u.snoc B g.atEnd
  let z := v.snoc C g.atArg
  have a : ((wrap c).over f).holds := g.m.par.openLaw g.auth (wrap c) x w
  have b : ((B.close (C.close (D.close c))).over u).holds :=
    f.feed A _ g.m.demand a
  have k : ((C.close (D.close c)).over v).holds := u.feed B _ g.atEnd b
  have t : ((D.close c).over z).holds := v.feed C _ g.atArg k
  intro d e Γ y p
  exact z.feed D c g.atRec t e p

end Formals
end GeneralIIR.Tight.Builder.Indexed

/-! The three open equations of the first-class signature eliminator.
The induction variables in the recursive branch range over the result
product, including its map of indices. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat} [Fits l]

namespace Methods

def atEndLaw (g : Methods E r l) (z : Value g.m.par.I) (o : Value (g.m.par.out z)) :
    Clause E l :=
  ⟨_,g.read (g.m.par.stop g.m.ready z o),g.finish z o⟩

def atArgLaw (g : Methods E r l) (A : TypeAt E r.i) (S : Value (A.arrow g.m.sig)) :
    Clause E l :=
  ⟨_,g.read (g.m.par.arg g.m.ready A S),g.plain A S⟩

def atRecLaw (g : Methods E r l) (A : TypeAt E r.i) (idx : Value (g.m.par.maps A))
    (S : Value ((g.m.par.outputs A idx).arrow g.m.sig)) : Clause E l :=
  ⟨_,g.read (g.m.par.recField g.m.ready A idx S),g.recursive A idx S⟩

end Methods

namespace Formals

def label (r : Rank) (l : Nat) [Fits l] := (method r l).m.par.I
def actual (r : Rank) (l : Nat) [Fits l] :=
  let B := label r l
  ((method r l).up B).m.par.out B.var
def stopLeaf (r : Rank) (l : Nat) [Fits l] :=
  let B := label r l
  let T := actual r l
  (((method r l).up B).up T).atEndLaw (B.var.pull T.drop) T.var
def stopLaw (r : Rank) (l : Nat) [Fits l] :=
  close ((label r l).close ((actual r l).close (stopLeaf r l)))

def domain (r : Rank) (l : Nat) [Fits l] := TypeAt.U (level r l) r.i
def ordinary (r : Rank) (l : Nat) [Fits l] :=
  let A := domain r l
  A.var.el.arrow ((method r l).up A).m.sig
def argLeaf (r : Rank) (l : Nat) [Fits l] :=
  let A := domain r l
  let S := ordinary r l
  (((method r l).up A).up S).atArgLaw (A.var.el.pull S.drop) S.var
def argLaw (r : Rank) (l : Nat) [Fits l] :=
  close ((domain r l).close ((ordinary r l).close (argLeaf r l)))

def pick (r : Rank) (l : Nat) [Fits l] :=
  let A := domain r l
  ((method r l).up A).m.par.maps A.var.el
def continuation (r : Rank) (l : Nat) [Fits l] :=
  let A := domain r l
  let B := pick r l
  let m := (((method r l).up A).up B).m
  (m.par.outputs (A.var.el.pull B.drop) B.var).arrow m.sig
def recLeaf (r : Rank) (l : Nat) [Fits l] :=
  let A := domain r l
  let B := pick r l
  let S := continuation r l
  ((((method r l).up A).up B).up S).atRecLaw ((A.var.el.pull B.drop).pull S.drop)
    (B.var.pull S.drop) S.var
def recLaw (r : Rank) (l : Nat) [Fits l] :=
  close ((domain r l).close ((pick r l).close ((continuation r l).close (recLeaf r l))))

def Literal {J : Requirement} {k : Nat} (c : Clause (root J) k) (r : IIR.Rule) : Prop :=
  (c.ty.code () []).erase = IIR.Write.run r.law.ty ∧
  (c.lhs.code () []).erase = IIR.Write.run r.law.lhs ∧
  (c.rhs.code () []).erase = IIR.Write.run r.law.rhs

theorem exactStop (r : Rank) (l : Nat) [Fits l] : Literal (stopLaw r l) (.stop r.cfg l) :=
  ⟨rfl,rfl,rfl⟩
theorem exactArg (r : Rank) (l : Nat) [Fits l] : Literal (argLaw r l) (.arg r.cfg l) :=
  ⟨rfl,rfl,rfl⟩
theorem exactRec (r : Rank) (l : Nat) [Fits l] : Literal (recLaw r l) (.recField r.cfg l) :=
  ⟨rfl,rfl,rfl⟩

end Formals

structure Laws (d : Display) : Prop extends Folds d where
  endEq (r : Rank) (l : Nat) [Fits l] : (Formals.stopLaw r l).claim (.stop r.cfg l) d
  argEq (r : Rank) (l : Nat) [Fits l] : (Formals.argLaw r l).claim (.arg r.cfg l) d
  recEq (r : Rank) (l : Nat) [Fits l] : (Formals.recLaw r l).claim (.recField r.cfg l) d

end GeneralIIR.Tight.Builder.Indexed

/-! Specializing the three equations in an arbitrary open assignment. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat} [Fits l]

open Formals
namespace Methods

theorem forEnd (g : Methods E r l) (h : Includes H Laws)
    (z : Value g.m.par.I) (o : Value (g.m.par.out z)) :
    (g.atEndLaw z o).holds := by
  let B := label r l
  let T := actual r l
  let f := provide g
  let q := stopLeaf r l
  have v : ((B.close (T.close q)).over f).holds :=
    acquire g _ (.stop r.cfg l) (fun p => (h p).endEq r l)
  have w : ((T.close q).over (f.snoc B z)).holds := f.feed B _ z v
  intro d a Γ x u
  exact (f.snoc B z).feed T q o w a u

theorem forArg (g : Methods E r l) (h : Includes H Laws)
    (A : TypeAt E r.i) (S : Value (A.arrow g.m.sig)) :
    (g.atArgLaw A S).holds := by
  let B := domain r l
  let T := ordinary r l
  let f := provide g
  let q := argLeaf r l
  have v : ((B.close (T.close q)).over f).holds :=
    acquire g _ (.arg r.cfg l) (fun p => (h p).argEq r l)
  have w : ((T.close q).over (f.snoc B A.name)).holds := f.feed B _ A.name v
  intro d a Γ x u
  exact (f.snoc B A.name).feed T q S w a u

set_option maxHeartbeats 700000 in
theorem forRec (g : Methods E r l) (h : Includes H Laws)
    (A : TypeAt E r.i) (idx : Value (g.m.par.maps A))
    (S : Value ((g.m.par.outputs A idx).arrow g.m.sig)) :
    (g.atRecLaw A idx S).holds := by
  let B := domain r l
  let I := pick r l
  let T := continuation r l
  let f := provide g
  let q := recLeaf r l
  have v : ((B.close (I.close (T.close q))).over f).holds :=
    acquire g _ (.recField r.cfg l) (fun p => (h p).recEq r l)
  let v₁ := f.snoc B A.name
  have w : ((I.close (T.close q)).over v₁).holds := f.feed B _ A.name v
  let v₂ := v₁.snoc I idx
  have k : ((T.close q).over v₂).holds := v₁.feed I _ idx w
  intro d a Γ x u
  exact v₂.feed T q S k a u

end Methods
end GeneralIIR.Tight.Builder.Indexed

/-! Each indexed signature law is the original displayed law, with all binders
and explicit substitutions, as long as the signature and the target fit. -/
namespace GeneralIIR.Tight.Builder.Indexed
open IIR Stratification.FiniteBounds

variable [room : Panel]

abbrev standard := GeneralIIR.Builder.finished.display

theorem topBound (r : Rank) : r.cfg.top + 1 ≤ room.cap := by
  have t := r.enough
  simp [IIR.Levels.top, IIR.Levels.sig, IIR.Levels.data, Rank.cfg]
  omega

theorem oldHead (r : Rank) :
    (frame standard).Permits (.inl (.sig r.cfg)) := by
  refine ⟨?_,by simp [dataLevels]⟩
  simpa [sizeOfHead, Symbol.cut, frame] using Nat.le_of_succ_le (topBound r)

theorem oldFold (r : Rank) (l : Nat) [Fits l] :
    (frame standard).Permits (.inl (.fold r.cfg l)) := by
  refine ⟨?_,by simp [dataLevels]⟩
  simp only [sizeOfHead, Symbol.cut, frame, Nat.add_sub_cancel]
  have x := topBound r
  have y := Fits.tall (i := l)
  omega

theorem marksig (r : Rank) : (sigTy r).row (.sig r.cfg) standard :=
  ⟨⟨rfl,rfl⟩,oldHead r⟩

theorem markstop (r : Rank) : (stopTy r).row (.stop r.cfg) standard :=
  ⟨⟨rfl,rfl⟩,oldHead r⟩

theorem markarg (r : Rank) : (argTy r).row (.arg r.cfg) standard :=
  ⟨⟨rfl,rfl⟩,oldHead r⟩

theorem markrec (r : Rank) : (recTy r).row (.recField r.cfg) standard :=
  ⟨⟨rfl,rfl⟩,oldHead r⟩

theorem markFold (r : Rank) (l : Nat) [Fits l] :
    (foldTy r l).row (.fold r.cfg l) standard :=
  ⟨⟨rfl,rfl⟩,oldFold r l⟩

theorem standardFolds : Folds standard where
  declaration := marksig
  stop := markstop
  arg := markarg
  recField := markrec
  scheme := markFold

end GeneralIIR.Tight.Builder.Indexed

/-! A literal comparison of each side in the standard displayed syntax. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]

theorem stopTyCheck (r : Rank) (l : Nat) [Fits l] :
    standard.lawType (.stop r.cfg l) = (Formals.stopLaw r l).ty.code () [] := rfl

theorem stopLeft (r : Rank) (l : Nat) [Fits l] :
    standard.lhs (.stop r.cfg l) = (Formals.stopLaw r l).lhs.code () [] := rfl

theorem stopRight (r : Rank) (l : Nat) [Fits l] :
    standard.rhs (.stop r.cfg l) = (Formals.stopLaw r l).rhs.code () [] := rfl

theorem argTyCheck (r : Rank) (l : Nat) [Fits l] :
    standard.lawType (.arg r.cfg l) = (Formals.argLaw r l).ty.code () [] := rfl

theorem argLeft (r : Rank) (l : Nat) [Fits l] :
    standard.lhs (.arg r.cfg l) = (Formals.argLaw r l).lhs.code () [] := rfl

theorem argRight (r : Rank) (l : Nat) [Fits l] :
    standard.rhs (.arg r.cfg l) = (Formals.argLaw r l).rhs.code () [] := rfl

theorem recTyCheck (r : Rank) (l : Nat) [Fits l] :
    standard.lawType (.recField r.cfg l) = (Formals.recLaw r l).ty.code () [] := rfl

theorem recLeft (r : Rank) (l : Nat) [Fits l] :
    standard.lhs (.recField r.cfg l) = (Formals.recLaw r l).lhs.code () [] := rfl

theorem recRight (r : Rank) (l : Nat) [Fits l] :
    standard.rhs (.recField r.cfg l) = (Formals.recLaw r l).rhs.code () [] := rfl

theorem standardLaws : Laws standard where
  toFolds := standardFolds
  endEq r l _ := ⟨⟨stopTyCheck r l,stopLeft r l,stopRight r l⟩,oldFold r l⟩
  argEq r l _ := ⟨⟨argTyCheck r l,argLeft r l,argRight r l⟩,oldFold r l⟩
  recEq r l _ := ⟨⟨recTyCheck r l,recLeft r l,recRight r l⟩,oldFold r l⟩

end GeneralIIR.Tight.Builder.Indexed

/-! Specialization to the original fixed display. The conclusion asks for
bounded proof trees of the declarations and of all three equations. -/
namespace GeneralIIR.Tight
open Stratification.FiniteBounds IIR
open GeneralIIR.Tight.Builder GeneralIIR.Tight.Builder.Indexed

def admitted (d : Window) (s : IIR.Symbol) : Prop :=
  Nonempty (Tree d (.ty [] (d.display.type s) (d.display.level s))) ∧
    ∀ {Γ}, Tree d (.ok Γ) → Nonempty (Tree d (.has Γ (.const s) (d.display.localType s)))

def reduces (d : Window) (r : IIR.Rule) : Prop :=
  Nonempty (Tree d (.term [] (d.display.lhs r) (d.display.rhs r) (d.display.lawType r)))

structure Accessible (d : Window) (r : IIR.Levels) (l : Nat) : Prop where
  sig : admitted d (.sig r)
  stop : admitted d (.stop r)
  arg : admitted d (.arg r)
  recField : admitted d (.recField r)
  fold : admitted d (.fold r l)
  endEq : reduces d (.stop r l)
  argEq : reduces d (.arg r l)
  recEq : reduces d (.recField r l)

section
variable [room : Panel]

theorem takeRow {H : Requirement} {i : Nat} (a : TypeAt (root H) i) {s : Symbol}
    {d : Display} (u : H d) (e : a.row s d) : admitted (frame d) s := by
  obtain ⟨q⟩ := a.verify u e
  exact ⟨⟨q⟩,fun h => ⟨.constant s h q e.2⟩⟩

theorem takeAll (r : Rank) (l : Nat) [Fits l] :
    Accessible (frame standard) r.cfg l := by
  have a := standardLaws
  exact {
    sig := takeRow (sigTy r) trivial (a.declaration r)
    stop := takeRow (stopTy r) a.toSignature (a.stop r)
    arg := takeRow (argTy r) a.toSignature (a.arg r)
    recField := takeRow (recTy r) a.toSignature (a.recField r)
    fold := takeRow (foldTy r l) a.toFields (a.scheme r l)
    endEq := (Formals.stopLaw r l).verify a.toFolds (a.endEq r l)
    argEq := (Formals.argLaw r l).verify a.toFolds (a.argEq r l)
    recEq := (Formals.recLaw r l).verify a.toFolds (a.recEq r l) }
end

theorem indexed (i j k l h : Nat) (c : Nat → Prop)
    (r : max (max (i+1) j) k + 1 ≤ h) (p : l+1 ≤ h) :
    Accessible ⟨standard,h,c⟩ ⟨.indexed k,i,j⟩ l := by
  letI : Panel := ⟨h,c⟩
  letI : Fits l := ⟨p⟩
  exact takeAll ⟨i,j,k,r⟩ l

theorem terminalSignature (n : Nat) :
    Accessible ⟨standard,n+2,fun _ => False⟩ ⟨.indexed (n+1),0,n+1⟩ (n+1) :=
  indexed 0 (n+1) (n+1) (n+1) (n+2) _ (by omega) (by omega)

end GeneralIIR.Tight
