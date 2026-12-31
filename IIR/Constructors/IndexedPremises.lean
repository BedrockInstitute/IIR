module

public import IIR.Constructors.IndexedElimination

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 1000000

/-! A context-free notation for the marked words, for use both by the
folding equations and by clients of the checked declarations. -/
namespace GeneralIIR.Builder.Words
open Section

def under (A : Word) (B : Word → Word) (Γ : Context) : Term :=
  B (bound A Γ.length) (A Γ :: Γ)

def pi (A : Word) (B : Word → Word) : Word := fun Γ => .pi (A Γ) (under A B Γ)
def fn (A B : Word) : Word := pi A (fun _ => B)
def lam (A : Word) (B t : Word → Word) : Word :=
  fun Γ => .lam (A Γ) (under A B Γ) (under A t Γ)
def ap (A : Word) (B : Word → Word) (f a : Word) : Word :=
  fun Γ => .app (A Γ) (under A B Γ) (f Γ) (a Γ)
def atArg (A B f a : Word) : Word := ap A (fun _ => B) f a

def left (i j : Nat) (A B t : Word) : Word :=
  let D := skeleton (root Pairs) i j
  let w := D.sigma Pairs.toSums
  ((D.pull w.drop).fst id w.var).code ((((),A),B),t)

def right (i j : Nat) (A B t : Word) : Word :=
  let D := skeleton (root Projections) i j
  let w := D.sigma (fun p => p.toSums)
  ((D.pull w.drop).snd id w.var).code ((((),A),B),t)

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat}
theorem leftWord (D : Fibres E i j) (h : Includes H Pairs)
    (t : Value (D.sigma (fun p => (h p).toSums))) (x : X) :
    (D.fst h t).code x = left i j (D.base.code x) (D.sort.code x) (t.code x) := rfl

theorem rightWord (D : Fibres E i j) (h : Includes H Projections)
    (t : Value (D.sigma (fun p => (h p).toSums))) (x : X) :
    (D.snd h t).code x = right i j (D.base.code x) (D.sort.code x) (t.code x) := rfl

def delayed (i j : Nat) (A B : Word) : Word := pairWord i j A (lam A (fun _ => U j) (fun _ => B))

theorem written {k} (A B : TypeAt E k) (h : Includes H Sums) (x : X) :
    (A.pairing (B.pull A.drop) h).code x = delayed k k (A.code x) (B.code x) :=
  pairSpelling A (B.pull A.drop) h x

end GeneralIIR.Builder.Words

/-! The part of the signature notation needed to compare the displayed
hypothesis at two assignments. Here all application tags are explicit. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section Words

structure DecoderData (r : Rank) where
  I : Word
  O : Word
  X : Word
  v : Word

namespace DecoderData
def sig (p : DecoderData r) : Word := ((formal Signature r).sig id).code (((),p.I),p.O)
def gets (p : DecoderData r) (z : Word) := atArg p.I (U r.j) p.O z
def items (p : DecoderData r) (z : Word) := atArg p.I (U r.data) p.X z
def types (p : DecoderData r) (A i : Word) := pi A (fun a => p.gets (atArg A p.I i a))
def field (p : DecoderData r) (A i : Word) := pi A (fun a => p.items (atArg A p.I i a))
def spot (p : DecoderData r) (A i f a : Word) :=
  ap A (fun t => p.items (atArg A p.I i t)) f a

def expose (p : DecoderData r) (z t : Word) :=
  let f := ap p.I (fun b => fn (p.items b) (p.gets b)) p.v z
  atArg (p.items z) (p.gets z) f t

def values (p : DecoderData r) (A i f : Word) : Word :=
  lam A (fun a => p.gets (atArg A p.I i a)) (fun a =>
    p.expose (atArg A p.I i a) (p.spot A i f a))

def shapeBody (p : DecoderData r) (S : Word) :=
  let w := fn p.I (U r.data)
  atArg p.sig (U (r.data+1)) (lam p.sig (fun _ => U (r.data+1)) (fun _ => w)) S

def input (p : DecoderData r) (S z : Word) :=
  let f := ap p.sig p.shapeBody (Algebra.folded r p.I p.O p.X p.v) S
  atArg p.I (U r.data) f z

def ordinary (p : DecoderData r) (A R z : Word) : Word :=
  lam A (fun _ => U r.data) (fun a => p.input (atArg A p.sig R a) z)

def recursive (p : DecoderData r) (A i R z : Word) : Word :=
  lam (p.field A i) (fun _ => U r.data)
    (fun f => p.input (atArg (p.types A i) p.sig R (p.values A i f)) z)

end DecoderData

namespace Algebra
def ink (q : Algebra E r) (x : X) : DecoderData r := ⟨q.p.I.code x,q.p.O.code x,q.D.x.code x,q.out.code x⟩

theorem inkValues (q : Algebra E r) (A : TypeAt E r.i) (i : Value (q.p.maps A))
    (f : Value (q.field A i)) (x : X) :
    (q.values A i f).code x = (q.ink x).values (A.code x) (i.code x) (f.code x) := rfl

theorem inkInput (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) (x : X) :
    (q.input S z).code x = (q.ink x).input (S.code x) (z.code x) := rfl

theorem inkArg (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) (x : X) :
    (A.lam (q.argTail A R z).name).code x = (q.ink x).ordinary (A.code x) (R.code x) (z.code x) := rfl

theorem inkRec (q : Algebra E r) (A : TypeAt E r.i) (i : Value (q.p.maps A))
    (R : Value ((q.p.outputs A i).arrow q.sig)) (z : Value q.p.I) (x : X) :
    ((q.field A i).lam (q.recTail A i R z).name).code x =
    (q.ink x).recursive (A.code x) (i.code x) (R.code x) (z.code x) := rfl

end Algebra
end GeneralIIR.Builder.Indexed

/-! Projecting the exposed branch. A recursive letter is a whole function. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section Words
namespace DecoderData

def fst (p : DecoderData r) (A R z t : Word) := Words.left r.i r.data A (p.ordinary A R z) t
def snd (p : DecoderData r) (A R z t : Word) := Words.right r.i r.data A (p.ordinary A R z) t
def letter (p : DecoderData r) (A i R z t : Word) :=
  Words.left r.data r.data (p.field A i) (p.recursive A i R z) t
def rest (p : DecoderData r) (A i R z t : Word) :=
  Words.right r.data r.data (p.field A i) (p.recursive A i R z) t

end DecoderData

namespace Algebra

theorem inkLeft (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) (z : Value q.p.I)
    (t : Value (q.input (q.p.arg (CoreFields q.rules) A R) z)) (x : X) :
    (q.left A R z t).code x = (q.ink x).fst (A.code x) (R.code x) (z.code x) (t.code x) := by
  let w := (t.cast (q.inputArg A R z)).retype (A.pairing (q.argTail A R z) q.pairs) (fun _ => rfl)
  exact leftWord (A.table (q.argTail A R z)) q.pairing w x

theorem inkRight (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) (z : Value q.p.I)
    (t : Value (q.input (q.p.arg (CoreFields q.rules) A R) z)) (x : X) :
    (q.right A R z t).code x = (q.ink x).snd (A.code x) (R.code x) (z.code x) (t.code x) := by
  let w := (t.cast (q.inputArg A R z)).retype (A.pairing (q.argTail A R z) q.pairs) (fun _ => rfl)
  exact rightWord (A.table (q.argTail A R z)) q.projections w x

theorem inkLetter (q : Algebra E r) (A : TypeAt E r.i) (i : Value (q.p.maps A))
    (R : Value ((q.p.outputs A i).arrow q.sig)) (z : Value q.p.I)
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A i R) z)) (x : X) :
    (q.letter A i R z t).code x =
    (q.ink x).letter (A.code x) (i.code x) (R.code x) (z.code x) (t.code x) := by
  let B := q.field A i
  let C := q.recTail A i R z
  let w := (t.cast (q.inputRec A i R z)).retype (B.pairing C q.pairs) (fun _ => rfl)
  exact leftWord (B.table C) q.pairing w x

theorem inkRest (q : Algebra E r) (A : TypeAt E r.i) (i : Value (q.p.maps A))
    (R : Value ((q.p.outputs A i).arrow q.sig)) (z : Value q.p.I)
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A i R) z)) (x : X) :
    (q.rest A i R z t).code x =
    (q.ink x).rest (A.code x) (i.code x) (R.code x) (z.code x) (t.code x) := by
  let B := q.field A i
  let C := q.recTail A i R z
  let w := (t.cast (q.inputRec A i R z)).retype (B.pairing C q.pairs) (fun _ => rfl)
  exact rightWord (B.table C) q.projections w x

end Algebra
end GeneralIIR.Builder.Indexed

/-! The words of the last two methods, with fresh position variables. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section Words
namespace DecoderData

def atPred (p : DecoderData r) (l : Nat) (P z t : Word) : Word :=
  atArg (p.items z) (U l) (ap p.I (fun y => fn (p.items y) (U l)) P z) t

def branch (p : DecoderData r) (l : Nat) (P A i f : Word) : Word :=
  pi A (fun a => p.atPred l P (atArg A p.I i a) (p.spot A i f a))

def answer (p : DecoderData r) (l : Nat) (S : Word) : Word :=
  pi p.I (fun z => fn (p.input S z) (U (r.ih l)))

def request (p : DecoderData r) (l : Nat) (S : Word) : Word :=
  let c := U (max r.data (r.ih l + 1))
  atArg p.sig c (lam p.sig (fun _ => c) (p.answer l)) S

def step (p : DecoderData r) (l : Nat) (B R h a z t : Word) : Word :=
  let S := atArg B p.sig R a
  let f := ap B (fun b => p.request l (atArg B p.sig R b)) h a
  let g := ap p.I (fun y => fn (p.input S y) (U (r.ih l))) f z
  atArg (p.input S z) (U (r.ih l)) g t

def increase (p : DecoderData r) (l : Nat) (A R h z t : Word) : Word :=
  p.step l A R h (p.fst A R z t) z (p.snd A R z t)

def grow (p : DecoderData r) (l : Nat) (A i R h z t : Word) : Word :=
  p.step l (p.types A i) R h (p.values A i (p.letter A i R z t)) z (p.rest A i R z t)

def iterate (p : DecoderData r) (l : Nat) (P A i R h z t : Word) : Word :=
  delayed (r.ih l) (r.ih l) (p.branch l P A i (p.letter A i R z t)) (p.grow l A i R h z t)

end DecoderData
variable {l k : Nat}
namespace Pred

theorem inkBranch (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (f : Value (m.q.field A i)) (x : X) :
    (m.branchIH A i f).code x =
    (m.q.ink x).branch l (m.f.code x) (A.code x) (i.code x) (f.code x) := rfl

theorem inkStep (m : Pred E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis A R)) (a : Value A) (z : Value m.q.p.I)
    (t : Value (m.q.input (A.call m.q.sig R a) z)) (x : X) :
    (m.ask.next A R h a z t).code x =
    (m.q.ink x).step l (A.code x) (R.code x) (h.code x) (a.code x) (z.code x) (t.code x) := rfl

theorem inkOrdinary (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis A R)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) z)) (x : X) :
    (m.ask.ordinary A R h z t).code x =
    (m.q.ink x).increase l (A.code x) (R.code x) (h.code x) (z.code x) (t.code x) := by
  refine (m.inkStep A R h (m.q.left A R z t) z (m.q.right A R z t) x).trans ?_
  rw [m.q.inkLeft A R z t x,m.q.inkRight A R z t x]
  rfl

theorem inkMore (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A i) R)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) (x : X) :
    (m.more A i R h z t).code x =
    (m.q.ink x).grow l (A.code x) (i.code x) (R.code x) (h.code x) (z.code x) (t.code x) := by
  let a := m.q.letter A i R z t
  refine (m.inkStep (m.q.p.outputs A i) R h (m.q.values A i a) z (m.q.rest A i R z t) x).trans ?_
  rw [m.q.inkValues A i a x,m.q.inkRest A i R z t x]
  dsimp only [a]
  rw [m.q.inkLetter A i R z t x]
  rfl

theorem inkBoth (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A i) R)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) (x : X) :
    (m.both A i R h z t).code x =
    (m.q.ink x).iterate l (m.f.code x) (A.code x) (i.code x) (R.code x) (h.code x) (z.code x)
      (t.code x) := by
  let a := m.q.letter A i R z t
  refine (written (m.branchIH A i a) (m.more A i R h z t) m.q.pairs x).trans ?_
  rw [m.inkBranch A i a x,m.inkMore A i R h z t x]
  dsimp only [a]
  rw [m.q.inkLetter A i R z t x]
  rfl

end Pred
end GeneralIIR.Builder.Indexed

/-! Abstract the two arguments of each nonterminal IH method in the
marked notation. This avoids reducing a branch in a changed context. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section Words
namespace DecoderData

def argLabel (p : DecoderData r) (A R : Word) : Word :=
  let s := argTy r
  let a := TypeAt.U (root Signature) r.k
  let b := a.var.el.family r.j
  let d := TypeAt.U (scope Signature r) r.i
  let e := (formal Signature r).argBody id
  spine (s.code ()) ((b.pi (d.pi e)).code ((),p.I))
    ((d.pi e).code (((),p.I),p.O)) (fn (fn A p.sig) p.sig)
    (cst (.arg r.cfg)) p.I p.O A R

def recLabel (p : DecoderData r) (A i R : Word) : Word :=
  let s := recTy r
  let a := TypeAt.U (root Signature) r.k
  let b := a.var.el.family r.j
  let d := TypeAt.U (scope Signature r) r.i
  let e := (formal Signature r).recBody id
  let t := spine (s.code ()) ((b.pi (d.pi e)).code ((),p.I))
    ((d.pi e).code (((),p.I),p.O)) (e.code ((((),p.I),p.O),A))
    (cst (.recField r.cfg)) p.I p.O A i
  atArg (fn (p.types A i) p.sig) p.sig t R

def column (p : DecoderData r) (l : Nat) (S : Word) (t : Word → Word → Word) : Word :=
  lam p.I (fun z => fn (p.input S z) (U (r.ih l)))
    (fun z => lam (p.input S z) (fun _ => U (r.ih l)) (t z))

end DecoderData

namespace Pred
variable {l : Nat}

theorem argLabel (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) (x : X) :
    (q.p.arg (CoreFields q.rules) A R).code x =
    (q.ink x).argLabel (A.code x) (R.code x) := rfl

theorem recLabel (q : Algebra E r) (A : TypeAt E r.i) (i : Value (q.p.maps A))
    (R : Value ((q.p.outputs A i).arrow q.sig)) (x : X) :
    (q.p.recField (CoreFields q.rules) A i R).code x =
    (q.ink x).recLabel (A.code x) (i.code x) (R.code x) := rfl

theorem column (m : Pred E r l) (S : Value m.q.sig)
    (f : Value (TypeAt.U (m.ask.stage S).bind m.L)) (x : X)
    (v : Word → Word → Word) (p : ∀ z t, f.code ((x,z),t) = v z t) :
    (m.ask.close S f).code x = (m.q.ink x).column l (S.code x) v := by
  have eq : (fun z t => f.code ((x,z),t)) = v := funext fun z => funext (p z)
  rw [←eq]
  rfl

theorem argWords (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis A R)) (x : X) :
    let p := m.q.ink x
    (m.ask.argResult A R h).code x = p.column l (p.argLabel (A.code x) (R.code x))
      (p.increase l (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let Y := m.q.p.I
  let T := m.ask.stage S
  let q := (m.up Y).up T
  let u := Y.drop.comp T.drop
  let f := q.ask.ordinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  dsimp only
  rw [←argLabel m.q A R x]
  exact m.column S f x _ fun z t =>
    q.inkOrdinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z),t)

theorem recWords (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A i) R)) (x : X) :
    let p := m.q.ink x
    (m.recResult A i R h).code x = p.column l (p.recLabel (A.code x) (i.code x) (R.code x))
      (p.iterate l (m.f.code x) (A.code x) (i.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A i R
  let Y := m.q.p.I
  let T := m.ask.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := m.bothOver u.asBridge A i R h (Y.var.pull T.drop) T.var
  dsimp only
  rw [←recLabel m.q A i R x]
  exact m.column S f.name x _ fun z t =>
    q.inkBoth (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z),t)

end Pred
end GeneralIIR.Builder.Indexed

/-! The displayed IH fold, including the spines of all three branches,
is independent of the stage representing the supplied arguments. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section Words
variable {l : Nat}

namespace Pred

theorem argBodyWords (m : Pred E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.ask.argBody.code (((x,A),R),h) = p.column l (p.argLabel A R)
      (p.increase l A R h) := by
  let w := m.node
  let U := w.domains
  let D := w.choices
  let B := w.ordinary.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).argWords ((U.var.el.pull D.drop).pull B.drop) (D.var.pull B.drop)
    B.var (((x,A),R),h)

theorem recBodyWords (m : Pred E r l) (x : X) (A i R h : Word) :
    let p := m.q.ink x
    m.recBody.code ((((x,A),i),R),h) = p.column l (p.recLabel A i R)
      (p.iterate l (m.f.code x) A i R h) := by
  let w := m.node
  let U := w.domains
  let G := w.routes
  let D := w.responses
  let B := w.recursive.premise
  let v := (((U.drop.comp G.drop).comp D.drop).comp B.drop).asBridge
  exact (m.over v).recWords (((U.var.el.pull G.drop).pull D.drop).pull B.drop)
    ((G.var.pull D.drop).pull B.drop) (D.var.pull B.drop) B.var ((((x,A),i),R),h)

theorem endRaw (m : Pred F r l) (u : Bridge E F) (x : X) (z o : Word) :
    (m.over u).endBody.code ((x,z),o) = m.endBody.code ((u.fn x,z),o) := rfl

theorem argRaw (m : Pred F r l) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).ask.argBody.code (((x,A),R),h) = m.ask.argBody.code (((u.fn x,A),R),h) := by
  rw [argBodyWords,argBodyWords]
  rfl

theorem recRaw (m : Pred F r l) (u : Bridge E F) (x : X) (A I R h : Word) :
    (m.over u).recBody.code ((((x,A),I),R),h) = m.recBody.code ((((u.fn x,A),I),R),h) := by
  rw [recBodyWords,recBodyWords]
  rfl

theorem moveIH (m : Pred F r l) (u : Bridge E F) (x : X) :
    (m.over u).ihProgram.methods.fold.code x = m.ihProgram.methods.fold.code (u.fn x) :=
  Program.same _ x _ (u.fn x) rfl rfl rfl (m.endRaw u x) (m.argRaw u x) (m.recRaw u x)

theorem readIH (m : Pred E r l) : m.ihProgram.methods.fold.code = m.handle.code := by
  funext x
  have e := (sample r l).moveIH m.frame x
  rw [rebound] at e
  exact e

theorem exactIH (m : Pred E r l) (S : Value m.q.sig) :
    m.ihProgram.eval S = m.IH S :=
  marked (congrArg (fun f => act m.q.sig.code m.node.motive.endpoint.code f S.code) m.readIH)

end Pred
end GeneralIIR.Builder.Indexed

/-! Applying the two arguments of a displayed IH clause. The input is
indexed by the actual constructor-label, not by an aligned proxy. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat}

namespace Pred

theorem feedPath (m : Pred E r l) (S : Value m.q.sig)
    (v w : Value (m.node.expect S)) (z : Value m.q.p.I) (t : Value (m.q.input S z))
    (e : v.Path w) : (m.ask.feed S v z t).Path (m.ask.feed S w z t) := by
  let f := m.q.p.I.cut (m.ask.entry S) (m.ask.specialize S v) z
  let g := m.q.p.I.cut (m.ask.entry S) (m.ask.specialize S w) z
  apply TypeAt.arrowApply (m.q.input S z) (m.ask.result z) (f := f) (g := g) (u := t) (v := t)
  · exact Value.Path.atArg (a := m.q.p.I) (b := m.ask.entry S)
      (f := m.ask.specialize S v) (g := m.ask.specialize S w) e z
  · exact fun h => (t.ok h).same

theorem feedClose (m : Pred E r l) (S : Value m.q.sig)
    (v : Value (m.node.expect S)) (z : Value m.q.p.I) (t : Value (m.q.input S z))
    (f : Value (TypeAt.U (m.ask.stage S).bind m.L))
    (e : v.Path (m.ask.close S f)) :
    (m.ask.feed S v z t).Path (f.pull (z.insert.snoc (m.ask.stage S) t)) := by
  apply Value.Path.trans (m.feedPath S v (m.ask.close S f) z t e)
  have first := @TypeAt.beta H X E _ _ m.q.p.I _ ((m.ask.stage S).lam f) z
  intro d a Γ x w
  exact z.insert.asBridge.reduce (m.ask.stage S) f t first a w

def branch (m : Pred E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig)) :=
  m.ihProgram.methods.descend A R

theorem feedStep (m : Pred E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (a : Value A) (z : Value m.q.p.I) (t : Value (m.q.input (A.call m.q.sig R a) z)) :
    (m.ask.next A R (m.branch A R) a z t).el.Path (m.hyp (A.call m.q.sig R a) z t) := by
  have v : (m.node.assume A R (m.branch A R) a).Path (m.IH (A.call m.q.sig R a)) := by
    rw [←m.exactIH]
    exact m.ihProgram.descendBeta A R a
  intro d h Γ b p
  exact m.feedPath _ _ _ z t v h p

end Pred
end GeneralIIR.Builder.Indexed

/-! The three IH branches at a free family, decoder and motive. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
namespace Pred

theorem closedEnd (m : Pred E r l) (i : Value m.q.p.I) (o : Value (m.q.p.out i)) :
    (m.IH (m.q.p.stop (CoreFields m.q.rules) i o)).Path (m.baseResult i o) := by
  rw [←m.exactIH]
  intro d b Γ x w
  exact m.ihProgram.endBeta i o b w

theorem closedArg (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig)) :
    (m.IH (m.q.p.arg (CoreFields m.q.rules) A R)).Path
      (m.ask.argResult A R (m.branch A R)) := by
  rw [←m.exactIH]
  have w : (m.ihProgram.argValue.pull (m.ihProgram.argArgs A R)) =
      m.ask.argResult A R (m.branch A R) := by
    apply marked
    funext x
    exact (m.argBodyWords x (A.code x) (R.code x) ((m.branch A R).code x)).trans
      (m.argWords A R (m.branch A R) x).symm
  rw [←w]
  intro d b Γ x p
  exact m.ihProgram.argBeta A R b p

theorem closedRec (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) :
    (m.IH (m.q.p.recField (CoreFields m.q.rules) A i R)).Path
      (m.recResult A i R (m.branch (m.q.p.outputs A i) R)) := by
  rw [←m.exactIH]
  have w : (m.ihProgram.recValue.pull (m.ihProgram.recArgs A i R)) =
      m.recResult A i R (m.branch (m.q.p.outputs A i) R) := by
    apply marked
    funext x
    let h := m.branch (m.q.p.outputs A i) R
    exact (m.recBodyWords x (A.code x) (i.code x) (R.code x) (h.code x)).trans
      (m.recWords A i R h x).symm
  rw [←w]
  intro d b Γ x p
  exact m.ihProgram.recBeta A i R b p

end Pred
end GeneralIIR.Builder.Indexed

/-! The actual hypotheses carried at each of the three sorts of nodes. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
namespace Pred

theorem hypEnd (m : Pred E r l) (i : Value m.q.p.I) (o : Value (m.q.p.out i))
    (z : Value m.q.p.I) (t : Value (m.q.input (m.q.p.stop (CoreFields m.q.rules) i o) z)) :
    (m.hyp (m.q.p.stop (CoreFields m.q.rules) i o) z t).Path (one E m.q.atoms m.L) := by
  let S := m.q.p.stop (CoreFields m.q.rules) i o
  intro d b Γ x p
  exact m.feedClose S (m.IH S) z t (one _ m.q.atoms m.L).name (m.closedEnd i o) b p

def later (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (z : Value m.q.p.I) (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) z)) :=
  m.hyp (A.call m.q.sig R (m.q.left A R z t)) z (m.q.right A R z t)

theorem hypArg (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (z : Value m.q.p.I) (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) z)) :
    (m.hyp (m.q.p.arg (CoreFields m.q.rules) A R) z t).Path (m.later A R z t) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let h := m.branch A R
  let Y := m.q.p.I
  let T := m.ask.stage S
  let q := (m.up Y).up T
  let u := Y.drop.comp T.drop
  let v := q.ask.ordinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  let g := m.ask.ordinary A R h z t
  apply TypeAt.Path.trans (B := g.el)
  · intro d b Γ x p
    have w : (v.pull (z.insert.snoc T t)) = g := by
      apply marked
      funext a
      exact (q.inkOrdinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
        ((a,z.code a),t.code a)).trans (m.inkOrdinary A R h z t a).symm
    have e := m.feedClose S (m.IH S) z t v (m.closedArg A R) b p
    erw [w] at e
    exact e
  · intro d b Γ x p
    exact m.feedStep A R (m.q.left A R z t) z (m.q.right A R z t) b p

def remaining (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) :=
  m.hyp ((m.q.p.outputs A i).call m.q.sig R (m.q.key A i R z t)) z (m.q.rest A i R z t)

def newest (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) :=
  smallPair (m.branchIH A i (m.q.letter A i R z t)) (m.remaining A i R z t) m.q.pairs

theorem hypRec (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) :
    (m.hyp (m.q.p.recField (CoreFields m.q.rules) A i R) z t).Path (m.newest A i R z t) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A i R
  let h := m.branch (m.q.p.outputs A i) R
  let Y := m.q.p.I
  let T := m.ask.stage S
  let u := Y.drop.comp T.drop
  let v := m.bothOver u.asBridge A i R h (Y.var.pull T.drop) T.var
  apply TypeAt.Path.trans (B := m.both A i R h z t)
  · intro d b Γ x p
    have w : (v.name.pull (z.insert.snoc T t)) = (m.both A i R h z t).name := by
      apply marked
      funext a
      exact ((m.over u.asBridge).inkBoth (A.pull u) (i.pull u) (R.pull u) (h.pull u)
        (Y.var.pull T.drop) T.var ((a,z.code a),t.code a)).trans (m.inkBoth A i R h z t a).symm
    have e := m.feedClose S (m.IH S) z t v.name (m.closedRec A i R) b p
    erw [w] at e
    exact e
  · apply smallPairCongr (h := m.q.pairs)
    intro d b Γ x p
    exact m.feedStep (m.q.p.outputs A i) R (m.q.key A i R z t) z (m.q.rest A i R z t) b p

end Pred
end GeneralIIR.Builder.Indexed
