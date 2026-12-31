module

public import IIR.Tight.IndexedComputation

@[expose] public section

set_option autoImplicit false

/-! Compare plain folds by the actual displayed branch words. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open GeneralIIR.Section Indexed
variable {l : Nat} [Fits l]

namespace Methods
def image (r : Rank) (l : Nat) [Fits l] (b P z s h : Word) : Word :=
  let n := generic r l
  let t := (((),b),P)
  let T := (motiveAt r l).pi n.clauses
  let w := appCode ((outer Fields r T).code ()) (cst (.fold r.cfg l)) b
  spine (T.code ((),b)) (n.clauses.code t)
    (n.middleClause.code t) (n.lastClause.code t) w P z s h

omit [Fits 0] in
theorem spell (p : Methods E r l) (x : X) :
    p.fold.code x =
    image r l (p.m.par.O.code x) (p.m.demand.code x)
      (p.atEnd.code x) (p.atArg.code x) (p.atRec.code x) := rfl
end Methods

namespace Program

def last (p : Program E r l) (x : X) : Word :=
  let m := generic r l
  let y := p.t.motive.place.fn x
  lamCode (m.endCase.code y) fun o => p.endValue.code (x,o)

def first (p : Program E r l) (x : X) : Word :=
  let m := generic r l
  let y := p.t.motive.place.fn x
  let D := TypeAt.U (motiveAt r l).bind r.i
  lamCode (m.argCase.code y) fun A =>
    lamCode (m.nonrecSeed.code (y,A)) fun R =>
      lamCode (((m.up D).nonrecBody D.var.el).code ((y,A),R)) fun h =>
        p.argValue.code (((x,A),R),h)

def fixed (p : Program E r l) (x : X) : Word :=
  let m := generic r l
  let y := p.t.motive.place.fn x
  let D := TypeAt.U (motiveAt r l).bind r.i
  lamCode (m.recCase.code y) fun A =>
    lamCode (m.recursiveSeed.code (y,A)) fun R =>
      lamCode (((m.up D).recursiveBody D.var.el).code ((y,A),R)) fun h =>
        p.recValue.code (((x,A),R),h)

theorem lastOk (p : Program E r l) (x : X) : p.methods.atEnd.code x = p.last x := rfl
theorem firstOk (p : Program E r l) (x : X) : p.methods.atArg.code x = p.first x := rfl
theorem fixedOk (p : Program E r l) (x : X) : p.methods.atRec.code x = p.fixed x := rfl

theorem spell (p : Program E r l) (x : X) :
    p.methods.fold.code x =
    Methods.image r l (p.t.alg.p.O.code x) (p.t.motive.demand.code x)
      (p.last x) (p.first x) (p.fixed x) := by
  rw [Methods.spell,p.lastOk,p.firstOk,p.fixedOk]
  rfl

theorem same (p : Program E r l) (x : X) (q : Program F r l) (y : Y)
    (b : p.t.alg.p.O.code x = q.t.alg.p.O.code y)
    (c : p.t.motive.demand.code x = q.t.motive.demand.code y)
    (e : ∀ o, p.endValue.code (x,o) = q.endValue.code (y,o))
    (s : ∀ A R h, p.argValue.code (((x,A),R),h) = q.argValue.code (((y,A),R),h))
    (d : ∀ A R h, p.recValue.code (((x,A),R),h) = q.recValue.code (((y,A),R),h)) :
    p.methods.fold.code x = q.methods.fold.code y := by
  have z : p.t.motive.place.fn x = q.t.motive.place.fn y := by
    change (((),p.t.alg.p.O.code x),p.t.motive.demand.code x) =
           (((),q.t.alg.p.O.code y),q.t.motive.demand.code y)
    rw [b,c]
  rw [p.spell x,q.spell y,b,c]
  dsimp only [last,first,fixed]
  simp only [z,e,s,d]

end Program
end GeneralIIR.Tight.Builder.Plain

/-! The part of the signature notation needed to compare the displayed
hypothesis at two assignments. Here all application tags are explicit. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section Words

structure DecoderData (r : Rank) [Fits (r.data+1)] where
  O : Word
  X : Word
  v : Word

namespace DecoderData
def sig (p : DecoderData r) : Word := ((formal Signature r).sig id).code ((),p.O)
def types (p : DecoderData r) (A : Word) := fn A p.O
def field (p : DecoderData r) (A : Word) := fn A p.X
def spot (p : DecoderData r) (A f a : Word) := atArg A p.X f a

def values (p : DecoderData r) (A f : Word) : Word :=
  lam A (fun _ => p.O) (fun a => atArg p.X p.O p.v (p.spot A f a))

def shapeBody (p : DecoderData r) (S : Word) :=
  let w := U r.data
  atArg p.sig (U (r.data+1)) (lam p.sig (fun _ => U (r.data+1)) (fun _ => w)) S

def input (p : DecoderData r) (S : Word) :=
  let f := (Algebra.sample r).shapeProgram.methods.fold.code ((((),p.O),p.X),p.v)
  ap p.sig p.shapeBody f S

def ordinary (p : DecoderData r) (A R : Word) : Word :=
  lam A (fun _ => U r.data) (fun a => p.input (atArg A p.sig R a))

def recursive (p : DecoderData r) (A R : Word) : Word :=
  lam (p.field A) (fun _ => U r.data)
    (fun f => p.input (atArg (p.types A) p.sig R (p.values A f)))

end DecoderData

namespace Algebra
def ink (q : Algebra E r) (x : X) : DecoderData r := ⟨q.p.O.code x,q.D.x.code x,q.out.code x⟩

theorem inkValues (q : Algebra E r) (A : TypeAt E r.i)
    (f : Value (q.field A)) (x : X) :
    (q.values A f).code x = (q.ink x).values (A.code x) (f.code x) := rfl

theorem inkInput (q : Algebra E r) (S : Value q.sig) (x : X) :
    (q.input S).code x = (q.ink x).input (S.code x) := rfl

theorem inkArg (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (x : X) :
    (A.lam (q.argTail A R).name).code x = (q.ink x).ordinary (A.code x) (R.code x) := rfl

theorem inkRec (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) (x : X) :
    ((q.field A).lam (q.recTail A R).name).code x =
    (q.ink x).recursive (A.code x) (R.code x) := rfl

end Algebra
end GeneralIIR.Tight.Builder.Plain

/-! Projecting the exposed branch. A recursive letter is a whole function. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section Words
namespace DecoderData

def fst (p : DecoderData r) (A R t : Word) := Words.left r.i r.data A (p.ordinary A R) t
def snd (p : DecoderData r) (A R t : Word) := Words.right r.i r.data A (p.ordinary A R) t
def letter (p : DecoderData r) (A R t : Word) :=
  Words.left r.data r.data (p.field A) (p.recursive A R) t
def rest (p : DecoderData r) (A R t : Word) :=
  Words.right r.data r.data (p.field A) (p.recursive A R) t

end DecoderData

namespace Algebra

theorem inkLeft (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (t : Value (q.input (q.p.arg (CoreFields q.rules) A R))) (x : X) :
    (q.left A R t).code x = (q.ink x).fst (A.code x) (R.code x) (t.code x) := by
  let w := (t.cast (q.inputArg A R)).retype (A.pairing (q.argTail A R) q.pairs) (fun _ => rfl)
  exact leftWord (A.table (q.argTail A R)) q.pairing w x

theorem inkRight (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (t : Value (q.input (q.p.arg (CoreFields q.rules) A R))) (x : X) :
    (q.right A R t).code x = (q.ink x).snd (A.code x) (R.code x) (t.code x) := by
  let w := (t.cast (q.inputArg A R)).retype (A.pairing (q.argTail A R) q.pairs) (fun _ => rfl)
  exact rightWord (A.table (q.argTail A R)) q.projections w x

theorem inkLetter (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig))
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A R))) (x : X) :
    (q.letter A R t).code x =
    (q.ink x).letter (A.code x) (R.code x) (t.code x) := by
  let B := q.field A
  let C := q.recTail A R
  let w := (t.cast (q.inputRec A R)).retype (B.pairing C q.pairs) (fun _ => rfl)
  exact leftWord (B.table C) q.pairing w x

theorem inkRest (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig))
    (t : Value (q.input (q.p.recField (CoreFields q.rules) A R))) (x : X) :
    (q.rest A R t).code x =
    (q.ink x).rest (A.code x) (R.code x) (t.code x) := by
  let B := q.field A
  let C := q.recTail A R
  let w := (t.cast (q.inputRec A R)).retype (B.pairing C q.pairs) (fun _ => rfl)
  exact rightWord (B.table C) q.projections w x

end Algebra
end GeneralIIR.Tight.Builder.Plain

/-! The words of the last two methods, with fresh position variables. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section Words
namespace DecoderData

def branch (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P A f : Word) : Word :=
  pi A (fun a => atArg p.X (U l) P (p.spot A f a))

def answer (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (S : Word) : Word :=
  fn (p.input S) (U (r.ih l))

def request (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (S : Word) : Word :=
  let c := U (max r.data (r.ih l + 1))
  atArg p.sig c (lam p.sig (fun _ => c) (p.answer l)) S

def step (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (B R h a t : Word) : Word :=
  let S := atArg B p.sig R a
  let f := ap B (fun b => p.request l (atArg B p.sig R b)) h a
  atArg (p.input S) (U (r.ih l)) f t

def increase (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (A R h t : Word) : Word :=
  p.step l A R h (p.fst A R t) (p.snd A R t)

def grow (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (A R h t : Word) : Word :=
  p.step l (p.types A) R h (p.values A (p.letter A R t)) (p.rest A R t)

def iterate (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P A R h t : Word) : Word :=
  delayed (r.ih l) (r.ih l) (p.branch l P A (p.letter A R t)) (p.grow l A R h t)

end DecoderData
variable {l k : Nat} [Fits l] [Fits (l+1)]
namespace Pred

theorem inkBranch (m : Pred E r l) (A : TypeAt E r.i)
    (f : Value (m.q.field A)) (x : X) :
    (m.branchIH A f).code x =
    (m.q.ink x).branch l (m.f.code x) (A.code x) (f.code x) := rfl

theorem inkStep (m : Pred E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis A R)) (a : Value A)
    (t : Value (m.q.input (A.call m.q.sig R a))) (x : X) :
    (m.ask.next A R h a t).code x =
    (m.q.ink x).step l (A.code x) (R.code x) (h.code x) (a.code x) (t.code x) := rfl

theorem inkOrdinary (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis A R))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R))) (x : X) :
    (m.ask.ordinary A R h t).code x =
    (m.q.ink x).increase l (A.code x) (R.code x) (h.code x) (t.code x) := by
  refine (m.inkStep A R h (m.q.left A R t) (m.q.right A R t) x).trans ?_
  rw [m.q.inkLeft A R t x,m.q.inkRight A R t x]
  rfl

theorem inkMore (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A) R))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) (x : X) :
    (m.more A R h t).code x =
    (m.q.ink x).grow l (A.code x) (R.code x) (h.code x) (t.code x) := by
  let a := m.q.letter A R t
  refine (m.inkStep (m.q.p.outputs A) R h (m.q.values A a) (m.q.rest A R t) x).trans ?_
  rw [m.q.inkValues A a x,m.q.inkRest A R t x]
  dsimp only [a]
  rw [m.q.inkLetter A R t x]
  rfl

theorem inkBoth (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A) R))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) (x : X) :
    (m.both A R h t).code x =
    (m.q.ink x).iterate l (m.f.code x) (A.code x) (R.code x) (h.code x)
      (t.code x) := by
  let a := m.q.letter A R t
  refine (written (m.branchIH A a) (m.more A R h t) m.q.pairs x).trans ?_
  rw [m.inkBranch A a x,m.inkMore A R h t x]
  dsimp only [a]
  rw [m.q.inkLetter A R t x]
  rfl

end Pred
end GeneralIIR.Tight.Builder.Plain

/-! Comparing method bodies before and after insertion of the open
parameters. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section Words
namespace DecoderData

def argLabel (p : DecoderData r) (A R : Word) : Word :=
  let q := formal Fields r
  let U := TypeAt.U (scope Fields r) r.i
  let w := (q.up U).source (visible id) U.var.el
  let h := (q.up U).up w
  (h.arg id (U.var.el.pull w.drop) w.var).code ((((),p.O),A),R)

def recLabel (p : DecoderData r) (A R : Word) : Word :=
  let q := formal Fields r
  let U := TypeAt.U (scope Fields r) r.i
  let w := (q.up U).series (visible id) U.var.el
  let h := (q.up U).up w
  (h.recField id (U.var.el.pull w.drop) w.var).code ((((),p.O),A),R)

def column (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (S : Word) (t : Word → Word) :=
  lam (p.input S) (fun _ => U (r.ih l)) t

end DecoderData
variable {l : Nat} [Fits l] [Fits (l+1)]

namespace Pred

theorem argWords (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis A R)) (x : X) :
    let p := m.q.ink x
    (m.ask.argResult A R h).code x = p.column l (p.argLabel (A.code x) (R.code x))
      (p.increase l (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let D := q.ask.ordinary (A.pull u) (R.pull u) (h.pull u) T.var
  let F := fun t => D.code (x,t)
  have e : F = (m.q.ink x).increase l (A.code x) (R.code x) (h.code x) :=
    funext fun t => q.inkOrdinary (A.pull u) (R.pull u) (h.pull u) T.var (x,t)
  dsimp only
  rw [←e]
  rfl

theorem recWords (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.node.motive.hypothesis (m.q.p.outputs A) R)) (x : X) :
    let p := m.q.ink x
    (m.atRec A R h).code x = p.column l (p.recLabel (A.code x) (R.code x))
      (p.iterate l (m.f.code x) (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A R
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let D := q.both (A.pull u) (R.pull u) (h.pull u) T.var
  let F := fun t => D.code (x,t)
  have e : F = (m.q.ink x).iterate l (m.f.code x) (A.code x) (R.code x) (h.code x) :=
    funext fun t => q.inkBoth (A.pull u) (R.pull u) (h.pull u) T.var (x,t)
  dsimp only
  rw [←e]
  rfl

end Pred
end GeneralIIR.Tight.Builder.Plain
