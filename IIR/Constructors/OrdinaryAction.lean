module

public import IIR.Constructors.OrdinaryPremises

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 1000000

/-! Keep the labels of the map motive small under repeated reindexing. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section Words
variable {l k : Nat}

namespace DecoderData

def sending (p : DecoderData r) (l : Nat) (P S : Word) : Word :=
  let d := Pred.sample r l
  ((d.up d.q.sig).IH d.q.sig.var).code ((((((),p.O),p.X),p.v),P),S)

def hyp (p : DecoderData r) (l : Nat) (P S t : Word) : Word :=
  atArg (p.input S) (U (r.ih l)) (p.sending l P S) t

def all (p : DecoderData r) (l : Nat) (P S : Word) : Word :=
  pi (p.input S) (p.hyp l P S)

end DecoderData

namespace Pred

theorem hypWords (m : Pred E r l) (S : Value m.q.sig)
    (t : Value (m.q.input S)) (x : X) :
    (m.hyp S t).code x = (m.q.ink x).hyp l (m.f.code x) (S.code x) (t.code x) := rfl

def written (m : Pred E r l) (S : Value m.q.sig)
    (t : Value (m.q.input S)) : TypeAt E m.L :=
  ⟨(fun x => (m.q.ink x).hyp l (m.f.code x) (S.code x) (t.code x)),fun h => by
    have e : (m.hyp S t).code =
        fun x => (m.q.ink x).hyp l (m.f.code x) (S.code x) (t.code x) :=
      funext (m.hypWords S t)
    exact e ▸ (m.hyp S t).ok h⟩

end Pred
end GeneralIIR.Builder.Plain

/-! The motive for map is a genuine Π over the displayed input, with
codomain IH at that input. Its universe is max data (max i l). -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l k : Nat}

structure Action (E : Stage H X) (r : Rank) (l : Nat) where
  m : Pred E r l
  g : Value m.success

namespace Action

def over (a : Action F r l) (b : Bridge E F) : Action E r l :=
  ⟨a.m.over b,a.g.over b⟩

def up (a : Action E r l) (B : TypeAt E k) := a.over B.drop.asBridge
abbrev q (a : Action E r l) := a.m.q

def after (a : Action E r l) (S : Value a.q.sig) :=
  let B := a.q.input S
  (a.m.up B).written (S.pull B.drop) B.var

def all (a : Action E r l) (S : Value a.q.sig) :=
  (a.q.input S).pi (a.after S)

def target (a : Action E r l) : Target E r (max r.data a.m.L) :=
  ⟨a.q,(a.up a.q.sig).all a.q.sig.var⟩

def specialize (a : Action E r l) (S : Value a.q.sig)
    (f : Value (a.target.expect S)) : Value (a.all S) :=
  f.retype _ (fun _ => rfl)

def feed (a : Action E r l) (S : Value a.q.sig)
    (f : Value (a.target.expect S)) (t : Value (a.q.input S)) :
    Value (a.m.written S t) := (a.q.input S).cut (a.after S) (a.specialize S f) t

def next (a : Action E r l) (A : TypeAt E k) (R : Value (A.arrow a.q.sig))
    (h : Value (a.target.motive.hypothesis A R)) (u : Value A)
    (t : Value (a.q.input (A.call a.q.sig R u))) :
    Value (a.m.written (A.call a.q.sig R u) t) :=
  a.feed (A.call a.q.sig R u) (a.target.assume A R h u) t

def close (a : Action E r l) (S : Value a.q.sig)
    (f : Value (a.after S)) : Value (a.target.expect S) :=
  ((a.q.input S).lam f).retype _ (fun _ => rfl)

end Action
end GeneralIIR.Builder.Plain

/-! The three conversions for the map target. The displayed word at a
recursive continuation depends on the values of the full child function. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

namespace Pred

theorem agree (m : Pred E r l) (S : Value m.q.sig)
    (t : Value (m.q.input S)) : (m.written S t).Path (m.hyp S t) := by
  intro d h
  change Section.EqAt _ (m.written S t).code (m.hyp S t).code _
  rw [show (m.hyp S t).code = (m.written S t).code from funext (m.hypWords S t)]
  exact ((m.written S t).ok h).same

theorem atEndEq (m : Pred E r l) (o : Value m.q.p.O)
    (t : Value (m.q.input (m.q.p.stop (CoreFields m.q.rules) o))) :
    (m.written (m.q.p.stop (CoreFields m.q.rules) o) t).Path (one E m.q.atoms m.L) :=
  TypeAt.Path.trans (m.agree _ t) (m.hypEnd o t)

theorem atArgEq (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R))) :
    (m.written (m.q.p.arg (CoreFields m.q.rules) A R) t).Path
      (m.written (A.call m.q.sig R (m.q.left A R t)) (m.q.right A R t)) :=
  TypeAt.Path.trans (m.agree _ t) (TypeAt.Path.trans (m.hypArg A R t)
    (TypeAt.Path.swap (m.agree _ (m.q.right A R t))))

def restTy (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :=
  m.written ((m.q.p.outputs A).call m.q.sig R (m.q.key A R t)) (m.q.rest A R t)

theorem atRecEq (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :
    (m.written (m.q.p.recField (CoreFields m.q.rules) A R) t).Path
      (Indexed.smallPair (m.branchIH A (m.q.letter A R t)) (m.restTy A R t) m.q.pairs) :=
  TypeAt.Path.trans (m.agree _ t) (TypeAt.Path.trans (m.hypRec A R t)
    (Indexed.smallPairCongr _ _ _ m.q.pairs (TypeAt.Path.swap (m.agree _ (m.q.rest A R t)))))

end Pred
end GeneralIIR.Builder.Plain

/-! Each recursive method pairs the supplied section at all children
with the recursive result at the continuation. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

namespace Action

def last (a : Action E r l) (o : Value a.q.p.O)
    (t : Value (a.q.input (a.q.p.stop (CoreFields a.q.rules) o))) :
    Value (a.m.written (a.q.p.stop (CoreFields a.q.rules) o) t) :=
  (star E (fun u => (a.q.rules u).toPoints) a.m.L).cast
    (TypeAt.Path.swap (a.m.atEndEq o t))

def ordinary (a : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow a.q.sig))
    (h : Value (a.target.motive.hypothesis A R))
    (t : Value (a.q.input (a.q.p.arg (CoreFields a.q.rules) A R))) :
    Value (a.m.written (a.q.p.arg (CoreFields a.q.rules) A R) t) :=
  (a.next A R h (a.q.left A R t) (a.q.right A R t)).cast
    (TypeAt.Path.swap (a.m.atArgEq A R t))

def merge (a : Action E r l) (A : TypeAt E r.i)
    (R : Value ((a.q.p.outputs A).arrow a.q.sig))
    (t : Value (a.q.input (a.q.p.recField (CoreFields a.q.rules) A R)))
    (v : Value (a.m.restTy A R t)) :
    Value (a.m.written (a.q.p.recField (CoreFields a.q.rules) A R) t) :=
  let B := a.m.branchIH A (a.q.letter A R t)
  let u := a.m.mapped a.g A (a.q.letter A R t)
  (Indexed.together B (a.m.restTy A R t) a.q.pairing u v).cast
    (TypeAt.Path.swap (a.m.atRecEq A R t))

def recursive (a : Action E r l) (A : TypeAt E r.i)
    (R : Value ((a.q.p.outputs A).arrow a.q.sig))
    (h : Value (a.target.motive.hypothesis (a.q.p.outputs A) R))
    (t : Value (a.q.input (a.q.p.recField (CoreFields a.q.rules) A R))) :
    Value (a.m.written (a.q.p.recField (CoreFields a.q.rules) A R) t) :=
  a.merge A R t
    (a.next (a.q.p.outputs A) R h (a.q.key A R t) (a.q.rest A R t))

end Action
end GeneralIIR.Builder.Plain

/-! Binding the index and position of the two nonterminal clauses. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}
namespace Action

def argResult (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) :
    Value (m.target.expect (m.q.p.arg (CoreFields m.q.rules) A R)) :=
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let T := m.q.input S
  let q := m.up T
  let u := T.drop
  m.close S (q.ordinary (A.pull u) (R.pull u) (h.pull u) T.var)

def recResult (m : Action E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A) R)) :
    Value (m.target.expect (m.q.p.recField (CoreFields m.q.rules) A R)) :=
  let S := m.q.p.recField (CoreFields m.q.rules) A R
  let T := m.q.input S
  let u := T.drop
  m.close S ((m.up T).recursive (A.pull u) (R.pull u) (h.pull u) T.var)

def argBody (m : Action E r l) : Value m.target.ordinary.need :=
  let w := m.target
  let U := w.domains
  let R := w.choices
  let B := w.ordinary.premise
  let v := ((U.drop.comp R.drop).comp B.drop).asBridge
  (m.over v).argResult ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

def recBody (m : Action E r l) : Value m.target.recursive.need :=
  let w := m.target
  let U := w.domains
  let R := w.responses
  let B := w.recursive.premise
  let v := ((U.drop.comp R.drop).comp B.drop).asBridge
  (m.over v).recResult ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

def endResult (a : Action E r l) (o : Value a.q.p.O) :
    Value (a.target.expect (a.q.p.stop (CoreFields a.q.rules) o)) :=
  let S := a.q.p.stop (CoreFields a.q.rules) o
  let T := a.q.input S
  a.close S ((a.up T).last (o.pull T.drop) T.var)

def endBody (a : Action E r l) : Value a.target.endTarget :=
  (a.up a.q.p.O).endResult a.q.p.O.var

def program (m : Action E r l) : Program E r (max r.data m.m.L) :=
  ⟨m.target,m.endBody,m.argBody,m.recBody⟩

end Action
end GeneralIIR.Builder.Plain

/-! A single map template with its free family, decoder, motive and
section supplied at the current stage. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat}

namespace Action

def sample (r : Rank) (l : Nat) : Action (Pred.sample r l).success.bind r l :=
  let G := (Pred.sample r l).success
  ⟨(Pred.sample r l).up G,G.var⟩

def frame (a : Action E r l) :=
  a.m.frame.snoc (Pred.sample r l).success a.g

theorem rebound (a : Action E r l) : (sample r l).over a.frame = a := rfl

def fold (a : Action E r l) : Value a.target.motive.replies :=
  (sample r l).program.methods.fold.over a.frame

def applyTo (a : Action E r l) (S : Value a.q.sig) : Value (a.target.expect S) :=
  a.target.receive S (a.q.sig.cut a.target.motive.endpoint a.fold S)

def get (a : Action E r l) (S : Value a.q.sig)
    (t : Value (a.q.input S)) : Value (a.m.written S t) :=
  a.feed S (a.applyTo S) t

end Action
end GeneralIIR.Builder.Plain

/-! Explicit labels of the dependent signature fold. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

open Section Words
variable {l k : Nat}

namespace DecoderData

def place (p : DecoderData r) (l : Nat) (P S : Word) : Word :=
  let c := U (max r.data (r.ih l))
  atArg p.sig c (lam p.sig (fun _ => c) (p.all l P)) S

def sectionFold (p : DecoderData r) (l : Nat) (P g : Word) : Word :=
  (Action.sample r l).program.methods.fold.code ((((((),p.O),p.X),p.v),P),g)

def program (p : DecoderData r) (l : Nat) (P g S : Word) : Word :=
  ap p.sig (p.place l P) (p.sectionFold l P g) S

def serve (p : DecoderData r) (l : Nat) (P S f t : Word) : Word :=
  ap (p.input S) (p.hyp l P S) f t

def output (p : DecoderData r) (l : Nat) (P g S t : Word) : Word :=
  p.serve l P S (p.program l P g S) t
end DecoderData

namespace Action

theorem feedWords (a : Action E r l) (S : Value a.q.sig) (f : Value (a.target.expect S))
    (t : Value (a.q.input S)) (x : X) :
    (a.feed S f t).code x =
    (a.q.ink x).serve l (a.m.f.code x) (S.code x) (f.code x) (t.code x) := rfl

theorem mapWords (a : Action E r l) (S : Value a.q.sig) (x : X) :
    (a.applyTo S).code x =
    (a.q.ink x).program l (a.m.f.code x) (a.g.code x) (S.code x) := rfl

theorem outputWords (a : Action E r l) (S : Value a.q.sig)
    (t : Value (a.q.input S)) (x : X) :
    (a.get S t).code x = (a.q.ink x).output l (a.m.f.code x) (a.g.code x)
      (S.code x) (t.code x) := by
  unfold get DecoderData.output
  rw [feedWords,mapWords]

end Action
end GeneralIIR.Builder.Plain
