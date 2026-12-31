module

public import IIR.Tight.OrdinaryMethods

@[expose] public section

set_option autoImplicit false

/-! The displayed ordinary IH program and its open computations. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section
variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Pred

theorem argBodyWords (m : Pred E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.ask.argBody.code (((x,A),R),h) = p.column l (p.argLabel A R)
      (p.increase l A R h) := by
  let U := m.node.domains
  let D := m.node.choices
  let B := m.node.ordinary.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).argWords ((U.var.el.pull D.drop).pull B.drop)
    (D.var.pull B.drop) B.var (((x,A),R),h)

theorem recBodyWords (m : Pred E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.recBody.code (((x,A),R),h) = p.column l (p.recLabel A R)
      (p.iterate l (m.f.code x) A R h) := by
  let U := m.node.domains
  let D := m.node.responses
  let B := m.node.recursive.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).recWords ((U.var.el.pull D.drop).pull B.drop)
    (D.var.pull B.drop) B.var (((x,A),R),h)

theorem argMove (m : Pred F r l) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).ask.argBody.code (((x,A),R),h) = m.ask.argBody.code (((u.fn x,A),R),h) := by
  rw [argBodyWords,argBodyWords]
  rfl

theorem recMove (m : Pred F r l) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).recBody.code (((x,A),R),h) = m.recBody.code (((u.fn x,A),R),h) := by
  rw [recBodyWords,recBodyWords]
  rfl

theorem moveIH (m : Pred F r l) (u : Bridge E F) (x : X) :
    (m.over u).ihProgram.methods.fold.code x = m.ihProgram.methods.fold.code (u.fn x) :=
  Program.same _ x _ (u.fn x) rfl rfl (fun _ => rfl) (m.argMove u x) (m.recMove u x)

theorem readIH (m : Pred E r l) : m.ihProgram.methods.fold.code = m.handle.code := by
  funext x
  have e := (sample r l).moveIH m.frame x
  rw [rebound] at e
  exact e

theorem exactIH (m : Pred E r l) (S : Value m.q.sig) :
    m.ihProgram.eval S = m.IH S :=
  marked (congrArg (fun f => act m.q.sig.code m.node.motive.endpoint.code f S.code) m.readIH)

end Pred
end GeneralIIR.Tight.Builder.Plain

/-! The three IH branches at a free family, decoder and motive. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Pred

variable {k : Nat}

def branch (m : Pred E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig)) :=
  m.ihProgram.methods.descend A R

theorem feedClose (m : Pred E r l) (S : Value m.q.sig)
    (v : Value (m.node.expect S)) (t : Value (m.q.input S))
    (f : Value (TypeAt.U (m.q.input S).bind m.L))
    (e : v.Path (m.ask.close S f)) :
    (m.ask.feed S v t).Path (f.pull t.insert) := by
  intro d b Γ x p
  exact (m.q.input S).atLambda (b := TypeAt.U (m.q.input S).bind m.L) (v := v) f t e b p

theorem feedStep (m : Pred E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (a : Value A) (t : Value (m.q.input (A.call m.q.sig R a))) :
    (m.ask.next A R (m.branch A R) a t).el.Path (m.hyp (A.call m.q.sig R a) t) := by
  have v : (m.node.assume A R (m.branch A R) a).Path (m.IH (A.call m.q.sig R a)) := by
    rw [←m.exactIH]
    exact m.ihProgram.descendBeta A R a
  let S := A.call m.q.sig R a
  intro d b Γ x p
  exact TypeAt.arrowApply (m.q.input S) m.ask.tail (f := m.node.assume A R (m.branch A R) a)
    (g := m.IH S) (u := t) (v := t) v (fun h => (t.ok h).same) b p

theorem closedEnd (m : Pred E r l) (o : Value m.q.p.O) :
    (m.IH (m.q.p.stop (CoreFields m.q.rules) o)).Path (m.atEnd o) := by
  rw [←m.exactIH]
  intro d b Γ x w
  exact m.ihProgram.endBeta o b w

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

theorem closedRec (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig)) :
    (m.IH (m.q.p.recField (CoreFields m.q.rules) A R)).Path
      (m.atRec A R (m.branch (m.q.p.outputs A) R)) := by
  rw [←m.exactIH]
  have w : (m.ihProgram.recValue.pull (m.ihProgram.recRecs A R)) =
      m.atRec A R (m.branch (m.q.p.outputs A) R) := by
    apply marked
    funext x
    let h := m.branch (m.q.p.outputs A) R
    exact (m.recBodyWords x (A.code x) (R.code x) (h.code x)).trans
      (m.recWords A R h x).symm
  rw [←w]
  intro d b Γ x p
  exact m.ihProgram.recBeta A R b p

end Pred
end GeneralIIR.Tight.Builder.Plain

/-! The actual hypotheses carried at each of the three sorts of nodes. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Pred

theorem hypEnd (m : Pred E r l) (o : Value m.q.p.O)
    (t : Value (m.q.input (m.q.p.stop (CoreFields m.q.rules) o))) :
    (m.hyp (m.q.p.stop (CoreFields m.q.rules) o) t).Path (one E m.q.atoms m.L) := by
  let S := m.q.p.stop (CoreFields m.q.rules) o
  intro d b Γ x p
  exact m.feedClose S (m.IH S) t (one _ m.q.atoms m.L).name (m.closedEnd o) b p

def later (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R))) :=
  m.hyp (A.call m.q.sig R (m.q.left A R t)) (m.q.right A R t)

theorem hypArg (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R))) :
    (m.hyp (m.q.p.arg (CoreFields m.q.rules) A R) t).Path (m.later A R t) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let h := m.branch A R
  let T := m.q.input S
  let q := m.up T
  let u := T.drop
  let v := q.ask.ordinary (A.pull u) (R.pull u) (h.pull u) T.var
  let g := m.ask.ordinary A R h t
  apply TypeAt.Path.trans (B := g.el)
  · intro d b Γ x p
    have w : (v.pull t.insert) = g := by
      apply marked
      funext a
      exact (q.inkOrdinary (A.pull u) (R.pull u) (h.pull u) T.var
        (a,t.code a)).trans (m.inkOrdinary A R h t a).symm
    have e := m.feedClose S (m.IH S) t v (m.closedArg A R) b p
    erw [w] at e
    exact e
  · intro d b Γ x p
    exact m.feedStep A R (m.q.left A R t) (m.q.right A R t) b p

def remaining (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :=
  m.hyp ((m.q.p.outputs A).call m.q.sig R (m.q.key A R t)) (m.q.rest A R t)

def newest (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :=
  Indexed.smallPair (m.branchIH A (m.q.letter A R t)) (m.remaining A R t) m.q.pairs

theorem hypRec (m : Pred E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :
    (m.hyp (m.q.p.recField (CoreFields m.q.rules) A R) t).Path (m.newest A R t) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A R
  let h := m.branch (m.q.p.outputs A) R
  let T := m.q.input S
  let u := T.drop
  let v := (m.up T).both (A.pull u) (R.pull u) (h.pull u) T.var
  apply TypeAt.Path.trans (B := m.both A R h t)
  · intro d b Γ x p
    have w : (v.name.pull t.insert) = (m.both A R h t).name := by
      apply marked
      funext a
      exact ((m.over u.asBridge).inkBoth (A.pull u) (R.pull u) (h.pull u)
        T.var (a,t.code a)).trans (m.inkBoth A R h t a).symm
    have e := m.feedClose S (m.IH S) t v.name (m.closedRec A R) b p
    erw [w] at e
    exact e
  · apply Indexed.smallPairCongr (h := m.q.pairs)
    intro d b Γ x p
    exact m.feedStep (m.q.p.outputs A) R (m.q.key A R t) (m.q.rest A R t) b p

end Pred
end GeneralIIR.Tight.Builder.Plain

/-! Keep the labels of the map motive small under repeated reindexing. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section Words
variable {l k : Nat} [Fits l] [Fits (l+1)]

namespace DecoderData

def sending (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) : Word :=
  let d := Pred.sample r l
  ((d.up d.q.sig).IH d.q.sig.var).code ((((((),p.O),p.X),p.v),P),S)

def liveHyp (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S t : Word) : Word :=
  atArg (p.input S) (U (r.ih l)) (p.sending l P S) t

def hyp (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S t : Word) : Word :=
  (GeneralIIR.Builder.Plain.DecoderData.mk (r := ⟨r.i,r.j⟩) p.O p.X p.v).hyp l P S t

set_option maxHeartbeats 2500000 in
theorem markedHyp (p : DecoderData r) (P S t : Word) :
    p.liveHyp l P S t = p.hyp l P S t := rfl

def all (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) : Word :=
  pi (p.input S) (p.hyp l P S)

end DecoderData

namespace Pred

theorem liveWords (m : Pred E r l) (S : Value m.q.sig)
    (t : Value (m.q.input S)) (x : X) :
    (m.hyp S t).code x = (m.q.ink x).liveHyp l (m.f.code x) (S.code x) (t.code x) := rfl

theorem hypWords (m : Pred E r l) (S : Value m.q.sig)
    (t : Value (m.q.input S)) (x : X) :
    (m.hyp S t).code x = (m.q.ink x).hyp l (m.f.code x) (S.code x) (t.code x) := by
  rw [m.liveWords,DecoderData.markedHyp]

def written (m : Pred E r l) (S : Value m.q.sig)
    (t : Value (m.q.input S)) : TypeAt E m.L :=
  ⟨(fun x => (m.q.ink x).hyp l (m.f.code x) (S.code x) (t.code x)),fun h => by
    have e : (m.hyp S t).code =
        fun x => (m.q.ink x).hyp l (m.f.code x) (S.code x) (t.code x) :=
      funext (m.hypWords S t)
    exact e ▸ (m.hyp S t).ok h⟩

end Pred
end GeneralIIR.Tight.Builder.Plain

/-! The motive for map is a genuine Π over the displayed input, with
codomain IH at that input. Its universe is max data (max i l). -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l k : Nat} [Fits l] [Fits (l+1)]

structure Action (E : Stage H X) (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] [Fits (l+1)] where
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
end GeneralIIR.Tight.Builder.Plain

/-! The three conversions for the map target. The displayed word at a
recursive continuation depends on the values of the full child function. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]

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
end GeneralIIR.Tight.Builder.Plain

/-! Each recursive method pairs the supplied section at all children
with the recursive result at the continuation. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]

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
end GeneralIIR.Tight.Builder.Plain

/-! Binding the index and position of the two nonterminal clauses. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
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
end GeneralIIR.Tight.Builder.Plain

/-! A single map template with its free family, decoder, motive and
section supplied at the current stage. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]

namespace Action

def sample (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] [Fits (l+1)] : Action (Pred.sample r l).success.bind r l :=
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
end GeneralIIR.Tight.Builder.Plain
