module

public import IIR.Tight.IndexedMethods

@[expose] public section

set_option autoImplicit false

/-! Applying the two arguments of a displayed IH clause. The input is
indexed by the actual constructor-label, not by an aligned proxy. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l k : Nat} [Fits l] [Fits (l+1)]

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
  have first := @TypeAt.beta room H X E _ _ m.q.p.I _ ((m.ask.stage S).lam f) z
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
end GeneralIIR.Tight.Builder.Indexed

/-! The three IH branches at a free family, decoder and motive. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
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
end GeneralIIR.Tight.Builder.Indexed

/-! The actual hypotheses carried at each of the three sorts of nodes. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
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
end GeneralIIR.Tight.Builder.Indexed

/-! Keep the labels of the map motive small under repeated reindexing. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section Words
variable {l k : Nat} [Fits l] [Fits (l+1)]

namespace DecoderData

def sending (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) : Word :=
  let d := Pred.sample r l
  ((d.up d.q.sig).IH d.q.sig.var).code (((((((),p.I),p.O),p.X),p.v),P),S)

def liveHyp (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S y t : Word) : Word :=
  let f := ap p.I (fun z => fn (p.input S z) (U (r.ih l))) (p.sending l P S) y
  atArg (p.input S y) (U (r.ih l)) f t

def hyp (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S y t : Word) : Word :=
  (GeneralIIR.Builder.Indexed.DecoderData.mk (r := ⟨r.i,r.j,r.k⟩) p.I p.O p.X p.v).hyp l P S y t

set_option maxHeartbeats 2500000 in
theorem markedHyp (p : DecoderData r) (P S y t : Word) :
    p.liveHyp l P S y t = p.hyp l P S y t := rfl

def method (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S z : Word) : Word :=
  pi (p.input S z) (p.hyp l P S z)

def all (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) : Word := pi p.I (p.method l P S)
end DecoderData

namespace Pred

theorem liveWords (m : Pred E r l) (S : Value m.q.sig) (z : Value m.q.p.I)
    (t : Value (m.q.input S z)) (x : X) :
    (m.hyp S z t).code x = (m.q.ink x).liveHyp l (m.f.code x) (S.code x) (z.code x) (t.code x) := rfl

theorem hypWords (m : Pred E r l) (S : Value m.q.sig) (z : Value m.q.p.I)
    (t : Value (m.q.input S z)) (x : X) :
    (m.hyp S z t).code x = (m.q.ink x).hyp l (m.f.code x) (S.code x) (z.code x) (t.code x) := by
  rw [m.liveWords,DecoderData.markedHyp]

def written (m : Pred E r l) (S : Value m.q.sig) (z : Value m.q.p.I)
    (t : Value (m.q.input S z)) : TypeAt E m.L :=
  ⟨(fun x => (m.q.ink x).hyp l (m.f.code x) (S.code x) (z.code x) (t.code x)),fun h => by
    have e : (m.hyp S z t).code =
        fun x => (m.q.ink x).hyp l (m.f.code x) (S.code x) (z.code x) (t.code x) :=
      funext (m.hypWords S z t)
    exact e ▸ (m.hyp S z t).ok h⟩

end Pred
end GeneralIIR.Tight.Builder.Indexed

/-! The motive for map is a genuine Π over the displayed input, with
codomain IH at that input. Its universe is max data (max i l). -/
namespace GeneralIIR.Tight.Builder.Indexed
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

def after (a : Action E r l) (S : Value a.q.sig) (z : Value a.q.p.I) :=
  let B := a.q.input S z
  (a.m.up B).written (S.pull B.drop) (z.pull B.drop) B.var

def row (a : Action E r l) (S : Value a.q.sig) (z : Value a.q.p.I) :=
  (a.q.input S z).pi (a.after S z)

def rows (a : Action E r l) (S : Value a.q.sig) :=
  let I := a.q.p.I
  (a.up I).row (S.pull I.drop) I.var

def all (a : Action E r l) (S : Value a.q.sig) := a.q.p.I.pi (a.rows S)

def tag (a : Action E r l) (S : Value a.q.sig) : TypeAt E (max r.data a.m.L) :=
  (a.all S).grade (Nat.max_eq_right
    (Nat.le_trans (Nat.le_max_right r.i r.k) (Nat.le_max_left r.data _)))

def target (a : Action E r l) : Target E r (max r.data a.m.L) :=
  ⟨a.q,(a.up a.q.sig).tag a.q.sig.var⟩

def specialize (a : Action E r l) (S : Value a.q.sig)
    (f : Value (a.target.expect S)) : Value (a.all S) :=
  f.retype _ (fun _ => rfl)

def head (a : Action E r l) (S : Value a.q.sig)
    (f : Value (a.target.expect S)) (z : Value a.q.p.I) : Value (a.row S z) :=
  a.q.p.I.cut (a.rows S) (a.specialize S f) z

def feed (a : Action E r l) (S : Value a.q.sig)
    (f : Value (a.target.expect S)) (z : Value a.q.p.I) (t : Value (a.q.input S z)) :
    Value (a.m.written S z t) := (a.q.input S z).cut (a.after S z) (a.head S f z) t

def next (a : Action E r l) (A : TypeAt E k) (R : Value (A.arrow a.q.sig))
    (h : Value (a.target.motive.hypothesis A R)) (u : Value A) (y : Value a.q.p.I)
    (t : Value (a.q.input (A.call a.q.sig R u) y)) :
    Value (a.m.written (A.call a.q.sig R u) y t) :=
  a.feed (A.call a.q.sig R u) (a.target.assume A R h u) y t

abbrev stage (a : Action E r l) (S : Value a.q.sig) := a.m.ask.stage S

def close (a : Action E r l) (S : Value a.q.sig)
    (f : Value ((a.up a.q.p.I).after (S.pull a.q.p.I.drop) a.q.p.I.var)) :
    Value (a.target.expect S) :=
  (a.q.p.I.lam ((a.stage S).lam f)).retype _ (fun _ => rfl)

end Action
end GeneralIIR.Tight.Builder.Indexed

/-! The three conversions for the map target. The displayed word at a
recursive continuation depends on the values of the full child function. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]

namespace Pred

theorem agree (m : Pred E r l) (S : Value m.q.sig) (z : Value m.q.p.I)
    (t : Value (m.q.input S z)) : (m.written S z t).Path (m.hyp S z t) := by
  intro d h
  change Section.EqAt _ (m.written S z t).code (m.hyp S z t).code _
  rw [show (m.hyp S z t).code = (m.written S z t).code from funext (m.hypWords S z t)]
  exact ((m.written S z t).ok h).same

theorem atEndEq (m : Pred E r l) (i : Value m.q.p.I) (o : Value (m.q.p.out i))
    (z : Value m.q.p.I) (t : Value (m.q.input (m.q.p.stop (CoreFields m.q.rules) i o) z)) :
    (m.written (m.q.p.stop (CoreFields m.q.rules) i o) z t).Path (one E m.q.atoms m.L) :=
  TypeAt.Path.trans (m.agree _ z t) (m.hypEnd i o z t)

theorem atArgEq (m : Pred E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (z : Value m.q.p.I) (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) z)) :
    (m.written (m.q.p.arg (CoreFields m.q.rules) A R) z t).Path
      (m.written (A.call m.q.sig R (m.q.left A R z t)) z (m.q.right A R z t)) :=
  TypeAt.Path.trans (m.agree _ z t) (TypeAt.Path.trans (m.hypArg A R z t)
    (TypeAt.Path.swap (m.agree _ z (m.q.right A R z t))))

def restTy (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) :=
  m.written ((m.q.p.outputs A i).call m.q.sig R (m.q.key A i R z t)) z (m.q.rest A i R z t)

theorem atRecEq (m : Pred E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) :
    (m.written (m.q.p.recField (CoreFields m.q.rules) A i R) z t).Path
      (smallPair (m.branchIH A i (m.q.letter A i R z t)) (m.restTy A i R z t) m.q.pairs) :=
  TypeAt.Path.trans (m.agree _ z t) (TypeAt.Path.trans (m.hypRec A i R z t)
    (smallPairCongr _ _ _ m.q.pairs (TypeAt.Path.swap (m.agree _ z (m.q.rest A i R z t)))))

end Pred
end GeneralIIR.Tight.Builder.Indexed

/-! Each recursive method pairs the supplied section at all children
with the recursive result at the continuation. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]

namespace Action

def last (a : Action E r l) (i : Value a.q.p.I) (o : Value (a.q.p.out i))
    (z : Value a.q.p.I) (t : Value (a.q.input (a.q.p.stop (CoreFields a.q.rules) i o) z)) :
    Value (a.m.written (a.q.p.stop (CoreFields a.q.rules) i o) z t) :=
  (star E (fun u => (a.q.rules u).toPoints) a.m.L).cast
    (TypeAt.Path.swap (a.m.atEndEq i o z t))

def ordinary (a : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow a.q.sig))
    (h : Value (a.target.motive.hypothesis A R)) (z : Value a.q.p.I)
    (t : Value (a.q.input (a.q.p.arg (CoreFields a.q.rules) A R) z)) :
    Value (a.m.written (a.q.p.arg (CoreFields a.q.rules) A R) z t) :=
  (a.next A R h (a.q.left A R z t) z (a.q.right A R z t)).cast
    (TypeAt.Path.swap (a.m.atArgEq A R z t))

def merge (a : Action E r l) (A : TypeAt E r.i) (i : Value (a.q.p.maps A))
    (R : Value ((a.q.p.outputs A i).arrow a.q.sig)) (z : Value a.q.p.I)
    (t : Value (a.q.input (a.q.p.recField (CoreFields a.q.rules) A i R) z))
    (v : Value (a.m.restTy A i R z t)) :
    Value (a.m.written (a.q.p.recField (CoreFields a.q.rules) A i R) z t) :=
  let B := a.m.branchIH A i (a.q.letter A i R z t)
  let u := a.m.mapped a.g A i (a.q.letter A i R z t)
  (together B (a.m.restTy A i R z t) a.q.pairing u v).cast
    (TypeAt.Path.swap (a.m.atRecEq A i R z t))

def recursive (a : Action E r l) (A : TypeAt E r.i) (i : Value (a.q.p.maps A))
    (R : Value ((a.q.p.outputs A i).arrow a.q.sig))
    (h : Value (a.target.motive.hypothesis (a.q.p.outputs A i) R)) (z : Value a.q.p.I)
    (t : Value (a.q.input (a.q.p.recField (CoreFields a.q.rules) A i R) z)) :
    Value (a.m.written (a.q.p.recField (CoreFields a.q.rules) A i R) z t) :=
  a.merge A i R z t
    (a.next (a.q.p.outputs A i) R h (a.q.key A i R z t) z (a.q.rest A i R z t))

end Action
end GeneralIIR.Tight.Builder.Indexed

/-! Binding the index and position of the two nonterminal clauses. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Action

def argResult (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) :
    Value (m.target.expect (m.q.p.arg (CoreFields m.q.rules) A R)) :=
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let Y := m.q.p.I
  let T := m.stage S
  let q := (m.up Y).up T
  let u := Y.drop.comp T.drop
  m.close S (q.ordinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var)

def recResult (m : Action E r l) (A : TypeAt E r.i) (idx : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A idx).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A idx) R)) :
    Value (m.target.expect (m.q.p.recField (CoreFields m.q.rules) A idx R)) :=
  let S := m.q.p.recField (CoreFields m.q.rules) A idx R
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  m.close S ((m.over u.asBridge).recursive (A.pull u) (idx.pull u) (R.pull u)
      (h.pull u) (Y.var.pull T.drop) T.var)

def atArg (m : Action F r l) (u : Bridge E F) (A : TypeAt E r.i)
    (R : Value (A.arrow (m.q.over u).sig))
    (h : Value ((m.target.over u).motive.hypothesis A R)) :
    Value ((m.target.over u).expect ((m.q.over u).p.arg (CoreFields (m.q.over u).rules) A R)) :=
  (m.over u).argResult A R h

def atRec (m : Action F r l) (u : Bridge E F) (A : TypeAt E r.i)
    (idx : Value ((m.q.over u).p.maps A))
    (R : Value (((m.q.over u).p.outputs A idx).arrow (m.q.over u).sig))
    (h : Value ((m.target.over u).motive.hypothesis ((m.q.over u).p.outputs A idx) R)) :
    Value ((m.target.over u).expect
      ((m.q.over u).p.recField (CoreFields (m.q.over u).rules) A idx R)) :=
  (m.over u).recResult A idx R h

def argBody (m : Action E r l) : Value m.target.ordinary.need :=
  let w := m.target
  let U := w.domains
  let R := w.choices
  let B := w.ordinary.premise
  let v := ((U.drop.comp R.drop).comp B.drop).asBridge
  m.atArg v ((U.var.el.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

def recBody (m : Action E r l) : Value m.target.recursive.need :=
  let w := m.target
  let U := w.domains
  let G := w.routes
  let R := w.responses
  let B := w.recursive.premise
  let v := (((U.drop.comp G.drop).comp R.drop).comp B.drop).asBridge
  m.atRec v (((U.var.el.pull G.drop).pull R.drop).pull B.drop)
    ((G.var.pull R.drop).pull B.drop) (R.var.pull B.drop) B.var

def endResult (m : Action E r l) (z : Value m.q.p.I) (o : Value (m.q.p.out z)) :
    Value (m.target.expect (m.q.p.stop (CoreFields m.q.rules) z o)) :=
  let S := m.q.p.stop (CoreFields m.q.rules) z o
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  m.close S ((m.over u.asBridge).last (z.pull u) (o.pull u) (Y.var.pull T.drop) T.var)

def endBody (m : Action E r l) : Value m.target.endTarget :=
  let t := m.target
  let u := (t.atoms.drop.comp t.payload.drop).asBridge
  (m.over u).endResult (t.atoms.var.pull t.payload.drop) t.payload.var

def program (m : Action E r l) : Program E r (max r.data m.m.L) :=
  ⟨m.target,m.endBody,m.argBody,m.recBody⟩

end Action
end GeneralIIR.Tight.Builder.Indexed

/-! A single map template with its free family, decoder, motive and
section supplied at the current stage. -/
namespace GeneralIIR.Tight.Builder.Indexed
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

def get (a : Action E r l) (S : Value a.q.sig) (z : Value a.q.p.I)
    (t : Value (a.q.input S z)) : Value (a.m.written S z t) :=
  a.feed S (a.applyTo S) z t

end Action
end GeneralIIR.Tight.Builder.Indexed
