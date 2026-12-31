module

public import IIR.Tests.Answers

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 1900000
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]

section
/-! Dependent abstraction in the open map methods. -/
open _root_.GeneralIIR.Tight.Section Words

namespace DecoderData
def responseTo (p : DecoderData r) (O : Word) (S : Word) (t : Word → Word) : Word :=
  lam (p.input S) (fun _ => O) t
end DecoderData

namespace DecoderData
def responseAt (p : DecoderData r) (S : Word) (t : Word → Word) : Word :=
  lam (p.input S) (fun _ => p.O) t
end DecoderData

namespace Answer
variable {l : Nat} [Fits l]

theorem outputsArg (m : Answer E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (x : X) :
    let p := m.q.ink x
    (m.argResult A R h).code x = p.responseTo (m.tail.code x) (p.argLabel (A.code x) (R.code x))
      (p.increaseFAt l (m.tail.code x) (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let D := q.ordinary (A.pull u) (R.pull u) (h.pull u) T.var
  let F := fun t => D.code (x,t)
  have e : F = (m.q.ink x).increaseFAt l (m.tail.code x) (A.code x) (R.code x) (h.code x) :=
    funext fun t => q.inkOrdinaryF (A.pull u) (R.pull u) (h.pull u) T.var (x,t)
  dsimp only
  rw [←e]
  rfl

theorem outputsRec (m : Answer E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A) R)) (x : X) :
    let p := m.q.ink x
    (m.recResult A R h).code x = p.responseTo (m.tail.code x) (p.recLabel (A.code x) (R.code x))
      (p.growFAt l (m.tail.code x) (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A R
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let D := q.recursive (A.pull u) (R.pull u) (h.pull u) T.var
  let F := fun t => D.code (x,t)
  have e : F = (m.q.ink x).growFAt l (m.tail.code x) (A.code x) (R.code x) (h.code x) :=
    funext fun t => q.inkRecF (A.pull u) (R.pull u) (h.pull u) T.var (x,t)
  dsimp only
  rw [←e]
  rfl

end Answer

namespace Algebra

theorem outputsArg (m : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow m.sig))
    (h : Value (m.reply.target.motive.hypothesis A R)) (x : X) :
    let p := m.ink x
    (m.reply.argResult A R h).code x = p.responseAt (p.argLabel (A.code x) (R.code x))
      (p.increaseF (A.code x) (R.code x) (h.code x)) :=
  m.reply.outputsArg A R h x

theorem outputsRec (m : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((m.p.outputs A).arrow m.sig))
    (h : Value (m.reply.target.motive.hypothesis (m.p.outputs A) R)) (x : X) :
    let p := m.ink x
    (m.reply.recResult A R h).code x = p.responseAt (p.recLabel (A.code x) (R.code x))
      (p.growF (A.code x) (R.code x) (h.code x)) :=
  m.reply.outputsRec A R h x

end Algebra

end

section
/-! The map template is natural in all free words. -/
open _root_.GeneralIIR.Section

namespace Answer
variable {l : Nat} [Fits l]

theorem outputsArgRaw (m : Answer E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.argBody.code (((x,A),R),h) = p.responseTo (m.tail.code x) (p.argLabel A R)
      (p.increaseFAt l (m.tail.code x) A R h) := by
  let U := m.target.domains
  let D := m.target.choices
  let B := m.target.ordinary.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).outputsArg ((U.var.el.pull D.drop).pull B.drop)
    (D.var.pull B.drop) B.var (((x,A),R),h)

theorem outputsRecRaw (m : Answer E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.recBody.code (((x,A),R),h) = p.responseTo (m.tail.code x) (p.recLabel A R)
      (p.growFAt l (m.tail.code x) A R h) := by
  let U := m.target.domains
  let D := m.target.responses
  let B := m.target.recursive.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).outputsRec ((U.var.el.pull D.drop).pull B.drop)
    (D.var.pull B.drop) B.var (((x,A),R),h)

end Answer
namespace Algebra

theorem outputsArgRaw (m : Algebra E r) (x : X) (A R h : Word) :
    let p := m.ink x
    m.reply.argBody.code (((x,A),R),h) = p.responseAt (p.argLabel A R)
      (p.increaseF A R h) :=
  m.reply.outputsArgRaw x A R h

theorem outputsRecRaw (m : Algebra E r) (x : X) (A R h : Word) :
    let p := m.ink x
    m.reply.recBody.code (((x,A),R),h) = p.responseAt (p.recLabel A R)
      (p.growF A R h) :=
  m.reply.outputsRecRaw x A R h

theorem argMoveF (m : Algebra F r) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).reply.argBody.code (((x,A),R),h) = m.reply.argBody.code (((u.fn x,A),R),h) := by
  rw [outputsArgRaw,outputsArgRaw]
  rfl

theorem recMoveF (m : Algebra F r) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).reply.recBody.code (((x,A),R),h) = m.reply.recBody.code (((u.fn x,A),R),h) := by
  rw [outputsRecRaw,outputsRecRaw]
  rfl

theorem moveOutput (m : Algebra F r) (u : Bridge E F) (x : X) :
    (m.over u).outputProgram.methods.fold.code x = m.outputProgram.methods.fold.code (u.fn x) :=
  Program.same _ x _ (u.fn x) rfl rfl (fun _ => rfl) (m.argMoveF u x) (m.recMoveF u x)

theorem readOutput (m : Algebra E r) : m.outputProgram.methods.fold.code = m.computing.code := by
  funext x
  have e := (sample r).moveOutput m.frame x
  rw [rebound] at e
  exact e

theorem outputExact (m : Algebra E r) (S : Value m.sig) :
    m.outputProgram.eval S = m.valuesAt S :=
  marked (congrArg (fun f => act m.sig.code m.reply.target.motive.endpoint.code f S.code) m.readOutput)

end Algebra

end

end GeneralIIR.Tight.Builder.Plain

end

namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]

section
/-! Reducing each branch on the instantiation of the generic fold. -/
variable {k : Nat}
namespace Algebra
set_option maxHeartbeats 1900000

def branch (m : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow m.sig)) :=
  m.outputProgram.methods.descend A R

theorem feedPath (m : Algebra E r) (S : Value m.sig)
    (v w : Value (m.reply.target.expect S)) (t : Value (m.input S))
    (e : v.Path w) : (m.reply.feed S v t).Path (m.reply.feed S w t) := by
  intro d b Γ x p
  exact Value.Path.atArg (a := m.input S) (b := m.p.O.pull (m.input S).drop)
    (f := v) (g := w) e t b p

theorem feedClose (m : Algebra E r) (S : Value m.sig)
    (v : Value (m.reply.target.expect S)) (t : Value (m.input S))
    (f : Value (m.p.O.pull (m.input S).drop))
    (e : v.Path (m.reply.close S f)) :
    (m.reply.feed S v t).Path (f.pull t.insert) := by
  intro d a Γ x w
  exact (m.input S).atLambda (b := m.p.O.pull (m.input S).drop) (v := v) f t e a w

theorem feedStep (m : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow m.sig))
    (a : Value A) (t : Value (m.input (A.call m.sig R a))) :
    (m.reply.next A R (m.branch A R) a t).Path (m.provide (A.call m.sig R a) t) := by
  have v : (m.reply.target.assume A R (m.branch A R) a).Path (m.valuesAt (A.call m.sig R a)) := by
    rw [←m.outputExact]
    exact m.outputProgram.descendBeta A R a
  intro d h Γ b p
  exact m.feedPath _ _ _ t v h p

theorem closedEnd (m : Algebra E r) (o : Value m.p.O) :
    (m.valuesAt (m.p.stop (CoreFields m.rules) o)).Path (m.endReply o) := by
  rw [←m.outputExact]
  intro d b Γ x w
  exact m.outputProgram.endBeta o b w

theorem closedArg (m : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow m.sig)) :
    (m.valuesAt (m.p.arg (CoreFields m.rules) A R)).Path
      (m.reply.argResult A R (m.branch A R)) := by
  rw [←m.outputExact]
  have w : (m.outputProgram.argValue.pull (m.outputProgram.argArgs A R)) =
      m.reply.argResult A R (m.branch A R) := by
    apply marked
    funext x
    exact (m.outputsArgRaw x (A.code x) (R.code x) ((m.branch A R).code x)).trans
      (m.outputsArg A R (m.branch A R) x).symm
  rw [←w]
  intro d b Γ x p
  exact m.outputProgram.argBeta A R b p

theorem closedRec (m : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((m.p.outputs A).arrow m.sig)) :
    (m.valuesAt (m.p.recField (CoreFields m.rules) A R)).Path
      (m.reply.recResult A R (m.branch (m.p.outputs A) R)) := by
  rw [←m.outputExact]
  have w : (m.outputProgram.recValue.pull (m.outputProgram.recRecs A R)) =
      m.reply.recResult A R (m.branch (m.p.outputs A) R) := by
    apply marked
    funext x
    let h := m.branch (m.p.outputs A) R
    exact (m.outputsRecRaw x (A.code x) (R.code x) (h.code x)).trans
      (m.outputsRec A R h x).symm
  rw [←w]
  intro d b Γ x p
  exact m.outputProgram.recBeta A R b p

end Algebra

end

section
/-! Judgmental computation of F at each signature constructor. -/
set_option maxHeartbeats 1900000
namespace Algebra

theorem provideEnd (m : Algebra E r) (o : Value m.p.O)
    (t : Value (m.input (m.p.stop (CoreFields m.rules) o))) :
    (m.provide (m.p.stop (CoreFields m.rules) o) t).Path o := by
  let S := m.p.stop (CoreFields m.rules) o
  let f := o.pull (m.input S).drop
  intro d b Γ x p
  exact m.feedClose S (m.valuesAt S) t f (m.closedEnd o) b p

theorem provideArg (m : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow m.sig))
    (t : Value (m.input (m.p.arg (CoreFields m.rules) A R))) :
    (m.provide (m.p.arg (CoreFields m.rules) A R) t).Path
      (m.provide (A.call m.sig R (m.left A R t)) (m.right A R t)) := by
  let S := m.p.arg (CoreFields m.rules) A R
  let h := m.branch A R
  let T := m.input S
  let u := T.drop
  let q := m.reply.up T
  let f := q.ordinary (A.pull u) (R.pull u) (h.pull u) T.var
  have w : (f.pull t.insert) = m.reply.ordinary A R h t := by
    apply marked
    funext x
    exact (q.inkOrdinaryF (A.pull u) (R.pull u) (h.pull u) T.var (x,t.code x)).trans
      (m.reply.inkOrdinaryF A R h t x).symm
  apply Value.Path.trans (y := m.reply.ordinary A R h t)
  · rw [←w]
    intro d b Γ x p
    exact m.feedClose S (m.valuesAt S) t f (m.closedArg A R) b p
  · intro d b Γ x p
    exact m.feedStep A R (m.left A R t) (m.right A R t) b p

theorem provideRec (m : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((m.p.outputs A).arrow m.sig))
    (t : Value (m.input (m.p.recField (CoreFields m.rules) A R))) :
    (m.provide (m.p.recField (CoreFields m.rules) A R) t).Path
      (m.provide ((m.p.outputs A).call m.sig R (m.key A R t))
        (m.rest A R t)) := by
  let S := m.p.recField (CoreFields m.rules) A R
  let h := m.branch (m.p.outputs A) R
  let T := m.input S
  let u := T.drop
  let q := m.reply.up T
  let f := q.recursive (A.pull u) (R.pull u) (h.pull u) T.var
  have w : (f.pull t.insert) = m.reply.recursive A R h t := by
    apply marked
    funext x
    exact (q.inkRecF (A.pull u) (R.pull u) (h.pull u) T.var (x,t.code x)).trans
      (m.reply.inkRecF A R h t x).symm
  apply Value.Path.trans (y := m.reply.recursive A R h t)
  · rw [←w]
    intro d b Γ x p
    exact m.feedClose S (m.valuesAt S) t f (m.closedRec A R) b p
  · intro d b Γ x p
    exact m.feedStep (m.p.outputs A) R (m.key A R t)
      (m.rest A R t) b p

end Algebra

end

end GeneralIIR.Tight.Builder.Plain

section
/-! The literal labels in F at an arbitrary output. -/
set_option maxHeartbeats 780000
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]
open _root_.GeneralIIR.Section Words

namespace DecoderData

def answerF (p : DecoderData r) (l : Nat) [Fits l] (O : (Word → Word)) (S : Word) : Word :=
  pi p.I (fun z => fn (p.input S z) (O z))

def requestF (p : DecoderData r) (l : Nat) [Fits l] (O : (Word → Word)) (S : Word) : Word :=
  let c := U (max r.data l)
  atArg p.sig c (lam p.sig (fun _ => c) (p.answerF l O)) S

def stepF (p : DecoderData r) (l : Nat) [Fits l] (O : (Word → Word)) (B R h a z t : Word) : Word :=
  let S := atArg B p.sig R a
  let f := ap B (fun b => p.requestF l O (atArg B p.sig R b)) h a
  let g := ap p.I (fun y => fn (p.input S y) (O y)) f z
  atArg (p.input S z) (O z) g t

def increaseF (p : DecoderData r) (l : Nat) [Fits l] (O : (Word → Word)) (A R h z t : Word) : Word :=
  p.stepF l O A R h (p.fst A R z t) z (p.snd A R z t)

def growF (p : DecoderData r) (l : Nat) [Fits l] (O : (Word → Word)) (A i R h z t : Word) : Word :=
  p.stepF l O (p.types A i) R h (p.values A i (p.letter A i R z t)) z (p.rest A i R z t)

end DecoderData
variable {k : Nat}
namespace Answer
variable {l : Nat} [Fits l]

theorem inkStepF (m : Answer E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (a : Value A) (z : Value m.q.p.I)
    (t : Value (m.q.input (A.call m.q.sig R a) z)) (x : X) :
    (m.next A R h a z t).code x =
    (m.q.ink x).stepF l (fun z => m.tail.code (x,z)) (A.code x) (R.code x) (h.code x) (a.code x) (z.code x) (t.code x) := rfl

theorem inkOrdinaryF (m : Answer E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) z)) (x : X) :
    (m.ordinary A R h z t).code x =
    (m.q.ink x).increaseF l (fun z => m.tail.code (x,z)) (A.code x) (R.code x) (h.code x) (z.code x) (t.code x) := by
  refine (m.inkStepF A R h (m.q.left A R z t) z (m.q.right A R z t) x).trans ?_
  rw [m.q.inkLeft A R z t x,m.q.inkRight A R z t x]
  rfl

theorem inkRecF (m : Answer E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A i) R)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) (x : X) :
    (m.recursive A i R h z t).code x =
    (m.q.ink x).growF l (fun z => m.tail.code (x,z)) (A.code x) (i.code x) (R.code x) (h.code x) (z.code x) (t.code x) := by
  let a := m.q.letter A i R z t
  refine (m.inkStepF (m.q.p.outputs A i) R h (m.q.values A i a) z (m.q.rest A i R z t) x).trans ?_
  rw [m.q.inkValues A i a x,m.q.inkRest A i R z t x]
  dsimp only [a]
  rw [m.q.inkLetter A i R z t x]
  rfl

end Answer

end GeneralIIR.Tight.Builder.Indexed

end

/-! Dependent abstraction in the open map methods. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]
open _root_.GeneralIIR.Section Words

namespace DecoderData
def responseAt (p : DecoderData r) (O : (Word → Word)) (S : Word) (t : Word → Word → Word) : Word :=
  lam p.I (fun y => fn (p.input S y) (O y)) fun z => lam (p.input S z) (fun _ => O z) (t z)
end DecoderData

namespace Answer
variable {l : Nat} [Fits l]
set_option maxHeartbeats 780000

theorem columnF (m : Answer E r l) (S : Value m.q.sig)
    (f : Value (((m.up m.q.p.I).up (m.stage S)).result (m.q.p.I.var.pull (m.stage S).drop))) (x : X)
    (v : Word → Word → Word) (p : ∀ z t, f.code ((x,z),t) = v z t) :
    (m.close S f).code x = (m.q.ink x).responseAt (fun z => m.tail.code (x,z)) (S.code x) v := by
  have eq : (fun z t => f.code ((x,z),t)) = v := funext fun z => funext (p z)
  rw [←eq]
  rfl

theorem outputsArg (m : Answer E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (x : X) :
    let p := m.q.ink x
    (m.argResult A R h).code x = p.responseAt (fun z => m.tail.code (x,z)) (p.argLabel (A.code x) (R.code x))
      (p.increaseF l (fun z => m.tail.code (x,z)) (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := q.ordinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  dsimp only
  rw [←Pred.argLabel m.q A R x]
  exact m.columnF S f x _ fun z t =>
    q.inkOrdinaryF (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z),t)

theorem outputsRec (m : Answer E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A i) R)) (x : X) :
    let p := m.q.ink x
    (m.recResult A i R h).code x = p.responseAt (fun z => m.tail.code (x,z)) (p.recLabel (A.code x) (i.code x) (R.code x))
      (p.growF l (fun z => m.tail.code (x,z)) (A.code x) (i.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A i R
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := q.recursive (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  dsimp only
  rw [←Pred.recLabel m.q A i R x]
  exact m.columnF S f x _ fun z t =>
    q.inkRecF (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z),t)

end Answer

end GeneralIIR.Tight.Builder.Indexed
