module

public import IIR.ReflectionData.PlainOutput

@[expose] public section

set_option autoImplicit false

section
/-! The map template is natural in all free words. -/
set_option maxHeartbeats 780000
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]
open _root_.GeneralIIR.Section Words

namespace Answer
variable {l : Nat} [Fits l]

theorem outputsArgRaw (m : Answer E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.argBody.code (((x,A),R),h) = p.responseAt (fun z => m.tail.code (x,z)) (p.argLabel A R)
      (p.increaseF l (fun z => m.tail.code (x,z)) A R h) := by
  let w := m.target
  let U := w.domains
  let D := w.choices
  let B := w.ordinary.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).outputsArg ((U.var.el.pull D.drop).pull B.drop) (D.var.pull B.drop)
    B.var (((x,A),R),h)

theorem outputsRecRaw (m : Answer E r l) (x : X) (A i R h : Word) :
    let p := m.q.ink x
    m.recBody.code ((((x,A),i),R),h) = p.responseAt (fun z => m.tail.code (x,z)) (p.recLabel A i R)
      (p.growF l (fun z => m.tail.code (x,z)) A i R h) := by
  let w := m.target
  let U := w.domains
  let G := w.routes
  let D := w.responses
  let B := w.recursive.premise
  let v := (((U.drop.comp G.drop).comp D.drop).comp B.drop).asBridge
  exact (m.over v).outputsRec (((U.var.el.pull G.drop).pull D.drop).pull B.drop)
    ((G.var.pull D.drop).pull B.drop) (D.var.pull B.drop) B.var ((((x,A),i),R),h)

end Answer
namespace Algebra
set_option maxHeartbeats 780000 in
theorem endRawF (m : Algebra F r) (u : Bridge E F) (x : X) (z o : Word) :
    (m.over u).endBody.code ((x,z),o) = m.endBody.code ((u.fn x,z),o) := rfl

theorem argRawF (m : Algebra F r) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).reply.argBody.code (((x,A),R),h) = m.reply.argBody.code (((u.fn x,A),R),h) := by
  rw [Answer.outputsArgRaw,Answer.outputsArgRaw]
  rfl

theorem recRawF (m : Algebra F r) (u : Bridge E F) (x : X) (A I R h : Word) :
    (m.over u).reply.recBody.code ((((x,A),I),R),h) = m.reply.recBody.code ((((u.fn x,A),I),R),h) := by
  rw [Answer.outputsRecRaw,Answer.outputsRecRaw]
  rfl

theorem moveOutput (m : Algebra F r) (u : Bridge E F) (x : X) :
    (m.over u).outputProgram.methods.fold.code x = m.outputProgram.methods.fold.code (u.fn x) :=
  Program.same _ x _ (u.fn x) rfl rfl rfl (m.endRawF u x) (m.argRawF u x) (m.recRawF u x)

theorem readOutput (m : Algebra E r) : m.outputProgram.methods.fold.code = m.computing.code := by
  funext x
  have e := (sample r).moveOutput m.frame x
  rw [rebound] at e
  exact e

theorem outputExact (m : Algebra E r) (S : Value m.sig) :
    m.outputProgram.eval S = m.valuesAt S :=
  marked (congrArg (fun f => act m.sig.code m.reply.target.motive.endpoint.code f S.code) m.readOutput)

end Algebra

end GeneralIIR.Tight.Builder.Indexed

end

namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]

section
/-! Reducing each branch on the instantiation of the generic fold. -/
variable {k : Nat}
namespace Algebra
set_option maxHeartbeats 2600000

def send (m : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow m.sig)) :=
  m.outputProgram.methods.descend A R

theorem feedPath (m : Algebra E r) (S : Value m.sig)
    (v w : Value (m.reply.target.expect S)) (z : Value m.p.I) (t : Value (m.input S z))
    (e : v.Path w) : (m.reply.feed S v z t).Path (m.reply.feed S w z t) := by
  let f := m.p.I.cut (m.reply.entry S) (m.reply.specialize S v) z
  let g := m.p.I.cut (m.reply.entry S) (m.reply.specialize S w) z
  apply TypeAt.arrowApply (m.input S z) (m.p.out z) (f := f) (g := g) (u := t) (v := t)
  · exact Value.Path.atArg (a := m.p.I) (b := m.reply.entry S)
      (f := m.reply.specialize S v) (g := m.reply.specialize S w) e z
  · exact fun h => (t.ok h).same

theorem feedClose (m : Algebra E r) (S : Value m.sig)
    (v : Value (m.reply.target.expect S)) (z : Value m.p.I) (t : Value (m.input S z))
    (f : Value (((m.reply.up m.p.I).up (m.reply.stage S)).result (m.p.I.var.pull (m.reply.stage S).drop)))
    (e : v.Path (m.reply.close S f)) :
    (m.reply.feed S v z t).Path (f.pull (z.insert.snoc (m.reply.stage S) t)) := by
  apply Value.Path.trans (m.feedPath S v (m.reply.close S f) z t e)
  have first := @TypeAt.beta room H X E _ _ m.p.I _ ((m.reply.stage S).lam f) z
  intro d a Γ x w
  exact z.insert.asBridge.reduce (m.reply.stage S) f t first a w

theorem feedStep (m : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow m.sig))
    (a : Value A) (z : Value m.p.I) (t : Value (m.input (A.call m.sig R a) z)) :
    (m.reply.next A R (m.send A R) a z t).Path (m.provide (A.call m.sig R a) z t) := by
  have v : (m.reply.target.assume A R (m.send A R) a).Path (m.valuesAt (A.call m.sig R a)) := by
    rw [←m.outputExact]
    exact m.outputProgram.descendBeta A R a
  intro d h Γ b p
  exact m.feedPath _ _ _ z t v h p

theorem closedEnd (m : Algebra E r) (i : Value m.p.I) (o : Value (m.p.out i)) :
    (m.valuesAt (m.p.stop (CoreFields m.rules) i o)).Path (m.endReply i o) := by
  rw [←m.outputExact]
  intro d b Γ x w
  exact m.outputProgram.endBeta i o b w

theorem closedArg (m : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow m.sig)) :
    (m.valuesAt (m.p.arg (CoreFields m.rules) A R)).Path
      (m.reply.argResult A R (m.send A R)) := by
  rw [←m.outputExact]
  have w : (m.outputProgram.argValue.pull (m.outputProgram.argArgs A R)) =
      m.reply.argResult A R (m.send A R) := by
    apply marked
    funext x
    exact (m.reply.outputsArgRaw x (A.code x) (R.code x) ((m.send A R).code x)).trans
      (m.reply.outputsArg A R (m.send A R) x).symm
  rw [←w]
  intro d b Γ x p
  exact m.outputProgram.argBeta A R b p

theorem closedRec (m : Algebra E r) (A : TypeAt E r.i) (i : Value (m.p.maps A))
    (R : Value ((m.p.outputs A i).arrow m.sig)) :
    (m.valuesAt (m.p.recField (CoreFields m.rules) A i R)).Path
      (m.reply.recResult A i R (m.send (m.p.outputs A i) R)) := by
  rw [←m.outputExact]
  have w : (m.outputProgram.recValue.pull (m.outputProgram.recArgs A i R)) =
      m.reply.recResult A i R (m.send (m.p.outputs A i) R) := by
    apply marked
    funext x
    let h := m.send (m.p.outputs A i) R
    exact (m.reply.outputsRecRaw x (A.code x) (i.code x) (R.code x) (h.code x)).trans
      (m.reply.outputsRec A i R h x).symm
  rw [←w]
  intro d b Γ x p
  exact m.outputProgram.recBeta A i R b p

end Algebra

end

section
/-! Judgmental computation of F at each signature constructor. -/
set_option maxHeartbeats 780000
namespace Algebra

theorem provideEnd (m : Algebra E r) (i : Value m.p.I) (o : Value (m.p.out i)) (z : Value m.p.I)
    (t : Value (m.input (m.p.stop (CoreFields m.rules) i o) z)) :
    (m.provide (m.p.stop (CoreFields m.rules) i o) z t).Path (m.lastValue i o z t) := by
  let S := m.p.stop (CoreFields m.rules) i o
  let Y := m.p.I
  let T := m.reply.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := q.lastValue (i.pull u) (o.pull u) (Y.var.pull T.drop) T.var
  intro d b Γ x p
  exact m.feedClose S (m.valuesAt S) z t f (m.closedEnd i o) b p

theorem provideArg (m : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow m.sig)) (z : Value m.p.I)
    (t : Value (m.input (m.p.arg (CoreFields m.rules) A R) z)) :
    (m.provide (m.p.arg (CoreFields m.rules) A R) z t).Path
      (m.provide (A.call m.sig R (m.left A R z t)) z (m.right A R z t)) := by
  let S := m.p.arg (CoreFields m.rules) A R
  let h := m.send A R
  let Y := m.p.I
  let T := m.reply.stage S
  let u := Y.drop.comp T.drop
  let q := m.reply.over u.asBridge
  let f := q.ordinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  have w : (f.pull (z.insert.snoc T t)) = m.reply.ordinary A R h z t := by
    apply marked
    funext x
    exact (q.inkOrdinaryF (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z.code x),t.code x)).trans
      (m.reply.inkOrdinaryF A R h z t x).symm
  apply Value.Path.trans (y := m.reply.ordinary A R h z t)
  · rw [←w]
    intro d b Γ x p
    exact m.feedClose S (m.valuesAt S) z t f (m.closedArg A R) b p
  · intro d b Γ x p
    exact m.feedStep A R (m.left A R z t) z (m.right A R z t) b p

theorem provideRec (m : Algebra E r) (A : TypeAt E r.i) (i : Value (m.p.maps A))
    (R : Value ((m.p.outputs A i).arrow m.sig)) (z : Value m.p.I)
    (t : Value (m.input (m.p.recField (CoreFields m.rules) A i R) z)) :
    (m.provide (m.p.recField (CoreFields m.rules) A i R) z t).Path
      (m.provide ((m.p.outputs A i).call m.sig R (m.key A i R z t))
        z (m.rest A i R z t)) := by
  let S := m.p.recField (CoreFields m.rules) A i R
  let h := m.send (m.p.outputs A i) R
  let Y := m.p.I
  let T := m.reply.stage S
  let u := Y.drop.comp T.drop
  let q := m.reply.over u.asBridge
  let f := q.recursive (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  have w : (f.pull (z.insert.snoc T t)) = m.reply.recursive A i R h z t := by
    apply marked
    funext x
    exact (q.inkRecF (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z.code x),t.code x)).trans
      (m.reply.inkRecF A i R h z t x).symm
  apply Value.Path.trans (y := m.reply.recursive A i R h z t)
  · rw [←w]
    intro d b Γ x p
    exact m.feedClose S (m.valuesAt S) z t f (m.closedRec A i R) b p
  · intro d b Γ x p
    exact m.feedStep (m.p.outputs A i) R (m.key A i R z t)
      z (m.rest A i R z t) b p

end Algebra

end

end GeneralIIR.Tight.Builder.Indexed

namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
variable [Span r] [Deep r.data]

def evaluated (r : IIR.Levels) (I O T v S z f : Obj X) : Obj X :=
  fun x => (spec r I O x).evaluate (T x) (v x) (S x) (z x) (f x)

namespace Decoder
variable [WithIR] (p : Decoder E r I O T v)
include p

set_option maxHeartbeats 1400000 in
theorem evaluate (s : TermAt E S (sigTy r I O)) (h : TermAt E z I)
    (t : TermAt E f (shapeAt r I O T v S z)) :
    TermAt E (evaluated r I O T v S z f) (ix r I r.j O z) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.provide (Fixed.tm p.sig s) (Fixed.tm (p.payload s h) t))
  · exact Fixed.typed (p.labelled.provide (Fixed.tm p.sig s) (Fixed.tm p.ty h)
      (Fixed.tm (p.payload s h) t))

end Decoder

end Annotated.Layered.Script

section
/-! F before application to the last index and argument. -/
set_option maxHeartbeats 1400000
namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
variable [Span r] [Deep r.data]

def valueAt (r : IIR.Levels) (I O T v S : Obj X) : Obj X :=
  fun x => (spec r I O x).F (T x) (v x) (S x)

theorem Decoder.foldValue [WithIR] (p : Decoder E r I O T v)
    (s : TermAt E S (sigTy r I O)) :
    TermAt E (valueAt r I O T v S) (atRoot r I O (Script.forms r I O T v S)) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.valuesAt (Fixed.tm p.sig s))
  · exact Fixed.typed (p.labelled.valuesAt (Fixed.tm p.sig s))

end Annotated.Layered.Script

end

namespace Annotated.Layered.Alignment.Output
open GeneralIIR.Tight.Builder Write
set_option maxHeartbeats 1400000
variable [room : Panel] [GeneralIIR.Tight.Builder.Fits 0]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Indexed.Rank} [GeneralIIR.Tight.Builder.Fits (r.data+1)]

def ask (q : Indexed.Algebra E r) (x : X) : Params :=
  ⟨r.cfg,q.p.I.code x,q.p.O.code x⟩

theorem shown (q : Indexed.Algebra E r) (S : Value q.sig) (z : Value q.p.I)
    (t : Value (q.input S z)) (x : X) :
    (q.provide S z t).code x =
    (ask q x).evaluate (q.D.x.code x) (q.out.code x) (S.code x) (z.code x) (t.code x) := rfl

variable [Permit r.cfg]
omit [GeneralIIR.Tight.Builder.Fits (r.data + 1)] in
theorem atFamily (a : Indexed.Instance E r) (x : X) :
    a.q.D.x.code x = (ask a.q x).family (a.S.code x) := rfl

omit [GeneralIIR.Tight.Builder.Fits (r.data + 1)] in
theorem atOutput (a : Indexed.Instance E r) (x : X) :
    a.q.out.code x = (ask a.q x).out (a.S.code x) := rfl

theorem right (a : Indexed.Instance E r) (z : Value a.p.I) (t : Value (a.input z)) (x : X) :
    (a.decodeLaw z t).rhs.code x =
      (ask a.q x).evaluate ((ask a.q x).family (a.S.code x))
        ((ask a.q x).out (a.S.code x)) (a.S.code x) (z.code x) (t.code x) := by
  rw [←atFamily,←atOutput]
  exact shown a.q a.S z t x

theorem left (a : Indexed.Instance E r) (z : Value a.p.I) (t : Value (a.input z)) (x : X) :
    (a.decodeLaw z t).lhs.code x =
      (ask a.q x).readValue ((ask a.q x).family (a.S.code x))
        ((ask a.q x).out (a.S.code x)) (z.code x)
        ((ask a.q x).intro (a.S.code x) (z.code x) (t.code x)) := rfl

theorem facade (a : Indexed.Instance E r) (h : Includes H Indexed.Outputs)
    (z : Value a.p.I) (t : Value (a.input z)) {d} (v : H d) :
    GeneralIIR.Tight.Section.EqAt (E.site d v)
      (fun x => (ask a.q x).readValue ((ask a.q x).family (a.S.code x))
        ((ask a.q x).out (a.S.code x)) (z.code x)
        ((ask a.q x).intro (a.S.code x) (z.code x) (t.code x)))
      (fun x => (ask a.q x).evaluate ((ask a.q x).family (a.S.code x))
        ((ask a.q x).out (a.S.code x)) (a.S.code x) (z.code x) (t.code x))
      (a.p.out z).code := by
  rw [←funext (left a z t),←funext (right a z t)]
  exact a.unfoldOutput h z t v

end Annotated.Layered.Alignment.Output

namespace Annotated.Layered.Script
open Write

section
/-! Open nonindexed computations for the output at all three signature constructors. -/
variable [Book] {X : Type} {E : Base X}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
variable [Deep i] [Layered.Fits j] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)]
open GeneralIIR.Tight.Builder
set_option maxHeartbeats 1400000
namespace Decoder
variable [WithIR] (p : Decoder E ⟨.plain,i,j⟩ I O T v)
include p

theorem evalEnd (q : TermAt E z I) (s : TermAt E y I) (o : TermAt E w (ix ⟨.plain,i,j⟩ I j O y))
    (t : TermAt E f (shapeAt ⟨.plain,i,j⟩ I O T v (fun x => (spec ⟨.plain,i,j⟩ I O x).stop (y x) (w x)) z)) :
    EqAt E (evaluated ⟨.plain,i,j⟩ I O T v (fun x => (spec ⟨.plain,i,j⟩ I O x).stop (y x) (w x)) z f)
      (fun x => (spec ⟨.plain,i,j⟩ I O x).endingValue (y x) (w x) (z x) (f x)) (ix ⟨.plain,i,j⟩ I j O z) := by
  let b := p.payload (p.stop s o) q
  exact Fixed.same (p.unmarked.provideEnd (Fixed.tm (p.output s) o) (Fixed.tm b t))

theorem evalArg (q : TermAt E z I) (h : Form E a i)
    (s : TermAt E S (fun x => a x ⟶ sigTy ⟨.plain,i,j⟩ I O x))
    (t : TermAt E f (shapeAt ⟨.plain,i,j⟩ I O T v (fun x => (spec ⟨.plain,i,j⟩ I O x).arg (a x) (S x)) z)) :
    EqAt E (evaluated ⟨.plain,i,j⟩ I O T v (fun x => (spec ⟨.plain,i,j⟩ I O x).arg (a x) (S x)) z f)
      (evaluated ⟨.plain,i,j⟩ I O T v (fun x => val (a x) (sigTy ⟨.plain,i,j⟩ I O x) (S x)
        (firstOf ⟨.plain,i,j⟩ I O T v a S z f x)) z (restOf ⟨.plain,i,j⟩ I O T v a S z f)) (ix ⟨.plain,i,j⟩ I j O z) := by
  let b := p.payload (p.arg h s) q
  let L := Fixed.tm (funSpace h p.sig) s
  exact Fixed.same (p.unmarked.provideArg (Fixed.ty h) L (Fixed.tm b t))

theorem evalRec (q : TermAt E z I) (h : Form E a i)
    (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut ⟨.plain,i,j⟩ I O a u x ⟶ sigTy ⟨.plain,i,j⟩ I O x))
    (t : TermAt E f (shapeAt ⟨.plain,i,j⟩ I O T v
      (fun x => (spec ⟨.plain,i,j⟩ I O x).recField (a x) (u x) (S x)) z)) :
    let k := children ⟨.plain,i,j⟩ I O T v a u S z f
    EqAt E (evaluated ⟨.plain,i,j⟩ I O T v (fun x => (spec ⟨.plain,i,j⟩ I O x).recField (a x) (u x) (S x)) z f)
      (evaluated ⟨.plain,i,j⟩ I O T v (fun x => val (branchOut ⟨.plain,i,j⟩ I O a u x) (sigTy ⟨.plain,i,j⟩ I O x) (S x)
        (decoded ⟨.plain,i,j⟩ I O T v a u k x)) z (remains ⟨.plain,i,j⟩ I O T v a u S z f)) (ix ⟨.plain,i,j⟩ I j O z) := by
  let b := p.payload (p.recField h m s) q
  let L := Fixed.tm (funSpace (p.results h m) p.sig) s
  exact Fixed.same (p.unmarked.provideRec (Fixed.ty h) L (Fixed.tm b t))

end Decoder

end

section
/-! Arbitrary signatures, including variables, satisfy output computation. -/
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
variable [Span r] [Deep r.data]
open GeneralIIR.Tight.Builder
set_option maxHeartbeats 1400000
variable [WithComputation] [Allowed r]

theorem Scheme.outLaw (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (h : TermAt E z I) (t : TermAt E f (incoming r I O S z)) :
    EqAt E (serve r I O (atFamily r I O S) (atOutput r I O S) z (familyNode r I O S z f))
      (evaluated r I O (atFamily r I O S) (atOutput r I O S) S z f) (ix r I r.j O z) := by
  rcases r with ⟨_|k,i,j⟩
  · let a := p.construct s
    let v₀ := Fixed.tm (p.input s h) t
    let b := a.decodeLaw v₀
    exact Fixed.same (t := b.lhs) (u := b.rhs)
      (a.unfoldOutput (fun h => (Fixed.complete h).toOutputs) v₀)
  · let a := p.constructAt s
    let z₀ := Fixed.tm p.ty h
    let v₀ := Fixed.tm (p.input s h) t
    let t₀ := v₀.retype (a.input z₀) (fun _ => rfl)
    let d := p.decoder s
    refine ⟨?_,d.evaluate s h t,?_⟩
    · exact Fixed.typed (a.q.decode z₀ (a.make z₀ t₀))
    · intro Γ x w₀
      exact Alignment.Output.facade a (fun h => (Fixed.allIndexed h).toOutputs) z₀ t₀ rfl w₀

end

end Annotated.Layered.Script

/-! Small closure with a context-dependent large result type. Has records actual judgemental computation, not propositional equality. -/
namespace Annotated.Layered.Hull
open Annotated.Write hiding U
open Annotated.Layered.Script
open _root_.Annotated.Layered.Mahlo (level hold line trivialMap flag flagType key keyType along)
variable [Book] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable [Deep i] [Charged i]
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

def wire (i : Nat) (o : Term) : Params := ⟨level i,unit 0,o⟩
def sig (i : Nat) (O : Obj X) : Obj X := fun z => (wire i (O z)).sig
def box (i : Nat) (O S : Obj X) : Obj X := fun z => (wire i (O z)).family (S z)
def output (i : Nat) (O S : Obj X) : Obj X := fun z => (wire i (O z)).out (S z)
def payload (i : Nat) (O W D S : Obj X) : Obj X :=
  fun z => (wire i (O z)).E (W z) (D z) (S z)
def read (i : Nat) (O W D S : Obj X) : Obj X :=
  fun z => (wire i (O z)).F (W z) (D z) (S z)
def endSig (i : Nat) (O u : Obj X) : Obj X := fun z => (wire i (O z)).stop (star 0) (u z)

abbrev Sig (E : Base X) (i : Nat) (O S : Obj X) := TermAt E S (sig i O)
abbrev Marked (E : Base X) (i : Nat) (O W D : Obj X) :=
  Decoder E (level i) (hold (unit 0)) O W D

omit [Deep i] [Charged i] [WithComputation] in
theorem core (o : Form E O (i+1)) : Scheme E (level i) (hold (unit 0)) O :=
  Scheme.basic i o
omit [Charged i] in
theorem typed (o : Form E O (i+1)) : Form E (sig i O) (i+1) :=
  (core o).sig.level (Nat.max_self _)
theorem marked (o : Form E O (i+1)) (s : Sig E i O S) :
    Marked E i O (box i O S) (output i O S) :=
  (core o).decoder s

def Yields (E : Base X) (i : Nat) (O W D S u : Obj X) : Prop :=
  ∃ x, TermAt E x (payload i O W D S) ∧ EqAt E (call (payload i O W D S) O (read i O W D S) x) u O

def Has (E : Base X) (O W D u : Obj X) : Prop :=
  ∃ t, TermAt E t W ∧ EqAt E (call W O D t) u O

theorem grant (o : Form E O (i+1)) (s : Sig E i O S)
    (q : Yields E i O (box i O S) (output i O S) S u) :
    Has E O (box i O S) (output i O S) u := by
  obtain ⟨_,k,e⟩ := q
  exact ⟨_,(core o).intro s (Script.sole E 0) k,
    ((core o).outLaw s (Script.sole E 0) k).thenEq e⟩

omit [Charged i] in
theorem stop (o : Form E O (i+1)) (h : TermAt E u O) : Sig E i O (endSig i O u) :=
  (core o).stop (Script.sole E 0) h

section
variable (p : Marked E i O W D)
include p

omit [Charged i] in
theorem shape (s : Sig E i O S) : Form E (payload i O W D S) i :=
  p.payload s (Script.sole E 0)
omit [Charged i] in
theorem value (s : Sig E i O S) :
    TermAt E (read i O W D S) (line (payload i O W D S) O) :=
  p.foldValue s
omit [Charged i] [WithComputation] in
theorem point (t₀ : TermAt E t W) : TermAt E (call W O D t) O :=
  use (p.fiber (Script.sole E 0)) (show Form E O (i+1) from p.outputs)
    (p.inspect (Script.sole E 0)) t₀

omit [Charged i] in
theorem leaf (h : TermAt E u O) : Yields E i O W D (endSig i O u) u := by
  let j := Script.sole E 0
  let k := (Script.sole E i).conv (p.endEq j h j).rev
  exact ⟨_,k,p.evalEnd j j h k⟩

omit [Charged i] in
theorem recast (s : Sig E i O S) (r : Sig E i O R) (e : EqAt E S R (sig i O))
    (q : Yields E i O W D R u) : Yields E i O W D S u := by
  obtain ⟨_,k,z⟩ := q
  have o : Form E O (i+1) := p.outputs
  let h := typed o
  let d := p.pull h.drop
  have a : Sig h.bind i (O ∘ Prod.fst) Prod.snd := h.var
  let b := shape d a
  let c := sameFill h b s r e
  let l := sameBody h (funSpace b (o.wk h.drop)) (value d a) s r e
  let t := k.conv c.rev
  exact ⟨_,t,(arrowAlong c o.same l t.same).thenEq z⟩
end

end Annotated.Layered.Hull
