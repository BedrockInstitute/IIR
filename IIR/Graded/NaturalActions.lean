module

public import IIR.Graded.InductiveSteps

@[expose] public section

set_option autoImplicit false

/-! A marked nondependent product and its congruence in the second argument. -/
namespace GeneralIIR.Tight.Builder
open GeneralIIR.Section
variable [room : Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {k : Nat} [Fits k]

def Words.tuple (k : Nat) [Fits k] (A B x y : Word) : Word :=
  let T := TypeAt.U (root Pairs) k
  let U := TypeAt.U T.bind k
  let a := T.var.el.pull U.drop
  let b := U.var.el
  let c := b.pull a.drop
  let v := a.drop.comp c.drop
  (Indexed.together (a.pull v) (b.pull v) id (a.var.pull c.drop) c.var).code
    (((((),A),B),x),y)

namespace Indexed

theorem pairLabel (A B : TypeAt E k) (h : Includes H Pairs)
    (x : Value A) (y : Value B) (u : X) :
    (together A B h x y).code u = Words.tuple k (A.code u) (B.code u) (x.code u) (y.code u) :=
  rfl

theorem pairNext (A B : TypeAt E k) (h : Includes H Pairs)
    (x : Value A) (y z : Value B) (w : y.Path z) :
    (together A B h x y).Path (together A B h x z) := by
  let D := A.table (B.pull A.drop)
  have e : B.Path (D.atPoint x) := TypeAt.Path.swap (A.fibreBeta (B.pull A.drop) x)
  let s : Includes H Sums := fun p => (h p).toSums
  let p := (pairTy k k).symbol E (.pair k k) s (fun u => (h u).pair k k)
  let q := D.apply ((skeleton E k k).pairType s) p
  let u := A.cut (D.total.arrow ((D.sigma s).pull A.drop)) q x
  intro d b Γ a v
  exact (D.atPoint x).arrowApply (D.sigma s) (f := u) (g := u) (u := y.cast e)
    (v := z.cast e) (Value.Path.refl _) (Value.Path.cast w e) b v

end Indexed

end GeneralIIR.Tight.Builder

namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]

section
open GeneralIIR.Section Words

section
/-! Marked forms of the two continuation calls in the map. -/
namespace DecoderData

def mapped (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g A f : Word) : Word :=
  let type := fun y => atArg p.X (U l) P (p.spot A f y)
  lam A type fun y => ap p.X (fun t => atArg p.X (U l) P t) g (p.spot A f y)

def advance (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P B R h a t : Word) : Word :=
  let S := atArg B p.sig R a
  let f := ap B (fun b => p.place l P (atArg B p.sig R b)) h a
  p.serve l P S f t

def forward (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P A R h t : Word) : Word :=
  p.advance l P A R h (p.fst A R t) (p.snd A R t)

def carry (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P A R h t : Word) : Word :=
  p.advance l P (p.types A) R h (p.values A (p.letter A R t)) (p.rest A R t)

def later (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P A R t : Word) : Word :=
  let a := p.letter A R t
  let S := atArg (p.types A) p.sig R (p.values A a)
  p.hyp l P S (p.rest A R t)

def attach (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g A R t w : Word) : Word :=
  let a := p.letter A R t
  tuple (r.ih l) (p.branch l P A a) (p.later l P A R t) (p.mapped l P g A a) w

def withBranches (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g A R h t : Word) : Word :=
  p.attach l P g A R t (p.carry l P A R h t)

end DecoderData

namespace Action
variable {l k : Nat} [Fits l] [Fits (l+1)]

theorem showMapped (m : Action E r l) (A : TypeAt E r.i)
    (f : Value (m.q.field A)) (x : X) :
    (m.m.mapped m.g A f).code x =
      (m.q.ink x).mapped l (m.m.f.code x) (m.g.code x) (A.code x) (f.code x) := rfl

theorem showNext (m : Action E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (a : Value A)
    (t : Value (m.q.input (A.call m.q.sig R a))) (x : X) :
    (m.next A R h a t).code x = (m.q.ink x).advance l (m.m.f.code x)
      (A.code x) (R.code x) (h.code x) (a.code x) (t.code x) := rfl

theorem showOrdinary (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R))) (x : X) :
    (m.ordinary A R h t).code x =
    (m.q.ink x).forward l (m.m.f.code x) (A.code x) (R.code x) (h.code x) (t.code x) := by
  refine (m.showNext A R h (m.q.left A R t) (m.q.right A R t) x).trans ?_
  rw [m.q.inkLeft A R t x,m.q.inkRight A R t x]
  rfl

theorem showLater (m : Action E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) (x : X) :
    (m.m.restTy A R t).code x =
    (m.q.ink x).later l (m.m.f.code x) (A.code x) (R.code x) (t.code x) := by
  let a := m.q.letter A R t

  change (m.q.ink x).hyp l (m.m.f.code x)
    (atArg ((m.q.p.outputs A).code x) (m.q.ink x).sig (R.code x)
      ((m.q.values A a).code x)) ((m.q.rest A R t).code x) = _
  rw [m.q.inkValues A a x,m.q.inkRest A R t x]
  dsimp only [a]
  rw [m.q.inkLetter A R t x]
  rfl

theorem showMerge (m : Action E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R)))
    (v : Value (m.m.restTy A R t)) (x : X) :
    (m.merge A R t v).code x =
    (m.q.ink x).attach l (m.m.f.code x) (m.g.code x) (A.code x) (R.code x)
      (t.code x) (v.code x) := by
  let a := m.q.letter A R t
  refine (Indexed.pairLabel (m.m.branchIH A a) (m.m.restTy A R t)
    m.q.pairing (m.m.mapped m.g A a) v x).trans ?_
  rw [m.m.inkBranch A a x,m.showLater A R t x,m.showMapped A a x]
  dsimp only [a]
  rw [m.q.inkLetter A R t x]
  rfl

theorem showRecursive (m : Action E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A) R))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) (x : X) :
    (m.recursive A R h t).code x =
    (m.q.ink x).withBranches l (m.m.f.code x) (m.g.code x) (A.code x) (R.code x)
      (h.code x) (t.code x) := by
  let a := m.q.letter A R t
  let w := m.next (m.q.p.outputs A) R h (m.q.values A a) (m.q.rest A R t)
  refine (m.showMerge A R t w x).trans ?_
  dsimp only [w]
  rw [m.showNext (m.q.p.outputs A) R h (m.q.values A a) (m.q.rest A R t) x,
    m.q.inkValues A a x,m.q.inkRest A R t x]
  dsimp only [a]
  rw [m.q.inkLetter A R t x]
  rfl

end Action

end

section
/-! Dependent abstraction in the open map methods. -/
namespace DecoderData
def entry (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) (t : Word → Word) : Word :=
  lam (p.input S) (p.hyp l P S) t
end DecoderData

namespace Action
variable {l : Nat} [Fits l] [Fits (l+1)]
theorem argWords (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (x : X) :
    let p := m.q.ink x
    (m.argResult A R h).code x = p.entry l (m.m.f.code x) (p.argLabel (A.code x) (R.code x))
      (p.forward l (m.m.f.code x) (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let D := q.ordinary (A.pull u) (R.pull u) (h.pull u) T.var
  let F := fun t => D.code (x,t)
  have e : F = (m.q.ink x).forward l (m.m.f.code x) (A.code x) (R.code x) (h.code x) :=
    funext fun t => q.showOrdinary (A.pull u) (R.pull u) (h.pull u) T.var (x,t)
  dsimp only
  rw [←e]
  rfl

theorem recWords (m : Action E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A) R)) (x : X) :
    let p := m.q.ink x
    (m.recResult A R h).code x = p.entry l (m.m.f.code x) (p.recLabel (A.code x) (R.code x))
      (p.withBranches l (m.m.f.code x) (m.g.code x) (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A R
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let D := q.recursive (A.pull u) (R.pull u) (h.pull u) T.var
  let F := fun t => D.code (x,t)
  have e : F = (m.q.ink x).withBranches l (m.m.f.code x) (m.g.code x) (A.code x) (R.code x) (h.code x) :=
    funext fun t => q.showRecursive (A.pull u) (R.pull u) (h.pull u) T.var (x,t)
  dsimp only
  rw [←e]
  rfl

end Action

end

end

section
/-! The map template is natural in all free words. -/
open GeneralIIR.Section
variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Action

theorem argBodyWords (m : Action E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.argBody.code (((x,A),R),h) = p.entry l (m.m.f.code x) (p.argLabel A R)
      (p.forward l (m.m.f.code x) A R h) := by
  let U := m.target.domains
  let D := m.target.choices
  let B := m.target.ordinary.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).argWords ((U.var.el.pull D.drop).pull B.drop)
    (D.var.pull B.drop) B.var (((x,A),R),h)

theorem recBodyWords (m : Action E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.recBody.code (((x,A),R),h) = p.entry l (m.m.f.code x) (p.recLabel A R)
      (p.withBranches l (m.m.f.code x) (m.g.code x) A R h) := by
  let U := m.target.domains
  let D := m.target.responses
  let B := m.target.recursive.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).recWords ((U.var.el.pull D.drop).pull B.drop)
    (D.var.pull B.drop) B.var (((x,A),R),h)

theorem argMove (m : Action F r l) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).argBody.code (((x,A),R),h) = m.argBody.code (((u.fn x,A),R),h) := by
  rw [argBodyWords,argBodyWords]
  rfl

theorem recMove (m : Action F r l) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).recBody.code (((x,A),R),h) = m.recBody.code (((u.fn x,A),R),h) := by
  rw [recBodyWords,recBodyWords]
  rfl

theorem moveMap (m : Action F r l) (u : Bridge E F) (x : X) :
    (m.over u).program.methods.fold.code x = m.program.methods.fold.code (u.fn x) :=
  Program.same _ x _ (u.fn x) rfl rfl (fun _ => rfl) (m.argMove u x) (m.recMove u x)

theorem readMap (m : Action E r l) : m.program.methods.fold.code = m.fold.code := by
  funext x
  have e := (sample r l).moveMap m.frame x
  rw [rebound] at e
  exact e

theorem mapExact (m : Action E r l) (S : Value m.q.sig) :
    m.program.eval S = m.applyTo S :=
  marked (congrArg (fun f => act m.q.sig.code m.target.motive.endpoint.code f S.code) m.readMap)

end Action

end

section
/-! Reducing each branch on the instantiation of the generic fold. -/
variable {l k : Nat} [Fits l] [Fits (l+1)]
namespace Action
set_option maxHeartbeats 500000

def branch (m : Action E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig)) :=
  m.program.methods.descend A R

theorem feedPath (m : Action E r l) (S : Value m.q.sig)
    (v w : Value (m.target.expect S)) (t : Value (m.q.input S))
    (e : v.Path w) : (m.feed S v t).Path (m.feed S w t) := by
  intro d b Γ x p
  exact Value.Path.atArg (a := m.q.input S) (b := m.after S)
    (f := m.specialize S v) (g := m.specialize S w) e t b p

theorem feedClose (m : Action E r l) (S : Value m.q.sig)
    (v : Value (m.target.expect S)) (t : Value (m.q.input S))
    (f : Value (m.after S))
    (e : v.Path (m.close S f)) :
    (m.feed S v t).Path (f.pull t.insert) := by
  intro d a Γ x w
  exact (m.q.input S).atLambda (b := m.after S) (v := m.specialize S v) f t e a w

theorem feedStep (m : Action E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (a : Value A) (t : Value (m.q.input (A.call m.q.sig R a))) :
    (m.next A R (m.branch A R) a t).Path (m.get (A.call m.q.sig R a) t) := by
  have v : (m.target.assume A R (m.branch A R) a).Path (m.applyTo (A.call m.q.sig R a)) := by
    rw [←m.mapExact]
    exact m.program.descendBeta A R a
  intro d h Γ b p
  exact m.feedPath _ _ _ t v h p

theorem closedEnd (m : Action E r l) (o : Value m.q.p.O) :
    (m.applyTo (m.q.p.stop (CoreFields m.q.rules) o)).Path (m.endResult o) := by
  rw [←m.mapExact]
  intro d b Γ x w
  exact m.program.endBeta o b w

theorem closedArg (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig)) :
    (m.applyTo (m.q.p.arg (CoreFields m.q.rules) A R)).Path
      (m.argResult A R (m.branch A R)) := by
  rw [←m.mapExact]
  have w : (m.program.argValue.pull (m.program.argArgs A R)) =
      m.argResult A R (m.branch A R) := by
    apply marked
    funext x
    exact (m.argBodyWords x (A.code x) (R.code x) ((m.branch A R).code x)).trans
      (m.argWords A R (m.branch A R) x).symm
  rw [←w]
  intro d b Γ x p
  exact m.program.argBeta A R b p

theorem closedRec (m : Action E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig)) :
    (m.applyTo (m.q.p.recField (CoreFields m.q.rules) A R)).Path
      (m.recResult A R (m.branch (m.q.p.outputs A) R)) := by
  rw [←m.mapExact]
  have w : (m.program.recValue.pull (m.program.recRecs A R)) =
      m.recResult A R (m.branch (m.q.p.outputs A) R) := by
    apply marked
    funext x
    let h := m.branch (m.q.p.outputs A) R
    exact (m.recBodyWords x (A.code x) (R.code x) (h.code x)).trans
      (m.recWords A R h x).symm
  rw [←w]
  intro d b Γ x p
  exact m.program.recBeta A R b p

end Action

end

section
/-! Open computation of mapping at all three signature constructors. -/
set_option maxHeartbeats 600000
variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Action

theorem mapEnd (m : Action E r l) (o : Value m.q.p.O)
    (t : Value (m.q.input (m.q.p.stop (CoreFields m.q.rules) o))) :
    (m.get (m.q.p.stop (CoreFields m.q.rules) o) t).Path (m.last o t) := by
  let S := m.q.p.stop (CoreFields m.q.rules) o
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let f := q.last (o.pull u) T.var
  intro d b Γ x p
  exact m.feedClose S (m.applyTo S) t f (m.closedEnd o) b p

def passArg (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R))) :=
  let f := m.get (A.call m.q.sig R (m.q.left A R t)) (m.q.right A R t)
  f.cast (TypeAt.Path.swap (m.m.atArgEq A R t))

theorem mapArg (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R))) :
    (m.get (m.q.p.arg (CoreFields m.q.rules) A R) t).Path
      (m.passArg A R t) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let h := m.branch A R
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let f := q.ordinary (A.pull u) (R.pull u) (h.pull u) T.var
  have w : (f.pull t.insert) = m.ordinary A R h t := by
    apply marked
    funext x
    exact (q.showOrdinary (A.pull u) (R.pull u) (h.pull u) T.var (x,t.code x)).trans
      (m.showOrdinary A R h t x).symm
  apply Value.Path.trans (y := m.ordinary A R h t)
  · rw [←w]
    intro d b Γ x p
    exact m.feedClose S (m.applyTo S) t f (m.closedArg A R) b p
  · exact Value.Path.cast (m.feedStep A R (m.q.left A R t) (m.q.right A R t))
      (TypeAt.Path.swap (m.m.atArgEq A R t))

def passRec (m : Action E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :=
  m.merge A R t (m.get ((m.q.p.outputs A).call m.q.sig R (m.q.key A R t))
    (m.q.rest A R t))

theorem mapRec (m : Action E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) :
    (m.get (m.q.p.recField (CoreFields m.q.rules) A R) t).Path
      (m.passRec A R t) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A R
  let h := m.branch (m.q.p.outputs A) R
  let T := m.q.input S
  let u := T.drop
  let q := m.up T
  let f := q.recursive (A.pull u) (R.pull u) (h.pull u) T.var
  have w : (f.pull t.insert) = m.recursive A R h t := by
    apply marked
    funext x
    exact (q.showRecursive (A.pull u) (R.pull u) (h.pull u) T.var (x,t.code x)).trans
      (m.showRecursive A R h t x).symm
  apply Value.Path.trans (y := m.recursive A R h t)
  · rw [←w]
    intro d b Γ x p
    exact m.feedClose S (m.applyTo S) t f (m.closedRec A R) b p
  · let a := m.q.letter A R t
    let F := m.m.mapped m.g A a
    intro d h₀ Γ x p
    exact Value.Path.cast (Indexed.pairNext (m.m.branchIH A a) (m.m.restTy A R t)
      m.q.pairing F _ _ (m.feedStep (m.q.p.outputs A) R (m.q.key A R t)
        (m.q.rest A R t))) (TypeAt.Path.swap (m.m.atRecEq A R t)) h₀ p

end Action

end

end GeneralIIR.Tight.Builder.Plain

namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]
open GeneralIIR.Section Words

section
/-! Marked forms of the two continuation calls in the map. -/
namespace DecoderData

def mapped (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g A i f : Word) : Word :=
  let type := fun y => p.atPred l P (atArg A p.I i y) (p.spot A i f y)
  let row := fun y => pi (p.items y) (p.atPred l P y)
  lam A type fun y =>
    let z := atArg A p.I i y
    ap (p.items z) (p.atPred l P z) (ap p.I row g z) (p.spot A i f y)

def advance (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P B R h a z t : Word) : Word :=
  let S := atArg B p.sig R a
  let f := ap B (fun b => p.place l P (atArg B p.sig R b)) h a
  p.serve l P S f z t

def forward (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P A R h z t : Word) : Word :=
  p.advance l P A R h (p.fst A R z t) z (p.snd A R z t)

def carry (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P A i R h z t : Word) : Word :=
  p.advance l P (p.types A i) R h (p.values A i (p.letter A i R z t)) z (p.rest A i R z t)

def later (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P A i R z t : Word) : Word :=
  let a := p.letter A i R z t
  let S := atArg (p.types A i) p.sig R (p.values A i a)
  p.hyp l P S z (p.rest A i R z t)

def attach (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g A i R z t w : Word) : Word :=
  let a := p.letter A i R z t
  tuple (r.ih l) (p.branch l P A i a) (p.later l P A i R z t) (p.mapped l P g A i a) w

def withBranches (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P g A i R h z t : Word) : Word :=
  p.attach l P g A i R z t (p.carry l P A i R h z t)

end DecoderData

namespace Action
variable {l k : Nat} [Fits l] [Fits (l+1)]

theorem showMapped (m : Action E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (f : Value (m.q.field A i)) (x : X) :
    (m.m.mapped m.g A i f).code x =
      (m.q.ink x).mapped l (m.m.f.code x) (m.g.code x) (A.code x) (i.code x) (f.code x) := rfl

theorem showNext (m : Action E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (a : Value A) (z : Value m.q.p.I)
    (t : Value (m.q.input (A.call m.q.sig R a) z)) (x : X) :
    (m.next A R h a z t).code x = (m.q.ink x).advance l (m.m.f.code x)
      (A.code x) (R.code x) (h.code x) (a.code x) (z.code x) (t.code x) := rfl

theorem showOrdinary (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) z)) (x : X) :
    (m.ordinary A R h z t).code x =
    (m.q.ink x).forward l (m.m.f.code x) (A.code x) (R.code x) (h.code x) (z.code x) (t.code x) := by
  refine (m.showNext A R h (m.q.left A R z t) z (m.q.right A R z t) x).trans ?_
  rw [m.q.inkLeft A R z t x,m.q.inkRight A R z t x]
  rfl

theorem showLater (m : Action E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) (x : X) :
    (m.m.restTy A i R z t).code x =
    (m.q.ink x).later l (m.m.f.code x) (A.code x) (i.code x) (R.code x) (z.code x) (t.code x) := by
  let a := m.q.letter A i R z t

  change (m.q.ink x).hyp l (m.m.f.code x)
    (Words.atArg ((m.q.p.outputs A i).code x) (m.q.ink x).sig (R.code x)
      ((m.q.values A i a).code x)) (z.code x) ((m.q.rest A i R z t).code x) = _
  rw [m.q.inkValues A i a x,m.q.inkRest A i R z t x]
  dsimp only [a]
  rw [m.q.inkLetter A i R z t x]
  rfl

theorem showMerge (m : Action E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z))
    (v : Value (m.m.restTy A i R z t)) (x : X) :
    (m.merge A i R z t v).code x =
    (m.q.ink x).attach l (m.m.f.code x) (m.g.code x) (A.code x) (i.code x) (R.code x)
      (z.code x) (t.code x) (v.code x) := by
  let a := m.q.letter A i R z t
  refine (Indexed.pairLabel (m.m.branchIH A i a) (m.m.restTy A i R z t)
    m.q.pairing (m.m.mapped m.g A i a) v x).trans ?_
  rw [m.m.inkBranch A i a x,m.showLater A i R z t x,m.showMapped A i a x]
  dsimp only [a]
  rw [m.q.inkLetter A i R z t x]
  rfl

theorem showRecursive (m : Action E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A i) R)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) (x : X) :
    (m.recursive A i R h z t).code x =
    (m.q.ink x).withBranches l (m.m.f.code x) (m.g.code x) (A.code x) (i.code x) (R.code x)
      (h.code x) (z.code x) (t.code x) := by
  let a := m.q.letter A i R z t
  let w := m.next (m.q.p.outputs A i) R h (m.q.values A i a) z (m.q.rest A i R z t)
  refine (m.showMerge A i R z t w x).trans ?_
  dsimp only [w]
  rw [m.showNext (m.q.p.outputs A i) R h (m.q.values A i a) z (m.q.rest A i R z t) x,
    m.q.inkValues A i a x,m.q.inkRest A i R z t x]
  dsimp only [a]
  rw [m.q.inkLetter A i R z t x]
  rfl

end Action

end

section
/-! Dependent abstraction in the open map methods. -/
namespace DecoderData
def entry (p : DecoderData r) (l : Nat) [Fits l] [Fits (l+1)] (P S : Word) (t : Word → Word → Word) : Word :=
  lam p.I (p.method l P S) fun z => lam (p.input S z) (p.hyp l P S z) (t z)
end DecoderData

namespace Action
set_option maxHeartbeats 800000
variable {l : Nat} [Fits l] [Fits (l+1)]
theorem column (m : Action E r l) (S : Value m.q.sig)
    (f : Value ((m.up m.q.p.I).after (S.pull m.q.p.I.drop) m.q.p.I.var)) (x : X)
    (v : Word → Word → Word) (p : ∀ z t, f.code ((x,z),t) = v z t) :
    (m.close S f).code x = (m.q.ink x).entry l (m.m.f.code x) (S.code x) v := by
  have eq : (fun z t => f.code ((x,z),t)) = v := funext fun z => funext (p z)
  rw [←eq]
  rfl

theorem argWords (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (x : X) :
    let p := m.q.ink x
    (m.argResult A R h).code x = p.entry l (m.m.f.code x) (p.argLabel (A.code x) (R.code x))
      (p.forward l (m.m.f.code x) (A.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := q.ordinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  dsimp only
  rw [←Pred.argLabel m.q A R x]
  exact m.column S f x _ fun z t =>
    q.showOrdinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z),t)

theorem recWords (m : Action E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A i) R)) (x : X) :
    let p := m.q.ink x
    (m.recResult A i R h).code x = p.entry l (m.m.f.code x) (p.recLabel (A.code x) (i.code x) (R.code x))
      (p.withBranches l (m.m.f.code x) (m.g.code x) (A.code x) (i.code x) (R.code x) (h.code x)) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A i R
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := q.recursive (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  dsimp only
  rw [←Pred.recLabel m.q A i R x]
  exact m.column S f x _ fun z t =>
    q.showRecursive (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z),t)

end Action

end

section
/-! The map template is natural in all free words. -/
variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Action

theorem argBodyWords (m : Action E r l) (x : X) (A R h : Word) :
    let p := m.q.ink x
    m.argBody.code (((x,A),R),h) = p.entry l (m.m.f.code x) (p.argLabel A R)
      (p.forward l (m.m.f.code x) A R h) := by
  let w := m.target
  let U := w.domains
  let D := w.choices
  let B := w.ordinary.premise
  let v := ((U.drop.comp D.drop).comp B.drop).asBridge
  exact (m.over v).argWords ((U.var.el.pull D.drop).pull B.drop) (D.var.pull B.drop)
    B.var (((x,A),R),h)

theorem recBodyWords (m : Action E r l) (x : X) (A i R h : Word) :
    let p := m.q.ink x
    m.recBody.code ((((x,A),i),R),h) = p.entry l (m.m.f.code x) (p.recLabel A i R)
      (p.withBranches l (m.m.f.code x) (m.g.code x) A i R h) := by
  let w := m.target
  let U := w.domains
  let G := w.routes
  let D := w.responses
  let B := w.recursive.premise
  let v := (((U.drop.comp G.drop).comp D.drop).comp B.drop).asBridge
  exact (m.over v).recWords (((U.var.el.pull G.drop).pull D.drop).pull B.drop)
    ((G.var.pull D.drop).pull B.drop) (D.var.pull B.drop) B.var ((((x,A),i),R),h)

theorem endRaw (m : Action F r l) (u : Bridge E F) (x : X) (z o : Word) :
    (m.over u).endBody.code ((x,z),o) = m.endBody.code ((u.fn x,z),o) := rfl

theorem argRaw (m : Action F r l) (u : Bridge E F) (x : X) (A R h : Word) :
    (m.over u).argBody.code (((x,A),R),h) = m.argBody.code (((u.fn x,A),R),h) := by
  rw [argBodyWords,argBodyWords]
  rfl

theorem recRaw (m : Action F r l) (u : Bridge E F) (x : X) (A I R h : Word) :
    (m.over u).recBody.code ((((x,A),I),R),h) = m.recBody.code ((((u.fn x,A),I),R),h) := by
  rw [recBodyWords,recBodyWords]
  rfl

theorem moveMap (m : Action F r l) (u : Bridge E F) (x : X) :
    (m.over u).program.methods.fold.code x = m.program.methods.fold.code (u.fn x) :=
  Program.same _ x _ (u.fn x) rfl rfl rfl (m.endRaw u x) (m.argRaw u x) (m.recRaw u x)

theorem readMap (m : Action E r l) : m.program.methods.fold.code = m.fold.code := by
  funext x
  have e := (sample r l).moveMap m.frame x
  rw [rebound] at e
  exact e

theorem mapExact (m : Action E r l) (S : Value m.q.sig) :
    m.program.eval S = m.applyTo S :=
  marked (congrArg (fun f => act m.q.sig.code m.target.motive.endpoint.code f S.code) m.readMap)

end Action

end

end GeneralIIR.Tight.Builder.Indexed
