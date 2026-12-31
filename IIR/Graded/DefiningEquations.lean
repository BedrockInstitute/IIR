module

public import IIR.Graded.NaturalActions

@[expose] public section

set_option autoImplicit false

namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]

section
/-! Reducing each branch on the instantiation of the generic fold. -/
variable {l k : Nat} [Fits l] [Fits (l+1)]
namespace Action
set_option maxHeartbeats 500000

def branch (m : Action E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig)) :=
  m.program.methods.descend A R

theorem feedPath (m : Action E r l) (S : Value m.q.sig)
    (v w : Value (m.target.expect S)) (z : Value m.q.p.I) (t : Value (m.q.input S z))
    (e : v.Path w) : (m.feed S v z t).Path (m.feed S w z t) := by
  intro d b Γ x p
  have h : (m.head S v z).Path (m.head S w z) :=
    Value.Path.atArg (a := m.q.p.I) (b := m.rows S)
      (f := m.specialize S v) (g := m.specialize S w) e z
  exact Value.Path.atArg (a := m.q.input S z) (b := m.after S z)
    (f := m.head S v z) (g := m.head S w z) h t b p

theorem feedClose (m : Action E r l) (S : Value m.q.sig)
    (v : Value (m.target.expect S)) (z : Value m.q.p.I) (t : Value (m.q.input S z))
    (f : Value ((m.up m.q.p.I).after (S.pull m.q.p.I.drop) m.q.p.I.var))
    (e : v.Path (m.close S f)) :
    (m.feed S v z t).Path (f.pull (z.insert.snoc (m.stage S) t)) := by
  apply Value.Path.trans (m.feedPath S v (m.close S f) z t e)
  have first := @TypeAt.beta room H X E _ _ m.q.p.I _ ((m.stage S).lam f) z
  intro d a Γ x w
  exact z.insert.asBridge.reduce (m.stage S) f t first a w

theorem feedStep (m : Action E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (a : Value A) (z : Value m.q.p.I) (t : Value (m.q.input (A.call m.q.sig R a) z)) :
    (m.next A R (m.branch A R) a z t).Path (m.get (A.call m.q.sig R a) z t) := by
  have v : (m.target.assume A R (m.branch A R) a).Path (m.applyTo (A.call m.q.sig R a)) := by
    rw [←m.mapExact]
    exact m.program.descendBeta A R a
  intro d h Γ b p
  exact m.feedPath _ _ _ z t v h p

theorem closedEnd (m : Action E r l) (i : Value m.q.p.I) (o : Value (m.q.p.out i)) :
    (m.applyTo (m.q.p.stop (CoreFields m.q.rules) i o)).Path (m.endResult i o) := by
  rw [←m.mapExact]
  intro d b Γ x w
  exact m.program.endBeta i o b w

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

theorem closedRec (m : Action E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) :
    (m.applyTo (m.q.p.recField (CoreFields m.q.rules) A i R)).Path
      (m.recResult A i R (m.branch (m.q.p.outputs A i) R)) := by
  rw [←m.mapExact]
  have w : (m.program.recValue.pull (m.program.recArgs A i R)) =
      m.recResult A i R (m.branch (m.q.p.outputs A i) R) := by
    apply marked
    funext x
    let h := m.branch (m.q.p.outputs A i) R
    exact (m.recBodyWords x (A.code x) (i.code x) (R.code x) (h.code x)).trans
      (m.recWords A i R h x).symm
  rw [←w]
  intro d b Γ x p
  exact m.program.recBeta A i R b p

end Action

end

section
/-! Open computation of mapping at all three signature constructors. -/
set_option maxHeartbeats 600000
variable {l : Nat} [Fits l] [Fits (l+1)]
namespace Action

theorem mapEnd (m : Action E r l) (i : Value m.q.p.I) (o : Value (m.q.p.out i)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.stop (CoreFields m.q.rules) i o) z)) :
    (m.get (m.q.p.stop (CoreFields m.q.rules) i o) z t).Path (m.last i o z t) := by
  let S := m.q.p.stop (CoreFields m.q.rules) i o
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := q.last (i.pull u) (o.pull u) (Y.var.pull T.drop) T.var
  intro d b Γ x p
  exact m.feedClose S (m.applyTo S) z t f (m.closedEnd i o) b p

def passArg (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) z)) :=
  let f := m.get (A.call m.q.sig R (m.q.left A R z t)) z (m.q.right A R z t)
  f.cast (TypeAt.Path.swap (m.m.atArgEq A R z t))

theorem mapArg (m : Action E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R) z)) :
    (m.get (m.q.p.arg (CoreFields m.q.rules) A R) z t).Path
      (m.passArg A R z t) := by
  let S := m.q.p.arg (CoreFields m.q.rules) A R
  let h := m.branch A R
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := q.ordinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  have w : (f.pull (z.insert.snoc T t)) = m.ordinary A R h z t := by
    apply marked
    funext x
    exact (q.showOrdinary (A.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z.code x),t.code x)).trans
      (m.showOrdinary A R h z t x).symm
  apply Value.Path.trans (y := m.ordinary A R h z t)
  · rw [←w]
    intro d b Γ x p
    exact m.feedClose S (m.applyTo S) z t f (m.closedArg A R) b p
  · exact Value.Path.cast (m.feedStep A R (m.q.left A R z t) z (m.q.right A R z t))
      (TypeAt.Path.swap (m.m.atArgEq A R z t))

def passRec (m : Action E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) :=
  m.merge A i R z t (m.get ((m.q.p.outputs A i).call m.q.sig R (m.q.key A i R z t))
    z (m.q.rest A i R z t))

theorem mapRec (m : Action E r l) (A : TypeAt E r.i) (i : Value (m.q.p.maps A))
    (R : Value ((m.q.p.outputs A i).arrow m.q.sig)) (z : Value m.q.p.I)
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A i R) z)) :
    (m.get (m.q.p.recField (CoreFields m.q.rules) A i R) z t).Path
      (m.passRec A i R z t) := by
  let S := m.q.p.recField (CoreFields m.q.rules) A i R
  let h := m.branch (m.q.p.outputs A i) R
  let Y := m.q.p.I
  let T := m.stage S
  let u := Y.drop.comp T.drop
  let q := m.over u.asBridge
  let f := q.recursive (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var
  have w : (f.pull (z.insert.snoc T t)) = m.recursive A i R h z t := by
    apply marked
    funext x
    exact (q.showRecursive (A.pull u) (i.pull u) (R.pull u) (h.pull u) (Y.var.pull T.drop) T.var ((x,z.code x),t.code x)).trans
      (m.showRecursive A i R h z t x).symm
  apply Value.Path.trans (y := m.recursive A i R h z t)
  · rw [←w]
    intro d b Γ x p
    exact m.feedClose S (m.applyTo S) z t f (m.closedRec A i R) b p
  · let a := m.q.letter A i R z t
    let F := m.m.mapped m.g A i a
    intro d h₀ Γ x p
    exact Value.Path.cast (Indexed.pairNext (m.m.branchIH A i a) (m.m.restTy A i R z t)
      m.q.pairing F _ _ (m.feedStep (m.q.p.outputs A i) R (m.q.key A i R z t)
        z (m.q.rest A i R z t))) (TypeAt.Path.swap (m.m.atRecEq A i R z t)) h₀ p

end Action

end

end GeneralIIR.Tight.Builder.Indexed

section
set_option maxHeartbeats 2200000

/-! Explicit spelling of an application of the section-map in a script. -/
namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Tight.Builder

theorem changedRight {B D : Obj X} (e : EqAt E a B T) (w : B = D) :
    EqAt E a D T := w ▸ e

theorem togetherWord [Fits l] (A B : TypeAt (Fixed.site E) l) (h : Includes Fixed.atTable Pairs)
    (x : Value A) (y : Value B) :
    (Indexed.together A B h x y).code =
    fun s => (times l l (A.code s) (B.code s)).pair (x.code s) (y.code s) :=
  funext fun u => Indexed.pairLabel A B h x y u

variable [WithIR]
namespace Motive

theorem plainGet [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] [Deep l] (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.plain,i,j⟩ l I O T P))
    (R : Value p.unmarked.q.sig) (y₀ : Obj X)
    (t : Value (p.unmarked.q.input R)) :
    ((p.basicAction c).get R t).code =
      history ⟨.plain,i,j⟩ l I O T v P g R.code y₀ t.code :=
  funext fun x => (p.basicAction c).outputWords R t x

theorem plainMapped [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] [Deep l] (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.plain,i,j⟩ l I O T P))
    (A : TypeAt (Fixed.site E) i) (b : Obj X)
    (f₀ : Value (p.unmarked.q.field A)) :
    (p.unmarked.mapped (p.basicAction c).g A f₀).code =
      mapped ⟨.plain,i,j⟩ l I O T P g A.code b f₀.code := rfl

theorem labelGet [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] [Deep l] (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.indexed k,i,j⟩ l I O T P))
    (R : Value p.labelled.q.sig) (y₀ : Value p.labelled.q.p.I)
    (t : Value (p.labelled.q.input R y₀)) :
    ((p.fullAction c).get R y₀ t).code =
      history ⟨.indexed k,i,j⟩ l I O T v P g R.code y₀.code t.code :=
  funext fun x => ((p.fullAction c).outputWords R y₀ t x).trans
    (Annotated.RuleAlignment.IndexedRule.output (withIndex k i j) l (I x) (O x) (T x) (v x)
      (P x) (g x) (R.code x) (y₀.code x) (t.code x))

theorem labelMapped [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] [Deep l] (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.indexed k,i,j⟩ l I O T P))
    (A : TypeAt (Fixed.site E) i) (b : Value (p.labelled.q.p.maps A))
    (f₀ : Value (p.labelled.q.field A b)) :
    (p.labelled.mapped (p.fullAction c).g A b f₀).code =
      mapped ⟨.indexed k,i,j⟩ l I O T P g A.code b.code f₀.code := rfl

end Motive
end Annotated.Layered.Script

namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Tight.Builder

private theorem readTrace {A B : TypeAt (Fixed.site E) l} {y h : Value A}
    (p : y.Path h) (q : A.Path B) : EqAt E y.code h.code B.code :=
  Fixed.same (Value.Path.cast p q)
variable [WithIR]
namespace Motive

theorem simple [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] [Deep l] (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.plain,i,j⟩ l I O T P))
    (R : Value p.unmarked.q.sig) (y₀ : Obj X)
    (t : Value (p.unmarked.q.input R))
    (a : Value (p.unmarked.written R t))
    (h : ((p.basicAction c).get R t).Path a) :
    EqAt E (history ⟨.plain,i,j⟩ l I O T v P g R.code y₀ t.code) a.code
      (IHAt ⟨.plain,i,j⟩ l I O T v P R.code y₀ t.code) := by
  rw [←p.plainGet c R y₀ t,←p.basic R y₀ t]
  exact readTrace (B:=p.unmarked.hyp R t) h (p.unmarked.agree R t)

theorem complex [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] [Deep l] (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.indexed k,i,j⟩ l I O T P))
    (R : Value p.labelled.q.sig) (y₀ : Value p.labelled.q.p.I)
    (t : Value (p.labelled.q.input R y₀))
    (a : Value (p.labelled.written R y₀ t))
    (h : ((p.fullAction c).get R y₀ t).Path a) :
    EqAt E (history ⟨.indexed k,i,j⟩ l I O T v P g R.code y₀.code t.code) a.code
      (IHAt ⟨.indexed k,i,j⟩ l I O T v P R.code y₀.code t.code) := by
  rw [←p.labelGet c R y₀ t,←p.shown R y₀ t]
  exact readTrace (B:=p.labelled.hyp R y₀ t) h (p.labelled.agree R y₀ t)

end Motive

end Annotated.Layered.Script

/-! Judgmental equations for sending a section to its hypotheses. -/
namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Tight.Builder
omit [Book] in
private theorem matchHistory {A A' B B' C C' : Obj X}
    (ha : A = A') (hb : B = B') (hc : C = C') :
    history r l I O T v P g A B C = history r l I O T v P g A' B' C' := by
  rw [ha,hb,hc]

namespace Motive
variable [WithIR] [Span r] [Deep r.data] [Deep l] (p : Motive E r I O T v P l)
    (c : TermAt E g (sections r l I O T P)) (q : TermAt E z I)
include p c q

theorem mapEnd (s : TermAt E y I) (o : TermAt E w (ix r I r.j O y))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (w x)) z)) :
    EqAt E (history r l I O T v P g (fun x => (spec r I O x).stop (y x) (w x)) z f)
      (fun _ => star (r.ih l))
      (IHAt r l I O T v P (fun x => (spec r I O x).stop (y x) (w x)) z f) := by
  let b := p.payload (p.stop s o) q
  let R := Fixed.tm p.sig (p.stop s o)
  rcases r with ⟨_|k,i,j⟩
  · exact p.simple c R z (Fixed.tm b t) _ ((p.basicAction c).mapEnd
      (Fixed.tm (p.output s) o) (Fixed.tm b t))
  · exact p.complex c R (Fixed.tm p.ty q) (Fixed.tm b t) _ ((p.fullAction c).mapEnd
      (Fixed.tm p.ty s) (Fixed.tm (p.output s) o) (Fixed.tm p.ty q) (Fixed.tm b t))

theorem mapArg (h : Form E a r.i) (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    EqAt E (history r l I O T v P g (fun x => (spec r I O x).arg (a x) (S x)) z f)
      (history r l I O T v P g (fun x => val (a x) (sigTy r I O x) (S x)
        (firstOf r I O T v a S z f x)) z (restOf r I O T v a S z f))
      (IHAt r l I O T v P (fun x => (spec r I O x).arg (a x) (S x)) z f) := by
  let b := p.payload (p.arg h s) q
  let R := Fixed.tm p.sig (p.arg h s)
  let L := Fixed.tm (funSpace h p.sig) s
  rcases r with ⟨_|k,i,j⟩
  · refine changedRight (p.simple c R z (Fixed.tm b t) _
      ((p.basicAction c).mapArg (Fixed.ty h) L (Fixed.tm b t))) ?_
    unfold Plain.Action.passArg
    exact p.plainGet c _ z _
  · refine changedRight (p.complex c R (Fixed.tm p.ty q) (Fixed.tm b t) _
      ((p.fullAction c).mapArg (Fixed.ty h) L (Fixed.tm p.ty q) (Fixed.tm b t))) ?_
    unfold Indexed.Action.passArg
    let D := p.labelled.q
    let A := Fixed.ty h
    let ix := Fixed.tm p.ty q
    let u := Fixed.tm b t
    let V := A.call D.sig L (D.left A L ix u)
    let W := D.right A L ix u
    refine (p.labelGet c V ix W).trans ?_
    apply matchHistory <;> funext x <;> rfl

end Motive
end Annotated.Layered.Script

end

section
set_option maxHeartbeats 4500000
namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Tight.Builder

abbrev furtherMap (r : IIR.Levels) (l : Nat) (I O T v P g a u S z f : Obj X) : Obj X :=
  let k := children r I O T v a u S z f
  let y := remains r I O T v a u S z f
  history r l I O T v P g (fun x => val (branchOut r I O a u x) (sigTy r I O x) (S x)
    (decoded r I O T v a u k x)) z y

abbrev share (l : Nat) (A B f t : Obj X) : Obj X :=
  fun x => (times l l (A x) (B x)).pair (f x) (t x)

theorem pairShare [Fits l] {h : Requirement} {D : Stage h X} (A B : TypeAt D l)
    (u : Includes h Pairs) (x : Value A) (y : Value B) :
    (Indexed.together A B u x y).code = share l A.code B.code x.code y.code :=
  funext fun w => Indexed.pairLabel A B u x y w

omit [Book] in
theorem shareChanged {A B x y C D m n : Obj X}
    (e : A = C) (f : B = D) (t : x = m) (s : y = n) :
    share l A B x y = share l C D m n := by rw [e,f,t,s]

namespace Motive
variable [WithIR]

theorem labelCurrent [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] [Deep l] (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (R : Value p.labelled.q.sig) (y₀ : Value p.labelled.q.p.I)
    (t : Value (p.labelled.q.input R y₀)) :
    (p.labelled.written R y₀ t).code =
      IHAt ⟨.indexed k,i,j⟩ l I O T v P R.code y₀.code t.code := by
  rw [← p.shown R y₀ t]
  exact (funext (p.labelled.hypWords R y₀ t)).symm

theorem plainCurrent [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] [Deep l] (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (R : Value p.unmarked.q.sig) (y₀ : Obj X) (t : Value (p.unmarked.q.input R)) :
    (p.unmarked.written R t).code =
      IHAt ⟨.plain,i,j⟩ l I O T v P R.code y₀ t.code := by
  rw [← p.basic R y₀ t]
  exact (funext (p.unmarked.hypWords R t)).symm

theorem mapRec [Span r] [Deep r.data] [Deep l] (p : Motive E r I O T v P l)
    (c : TermAt E g (sections r l I O T P)) (q : TermAt E z I)
    (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    let k := children r I O T v a u S z f
    let B := premises r l I O T P a u k
    let D := furtherIH r l I O T v P a u S z f
    let e := fun x => (spec r I O x).recField (a x) (u x) (S x)
    EqAt E (history r l I O T v P g e z f)
      (share (r.ih l) B D (mapped r l I O T P g a u k)
        (furtherMap r l I O T v P g a u S z f))
      (IHAt r l I O T v P e z f) := by
  let b := p.payload (p.recField h m s) q
  let R := Fixed.tm p.sig (p.recField h m s)
  let L := Fixed.tm (funSpace (p.results h m) p.sig) s
  rcases r with ⟨_|k,i,j⟩
  · refine changedRight (p.simple c R z (Fixed.tm b t) _
      ((p.basicAction c).mapRec (Fixed.ty h) L (Fixed.tm b t))) ?_
    let D := p.unmarked.q
    let A := Fixed.ty h
    let v₀ := Fixed.tm b t
    let k₀ := D.letter A L v₀
    let w₀ := D.rest A L v₀
    let u₀ := (D.p.outputs A).call D.sig L (D.values A k₀)
    let g₀ := (p.basicAction c).get u₀ w₀
    refine (pairShare (l:=IIR.Levels.ih ⟨.plain,i,j⟩ l) (p.unmarked.branchIH A k₀) (p.unmarked.written u₀ w₀)
      D.pairing (p.unmarked.mapped (p.basicAction c).g A k₀) g₀).trans ?_
    refine shareChanged ?_ ?_ ?_ ?_
    · exact p.plainBranch A u k₀
    · exact p.plainCurrent u₀ z w₀
    · exact p.plainMapped c A u k₀
    · exact p.plainGet c u₀ z w₀
  · refine changedRight (p.complex c R (Fixed.tm p.ty q) (Fixed.tm b t) _
      ((p.fullAction c).mapRec (Fixed.ty h) (Fixed.tm (funSpace h p.ty) m)
        L (Fixed.tm p.ty q) (Fixed.tm b t))) ?_
    let D := p.labelled.q
    let A := Fixed.ty h
    let v₀ := Fixed.tm b t
    let i₀ := Fixed.tm (funSpace h p.ty) m
    let z₀ := Fixed.tm p.ty q
    let k₀ := D.letter A i₀ L z₀ v₀
    let w₀ := D.rest A i₀ L z₀ v₀
    let u₀ := (D.p.outputs A i₀).call D.sig L (D.values A i₀ k₀)
    let g₀ := (p.fullAction c).get u₀ z₀ w₀
    let r' : IIR.Levels := ⟨.indexed k,i,j⟩
    have sk : k₀.code = children r' I O T v a u S z f := funext (D.inkLetter A i₀ L z₀ v₀)
    have sw : w₀.code = remains r' I O T v a u S z f := funext (D.inkRest A i₀ L z₀ v₀)
    have su : u₀.code = fun x => val (branchOut r' I O a u x) (sigTy r' I O x) (S x)
        (decoded r' I O T v a u (children r' I O T v a u S z f) x) := by
      rw [←sk]
      rfl
    refine (pairShare (l:=IIR.Levels.ih ⟨.indexed k,i,j⟩ l) (p.labelled.branchIH A i₀ k₀) (p.labelled.written u₀ z₀ w₀)
      D.pairing (p.labelled.mapped (p.fullAction c).g A i₀ k₀) g₀).trans ?_
    refine shareChanged ?_ ?_ ?_ ?_
    · refine (p.labelBranch A i₀ k₀).trans ?_
      rw [sk]
      rfl
    · refine (p.labelCurrent u₀ z₀ w₀).trans ?_
      rw [su,sw]
      rfl
    · refine (p.labelMapped c A i₀ k₀).trans ?_
      rw [sk]
      rfl
    · refine (p.labelGet c u₀ z₀ w₀).trans ?_
      rw [su,sw]
      rfl

end Motive

end Annotated.Layered.Script

end

section
/-! The natural signature, its Boolean tests, and the decoded carrier. -/
namespace Annotated.Layered.Script.Arithmetic
open Write Counting
variable [Book] {X : Type} {E : Base X}
  {a b f g : Obj X} {i j : Nat}

instance countSpan : Span Counting.plain.r := show Span ⟨.plain,0,0⟩ from inferInstance
instance countDeep : Deep Counting.plain.r.data := show Deep 0 from inferInstance
instance countAllowed : Allowed Counting.plain.r := show Allowed ⟨.plain,0,0⟩ from inferInstance
instance nodeSpan : Span Counting.acc.r := show Span ⟨.indexed 0,0,0⟩ from inferInstance
instance nodeDeep : Deep Counting.acc.r.data := show Deep 0 from inferInstance
instance nodeAllowed : Allowed Counting.acc.r := show Allowed ⟨.indexed 0,0,0⟩ from inferInstance

abbrev Num (E : Base X) (a : Obj X) := TermAt E a (K ℕᵢ)
abbrev Bit (E : Base X) (a : Obj X) := TermAt E a (K bool)
abbrev Sig (E : Base X) (a : Obj X) := TermAt E a (K Counting.plain.sig)
abbrev Payload (S : Obj X) := fun x => Counting.plain.shapeType ℕᵢ Counting.v (S x) (star 0)
abbrev Input (a : Obj X) : Obj X := fun x => entry (a x)
abbrev Any (E : Base X) (t : Obj X) := TermAt E t (K (unit 0))

theorem basic (E : Base X) : Scheme E Counting.plain.r (K Counting.plain.I) (K Counting.plain.O) :=
  Scheme.basic 0 (one E 0)

def fixed (a b f : Obj X) : Obj X := fun x => fn (a x) (b x) fun _ => f x

theorem keep (s : Form E a i) (w : Form E b j) (u : TermAt E f b) :
    TermAt E (fixed a b f) (fun x => a x ⟶ b x) :=
  funLam s w (u.pull s.drop)

theorem unchanged (s : Form E a i) (w : Form E b j) (u : TermAt E f b)
    (t : TermAt E g a) : EqAt E (call a b (fixed a b f) g) f b :=
  beta s (w.wk s.drop) (u.pull s.drop) t

theorem pointMap (E : Base X) :
    TermAt E (K (fn (unit 0) (unit 0) fun _ => star 0)) (K (unit 0 ⟶ unit 0)) :=
  keep (one E 0) (one E 0) (sole E 0)

theorem unitArrow (E : Base X) : Form E (K (unit 0 ⟶ unit 0)) 0 :=
  funSpace (one E 0) (one E 0)

variable [WithIR]

theorem terminal (E : Base X) : Sig E (K done) :=
  (basic E).stop (sole E 0) (sole E 0)

theorem branchSig (E : Base X) : Sig E (K branch) :=
  (basic E).recField (one E 0) (pointMap E) (keep (unitArrow E) (basic E).sig (terminal E))

def flags := fn bool (U 1) fun _ => Counting.plain.sig

theorem bitContinuation (E : Base X) :
    TermAt E (K flags) (K (bool ⟶ U 1)) :=
  constant (bit E) (basic E).sig

theorem applyChoice (s : Bit E a) : Same E (fun x => fibre bool 1 flags (a x))
    (K Counting.plain.sig) 1 :=
  constBeta (bit E) s (basic E).sig

theorem decision (t : Bit E a) : Sig E (fun x => either (a x)) :=
  (byBit (bitContinuation E)
    ((terminal E).conv (applyChoice (trueBit E)).rev)
    ((branchSig E).conv (applyChoice (falseBit E)).rev) t).conv (applyChoice t)

theorem yesSig (E : Base X) : EqAt E (K (either yes)) (K done) (K Counting.plain.sig) :=
  (bitBeta (bitContinuation E)
    ((terminal E).conv (applyChoice (trueBit E)).rev)
    ((branchSig E).conv (applyChoice (falseBit E)).rev) true).conv (applyChoice (trueBit E))

theorem noSig (E : Base X) : EqAt E (K (either no)) (K branch) (K Counting.plain.sig) :=
  (bitBeta (bitContinuation E)
    ((terminal E).conv (applyChoice (trueBit E)).rev)
    ((branchSig E).conv (applyChoice (falseBit E)).rev) false).conv (applyChoice (falseBit E))

theorem decideSig (E : Base X) :
    TermAt E (K (fn bool Counting.plain.sig either)) (K (bool ⟶ Counting.plain.sig)) :=
  funLam (bit E) (basic _).sig (decision (bit E).var)

theorem sig (E : Base X) : Sig E (K signature) :=
  (basic E).arg (bit E) (decideSig E)

end Annotated.Layered.Script.Arithmetic

namespace Annotated.Layered.Script.Arithmetic
open Write Counting
variable [Book] [WithData] {X : Type}

theorem decoding (E : Base X) :
    Decoder E Counting.plain.r (K Counting.plain.I) (K Counting.plain.O) (K ℕᵢ) (K Counting.v) :=
  (basic E).decoder (sig E)

theorem nat (E : Base X) : Form E (K ℕᵢ) 0 :=
  (decoding E).fiber (sole E 0)

end Annotated.Layered.Script.Arithmetic

end

/-! Joint change of the family labels and both projections of a sum. -/
namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {a b c f : Obj X} {i j : Nat}
variable [Fits i] [Fits j]

theorem sumRight (p : Form E a i) (h : TermAt E b (fun x => a x ⟶ U j))
    (e : EqAt E b c (fun x => a x ⟶ U j)) :
    Same E (fun x => (sum i j a b x).ty) (fun x => (sum i j a c x).ty) (max i j) :=
  let z := funSpace p (univ E j)
  sameFill z (sumForm (p.wk z.drop) z.var) h e.second e

structure Recast (E : Base X) (a b c : Obj X) (i j : Nat) : Prop where
  base : Form E a i
  left : TermAt E b (fun x => a x ⟶ U j)
  right : TermAt E c (fun x => a x ⟶ U j)
  equiv : EqAt E b c (fun x => a x ⟶ U j)

namespace Recast
variable (h : Recast E a b c i j)
include h

theorem pairEq : Same E (fun x => (sum i j a b x).ty) (fun x => (sum i j a c x).ty)
    (max i j) := sumRight h.base h.left h.equiv

theorem fstEq (t : TermAt E f (fun x => (sum i j a c x).ty)) :
    EqAt E (fun x => (sum i j a b x).fst (f x)) (fun x => (sum i j a c x).fst (f x)) a := by
  let s := funSpace h.base (univ E j)
  let w := h.base.wk s.drop
  let r := sumForm w s.var
  let q := s.drop.comp r.drop
  exact togetherBody s r h.left h.right h.equiv (t.conv h.pairEq.rev) t
    (t.conv h.pairEq.rev).same (h.base.wk q)
    (proj₁ (h.base.wk q) (s.var.pull r.drop) r.var)

theorem sndEq (t : TermAt E f (fun x => (sum i j a c x).ty)) :
    EqAt E (fun x => (sum i j a b x).snd (f x)) (fun x => (sum i j a c x).snd (f x))
      (fun x => fibre (a x) j (b x) ((sum i j a b x).fst (f x))) := by
  let s := funSpace h.base (univ E j)
  let w := h.base.wk s.drop
  let r := sumForm w s.var
  let q := s.drop.comp r.drop
  let k := h.base.wk q
  let v := s.var.pull r.drop
  exact togetherBody s r h.left h.right h.equiv (t.conv h.pairEq.rev) t
    (t.conv h.pairEq.rev).same (mapType k v (proj₁ k v r.var)) (proj₂ k v r.var)
end Recast

end Annotated.Layered.Script
