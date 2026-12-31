module

public import IIR.Induction.NaturalNumbers

@[expose] public section

set_option autoImplicit false

section
/-! The operation mapping a section into the displayed hypotheses. The
motive and every branch of this signature fold retain their annotations. -/
namespace Annotated.Write.Params
open GeneralIIR.Builder
variable (p : Params)

def mapIH (l : Nat) (T v S P g : Term) : Term := match p.r.shape with
  | .plain =>
    (Plain.DecoderData.mk (r := ⟨p.r.i,p.r.j⟩) p.O T v).program l P g S
  | .indexed k =>
    (Indexed.DecoderData.mk (r := ⟨p.r.i,p.r.j,k⟩) p.I p.O T v).program l P g S

def mapAt (l : Nat) (T v S P z : Term) :=
  pi (p.shapeType T v S z) (p.hypotheses l T v S P z)

def action (l : Nat) (T v S P g z t : Term) :=
  app (p.shapeType T v S z) (p.hypotheses l T v S P z)
    (p.atIx (p.mapAt l T v S P) (p.mapIH l T v S P g) z) t

end Annotated.Write.Params
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}

def mappedIH (r : IIR.Levels) (l : Nat) (I O T v P g S : Obj X) : Obj X :=
  fun x => (spec r I O x).mapIH l (T x) (v x) (S x) (P x) (g x)

def history (r : IIR.Levels) (l : Nat) (I O T v P g S z f : Obj X) : Obj X :=
  fun x => (spec r I O x).action l (T x) (v x) (S x) (P x) (g x) (z x) (f x)

def returned (r : IIR.Levels) (l : Nat) (I O S P g z f : Obj X) : Obj X :=
  history r l I O (atFamily r I O S) (atOutput r I O S) P (byInduction r l I O S P g) S z f

variable [WithIR]
open GeneralIIR.Builder

namespace Motive
def basicAction (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.plain,i,j⟩ l I O T P)) :
    Plain.Action (Fixed.site E) ⟨i,j⟩ l :=
  ⟨p.unmarked,Fixed.tm p.sectionSpace c⟩

def fullAction (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.indexed k,i,j⟩ l I O T P)) :
    Indexed.Action (Fixed.site E) ⟨i,j,k⟩ l :=
  ⟨p.labelled,(Fixed.tm p.sectionSpace c).retype _ (fun _ => rfl)⟩

set_option maxHeartbeats 650000 in
theorem map (p : Motive E r I O T v P l) (c : TermAt E g (sections r l I O T P))
    (s : TermAt E S (sigTy r I O)) (q : TermAt E z I)
    (t : TermAt E f (shapeAt r I O T v S z)) :
    TermAt E (history r l I O T v P g S z f) (IHAt r l I O T v P S z f) := by
  rcases r with ⟨_|k,i,j⟩
  · let a := p.basicAction c
    have e := Fixed.typed (a.get (Fixed.tm p.sig s) (Fixed.tm (p.payload s q) t))
    rw [funext (a.outputWords (Fixed.tm p.sig s) (Fixed.tm (p.payload s q) t))] at e
    exact e
  · let a := p.fullAction c
    have e := Fixed.typed (a.get (Fixed.tm p.sig s) (Fixed.tm p.ty q) (Fixed.tm (p.payload s q) t))
    rw [funext (a.outputWords (Fixed.tm p.sig s) (Fixed.tm p.ty q) (Fixed.tm (p.payload s q) t))] at e
    exact e

end Motive
end Annotated.Script

end

/-! Specialization of the eliminator equation under an arbitrary substitution. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

set_option maxHeartbeats 950000
variable {l : Nat}

namespace Task

def fills (t : Task E r l) (b : Includes H Elimination) :=
  ((t.A.p.instantiate b).snoc (scopeAt r) t.A.S).snoc (propAt r l) t.P

theorem openFinal (t : Task E r l) (b : Includes H Elimination) (h : Includes H Complete) :
    (((subject r l).law id).over (t.fills b)).holds := by
  let c := (propAt r l).close ((subject r l).law id)
  have v : (((scopeAt r).close c).over (t.A.p.instantiate b)).holds :=
    t.A.p.openLaw b _ (.elim r.cfg l) (fun p => (h p).compute r l)
  have w : (c.over ((t.A.p.instantiate b).snoc (scopeAt r) t.A.S)).holds := (t.A.p.instantiate b).feed (scopeAt r) c t.A.S v
  intro d a
  exact ((t.A.p.instantiate b).snoc (scopeAt r) t.A.S).feed
    (propAt r l) ((subject r l).law id) t.P w a

def seeded (d : Task F r l) : Value (d.up d.algebra).algebra :=
  d.algebra.var.retype _ (d.across d.algebra.drop.asBridge)

def line (d : Task F r l) :=
  let q := d.up d.algebra
  let I := q.A.p.I
  let e := q.up I
  let j := q.liftMethod I.drop.asBridge d.seeded
  let B := e.A.input I.var
  let s := B.drop.asBridge
  fun b : Includes J Elimination =>
    (e.up B).rule b (e.liftMethod s j) (I.var.pull B.drop) B.var

def load (d : Task F r l) (u : Bridge E F) (m : Value (d.algebra.over u))
    (z : Value (d.A.p.I.over u)) (x : Value ((d.over u).A.input z)) :=
  let q := d.up d.algebra
  let I := q.A.p.I
  let e := q.up I
  let B := e.A.input I.var
  (((u.snoc d.algebra m).snoc I z).snoc B x)

theorem select (d : Task F r l) (b : Includes J Elimination)
    (u : Bridge E F) (w : ((d.law b).over u).holds) (m : Value (d.algebra.over u))
    (z : Value (d.A.p.I.over u)) (x : Value ((d.over u).A.input z)) :
    ((d.line b).over (d.load u m z x)).holds := by
  let V := d.algebra
  let q := d.up V
  let k := u.snoc V m
  have h : ((q.conditions b d.seeded).over k).holds := u.feed V (q.conditions b d.seeded) m w
  let I := q.A.p.I
  let e := q.up I
  let B := e.A.input I.var
  have p : ((B.close (d.line b)).over (k.snoc I z)).holds := k.feed I _ z h
  intro d₀ a
  exact (k.snoc I z).feed B (d.line b) x p a

end Task
end GeneralIIR.Builder.Indexed

section
/-! Every label of the primitive application, including those underneath
binders, agrees with the script expression. -/
set_option maxHeartbeats 400000
namespace Annotated.Alignment.IndexedRule
open GeneralIIR.Builder Indexed Write

variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} {l : Nat}

theorem head (t : Task E r l) (b : Includes H Elimination) (x : X) :
    (t.A.p.use (Task.prev b) (decl r l) (.elim r.cfg l)
      (fun d => (b d).reduce r l)).code x =
    (q t x).tag (.elim r.cfg l) (fun w => w.elimType l) := by
  let g := fun i o => (decl r l).code (((),i),o)
  have key : g = fun i o => (Write.Params.mk r.cfg i o).elimType l :=
    funext fun i => funext (indexed r l i)
  change app (t.A.p.I.code x ⟶ U r.j) (g (t.A.p.I.code x))
    (app (U r.k) (fun i => pi (i ⟶ U r.j) (g i)) (C _) (t.A.p.I.code x)) (t.A.p.O.code x) = _
  rw [key]
  rfl

theorem sig (t : Task E r l) (b : Includes H Elimination) (x : X) :
    (t.useSig b).code x =
      app (q t x).sig ((q t x).predicateStep l)
        ((q t x).tag (.elim r.cfg l) (fun w => w.elimType l)) (t.A.S.code x) := by
  have key : (fun s => (taskType r l).code ((((),t.A.p.I.code x),t.A.p.O.code x),s)) =
      (q t x).predicateStep l := by
    funext s
    apply binder
    intro P
    exact conclusion (duty r l) (((((),t.A.p.I.code x),t.A.p.O.code x),s),P)
  rw [← head t b x, ← key]
  rfl

theorem method (t : Task E r l) (b : Includes H Elimination) (x : X) :
    (t.usePred b).code x =
      app ((q t x).predType l ((q t x).family (t.A.S.code x)))
        ((q t x).induction l (t.A.S.code x)) ((t.useSig b).code x) (t.P.code x) := by
  have key : (fun p => (duty r l).conclusion.code (((((),t.A.p.I.code x),t.A.p.O.code x),t.A.S.code x),p)) =
      (q t x).induction l (t.A.S.code x) :=
    funext fun p => conclusion (duty r l) (((((),t.A.p.I.code x),t.A.p.O.code x),t.A.S.code x),p)
  rw [←key]
  rfl

theorem run (t : Task E r l) (b : Includes H Elimination) (m : Value t.algebra) (x : X) :
    (t.execute b m).code x =
      (q t x).elim l (t.A.S.code x) (t.P.code x) (m.code x) := by
  change val ((duty r l).algebra.code ((t.locate b).fn x))
    ((duty r l).m.success.code ((t.locate b).fn x)) ((t.usePred b).code x) (m.code x) = _
  rw [method,sig,t.relabel b x,alg]
  rfl

end Annotated.Alignment.IndexedRule

end

namespace Annotated.Write.Params
variable (p : Params)

def conclude (l : Nat) (S P z x : Term) :=
  p.resultAt l (p.family S) P z (p.intro S z x)

def betaL (l : Nat) (S P h z x : Term) :=
  p.reduceAt l S P h z (p.intro S z x)
def useMethod (l : Nat) (S P h z x : Term) :=
  app (p.input S z) (p.cell l S P z) (p.atIx (p.course l S P) h z) x
def betaR (l : Nat) (S P h z x : Term) :=
  let T := p.family S
  let v := p.out S
  val (p.hypotheses l T v S P z x) (p.conclude l S P z x)
    (p.useMethod l S P h z x) (p.action l T v S P (p.elim l S P h) z x)

end Annotated.Write.Params

section
set_option maxHeartbeats 650000
namespace Annotated.Alignment.IndexedRule
open GeneralIIR.Builder Indexed Write

variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} {l : Nat}

theorem label (t : Task E r l) (x : X) : t.A.q.ink x =
    DecoderData.mk (r := r) (t.A.p.I.code x) (t.A.p.O.code x)
      ((q t x).family (t.A.S.code x)) ((q t x).out (t.A.S.code x)) := by
  congr 1

theorem output (r : Rank) (l : Nat) (I O T v P g S z t : Term) :
    (DecoderData.mk (r := r) I O T v).output l P g S z t =
      (Write.Params.mk r.cfg I O).action l T v S P g z t := rfl

theorem act (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (u : Value (t.A.input z)) (x : X) :
    (t.recovered b h z u).code x =
      (q t x).action l ((q t x).family (t.A.S.code x)) ((q t x).out (t.A.S.code x))
        (t.A.S.code x) (t.P.code x) ((q t x).elim l (t.A.S.code x) (t.P.code x) (h.code x))
        (z.code x) (u.code x) := by
  rw [←run t b h x]
  have e : ((t.action b h).get t.A.S z u).code x = (t.A.q.ink x).output l
      (t.P.code x) ((t.execute b h).code x) (t.A.S.code x) (z.code x) (u.code x) :=
    (t.action b h).outputWords t.A.S z u x
  rw [label t x,output] at e
  exact e

theorem serve (t : Task E r l) (h : Value t.algebra)
    (z : Value t.A.p.I) (u : Value (t.A.input z)) (x : X) :
    (t.response h z u).code x = (q t x).useMethod l
      (t.A.S.code x) (t.P.code x) (h.code x) (z.code x) (u.code x) := by
  have key : (fun a => (t.tail z).code (x,a)) =
      (q t x).cell l (t.A.S.code x) (t.P.code x) (z.code x) :=
    funext fun a => entry (t.up (t.A.input z)) (z.pull (t.A.input z).drop) (t.A.input z).var (x,a)
  have e : (fun a => t.cases.code (x,a)) =
      (q t x).course l (t.A.S.code x) (t.P.code x) :=
    funext fun a => course (t.up t.A.p.I) t.A.p.I.var (x,a)
  unfold Write.Params.useMethod
  rw [←key,←e]
  rfl

theorem left (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (u : Value (t.A.input z)) (x : X) :
    (t.result b h z u).code x = (q t x).betaL l (t.A.S.code x)
      (t.P.code x) (h.code x) (z.code x) (u.code x) := by
  unfold Write.Params.betaL Write.Params.reduceAt
  rw [←run t b h x]
  rfl

private theorem callWord {i j : Nat} (A : TypeAt E i) (B : TypeAt E j)
    (h : Value (A.arrow B)) (a : Value A) (x : X) :
    (A.call B h a).code x = val (A.code x) (B.code x) (h.code x) (a.code x) := rfl

theorem right (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (u : Value (t.A.input z)) (x : X) :
    (t.expected b h z u).code x = (q t x).betaR l (t.A.S.code x)
      (t.P.code x) (h.code x) (z.code x) (u.code x) := by
  have e : (t.m.hyp t.A.S z u).code x =
      (q t x).hypotheses l ((q t x).family (t.A.S.code x))
        ((q t x).out (t.A.S.code x)) (t.A.S.code x) (t.P.code x) (z.code x) (u.code x) := hyp t z u x
  have d : (t.m.atData z (t.A.make z u)).code x =
      (q t x).conclude l (t.A.S.code x) (t.P.code x) (z.code x) (u.code x) := by
    rw [t.m.testWords z _ x]
    unfold Write.Params.conclude
    rw [← ctor t z u x]
    rfl
  unfold Task.expected
  refine (callWord (t.m.hyp t.A.S z u) (t.m.atData z (t.A.make z u))
    (t.response h z u) (t.recovered b h z u) x).trans ?_
  rw [e,d,serve,act]
  rfl

end Annotated.Alignment.IndexedRule

end

/-! A marked nondependent product and its congruence in the second argument. -/
namespace GeneralIIR.Builder
open Section
variable {H : Requirement} {X : Type} {E : Stage H X} {k : Nat}

def Words.tuple (k : Nat) (A B x y : Word) : Word :=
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
end GeneralIIR.Builder
