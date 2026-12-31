module

public import IIR.Trees.Map

@[expose] public section

set_option autoImplicit false

/-! Explicit spelling of an application of the section-map in a script. -/
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Builder

theorem changedRight {B D : Obj X} (e : EqAt E a B T) (w : B = D) :
    EqAt E a D T := w ▸ e

theorem togetherWord (A B : TypeAt (Fixed.site E) l) (h : Includes Fixed.atTable Pairs)
    (x : Value A) (y : Value B) :
    (Indexed.together A B h x y).code =
    fun s => (times l l (A.code s) (B.code s)).pair (x.code s) (y.code s) :=
  funext fun u => Indexed.pairLabel A B h x y u

variable [WithIR]
namespace Motive

theorem plainGet (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.plain,i,j⟩ l I O T P))
    (R : Value p.unmarked.q.sig) (y₀ : Obj X)
    (t : Value (p.unmarked.q.input R)) :
    ((p.basicAction c).get R t).code =
      history ⟨.plain,i,j⟩ l I O T v P g R.code y₀ t.code :=
  funext fun x => (p.basicAction c).outputWords R t x

theorem plainMapped (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.plain,i,j⟩ l I O T P))
    (A : TypeAt (Fixed.site E) i) (b : Obj X)
    (f₀ : Value (p.unmarked.q.field A)) :
    (p.unmarked.mapped (p.basicAction c).g A f₀).code =
      mapped ⟨.plain,i,j⟩ l I O T P g A.code b f₀.code := rfl

theorem labelGet (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.indexed k,i,j⟩ l I O T P))
    (R : Value p.labelled.q.sig) (y₀ : Value p.labelled.q.p.I)
    (t : Value (p.labelled.q.input R y₀)) :
    ((p.fullAction c).get R y₀ t).code =
      history ⟨.indexed k,i,j⟩ l I O T v P g R.code y₀.code t.code :=
  funext fun x => ((p.fullAction c).outputWords R y₀ t x).trans
    (Alignment.IndexedRule.output ⟨i,j,k⟩ l (I x) (O x) (T x) (v x)
      (P x) (g x) (R.code x) (y₀.code x) (t.code x))

theorem labelMapped (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.indexed k,i,j⟩ l I O T P))
    (A : TypeAt (Fixed.site E) i) (b : Value (p.labelled.q.p.maps A))
    (f₀ : Value (p.labelled.q.field A b)) :
    (p.labelled.mapped (p.fullAction c).g A b f₀).code =
      mapped ⟨.indexed k,i,j⟩ l I O T P g A.code b.code f₀.code := rfl

end Motive
end Annotated.Script

/-! Specialization of the eliminator equation under an arbitrary substitution. -/
namespace GeneralIIR.Builder.Plain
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
  let B := q.A.input
  let s := B.drop.asBridge
  fun b : Includes J Elimination =>
    (q.up B).rule b (q.liftMethod s d.seeded) B.var

def load (d : Task F r l) (u : Bridge E F) (m : Value (d.algebra.over u))
    (x : Value (d.A.input.over u)) :=
  let q := d.up d.algebra
  (u.snoc d.algebra m).snoc q.A.input x

theorem select (d : Task F r l) (b : Includes J Elimination)
    (u : Bridge E F) (w : ((d.law b).over u).holds) (m : Value (d.algebra.over u))
    (x : Value (d.A.input.over u)) :
    ((d.line b).over (d.load u m x)).holds := by
  let V := d.algebra
  let q := d.up V
  let k := u.snoc V m
  have h : ((q.conditions b d.seeded).over k).holds := u.feed V (q.conditions b d.seeded) m w
  intro d₀ a
  exact k.feed q.A.input (d.line b) x h a

end Task
end GeneralIIR.Builder.Plain

section
/-! Every label of the primitive application, including those underneath
binders, agrees with the script expression. -/
set_option maxHeartbeats 400000
namespace Annotated.Alignment.PlainRule
open GeneralIIR.Builder Plain Write

variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} {l : Nat}

theorem head (t : Task E r l) (b : Includes H Elimination) (x : X) :
    (t.A.p.use (Task.prev b) (decl r l) (.elim r.cfg l)
      (fun d => (b d).reduce r l)).code x =
    (p t x).tag (.elim r.cfg l) (fun w => w.elimType l) := by
  change app (U r.j) (fun v => (decl r l).code ((),v)) (C _) (t.A.p.O.code x) = _
  rw [funext (plain r l)]
  rfl

theorem sig (t : Task E r l) (b : Includes H Elimination) (x : X) :
    (t.useSig b).code x =
      app (p t x).sig ((p t x).predicateStep l)
        ((p t x).tag (.elim r.cfg l) (fun w => w.elimType l)) (t.A.S.code x) := by
  have key : (fun s => (taskType r l).code (((),t.A.p.O.code x),s)) =
      (p t x).predicateStep l := by
    funext s
    apply binder
    intro P
    exact body (duty r l) ((((),t.A.p.O.code x),s),P)
  rw [← head t b x, ← key]
  rfl

theorem method (t : Task E r l) (b : Includes H Elimination) (x : X) :
    (t.usePred b).code x =
      app ((p t x).predType l ((p t x).family (t.A.S.code x)))
        ((p t x).induction l (t.A.S.code x)) ((t.useSig b).code x) (t.P.code x) := by
  have key : (fun p => (duty r l).conclusion.code ((((),t.A.p.O.code x),t.A.S.code x),p)) =
      (p t x).induction l (t.A.S.code x) :=
    funext fun p => body (duty r l) ((((),t.A.p.O.code x),t.A.S.code x),p)
  rw [←key]
  rfl

theorem run (t : Task E r l) (b : Includes H Elimination) (m : Value t.algebra) (x : X) :
    (t.execute b m).code x =
      (p t x).elim l (t.A.S.code x) (t.P.code x) (m.code x) := by
  change val ((duty r l).algebra.code ((t.locate b).fn x))
    ((duty r l).m.success.code ((t.locate b).fn x)) ((t.usePred b).code x) (m.code x) = _
  rw [method,sig,t.relabel b x,cases]
  rfl

end Annotated.Alignment.PlainRule

end

section
set_option maxHeartbeats 650000
namespace Annotated.Alignment.PlainRule
open GeneralIIR.Builder Plain Write

variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} {l : Nat}

theorem act (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (u : Value t.A.input) (x : X) :
    (t.recovered b h u).code x =
      (p t x).action l ((p t x).family (t.A.S.code x)) ((p t x).out (t.A.S.code x))
        (t.A.S.code x) (t.P.code x) ((p t x).elim l (t.A.S.code x) (t.P.code x) (h.code x))
        (star 0) (u.code x) := by
  rw [←run t b h x]
  exact (t.action b h).outputWords t.A.S u x

theorem serve (t : Task E r l) (h : Value t.algebra)
    (u : Value t.A.input) (x : X) :
    (t.response h u).code x = (p t x).useMethod l
      (t.A.S.code x) (t.P.code x) (h.code x) (star 0) (u.code x) := by
  have key : (fun a => (t.tail).code (x,a)) =
      (p t x).cell l (t.A.S.code x) (t.P.code x) (star 0) :=
    funext fun a => Alignment.method (t.up t.A.input) t.A.input.var (x,a)
  unfold Write.Params.useMethod
  rw [←key]
  rfl

theorem left (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (u : Value t.A.input) (x : X) :
    (t.result b h u).code x = (p t x).betaL l (t.A.S.code x)
      (t.P.code x) (h.code x) (star 0) (u.code x) := by
  unfold Write.Params.betaL Write.Params.reduceAt
  rw [←run t b h x]
  rfl

private theorem callWord {i j : Nat} (A : TypeAt E i) (B : TypeAt E j)
    (h : Value (A.arrow B)) (a : Value A) (x : X) :
    (A.call B h a).code x = val (A.code x) (B.code x) (h.code x) (a.code x) := rfl

theorem right (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (u : Value t.A.input) (x : X) :
    (t.expected b h u).code x = (p t x).betaR l (t.A.S.code x)
      (t.P.code x) (h.code x) (star 0) (u.code x) := by
  have e : (t.m.hyp t.A.S u).code x =
      (p t x).hypotheses l ((p t x).family (t.A.S.code x))
        ((p t x).out (t.A.S.code x)) (t.A.S.code x) (t.P.code x) (star 0) (u.code x) := rfl
  have d : (t.m.atData (t.A.make u)).code x =
      (p t x).conclude l (t.A.S.code x) (t.P.code x) (star 0) (u.code x) := rfl
  unfold Task.expected
  refine (callWord (t.m.hyp t.A.S u) (t.m.atData (t.A.make u))
    (t.response h u) (t.recovered b h u) x).trans ?_
  rw [e,d,serve,act]
  rfl

end Annotated.Alignment.PlainRule

end

section
set_option maxHeartbeats 500000
namespace Annotated.Alignment.PlainRule
open GeneralIIR.Builder Plain Write

variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} {l : Nat}

theorem linelhs (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (u : Term) : (t.line b).lhs.code ((x,h),u) =
    (p t x).betaL l (t.A.S.code x) (t.P.code x) h (star 0) u := by
  let c := t.up t.algebra
  let B := c.A.input
  let s := B.drop.asBridge
  let j := c.liftMethod s t.seeded
  let d := c.up B
  exact left d b j B.var ((x,h),u)

theorem linerhs (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (u : Term) : (t.line b).rhs.code ((x,h),u) =
    (p t x).betaR l (t.A.S.code x) (t.P.code x) h (star 0) u := by
  let c := t.up t.algebra
  let B := c.A.input
  let s := B.drop.asBridge
  let j := c.liftMethod s t.seeded
  let d := c.up B
  exact right d b j B.var ((x,h),u)

theorem linety (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (u : Term) : (t.line b).ty.code ((x,h),u) =
    (p t x).conclude l (t.A.S.code x) (t.P.code x) (star 0) u := by
  rfl

end Annotated.Alignment.PlainRule

end

section
set_option maxHeartbeats 400000
namespace Annotated.Alignment.PlainRule
open GeneralIIR.Builder Plain Write
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y}
  {r : Rank} {l : Nat}

theorem rendered (d : Task F r l) (b : Includes J Elimination) (a : Bridge E F)
    (w : ((d.law b).over a).holds) (m : Value (d.algebra.over a))
    (x : Value (d.A.input.over a)) {d₀} (v : H d₀) :
    GeneralIIR.Section.EqAt (E.site d₀ v)
      (fun y => (p d (a.fn y)).betaL l (d.A.S.code (a.fn y)) (d.P.code (a.fn y))
        (m.code y) (star 0) (x.code y))
      (fun y => (p d (a.fn y)).betaR l (d.A.S.code (a.fn y)) (d.P.code (a.fn y))
        (m.code y) (star 0) (x.code y))
      (fun y => (p d (a.fn y)).conclude l (d.A.S.code (a.fn y)) (d.P.code (a.fn y))
        (star 0) (x.code y)) := by
  rw [←funext (fun y => linelhs d b (a.fn y) (m.code y) (x.code y)),
      ←funext (fun y => linerhs d b (a.fn y) (m.code y) (x.code y)),
      ←funext (fun y => linety d b (a.fn y) (m.code y) (x.code y))]
  exact d.select b a w m x v

theorem reduce (t : Task E r l) (b : Includes H Elimination) (h : Includes H Complete)
    (m : Value t.algebra) (x : Value t.A.input) {d₀} (v : H d₀) :
    GeneralIIR.Section.EqAt (E.site d₀ v)
      (fun y => (p t y).betaL l (t.A.S.code y) (t.P.code y)
        (m.code y) (star 0) (x.code y))
      (fun y => (p t y).betaR l (t.A.S.code y) (t.P.code y)
        (m.code y) (star 0) (x.code y))
      (fun y => (p t y).conclude l (t.A.S.code y) (t.P.code y)
        (star 0) (x.code y)) := by
  let d := subject r l
  let u := t.fills b
  let m' := m.retype (d.algebra.over u) (fun y => (d.across u y).symm)
  intro Γ y e
  exact rendered d id u (t.openFinal b h) m' x v e

end Annotated.Alignment.PlainRule

end

section
set_option maxHeartbeats 500000
namespace Annotated.Alignment.IndexedRule
open GeneralIIR.Builder Indexed Write

variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} {l : Nat}

theorem linelhs (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (z : Term) (u : Term) : (t.line b).lhs.code (((x,h),z),u) =
    (q t x).betaL l (t.A.S.code x) (t.P.code x) h z u := by
  let a := t.up t.algebra
  let I := a.A.p.I
  let c := a.up I
  let g := a.liftMethod I.drop.asBridge t.seeded
  let B := c.A.input I.var
  let s := B.drop.asBridge
  let j := c.liftMethod s g
  let d := c.up B
  let k := I.var.pull B.drop
  exact left d b j k B.var (((x,h),z),u)

theorem linerhs (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (z : Term) (u : Term) : (t.line b).rhs.code (((x,h),z),u) =
    (q t x).betaR l (t.A.S.code x) (t.P.code x) h z u := by
  let a := t.up t.algebra
  let I := a.A.p.I
  let c := a.up I
  let g := a.liftMethod I.drop.asBridge t.seeded
  let B := c.A.input I.var
  let s := B.drop.asBridge
  let j := c.liftMethod s g
  let d := c.up B
  let k := I.var.pull B.drop
  exact right d b j k B.var (((x,h),z),u)

theorem linety (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (z : Term) (u : Term) : (t.line b).ty.code (((x,h),z),u) =
    (q t x).conclude l (t.A.S.code x) (t.P.code x) z u := by
  let a := t.up t.algebra
  let I := a.A.p.I
  let c := a.up I
  let B := c.A.input I.var
  let s := B.drop.asBridge
  let d := c.up B
  let k := I.var.pull B.drop
  show (d.m.atData k (d.A.make k B.var)).code (((x,h),z),u) = _
  rw [d.m.testWords k _ (((x,h),z),u)]
  have e := ctor d k B.var (((x,h),z),u)
  rw [e]
  rfl

end Annotated.Alignment.IndexedRule

end

set_option maxHeartbeats 400000
namespace Annotated.Alignment.IndexedRule
open GeneralIIR.Builder Indexed Write
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y}
  {r : Rank} {l : Nat}

theorem rendered (d : Task F r l) (b : Includes J Elimination) (a : Bridge E F)
    (w : ((d.law b).over a).holds) (m : Value (d.algebra.over a))
    (z : Value (d.A.p.I.over a)) (x : Value ((d.over a).A.input z)) {d₀} (v : H d₀) :
    GeneralIIR.Section.EqAt (E.site d₀ v)
      (fun y => (q d (a.fn y)).betaL l (d.A.S.code (a.fn y)) (d.P.code (a.fn y))
        (m.code y) (z.code y) (x.code y))
      (fun y => (q d (a.fn y)).betaR l (d.A.S.code (a.fn y)) (d.P.code (a.fn y))
        (m.code y) (z.code y) (x.code y))
      (fun y => (q d (a.fn y)).conclude l (d.A.S.code (a.fn y)) (d.P.code (a.fn y))
        (z.code y) (x.code y)) := by
  rw [←funext (fun y => linelhs d b (a.fn y) (m.code y) (z.code y) (x.code y)),
      ←funext (fun y => linerhs d b (a.fn y) (m.code y) (z.code y) (x.code y)),
      ←funext (fun y => linety d b (a.fn y) (m.code y) (z.code y) (x.code y))]
  exact d.select b a w m z x v

theorem reduce (t : Task E r l) (b : Includes H Elimination) (h : Includes H Complete)
    (m : Value t.algebra) (z : Value t.A.p.I) (x : Value (t.A.input z)) {d₀} (v : H d₀) :
    GeneralIIR.Section.EqAt (E.site d₀ v)
      (fun y => (q t y).betaL l (t.A.S.code y) (t.P.code y)
        (m.code y) (z.code y) (x.code y))
      (fun y => (q t y).betaR l (t.A.S.code y) (t.P.code y)
        (m.code y) (z.code y) (x.code y))
      (fun y => (q t y).conclude l (t.A.S.code y) (t.P.code y)
        (z.code y) (x.code y)) := by
  let d := subject r l
  let u := t.fills b
  let m' := m.retype (d.algebra.over u) (fun y => (d.across u y).symm)
  intro Γ y e
  exact rendered d id u (t.openFinal b h) m' z x v e

end Annotated.Alignment.IndexedRule
