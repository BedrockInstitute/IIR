module

public import IIR.Tight.OrdinaryComputation

@[expose] public section

set_option autoImplicit false

namespace Annotated.RuleAlignment
open GeneralIIR.Tight.Builder Write

variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {l i j : Nat}
theorem binder (A : TypeAt E i) (B : TypeAt A.bind j) (x : X) (f : Term → Term)
    (e : ∀ v, B.code (x,v) = f v) : (A.pi B).code x = pi (A.code x) f :=
  congrArg (pi (A.code x)) (funext e)

theorem arrows (A : TypeAt E i) (B : TypeAt E j) (x : X) :
    (A.arrow B).code x = (A.code x ⟶ B.code x) := rfl

omit room in
theorem congrArg₂' (f : Term → Term → Term) {a b c d : Term} (h : a = c) (w : b = d) :
    f a b = f c d := h ▸ w ▸ rfl

end Annotated.RuleAlignment

namespace Annotated.RuleAlignment
open GeneralIIR.Tight.Builder Write Plain
variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} [Fits 0] [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

def p (t : Task E r l) (x : X) : Write.Params := ⟨r.cfg,unit 0,t.A.p.O.code x⟩

set_option maxHeartbeats 300000 in
theorem method (t : Task E r l) (v : Value t.A.input) (x : X) :
    (t.method v).code x = (p t x).cell l (t.A.S.code x) (t.P.code x) (star 0) (v.code x) := by
  unfold Task.method
  rw [arrows]
  apply congrArg₂' arrow <;> rfl

theorem cases (t : Task E r l) (x : X) :
    t.algebra.code x = (p t x).algebra l (t.A.S.code x) (t.P.code x) := by
  apply binder
  intro v
  exact method (t.up t.A.input) t.A.input.var (x,v)

theorem body (t : Task E r l) (x : X) :
    t.conclusion.code x = (p t x).induction l (t.A.S.code x) (t.P.code x) := by
  unfold Task.conclusion
  rw [arrows,cases]
  rfl

theorem plain (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] (O : Term) :
    (decl r l).code ((),O) = (Write.Params.mk r.cfg (unit 0) O).elimType l := by
  apply binder
  intro S
  apply binder
  intro P
  exact body (duty r l) ((((),O),S),P)
end Annotated.RuleAlignment

section
/-! Every label of the primitive application, including those underneath
binders, agrees with the script expression. -/
set_option maxHeartbeats 400000
namespace Annotated.RuleAlignment.PlainRule
open GeneralIIR.Tight.Builder Plain Write

variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} [Fits 0] [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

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

end Annotated.RuleAlignment.PlainRule

end

section
set_option maxHeartbeats 650000
namespace Annotated.RuleAlignment.PlainRule
open GeneralIIR.Tight.Builder Plain Write

variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} [Fits 0] [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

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
    funext fun a => RuleAlignment.method (t.up t.A.input) t.A.input.var (x,a)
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

omit [Fits 0] in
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

end Annotated.RuleAlignment.PlainRule

end

section
set_option maxHeartbeats 500000
namespace Annotated.RuleAlignment.PlainRule
open GeneralIIR.Tight.Builder Plain Write

variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} [Fits 0] [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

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

end Annotated.RuleAlignment.PlainRule

end

namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds GeneralIIR.Tight.Builder
namespace Builder.Plain
variable [room : Panel] [Fits 0]

def Rank.original (r : Rank) : GeneralIIR.Builder.Plain.Rank := ⟨r.i,r.j⟩

set_option maxHeartbeats 1900000 in
theorem innermost (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    Agrees ((GeneralIIR.Builder.Plain.subject r.original l).line id) ((subject r l).line id) := by
  constructor
  · funext x
    obtain ⟨⟨y,h⟩,u⟩ := x
    exact (Annotated.Alignment.PlainRule.linety (GeneralIIR.Builder.Plain.subject r.original l) id y h u).trans
      (Annotated.RuleAlignment.PlainRule.linety (subject r l) id y h u).symm
  · funext x
    obtain ⟨⟨y,h⟩,u⟩ := x
    exact (Annotated.Alignment.PlainRule.linelhs (GeneralIIR.Builder.Plain.subject r.original l) id y h u).trans
      (Annotated.RuleAlignment.PlainRule.linelhs (subject r l) id y h u).symm
  · funext x
    obtain ⟨⟨y,h⟩,u⟩ := x
    exact (Annotated.Alignment.PlainRule.linerhs (GeneralIIR.Builder.Plain.subject r.original l) id y h u).trans
      (Annotated.RuleAlignment.PlainRule.linerhs (subject r l) id y h u).symm

set_option maxHeartbeats 1900000 in
theorem outermost (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    Agrees (GeneralIIR.Builder.Plain.finalLaw r.original l) (finalLaw r l) := by
  apply link
  · rfl
  apply link
  · rfl
  apply link
  · rfl
  apply link
  · rfl
  apply link
  · rfl
  exact innermost r l

theorem allComplete : Complete master where
  toElimination := allElimination
  compute r _ _ l _ _ := toClaim (outermost r l) (GeneralIIR.Builder.basic.compute r.original l) (payElim (topBound r) l)

theorem computeAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    reduces (Builder.frame master) (.elim r.cfg l) :=
  (finalLaw r l).verify allElimination (allComplete.compute r l)

end Builder.Plain
end GeneralIIR.Tight

section
set_option maxHeartbeats 1200000
namespace Annotated.RuleAlignment
open GeneralIIR.Tight.Builder Write Indexed

variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} [Fits 0] [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

def q (t : Task E r l) (x : X) : Write.Params := ⟨r.cfg,t.A.p.I.code x,t.A.p.O.code x⟩

omit [Fits 0] [Permit r.cfg] in
theorem spellHyp (I O A f P S z v : Term) :
    (DecoderData.mk (r := r) I O A f).hyp l P S z v =
    (Write.Params.mk r.cfg I O).hypotheses l A f S P z v := rfl

private theorem spellImp (t : Task E r l) (x : X) :
    t.A.q.ink x =
    DecoderData.mk (r := r) (t.A.p.I.code x) (t.A.p.O.code x)
      ((q t x).family (t.A.S.code x)) ((q t x).out (t.A.S.code x)) := by
  congr 1

theorem hyp (t : Task E r l) (z : Value t.A.p.I) (v : Value (t.A.input z)) (x : X) :
    (t.m.hyp t.A.S z v).code x = (q t x).hypotheses l ((q t x).family (t.A.S.code x))
      ((q t x).out (t.A.S.code x)) (t.A.S.code x) (t.P.code x) (z.code x) (v.code x) := by
  have h := t.m.hypWords t.A.S z v x
  change _ = (t.A.q.ink x).hyp l (t.P.code x) _ _ _ at h
  rw [spellImp t x,spellHyp] at h
  exact h

theorem ctor (t : Task E r l) (z : Value t.A.p.I) (v : Value (t.A.input z)) (x : X) :
    (t.A.make z v).code x = (q t x).intro (t.A.S.code x) (z.code x) (v.code x) := rfl

theorem entry (t : Task E r l) (z : Value t.A.p.I) (v : Value (t.A.input z)) (x : X) :
    (t.method z v).code x = (q t x).cell l (t.A.S.code x) (t.P.code x) (z.code x) (v.code x) := by
  unfold Task.method Write.Params.cell
  rw [arrows,hyp]
  apply congrArg
  change _ = (q t x).resultAt l _ _ _ _
  rw [← ctor t z v x]
  rfl

theorem course (t : Task E r l) (z : Value t.A.p.I) (x : X) :
    (t.course z).code x = (q t x).course l (t.A.S.code x) (t.P.code x) (z.code x) := by
  apply binder
  intro v
  exact entry (t.up (t.A.input z)) (z.pull (t.A.input z).drop) (t.A.input z).var (x,v)

theorem alg (t : Task E r l) (x : X) :
    t.algebra.code x = (q t x).algebra l (t.A.S.code x) (t.P.code x) := by
  apply binder
  intro z
  exact course (t.up t.A.p.I) t.A.p.I.var (x,z)

theorem conclusion (t : Task E r l) (x : X) :
    t.conclusion.code x = (q t x).induction l (t.A.S.code x) (t.P.code x) := by
  unfold Task.conclusion
  rw [arrows,alg]
  rfl

omit [Fits 0] in
theorem indexed (r : Rank) [Fits 0] [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] (I O : Term) :
    (decl r l).code (((),I),O) = (Write.Params.mk r.cfg I O).elimType l := by
  apply binder
  intro S
  apply binder
  intro P
  exact conclusion (duty r l) (((((),I),O),S),P)
end Annotated.RuleAlignment

end

section
/-! Every label of the primitive application, including those underneath
binders, agrees with the script expression. -/
set_option maxHeartbeats 400000
namespace Annotated.RuleAlignment.IndexedRule
open GeneralIIR.Tight.Builder Indexed Write

variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} [Fits 0] [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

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

end Annotated.RuleAlignment.IndexedRule

end

namespace Annotated.RuleAlignment.IndexedRule
open GeneralIIR.Tight.Builder Indexed Write
variable [room : GeneralIIR.Tight.Builder.Panel] [Fits 0]

set_option maxHeartbeats 840000 in
omit [Fits 0] in
theorem sameMatrix (r : Rank) (l : Nat) [Fits l] (a b P z s h : Term) :
    Methods.matrix r l a b P z s h =
    GeneralIIR.Builder.Indexed.Methods.matrix ⟨r.i,r.j,r.k⟩ l a b P z s h := rfl

set_option maxHeartbeats 1800000 in
theorem sameSection (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] [Fits (l+1)] (I O T v P g : Term) :
    (DecoderData.mk (r := r) I O T v).sectionFold l P g =
    (GeneralIIR.Builder.Indexed.DecoderData.mk (r := ⟨r.i,r.j,r.k⟩) I O T v).sectionFold l P g := by
  unfold DecoderData.sectionFold GeneralIIR.Builder.Indexed.DecoderData.sectionFold
  rw [Methods.spell,GeneralIIR.Builder.Indexed.Methods.spell,sameMatrix]
  congr 1 <;> rfl

end Annotated.RuleAlignment.IndexedRule
