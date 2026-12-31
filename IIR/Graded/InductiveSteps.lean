module

public import IIR.Graded.RecursiveCalls

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
open GeneralIIR.Tight.Builder

class WithElim [Book] : Prop extends WithConstructors where
  plainElim : Plain.Elimination master
  indexedElim : Indexed.Elimination master

instance elimDefault [Book] : WithElim where
  plainElim := Plain.allElimination
  indexedElim := Indexed.allElimination

namespace Fixed
variable [Book] [WithElim]

theorem plainElim : Includes atTable Plain.Elimination := fun h => h.symm ▸ WithElim.plainElim
theorem indexedElim : Includes atTable Indexed.Elimination := fun h => h.symm ▸ WithElim.indexedElim
end Fixed

namespace Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}

variable [WithElim] [Span r] [Deep r.data] [Allowed r]

set_option maxHeartbeats 400000 in
theorem Scheme.elimHead (p : Scheme E r I O) (l : Nat) [Deep l] :
    TermAt E (fun x => (spec r I O x).tag (.elim r l) (fun w => w.elimType l))
      (fun x => (spec r I O x).elimType l) := by
  rcases r with ⟨_|k,i,j⟩
  · let h : Includes Fixed.atTable Plain.Outputs := fun a => (Fixed.plainElim a).toOutputs
    exact Annotated.Layered.Alignment.renderPlain p h (Plain.decl (nonIndex i j) l) _
      (fun a => (Fixed.plainElim a).reduce (nonIndex i j) l) (fun w => w.elimType l)
      (Annotated.RuleAlignment.plain (nonIndex i j) l) (fun x => by rw [p.skip rfl];exact Annotated.RuleAlignment.plain (nonIndex i j) l (O x))
  · let h : Includes Fixed.atTable Indexed.Outputs := fun a => (Fixed.indexedElim a).toOutputs
    exact Annotated.Layered.Alignment.renderIndexed p h (Indexed.decl (withIndex k i j) l) _
      (fun a => (Fixed.indexedElim a).reduce (withIndex k i j) l) (fun w => w.elimType l)
      (Annotated.RuleAlignment.indexed (withIndex k i j) l)

end Script

end Annotated.Layered

namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}

section
variable [WithElim] [Span r] [Deep r.data] [Allowed r] [Deep l]

theorem Scheme.induct (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (h : TermAt E P (property r l I O (atFamily r I O S))) :
    Form E (fun x => (spec r I O x).induction l (S x) (P x))
      (max (max r.data (r.ih l)) (max r.data l)) := by
  let d := p.byMotive s h
  exact funSpace d.algebraType d.sectionSpace

theorem Scheme.predicateStep (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) (l : Nat) [Deep l] :
    Form E (fun x => (spec r I O x).predicateStep l (S x))
      (max (max r.data (l+1)) (max (max r.data (r.ih l)) (max r.data l))) := by
  let h := (p.decoder s).propertyForm l
  exact makePi h ((p.pull h.drop).induct (s.pull h.drop) h.var)

theorem Induction.eliminate (p : Induction E r I O S P l)
    (k : TermAt E g (provesStep r l I O S P)) :
    TermAt E (byInduction r l I O S P g) (sections r l I O (atFamily r I O S) P) := by
  let q := p.toScheme
  let h := p.toDecoder.propertyForm l
  let d := applyTerm q.sig ((q.pull q.sig.drop).predicateStep q.sig.var l) (q.elimHead l) p.signature
  let a := applyTerm h ((q.pull h.drop).induct (p.signature.pull h.drop) h.var) d p.pred
  exact use p.algebraType p.sectionSpace a k

end

section
def mappedIH (r : IIR.Levels) (l : Nat) (I O T v P g S : Obj X) : Obj X :=
  fun x => (spec r I O x).mapIH l (T x) (v x) (S x) (P x) (g x)

def history (r : IIR.Levels) (l : Nat) (I O T v P g S z f : Obj X) : Obj X :=
  fun x => (spec r I O x).action l (T x) (v x) (S x) (P x) (g x) (z x) (f x)

def returned (r : IIR.Levels) (l : Nat) (I O S P g z f : Obj X) : Obj X :=
  history r l I O (atFamily r I O S) (atOutput r I O S) P (byInduction r l I O S P g) S z f

private theorem mapAs {e u w r : Obj X} (p : TermAt E e u) (x : e = w) (y : u = r) :
    TermAt E w r := by rw [←x,←y]; exact p

variable [WithIR]
open GeneralIIR.Tight.Builder

namespace Motive
def basicAction [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] [Deep l] (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.plain,i,j⟩ l I O T P)) :
    Plain.Action (Fixed.site E) (nonIndex i j) l :=
  ⟨p.unmarked,Fixed.tm p.sectionSpace c⟩

def fullAction [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] [Deep l] (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (c : TermAt E g (sections ⟨.indexed k,i,j⟩ l I O T P)) :
    Indexed.Action (Fixed.site E) (withIndex k i j) l :=
  ⟨p.labelled,(Fixed.tm p.sectionSpace c).retype _ (fun _ => rfl)⟩

set_option maxHeartbeats 2400000 in
theorem map [Span r] [Deep r.data] [Deep l] (p : Motive E r I O T v P l) (c : TermAt E g (sections r l I O T P))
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
    refine mapAs e ?_ (p.shown _ _ _)
    exact funext fun x => Annotated.RuleAlignment.IndexedRule.output (withIndex k i j) l
      (I x) (O x) (T x) (v x) (P x) (g x) (S x) (z x) (f x)

end Motive

end

end Annotated.Layered.Script

/-! A concrete implementation of all the script interfaces, and its
translation to the inductively generated annotated language. The one
meta-level choice picks witnesses for already checked formation rules. -/
namespace Annotated.Layered
open GeneralIIR.Tight

class WithComputation [Book] : Prop extends WithElim where
  plainRules : Builder.Plain.Complete Builder.master
  indexedRules : Builder.Indexed.Complete Builder.master

instance calculateDefault [Book] : WithComputation where
  plainRules := Builder.Plain.allComplete
  indexedRules := Builder.Indexed.allComplete

namespace Fixed
variable [Book] [WithComputation]
theorem complete : Builder.Includes atTable Builder.Plain.Complete :=
  fun h => h.symm ▸ WithComputation.plainRules
theorem allIndexed : Builder.Includes atTable Builder.Indexed.Complete :=
  fun h => h.symm ▸ WithComputation.indexedRules
end Fixed

end Annotated.Layered

section
set_option maxHeartbeats 400000

namespace Annotated.RuleAlignment.PlainRule
open GeneralIIR.Tight.Builder Plain Write
variable [room : GeneralIIR.Tight.Builder.Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y}
  {r : Rank} [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

theorem rendered (d : Task F r l) (b : Includes J Elimination) (a : Bridge E F)
    (w : ((d.law b).over a).holds) (m : Value (d.algebra.over a))
    (x : Value (d.A.input.over a)) {d₀} (v : H d₀) :
    GeneralIIR.Tight.Section.EqAt (E.site d₀ v)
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
    GeneralIIR.Tight.Section.EqAt (E.site d₀ v)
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

end Annotated.RuleAlignment.PlainRule

namespace Annotated.RuleAlignment.IndexedRule
open GeneralIIR.Tight.Builder Indexed Write
variable [room : GeneralIIR.Tight.Builder.Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y}
  {r : Rank} [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

theorem rendered (d : Task F r l) (b : Includes J Elimination) (a : Bridge E F)
    (w : ((d.law b).over a).holds) (m : Value (d.algebra.over a))
    (z : Value (d.A.p.I.over a)) (x : Value ((d.over a).A.input z)) {d₀} (v : H d₀) :
    GeneralIIR.Tight.Section.EqAt (E.site d₀ v)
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
    GeneralIIR.Tight.Section.EqAt (E.site d₀ v)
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

end Annotated.RuleAlignment.IndexedRule

end

/-! The eliminator judgment, with all application labels and the
argument to the recursive hypotheses retained. -/
namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Tight.Builder
variable [WithComputation]
namespace Induction

def task [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] [Deep l] [Allowed ⟨.plain,i,j⟩] (p : Induction E ⟨.plain,i,j⟩ I O S P l) :
    Plain.Task (Fixed.site E) (nonIndex i j) l :=
  ⟨p.construct p.signature,p.toMotive.unmarked.f⟩

def taskAt [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] [Deep l] [Allowed ⟨.indexed k,i,j⟩] (p : Induction E ⟨.indexed k,i,j⟩ I O S P l) :
    Indexed.Task (Fixed.site E) (withIndex k i j) l :=
  ⟨p.constructAt p.signature,p.toMotive.labelled.f⟩

set_option maxHeartbeats 400000 in
theorem compute [Span r] [Deep r.data] [Deep l] [Allowed r] (p : Induction E r I O S P l)
    (k : TermAt E g (provesStep r l I O S P))
    (t : TermAt E z I) (s : TermAt E f (incoming r I O S z)) :
    EqAt E
      (provide r l I O (atFamily r I O S) P (byInduction r l I O S P g)
        z (familyNode r I O S z f))
      (call (required r l I O S P z f) (conclude r l I O S P z f)
        (serves r l I O S P g z f) (returned r l I O S P g z f))
      (conclude r l I O S P z f) := by
  have a := p.eliminate k
  refine ⟨p.get a t (p.intro p.signature t s),p.step k t s (p.map a p.signature t s),?_⟩
  rcases r with ⟨_|n,i,j⟩
  · have e := p.skip rfl
    subst I
    let m := (Fixed.tm p.algebraType k).retype p.task.algebra
      (fun y => (Annotated.RuleAlignment.cases p.task y).symm)
    intro Γ y h
    exact Annotated.RuleAlignment.PlainRule.reduce p.task Fixed.plainElim Fixed.complete m
      (Fixed.tm (p.input p.signature t) s) rfl h
  · let m := (Fixed.tm p.algebraType k).retype p.taskAt.algebra
      (fun y => (Annotated.RuleAlignment.alg p.taskAt y).symm)
    intro Γ y h
    exact Annotated.RuleAlignment.IndexedRule.reduce p.taskAt Fixed.indexedElim Fixed.allIndexed m
      (Fixed.tm p.ty t) (Fixed.tm (p.input p.signature t) s) rfl h

end Induction
end Annotated.Layered.Script
