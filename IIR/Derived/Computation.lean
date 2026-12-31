module

public import IIR.Constructors.OrdinaryReduction
public import IIR.Derived.TotalSpace

@[expose] public section

set_option autoImplicit false

section
/-! Motive, IH, induction and its value at one point. All levels are
object levels. Neutral signatures are evaluated by the same folds. -/
namespace Annotated.Write.Params
open GeneralIIR.Builder
variable (p : Params)

def predType (l : Nat) (X : Term) := p.bindIx fun z => p.item X z ⟶ U l

def predicate (l : Nat) (X P z : Term) :=
  p.atIx (fun y => p.item X y ⟶ U l) P z

def resultAt (l : Nat) (X P z n : Term) := val (p.item X z) (U l) (p.predicate l X P z) n

def sectionAt (l : Nat) (X P z : Term) := pi (p.item X z) (p.resultAt l X P z)
def sectionType (l : Nat) (X P : Term) := p.bindIx (p.sectionAt l X P)

def point (l : Nat) (X P g z n : Term) :=
  app (p.item X z) (p.resultAt l X P z) (p.atIx (p.sectionAt l X P) g z) n

def branchIH (l : Nat) (X P A idx f : Term) :=
  pi A fun a => p.resultAt l X P (val A p.I idx a) (p.child X A idx f a)

def IH (l : Nat) (X v S P : Term) : Term := match p.r.shape with
  | .plain =>
    let m := Plain.Pred.sample ⟨p.r.i,p.r.j⟩ l
    ((m.up m.q.sig).IH m.q.sig.var).code ((((((),p.O),X),v),P),S)
  | .indexed k =>
    let m := Indexed.Pred.sample ⟨p.r.i,p.r.j,k⟩ l
    ((m.up m.q.sig).IH m.q.sig.var).code (((((((),p.I),p.O),X),v),P),S)

def hypotheses (l : Nat) (X v S P z t : Term) :=
  let W := U (p.r.ih l)
  let H := p.atIx (fun y => p.shapeType X v S y ⟶ W) (p.IH l X v S P) z
  val (p.shapeType X v S z) W H t

def cell (l : Nat) (S P z t : Term) :=
  p.hypotheses l (p.family S) (p.out S) S P z t ⟶
    p.resultAt l (p.family S) P z (p.intro S z t)

def course (l : Nat) (S P z : Term) := pi (p.input S z) (p.cell l S P z)
def algebra (l : Nat) (S P : Term) := p.bindIx (p.course l S P)
def induction (l : Nat) (S P : Term) :=
  p.algebra l S P ⟶ p.sectionType l (p.family S) P
def predicateStep (l : Nat) (S : Term) := pi (p.predType l (p.family S)) (p.induction l S)
def elimType (l : Nat) := pi p.sig (p.predicateStep l)

def elim (l : Nat) (S P h : Term) :=
  let c := p.tag (.elim p.r l) (fun w => w.elimType l)
  let d := app p.sig (p.predicateStep l) c S
  let f := app (p.predType l (p.family S)) (p.induction l S) d P
  val (p.algebra l S P) (p.sectionType l (p.family S) P) f h

def reduceAt (l : Nat) (S P h z n : Term) :=
  p.point l (p.family S) P (p.elim l S P h) z n

end Annotated.Write.Params

namespace Annotated.Script
open Write
variable {X : Type}

def required (r : IIR.Levels) (l : Nat) (I O S P z f : Obj X) : Obj X :=
  fun x => let p := spec r I O x
           p.hypotheses l (p.family (S x)) (p.out (S x)) (S x) (P x) (z x) (f x)
def conclude (r : IIR.Levels) (l : Nat) (I O S P z f : Obj X) : Obj X :=
  fun x => let p := spec r I O x
           p.resultAt l (p.family (S x)) (P x) (z x) (p.intro (S x) (z x) (f x))
def provesStep (r : IIR.Levels) (l : Nat) (I O S P : Obj X) : Obj X :=
  fun x => (spec r I O x).algebra l (S x) (P x)
def byInduction (r : IIR.Levels) (l : Nat) (I O S P g : Obj X) : Obj X :=
  fun x => (spec r I O x).elim l (S x) (P x) (g x)
end Annotated.Script

end

/-! Motives and their open sections, including the application to each
member of an arbitrary recursive field. -/
namespace Annotated.Script
open Write GeneralIIR.Builder
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P : Obj X} {Y : Type} {F : Base Y}

def property (r : IIR.Levels) (l : Nat) (I O T : Obj X) : Obj X :=
  fun x => (spec r I O x).predType l (T x)
def sections (r : IIR.Levels) (l : Nat) (I O T P : Obj X) : Obj X :=
  fun x => (spec r I O x).sectionType l (T x) (P x)
def premises (r : IIR.Levels) (l : Nat) (I O T P a u f : Obj X) : Obj X :=
  fun x => (spec r I O x).branchIH l (T x) (P x) (a x) (u x) (f x)
def claim (r : IIR.Levels) (l : Nat) (I O T P z f : Obj X) : Obj X :=
  fun x => (spec r I O x).resultAt l (T x) (P x) (z x) (f x)
def provide (r : IIR.Levels) (l : Nat) (I O T P g z f : Obj X) : Obj X :=
  fun x => (spec r I O x).point l (T x) (P x) (g x) (z x) (f x)
def mapped (r : IIR.Levels) (l : Nat) (I O T P g a u f : Obj X) : Obj X :=
  fun x =>
    let p := spec r I O x
    let i := val (a x) (I x) (u x)
    let w := p.child (T x) (a x) (u x) (f x)
    lam (a x) (fun b => p.resultAt l (T x) (P x) (i b) (w b))
      (fun b => p.point l (T x) (P x) (g x) (i b) (w b))

structure Motive (E : Base X) (r : IIR.Levels) (I O T v P : Obj X)
    (l : Nat) : Prop extends Decoder E r I O T v where
  pred : TermAt E P (property r l I O T)

theorem Decoder.propertyAt (p : Decoder E r I O T v) (l : Nat) (t : TermAt E z I) :
    Form E (fun x => ix r I r.data T z x ⟶ U l) (max r.data (l+1)) :=
  funSpace (p.fiber t) (univ E l)

theorem Decoder.propertyForm (p : Decoder E r I O T v) (l : Nat) :
    Form E (property r l I O T) (max r.data (l+1)) := by
  rcases r with ⟨_|k,i,j⟩
  · exact funSpace p.carrier (univ E l)
  · exact (makePi p.ty ((p.pull p.ty.drop).propertyAt l p.ty.var)).level
      (by simp [ixLevel,IIR.Levels.data]; omega)

namespace Motive
variable (p : Motive E r I O T v P l)
include p

theorem pull {m : Y → X} (e : Arrow F E m) :
    Motive F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) (P ∘ m) l :=
  ⟨p.toDecoder.pull e,p.pred.pull e⟩

theorem readAt (t : TermAt E z I) :
    TermAt E (fun x => (spec r I O x).predicate l (T x) (P x) (z x))
      (fun x => ix r I r.data T z x ⟶ U l) := by
  rcases r with ⟨_|k,i,j⟩
  · exact p.pred
  · exact applyTerm p.ty ((p.toDecoder.pull p.ty.drop).propertyAt l p.ty.var) p.pred t

theorem test (t : TermAt E z I) (s : TermAt E f (ix r I r.data T z)) :
    Form E (claim r l I O T P z f) l :=
  mapType (p.fiber t) (p.readAt t) s

theorem over (t : TermAt E z I) :
    Form E (fun x => (spec r I O x).sectionAt l (T x) (P x) (z x)) (max r.data l) :=
  makePi (p.fiber t) ((p.pull (p.fiber t).drop).test (t.pull (p.fiber t).drop) (p.fiber t).var)

theorem sectionSpace : Form E (sections r l I O T P) (max r.data l) := by
  rcases r with ⟨_|k,i,j⟩
  · let b : Form E T i := p.carrier
    exact makePi b (mapType (b.wk b.drop) (p.pred.pull b.drop) b.var)
  · exact (makePi p.ty ((p.pull p.ty.drop).over p.ty.var)).level
      (by simp [ixLevel,IIR.Levels.data]; omega)

theorem get (h : TermAt E g (sections r l I O T P)) (t : TermAt E z I)
    (s : TermAt E f (ix r I r.data T z)) :
    TermAt E (provide r l I O T P g z f) (claim r l I O T P z f) := by
  have v : TermAt E (fun x => (spec r I O x).atIx
      ((spec r I O x).sectionAt l (T x) (P x)) (g x) (z x))
      (fun x => (spec r I O x).sectionAt l (T x) (P x) (z x)) := by
    rcases r with ⟨_|k,i,j⟩
    · exact h
    · exact applyTerm p.ty ((p.pull p.ty.drop).over p.ty.var) h t
  let b := p.fiber t
  exact applyTerm b ((p.pull b.drop).test (t.pull b.drop) b.var) v s

theorem eachBranch (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (c : TermAt E f (branches r I T a u)) :
    Form E (premises r l I O T P a u f) (r.ih l) := by
  let d := p.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  let s := d.child (h.wk h.drop) (m.pull h.drop) (c.pull h.drop) h.var
  exact makePi h (d.test i s)

theorem applyBranches (g₀ : TermAt E g (sections r l I O T P))
    (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (c : TermAt E f (branches r I T a u)) :
    TermAt E (mapped r l I O T P g a u f) (premises r l I O T P a u f) := by
  let d := p.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  let s := d.child (h.wk h.drop) (m.pull h.drop) (c.pull h.drop) h.var
  exact lambda h (d.test i s) (d.get (g₀.pull h.drop) i s)

end Motive

variable [WithIR]

def Motive.unmarked (p : Motive E ⟨.plain,i,j⟩ I O T v P l) : Plain.Pred (Fixed.site E) ⟨i,j⟩ l :=
  ⟨p.toDecoder.unmarked,Fixed.tm (p.propertyForm l) p.pred⟩

def Motive.labelled (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l) : Indexed.Pred (Fixed.site E) ⟨i,j,k⟩ l :=
  ⟨p.toDecoder.labelled,Fixed.tm (makePi p.ty ((p.toDecoder.pull p.ty.drop).propertyAt l p.ty.var)) p.pred⟩

end Annotated.Script

/-! Dependent elimination on the two nonterminal payloads. -/
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}

def firstOf (r : IIR.Levels) (I O T v a S z f : Obj X) : Obj X :=
  fun x => ((spec r I O x).normalPair (T x) (v x) (a x) (S x) (z x)).fst (f x)
def restOf (r : IIR.Levels) (I O T v a S z f : Obj X) : Obj X :=
  fun x => ((spec r I O x).normalPair (T x) (v x) (a x) (S x) (z x)).snd (f x)
def children (r : IIR.Levels) (I O T v a u S z f : Obj X) : Obj X :=
  fun x => ((spec r I O x).recPair (T x) (v x) (a x) (u x) (S x) (z x)).fst (f x)
def remains (r : IIR.Levels) (I O T v a u S z f : Obj X) : Obj X :=
  fun x => ((spec r I O x).recPair (T x) (v x) (a x) (u x) (S x) (z x)).snd (f x)

variable [WithIR] (p : Decoder E r I O T v) (h : Form E a r.i) (q : TermAt E z I)
include p h q

theorem Decoder.argParts (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    TermAt E (firstOf r I O T v a S z f) a ∧
    TermAt E (restOf r I O T v a S z f)
      (shapeAt r I O T v (fun x => val (a x) (sigTy r I O x) (S x) (firstOf r I O T v a S z f x)) z) := by
  let d := p.pull h.drop
  let k := use (h.wk h.drop) d.sig (s.pull h.drop) h.var
  let b := d.payload k (q.pull h.drop)
  let m := chooseType h b
  let c := t.conv (p.argEq h s q)
  let x := proj₁ h m c
  exact ⟨x,(proj₂ h m c).conv (letType h b x)⟩

theorem Decoder.recParts (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    TermAt E (children r I O T v a u S z f) (branches r I T a u) ∧
    TermAt E (remains r I O T v a u S z f)
      (shapeAt r I O T v (fun x => val (branchOut r I O a u x) (sigTy r I O x) (S x)
        (decoded r I O T v a u (children r I O T v a u S z f) x)) z) := by
  let l := p.fields h m
  let d := p.pull l.drop
  let os := d.values (h.wk l.drop) (m.pull l.drop) l.var
  let k := use ((p.results h m).wk l.drop) d.sig (s.pull l.drop) os
  let b := d.payload k (q.pull l.drop)
  let j := chooseType l b
  let c := t.conv (p.recEq h m s q)
  let x := proj₁ l j c
  exact ⟨x,(proj₂ l j c).conv (letType l b x)⟩

end Annotated.Script

/-! Open hypotheses in an arbitrary marked family, decoder and motive. -/
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}

def IHAt (r : IIR.Levels) (l : Nat) (I O T v P S z f : Obj X) : Obj X :=
  fun x => (spec r I O x).hypotheses l (T x) (v x) (S x) (P x) (z x) (f x)
def furtherIH (r : IIR.Levels) (l : Nat) (I O T v P a u S z f : Obj X) : Obj X :=
  let k := children r I O T v a u S z f
  let y := remains r I O T v a u S z f
  IHAt r l I O T v P (fun x => val (branchOut r I O a u x) (sigTy r I O x) (S x)
    (decoded r I O T v a u k x)) z y

namespace Motive
variable [WithIR] (p : Motive E r I O T v P l)
include p

theorem ihForm (s : TermAt E S (sigTy r I O)) (q : TermAt E z I)
    (t : TermAt E f (shapeAt r I O T v S z)) :
    Form E (IHAt r l I O T v P S z f) (r.ih l) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.formed (p.unmarked.hyp (Fixed.tm p.sig s) (Fixed.tm (p.payload s q) t))
  · exact Fixed.formed (p.labelled.hyp (Fixed.tm p.sig s) (Fixed.tm p.ty q) (Fixed.tm (p.payload s q) t))

variable (q : TermAt E z I)
include q

theorem ihEnd (s : TermAt E y I) (o : TermAt E w (ix r I r.j O y))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (w x)) z)) :
    Same E (IHAt r l I O T v P (fun x => (spec r I O x).stop (y x) (w x)) z f)
      (fun _ => unit (r.ih l)) (r.ih l) := by
  let b := p.payload (p.stop s o) q
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.equalType (p.unmarked.hypEnd (Fixed.tm (p.output s) o) (Fixed.tm b t))
  · exact Fixed.equalType (p.labelled.hypEnd (Fixed.tm p.ty s) (Fixed.tm (p.output s) o)
      (Fixed.tm p.ty q) (Fixed.tm b t))

end Motive
end Annotated.Script

/-! The algebra of a marked elimination and its application. -/
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
variable {Y : Type} {F : Base Y}

structure Induction (E : Base X) (r : IIR.Levels) (I O S P : Obj X) (l : Nat) : Prop
    extends Motive E r I O (atFamily r I O S) (atOutput r I O S) P l where
  signature : TermAt E S (sigTy r I O)

def support (r : IIR.Levels) (l : Nat) (I O S P z f : Obj X) : Obj X :=
  fun x => (spec r I O x).cell l (S x) (P x) (z x) (f x)
def inductiveCase (r : IIR.Levels) (l : Nat) (I O S P z : Obj X) : Obj X :=
  fun x => (spec r I O x).course l (S x) (P x) (z x)
def serves (r : IIR.Levels) (l : Nat) (I O S P g z f : Obj X) : Obj X :=
  fun x =>
    let p := spec r I O x
    app (p.input (S x) (z x)) (p.cell l (S x) (P x) (z x))
      (p.atIx (p.course l (S x) (P x)) (g x) (z x)) (f x)

theorem Scheme.byMotive [WithData] (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E P (property r l I O (atFamily r I O S))) :
    Induction E r I O S P l := ⟨⟨p.decoder s,t⟩,s⟩

namespace Induction
variable (p : Induction E r I O S P l)
include p

theorem pull {m : Y → X} (u : Arrow F E m) :
    Induction F r (I ∘ m) (O ∘ m) (S ∘ m) (P ∘ m) l :=
  ⟨p.toMotive.pull u,p.signature.pull u⟩

variable [WithConstructors]

theorem methodType (t : TermAt E z I) (b : TermAt E f (incoming r I O S z)) :
    Form E (support r l I O S P z f) (r.ih l) := by
  let h := p.ihForm p.signature t b
  let w := p.test t (p.intro p.signature t b)
  exact (funSpace h w).level (Nat.max_eq_left (Nat.le_max_right ..))

theorem caseType (t : TermAt E z I) :
    Form E (inductiveCase r l I O S P z) (max r.data (r.ih l)) := by
  let h := p.input p.signature t
  exact makePi h ((p.pull h.drop).methodType (t.pull h.drop) h.var)

theorem algebraType : Form E (provesStep r l I O S P) (max r.data (r.ih l)) := by
  rcases r with ⟨_|k,i,j⟩
  · have h := p.skip rfl
    subst I
    exact p.caseType (sole E 0)
  · exact (makePi p.ty ((p.pull p.ty.drop).caseType p.ty.var)).level
      (by simp [ixLevel,IIR.Levels.data];omega)

theorem atCase (s : TermAt E g (provesStep r l I O S P)) (t : TermAt E z I) :
    TermAt E (fun x => let u := spec r I O x
                       u.atIx (u.course l (S x) (P x)) (g x) (z x))
      (inductiveCase r l I O S P z) := by
  rcases r with ⟨_|k,i,j⟩
  · exact s
  · exact applyTerm p.ty ((p.pull p.ty.drop).caseType p.ty.var) s t

theorem step (k : TermAt E g (provesStep r l I O S P))
    (t : TermAt E z I) (b : TermAt E f (incoming r I O S z))
    (ih : TermAt E w (required r l I O S P z f)) :
    TermAt E (call (required r l I O S P z f) (conclude r l I O S P z f)
      (serves r l I O S P g z f) w) (conclude r l I O S P z f) := by
  let h := p.input p.signature t
  let n := applyTerm h ((p.pull h.drop).methodType (t.pull h.drop) h.var) (p.atCase k t) b
  exact use (p.ihForm p.signature t b) (p.test t (p.intro p.signature t b)) n ih

end Induction
end Annotated.Script

namespace Annotated.Alignment
open GeneralIIR.Builder Write Script
variable {X : Type} [Book] {E : Base X} {I O : Obj X} {H : Requirement}
  {i j k l : Nat}

theorem renderPlain (p : Scheme E ⟨.plain,i,j⟩ I O) (u : Includes Fixed.atTable H)
    (b : TypeAt (Plain.scope H ⟨i,j⟩) l) (s : IIR.Symbol)
    (h : Includes Fixed.atTable ((Plain.outer H ⟨i,j⟩ b).row s))
    (F : Write.Params → Term)
    (e : ∀ O, b.code ((),O) = F ⟨⟨.plain,i,j⟩,unit 0,O⟩)
    (z : ∀ x, b.code ((),O x) = F (spec ⟨.plain,i,j⟩ I O x)) :
    TermAt E (fun x => (spec ⟨.plain,i,j⟩ I O x).tag s F)
      (fun x => F (spec ⟨.plain,i,j⟩ I O x)) := by
  let f := Fixed.typed (p.unmarked.use u b s h)
  change TermAt E (fun x => app (U j) (fun v => b.code ((),v)) (C s) (O x))
    (fun x => b.code ((),O x)) at f
  rw [show (fun x => b.code ((),O x)) = _ from funext z] at f
  rw [funext e] at f
  exact f

theorem renderIndexed (p : Scheme E ⟨.indexed k,i,j⟩ I O) (u : Includes Fixed.atTable H)
    (b : TypeAt (Indexed.scope H ⟨i,j,k⟩) l) (s : IIR.Symbol)
    (h : Includes Fixed.atTable ((Indexed.outer H ⟨i,j,k⟩ b).row s))
    (F : Write.Params → Term)
    (e : ∀ I O, b.code (((),I),O) = F ⟨⟨.indexed k,i,j⟩,I,O⟩) :
    TermAt E (fun x => (spec ⟨.indexed k,i,j⟩ I O x).tag s F)
      (fun x => F (spec ⟨.indexed k,i,j⟩ I O x)) := by
  let f := Fixed.typed (p.labelled.use u b s h)
  let g := fun a o => b.code (((),a),o)
  have key : g = fun a o => F ⟨⟨.indexed k,i,j⟩,a,o⟩ := funext fun a => funext (e a)
  change TermAt E (fun x => app (I x ⟶ U j) (g (I x))
    (app (U k) (fun a => pi (a ⟶ U j) (g a)) (C s) (I x)) (O x))
      (fun x => g (I x) (O x)) at f
  rw [key] at f
  exact f

end Annotated.Alignment

namespace Annotated.Alignment
open GeneralIIR.Builder Write

variable {H : Requirement} {X : Type} {E : Stage H X} {l i j : Nat}
theorem binder (A : TypeAt E i) (B : TypeAt A.bind j) (x : X) (f : Term → Term)
    (e : ∀ v, B.code (x,v) = f v) : (A.pi B).code x = pi (A.code x) f :=
  congrArg (pi (A.code x)) (funext e)

theorem arrows (A : TypeAt E i) (B : TypeAt E j) (x : X) :
    (A.arrow B).code x = (A.code x ⟶ B.code x) := rfl

theorem congrArg₂' (f : Term → Term → Term) {a b c d : Term} (h : a = c) (w : b = d) :
    f a b = f c d := h ▸ w ▸ rfl

section
open Plain
variable {r : Rank}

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

theorem plain (r : Rank) (l : Nat) (O : Term) :
    (decl r l).code ((),O) = (Write.Params.mk r.cfg (unit 0) O).elimType l := by
  apply binder
  intro S
  apply binder
  intro P
  exact body (duty r l) ((((),O),S),P)
end
end Annotated.Alignment

section
set_option maxHeartbeats 1200000
namespace Annotated.Alignment
open GeneralIIR.Builder Write Indexed

variable {H : Requirement} {X : Type} {E : Stage H X} {l : Nat} {r : Rank}

def q (t : Task E r l) (x : X) : Write.Params := ⟨r.cfg,t.A.p.I.code x,t.A.p.O.code x⟩

theorem hyp (t : Task E r l) (z : Value t.A.p.I) (v : Value (t.A.input z)) (x : X) :
    (t.m.hyp t.A.S z v).code x = (q t x).hypotheses l ((q t x).family (t.A.S.code x))
      ((q t x).out (t.A.S.code x)) (t.A.S.code x) (t.P.code x) (z.code x) (v.code x) := rfl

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

theorem indexed (r : Rank) (l : Nat) (I O : Term) :
    (decl r l).code (((),I),O) = (Write.Params.mk r.cfg I O).elimType l := by
  apply binder
  intro S
  apply binder
  intro P
  exact conclusion (duty r l) (((((),I),O),S),P)
end Annotated.Alignment

end

namespace Annotated
open GeneralIIR.Builder

class WithElim [Book] : Prop extends WithConstructors where
  plainElim : Plain.Elimination table
  indexedElim : Indexed.Elimination table

namespace Fixed
variable [Book] [WithElim]

theorem plainElim : Includes atTable Plain.Elimination := fun h => h.symm ▸ WithElim.plainElim
theorem indexedElim : Includes atTable Indexed.Elimination := fun h => h.symm ▸ WithElim.indexedElim
end Fixed

namespace Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}

variable [WithElim]

set_option maxHeartbeats 400000 in
theorem Scheme.elimHead (p : Scheme E r I O) (l : Nat) :
    TermAt E (fun x => (spec r I O x).tag (.elim r l) (fun w => w.elimType l))
      (fun x => (spec r I O x).elimType l) := by
  rcases r with ⟨_|k,i,j⟩
  · let h : Includes Fixed.atTable Plain.Outputs := fun a => (Fixed.plainElim a).toOutputs
    exact Alignment.renderPlain p h (Plain.decl ⟨i,j⟩ l) _
      (fun a => (Fixed.plainElim a).reduce ⟨i,j⟩ l) (fun w => w.elimType l)
      (Alignment.plain ⟨i,j⟩ l) (fun x => by rw [p.skip rfl];exact Alignment.plain ⟨i,j⟩ l (O x))
  · let h : Includes Fixed.atTable Indexed.Outputs := fun a => (Fixed.indexedElim a).toOutputs
    exact Alignment.renderIndexed p h (Indexed.decl ⟨i,j,k⟩ l) _
      (fun a => (Fixed.indexedElim a).reduce ⟨i,j,k⟩ l) (fun w => w.elimType l)
      (Alignment.indexed ⟨i,j,k⟩ l)

end Script
end Annotated

/-! A concrete implementation of all the script interfaces, and its
translation to the inductively generated annotated language. The one
meta-level choice picks witnesses for already checked formation rules. -/
namespace Annotated
open GeneralIIR

class WithComputation [Book] : Prop extends WithElim where
  plainRules : Builder.Plain.Complete table
  indexedRules : Builder.Indexed.Complete table

namespace Fixed
variable [Book] [WithComputation]
theorem complete : Builder.Includes atTable Builder.Plain.Complete :=
  fun h => h.symm ▸ WithComputation.plainRules
theorem allIndexed : Builder.Includes atTable Builder.Indexed.Complete :=
  fun h => h.symm ▸ WithComputation.indexedRules
end Fixed

namespace Model

@[instance_reducible] def book : Book := ⟨Builder.finished.display,Builder.basic.toOrdinary⟩

instance computations : @WithComputation book := by
  letI : Book := book
  exact {
    signatures := Builder.basic.toCore
    plain := Builder.basic.toReading
    indexed := Builder.general.toReading
    nonindexed := Builder.basic.toConstructors
    labelled := Builder.general.toConstructors
    plainElim := Builder.basic.toElimination
    indexedElim := Builder.general.toElimination
    plainRules := Builder.basic
    indexedRules := Builder.general }

abbrev Derives (A : Term) := ∃ t, Section.Check book.display (.has [] t A)
abbrev Formed (A : Term) := Section.Check book.display (.ty [] A 0)

theorem close {b : Section.Obj Unit} {A : Word}
    (h : Section.TermAt (Section.point book.display) b (Section.K A)) :
    Derives (A []) :=
  ⟨b () [], h.has (Γ := []) (x := ()) ⟨.empty⟩⟩

theorem closeType {A : Word}
    (h : Section.Form (Section.point book.display) (Section.K A) 0) :
    Formed (A []) :=
  h.has (Γ := []) (x := ()) ⟨.empty⟩

structure Question where
  goal : SetLogic.PR 2 → Term
  valid : ∀ q, Formed (goal q)
  compare : ∀ q, (goal q).erase = IIR.AccAll q

namespace Question
variable (m : Question)

noncomputable def language : Language where
  display := book.display
  legal := Builder.legal
  target q := ⟨_, Classical.choice (m.valid q)⟩

theorem standard : Standard m.language := ⟨Builder.faithful,m.compare⟩

theorem instanceAt (q : SetLogic.PR 2) : Derives (m.goal q) ↔ m.language.proves q :=
  ⟨fun ⟨t,⟨h⟩⟩ => ⟨⟨t,h⟩⟩,fun ⟨t⟩ => ⟨t.code,⟨t.formed⟩⟩⟩

theorem forget {q : SetLogic.PR 2} (h : Derives (m.goal q)) : IIR.Proves q :=
  m.standard.forget ((m.instanceAt q).mp h)

theorem upper {q : SetLogic.PR 2} (h : Derives (m.goal q)) :
    SetLogic.Provable IIR.RecursiveMahlo.external (SetLogic.PR.WF q) :=
  m.standard.upper ((m.instanceAt q).mp h)

end Question
end Model
end Annotated
