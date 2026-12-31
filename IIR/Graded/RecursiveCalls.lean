module

public import IIR.Graded.Transport

@[expose] public section

set_option autoImplicit false

section
/-! Open recursive fields and their pointwise decoding. -/
namespace Annotated.Layered.Script
open Write

variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z : Obj X}

variable [Span r]
theorem Scheme.famAt [WithData] [Allowed r] (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) : Form E (familySlot r I O S z) r.data :=
  p.read (p.carrier s) t

theorem Decoder.serve (p : Decoder E r I O T v) (s : TermAt E z I)
    (t : TermAt E f (ix r I r.data T z)) :
    TermAt E (serve r I O T v z f) (ix r I r.j O z) :=
  use (p.fiber s) (p.output s) (p.inspect s) t

variable (c : Decoder E r I O T v) (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
include c h m

theorem Decoder.fields : Form E (branches r I T a u) r.data := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  exact (makePi h (d.fiber i)).level (fieldLevel _)

theorem Decoder.child (p : TermAt E f (branches r I T a u)) (t : TermAt E g a) :
    TermAt E (fun x => (spec r I O x).child (T x) (a x) (u x) (f x) (g x))
      (ix r I r.data T (fun x => val (a x) (I x) (u x) (g x))) := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  exact applyTerm h (d.fiber i) p t

theorem Decoder.values (p : TermAt E f (branches r I T a u)) :
    TermAt E (decoded r I O T v a u f) (branchOut r I O a u) := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  let z := d.child (h.wk h.drop) (m.pull h.drop) (p.pull h.drop) h.var
  exact lambda h (d.output i) (use (d.fiber i) (d.output i) (d.inspect i) z)

end Annotated.Layered.Script

end

section
namespace Annotated.Layered.Script
export Annotated.Script (forms shapeAt leaf incoming familyNode)
end Annotated.Layered.Script

/-! Supply both constructor declarations to scripts in open contexts. -/
namespace Annotated.Layered
open GeneralIIR.Tight.Builder

class WithConstructors [Book] : Prop extends WithData where
  nonindexed : Plain.Constructors master
  labelled : Indexed.Constructors master

instance constructorsDefault [Book] : WithConstructors where
  nonindexed := Plain.allBuilders
  labelled := Indexed.allBuilders

instance plainExtra [Book] (i j : Nat) [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] :
    GeneralIIR.Tight.Builder.Fits ((nonIndex i j).data+1) := ⟨Deep.height (n:=(IIR.Levels.data ⟨.plain,i,j⟩))⟩
instance indexedExtra [Book] (k i j : Nat) [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] :
    GeneralIIR.Tight.Builder.Fits ((withIndex k i j).data+1) := ⟨Deep.height (n:=(IIR.Levels.data ⟨.indexed k,i,j⟩))⟩

namespace Fixed
variable [Book] [WithConstructors]

theorem plainConstruct : Includes atTable Plain.Constructors := fun h => h.symm ▸ WithConstructors.nonindexed
theorem indexedConstruct : Includes atTable Indexed.Constructors := fun h => h.symm ▸ WithConstructors.labelled

end Fixed

namespace Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}

theorem Index.range [Span r] (h : Index E r I) : Form E (toFamily r I) (r.data+1) :=
  (h.family r.data).level (familyLevel r)

section
variable [WithIR]

def Decoder.unmarked [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] (d : Decoder E ⟨.plain,i,j⟩ I O T v) :
    Plain.Algebra (Fixed.site E) (nonIndex i j) :=
  ⟨⟨d.toScheme.unmarked,Fixed.tm d.range d.carrier⟩,Fixed.core,
    Fixed.tm (d.atRootType d.carrier) d.readout⟩

def Decoder.labelled [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] (d : Decoder E ⟨.indexed k,i,j⟩ I O T v) :
    Indexed.Algebra (Fixed.site E) (withIndex k i j) :=
  ⟨⟨d.toScheme.labelled,Fixed.tm (d.family (IIR.Levels.data ⟨.indexed k,i,j⟩)) d.carrier⟩,Fixed.core,
    Fixed.tm (makePi d.ty ((d.pull d.ty.drop).answer (d.carrier.pull d.ty.drop) d.ty.var)) d.readout⟩

variable [Span r] [Deep r.data]
theorem Decoder.forms (p : Decoder E r I O T v) (s : TermAt E S (sigTy r I O)) :
    TermAt E (Script.forms r I O T v S) (toFamily r I) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.pack (Fixed.tm p.sig s))
  · exact Fixed.typed (p.labelled.pack (Fixed.tm p.sig s))

theorem Decoder.payload (p : Decoder E r I O T v) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) : Form E (shapeAt r I O T v S z) r.data :=
  p.read (p.forms s) t

end

theorem Scheme.input [Span r] [Deep r.data] [Allowed r] [WithData] (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) : Form E (incoming r I O S z) r.data :=
  (p.decoder s).payload s t

section
variable [WithConstructors]

def Scheme.construct [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] [Allowed ⟨.plain,i,j⟩] (p : Scheme E ⟨.plain,i,j⟩ I O) (s : TermAt E S (sigTy ⟨.plain,i,j⟩ I O)) :
    Plain.Instance (Fixed.site E) (nonIndex i j) := ⟨p.unmarked,Fixed.plainConstruct,Fixed.tm p.sig s⟩

def Scheme.constructAt [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] [Allowed ⟨.indexed k,i,j⟩] (p : Scheme E ⟨.indexed k,i,j⟩ I O)
    (s : TermAt E S (sigTy ⟨.indexed k,i,j⟩ I O)) :
    Indexed.Instance (Fixed.site E) (withIndex k i j) := ⟨p.labelled,Fixed.indexedConstruct,Fixed.tm p.sig s⟩

set_option maxHeartbeats 720000 in
theorem Scheme.intro [Span r] [Deep r.data] [Allowed r] (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) (b : TermAt E f (incoming r I O S z)) :
    TermAt E (familyNode r I O S z f) (familySlot r I O S z) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed ((p.construct s).make (Fixed.tm (p.input s t) b))
  · exact Fixed.typed ((p.constructAt s).make (Fixed.tm p.ty t) (Fixed.tm (p.input s t) b))

end
end Script
end Annotated.Layered

end

section
/-! Three open reduction rules for E as paths of types. -/
namespace Annotated.Layered
open GeneralIIR.Tight.Builder

namespace Fixed
open _root_.Annotated.Layered.Script
theorem equalType [Book] {X : Type} {E : Base X} {i : Nat}
    {a b : TypeAt (site E) i} (e : a.Path b) : Same E a.code b.code i :=
  ⟨formed a, formed b, e rfl⟩
end Fixed

namespace Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable [Span r] [Deep r.data] [WithIR] (p : Decoder E r I O T v)
include p

theorem Decoder.endEq (j : TermAt E y I) (o : TermAt E f (ix r I r.j O y))
    (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (f x)) z)
      (leaf r I O y z) r.data := by
  rcases r with ⟨_|k,i,j₀⟩
  · exact Fixed.equalType (p.unmarked.inputEnd (Fixed.tm (p.output j) o))
  · exact Fixed.equalType (p.labelled.inputEnd (Fixed.tm p.ty j) (Fixed.tm (p.output j) o)
      (Fixed.tm p.ty s))

theorem Decoder.argEq (h : Form E a r.i)
    (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)
      (fun x => ((spec r I O x).normalPair (T x) (v x) (a x) (S x) (z x)).ty) r.data := by
  rcases r with ⟨_|k,i,j₀⟩
  · exact Fixed.equalType (p.unmarked.inputArg (Fixed.ty h) (Fixed.tm (funSpace h p.sig) t))
  · exact Fixed.equalType (p.labelled.inputArg (Fixed.ty h) (Fixed.tm (funSpace h p.sig) t)
      (Fixed.tm p.ty s))

theorem Decoder.recEq (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)
      (fun x => ((spec r I O x).recPair (T x) (v x) (a x) (u x) (S x) (z x)).ty) r.data := by
  rcases r with ⟨_|k,i,j₀⟩
  · exact Fixed.equalType (p.unmarked.inputRec (Fixed.ty h) (Fixed.tm (funSpace (p.results h g) p.sig) t))
  · exact Fixed.equalType (p.labelled.inputRec (Fixed.ty h) (Fixed.tm (funSpace h p.ty) g)
      (Fixed.tm (funSpace (p.results h g) p.sig) t) (Fixed.tm p.ty s))

end Script
end Annotated.Layered

end

section
/-! Motives and their open sections, including the application to each
member of an arbitrary recursive field. -/
namespace Annotated.Layered.Script
open Write
export Annotated.Script (required conclude provesStep byInduction)
open GeneralIIR.Tight.Builder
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

variable [Span r]
theorem Decoder.propertyAt (p : Decoder E r I O T v) (l : Nat) [Fits l] (t : TermAt E z I) :
    Form E (fun x => ix r I r.data T z x ⟶ U l) (max r.data (l+1)) :=
  funSpace (p.fiber t) (univ E l)

theorem Decoder.propertyForm (p : Decoder E r I O T v) (l : Nat) [Fits l] :
    Form E (property r l I O T) (max r.data (l+1)) := by
  rcases r with ⟨_|k,i,j⟩
  · exact funSpace p.carrier (univ E l)
  · exact (makePi p.ty ((p.pull p.ty.drop).propertyAt l p.ty.var)).level
      (by simp [ixLevel,IIR.Levels.data]; omega)

namespace Motive
variable (p : Motive E r I O T v P l)
include p

omit [Span r] in
theorem pull {m : Y → X} (e : Arrow F E m) :
    Motive F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) (P ∘ m) l :=
  ⟨p.toDecoder.pull e,p.pred.pull e⟩

variable [Fits l]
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

def Motive.unmarked [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] [Deep l] (p : Motive E ⟨.plain,i,j⟩ I O T v P l) : Plain.Pred (Fixed.site E) (nonIndex i j) l :=
  ⟨p.toDecoder.unmarked,Fixed.tm (p.propertyForm l) p.pred⟩

def Motive.labelled [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] [Deep l] (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l) : Indexed.Pred (Fixed.site E) (withIndex k i j) l :=
  ⟨p.toDecoder.labelled,Fixed.tm (makePi p.ty ((p.toDecoder.pull p.ty.drop).propertyAt l p.ty.var)) p.pred⟩

end Annotated.Layered.Script

end

section
/-! Dependent elimination on the two nonterminal payloads. -/
namespace Annotated.Layered.Script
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

variable [Span r] [Deep r.data] [WithIR] (p : Decoder E r I O T v) (h : Form E a r.i) (q : TermAt E z I)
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

end Annotated.Layered.Script

end

section
set_option maxHeartbeats 1250000
namespace Annotated.Layered.Script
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

open GeneralIIR.Tight.Builder

theorem changed {B D : Obj X} (e : Same E a B i) (w : B = D) :
    Same E a D i := w ▸ e

theorem paired [GeneralIIR.Tight.Builder.Fits l] (A B : TypeAt (Fixed.site E) l) (h : Includes Fixed.atTable Sums) :
    (Indexed.smallPair A B h).code = fun x => (times l l (A.code x) (B.code x)).ty := by
  funext x
  exact Words.written A B h x

variable [WithIR] [Deep l]
theorem Motive.shown [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (R : Value p.labelled.q.sig) (y₀ : Value p.labelled.q.p.I)
    (t : Value (p.labelled.q.input R y₀)) :
    (p.labelled.hyp R y₀ t).code = IHAt ⟨.indexed k,i,j⟩ l I O T v P R.code y₀.code t.code := by
  funext x
  refine (p.labelled.hypWords R y₀ t x).trans ?_
  exact Annotated.RuleAlignment.spellHyp (r:=withIndex k i j) (l:=l)
    (I x) (O x) (T x) (v x) (P x) (R.code x) (y₀.code x) (t.code x)

theorem Motive.labelBranch [Span ⟨.indexed k,i,j⟩] [Deep (IIR.Levels.data ⟨.indexed k,i,j⟩)] (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (A : TypeAt (Fixed.site E) i) (b : Value (p.labelled.q.p.maps A))
    (f₀ : Value (p.labelled.q.field A b)) :
    (p.labelled.branchIH A b f₀).code =
      premises ⟨.indexed k,i,j⟩ l I O T P A.code b.code f₀.code := rfl

theorem Motive.basic [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (R : Value p.unmarked.q.sig) (y₀ : Obj X)
    (t : Value (p.unmarked.q.input R)) :
    (p.unmarked.hyp R t).code = IHAt ⟨.plain,i,j⟩ l I O T v P R.code y₀ t.code := by
  funext x
  refine (p.unmarked.hypWords R t x).trans ?_
  rfl

theorem Motive.plainBranch [Span ⟨.plain,i,j⟩] [Deep (IIR.Levels.data ⟨.plain,i,j⟩)] (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (A : TypeAt (Fixed.site E) i) (b : Obj X)
    (f₀ : Value (p.unmarked.q.field A)) :
    (p.unmarked.branchIH A f₀).code =
      premises ⟨.plain,i,j⟩ l I O T P A.code b f₀.code := rfl

end Annotated.Layered.Script

end

section
set_option maxHeartbeats 1250000

/-! Open hypotheses in an arbitrary marked family, decoder and motive. -/
namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}

theorem showAt {d e : Obj X} (p : Form E d i) (u : d = e) : Form E e i := u ▸ p

theorem changeFirst {d e c : Obj X} (p : Same E d c i) (u : d = e) : Same E e c i := u ▸ p

namespace Motive
variable [Span r] [Deep r.data] [Deep l] [WithIR] (p : Motive E r I O T v P l)
include p

theorem ihForm (s : TermAt E S (sigTy r I O)) (q : TermAt E z I)
    (t : TermAt E f (shapeAt r I O T v S z)) :
    Form E (IHAt r l I O T v P S z f) (r.ih l) := by
  rcases r with ⟨_|k,i,j⟩
  · let R := Fixed.tm p.sig s
    let w := Fixed.tm (p.payload s q) t
    exact showAt (Fixed.formed (p.unmarked.hyp R w)) (p.basic R z w)
  · let R := Fixed.tm p.sig s
    let w := Fixed.tm (p.payload s q) t
    exact showAt (Fixed.formed (p.labelled.hyp R (Fixed.tm p.ty q) w)) (p.shown R (Fixed.tm p.ty q) w)

variable (q : TermAt E z I)
include q

theorem ihEnd (s : TermAt E y I) (o : TermAt E w (ix r I r.j O y))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (w x)) z)) :
    Same E (IHAt r l I O T v P (fun x => (spec r I O x).stop (y x) (w x)) z f)
      (fun _ => unit (r.ih l)) (r.ih l) := by
  let b := p.payload (p.stop s o) q
  rcases r with ⟨_|k,i,j⟩
  · exact changeFirst (Fixed.equalType (p.unmarked.hypEnd (Fixed.tm (p.output s) o) (Fixed.tm b t))) (p.basic _ z _)
  · exact changeFirst (Fixed.equalType (p.labelled.hypEnd (Fixed.tm p.ty s) (Fixed.tm (p.output s) o)
      (Fixed.tm p.ty q) (Fixed.tm b t))) (p.shown _ _ _)

end Motive
end Annotated.Layered.Script

end

section
/-! IH at a nonterminal label. The displayed second component retains
the continuation at all of the decoded outputs. -/
set_option maxHeartbeats 3900000
namespace Annotated.Layered.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}

instance boundedIH [Span r] [Fits l] : Fits (r.ih l) :=
   show Fits (max r.i l) by infer_instance

 omit [Book] in
private theorem matchIH {A A' B B' C C' : Obj X}
     (ha : A = A') (hb : B = B') (hc : C = C') :
     IHAt r l I O T v P A B C = IHAt r l I O T v P A' B' C' := by
   rw [ha,hb,hc]

 omit [Book] in
private theorem matchType {A B D D' : Obj X} (e : A = B) (g : D = D') :
     (fun x => (times l l (A x) (D x)).ty) =
     (fun x => (times l l (B x) (D' x)).ty) := by rw [e,g]

 namespace Motive
variable [Span r] [Deep r.data] [Deep l] [WithIR] (p : Motive E r I O T v P l) (q : TermAt E z I)
include p q

theorem ihArg (h : Form E a r.i) (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    Same E (IHAt r l I O T v P (fun x => (spec r I O x).arg (a x) (S x)) z f)
      (IHAt r l I O T v P (fun x => val (a x) (sigTy r I O x) (S x)
        (firstOf r I O T v a S z f x)) z (restOf r I O T v a S z f)) (r.ih l) := by
  let b := p.payload (p.arg h s) q
  rcases r with ⟨_|k,i,j⟩
  · refine changed (changeFirst (Fixed.equalType (p.unmarked.hypArg (Fixed.ty h) (Fixed.tm (funSpace h p.sig) s)
      (Fixed.tm b t))) (p.basic _ z _)) ?_
    unfold GeneralIIR.Tight.Builder.Plain.Pred.later
    erw [p.basic _ z]
    rfl
  · refine changed (changeFirst (Fixed.equalType (p.labelled.hypArg (Fixed.ty h) (Fixed.tm (funSpace h p.sig) s)
      (Fixed.tm p.ty q) (Fixed.tm b t))) (p.shown _ _ _)) ?_
    unfold GeneralIIR.Tight.Builder.Indexed.Pred.later
    erw [p.shown]
    apply matchIH <;> funext x <;> rfl

theorem ihRec (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    let k := children r I O T v a u S z f
    let B := premises r l I O T P a u k
    let D := furtherIH r l I O T v P a u S z f
    Same E (IHAt r l I O T v P
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z f)
      (fun x => (times (r.ih l) (r.ih l) (B x) (D x)).ty) (r.ih l) := by
  let b := p.payload (p.recField h m s) q
  let c := funSpace (p.results h m) p.sig
  rcases r with ⟨_|k,i,j⟩
  · refine changed (changeFirst (Fixed.equalType (p.unmarked.hypRec (Fixed.ty h) (Fixed.tm c s) (Fixed.tm b t))) (p.basic _ z _)) ?_
    unfold GeneralIIR.Tight.Builder.Plain.Pred.newest GeneralIIR.Tight.Builder.Plain.Pred.remaining
    erw [paired _ _ p.unmarked.q.pairs,p.plainBranch _ u,p.basic _ z]
    rfl
  · refine changed (changeFirst (Fixed.equalType (p.labelled.hypRec (Fixed.ty h) (Fixed.tm (funSpace h p.ty) m)
      (Fixed.tm c s) (Fixed.tm p.ty q) (Fixed.tm b t))) (p.shown _ _ _)) ?_
    unfold GeneralIIR.Tight.Builder.Indexed.Pred.newest GeneralIIR.Tight.Builder.Indexed.Pred.remaining
    erw [paired _ _ p.labelled.q.pairs,p.labelBranch,p.shown]
    apply matchType
    · rfl
    · unfold furtherIH
      apply matchIH <;> funext x <;> rfl

end Motive
end Annotated.Layered.Script

end

section
/-! The algebra of a marked elimination and its application. -/
namespace Annotated.Layered.Script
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

theorem Scheme.byMotive [WithData] [Span r] [Allowed r] (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E P (property r l I O (atFamily r I O S))) :
    Induction E r I O S P l := ⟨⟨p.decoder s,t⟩,s⟩

namespace Induction
variable (p : Induction E r I O S P l)
include p

theorem pull {m : Y → X} (u : Arrow F E m) :
    Induction F r (I ∘ m) (O ∘ m) (S ∘ m) (P ∘ m) l :=
  ⟨p.toMotive.pull u,p.signature.pull u⟩

variable [WithConstructors] [Span r] [Deep r.data] [Deep l] [Allowed r]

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
end Annotated.Layered.Script

end

section
namespace Annotated.Layered.Alignment
open GeneralIIR.Tight.Builder _root_.Annotated.Layered.Script
open Annotated.Write hiding U
variable {X : Type} [Book] {E : Base X} {I O : Obj X} {H : Requirement}
  {i j k l : Nat}

theorem renderPlain [Span ⟨.plain,i,j⟩] (p : Scheme E ⟨.plain,i,j⟩ I O) (u : Includes Fixed.atTable H)
    (b : TypeAt (Plain.scope H (nonIndex i j)) l) (s : IIR.Symbol)
    (h : Includes Fixed.atTable ((Plain.outer H (nonIndex i j) b).row s))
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

theorem renderIndexed [Span ⟨.indexed k,i,j⟩] (p : Scheme E ⟨.indexed k,i,j⟩ I O) (u : Includes Fixed.atTable H)
    (b : TypeAt (Indexed.scope H (withIndex k i j)) l) (s : IIR.Symbol)
    (h : Includes Fixed.atTable ((Indexed.outer H (withIndex k i j) b).row s))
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

end Annotated.Layered.Alignment

end
