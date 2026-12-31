module

public import IIR.Constructors.ParameterTypes

@[expose] public section

set_option autoImplicit false

/-!
A bridge from a fixed, annotated term calculus to the parametric
signature builder. All expressions, including tags, are retained.
-/
namespace Annotated
open GeneralIIR

class Book where
  display : Display
  ordinary : Builder.Ordinary display

abbrev table [Book] := Book.display
abbrev Word := Section.Word

namespace Script

abbrev Base [Book] := Section.Base table
abbrev Family (X : Type) := Section.Body X
export GeneralIIR.Section (Obj Arrow K U prod act abs fill)

variable {X : Type}
abbrev TermAt [Book] (E : Base X) (t A : Obj X) := Section.TermAt E t A
abbrev Form [Book] (E : Base X) (A : Obj X) (i : Nat) := TermAt E A (K (U i))

structure EqAt [Book] (E : Base X) (t u A : Obj X) : Prop where
  first : TermAt E t A
  second : TermAt E u A
  path : Section.EqAt E t u A

abbrev Same [Book] (E : Base X) (A B : Obj X) (i : Nat) := EqAt E A B (K (U i))

end Script

namespace Fixed
open Script Builder

variable [Book] {X Y : Type} {E : Base X} {F : Base Y} {i j : Nat}

abbrev atTable [b : Book] : Requirement := fun d => d = (@Book.display b)

def site (E : Base X) : Stage atTable X where
  site _ h := h.symm ▸ E

theorem ordinary : Includes atTable Ordinary := fun h => h.symm ▸ Book.ordinary

def ty {a : Obj X} (p : Form E a i) : TypeAt (site E) i where
  code := a
  ok := by
    intro d h
    cases h
    exact p

def tm {a t : Obj X} (p : Form E a i) (u : TermAt E t a) : Value (ty p) where
  code := t
  ok := by
    intro d h
    cases h
    exact u

theorem formed (a : TypeAt (site E) i) : Form E a.code i := a.ok rfl
theorem typed {a : TypeAt (site E) i} (u : Value a) : TermAt E u.code a.code := u.ok rfl

theorem same {a : TypeAt (site E) i} {t u : Value a} (p : t.Path u) :
    EqAt E t.code u.code a.code := ⟨typed t,typed u,p rfl⟩

end Fixed
end Annotated

/-!
Terms carry all binder and application labels. Shape abbreviations
convert between the object telescope and its pointwise presentation.
-/
namespace Annotated
namespace Write
abbrev Term := Word
abbrev C := GeneralIIR.Section.cst
export GeneralIIR.Section (U)
def run (t : Term) := t []
def openAt (A : Term) (f : Term → Term) (Γ : GeneralIIR.Context) : GeneralIIR.Term :=
  f (GeneralIIR.Section.bound A Γ.length) (A Γ :: Γ)

def pi (A : Term) (B : Term → Term) : Term := fun Γ => .pi (A Γ) (openAt A B Γ)
def arrow (A B : Term) := pi A (fun _ => B)
def lam (A : Term) (B t : Term → Term) : Term :=
  fun Γ => .lam (A Γ) (openAt A B Γ) (openAt A t Γ)
def app (A : Term) (B : Term → Term) (f t : Term) : Term :=
  fun Γ => .app (A Γ) (openAt A B Γ) (f Γ) (t Γ)

def val (A B f t : Term) := app A (fun _ => B) f t
def fn (A B : Term) (f : Term → Term) := lam A (fun _ => B) f
infixr:59 " ⟶ " => arrow
def unit (i : Nat) := C (.unit i)
def star (i : Nat) := C (.star i)
def bool := C .bool
def yes := C .yes
def no := C .no

end Write

namespace Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j k : Nat} {a b c f g t v u : Obj X}

abbrev Form.bind (h : Form E a i) : Base (X × Word) :=
  GeneralIIR.Section.Form.bind h

theorem Form.drop (h : Form E a i) : Arrow h.bind E Prod.fst :=
  GeneralIIR.Section.Form.drop h

theorem Form.var (h : Form E a i) : TermAt h.bind Prod.snd (a ∘ Prod.fst) :=
  GeneralIIR.Section.Form.var h

theorem TermAt.pull {t A : Obj Y} {w : X → Y} (p : TermAt F t A) (r : Arrow E F w) :
    TermAt E (t ∘ w) (A ∘ w) := GeneralIIR.Section.TermAt.pull p r

theorem TermAt.same (p : TermAt E t a) : EqAt E t t a :=
  ⟨p,p,GeneralIIR.Section.TermAt.same p⟩

theorem EqAt.rev (p : EqAt E f g a) : EqAt E g f a :=
  ⟨p.second,p.first,GeneralIIR.Section.EqAt.rev p.path⟩

theorem EqAt.thenEq (p : EqAt E f g a) (q : EqAt E g t a) : EqAt E f t a :=
  ⟨p.first,q.second,GeneralIIR.Section.EqAt.chain p.path q.path⟩

theorem EqAt.pull {f g a : Obj Y} {w : X → Y} (p : EqAt F f g a) (r : Arrow E F w) :
    EqAt E (f ∘ w) (g ∘ w) (a ∘ w) :=
  ⟨p.first.pull r,p.second.pull r,fun h => p.path (r.pt h)⟩

theorem TermAt.conv (p : TermAt E f a) (e : Same E a b i) : TermAt E f b :=
  p.convert e.first e.path

theorem EqAt.conv (p : EqAt E f g a) (e : Same E a b i) : EqAt E f g b :=
  ⟨p.first.conv e,p.second.conv e,GeneralIIR.Section.EqAt.convert p.path e.path⟩

theorem EqAt.right (_a₀ : Form E a i) (_h : TermAt E f a) (p : EqAt E f g a) :
    TermAt E g a := p.second

theorem Form.wk {a : Obj Y} {s : X → Y} (h : Form F a i) (r : Arrow E F s) :
    Form E (a ∘ s) i := h.pull r

theorem Form.level (h : Form E a i) (e : i = j) : Form E a j := e ▸ h
theorem univ (E : Base X) (i : Nat) : Form E (K (U i)) (i+1) :=
  GeneralIIR.Section.universeAt E i

theorem MTArrowPair {s : X → Y} {A : Obj Y} (u : Arrow E F s) (h : Form F A i) :
    Arrow (h.wk u).bind h.bind (fun p => (s p.1,p.2)) := by
  have g {Γ : GeneralIIR.Context} {p : X × Term} (v : GeneralIIR.Section.Slot E (A ∘ s) Γ p) :
      GeneralIIR.Section.Slot F A Γ (s p.1,p.2) := ⟨u.pt v.pos,v.use,v.weaken⟩
  exact ⟨fun v => g v,fun r => ⟨g r.left,g r.right,u.link r.base,r.top⟩⟩

variable {B D v' : Family X}

theorem makePi (h : Form E a i) (r : Form h.bind B j) :
    Form E (prod a B) (max i j) := GeneralIIR.Section.makePi h r

theorem lambda (h : Form E a i) (r : Form h.bind B j) (p : TermAt h.bind D B) :
    TermAt E (abs a B D) (prod a B) := GeneralIIR.Section.lambda h r p

theorem applyTerm (h : Form E a i) (r : Form h.bind B j) (p : TermAt E f (prod a B))
    (w : TermAt E t a) : TermAt E (act a B f t) (fill B t) :=
  GeneralIIR.Section.applyTerm h r p w

theorem beta (h : Form E a i) (r : Form h.bind B j) (p : TermAt h.bind D B)
    (w : TermAt E t a) : EqAt E (act a B (abs a B D) t) (fill D t) (fill B t) :=
  ⟨applyTerm h r (lambda h r p) w,p.pull (w.insert h),GeneralIIR.Section.beta h r p w⟩

theorem applyEq (h : Form E a i) (r : Form h.bind B j)
    (s : EqAt E f g (prod a B)) (w : TermAt E t a) (e : EqAt E t u a) :
    EqAt E (act a B f t) (act a B g u) (fill B t) := by
  have v := applyTerm h r s.first w
  have z : GeneralIIR.Section.EqAt E (act a B f t) (act a B g u) (fill B t) :=
    GeneralIIR.Section.applyEq h r s.path w e.path
  exact ⟨v,GeneralIIR.Section.EqAt.other (r.pull (w.insert h)) v z,z⟩

theorem lamEq (h : Form E a i) (r : Form h.bind B j)
    (p : EqAt h.bind D v' B) :
    EqAt E (abs a B D) (abs a B v') (prod a B) := by
  refine ⟨lambda h r p.first,lambda h r p.second,?_⟩
  intro Γ x z
  obtain ⟨m⟩ := h.has z
  obtain ⟨n⟩ := r.has (GeneralIIR.Section.Form.fresh h z)
  obtain ⟨q⟩ := p.path (GeneralIIR.Section.Form.fresh h z)
  exact ⟨.lam m n q⟩

end Script
end Annotated

section
/-! Words for both ordinary and indexed descriptions. Every application
is labelled with its actual dependent domain and family. -/

namespace Annotated.Write

structure Params where
  r : IIR.Levels
  I : Term
  O : Term

namespace Params

variable (p : Params)

def bindIx (B : Term → Term) : Term := match p.r.shape with
  | .plain => B (star 0)
  | .indexed _ => pi p.I B

def lamIx (B v : Term → Term) : Term := match p.r.shape with
  | .plain => v (star 0)
  | .indexed _ => lam p.I B v

def atIx (B : Term → Term) (v z : Term) : Term := match p.r.shape with
  | .plain => v
  | .indexed _ => app p.I B v z

def bindMap (A : Term) (B : Term → Term) : Term := match p.r.shape with
  | .plain => B (fn A (unit 0) (fun _ => star 0))
  | .indexed _ => pi (A ⟶ p.I) B

def atMap (A : Term) (B : Term → Term) (v f : Term) : Term := match p.r.shape with
  | .plain => v
  | .indexed _ => app (A ⟶ p.I) B v f

def member (l : Nat) (f z : Term) := p.atIx (fun _ => U l) f z
def output (z : Term) := p.member p.r.j p.O z
def item (T z : Term) := p.member p.r.data T z
def range (l : Nat) := p.bindIx (fun _ => U l)
def readType (T : Term) := p.bindIx (fun z => p.item T z ⟶ p.output z)
def read (T v z : Term) := p.atIx (fun y => p.item T y ⟶ p.output y) v z
def readValue (T v z t : Term) := val (p.item T z) (p.output z) (p.read T v z) t

def tag (a : IIR.Symbol) (B : Params → Term) : Term := match p.r.shape with
  | .plain => app (U p.r.j) (fun O => B ⟨p.r,unit 0,O⟩) (C a) p.O
  | .indexed k =>
    let f := app (U k) (fun I => pi (I ⟶ U p.r.j) (fun O => B ⟨p.r,I,O⟩)) (C a) p.I
    app (p.I ⟶ U p.r.j) (fun O => B ⟨p.r,p.I,O⟩) f p.O

def sig := p.tag (.sig p.r) (fun a => U a.r.sig)
def stopType := p.bindIx (fun z => p.output z ⟶ p.sig)
def stop (z o : Term) :=
  val (p.output z) p.sig (p.atIx (fun y => p.output y ⟶ p.sig)
    (p.tag (.stop p.r) stopType) z) o

def argType := pi (U p.r.i) (fun A => (A ⟶ p.sig) ⟶ p.sig)
def arg (A S : Term) :=
  val (A ⟶ p.sig) p.sig (app (U p.r.i) (fun a => (a ⟶ p.sig) ⟶ p.sig)
    (p.tag (.arg p.r) argType) A) S

def results (A i : Term) := pi A (fun a => p.output (val A p.I i a))
def recTail (A i : Term) := (p.results A i ⟶ p.sig) ⟶ p.sig
def recType := pi (U p.r.i) (fun A => p.bindMap A (p.recTail A))
def recField (A i S : Term) :=
  let f := app (U p.r.i) (fun a => p.bindMap a (p.recTail a))
    (p.tag (.recField p.r) recType) A
  val (p.results A i ⟶ p.sig) p.sig (p.atMap A (p.recTail A) f i) S

def familyType := p.sig ⟶ p.range p.r.data
def family (S : Term) := val p.sig (p.range p.r.data) (p.tag (.fam p.r) familyType) S
def outType := pi p.sig (fun S => p.readType (p.family S))
def out (S : Term) := app p.sig (fun T => p.readType (p.family T)) (p.tag (.out p.r) outType) S

def field (T A i : Term) := pi A (fun a => p.item T (val A p.I i a))
def child (T A i f a : Term) := app A (fun z => p.item T (val A p.I i z)) f a
def values (T v A i f : Term) :=
  lam A (fun a => p.output (val A p.I i a))
    (fun a => p.readValue T v (val A p.I i a) (p.child T A i f a))

end Params
end Annotated.Write

namespace Annotated.Script

open Write
variable {X : Type}

def ixLevel (r : IIR.Levels) := match r.shape with
  | .plain => 0
  | .indexed k => k

def familyAt (r : IIR.Levels) (I : Obj X) (l : Nat) : Obj X :=
  fun x => (Params.mk r (I x) (unit 0)).range l

def spec (r : IIR.Levels) (I O : Obj X) := fun x => Params.mk r (I x) (O x)
def ix (r : IIR.Levels) (I : Obj X) (l : Nat) (f z : Obj X) : Obj X :=
  fun x => (spec r I f x).member l (f x) (z x)

def sigTy (r : IIR.Levels) (I O : Obj X) : Obj X := fun x => (spec r I O x).sig
def toFamily (r : IIR.Levels) (I : Obj X) := familyAt r I r.data
def atRoot (r : IIR.Levels) (I O T : Obj X) : Obj X := fun x => (spec r I O x).readType (T x)
def atFamily (r : IIR.Levels) (I O S : Obj X) : Obj X := fun x => (spec r I O x).family (S x)
def atOutput (r : IIR.Levels) (I O S : Obj X) : Obj X := fun x => (spec r I O x).out (S x)
def familySlot (r : IIR.Levels) (I O S z : Obj X) := ix r I r.data (atFamily r I O S) z

def branchOut (r : IIR.Levels) (I O a i : Obj X) : Obj X :=
  fun x => (spec r I O x).results (a x) (i x)
def branches (r : IIR.Levels) (I T a i : Obj X) : Obj X :=
  fun x => (spec r I T x).field (T x) (a x) (i x)
def decoded (r : IIR.Levels) (I O T v a i f : Obj X) : Obj X :=
  fun x => (spec r I O x).values (T x) (v x) (a x) (i x) (f x)

def serve (r : IIR.Levels) (I O T v z f : Obj X) : Obj X :=
  fun x => (spec r I O x).readValue (T x) (v x) (z x) (f x)

end Annotated.Script

end

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j k : Nat} {a b c f g t v u : Obj X}

def call (a b f g : Obj X) := act a (b ∘ Prod.fst) f g
def funOf (a b : Obj X) (v : Family X) := abs a (b ∘ Prod.fst) v

theorem funSpace (u : Form E a i) (v : Form E b j) :
    Form E (fun x => a x ⟶ b x) (max i j) :=
  makePi u (v.wk u.drop)

theorem use (u : Form E a i) (v : Form E b j)
    (s : TermAt E f (fun x => a x ⟶ b x)) (t : TermAt E g a) :
    TermAt E (call a b f g) b :=
  applyTerm u (v.wk u.drop) s t

theorem mapType (u : Form E a i) (v : TermAt E f (fun x => a x ⟶ U j))
    (s : TermAt E g a) : Form E (call a (K (U j)) f g) j :=
  use u (univ E j) v s

theorem funLam {v : Family X} (u : Form E a i) (w : Form E b j)
    (s : TermAt u.bind v (b ∘ Prod.fst)) :
    TermAt E (funOf a b v) (fun x => a x ⟶ b x) :=
  lambda u (w.wk u.drop) s

theorem arrowEq (h : Form E a i) (w : Form E b j)
    (s : EqAt E f g (fun x => a x ⟶ b x)) (t : TermAt E u a) (e : EqAt E u v a) :
    EqAt E (call a b f u) (call a b g v) b :=
  applyEq h (w.wk h.drop) s t e

theorem constBeta (h : Form E a i) (t : TermAt E v a) (b : Form E f j) :
    Same E (fun x => val (a x) (U j) (fn (a x) (U j) (fun _ => f x)) (v x)) f j :=
  beta h (univ _ j) (b.wk h.drop) t

theorem one (E : Base X) (i : Nat) : Form E (fun _ => unit i) i :=
  Fixed.formed (GeneralIIR.Builder.one (Fixed.site E) (fun p => (Fixed.ordinary p).toAtoms) i)

theorem sole (E : Base X) (i : Nat) : TermAt E (fun _ => star i) (fun _ => unit i) :=
  Fixed.typed (GeneralIIR.Builder.star (Fixed.site E) (fun p => (Fixed.ordinary p).toPoints) i)

theorem bit (E : Base X) : Form E (fun _ => bool) 0 :=
  Fixed.formed (GeneralIIR.Builder.bit (Fixed.site E) (fun p => (Fixed.ordinary p).toAtoms))

theorem trueBit (E : Base X) : TermAt E (fun _ => yes) (fun _ => bool) :=
  Fixed.typed (GeneralIIR.Builder.yes (Fixed.site E) (fun p => (Fixed.ordinary p).toPoints))

theorem falseBit (E : Base X) : TermAt E (fun _ => no) (fun _ => bool) :=
  Fixed.typed (GeneralIIR.Builder.no (Fixed.site E) (fun p => (Fixed.ordinary p).toPoints))

theorem unitPath (u : TermAt E t (fun _ => unit i)) :
    EqAt E t (fun _ => star i) (fun _ => unit i) :=
  Fixed.same (GeneralIIR.Builder.unique Fixed.ordinary i (Fixed.tm (one E i) u))

end Annotated.Script

/-! Staged insertion of the checked signature rows at a fixed book. -/
namespace Annotated
open GeneralIIR.Builder

class WithIR [Book] : Prop where
  signatures : Core table

namespace Fixed
variable [Book] [WithIR]

theorem core : Includes atTable Core := fun h => h.symm ▸ WithIR.signatures
theorem fields : Includes atTable Plain.Fields := fun h => (core h).plain.toFields
theorem indexed : Includes atTable Indexed.Fields := fun h => (core h).indexed.toFields

end Fixed
namespace Script
open Write

variable [Book] {X Y : Type} {E : Base X} {F : Base Y} {r : IIR.Levels}
  {I O f v z S a u : Obj X} {i j k l : Nat}

structure Index (E : Base X) (r : IIR.Levels) (I : Obj X) : Prop where
  ty : Form E I (ixLevel r)
  skip : r.shape = .plain → I = fun _ => unit 0

structure Scheme (E : Base X) (r : IIR.Levels) (I O : Obj X) : Prop extends Index E r I where
  outputs : TermAt E O (familyAt r I r.j)

theorem Index.pull {m : Y → X} (h : Index E r I) (p : Arrow F E m) :
    Index F r (I ∘ m) := ⟨h.ty.wk p,fun k => by rw [h.skip k]; rfl⟩

theorem Scheme.pull {m : Y → X} (h : Scheme E r I O) (p : Arrow F E m) :
    Scheme F r (I ∘ m) (O ∘ m) :=
  ⟨h.toIndex.pull p,h.outputs.pull p⟩

theorem Index.family (h : Index E r I) (l : Nat) :
    Form E (familyAt r I l) (max (ixLevel r) (l+1)) := by
  rcases r with ⟨_|k,i,j⟩
  · simp only [ixLevel,Nat.zero_max]
    exact univ E l
  · exact funSpace h.ty (univ E l)

theorem Index.read (h : Index E r I) (f : TermAt E O (familyAt r I l))
    (s : TermAt E v I) : Form E (ix r I l O v) l := by
  rcases r with ⟨_|k,i,j⟩
  · exact f
  · exact mapType h.ty f s

theorem Scheme.output (h : Scheme E r I O) (s : TermAt E v I) :
    Form E (fun x => (spec r I O x).output (v x)) r.j :=
  h.read h.outputs s

theorem Scheme.basic (i : Nat) (q : Form E O j) :
    Scheme E ⟨.plain,i,j⟩ (fun _ => unit 0) O :=
  ⟨⟨one E 0,fun _ => rfl⟩,q⟩

theorem Scheme.full (i : Nat) (p : Form E I k) (q : TermAt E O (fun x => I x ⟶ U j)) :
    Scheme E ⟨.indexed k,i,j⟩ I O :=
  ⟨⟨p,fun e => by cases e⟩,q⟩

def Scheme.unmarked (p : Scheme E ⟨.plain,i,j⟩ I O) :
    Plain.Params (Fixed.site E) ⟨i,j⟩ :=
  ⟨Fixed.ty (i := j) p.outputs⟩

def Scheme.labelled (p : Scheme E ⟨.indexed k,i,j⟩ I O) :
    Indexed.Params (Fixed.site E) ⟨i,j,k⟩ :=
  ⟨Fixed.ty p.ty,Fixed.tm (funSpace p.ty (univ _ j)) p.outputs⟩

theorem Scheme.results (p : Scheme E r I O) (h : Form E a r.i)
    (m : TermAt E u (fun x => a x ⟶ I x)) :
    Form E (branchOut r I O a u) (max r.i r.j) := by
  rcases r with ⟨_|k,i,j⟩
  · exact funSpace h p.outputs
  · exact Fixed.formed (p.labelled.outputs (Fixed.ty h) (Fixed.tm (funSpace h p.ty) m))

variable [WithIR]

theorem Scheme.sig (p : Scheme E r I O) : Form E (sigTy r I O) r.sig := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.formed (p.unmarked.sig (Plain.visible Fixed.fields))
  · exact Fixed.formed (p.labelled.sig (Indexed.visible Fixed.indexed))

theorem Scheme.stop (p : Scheme E r I O) (g : TermAt E z I)
    (t : TermAt E v (ix r I r.j O z)) :
    TermAt E (fun x => (spec r I O x).stop (z x) (v x)) (sigTy r I O) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.stop Fixed.fields (Fixed.tm (p.output g) t))
  · exact Fixed.typed (p.labelled.stop Fixed.indexed (Fixed.tm p.ty g) (Fixed.tm (p.output g) t))

theorem Scheme.arg (p : Scheme E r I O) (h : Form E a r.i)
    (t : TermAt E S (fun x => a x ⟶ (spec r I O x).sig)) :
    TermAt E (fun x => (spec r I O x).arg (a x) (S x)) (sigTy r I O) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.arg Fixed.fields (Fixed.ty h) (Fixed.tm (funSpace h p.sig) t))
  · exact Fixed.typed (p.labelled.arg Fixed.indexed (Fixed.ty h) (Fixed.tm (funSpace h p.sig) t))

theorem Scheme.recField (p : Scheme E r I O) (h : Form E a r.i)
    (m : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    TermAt E (fun x => (spec r I O x).recField (a x) (u x) (S x)) (sigTy r I O) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.recField Fixed.fields (Fixed.ty h)
      (Fixed.tm (funSpace (p.results h m) p.sig) t))
  · exact Fixed.typed (p.labelled.recField Fixed.indexed (Fixed.ty h) (Fixed.tm (funSpace h p.ty) m)
      (Fixed.tm (funSpace (p.results h m) p.sig) t))

end Script
end Annotated

/-! Read-only family and decoder syntax in the labelled calculus. -/
namespace Annotated
open GeneralIIR.Builder

class WithData [Book] : Prop extends WithIR where
  plain : Plain.Reading table
  indexed : Indexed.Reading table

namespace Fixed
variable [Book] [WithData]

theorem plainReading : Includes atTable Plain.Reading := fun h => h.symm ▸ WithData.plain
theorem indexedReading : Includes atTable Indexed.Reading := fun h => h.symm ▸ WithData.indexed

end Fixed
namespace Script
open Write

variable [Book] {X Y : Type} {E : Base X} {F : Base Y} {r : IIR.Levels}
  {I O T v z S a u : Obj X} {i j k l : Nat}

omit [Book] in
theorem fieldLevel (r : IIR.Levels) : max r.i r.data = r.data := by
  rcases r with ⟨_|k,i,j⟩ <;> simp [IIR.Levels.data] <;> omega

omit [Book] in
theorem positionLevel (r : IIR.Levels) : max (ixLevel r) r.data = r.data := by
  rcases r with ⟨_|k,i,j⟩ <;> simp [IIR.Levels.data,ixLevel] <;> omega

omit [Book] in
theorem familyLevel (r : IIR.Levels) : max (ixLevel r) (r.data+1) = r.data+1 :=
  Nat.max_eq_right (Nat.le.step ((positionLevel r) ▸ Nat.le_max_left ..))

structure Decoder (E : Base X) (r : IIR.Levels) (I O T v : Obj X) : Prop extends Scheme E r I O where
  carrier : TermAt E T (familyAt r I r.data)
  readout : TermAt E v (atRoot r I O T)

theorem Decoder.pull {m : Y → X} (h : Decoder E r I O T v) (p : Arrow F E m) :
    Decoder F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) :=
  ⟨h.toScheme.pull p,h.carrier.pull p,h.readout.pull p⟩

theorem Decoder.fiber (d : Decoder E r I O T v) (s : TermAt E z I) :
    Form E (ix r I r.data T z) r.data := d.read d.carrier s

theorem Scheme.answer (p : Scheme E r I O) (c : TermAt E T (familyAt r I r.data))
    (s : TermAt E z I) :
    Form E (fun x => ix r I r.data T z x ⟶ ix r I r.j O z x) (max r.data r.j) :=
  funSpace (p.read c s) (p.output s)

theorem Scheme.atRootType (p : Scheme E r I O) (c : TermAt E T (familyAt r I r.data)) :
    Form E (atRoot r I O T) (max r.data r.j) := by
  rcases r with ⟨_|k,i,j⟩
  · exact funSpace c p.outputs
  · exact (makePi p.ty ((p.pull p.ty.drop).answer (c.pull p.ty.drop) p.ty.var)).level
      (by simp [ixLevel,IIR.Levels.data]; omega)

theorem Decoder.inspect (d : Decoder E r I O T v) (s : TermAt E z I) :
    TermAt E (fun x => (spec r I O x).read (T x) (v x) (z x))
      (fun x => ix r I r.data T z x ⟶ ix r I r.j O z x) := by
  rcases r with ⟨_|k,i,j⟩
  · exact d.readout
  · exact applyTerm d.ty ((d.pull d.ty.drop).answer (d.carrier.pull d.ty.drop) d.ty.var) d.readout s

variable [WithData]

theorem Scheme.carrier (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    TermAt E (atFamily r I O S) (toFamily r I) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.base (fun h => (Fixed.plainReading h).toFamilies)
      (Fixed.tm p.sig s))
  · exact Fixed.typed (p.labelled.base (fun h => (Fixed.indexedReading h).toFamilies)
      (Fixed.tm p.sig s))

theorem Scheme.decoder (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    Decoder E r I O (atFamily r I O S) (atOutput r I O S) := by
  refine ⟨p,p.carrier s,?_⟩
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.actual Fixed.plainReading (Fixed.tm p.sig s)).out
  · exact Fixed.typed (p.labelled.actual Fixed.indexedReading (Fixed.tm p.sig s)).out

end Script
end Annotated

/-! Open recursive fields and their pointwise decoding. -/
namespace Annotated.Script
open Write

variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z : Obj X}

theorem Scheme.famAt [WithData] (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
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

end Annotated.Script
