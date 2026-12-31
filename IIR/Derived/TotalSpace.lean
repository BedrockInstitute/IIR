module

public import IIR.Constructors.IndexedElimination
public import IIR.Derived.Parameters

@[expose] public section

set_option autoImplicit false

section
/-!
Each constructor is written with its complete two-parameter telescope.
No constructor is reduced or matched on a neutral argument.
-/
namespace Annotated.Write
def fibre (A : Term) (j : Nat) (B x : Term) := val A (U j) B x

def ident (i : Nat) (A x y : Term) :=
  let f := app (U i) (fun D => D ⟶ D ⟶ U i) (C (.eq i)) A
  fibre A i (val A (A ⟶ U i) f x) y

def refl (i : Nat) (A x : Term) :=
  let f := app (U i) (fun D => pi D fun z => ident i D z z) (C (.refl i)) A
  app A (fun z => ident i A z z) f x

structure SumTy where
  i : Nat
  j : Nat
  A : Term
  B : Term

namespace SumTy

def specialize (s : SumTy) (f : Term) (R : SumTy → Term) : Term :=
  let line (D : Term) (H : Term) := R ⟨s.i,s.j,D,H⟩
  let k := app (U s.i) (fun D => pi (D ⟶ U s.j) (line D)) f s.A
  app (s.A ⟶ U s.j) (line s.A) k s.B

def atVal (s : SumTy) (x : Term) := fibre s.A s.j s.B x

def ty (s : SumTy) := s.specialize (C (.sigma s.i s.j)) (fun _ => U (max s.i s.j))

def pair (s : SumTy) (x y : Term) :=
  let f := s.specialize (C (.pair s.i s.j)) fun d => pi d.A fun z => d.atVal z ⟶ d.ty
  val (s.atVal x) s.ty (app s.A (fun z => s.atVal z ⟶ s.ty) f x) y

def fst (s : SumTy) (x : Term) :=
  val s.ty s.A (s.specialize (C (.fst s.i s.j)) fun d => d.ty ⟶ d.A) x

def snd (s : SumTy) (x : Term) :=
  let f := s.specialize (C (.snd s.i s.j)) fun d => pi d.ty fun z => d.atVal (d.fst z)
  app s.ty (fun z => s.atVal (s.fst z)) f x

end SumTy

def times (i j : Nat) (A B : Term) : SumTy := ⟨i,j,A,fn A (U j) fun _ => B⟩
def lift (i j : Nat) (A : Term) := times i j A (unit j)
end Annotated.Write

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j k : Nat} {a b c f g t v u : Obj X}

theorem idForm (h : Form E a i) (s : TermAt E f a) (t : TermAt E g a) :
    Form E (fun x => ident i (a x) (f x) (g x)) i :=
  Fixed.formed ((Fixed.ty h).eqTyAt (fun p => (Fixed.ordinary p).toIdents)
    (Fixed.tm h s) (Fixed.tm h t))

theorem reflexive (h : Form E a i) (s : TermAt E f a) :
    TermAt E (fun x => refl i (a x) (f x)) (fun x => ident i (a x) (f x) (f x)) :=
  Fixed.typed ((Fixed.ty h).reflexive (fun p => (Fixed.ordinary p).toReflections) (Fixed.tm h s))

end Annotated.Script

end

section
/-! Annotated E, the two displayed sums and the family constructor. -/

namespace Annotated.Write.Params
open GeneralIIR.Builder
variable (p : Params)

def foldShape (T v : Term) : Term :=
  match p.r.shape with
  | .plain =>
    (Plain.Algebra.sample ⟨p.r.i,p.r.j⟩).shapeProgram.methods.fold.code ((((),p.O),T),v)
  | .indexed k => Indexed.Algebra.folded ⟨p.r.i,p.r.j,k⟩ p.I p.O T v

def E (T v S : Term) : Term :=
  let W := U (p.r.data+1)
  let body := fn p.sig W (fun _ => p.range p.r.data)
  app p.sig (fun u => val p.sig W body u) (p.foldShape T v) S

def shapeType (T v S z : Term) := p.item (p.E T v S) z
def normalPair (T v A S z : Term) : SumTy :=
  ⟨p.r.i,p.r.data,A,fn A (U p.r.data) fun x => p.shapeType T v (val A p.sig S x) z⟩

def recPair (T v A i S z : Term) : SumTy :=
  let D := p.field T A i
  ⟨p.r.data,p.r.data,D,fn D (U p.r.data) fun f =>
    p.shapeType T v (val (p.results A i) p.sig S (p.values T v A i f)) z⟩

def lastTy (z y : Term) : Term :=
  match p.r.shape with
  | .plain => unit p.r.i
  | .indexed k =>
    let D := ident k p.I z y
    SumTy.ty ⟨k,p.r.i,D,fn D (U p.r.i) (fun _ => unit p.r.i)⟩

def input (S z : Term) := p.shapeType (p.family S) (p.out S) S z

def into (S z : Term) := p.input S z ⟶ p.item (p.family S) z
def intoType (S : Term) := p.bindIx (p.into S)
def introType := pi p.sig p.intoType

def intro (S z x : Term) : Term := match p.r.shape with
  | .plain =>
    let r : Plain.Rank := ⟨p.r.i,p.r.j⟩
    let a := (Plain.formal Plain.Constructors r).sig (Plain.CoreSig (Plain.previous id))
    let v : Plain.Instance a.bind r := ⟨(Plain.formal Plain.Constructors r).up a,id,a.var⟩
    ((v.up v.input).make v.input.var).code ((((),p.O),S),x)
  | .indexed k =>
    let r : Indexed.Rank := ⟨p.r.i,p.r.j,k⟩
    let a := (Indexed.formal Indexed.Constructors r).sig (Indexed.CoreSig (Indexed.previous id))
    let v : Indexed.Instance a.bind r := ⟨(Indexed.formal Indexed.Constructors r).up a,id,a.var⟩
    let w := v.up v.p.I
    let b := w.input v.p.I.var
    ((w.up b).make (v.p.I.var.pull b.drop) b.var).code ((((((),p.I),p.O),S),z),x)

end Annotated.Write.Params

namespace Annotated.Script
open Write
variable {X : Type}
def forms (r : IIR.Levels) (I O T v S : Obj X) : Obj X :=
  fun x => (spec r I O x).E (T x) (v x) (S x)
def shapeAt (r : IIR.Levels) (I O T v S z : Obj X) : Obj X :=
  fun x => (spec r I O x).shapeType (T x) (v x) (S x) (z x)
def leaf (r : IIR.Levels) (I O y z : Obj X) : Obj X :=
  fun x => (spec r I O x).lastTy (y x) (z x)
def incoming (r : IIR.Levels) (I O S z : Obj X) : Obj X :=
  fun x => (spec r I O x).input (S x) (z x)
def familyNode (r : IIR.Levels) (I O S z f : Obj X) : Obj X :=
  fun x => (spec r I O x).intro (S x) (z x) (f x)

end Annotated.Script

end

/-! Supply both constructor declarations to scripts in open contexts. -/
namespace Annotated
open GeneralIIR.Builder

class WithConstructors [Book] : Prop extends WithData where
  nonindexed : Plain.Constructors table
  labelled : Indexed.Constructors table

namespace Fixed
variable [Book] [WithConstructors]

theorem plainConstruct : Includes atTable Plain.Constructors := fun h => h.symm ▸ WithConstructors.nonindexed
theorem indexedConstruct : Includes atTable Indexed.Constructors := fun h => h.symm ▸ WithConstructors.labelled

end Fixed

namespace Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}

theorem Index.range (h : Index E r I) : Form E (toFamily r I) (r.data+1) :=
  (h.family r.data).level (familyLevel r)

section
variable [WithIR]

def Decoder.unmarked (d : Decoder E ⟨.plain,i,j⟩ I O T v) :
    Plain.Algebra (Fixed.site E) ⟨i,j⟩ :=
  ⟨⟨d.toScheme.unmarked,Fixed.tm d.range d.carrier⟩,Fixed.core,
    Fixed.tm (d.atRootType d.carrier) d.readout⟩

def Decoder.labelled (d : Decoder E ⟨.indexed k,i,j⟩ I O T v) :
    Indexed.Algebra (Fixed.site E) ⟨i,j,k⟩ :=
  ⟨⟨d.toScheme.labelled,Fixed.tm (d.family _) d.carrier⟩,Fixed.core,
    Fixed.tm (makePi d.ty ((d.pull d.ty.drop).answer (d.carrier.pull d.ty.drop) d.ty.var)) d.readout⟩

theorem Decoder.forms (p : Decoder E r I O T v) (s : TermAt E S (sigTy r I O)) :
    TermAt E (Script.forms r I O T v S) (toFamily r I) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.pack (Fixed.tm p.sig s))
  · exact Fixed.typed (p.labelled.pack (Fixed.tm p.sig s))

theorem Decoder.payload (p : Decoder E r I O T v) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) : Form E (shapeAt r I O T v S z) r.data :=
  p.read (p.forms s) t

end

theorem Scheme.input [WithData] (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) : Form E (incoming r I O S z) r.data :=
  (p.decoder s).payload s t

section
variable [WithConstructors]

def Scheme.construct (p : Scheme E ⟨.plain,i,j⟩ I O) (s : TermAt E S (sigTy ⟨.plain,i,j⟩ I O)) :
    Plain.Instance (Fixed.site E) ⟨i,j⟩ := ⟨p.unmarked,Fixed.plainConstruct,Fixed.tm p.sig s⟩

def Scheme.constructAt (p : Scheme E ⟨.indexed k,i,j⟩ I O)
    (s : TermAt E S (sigTy ⟨.indexed k,i,j⟩ I O)) :
    Indexed.Instance (Fixed.site E) ⟨i,j,k⟩ := ⟨p.labelled,Fixed.indexedConstruct,Fixed.tm p.sig s⟩

set_option maxHeartbeats 720000 in
theorem Scheme.intro (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) (b : TermAt E f (incoming r I O S z)) :
    TermAt E (familyNode r I O S z f) (familySlot r I O S z) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed ((p.construct s).make (Fixed.tm (p.input s t) b))
  · exact Fixed.typed ((p.constructAt s).make (Fixed.tm p.ty t) (Fixed.tm (p.input s t) b))

end
end Script
end Annotated

/-! Three open reduction rules for E as paths of types. -/
namespace Annotated
open GeneralIIR.Builder

namespace Fixed
open Script
theorem equalType [Book] {X : Type} {E : Base X} {i : Nat}
    {a b : TypeAt (site E) i} (e : a.Path b) : Same E a.code b.code i :=
  same (t := a.name) (u := b.name) e
end Fixed

namespace Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable [WithIR] (p : Decoder E r I O T v)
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
end Annotated

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

def sum (i j : Nat) (a b : Obj X) := fun x => SumTy.mk i j (a x) (b x)

def parts (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j)) :
    GeneralIIR.Builder.Fibres (Fixed.site E) i j :=
  ⟨Fixed.ty h,Fixed.tm (funSpace h (univ _ j)) k⟩

section
variable (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j))
include h k

theorem sumForm : Form E (fun x => (sum i j a b x).ty) (max i j) :=
  Fixed.formed ((parts h k).sigma (fun p => (Fixed.ordinary p).pairs.toSums))

theorem pack (p : TermAt E f a) (q : TermAt E g (call a (K (U j)) b f)) :
    TermAt E (fun x => (sum i j a b x).pair (f x) (g x)) (fun x => (sum i j a b x).ty) :=
  Fixed.typed ((parts h k).pair (fun p => (Fixed.ordinary p).pairs.toPairs)
    (Fixed.tm h p) (Fixed.tm (mapType h k p) q))

theorem proj₁ (p : TermAt E f (fun x => (sum i j a b x).ty)) :
    TermAt E (fun x => (sum i j a b x).fst (f x)) a :=
  Fixed.typed ((parts h k).fst (fun p => (Fixed.ordinary p).pairs.toPairs)
    (Fixed.tm (sumForm h k) p))

theorem proj₂ (p : TermAt E f (fun x => (sum i j a b x).ty)) :
    TermAt E (fun x => (sum i j a b x).snd (f x))
      (fun x => fibre (a x) j (b x) ((sum i j a b x).fst (f x))) :=
  Fixed.typed ((parts h k).snd (fun p => (Fixed.ordinary p).pairs.toProjections)
    (Fixed.tm (sumForm h k) p))

theorem imageSame (p : TermAt E f a) (e : EqAt E f g a) :
    Same E (call a (K (U j)) b f) (call a (K (U j)) b g) j :=
  applyEq h (univ _ j) k.same p e

theorem firstBeta (p : TermAt E f a) (q : TermAt E g (call a (K (U j)) b f)) :
    EqAt E (fun x => (sum i j a b x).fst ((sum i j a b x).pair (f x) (g x))) f a :=
  Fixed.same ((parts h k).firstBeta (fun p => (Fixed.ordinary p).pairs.toLeftRules)
    (Fixed.tm h p) (Fixed.tm (mapType h k p) q))

theorem secondBeta (p : TermAt E f a) (q : TermAt E g (call a (K (U j)) b f)) :
    EqAt E (fun x => (sum i j a b x).snd ((sum i j a b x).pair (f x) (g x))) g
      (call a (K (U j)) b f) :=
  Fixed.same ((parts h k).secondBeta (fun p => (Fixed.ordinary p).pairs)
    (Fixed.tm h p) (Fixed.tm (mapType h k p) q))

theorem etaPair (p : TermAt E f (fun x => (sum i j a b x).ty)) :
    EqAt E (fun x => let s := sum i j a b x; s.pair (s.fst (f x)) (s.snd (f x))) f
      (fun x => (sum i j a b x).ty) :=
  Fixed.same ((parts h k).eta (fun p => (Fixed.ordinary p).pairs)
    (Fixed.tm (sumForm h k) p))

end
end Annotated.Script

/-!
Changing the binder changes the syntax used to look up each variable.
The proof compares the two records over the identity map, transporting
both contexts. It uses no reflection of equality along erasure.
-/
namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}
open GeneralIIR (Tree Context)
open GeneralIIR.Section (bound openBody newest)

theorem insertOver {s : X → Y} {A : Obj Y}
    (r : Arrow E F s) (h : Form F A i) (u : TermAt E f (A ∘ s)) :
    Arrow E h.bind (fun p => (s p,f p)) := by
  exact (MTArrowPair r h).comp (u.insert (h.wk r))

theorem over (z : Same E a b i) : Arrow (Form.bind z.second) (Form.bind z.first) id :=
  insertOver (Form.drop z.second) z.first ((Form.var z.second).conv (z.rev.pull (Form.drop z.second)))

variable {Γ : Context} {x : X}

theorem across (z : Same E a b i) (p : E.pt Γ x) :
    E.link (a x Γ :: Γ) x (b x Γ :: Γ) x .id := by
  obtain ⟨t⟩ := z.path p
  have e := Tree.extend t.base t
  have w := Tree.weaken t.left
  have r := E.pair (E.proj p t.left) t.right ((Tree.last t.left).convert (t.action w))
  exact E.change r (Tree.changeEnds e.contextSymm (.extend t.base t.right) (.snocId t.right))

theorem viaId {Γ Δ : Context} {x y : X} (h : Form E a i)
    (q : Tree table (.context Γ Δ)) (r : E.link Γ x Δ y .id) :
    GeneralIIR.Section.Check table (.term Γ (a x Γ) (a y Δ) (.U i)) := by
  obtain ⟨t⟩ := h.has (E.snd r)
  obtain ⟨w⟩ := h.sub r
  exact ⟨w.symm.trans (Tree.changeBase q.contextSymm t.actId)⟩

theorem acrossBody (z : Same E a b i) (p : E.pt Γ x) :
    (Form.bind z.first).link (a x Γ :: Γ) (x,bound (a x) Γ.length)
      (b x Γ :: Γ) (x,bound (b x) Γ.length) .id := by
  have l := GeneralIIR.Section.Form.fresh z.first p
  have r := (over z).pt (GeneralIIR.Section.Form.fresh z.second p)
  have m := across z p
  refine ⟨l,r,m,?_⟩
  obtain ⟨w⟩ := z.path p
  have e := Tree.extend w.base w
  obtain ⟨c⟩ := viaId z.first e m
  obtain ⟨k⟩ := (Form.var z.first).has r
  change GeneralIIR.Section.Check table (.term _ (.sub _ (a x (b x Γ :: Γ))
      (bound (b x) Γ.length (b x Γ :: Γ)) .id)
      (bound (a x) Γ.length (a x Γ :: Γ)) (a x (a x Γ :: Γ)))
  rw [newest,newest]
  change Tree table (.has _ (bound (b x) Γ.length (b x Γ :: Γ)) (a x (b x Γ :: Γ))) at k
  rw [newest] at k
  exact ⟨(Tree.changeBase e.contextSymm (Tree.substId k)).convert c.symm⟩

theorem piEq {D D' : Family X} (h : Form E a i) (z : Same E a b i)
    (w : Same h.bind D D' j) : Same E (prod a D) (prod b D') (max i j) := by
  refine ⟨makePi h w.first,makePi z.second (Form.wk w.second (over z)),?_⟩
  intro Γ x p
  obtain ⟨c⟩ := z.path p
  obtain ⟨q⟩ := w.path (GeneralIIR.Section.Form.fresh h p)
  obtain ⟨r⟩ := viaId w.second (.extend c.base c) (acrossBody z p)
  exact ⟨Tree.pi c (q.trans r)⟩

theorem funEq (h : Form E a i) (z : Same E a b i) (w : Same E f g j) :
    Same E (fun x => a x ⟶ f x) (fun x => b x ⟶ g x) (max i j) :=
  piEq h z (w.pull h.drop)

end Annotated.Script

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

theorem specialize {D L : Family X} (h : Form E a i) (s : TermAt h.bind L D)
    (t : TermAt E f a) : TermAt E (fill L f) (fill D f) :=
  s.pull (t.insert h)

theorem sameFill {D : Family X} (h : Form E a i) (b : Form h.bind D j)
    (s : TermAt E f a) (t : TermAt E g a) (q : EqAt E f g a) :
    Same E (fill D f) (fill D g) j :=
  (beta h (univ _ j) b s).rev.thenEq
    ((applyEq h (univ _ j) (lambda h (univ _ j) b).same s q).thenEq
      (beta h (univ _ j) b t))

theorem sameBody {D L : Family X} (h : Form E a i) (b : Form h.bind D j)
    (c : TermAt h.bind L D) (s : TermAt E f a) (t : TermAt E g a) (q : EqAt E f g a) :
    EqAt E (fill L f) (fill L g) (fill D f) :=
  (beta h b c s).rev.thenEq
    ((applyEq h b (lambda h b c).same s q).thenEq
      ((beta h b c t).conv (sameFill h b s t q).rev))

theorem chooseType {D : Family X} (h : Form E a i) (d : Form h.bind D j) :
    TermAt E (abs a (K (U j)) D) (fun x => a x ⟶ U j) :=
  lambda h (univ _ j) d

theorem letType {D : Family X} (h : Form E a i) (d : Form h.bind D j) (t : TermAt E v a) :
    Same E (call a (K (U j)) (abs a (K (U j)) D) v) (fill D v) j :=
  beta h (univ _ j) d t

def simple (a : Obj X) (j : Nat) (b : Obj X) : Obj X :=
  fun x => fn (a x) (U j) fun _ => b x

theorem constant (h : Form E a i) (d : Form E b j) :
    TermAt E (simple a j b) (fun x => a x ⟶ U j) :=
  chooseType h (d.wk h.drop)

theorem timesForm (h : Form E a i) (d : Form E b j) :
    Form E (fun x => (times i j (a x) (b x)).ty) (max i j) :=
  sumForm h (constant h d)

theorem pairOf (h : Form E a i) (d : Form E b j) (p : TermAt E f a) (q : TermAt E g b) :
    TermAt E (fun x => (times i j (a x) (b x)).pair (f x) (g x))
      (fun x => (times i j (a x) (b x)).ty) :=
  pack h (constant h d) p (q.conv (constBeta h p d).rev)

theorem project (h : Form E a i) (d : Form E b j)
    (p : TermAt E f (fun x => (times i j (a x) (b x)).ty)) :
    TermAt E (fun x => (times i j (a x) (b x)).fst (f x)) a :=
  proj₁ h (constant h d) p

end Annotated.Script
