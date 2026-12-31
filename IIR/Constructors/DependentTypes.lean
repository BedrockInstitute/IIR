module

public import IIR.Constructors.BasicTypes

@[expose] public section

set_option autoImplicit false

/-! Operations for type-valued functions and changes of base. -/
namespace GeneralIIR.Builder

variable {H : Requirement} {X Y : Type} {E : Stage H X} {F : Stage H Y} {i j : Nat}

def TypeAt.cut (a : TypeAt E i) (b : TypeAt a.bind j) (f : Value (a.pi b)) (t : Value a) :
    Value (b.pull t.insert) := f.app t
def TypeAt.call (a : TypeAt E i) (b : TypeAt E j) (f : Value (a.arrow b)) (t : Value a) :
    Value b := f.use t

def TypeAt.family (a : TypeAt E i) (j : Nat) := a.arrow (TypeAt.U E j)
def TypeAt.fibre (a : TypeAt E i) (j : Nat) (B : Value (a.family j)) (x : Value a) :
    TypeAt E j := (a.call (TypeAt.U E j) B x).el

theorem TypeAt.respect (a : TypeAt E i) (j : Nat) (B : Value (a.family j))
    {x y : Value a} (p : x.Path y) : (a.fibre j B x).Path (a.fibre j B y) := by
  intro d e
  exact Value.Path.atBoth (b := (TypeAt.U E j).pull a.drop)
    (f := B) (g := B) (Value.Path.refl B) p e

theorem TypeAt.Path.swap {a b : TypeAt E i} (e : a.Path b) : b.Path a :=
  fun h => Section.EqAt.rev (e h)

structure Fibres (E : Stage H X) (i j : Nat) where
  base : TypeAt E i
  sort : Value (base.family j)

def Fibres.pull (D : Fibres F i j) (m : Move E F) : Fibres E i j :=
  ⟨D.base.pull m,D.sort.pull m⟩

def Fibres.atPoint (D : Fibres E i j) (x : Value D.base) : TypeAt E j :=
  D.base.fibre j D.sort x

def Fibres.total (D : Fibres E i j) : TypeAt D.base.bind j :=
  (D.pull D.base.drop).atPoint D.base.var

def skeleton (E : Stage H X) (i j : Nat) :=
  let u := TypeAt.U E i
  let b := u.var.el.family j
  Fibres.mk (u.var.el.pull b.drop) b.var

def universePair (E : Stage H X) (i j : Nat) :=
  let d := TypeAt.U E i
  d.pi ((d.var.el.family j).arrow (TypeAt.U d.bind (max i j)))

def Move.lift (f : Move E F) (a : TypeAt F i) : Move (a.pull f).bind a.bind where
  fn p := (f.fn p.1,p.2)
  ok h := by
    constructor
    · exact fun p => ⟨(f.ok h).pt p.pos,p.use,p.weaken⟩
    · exact fun p => ⟨⟨(f.ok h).pt p.left.pos,p.left.use,p.left.weaken⟩,
        ⟨(f.ok h).pt p.right.pos,p.right.use,p.right.weaken⟩,
        (f.ok h).link p.base,p.top⟩

def Move.snoc (f : Move E F) (a : TypeAt F i) (t : Value (a.pull f)) : Move E a.bind :=
  (f.lift a).comp t.insert

def Move.apply (f : Move E F) (a : TypeAt F i) (b : TypeAt a.bind j)
    (u : Value ((a.pi b).pull f)) (t : Value (a.pull f)) :
    Value (b.pull (f.snoc a t)) := (a.pull f).cut (b.pull (f.lift a)) u t

def parameters (E : Stage H X) (i j : Nat) := ((TypeAt.U E i).var.el.family j).bind

def bindBoth {k} (E : Stage H X) (i j : Nat) (b : TypeAt (parameters E i j) k) :=
  let u := TypeAt.U E i
  u.pi ((u.var.el.family j).pi b)

def Fibres.assigned (D : Fibres E i j) : Move E (parameters E i j) :=
  D.base.name.insert.snoc ((TypeAt.U E i).var.el.family j) D.sort

def Fibres.apply {k} (D : Fibres E i j) (b : TypeAt (parameters E i j) k)
    (u : Value (bindBoth E i j b)) : Value (b.pull D.assigned) :=
  let U := TypeAt.U E i
  let B := U.var.el.family j
  D.base.name.insert.apply B b (U.cut (B.pi b) u D.base.name) D.sort

def closeBoth {k} (E : Stage H X) (i j : Nat) (b : Clause (parameters E i j) k) :=
  let u := TypeAt.U E i
  u.close ((u.var.el.family j).close b)

end GeneralIIR.Builder

/-! Dependent sums and the constructor. The type of the second
projection mentions the already checked first projection. -/
namespace GeneralIIR.Builder

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat}

def sigmaTy (i j : Nat) := universePair (root empty) i j

structure Sums (d : Display) : Prop where
  sigma (i j : Nat) : (sigmaTy i j).row (.sigma i j) d

def Fibres.sigma (D : Fibres E i j) (h : Includes H Sums) : TypeAt E (max i j) :=
  let f := (sigmaTy i j).symbol E (.sigma i j) (fun _ => True.intro) (fun p => (h p).sigma i j)
  (D.apply (TypeAt.U (parameters E i j) (max i j)) f).el

def Fibres.pairType (D : Fibres E i j) (h : Includes H Sums) :=
  D.base.pi (D.total.arrow ((D.sigma h).pull D.base.drop))

def Fibres.firstType (D : Fibres E i j) (h : Includes H Sums) :=
  (D.sigma h).arrow D.base

def pairTy (i j : Nat) :=
  let E := root Sums
  bindBoth E i j ((skeleton E i j).pairType id)

def firstTy (i j : Nat) :=
  let E := root Sums
  bindBoth E i j ((skeleton E i j).firstType id)

structure Pairs (d : Display) : Prop extends Sums d where
  pair (i j : Nat) : (pairTy i j).row (.pair i j) d
  first (i j : Nat) : (firstTy i j).row (.fst i j) d

def Fibres.pair (D : Fibres E i j) (h : Includes H Pairs) (x : Value D.base)
    (y : Value (D.atPoint x)) : Value (D.sigma (fun p => (h p).toSums)) :=
  let s : Includes H Sums := fun p => (h p).toSums
  let f := (pairTy i j).symbol E (.pair i j) s (fun p => (h p).pair i j)
  let g := D.apply ((skeleton E i j).pairType s) f
  let k := D.base.cut (D.total.arrow ((D.sigma s).pull D.base.drop)) g x
  (D.atPoint x).call (D.sigma s) k y

def Fibres.fst (D : Fibres E i j) (h : Includes H Pairs)
    (z : Value (D.sigma (fun p => (h p).toSums))) : Value D.base :=
  let s : Includes H Sums := fun p => (h p).toSums
  let f := (firstTy i j).symbol E (.fst i j) s (fun p => (h p).first i j)
  let g := D.apply ((skeleton E i j).firstType s) f
  (D.sigma s).call D.base g z

def Fibres.rest (D : Fibres E i j) (h : Includes H Pairs) :=
  let S := D.sigma (fun p => (h p).toSums)
  let F := D.pull S.drop
  F.atPoint (F.fst h S.var)

def secondTy (i j : Nat) :=
  let E := root Pairs
  let D := skeleton E i j
  bindBoth E i j ((D.sigma Pairs.toSums).pi (D.rest id))

structure Projections (d : Display) : Prop extends Pairs d where
  second (i j : Nat) : (secondTy i j).row (.snd i j) d

def Fibres.snd (D : Fibres E i j) (h : Includes H Projections)
    (z : Value (D.sigma (fun p => (h p).toSums))) :
    Value (D.atPoint (D.fst (fun p => (h p).toPairs) z)) :=
  let s : Includes H Sums := fun p => (h p).toSums
  let t : Includes H Pairs := fun p => (h p).toPairs
  let f := (secondTy i j).symbol E (.snd i j) t (fun p => (h p).second i j)
  let D₀ := skeleton E i j
  let g := D.apply ((D₀.sigma s).pi (D₀.rest t)) f
  (D.sigma s).cut (D.rest t) g z

theorem exactSums (i j : Nat) :
    ((sigmaTy i j).code () []).erase = (IIR.Symbol.sigma i j).type ∧
    ((pairTy i j).code () []).erase = (IIR.Symbol.pair i j).type ∧
    ((firstTy i j).code () []).erase = (IIR.Symbol.fst i j).type ∧
    ((secondTy i j).code () []).erase = (IIR.Symbol.snd i j).type :=
  ⟨rfl,rfl,rfl,rfl⟩

end GeneralIIR.Builder

/-! A typed spine of arguments can be opened progressively by carrying
the current substitution. Each step remembers its own source telescope. -/
namespace GeneralIIR.Builder

variable {H : Requirement} {X Y : Type} {E : Stage H X} {F : Stage H Y} {i j k : Nat}

def Stage.identity (E : Stage H X) : Move E E := ⟨id, fun _ => Section.Arrow.refl _⟩

theorem Move.feed (f : Move E F) (a : TypeAt F i) (c : Clause a.bind j)
    (t : Value (a.pull f)) (e : ((a.close c).pull f).holds) :
    (c.pull (f.snoc a t)).holds := by
  intro d h Γ x p
  exact @TypeAt.specialize H X E _ _ (a.pull f) (c.pull (f.lift a)) t e d h Γ x p

theorem Fibres.feed (D : Fibres E i j) (c : Clause (parameters E i j) k)
    (e : (closeBoth E i j c).holds) : (c.pull D.assigned).holds := by
  let U := TypeAt.U E i
  let B := U.var.el.family j
  have start : ((B.close c).pull D.base.name.insert).holds :=
    U.specialize (B.close c) D.base.name e
  intro d h Γ x p
  exact D.base.name.insert.feed B c D.sort start h p

end GeneralIIR.Builder

/-! First projection. Its open beta rule is needed to form the second
judgement, whose left side and right side have different inferred types. -/
namespace GeneralIIR.Builder
variable {H : Requirement} {X : Type} {E : Stage H X} {i j k : Nat}

namespace Fibres

def back (D : Fibres E i j) := D.base.drop.comp D.total.drop
def prev (D : Fibres E i j) := D.pull D.back
def firstVar (D : Fibres E i j) : Value D.prev.base := D.base.var.pull D.total.drop
def pairVar (D : Fibres E i j) (p : Includes H Pairs) :=
  D.prev.pair p D.firstVar D.total.var

def close (D : Fibres E i j) (q : Clause D.total.bind k) :=
  D.base.close (D.total.close q)

def assign (D : Fibres E i j) (x : Value D.base) (y : Value (D.atPoint x)) :=
  x.insert.snoc D.total y

theorem feedValues (D : Fibres E i j) (q : Clause D.total.bind k)
    (x : Value D.base) (y : Value (D.atPoint x)) (e : (D.close q).holds) :
    (q.pull (D.assign x y)).holds := by
  have v : ((D.total.close q).pull x.insert).holds :=
    D.base.specialize (D.total.close q) x e
  intro d h Γ a p
  exact x.insert.feed D.total q y v h p

def firstBody (D : Fibres E i j) (p : Includes H Pairs) : Clause D.total.bind i :=
  ⟨D.prev.base, D.prev.fst p (D.pairVar p), D.firstVar⟩

def firstClause (D : Fibres E i j) (p : Includes H Pairs) := D.close (D.firstBody p)

end Fibres

def leftLaw (i j : Nat) :=
  let E := root Pairs
  closeBoth E i j ((skeleton E i j).firstClause id)

structure LeftRules (d : Display) : Prop extends Projections d where
  equation (i j : Nat) : (leftLaw i j).claim (.proj₁ i j) d

theorem Fibres.firstBeta (D : Fibres E i j) (h : Includes H LeftRules)
    (x : Value D.base) (y : Value (D.atPoint x)) :
    (D.fst (fun p => (h p).toPairs) (D.pair (fun p => (h p).toPairs) x y)).Path x := by
  let t : Includes H Pairs := fun p => (h p).toPairs
  let c := (skeleton E i j).firstClause t
  have whole : (closeBoth E i j c).holds := by
    intro d a Γ z p
    exact (leftLaw i j).perform E (.proj₁ i j) t (fun s => (h s).equation i j) a p
  have mid : (D.firstClause t).holds := by
    intro d a Γ z p
    exact D.feed c whole a p
  intro d a Γ z p
  exact D.feedValues (D.firstBody t) x y mid a p

theorem exactLeft (i j : Nat) :
    ((leftLaw i j).ty.code () []).erase = IIR.Write.run (IIR.Write.leftEq i j).ty ∧
    ((leftLaw i j).lhs.code () []).erase = IIR.Write.run (IIR.Write.leftEq i j).lhs ∧
    ((leftLaw i j).rhs.code () []).erase = IIR.Write.run (IIR.Write.leftEq i j).rhs :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Builder

/-! The open first-projection law supplies an actual judgemental conversion
in the family B. No identity reflection or comparison of erasures is used. -/
namespace GeneralIIR.Builder
variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat}

namespace Fibres

def atPair (D : Fibres E i j) (h : Includes H LeftRules)
    (x : Value D.base) (y : Value (D.atPoint x)) : Value (D.atPoint x) :=
  let p : Includes H Pairs := fun e => (h e).toPairs
  let e := D.snd (fun e => (h e).toProjections) (D.pair p x y)
  e.cast (D.base.respect j D.sort (D.firstBeta h x y))

def secondBody (D : Fibres E i j) (p : Includes H LeftRules) : Clause D.total.bind j :=
  ⟨D.prev.atPoint D.firstVar, D.prev.atPair p D.firstVar D.total.var, D.total.var⟩

def secondClause (D : Fibres E i j) (p : Includes H LeftRules) := D.close (D.secondBody p)

def rebuilt (D : Fibres E i j) (p : Includes H Projections)
    (z : Value (D.sigma (fun x => (p x).toSums))) :=
  let h : Includes H Pairs := fun x => (p x).toPairs
  D.pair h (D.fst h z) (D.snd p z)

def etaBody (D : Fibres E i j) (p : Includes H Projections) :=
  let S := D.sigma (fun x => (p x).toSums)
  let l := (D.pull S.drop).rebuilt p S.var
  Clause.mk (S.pull S.drop) l S.var

def etaClause (D : Fibres E i j) (p : Includes H Projections) :=
  let S := D.sigma (fun x => (p x).toSums)
  S.close (D.etaBody p)

end Fibres

def rightLaw (i j : Nat) :=
  let E := root LeftRules
  closeBoth E i j ((skeleton E i j).secondClause id)

def etaLaw (i j : Nat) :=
  let E := root Projections
  closeBoth E i j ((skeleton E i j).etaClause id)

structure PairRules (d : Display) : Prop extends LeftRules d where
  secondEq (i j : Nat) : (rightLaw i j).claim (.proj₂ i j) d
  etaEq (i j : Nat) : (etaLaw i j).claim (.surjective i j) d

set_option maxHeartbeats 1200000 in
theorem Fibres.secondBeta (D : Fibres E i j) (h : Includes H PairRules)
    (x : Value D.base) (y : Value (D.atPoint x)) :
    (D.atPair (fun p => (h p).toLeftRules) x y).Path y := by
  let t : Includes H LeftRules := fun p => (h p).toLeftRules
  let c := (skeleton E i j).secondClause t
  have whole : (closeBoth E i j c).holds := by
    intro d a Γ z p
    exact (rightLaw i j).perform E (.proj₂ i j) t (fun s => (h s).secondEq i j) a p
  have mid : (D.secondClause t).holds := by
    intro d a Γ z p
    exact D.feed c whole a p
  intro d a Γ z p
  exact D.feedValues (D.secondBody t) x y mid a p

set_option maxHeartbeats 1200000 in
theorem Fibres.eta (D : Fibres E i j) (h : Includes H PairRules)
    (z : Value (D.sigma (fun x => (h x).toSums))) :
    (D.rebuilt (fun x => (h x).toProjections) z).Path z := by
  let t : Includes H Projections := fun p => (h p).toProjections
  let c := (skeleton E i j).etaClause t
  have whole : (closeBoth E i j c).holds := by
    intro d a Γ x p
    exact (etaLaw i j).perform E (.surjective i j) t (fun s => (h s).etaEq i j) a p
  have mid : (D.etaClause t).holds := by
    intro d a Γ x p
    exact D.feed c whole a p
  intro d a Γ x p
  exact (D.sigma (fun y => (h y).toSums)).specialize (D.etaBody t) z mid a p

def Literal {J : Requirement} {k : Nat} (c : Clause (root J) k) (r : IIR.Rule) : Prop :=
  (c.ty.code () []).erase = IIR.Write.run r.law.ty ∧
  (c.lhs.code () []).erase = IIR.Write.run r.law.lhs ∧
  (c.rhs.code () []).erase = IIR.Write.run r.law.rhs

theorem exactRight (i j : Nat) : Literal (rightLaw i j) (.proj₂ i j) := ⟨rfl,rfl,rfl⟩
theorem exactEta (i j : Nat) : Literal (etaLaw i j) (.surjective i j) := ⟨rfl,rfl,rfl⟩

end GeneralIIR.Builder

/-! The identity family, reflexivity and the motive of J. -/
namespace GeneralIIR.Builder
variable {H : Requirement} {X Y : Type} {E : Stage H X} {F : Stage H Y} {i j : Nat}

def TypeAt.relation (A : TypeAt E i) := A.arrow (A.family i)
def eqTy (i : Nat) :=
  let T := TypeAt.U (root empty) i
  T.pi T.var.el.relation

structure Idents (d : Display) : Prop where
  eq (i : Nat) : (eqTy i).row (.eq i) d

def TypeAt.eqTyAt (A : TypeAt E i) (h : Includes H Idents) (x y : Value A) : TypeAt E i :=
  let t := (eqTy i).symbol E (.eq i) (fun _ => True.intro) (fun p => (h p).eq i)
  let U := TypeAt.U E i
  let f := U.cut U.var.el.relation t A.name
  A.fibre i (A.call (A.family i) f x) y

def TypeAt.diagn (A : TypeAt E i) (h : Includes H Idents) :=
  (A.pull A.drop).eqTyAt h A.var A.var

def reflTy (i : Nat) :=
  let U := TypeAt.U (root Idents) i
  let A := U.var.el
  U.pi (A.pi (A.diagn id))

structure Reflections (d : Display) : Prop extends Idents d where
  reflexive (i : Nat) : (reflTy i).row (.refl i) d

def TypeAt.reflexive (A : TypeAt E i) (h : Includes H Reflections) (x : Value A) :
    Value (A.eqTyAt (fun p => (h p).toIdents) x x) :=
  let s : Includes H Idents := fun p => (h p).toIdents
  let u := (reflTy i).symbol E (.refl i) s (fun p => (h p).reflexive i)
  let U := TypeAt.U E i
  let B := U.var.el
  A.cut (A.diagn s) (U.cut (B.pi (B.diagn s)) u A.name) x

structure Mark (E : Stage H X) (i : Nat) where
  base : TypeAt E i
  elem : Value base

def Mark.pull (m : Mark F i) (f : Move E F) : Mark E i :=
  ⟨m.base.pull f,m.elem.pull f⟩

def Mark.same (m : Mark E i) (h : Includes H Reflections) (t : Value m.base) :=
  m.base.eqTyAt (fun p => (h p).toIdents) m.elem t

def Mark.joint (m : Mark E i) (h : Includes H Reflections) :=
  (m.pull m.base.drop).same h m.base.var

def Mark.motive (m : Mark E i) (h : Includes H Reflections) (j : Nat) :=
  m.base.pi ((m.joint h).family j)

def Mark.result (m : Mark E i) (h : Includes H Reflections) (j : Nat)
    (P : Value (m.motive h j)) (y : Value m.base) (p : Value (m.same h y)) : TypeAt E j :=
  (m.same h y).fibre j (m.base.cut ((m.joint h).family j) P y) p

def Mark.refl (m : Mark E i) (h : Includes H Reflections) :=
  m.base.reflexive h m.elem

def Mark.start (m : Mark E i) (h : Includes H Reflections) (j : Nat)
    (P : Value (m.motive h j)) := m.result h j P m.elem (m.refl h)

def Mark.endAt (m : Mark E i) (h : Includes H Reflections) (j : Nat)
    (P : Value (m.motive h j)) (y : Value m.base) :=
  let B := m.same h y
  (m.pull B.drop).result h j (P.pull B.drop) (y.pull B.drop) B.var

def Mark.function (m : Mark E i) (h : Includes H Reflections) (j : Nat)
    (P : Value (m.motive h j)) (y : Value m.base) :=
  (m.same h y).pi (m.endAt h j P y)

def Mark.body (m : Mark E i) (h : Includes H Reflections) (j : Nat)
    (P : Value (m.motive h j)) :=
  (m.pull m.base.drop).function h j (P.pull m.base.drop) m.base.var

def Mark.caseType (m : Mark E i) (h : Includes H Reflections) (j : Nat)
    (P : Value (m.motive h j)) :=
  (m.start h j P).arrow (m.base.pi (m.body h j P))

def Mark.sch (m : Mark E i) (h : Includes H Reflections) (j : Nat) :=
  let B := m.motive h j
  (m.pull B.drop).caseType h j B.var

def Mark.induction (m : Mark E i) (h : Includes H Reflections) (j : Nat) :=
  (m.motive h j).pi (m.sch h j)

def TypeAt.focus (A : TypeAt E i) : Mark A.bind i := ⟨A.pull A.drop,A.var⟩

def TypeAt.paths (A : TypeAt E i) (h : Includes H Reflections) (j : Nat) :=
  A.pi (A.focus.induction h j)

def pathTy (i j : Nat) :=
  let U := TypeAt.U (root Reflections) i
  U.pi (U.var.el.paths id j)

theorem exactIdentity (i j : Nat) :
    ((eqTy i).code () []).erase = (IIR.Symbol.eq i).type ∧
    ((reflTy i).code () []).erase = (IIR.Symbol.refl i).type ∧
    ((pathTy i j).code () []).erase = (IIR.Symbol.path i j).type :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Builder

/-! One substitution may both specialize the hypotheses on a table
and supply variables. This keeps the formal telescope of a primitive
independent of its context of use. -/
namespace GeneralIIR.Builder
open Section

variable {H J K' : Requirement} {X Y Z : Type}
    {E : Stage H X} {F : Stage J Y} {G : Stage K' Z} {i j : Nat}

structure Bridge (E : Stage H X) (F : Stage J Y) where
  pre : Includes H J
  fn : X → Y
  ok : ∀ {d} (p : H d), Arrow (E.site d p) (F.site d (pre p)) fn

def Bridge.top (E : Stage H X) (p : Includes H J) : Bridge E (root J) :=
  ⟨p,fun _ => (),fun _ => pointMap _⟩

def Move.asBridge {D : Stage H Y} (s : Move E D) : Bridge E D :=
  ⟨id,s.fn,fun h => s.ok h⟩

def Bridge.comp (g : Bridge F G) (f : Bridge E F) : Bridge E G :=
  ⟨fun p => g.pre (f.pre p),g.fn ∘ f.fn, fun p => (g.ok (f.pre p)).comp (f.ok p)⟩

def TypeAt.over (a : TypeAt F i) (m : Bridge E F) : TypeAt E i :=
  ⟨a.code ∘ m.fn, fun p => (a.ok (m.pre p)).pull (m.ok p)⟩

def Value.over {a : TypeAt F i} (v : Value a) (m : Bridge E F) : Value (a.over m) :=
  ⟨v.code ∘ m.fn,fun p => (v.ok (m.pre p)).pull (m.ok p)⟩

def Clause.over (c : Clause F i) (m : Bridge E F) : Clause E i :=
  ⟨c.ty.over m, c.lhs.over m, c.rhs.over m⟩

def Bridge.lift (f : Bridge E F) (a : TypeAt F i) : Bridge (a.over f).bind a.bind where
  pre := f.pre
  fn p := (f.fn p.1,p.2)
  ok h := by
    constructor
    · exact fun p => ⟨(f.ok h).pt p.pos,p.use,p.weaken⟩
    · exact fun p => ⟨⟨(f.ok h).pt p.left.pos,p.left.use,p.left.weaken⟩,
        ⟨(f.ok h).pt p.right.pos,p.right.use,p.right.weaken⟩,
        (f.ok h).link p.base,p.top⟩

def Bridge.snoc (f : Bridge E F) (a : TypeAt F i) (t : Value (a.over f)) : Bridge E a.bind :=
  (f.lift a).comp t.insert.asBridge

def Bridge.apply (f : Bridge E F) (a : TypeAt F i) (b : TypeAt a.bind j)
    (u : Value ((a.pi b).over f)) (t : Value (a.over f)) :
    Value (b.over (f.snoc a t)) := (a.over f).cut (b.over (f.lift a)) u t

theorem Bridge.feed (f : Bridge E F) (a : TypeAt F i) (c : Clause a.bind j)
    (t : Value (a.over f)) (e : ((a.close c).over f).holds) :
    (c.over (f.snoc a t)).holds := by
  intro d h Γ x p
  exact @TypeAt.specialize H X E _ _ (a.over f) (c.over (f.lift a)) t e d h Γ x p

theorem Bridge.start (E : Stage H X) (p : Includes H J) (q : Clause (root J) i) (r : IIR.Rule)
    (claim : Includes H (q.claim r)) : (q.over (Bridge.top E p)).holds := by
  intro d h Γ x z
  exact q.perform E r p claim h z

end GeneralIIR.Builder
