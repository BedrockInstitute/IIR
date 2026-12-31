module

public import IIR.Tight.SimpleTypes

@[expose] public section

set_option autoImplicit false

/-! First projection. Its open beta rule is needed to form the second
judgement, whose left side and right side have different inferred types. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {i j k : Nat} [Fits i] [Fits j]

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

def leftLaw (i j : Nat) [Fits i] [Fits j] :=
  let E := root Pairs
  closeBoth E i j ((skeleton E i j).firstClause id)

structure LeftRules (d : Display) : Prop extends Projections d where
  equation (i j : Nat) [Fits i] [Fits j] : (leftLaw i j).claim (.proj₁ i j) d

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

theorem exactLeft (i j : Nat) [Fits i] [Fits j] :
    ((leftLaw i j).ty.code () []).erase = IIR.Write.run (IIR.Write.leftEq i j).ty ∧
    ((leftLaw i j).lhs.code () []).erase = IIR.Write.run (IIR.Write.leftEq i j).lhs ∧
    ((leftLaw i j).rhs.code () []).erase = IIR.Write.run (IIR.Write.leftEq i j).rhs :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder

/-! The open first-projection law supplies an actual judgemental conversion
in the family B. No identity reflection or comparison of erasures is used. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat} [Fits i] [Fits j]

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

def rightLaw (i j : Nat) [Fits i] [Fits j] :=
  let E := root LeftRules
  closeBoth E i j ((skeleton E i j).secondClause id)

def etaLaw (i j : Nat) [Fits i] [Fits j] :=
  let E := root Projections
  closeBoth E i j ((skeleton E i j).etaClause id)

structure PairRules (d : Display) : Prop extends LeftRules d where
  secondEq (i j : Nat) [Fits i] [Fits j] : (rightLaw i j).claim (.proj₂ i j) d
  etaEq (i j : Nat) [Fits i] [Fits j] : (etaLaw i j).claim (.surjective i j) d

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

theorem exactRight (i j : Nat) [Fits i] [Fits j] : Literal (rightLaw i j) (.proj₂ i j) := ⟨rfl,rfl,rfl⟩
theorem exactEta (i j : Nat) [Fits i] [Fits j] : Literal (etaLaw i j) (.surjective i j) := ⟨rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder

/-! The identity family, reflexivity and the motive of J. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
variable {H : Requirement} {X Y : Type} {E : Stage H X} {F : Stage H Y} {i j : Nat} [Fits i] [Fits j]

def TypeAt.relation (A : TypeAt E i) := A.arrow (A.family i)
def eqTy (i : Nat) [Fits i] :=
  let T := TypeAt.U (root empty) i
  T.pi T.var.el.relation

structure Idents (d : Display) : Prop where
  eq (i : Nat) [Fits i] : (eqTy i).row (.eq i) d

def TypeAt.eqTyAt (A : TypeAt E i) (h : Includes H Idents) (x y : Value A) : TypeAt E i :=
  let t := (eqTy i).symbol E (.eq i) (fun _ => True.intro) (fun p => (h p).eq i)
  let U := TypeAt.U E i
  let f := U.cut U.var.el.relation t A.name
  A.fibre i (A.call (A.family i) f x) y

def TypeAt.diagn (A : TypeAt E i) (h : Includes H Idents) :=
  (A.pull A.drop).eqTyAt h A.var A.var

def reflTy (i : Nat) [Fits i] :=
  let U := TypeAt.U (root Idents) i
  let A := U.var.el
  U.pi (A.pi (A.diagn id))

structure Reflections (d : Display) : Prop extends Idents d where
  reflexive (i : Nat) [Fits i] : (reflTy i).row (.refl i) d

def TypeAt.reflexive (A : TypeAt E i) (h : Includes H Reflections) (x : Value A) :
    Value (A.eqTyAt (fun p => (h p).toIdents) x x) :=
  let s : Includes H Idents := fun p => (h p).toIdents
  let u := (reflTy i).symbol E (.refl i) s (fun p => (h p).reflexive i)
  let U := TypeAt.U E i
  let B := U.var.el
  A.cut (A.diagn s) (U.cut (B.pi (B.diagn s)) u A.name) x

structure Mark (E : Stage H X) (i : Nat) [Fits i] where
  base : TypeAt E i
  elem : Value base

def Mark.pull (m : Mark F i) (f : Move E F) : Mark E i :=
  ⟨m.base.pull f,m.elem.pull f⟩

def Mark.same (m : Mark E i) (h : Includes H Reflections) (t : Value m.base) :=
  m.base.eqTyAt (fun p => (h p).toIdents) m.elem t

def Mark.joint (m : Mark E i) (h : Includes H Reflections) :=
  (m.pull m.base.drop).same h m.base.var

def Mark.motive (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j] :=
  m.base.pi ((m.joint h).family j)

def Mark.result (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j]
    (P : Value (m.motive h j)) (y : Value m.base) (p : Value (m.same h y)) : TypeAt E j :=
  (m.same h y).fibre j (m.base.cut ((m.joint h).family j) P y) p

def Mark.refl (m : Mark E i) (h : Includes H Reflections) :=
  m.base.reflexive h m.elem

def Mark.start (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j]
    (P : Value (m.motive h j)) := m.result h j P m.elem (m.refl h)

def Mark.endAt (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j]
    (P : Value (m.motive h j)) (y : Value m.base) :=
  let B := m.same h y
  (m.pull B.drop).result h j (P.pull B.drop) (y.pull B.drop) B.var

def Mark.function (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j]
    (P : Value (m.motive h j)) (y : Value m.base) :=
  (m.same h y).pi (m.endAt h j P y)

def Mark.body (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j]
    (P : Value (m.motive h j)) :=
  (m.pull m.base.drop).function h j (P.pull m.base.drop) m.base.var

def Mark.caseType (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j]
    (P : Value (m.motive h j)) :=
  (m.start h j P).arrow (m.base.pi (m.body h j P))

def Mark.sch (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j] :=
  let B := m.motive h j
  (m.pull B.drop).caseType h j B.var

def Mark.induction (m : Mark E i) (h : Includes H Reflections) (j : Nat) [Fits j] :=
  (m.motive h j).pi (m.sch h j)

def TypeAt.focus (A : TypeAt E i) : Mark A.bind i := ⟨A.pull A.drop,A.var⟩

def TypeAt.paths (A : TypeAt E i) (h : Includes H Reflections) (j : Nat) [Fits j] :=
  A.pi (A.focus.induction h j)

def pathTy (i j : Nat) [Fits i] [Fits j] :=
  let U := TypeAt.U (root Reflections) i
  U.pi (U.var.el.paths id j)

theorem exactIdentity (i j : Nat) [Fits i] [Fits j] :
    ((eqTy i).code () []).erase = (IIR.Symbol.eq i).type ∧
    ((reflTy i).code () []).erase = (IIR.Symbol.refl i).type ∧
    ((pathTy i j).code () []).erase = (IIR.Symbol.path i j).type :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder

/-! Dependent path elimination and the two endpoints of its beta law. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat} [Fits i] [Fits j]

structure Paths (d : Display) : Prop extends Reflections d where
  scheme (i j : Nat) [Fits i] [Fits j] : (pathTy i j).row (.path i j) d

theorem underlying (h : Includes H Paths) : Includes H Reflections :=
  fun e => (h e).toReflections

set_option maxHeartbeats 1600000 in
def Mark.reduce (m : Mark E i) (h : Includes H Paths) (j : Nat) [Fits j]
    (P : Value (m.motive (underlying h) j)) :
    Value (m.caseType (underlying h) j P) :=
  let t : Includes H Reflections := underlying h
  let u := (pathTy i j).symbol E (.path i j) t (fun p => (h p).scheme i j)
  let U := TypeAt.U E i
  let f := U.cut (U.var.el.paths t j) u m.base.name
  let A := U.var.el
  let θ := m.base.name.insert
  let g := θ.apply A (A.focus.induction t j) f m.elem
  (θ.snoc A m.elem).apply (A.focus.motive t j) (A.focus.sch t j) g P

def Mark.rawJ (m : Mark E i) (h : Includes H Paths) (j : Nat) [Fits j]
    (P : Value (m.motive (underlying h) j)) (r : Value (m.start (underlying h) j P))
    (y : Value m.base) (e : Value (m.same (underlying h) y)) :
    Value (m.result (underlying h) j P y e) :=
  let t : Includes H Reflections := underlying h
  let f := (m.start t j P).call (m.base.pi (m.body t j P)) (m.reduce h j P) r
  let g := m.base.cut (m.body t j P) f y
  (m.same t y).cut (m.endAt t j P y) g e

def formalJ (i j : Nat) [Fits i] [Fits j] :=
  let U := TypeAt.U (root Paths) i
  let m := U.var.el.focus
  let L := m.motive Paths.toReflections j
  let n := m.pull L.drop
  let R := n.start Paths.toReflections j L.var
  let a := n.pull R.drop
  let Y := a.base
  let b := a.pull Y.drop
  let W := b.same Paths.toReflections Y.var
  let c := b.pull W.drop
  c.rawJ id j (((L.var.pull R.drop).pull Y.drop).pull W.drop)
    ((R.var.pull Y.drop).pull W.drop) (Y.var.pull W.drop) W.var

set_option maxHeartbeats 800000 in
def Mark.eliminate (m : Mark E i) (h : Includes H Paths) (j : Nat) [Fits j]
    (P : Value (m.motive (underlying h) j)) (r : Value (m.start (underlying h) j P))
    (y : Value m.base) (e : Value (m.same (underlying h) y)) :
    Value (m.result (underlying h) j P y e) :=
  let U := TypeAt.U (root Paths) i
  let a := U.var.el.focus
  let L := a.motive Paths.toReflections j
  let b := a.pull L.drop
  let R := b.start Paths.toReflections j L.var
  let c := b.pull R.drop
  let Y := c.base
  let W := (c.pull Y.drop).same Paths.toReflections Y.var
  let f := (Bridge.top E h).snoc U m.base.name
  let g := (f.snoc U.var.el m.elem).snoc L P
  let k := ((g.snoc R r).snoc Y y).snoc W e
  (formalJ i j).over k

def Mark.stepLaw (m : Mark E i) (h : Includes H Paths) (j : Nat) [Fits j]
    (P : Value (m.motive (underlying h) j)) (r : Value (m.start (underlying h) j P)) :
    Clause E j :=
  ⟨_,m.eliminate h j P r m.elem (m.refl (underlying h)),r⟩

def Mark.givenMotive (m : Mark E i) (h : Includes H Paths) (j : Nat) [Fits j]
    (P : Value (m.motive (underlying h) j)) :=
  let R := m.start (underlying h) j P
  R.close ((m.pull R.drop).stepLaw h j (P.pull R.drop) R.var)

def Mark.givenStart (m : Mark E i) (h : Includes H Paths) (j : Nat) [Fits j] :=
  let M := m.motive (underlying h) j
  M.close ((m.pull M.drop).givenMotive h j M.var)

def TypeAt.givenType (A : TypeAt E i) (h : Includes H Paths) (j : Nat) [Fits j] :=
  A.close (A.focus.givenStart h j)

def pathLaw (i j : Nat) [Fits i] [Fits j] :=
  let U := TypeAt.U (root Paths) i
  U.close (U.var.el.givenType id j)

theorem exactPathLaw (i j : Nat) [Fits i] [Fits j] :
    ((pathLaw i j).ty.code () []).erase = IIR.Write.run (IIR.Write.pathEq i j).ty ∧
    ((pathLaw i j).lhs.code () []).erase = IIR.Write.run (IIR.Write.pathEq i j).lhs ∧
    ((pathLaw i j).rhs.code () []).erase = IIR.Write.run (IIR.Write.pathEq i j).rhs :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder

/-! The open beta of J instantiated with a dependent motive. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat} [Fits i] [Fits j]

structure PathRules (d : Display) : Prop extends Paths d where
  computation (i j : Nat) [Fits i] [Fits j] : (pathLaw i j).claim (.transport i j) d
end GeneralIIR.Tight.Builder

/-! The open beta of J instantiated with a dependent motive. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat} [Fits i] [Fits j]

set_option maxHeartbeats 400000
theorem beginning (h : Includes H PathRules) (i j : Nat) [Fits i] [Fits j] (E : Stage H X) :
    ((TypeAt.U E i).close ((TypeAt.U E i).var.el.givenType (fun p => (h p).toPaths) j)).holds := by
  intro d a Γ x p
  exact (pathLaw i j).perform E (.transport i j) (fun p => (h p).toPaths)
    (fun z => (h z).computation i j) a p

theorem Mark.beta (m : Mark E i) (h : Includes H PathRules) (j : Nat) [Fits j]
    (P : Value (m.motive (fun p => (h p).toReflections) j))
    (r : Value (m.start (fun p => (h p).toReflections) j P)) :
    (m.stepLaw (fun p => (h p).toPaths) j P r).holds := by
  let t : Includes H Paths := fun p => (h p).toPaths
  let U := TypeAt.U E i
  let A := U.var.el
  let K := A.focus
  let L := K.motive (underlying t) j
  let K' := K.pull L.drop
  let R := K'.start (underlying t) j L.var
  let q := (K'.pull R.drop).stepLaw t j (L.var.pull R.drop) R.var
  have start : (U.close (A.givenType t j)).holds := beginning h i j E
  let f := m.base.name.insert
  have e : ((A.givenType t j).pull f).holds :=
    U.specialize _ m.base.name start
  let g := f.snoc A m.elem
  have e' : ((K.givenStart t j).pull g).holds := by
    intro d a Γ x p
    exact f.feed A (K.givenStart t j) m.elem e a p
  let k := g.snoc L P
  have e'' : ((R.close q).pull k).holds := by
    intro d a Γ x p
    exact g.feed L (R.close q) P e' a p
  intro d a Γ x p
  exact k.feed R q r e'' a p

end GeneralIIR.Tight.Builder
