module

public import IIR.Constructors.DependentTypes

@[expose] public section

set_option autoImplicit false

/-! Dependent path elimination and the two endpoints of its beta law. -/
namespace GeneralIIR.Builder
variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat}

structure Paths (d : Display) : Prop extends Reflections d where
  scheme (i j : Nat) : (pathTy i j).row (.path i j) d

theorem underlying (h : Includes H Paths) : Includes H Reflections :=
  fun e => (h e).toReflections

set_option maxHeartbeats 1600000 in
def Mark.reduce (m : Mark E i) (h : Includes H Paths) (j : Nat)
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

def Mark.rawJ (m : Mark E i) (h : Includes H Paths) (j : Nat)
    (P : Value (m.motive (underlying h) j)) (r : Value (m.start (underlying h) j P))
    (y : Value m.base) (e : Value (m.same (underlying h) y)) :
    Value (m.result (underlying h) j P y e) :=
  let t : Includes H Reflections := underlying h
  let f := (m.start t j P).call (m.base.pi (m.body t j P)) (m.reduce h j P) r
  let g := m.base.cut (m.body t j P) f y
  (m.same t y).cut (m.endAt t j P y) g e

def formalJ (i j : Nat) :=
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
def Mark.eliminate (m : Mark E i) (h : Includes H Paths) (j : Nat)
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

def Mark.stepLaw (m : Mark E i) (h : Includes H Paths) (j : Nat)
    (P : Value (m.motive (underlying h) j)) (r : Value (m.start (underlying h) j P)) :
    Clause E j :=
  ⟨_,m.eliminate h j P r m.elem (m.refl (underlying h)),r⟩

def Mark.givenMotive (m : Mark E i) (h : Includes H Paths) (j : Nat)
    (P : Value (m.motive (underlying h) j)) :=
  let R := m.start (underlying h) j P
  R.close ((m.pull R.drop).stepLaw h j (P.pull R.drop) R.var)

def Mark.givenStart (m : Mark E i) (h : Includes H Paths) (j : Nat) :=
  let M := m.motive (underlying h) j
  M.close ((m.pull M.drop).givenMotive h j M.var)

def TypeAt.givenType (A : TypeAt E i) (h : Includes H Paths) (j : Nat) :=
  A.close (A.focus.givenStart h j)

def pathLaw (i j : Nat) :=
  let U := TypeAt.U (root Paths) i
  U.close (U.var.el.givenType id j)

theorem exactPathLaw (i j : Nat) :
    ((pathLaw i j).ty.code () []).erase = IIR.Write.run (IIR.Write.pathEq i j).ty ∧
    ((pathLaw i j).lhs.code () []).erase = IIR.Write.run (IIR.Write.pathEq i j).lhs ∧
    ((pathLaw i j).rhs.code () []).erase = IIR.Write.run (IIR.Write.pathEq i j).rhs :=
  ⟨rfl,rfl,rfl⟩

end GeneralIIR.Builder

/-! The open beta of J instantiated with a dependent motive. -/
namespace GeneralIIR.Builder

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat}

structure PathRules (d : Display) : Prop extends Paths d where
  computation (i j : Nat) : (pathLaw i j).claim (.transport i j) d
end GeneralIIR.Builder

/-! The ordinary part of the fixed signature. The additional signature
can be supplied later without changing any of these rows. -/
namespace GeneralIIR.Builder

structure Ordinary (d : Display) : Prop extends TwoRules d, PathRules d where
  pairs : PairRules d
  soleEq (i : Nat) : (sole i).claim (.singleton i) d

def ordinaryType (s : IIR.Symbol) : Option Entry := match s with
  | .sigma i j => some (sigmaTy i j).entry
  | .pair i j => some (pairTy i j).entry
  | .fst i j => some (firstTy i j).entry
  | .snd i j => some (secondTy i j).entry
  | .unit i => some (level i).entry
  | .star i => some (oneTy i).entry
  | .bool => some (level 0).entry
  | .yes | .no => some bitTy.entry
  | .cases i => some (splitTy i).entry
  | .eq i => some (eqTy i).entry
  | .refl i => some (reflTy i).entry
  | .path i j => some (pathTy i j).entry
  | _ => none

def ordinaryLaw (r : IIR.Rule) : Option Equation := match r with
  | .proj₁ i j => some (leftLaw i j).equation
  | .proj₂ i j => some (rightLaw i j).equation
  | .surjective i j => some (etaLaw i j).equation
  | .transport i j => some (pathLaw i j).equation
  | .boolean i b => some (boolLaw i b).equation
  | .singleton i => some (sole i).equation
  | _ => none

def extend (p : Catalogue) : Catalogue where
  types s := (ordinaryType s).getD (p.types s)
  laws r := (ordinaryLaw r).getD (p.laws r)

theorem extended (p : Catalogue) : Ordinary (extend p).display where
  one _ := ⟨rfl,rfl⟩
  two := ⟨rfl,rfl⟩
  star _ := ⟨rfl,rfl⟩
  yes := ⟨rfl,rfl⟩
  no := ⟨rfl,rfl⟩
  choose _ := ⟨rfl,rfl⟩
  equation _ _ := ⟨rfl,rfl,rfl⟩
  soleEq _ := ⟨rfl,rfl,rfl⟩
  pairs := {
    sigma _ _ := ⟨rfl,rfl⟩
    pair _ _ := ⟨rfl,rfl⟩
    first _ _ := ⟨rfl,rfl⟩
    second _ _ := ⟨rfl,rfl⟩
    equation _ _ := ⟨rfl,rfl,rfl⟩
    secondEq _ _ := ⟨rfl,rfl,rfl⟩
    etaEq _ _ := ⟨rfl,rfl,rfl⟩ }
  eq _ := ⟨rfl,rfl⟩
  reflexive _ := ⟨rfl,rfl⟩
  scheme _ _ := ⟨rfl,rfl⟩
  computation _ _ := ⟨rfl,rfl,rfl⟩

end GeneralIIR.Builder

/-! The open beta of J instantiated with a dependent motive. -/
namespace GeneralIIR.Builder

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat}

set_option maxHeartbeats 400000
theorem beginning (h : Includes H PathRules) (i j : Nat) (E : Stage H X) :
    ((TypeAt.U E i).close ((TypeAt.U E i).var.el.givenType (fun p => (h p).toPaths) j)).holds := by
  intro d a Γ x p
  exact (pathLaw i j).perform E (.transport i j) (fun p => (h p).toPaths)
    (fun z => (h z).computation i j) a p

theorem Mark.beta (m : Mark E i) (h : Includes H PathRules) (j : Nat)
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

end GeneralIIR.Builder

/-! Every completion of the catalogue validates its ordinary rows
before any additional rows are checked. -/
namespace GeneralIIR.Builder
variable {H : Requirement} {X : Type} {E : Stage H X}

theorem unique (h : Includes H Ordinary) (i : Nat)
    (x : Value (one E (fun p => (h p).toAtoms) i)) :
    x.Path (star E (fun p => (h p).toPoints) i) := by
  let t : Includes H Points := fun p => (h p).toPoints
  let U := one E (fun p => (h p).toAtoms) i
  let c := Clause.mk (U.pull U.drop) U.var (star U.bind t i)
  have l : (U.close c).holds := by
    intro d a Γ z p
    exact (sole i).perform E (.singleton i) t (fun q => (h q).soleEq i) a p
  intro d a Γ z p
  exact U.specialize c x l a p

theorem beforeType (p : Catalogue) (s : IIR.Symbol) (e : ordinaryType s ≠ none) :
    ((extend p).types s).before (extend p).display := by
  have h := extended p
  cases s <;> first
    | exact False.elim (e rfl)
    | exact True.intro
    | exact h.toAtoms
    | exact h.toPoints
    | exact h.toIdents
    | exact h.toReflections
    | exact h.pairs.toSums
    | exact h.pairs.toPairs

theorem beforeLaw (p : Catalogue) (r : IIR.Rule) (e : ordinaryLaw r ≠ none) :
    ((extend p).laws r).before (extend p).display := by
  have h := extended p
  cases r <;> first
    | exact False.elim (e rfl)
    | exact h.toPoints
    | exact h.toBranches
    | exact h.toPaths
    | exact h.pairs.toPairs
    | exact h.pairs.toProjections
    | exact h.pairs.toLeftRules

theorem beforeErases (p : Catalogue) (s : IIR.Symbol) (e : ordinaryType s ≠ none) :
    ((extend p).display.type s).erase = s.type := by
  cases s <;> first | exact False.elim (e rfl) | rfl

theorem beforeLiteral (p : Catalogue) (r : IIR.Rule) (e : ordinaryLaw r ≠ none) :
    Literal ((extend p).laws r).law r := by
  cases r <;> first
    | exact False.elim (e rfl)
    | exact exactLeft _ _
    | exact exactRight _ _
    | exact exactEta _ _
    | exact exactPathLaw _ _
    | exact exactBoolLaw _ _
    | exact ⟨rfl,rfl,rfl⟩

end GeneralIIR.Builder
