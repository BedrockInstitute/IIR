module

public import IIR.Tight.OrdinarySignatures

@[expose] public section

set_option autoImplicit false

/-! Constant declarations with no dependencies, their constructors, and
a genuine object-level dependent boolean eliminator. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel] [Fits 0]
open GeneralIIR.Tight.Section

variable {H : Requirement} {X : Type} {E : Stage H X} {i : Nat} [Fits i]

instance maxFits {i j : Nat} [Fits i] [Fits j] : Fits (max i j) :=
  ⟨by have := Fits.tall (i := i); have := Fits.tall (i := j); omega⟩

def level (i : Nat) [Fits i] := TypeAt.U (root empty) i

def atom (E : Stage H X) (s : IIR.Symbol) (i : Nat) [Fits i]
    (a : Includes H ((level i).row s)) : TypeAt E i :=
  ((level i).symbol E s (fun _ => True.intro) a).el

structure Atoms (d : Display) : Prop where
  one (i : Nat) [Fits i] : (level i).row (.unit i) d
  two : (level 0).row .bool d

def one (E : Stage H X) (h : Includes H Atoms) (i : Nat) [Fits i] : TypeAt E i :=
  atom E (.unit i) i (fun p => (h p).one i)

def bit (E : Stage H X) (h : Includes H Atoms) : TypeAt E 0 :=
  atom E .bool 0 (fun p => (h p).two)

def oneTy (i : Nat) [Fits i] := one (root Atoms) id i
def bitTy := bit (root Atoms) id

structure Points (d : Display) : Prop extends Atoms d where
  star (i : Nat) [Fits i] : (oneTy i).row (.star i) d
  yes : bitTy.row .yes d
  no : bitTy.row .no d

def star (E : Stage H X) (h : Includes H Points) (i : Nat) [Fits i] :
    Value (one E (fun p => (h p).toAtoms) i) :=
  (oneTy i).symbol E (.star i) (fun p => (h p).toAtoms) (fun p => (h p).star i)

def yes (E : Stage H X) (h : Includes H Points) :
    Value (bit E (fun p => (h p).toAtoms)) :=
  bitTy.symbol E .yes (fun p => (h p).toAtoms) (fun p => (h p).yes)

def no (E : Stage H X) (h : Includes H Points) :
    Value (bit E (fun p => (h p).toAtoms)) :=
  bitTy.symbol E .no (fun p => (h p).toAtoms) (fun p => (h p).no)

def sole (i : Nat) [Fits i] : Clause (root Points) (max i i) :=
  let A := one (root Points) Points.toAtoms i
  A.close (j := i) ⟨_, A.var, star A.bind id i⟩

def boolPred (E : Stage H X) (h : Includes H Points) (i : Nat) [Fits i] :=
  (bit E (fun p => (h p).toAtoms)).arrow (TypeAt.U E i)

def atBit (h : Includes H Points) (i : Nat) [Fits i] (P : Value (boolPred E h i))
    (x : Value (bit E (fun p => (h p).toAtoms))) : TypeAt E i :=
  (Value.use (a := bit E (fun p => (h p).toAtoms)) (b := TypeAt.U E i) P x).el

def eachBit (h : Includes H Points) (P : Value (boolPred E h i)) : TypeAt E (max 0 i) :=
  let B := bit E (fun p => (h p).toAtoms)
  B.pi (atBit h i (E := B.bind) (P.pull B.drop) B.var)

def split (E : Stage H X) (h : Includes H Points) (i : Nat) [Fits i] :=
  let M := boolPred E h i
  let L := atBit h i (E := M.bind) M.var (yes M.bind h)
  let R := atBit h i (E := M.bind) M.var (no M.bind h)
  M.pi (L.arrow (R.arrow (eachBit (i := i) (E := M.bind) h M.var)))

def splitTy (i : Nat) [Fits i] := split (root Points) id i

structure Branches (d : Display) : Prop extends Points d where
  choose (i : Nat) [Fits i] : (splitTy i).row (.cases i) d

def chooser (E : Stage H X) (h : Includes H Branches) (i : Nat) [Fits i] :
    Value (split E (fun p => (h p).toPoints) i) :=
  (splitTy i).symbol E (.cases i) (fun p => (h p).toPoints) (fun p => (h p).choose i)

end GeneralIIR.Tight.Builder

/-! The object language cases application and the two fully typed law
boundaries. Erasure below checks their order, their endpoints and their types. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel] [Fits 0]

variable {H : Requirement} {X : Type} {E : Stage H X} {i : Nat} [Fits i]

theorem source (h : Includes H Branches) : Includes H Points :=
  fun p => (h p).toPoints

def left (h : Includes H Points) (i : Nat) [Fits i] (P : Value (boolPred E h i)) :=
  atBit h i P (yes E h)
def right (h : Includes H Points) (i : Nat) [Fits i] (P : Value (boolPred E h i)) :=
  atBit h i P (no E h)

def branch (h : Includes H Branches) (i : Nat) [Fits i] (P : Value (boolPred E (source h) i))
    (l : Value (left (source h) i P)) (r : Value (right (source h) i P)) :
    Value (eachBit (source h) P) :=
  let u : Includes H Points := source h
  let b := boolPred E u i
  let p := b.var
  let B := (left u i (E := b.bind) p).arrow
    ((right u i (E := b.bind) p).arrow (eachBit (i := i) (E := b.bind) u p))
  let f := Value.app (a := b) (b := B) (chooser E h i) P
  let g := Value.use (a := left u i P) (b := (right u i P).arrow (eachBit u P)) f l
  Value.use (a := right u i P) (b := eachBit u P) g r

def choose (h : Includes H Branches) (i : Nat) [Fits i] (P : Value (boolPred E (source h) i))
    (l : Value (left (source h) i P)) (r : Value (right (source h) i P))
    (x : Value (bit E (fun p => (h p).toAtoms))) : Value (atBit (source h) i P x) :=
  let b := bit E (fun p => (h p).toAtoms)
  Value.app (a := b) (b := atBit (source h) i (E := b.bind) (P.pull b.drop) b.var)
    (branch h i P l r) x

def pointLaw (h : Includes H Branches) (i : Nat) [Fits i] (P : Value (boolPred E (source h) i))
    (l : Value (left (source h) i P)) (r : Value (right (source h) i P)) :
    Bool → Clause E i
  | true => ⟨_, choose h i P l r (yes E (source h)),l⟩
  | false => ⟨_, choose h i P l r (no E (source h)),r⟩

def boolLaw (i : Nat) [Fits i] (flag : Bool) :=
  let P := boolPred (root Branches) Branches.toPoints i
  let L := left (E := P.bind) Branches.toPoints i P.var
  let R := right (E := L.bind) Branches.toPoints i (P.var.pull L.drop)
  P.close (L.close (R.close (pointLaw (E := R.bind) id i
    ((P.var.pull L.drop).pull R.drop) (L.var.pull R.drop) R.var flag)))

theorem exactCases (i : Nat) [Fits i] :
    ((splitTy i).code () []).erase = (IIR.Symbol.cases i).type := rfl

theorem exactBoolLaw (i : Nat) [Fits i] (flag : Bool) :
    ((boolLaw i flag).ty.code () []).erase = IIR.Write.run (IIR.Write.boolEq i flag).ty ∧
    ((boolLaw i flag).lhs.code () []).erase = IIR.Write.run (IIR.Write.boolEq i flag).lhs ∧
    ((boolLaw i flag).rhs.code () []).erase = IIR.Write.run (IIR.Write.boolEq i flag).rhs := by
  cases flag <;> exact ⟨rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder

/-! Instantiation at all three arguments of both boolean equations.
No hypothesis about typing or provability of erased terms is used. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel] [Fits 0]

variable {H : Requirement} {X : Type} {E : Stage H X}

structure TwoRules (d : Display) : Prop extends Branches d where
  equation (i : Nat) [Fits i] (b : Bool) : (boolLaw i b).claim (.boolean i b) d

def lastBool (h : Includes H Branches) (i : Nat) [Fits i] (P : Value (boolPred E (source h) i))
    (l : Value (left (source h) i P)) (flag : Bool) :=
  let R := right (source h) i P
  R.close (pointLaw (E := R.bind) h i (P.pull R.drop) (l.pull R.drop) R.var flag)

def bothBool (h : Includes H Branches) (i : Nat) [Fits i] (P : Value (boolPred E (source h) i))
    (flag : Bool) :=
  let L := left (source h) i P
  L.close (lastBool (E := L.bind) h i (P.pull L.drop) L.var flag)

theorem betaBool (h : Includes H TwoRules) (i : Nat) [Fits i]
    (P : Value (boolPred E (fun p => (h p).toPoints) i))
    (l : Value (left (fun p => (h p).toPoints) i P))
    (r : Value (right (fun p => (h p).toPoints) i P)) (flag : Bool) :
    (pointLaw (fun p => (h p).toBranches) i P l r flag).holds := by
  let k : Includes H Branches := fun p => (h p).toBranches
  let B := boolPred E (source k) i
  let L := left (source k) i P
  let R := right (source k) i P
  have whole : (B.close (bothBool (E := B.bind) k i B.var flag)).holds :=
    by
      intro d e Γ x z
      have b := @Clause.perform room H Branches X _ (boolLaw i flag) E (.boolean i flag) k (fun p => (h p).equation i flag) d e Γ x z
      cases flag <;> exact b
  have one : (bothBool k i P flag).holds := by
    intro d e Γ x z
    have w := @TypeAt.specialize room H X E _ _ B (bothBool (E := B.bind) k i B.var flag) P whole d e Γ x z
    cases flag <;> exact w
  have two : (lastBool k i P l flag).holds := by
    intro d e Γ x z
    have w := @TypeAt.specialize room H X E _ _ L (lastBool (E := L.bind) k i (P.pull L.drop) L.var flag) l one d e Γ x z
    cases flag <;> exact w
  intro d e Γ x z
  have done := @TypeAt.specialize room H X E _ _ R
    (pointLaw (E := R.bind) k i (P.pull R.drop) (l.pull R.drop) R.var flag) r two d e Γ x z
  cases flag <;> exact done

end GeneralIIR.Tight.Builder

/-! A typed spine of arguments can be opened progressively by carrying
the current substitution. Each step remembers its own source telescope. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]

variable {H : Requirement} {X Y : Type} {E : Stage H X} {F : Stage H Y} {i j k : Nat}

def Stage.identity (E : Stage H X) : Move E E := ⟨id, fun _ => Section.Arrow.refl _⟩

theorem Move.feed (f : Move E F) (a : TypeAt F i) (c : Clause a.bind j)
    (t : Value (a.pull f)) (e : ((a.close c).pull f).holds) :
    (c.pull (f.snoc a t)).holds := by
  intro d h Γ x p
  exact @TypeAt.specialize room H X E _ _ (a.pull f) (c.pull (f.lift a)) t e d h Γ x p

theorem Fibres.feed [Fits i] [Fits j] (D : Fibres E i j) (c : Clause (parameters E i j) k)
    (e : (closeBoth E i j c).holds) : (c.pull D.assigned).holds := by
  let U := TypeAt.U E i
  let B := U.var.el.family j
  have start : ((B.close c).pull D.base.name.insert).holds :=
    U.specialize (B.close c) D.base.name e
  intro d h Γ x p
  exact D.base.name.insert.feed B c D.sort start h p

end GeneralIIR.Tight.Builder

/-! Dependent sums and the constructor. The type of the second
projection mentions the already checked first projection. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat} [Fits i] [Fits j]

def universePair (E : Stage H X) (i j : Nat) [Fits i] [Fits j] :=
  let d := TypeAt.U E i
  d.pi ((d.var.el.family j).arrow (TypeAt.U d.bind (max i j)))

def sigmaTy (i j : Nat) [Fits i] [Fits j] := universePair (root empty) i j

structure Sums (d : Display) : Prop where
  sigma (i j : Nat) [Fits i] [Fits j] : (sigmaTy i j).row (.sigma i j) d

def Fibres.sigma (D : Fibres E i j) (h : Includes H Sums) : TypeAt E (max i j) :=
  let f := (sigmaTy i j).symbol E (.sigma i j) (fun _ => True.intro) (fun p => (h p).sigma i j)
  (D.apply (TypeAt.U (parameters E i j) (max i j)) f).el

def Fibres.pairType (D : Fibres E i j) (h : Includes H Sums) :=
  D.base.pi (D.total.arrow ((D.sigma h).pull D.base.drop))

def Fibres.firstType (D : Fibres E i j) (h : Includes H Sums) :=
  (D.sigma h).arrow D.base

def pairTy (i j : Nat) [Fits i] [Fits j] :=
  let E := root Sums
  bindBoth E i j ((skeleton E i j).pairType id)

def firstTy (i j : Nat) [Fits i] [Fits j] :=
  let E := root Sums
  bindBoth E i j ((skeleton E i j).firstType id)

structure Pairs (d : Display) : Prop extends Sums d where
  pair (i j : Nat) [Fits i] [Fits j] : (pairTy i j).row (.pair i j) d
  first (i j : Nat) [Fits i] [Fits j] : (firstTy i j).row (.fst i j) d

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

def secondTy (i j : Nat) [Fits i] [Fits j] :=
  let E := root Pairs
  let D := skeleton E i j
  bindBoth E i j ((D.sigma Pairs.toSums).pi (D.rest id))

structure Projections (d : Display) : Prop extends Pairs d where
  second (i j : Nat) [Fits i] [Fits j] : (secondTy i j).row (.snd i j) d

def Fibres.snd (D : Fibres E i j) (h : Includes H Projections)
    (z : Value (D.sigma (fun p => (h p).toSums))) :
    Value (D.atPoint (D.fst (fun p => (h p).toPairs) z)) :=
  let s : Includes H Sums := fun p => (h p).toSums
  let t : Includes H Pairs := fun p => (h p).toPairs
  let f := (secondTy i j).symbol E (.snd i j) t (fun p => (h p).second i j)
  let D₀ := skeleton E i j
  let g := D.apply ((D₀.sigma s).pi (D₀.rest t)) f
  (D.sigma s).cut (D.rest t) g z

theorem exactSums (i j : Nat) [Fits i] [Fits j] :
    ((sigmaTy i j).code () []).erase = (IIR.Symbol.sigma i j).type ∧
    ((pairTy i j).code () []).erase = (IIR.Symbol.pair i j).type ∧
    ((firstTy i j).code () []).erase = (IIR.Symbol.fst i j).type ∧
    ((secondTy i j).code () []).erase = (IIR.Symbol.snd i j).type :=
  ⟨rfl,rfl,rfl,rfl⟩

end GeneralIIR.Tight.Builder
