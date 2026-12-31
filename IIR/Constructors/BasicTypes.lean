module

public import IIR.Constructors.Substitutions

@[expose] public section

set_option autoImplicit false

/-!
# A proof-relevant display builder

A construction with hypotheses H computes fully marked syntax even before
a particular display is selected. The certificate is uniform in all displays
satisfying H. This permits a declaration to be built using just its predecessors.
-/
namespace GeneralIIR.Builder
open Section

abbrev Requirement := Display → Prop

structure Stage (H : Requirement) (X : Type) where
  site : (d : Display) → H d → Base d X

def root (H : Requirement) : Stage H Unit := ⟨fun d _ => point d⟩

variable {H : Requirement} {X Y Z : Type}

structure TypeAt (E : Stage H X) (i : Nat) where
  code : Obj X
  ok : ∀ {d} (e : H d), Form (E.site d e) code i

variable {E : Stage H X} {F : Stage H Y} {G : Stage H Z} {i j : Nat}

structure Value (A : TypeAt E i) where
  code : Obj X
  ok : ∀ {d} (e : H d), TermAt (E.site d e) code A.code

structure Move (E : Stage H X) (F : Stage H Y) where
  fn : X → Y
  ok : ∀ {d} (e : H d), Arrow (E.site d e) (F.site d e) fn

def Move.comp (g : Move F G) (f : Move E F) : Move E G :=
  ⟨g.fn ∘ f.fn,fun e => (g.ok e).comp (f.ok e)⟩

def TypeAt.pull (a : TypeAt F i) (m : Move E F) : TypeAt E i :=
  ⟨a.code ∘ m.fn, fun e => (a.ok e).pull (m.ok e)⟩

def Value.pull {a : TypeAt F i} (t : Value a) (m : Move E F) : Value (a.pull m) :=
  ⟨t.code ∘ m.fn, fun e => (t.ok e).pull (m.ok e)⟩

def TypeAt.bind (a : TypeAt E i) : Stage H (X × Word) := ⟨fun _ h => (a.ok h).bind⟩

def TypeAt.drop (a : TypeAt E i) : Move a.bind E :=
  ⟨Prod.fst, fun e => (a.ok e).drop⟩

def TypeAt.var (a : TypeAt E i) : Value (a.pull a.drop) :=
  ⟨Prod.snd, fun e => (a.ok e).var⟩

def Value.insert {a : TypeAt E i} (s : Value a) : Move E a.bind :=
  ⟨fun x => (x,s.code x), fun e => (s.ok e).insert (a.ok e)⟩

def TypeAt.U (E : Stage H X) (i : Nat) : TypeAt E (i+1) :=
  ⟨K (Section.U i),fun e => universeAt (E.site _ e) i⟩

def TypeAt.name (a : TypeAt E i) : Value (TypeAt.U E i) := ⟨a.code,a.ok⟩

def Value.el (x : Value (TypeAt.U E i)) : TypeAt E i := ⟨x.code,x.ok⟩

def TypeAt.pi (a : TypeAt E i) (b : TypeAt a.bind j) : TypeAt E (max i j) :=
  ⟨prod a.code b.code,fun e => makePi (a.ok e) (b.ok e)⟩

def TypeAt.arrow (a : TypeAt E i) (b : TypeAt E j) : TypeAt E (max i j) :=
  a.pi (b.pull a.drop)

def TypeAt.lam (a : TypeAt E i) {b : TypeAt a.bind j} (u : Value b) : Value (a.pi b) :=
  ⟨Section.abs a.code b.code u.code,fun e => lambda (a.ok e) (b.ok e) (u.ok e)⟩

def Value.app {a : TypeAt E i} {b : TypeAt a.bind j} (f : Value (a.pi b)) (t : Value a) :
    Value (b.pull t.insert) :=
  ⟨act a.code b.code f.code t.code,fun e => applyTerm (a.ok e) (b.ok e) (f.ok e) (t.ok e)⟩

def Value.use {a : TypeAt E i} {b : TypeAt E j} (f : Value (a.arrow b)) (t : Value a) :
    Value b := f.app t

def Value.Path {a : TypeAt E i} (f g : Value a) : Prop :=
  ∀ {d} (e : H d), EqAt (E.site d e) f.code g.code a.code

def TypeAt.Path (a b : TypeAt E i) : Prop := a.name.Path b.name

theorem TypeAt.beta (a : TypeAt E i) {b : TypeAt a.bind j} (f : Value b) (t : Value a) :
    ((a.lam f).app t).Path (f.pull t.insert) :=
  fun e => Section.beta (a.ok e) (b.ok e) (f.ok e) (t.ok e)

def Value.cast {a b : TypeAt E i} (t : Value a) (p : a.Path b) : Value b :=
  ⟨t.code,fun e => (t.ok e).convert (a.ok e) (p e)⟩

end GeneralIIR.Builder

/-!
## Declarations in stages

A closed type recipe determines all annotations of a declaration.
The hypotheses on the previous rows are needed only when checking it.
The same separation applies to the two sides of a primitive equality.
-/
namespace GeneralIIR.Builder
open Section

variable {H J : Requirement} {X : Type} {E : Stage H X} {i j : Nat}

/-- H authorizes the earlier rows prescribed by J. -/
abbrev Includes (H J : Requirement) := ∀ {d}, H d → J d

def empty : Requirement := fun _ => True

def TypeAt.grade (a : TypeAt E i) (p : i = j) : TypeAt E j :=
  ⟨a.code, fun h => by rw [← p]; exact a.ok h⟩

def TypeAt.global (a : TypeAt (root J) i) (E : Stage H X) (p : Includes H J) : TypeAt E i :=
  ⟨K (a.code ()), fun h => fixed _ (a.ok (p h))⟩

def TypeAt.row (a : TypeAt (root J) i) (s : IIR.Symbol) : Requirement :=
  fun d => Declared d s (a.code ()) i

def TypeAt.symbol (a : TypeAt (root J) i) (E : Stage H X) (s : IIR.Symbol)
    (p : Includes H J) (r : Includes H (a.row s)) : Value (a.global E p) :=
  ⟨K (cst s),fun h => declared _ (r h) (a.ok (p h))⟩

theorem TypeAt.verify (a : TypeAt (root J) i) {s : IIR.Symbol} {d : Display}
    (h : J d) (r : a.row s d) : Check d (.ty [] (d.type s) (d.level s)) := by
  change Declared _ _ _ _ at r
  rw [r.1,r.2]
  exact (a.ok h).has (Γ := []) (x := ()) ⟨.empty⟩

structure Clause (E : Stage H X) (i : Nat) where
  ty : TypeAt E i
  lhs : Value ty
  rhs : Value ty

def TypeAt.close (a : TypeAt E i) (b : Clause a.bind j) : Clause E (max i j) :=
  ⟨a.pi b.ty, a.lam b.lhs, a.lam b.rhs⟩

def Clause.claim (c : Clause (root J) i) (r : IIR.Rule) : Requirement :=
  fun d => Computed d r (c.ty.code ()) (c.lhs.code ()) (c.rhs.code ())

theorem Clause.verify (c : Clause (root J) i) {r : IIR.Rule} {d : Display}
    (h : J d) (e : c.claim r d) : Nonempty (Side d r) := by
  have k : (point d).pt [] () := ⟨.empty⟩
  obtain ⟨A⟩ := (c.ty.ok h).has k
  obtain ⟨L⟩ := (c.lhs.ok h).has k
  obtain ⟨R⟩ := (c.rhs.ok h).has k
  change Computed _ _ _ _ _ at e
  refine ⟨⟨i,?_,?_,?_⟩⟩
  · rw [e.1]; exact A
  · rw [e.1,e.2.1]; exact L
  · rw [e.1,e.2.2]; exact R

def Value.global {a : TypeAt (root J) i} (t : Value a) (E : Stage H X) (p : Includes H J) :
    Value (a.global E p) :=
  ⟨K (t.code ()),fun h => (t.ok (p h)).pull (pointMap (E.site _ h))⟩

theorem Clause.perform (c : Clause (root J) i) (E : Stage H X) (r : IIR.Rule)
    (p : Includes H J) (e : Includes H (c.claim r)) :
    (c.lhs.global E p).Path (c.rhs.global E p) :=
  fun h => computation _ (e h) (c.ty.ok (p h)) (c.lhs.ok (p h)) (c.rhs.ok (p h))

end GeneralIIR.Builder

/-! Constant declarations with no dependencies, their constructors, and
a genuine object-level dependent boolean eliminator. -/
namespace GeneralIIR.Builder
open Section

variable {H : Requirement} {X : Type} {E : Stage H X} {i : Nat}

def level (i : Nat) := TypeAt.U (root empty) i

def atom (E : Stage H X) (s : IIR.Symbol) (i : Nat)
    (a : Includes H ((level i).row s)) : TypeAt E i :=
  ((level i).symbol E s (fun _ => True.intro) a).el

structure Atoms (d : Display) : Prop where
  one (i : Nat) : (level i).row (.unit i) d
  two : (level 0).row .bool d

def one (E : Stage H X) (h : Includes H Atoms) (i : Nat) : TypeAt E i :=
  atom E (.unit i) i (fun p => (h p).one i)

def bit (E : Stage H X) (h : Includes H Atoms) : TypeAt E 0 :=
  atom E .bool 0 (fun p => (h p).two)

def oneTy (i : Nat) := one (root Atoms) id i
def bitTy := bit (root Atoms) id

structure Points (d : Display) : Prop extends Atoms d where
  star (i : Nat) : (oneTy i).row (.star i) d
  yes : bitTy.row .yes d
  no : bitTy.row .no d

def star (E : Stage H X) (h : Includes H Points) (i : Nat) :
    Value (one E (fun p => (h p).toAtoms) i) :=
  (oneTy i).symbol E (.star i) (fun p => (h p).toAtoms) (fun p => (h p).star i)

def yes (E : Stage H X) (h : Includes H Points) :
    Value (bit E (fun p => (h p).toAtoms)) :=
  bitTy.symbol E .yes (fun p => (h p).toAtoms) (fun p => (h p).yes)

def no (E : Stage H X) (h : Includes H Points) :
    Value (bit E (fun p => (h p).toAtoms)) :=
  bitTy.symbol E .no (fun p => (h p).toAtoms) (fun p => (h p).no)

def sole (i : Nat) : Clause (root Points) (max i i) :=
  let A := one (root Points) Points.toAtoms i
  A.close (j := i) ⟨_, A.var, star A.bind id i⟩

def boolPred (E : Stage H X) (h : Includes H Points) (i : Nat) :=
  (bit E (fun p => (h p).toAtoms)).arrow (TypeAt.U E i)

def atBit (h : Includes H Points) (i : Nat) (P : Value (boolPred E h i))
    (x : Value (bit E (fun p => (h p).toAtoms))) : TypeAt E i :=
  (Value.use (a := bit E (fun p => (h p).toAtoms)) (b := TypeAt.U E i) P x).el

def eachBit (h : Includes H Points) (P : Value (boolPred E h i)) : TypeAt E (max 0 i) :=
  let B := bit E (fun p => (h p).toAtoms)
  B.pi (atBit h i (E := B.bind) (P.pull B.drop) B.var)

def split (E : Stage H X) (h : Includes H Points) (i : Nat) :=
  let M := boolPred E h i
  let L := atBit h i (E := M.bind) M.var (yes M.bind h)
  let R := atBit h i (E := M.bind) M.var (no M.bind h)
  M.pi (L.arrow (R.arrow (eachBit (i := i) (E := M.bind) h M.var)))

def splitTy (i : Nat) := split (root Points) id i

structure Branches (d : Display) : Prop extends Points d where
  choose (i : Nat) : (splitTy i).row (.cases i) d

def chooser (E : Stage H X) (h : Includes H Branches) (i : Nat) :
    Value (split E (fun p => (h p).toPoints) i) :=
  (splitTy i).symbol E (.cases i) (fun p => (h p).toPoints) (fun p => (h p).choose i)

end GeneralIIR.Builder

/-! The object language cases application and the two fully typed law
boundaries. Erasure below checks their order, their endpoints and their types. -/
namespace GeneralIIR.Builder

variable {H : Requirement} {X : Type} {E : Stage H X} {i : Nat}

theorem source (h : Includes H Branches) : Includes H Points :=
  fun p => (h p).toPoints

def left (h : Includes H Points) (i : Nat) (P : Value (boolPred E h i)) :=
  atBit h i P (yes E h)
def right (h : Includes H Points) (i : Nat) (P : Value (boolPred E h i)) :=
  atBit h i P (no E h)

def branch (h : Includes H Branches) (i : Nat) (P : Value (boolPred E (source h) i))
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

def choose (h : Includes H Branches) (i : Nat) (P : Value (boolPred E (source h) i))
    (l : Value (left (source h) i P)) (r : Value (right (source h) i P))
    (x : Value (bit E (fun p => (h p).toAtoms))) : Value (atBit (source h) i P x) :=
  let b := bit E (fun p => (h p).toAtoms)
  Value.app (a := b) (b := atBit (source h) i (E := b.bind) (P.pull b.drop) b.var)
    (branch h i P l r) x

def pointLaw (h : Includes H Branches) (i : Nat) (P : Value (boolPred E (source h) i))
    (l : Value (left (source h) i P)) (r : Value (right (source h) i P)) :
    Bool → Clause E i
  | true => ⟨_, choose h i P l r (yes E (source h)),l⟩
  | false => ⟨_, choose h i P l r (no E (source h)),r⟩

def boolLaw (i : Nat) (flag : Bool) :=
  let P := boolPred (root Branches) Branches.toPoints i
  let L := left (E := P.bind) Branches.toPoints i P.var
  let R := right (E := L.bind) Branches.toPoints i (P.var.pull L.drop)
  P.close (L.close (R.close (pointLaw (E := R.bind) id i
    ((P.var.pull L.drop).pull R.drop) (L.var.pull R.drop) R.var flag)))

theorem exactCases (i : Nat) :
    ((splitTy i).code () []).erase = (IIR.Symbol.cases i).type := rfl

theorem exactBoolLaw (i : Nat) (flag : Bool) :
    ((boolLaw i flag).ty.code () []).erase = IIR.Write.run (IIR.Write.boolEq i flag).ty ∧
    ((boolLaw i flag).lhs.code () []).erase = IIR.Write.run (IIR.Write.boolEq i flag).lhs ∧
    ((boolLaw i flag).rhs.code () []).erase = IIR.Write.run (IIR.Write.boolEq i flag).rhs := by
  cases flag <;> exact ⟨rfl,rfl,rfl⟩

end GeneralIIR.Builder

/-! A quantified equality can be instantiated at open arguments. Each
step is justified by the two beta judgements at their displayed types. -/
namespace GeneralIIR.Builder
open Section

variable {H : Requirement} {X Y : Type} {E : Stage H X} {F : Stage H Y} {i j : Nat}
variable {a : TypeAt E i} {x y z : Value a}

theorem Value.Path.refl (x : Value a) : x.Path x := fun h => (x.ok h).same
theorem Value.Path.symm (e : x.Path y) : y.Path x := fun h => EqAt.rev (e h)
theorem Value.Path.trans (e : x.Path y) (f : y.Path z) : x.Path z :=
  fun h => EqAt.chain (e h) (f h)

theorem Value.Path.atArg {b : TypeAt a.bind j} {f g : Value (a.pi b)}
    (p : f.Path g) (x : Value a) : (f.app x).Path (g.app x) :=
  fun h => applyEq (a.ok h) (b.ok h) (p h) (x.ok h) (x.ok h).same

theorem Value.Path.atBoth {b : TypeAt a.bind j} {f g : Value (a.pi b)}
    (p : f.Path g) (q : x.Path y) :
    ∀ {d} (h : H d), EqAt (E.site d h) (f.app x).code (g.app y).code (b.pull x.insert).code :=
  fun h => applyEq (a.ok h) (b.ok h) (p h) (x.ok h) (q h)

theorem Value.Path.specialize {b : TypeAt a.bind j} {f g : Value b}
    (p : (a.lam f).Path (a.lam g)) (x : Value a) :
    (f.pull x.insert).Path (g.pull x.insert) :=
  Value.Path.trans (Value.Path.trans (Value.Path.symm (a.beta f x)) (Value.Path.atArg p x))
    (a.beta g x)

def Clause.holds (c : Clause E i) : Prop := c.lhs.Path c.rhs

def Clause.pull (c : Clause F i) (m : Move E F) : Clause E i :=
  ⟨c.ty.pull m, c.lhs.pull m, c.rhs.pull m⟩

theorem Clause.holds.fill (c : Clause a.bind j) (t : Value a)
    (e : (a.close c).holds) : (c.pull t.insert).holds :=
  Value.Path.specialize (f := c.lhs) (g := c.rhs) e t

theorem TypeAt.specialize (a : TypeAt E i) (c : Clause a.bind j) (t : Value a)
    (e : (a.close c).holds) : (c.pull t.insert).holds :=
  Clause.holds.fill c t e

end GeneralIIR.Builder

/-! Instantiation at all three arguments of both boolean equations.
No hypothesis about typing or provability of erased terms is used. -/
namespace GeneralIIR.Builder

variable {H : Requirement} {X : Type} {E : Stage H X}

structure TwoRules (d : Display) : Prop extends Branches d where
  equation (i : Nat) (b : Bool) : (boolLaw i b).claim (.boolean i b) d

def lastBool (h : Includes H Branches) (i : Nat) (P : Value (boolPred E (source h) i))
    (l : Value (left (source h) i P)) (flag : Bool) :=
  let R := right (source h) i P
  R.close (pointLaw (E := R.bind) h i (P.pull R.drop) (l.pull R.drop) R.var flag)

def bothBool (h : Includes H Branches) (i : Nat) (P : Value (boolPred E (source h) i))
    (flag : Bool) :=
  let L := left (source h) i P
  L.close (lastBool (E := L.bind) h i (P.pull L.drop) L.var flag)

theorem betaBool (h : Includes H TwoRules) (i : Nat)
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
      have b := @Clause.perform H Branches X _ (boolLaw i flag) E (.boolean i flag) k (fun p => (h p).equation i flag) d e Γ x z
      cases flag <;> exact b
  have one : (bothBool k i P flag).holds := by
    intro d e Γ x z
    have w := @TypeAt.specialize H X E _ _ B (bothBool (E := B.bind) k i B.var flag) P whole d e Γ x z
    cases flag <;> exact w
  have two : (lastBool k i P l flag).holds := by
    intro d e Γ x z
    have w := @TypeAt.specialize H X E _ _ L (lastBool (E := L.bind) k i (P.pull L.drop) L.var flag) l one d e Γ x z
    cases flag <;> exact w
  intro d e Γ x z
  have done := @TypeAt.specialize H X E _ _ R
    (pointLaw (E := R.bind) k i (P.pull R.drop) (l.pull R.drop) R.var flag) r two d e Γ x z
  cases flag <;> exact done

end GeneralIIR.Builder

/-! Assembling uniformly checked rows into a single, fixed presentation. -/
namespace GeneralIIR.Builder
open Section

structure Entry where
  before : Requirement
  grade : Nat
  type : TypeAt (root before) grade

structure Equation where
  before : Requirement
  grade : Nat
  law : Clause (root before) grade

def TypeAt.entry {H : Requirement} {i : Nat} (a : TypeAt (root H) i) : Entry :=
  ⟨H,i,a⟩

def Clause.equation {H : Requirement} {i : Nat} (c : Clause (root H) i) : Equation :=
  ⟨H,i,c⟩

structure Catalogue where
  types : IIR.Symbol → Entry
  laws : IIR.Rule → Equation

def Catalogue.display (p : Catalogue) : Display where
  level s := (p.types s).grade
  type s := (p.types s).type.code () []
  lawType r := (p.laws r).law.ty.code () []
  lhs r := (p.laws r).law.lhs.code () []
  rhs r := (p.laws r).law.rhs.code () []

structure Catalogue.Ready (p : Catalogue) : Prop where
  entry (s) : (p.types s).before p.display
  law (r) : (p.laws r).before p.display

theorem Catalogue.Ready.declaration {p : Catalogue} (h : p.Ready) (s) :
    Check p.display (.ty [] (p.display.type s) (p.display.level s)) :=
  (p.types s).type.verify (h.entry s) ⟨rfl,rfl⟩

theorem Catalogue.Ready.computation {p : Catalogue} (h : p.Ready) (r) :
    Nonempty (Side p.display r) :=
  (p.laws r).law.verify (h.law r) ⟨rfl,rfl,rfl⟩

noncomputable def Catalogue.Ready.legal {p : Catalogue} (h : p.Ready) : Legal p.display :=
  ⟨fun s => Classical.choice (h.declaration s),fun r => Classical.choice (h.computation r)⟩

end GeneralIIR.Builder
