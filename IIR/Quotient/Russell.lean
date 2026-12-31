module

public import IIR.Quotient.SimultaneousInduction

@[expose] public section

set_option autoImplicit false

/-! Russell equality of the actual carrier types, with compatibility of the induced casts. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

theorem SortCode.extensional {X : Type} {P Q : SortCode X}
    (h : ∀ u v, P.edge u v ↔ Q.edge u v) : P = Q := by
  cases P
  cases Q
  congr
  exact funext fun u => funext fun v => propext (h u v)

theorem SortCode.alongType {X : Type} {P Q : SortCode X} {u : P.Obj} {x : X}
    (e : P = Q) (p : P.Reads u x) : Q.Reads (cast (congrArg SortCode.Obj e) u) x := by
  cases e
  exact p

theorem russellRelation (Γ : Ctx d) (i : Nat) :
    vRel (uni Γ i) = tRel Γ i := by
  apply SortCode.extensional
  intro x y
  constructor
  · exact fun f _ p => f p (uniName Γ i)
  · intro f _ _ p q
    obtain ⟨e⟩ := compare (uniName Γ i) q p
    obtain ⟨v⟩ := f p
    exact ⟨v.convert e⟩

theorem russell (Γ : Ctx d) (i : Nat) : Value (uni Γ i) = Family Γ i :=
  congrArg SortCode.Obj (russellRelation Γ i)

theorem decodeAsCast (v : Value (uni Γ i)) : decode v = cast (russell Γ i) v := by
  obtain ⟨x,n⟩ := witness v
  exact same (decodeName n) (alongType (russellRelation Γ i) n)

theorem codeAsCast (A : Family Γ i) : code A = cast (russell Γ i).symm A := by
  obtain ⟨a,n⟩ := witness A
  exact same (codeName n) (alongType (russellRelation Γ i).symm n)

theorem russellSubstitution (v : Value (uni Δ i)) (f : Hom Γ Δ) :
    cast (russell Γ i) (along (imageUni i f) (action v f)) =
      image (cast (russell Δ i) v) f := by
  rw [← decodeAsCast, ← decodeAsCast]
  exact decodeNatural v f

end GeneralIIR.CwF

/-! The annotated word determines the entire result of a reading at a fixed source, even if its type or target was not supplied. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

abbrev MapAt (Γ : Ctx d) := Σ Δ : Ctx d, Hom Γ Δ
abbrev TypeAt (Γ : Ctx d) := Σ i : Nat, Family Γ i
abbrev ValueAt (Γ : Ctx d) := Σ A : TypeAt Γ, Value A.2

def ReadsMap (r : MapAt Γ) (s : Arr) : Prop := Name₁ r.2 s
def ReadsType (r : TypeAt Γ) (a : Term) : Prop := Name₂ r.2 a
def ReadsValue (r : ValueAt Γ) (x : Term) : Prop := Name₃ r.2 x

theorem mapDetermined {u v : MapAt Γ} (p : ReadsMap u s) (q : ReadsMap v s) :
    u = v := by
  obtain ⟨Δ,f⟩ := u
  obtain ⟨Θ,e⟩ := v
  change Name₁ f s at p
  change Name₁ e s at q
  obtain ⟨g,c⟩ := witness Γ
  obtain ⟨h,m⟩ := witness Δ
  obtain ⟨l,n⟩ := witness Θ
  obtain ⟨f₀⟩ := well p c m
  obtain ⟨e₀⟩ := well q c n
  cases sound m n ⟨Anchor.targets f₀ e₀⟩
  cases same p q
  rfl

theorem typeDetermined {u v : TypeAt Γ} (p : ReadsType u a) (q : ReadsType v a) :
    u = v := by
  obtain ⟨i,A⟩ := u
  obtain ⟨j,B⟩ := v
  change Name₂ A a at p
  change Name₂ B a at q
  obtain ⟨g,c⟩ := witness Γ
  obtain ⟨A₀⟩ := well p c
  obtain ⟨B₀⟩ := well q c
  cases Grade.unique A₀ B₀
  cases same p q
  rfl

theorem valueDetermined {u v : ValueAt Γ} (p : ReadsValue u x) (q : ReadsValue v x) :
    u = v := by
  obtain ⟨⟨i,A⟩,f⟩ := u
  obtain ⟨⟨j,B⟩,e⟩ := v
  change Name₃ f x at p
  change Name₃ e x at q
  obtain ⟨g,c⟩ := witness Γ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨f₀⟩ := well p c m
  obtain ⟨e₀⟩ := well q c n
  obtain ⟨a₀⟩ := well m c
  obtain ⟨b₀⟩ := well n c
  let r := Anchor.coherent f₀ e₀
  cases Grade.unique r.left a₀
  cases Grade.unique r.right b₀
  cases (typeEq c m n).mpr ⟨r⟩
  cases same p q
  rfl

end GeneralIIR.CwF

/-! Extension reflects the entire last context entry, with an unambiguous base and level. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

abbrev TelescopeHead (d : Display) := Σ Γ : Ctx d, TypeAt Γ

def extend (v : TelescopeHead d) : Ctx d := ext v.2.2

theorem extNotEmpty (v : TelescopeHead d) : extend v ≠ empty d := by
  obtain ⟨Γ,i,A⟩ := v
  obtain ⟨a,m⟩ := witness A
  obtain ⟨g,c⟩ := witness Γ
  intro k
  change ext A = empty d at k
  obtain ⟨w⟩ := compare (extName c m) (k.symm ▸ emptyName d : Name₀ (ext A) [])
  exact Empty.elim w.components

theorem extDetermined {u v : TelescopeHead d} (e : extend u = extend v) : u = v := by
  obtain ⟨Γ,i,A⟩ := u
  obtain ⟨Δ,j,B⟩ := v
  change ext A = ext B at e
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨w⟩ := compare (extName p m) (e.symm ▸ extName q n : Name₀ (ext A) (b :: h))
  obtain ⟨c,f⟩ := w.components
  cases sound p q ⟨c⟩
  obtain ⟨a₀⟩ := well m p
  obtain ⟨b₀⟩ := well n p
  cases Grade.unique f.left a₀
  cases Grade.unique f.right b₀
  cases (typeEq p m n).mpr ⟨f⟩
  rfl

theorem decompose (Γ : Ctx d) : Γ = empty d ∨ ∃ v : TelescopeHead d, Γ = extend v := by
  obtain ⟨g,p⟩ := witness Γ
  cases g with
  | nil => exact .inl (same p (emptyName d))
  | cons a g =>
    obtain ⟨w⟩ := well p
    obtain ⟨h,f⟩ := w.components
    let q := (cRel d).origin g ⟨h⟩
    let n := familyName q ⟨f⟩
    exact .inr ⟨⟨_,_,_⟩,same p (extName q n)⟩

end GeneralIIR.CwF

/-! The least substructure contains every inhabitant of the test, on the identical binary programme. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

open SetLogic (PR)
open IIR.RecursiveMahlo

theorem inductionOnClasses (P : Subsyntax fixedDomain) :
    (∀ Γ, P.c Γ) ∧
    (∀ {Γ Δ} (σ : Hom Γ Δ), P.h σ) ∧
    (∀ {Γ i} (A : Family Γ i), P.t A) ∧
    (∀ {Γ i} {A : Family Γ i} (t : Value A), P.v t) :=
  P.generated

def GeneratedTerm (q : PR 2) : Prop :=
  ∃ v : Value (test q), ∀ P : Subsyntax fixedDomain, P.v v

theorem fromGenerators (q : PR 2) : GeneratedTerm q ↔ Closed q :=
  ⟨fun ⟨v,_⟩ => ⟨v⟩,fun ⟨v⟩ => ⟨v,fun P => P.terms v⟩⟩

theorem generationSurface (q : PR 2) :
    GeneratedTerm q ↔ ∃ t, Nonempty (Surface Builder.standard (.has [] t (Annotated.AccAll q))) :=
  (fromGenerators q).trans (total q)

theorem generationExternal (q : PR 2) :
    GeneratedTerm q ↔ SetLogic.Provable external (PR.WF q) :=
  (fromGenerators q).trans (pointwise q)

end GeneralIIR.CwF
