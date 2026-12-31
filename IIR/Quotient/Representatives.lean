module

public import IIR.Results.Theorems

@[expose] public section

set_option autoImplicit false

/-! Quotient carriers for the displayed judgements. No representative
is selected globally. A calculation on several representatives descends
when its result is a unique class, with a witness for every input. -/
namespace GeneralIIR.CwF

structure SortCode (X : Type) where
  edge : X → X → Prop
  rev : ∀ {a b}, edge a b → edge b a
  seq : ∀ {a b c}, edge a b → edge b c → edge a c

structure Samples (X : Type) where
  good : X → Prop
  point : ∃ x, good x
  run : ∀ {B : Type}, [Subsingleton B] → (∀ x, good x → B) → B

variable {X Y : Type}

def Samples.and (A : Samples X) (B : Samples Y) : Samples (X × Y) where
  good x := A.good x.1 ∧ B.good x.2
  point := by
    obtain ⟨a,h⟩ := A.point
    obtain ⟨b,k⟩ := B.point
    exact ⟨(a,b),h,k⟩
  run f := A.run fun a h => B.run fun b k => f (a,b) ⟨h,k⟩

namespace SortCode

def eqv (R : SortCode X) : Setoid {x // R.edge x x} where
  r a b := R.edge a.val b.val
  iseqv := ⟨fun a => a.property,fun h => R.rev h,fun h k => R.seq h k⟩

def Obj (R : SortCode X) : Type := Quotient R.eqv
def pack (R : SortCode X) (x : X) (h : R.edge x x) : R.Obj :=
  Quotient.mk R.eqv ⟨x,h⟩
def Reads (R : SortCode X) (a : R.Obj) (x : X) : Prop :=
  ∃ h, R.pack x h = a

variable {R : SortCode X} {a b : R.Obj} {x y : X}

theorem witness (a : R.Obj) : ∃ x, R.Reads a x := by
  obtain ⟨⟨x,h⟩,k⟩ := Quotient.exists_rep (s := R.eqv) a
  exact ⟨x,h,k⟩

def inputs (R : SortCode X) (a : R.Obj) : Samples X where
  good := R.Reads a
  point := witness a
  run := by
    intro B h f
    exact Quotient.recOnSubsingleton (s := R.eqv)
      (motive := fun a => (∀ x, R.Reads a x → B) → B) a
      (fun z k => k z.val ⟨z.property,rfl⟩) f

theorem well (p : R.Reads a x) : R.edge x x := by obtain ⟨h,_⟩ := p; exact h

theorem compare (p : R.Reads a x) (q : R.Reads a y) : R.edge x y := by
  obtain ⟨h,rfl⟩ := p
  obtain ⟨k,e⟩ := q
  exact Quotient.exact (s := R.eqv) (a := ⟨x,h⟩) (b := ⟨y,k⟩) e.symm

theorem sound (p : R.Reads a x) (q : R.Reads b y) (e : R.edge x y) : a = b := by
  obtain ⟨h,rfl⟩ := p
  obtain ⟨k,rfl⟩ := q
  exact Quotient.sound (s := R.eqv) (a := ⟨x,h⟩) (b := ⟨y,k⟩) e

theorem move (p : R.Reads a x) (e : R.edge x y) : R.Reads a y :=
  let h := R.seq (R.rev e) e
  ⟨h,sound ⟨h,rfl⟩ p (R.rev e)⟩

theorem same (p : R.Reads a x) (q : R.Reads b x) : a = b :=
  sound p q (well p)

theorem origin (R : SortCode X) (x : X) (e : R.edge x x) :
    R.Reads (R.pack x e) x := ⟨e,rfl⟩

def build (R : SortCode Y) (S : Samples X) (f : X → Y)
    (e : ∀ a b, S.good a → S.good b → R.edge (f a) (f b)) :
    {v : R.Obj // ∀ a, S.good a → R.Reads v (f a)} := by
  haveI : Subsingleton {v : R.Obj // ∀ a, S.good a → R.Reads v (f a)} := by
    constructor
    intro v w
    obtain ⟨a,h⟩ := S.point
    exact Subtype.ext (same (v.property a h) (w.property a h))
  exact S.run fun a h => ⟨_,fun b k =>
    move (R.origin (f a) (e a a h h)) (e a b h k)⟩

end SortCode
end GeneralIIR.CwF

/-! Fibres over context classes and type classes. Their tests use every
representative of every displayed base. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

def cRel (d : Display) : SortCode Context where
  edge g h := Nonempty (Tree d (.context g h))
  rev := fun ⟨p⟩ => ⟨p.contextSymm⟩
  seq := fun ⟨p⟩ ⟨q⟩ => ⟨p.contextTrans q⟩

abbrev Ctx (d : Display) := (cRel d).Obj

variable {d : Display} {i j : Nat}

def sRel (Γ Δ : Ctx d) : SortCode Arr where
  edge s t := ∀ ⦃g h⦄, (cRel d).Reads Γ g → (cRel d).Reads Δ h →
    Nonempty (Tree d (.arrow g s t h))
  rev := by
    intro _ _ f _ _ h k
    obtain ⟨p⟩ := f h k
    exact ⟨p.arrowSymm⟩
  seq := by
    intro _ _ _ f l _ _ h k
    obtain ⟨p⟩ := f h k
    obtain ⟨q⟩ := l h k
    exact ⟨p.arrowTrans q⟩

abbrev Hom (Γ Δ : Ctx d) := (sRel Γ Δ).Obj

def tRel (Γ : Ctx d) (i : Nat) : SortCode Term where
  edge a b := ∀ ⦃g⦄, (cRel d).Reads Γ g → Nonempty (Tree d (.term g a b (.U i)))
  rev := by
    intro _ _ f _ h
    obtain ⟨p⟩ := f h
    exact ⟨p.symm⟩
  seq := by
    intro _ _ _ f l _ h
    obtain ⟨p⟩ := f h
    obtain ⟨q⟩ := l h
    exact ⟨p.trans q⟩

abbrev Family (Γ : Ctx d) (i : Nat) := (tRel Γ i).Obj

def vRel {Γ : Ctx d} (A : Family Γ i) : SortCode Term where
  edge s t := ∀ ⦃g a⦄, (cRel d).Reads Γ g → (tRel Γ i).Reads A a →
    Nonempty (Tree d (.term g s t a))
  rev := by
    intro _ _ f _ _ h k
    obtain ⟨p⟩ := f h k
    exact ⟨p.symm⟩
  seq := by
    intro _ _ _ f l _ _ h k
    obtain ⟨p⟩ := f h k
    obtain ⟨q⟩ := l h k
    exact ⟨p.trans q⟩

abbrev Value {Γ : Ctx d} (A : Family Γ i) := (vRel A).Obj

variable {Γ Δ Θ : Ctx d} {g h : Context} {a b x y : Term}
  {s t : Arr} {A : Family Γ i}

abbrev Name₀ (Γ : Ctx d) := (cRel d).Reads Γ
abbrev Name₁ {Γ Δ : Ctx d} (f : Hom Γ Δ) := (sRel Γ Δ).Reads f
abbrev Name₂ {Γ : Ctx d} (A : Family Γ i) := (tRel Γ i).Reads A
abbrev Name₃ {Γ : Ctx d} {A : Family Γ i} (t : Value A) := (vRel A).Reads t

theorem homAt (p : Name₀ Γ g) (q : Name₀ Δ h) (f : Tree d (.arrow g s t h)) :
    (sRel Γ Δ).edge s t := by
  intro _ _ r u
  obtain ⟨r₀⟩ := compare p r
  obtain ⟨u₀⟩ := compare q u
  exact ⟨.changeEnds r₀ u₀ f⟩

theorem typeAt (p : Name₀ Γ g) (f : Tree d (.term g a b (.U i))) :
    (tRel Γ i).edge a b := by
  intro _ r
  obtain ⟨r₀⟩ := compare p r
  exact ⟨.changeBase r₀ f⟩

theorem valueAt (p : Name₀ Γ g) (q : Name₂ A a) (f : Tree d (.term g x y a)) :
    (vRel A).edge x y := by
  intro _ _ r u
  obtain ⟨r₀⟩ := compare p r
  obtain ⟨u₀⟩ := compare q u p
  exact ⟨.changeBase r₀ (.convert f u₀)⟩

theorem homEq {f k : Hom Γ Δ} (p : Name₀ Γ g) (q : Name₀ Δ h)
    (m : Name₁ f s) (n : Name₁ k t) :
    f = k ↔ Nonempty (Tree d (.arrow g s t h)) :=
  ⟨fun eq => by subst k; exact compare m n p q, fun ⟨e⟩ => sound m n (homAt p q e)⟩

theorem typeEq {B : Family Γ i} (p : Name₀ Γ g) (m : Name₂ A a) (n : Name₂ B b) :
    A = B ↔ Nonempty (Tree d (.term g a b (.U i))) :=
  ⟨fun eq => by subst B; exact compare m n p, fun ⟨e⟩ => sound m n (typeAt p e)⟩

theorem valueEq {u v : Value A} (p : Name₀ Γ g) (q : Name₂ A a)
    (m : Name₃ u x) (n : Name₃ v y) :
    u = v ↔ Nonempty (Tree d (.term g x y a)) :=
  ⟨fun eq => by subst v; exact compare m n p q, fun ⟨e⟩ => sound m n (valueAt p q e)⟩

theorem castName {B : Family Γ i} (e : A = B) {u : Value A} (p : Name₃ u x) :
    Name₃ (e ▸ u : Value B) x := by
  subst B
  exact p

theorem castBase {B : Family Γ i} (e : Γ = Δ) (n : Name₂ B b) :
    Name₂ (e ▸ B : Family Δ i) b := by
  subst Δ
  exact n

theorem castEnds {F : Hom Γ Δ} (e : Γ = Θ) (n : Name₁ F s) :
    Name₁ (e ▸ F : Hom Θ Δ) s := by
  subst Θ
  exact n

end GeneralIIR.CwF

/-! Contexts and maps on actual quotients, including joint variation of the intermediate telescope. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

abbrev S₀ (Γ : Ctx d) := (cRel d).inputs Γ
abbrev S₁ (f : Hom Γ Δ) := (sRel Γ Δ).inputs f
abbrev S₂ (A : Family Γ i) := (tRel Γ i).inputs A
abbrev S₃ {A : Family Γ i} (u : Value A) := (vRel A).inputs u

def empty (d : Display) : Ctx d := (cRel d).pack [] ⟨.empty⟩
theorem emptyName (d : Display) : Name₀ (empty d) [] := ⟨_,rfl⟩

def identity (Γ : Ctx d) : Hom Γ Γ :=
  (sRel Γ Γ).pack .id (by
    obtain ⟨g,h⟩ := witness Γ
    obtain ⟨p⟩ := well h
    exact homAt h h (.identity p))

theorem idName (Γ : Ctx d) : Name₁ (identity Γ) .id := ⟨_,rfl⟩

def terminal (Γ : Ctx d) : Hom Γ (empty d) :=
  (sRel Γ (empty d)).pack .nil (by
    obtain ⟨g,h⟩ := witness Γ
    obtain ⟨p⟩ := well h
    exact homAt h (emptyName d) (.terminal p))

theorem nilName (Γ : Ctx d) : Name₁ (terminal Γ) .nil := ⟨_,rfl⟩

theorem onlyToEmpty (f : Hom Γ (empty d)) : f = terminal Γ := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨s,h⟩ := witness f
  obtain ⟨v⟩ := well h p (emptyName d)
  exact (homEq p (emptyName d) h (nilName Γ)).mpr ⟨.unique v⟩

def composite (f : Hom Δ Θ) (e : Hom Γ Δ) :
    {w : Hom Γ Θ // ∀ ⦃r s t⦄, Name₀ Δ r → Name₁ f s → Name₁ e t →
      Name₁ w (.comp r s t)} := by
  let c := (sRel Γ Θ).build ((S₀ Δ).and ((S₁ f).and (S₁ e)))
    (fun u => .comp u.1 u.2.1 u.2.2) (by
      rintro ⟨m,s,t⟩ ⟨n,x,y⟩ ⟨p,u,v⟩ ⟨q,u',v'⟩ g h r k
      obtain ⟨a⟩ := compare p q
      obtain ⟨b⟩ := compare u u' p k
      obtain ⟨c⟩ := compare v v' r p
      exact ⟨.comp a b c⟩)
  exact ⟨c.val,fun m s t p h k => c.property (m,s,t) ⟨p,h,k⟩⟩

def comp (f : Hom Δ Θ) (e : Hom Γ Δ) : Hom Γ Θ := (composite f e).val
theorem compName {f : Hom Δ Θ} {e : Hom Γ Δ} (p : Name₀ Δ r) (u : Name₁ f s) (v : Name₁ e t) :
    Name₁ (comp f e) (.comp r s t) := (composite f e).property p u v

theorem leftUnit (f : Hom Γ Δ) : comp (identity Δ) f = f := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨s,u⟩ := witness f
  obtain ⟨t⟩ := well u p q
  exact (homEq p q (compName q (idName Δ) u) u).mpr ⟨.leftId t⟩

theorem rightUnit (f : Hom Γ Δ) : comp f (identity Γ) = f := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨s,u⟩ := witness f
  obtain ⟨t⟩ := well u p q
  exact (homEq p q (compName p u (idName Γ)) u).mpr ⟨.rightId t⟩

theorem associativity (f : Hom Θ Ξ) (e : Hom Δ Θ) (r : Hom Γ Δ) :
    comp (comp f e) r = comp f (comp e r) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨l,m⟩ := witness Θ
  obtain ⟨a,b⟩ := witness Ξ
  obtain ⟨s,u⟩ := witness f
  obtain ⟨t,v⟩ := witness e
  obtain ⟨z,k⟩ := witness r
  obtain ⟨u₀⟩ := well u m b
  obtain ⟨v₀⟩ := well v q m
  obtain ⟨k₀⟩ := well k p q
  exact (homEq p b (compName q (compName m u v) k) (compName m u (compName q v k))).mpr
    ⟨.assoc u₀ v₀ k₀⟩

end GeneralIIR.CwF
