module

public import IIR.Quotient.Comprehension

@[expose] public section

set_option autoImplicit false

/-! Russell conversion with both inverse laws and its compatibility with arbitrary substitutions. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

def uni (Γ : Ctx d) (i : Nat) : Family Γ (i+1) :=
  (tRel Γ (i+1)).pack (.U i) (by
    intro _ p
    obtain ⟨h⟩ := well p
    exact ⟨.univ _ h⟩)

theorem uniName (Γ : Ctx d) (i : Nat) : Name₂ (uni Γ i) (.U i) := ⟨_,rfl⟩

theorem imageUni (i : Nat) (f : Hom Γ Δ) : image (uni Δ i) f = uni Γ i := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨s,r⟩ := witness f
  obtain ⟨u⟩ := well r p q
  exact (typeEq p (imageName q (uniName Δ i) r) (uniName Γ i)).mpr ⟨.univSub _ u⟩

def codeData (A : Family Γ i) :
    {u : Value (uni Γ i) // ∀ a, Name₂ A a → Name₃ u a} :=
  (vRel (uni Γ i)).build (S₂ A) id (by
    intro x y m n
    obtain ⟨g,p⟩ := witness Γ
    obtain ⟨k⟩ := compare m n p
    exact valueAt p (uniName Γ i) k)

def code (A : Family Γ i) : Value (uni Γ i) := (codeData A).val

theorem codeName {A : Family Γ i} (p : Name₂ A a) : Name₃ (code A) a :=
  (codeData A).property a p

def decodeData (u : Value (uni Γ i)) :
    {B : Family Γ i // ∀ a, Name₃ u a → Name₂ B a} :=
  (tRel Γ i).build (S₃ u) id (by
    intro x y m n g p
    exact compare m n p (uniName Γ i))

def decode (u : Value (uni Γ i)) : Family Γ i := (decodeData u).val

theorem decodeName {u : Value (uni Γ i)} (p : Name₃ u x) : Name₂ (decode u) x :=
  (decodeData u).property x p

theorem decodeCode (A : Family Γ i) : decode (code A) = A := by
  obtain ⟨a,h⟩ := witness A
  exact same (decodeName (codeName h)) h

theorem codeDecode (t : Value (uni Γ i)) : code (decode t) = t := by
  obtain ⟨x,h⟩ := witness t
  exact same (codeName (decodeName h)) h

theorem codeNatural (A : Family Δ i) (f : Hom Γ Δ) :
    along (imageUni i f) (action (code A) f) = code (image A f) := by
  obtain ⟨h,p⟩ := witness Δ
  obtain ⟨a,q⟩ := witness A
  obtain ⟨s,k⟩ := witness f
  exact same (alongName (imageUni i f) (actName p (uniName Δ i) (codeName q) k))
    (codeName (imageName p q k))

theorem decodeNatural (t : Value (uni Δ i)) (f : Hom Γ Δ) :
    decode (along (imageUni i f) (action t f)) = image (decode t) f := by
  obtain ⟨h,p⟩ := witness Δ
  obtain ⟨a,q⟩ := witness t
  obtain ⟨s,k⟩ := witness f
  exact same (decodeName (alongName (imageUni i f) (actName p (uniName Δ i) q k)))
    (imageName p (decodeName q) k)

end GeneralIIR.CwF

/-! Dependent products and abstraction on the quotient. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

def piData (A : Family Γ i) (B : Family (ext A) j) :
    {P : Family Γ (max i j) // ∀ ⦃a b⦄, Name₂ A a → Name₂ B b → Name₂ P (.pi a b)} := by
  let c := (tRel Γ (max i j)).build ((S₂ A).and (S₂ B)) (fun x => .pi x.1 x.2) (by
    rintro ⟨a,b⟩ ⟨a',b'⟩ ⟨m,n⟩ ⟨m',n'⟩ g p
    obtain ⟨r⟩ := compare m m' p
    obtain ⟨s⟩ := compare n n' (extName p m)
    exact ⟨.pi r s⟩)
  exact ⟨c.val,fun a b p q => c.property (a,b) ⟨p,q⟩⟩

def product (A : Family Γ i) (B : Family (ext A) j) : Family Γ (max i j) := (piData A B).val

theorem piName {A : Family Γ i} {B : Family (ext A) j}
    (r : Name₂ A a) (s : Name₂ B b) : Name₂ (product A B) (.pi a b) :=
  (piData A B).property r s

def lamData (A : Family Γ i) (B : Family (ext A) j) (u : Value B) :
    {v : Value (product A B) // ∀ ⦃a b x⦄, Name₂ A a → Name₂ B b → Name₃ u x →
        Name₃ v (.lam a b x)} := by
  let c := (vRel (product A B)).build ((S₂ A).and ((S₂ B).and (S₃ u)))
    (fun x => .lam x.1 x.2.1 x.2.2) (by
      rintro ⟨a,b,x⟩ ⟨a',b',x'⟩ ⟨m,n,v⟩ ⟨m',n',v'⟩
      obtain ⟨g,p⟩ := witness Γ
      obtain ⟨r⟩ := compare m m' p
      obtain ⟨s⟩ := compare n n' (extName p m)
      obtain ⟨t⟩ := compare v v' (extName p m) n
      exact valueAt p (piName m n) (.lam r s t))
  exact ⟨c.val,fun a b x p q r => c.property (a,b,x) ⟨p,q,r⟩⟩

def lam (A : Family Γ i) (B : Family (ext A) j) (u : Value B) : Value (product A B) :=
  (lamData A B u).val

theorem lamName {A : Family Γ i} {B : Family (ext A) j} {u : Value B}
    (r : Name₂ A a) (s : Name₂ B b) (v : Name₃ u x) :
    Name₃ (lam A B u) (.lam a b x) := (lamData A B u).property r s v

theorem piNatural (A : Family Δ i) (B : Family (ext A) j) (f : Hom Γ Δ) :
    image (product A B) f = product (image A f) (image B (lift A f)) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨s,u⟩ := witness f
  obtain ⟨a₀⟩ := well m q
  obtain ⟨b₀⟩ := well n (extName q m)
  obtain ⟨s₀⟩ := well u p q
  exact (typeEq p (imageName q (piName m n) u)
    (piName (imageName q m u) (imageName (extName q m) n (liftName p m u)))).mpr
    ⟨.piSub a₀ b₀ s₀⟩

theorem lamNatural (A : Family Δ i) (B : Family (ext A) j) (v : Value B) (f : Hom Γ Δ) :
    along (piNatural A B f) (action (lam A B v) f) =
      lam (image A f) (image B (lift A f)) (action v (lift A f)) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨x,c⟩ := witness v
  obtain ⟨s,u⟩ := witness f
  obtain ⟨a₀⟩ := well m q
  obtain ⟨b₀⟩ := well n (extName q m)
  obtain ⟨x₀⟩ := well c (extName q m) n
  obtain ⟨s₀⟩ := well u p q
  let N := imageName (extName q m) n (liftName p m u)
  exact (valueEq p (piName (imageName q m u) N)
    (alongName (piNatural A B f) (actName q (piName m n) (lamName m n c) u))
    (lamName (imageName q m u) N (actName (extName q m) n c (liftName p m u)))).mpr
    ⟨(Tree.lamSub a₀ b₀ x₀ s₀).convert (.piSub a₀ b₀ s₀)⟩

end GeneralIIR.CwF

/-! Binary application, including both annotations, and its beta equation. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

def argument (A : Family Γ i) (v : Value A) : Hom Γ (ext A) :=
  append (identity Γ) A (along (imageId A).symm v)

theorem argumentName {A : Family Γ i} {u : Value A}
    (p : Name₂ A a) (n : Name₃ u x) : Name₁ (argument A u) (.atArg a x) :=
  appendName p (idName Γ) (alongName (imageId A).symm n)

def appData (A : Family Γ i) (B : Family (ext A) j) (f : Value (product A B)) (u : Value A) :
    {v : Value (image B (argument A u)) // ∀ ⦃a b x y⦄, Name₂ A a → Name₂ B b →
      Name₃ f x → Name₃ u y → Name₃ v (.app a b x y)} := by
  let c := (vRel (image B (argument A u))).build
    ((S₂ A).and ((S₂ B).and ((S₃ f).and (S₃ u))))
    (fun x => .app x.1 x.2.1 x.2.2.1 x.2.2.2) (by
      rintro ⟨a,b,x,y⟩ ⟨a',b',x',y'⟩ ⟨m,n,w,v⟩ ⟨m',n',w',v'⟩
      obtain ⟨g,p⟩ := witness Γ
      obtain ⟨r⟩ := compare m m' p
      obtain ⟨s⟩ := compare n n' (extName p m)
      obtain ⟨t⟩ := compare w w' p (piName m n)
      obtain ⟨k⟩ := compare v v' p m
      exact valueAt p (imageName (extName p m) n (argumentName m v)) (.app r s t k))
  exact ⟨c.val,fun a b x y p q v w => c.property (a,b,x,y) ⟨p,q,v,w⟩⟩

def app (A : Family Γ i) (B : Family (ext A) j) (f : Value (product A B)) (u : Value A) :
    Value (image B (argument A u)) := (appData A B f u).val

theorem appName {A : Family Γ i} {B : Family (ext A) j} {f : Value (product A B)}
    {u : Value A} (r : Name₂ A a) (s : Name₂ B b) (t : Name₃ f x) (v : Name₃ u y) :
    Name₃ (app A B f u) (.app a b x y) := (appData A B f u).property r s t v

theorem beta (A : Family Γ i) (B : Family (ext A) j) (v : Value B) (u : Value A) :
    app A B (lam A B v) u = action v (argument A u) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨x,w⟩ := witness v
  obtain ⟨y,k⟩ := witness u
  obtain ⟨a₀⟩ := well m p
  obtain ⟨b₀⟩ := well n (extName p m)
  obtain ⟨x₀⟩ := well w (extName p m) n
  obtain ⟨y₀⟩ := well k p m
  exact (valueEq p (imageName (extName p m) n (argumentName m k))
    (appName m n (lamName m n w) k) (actName (extName p m) n w (argumentName m k))).mpr
    ⟨.beta a₀ b₀ x₀ y₀⟩

end GeneralIIR.CwF
