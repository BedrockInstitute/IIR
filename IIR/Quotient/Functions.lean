module

public import IIR.Quotient.Universes

@[expose] public section

set_option autoImplicit false

/-! The paper's unary application and both directions of the pairing with abstraction. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

theorem lastType (A : Family Γ i) (B : Family (ext A) j) :
    image (image B (lift A (drop A))) (argument (image A (drop A)) (last A)) = B := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨a₀⟩ := well m p
  obtain ⟨b₀⟩ := well n (extName p m)
  let m' := imageName p m (dropName A)
  let n' := imageName (extName p m) n (liftName (extName p m) m (dropName A))
  exact (typeEq (extName p m)
    (imageName (extName (extName p m) m') n' (argumentName m' (lastName A))) n).mpr
    ⟨a₀.result b₀⟩

def openFn (A : Family Γ i) (B : Family (ext A) j) (f : Value (product A B)) : Value B :=
  along (lastType A B)
    (app (image A (drop A)) (image B (lift A (drop A)))
      (along (piNatural A B (drop A)) (action f (drop A))) (last A))

theorem openName {A : Family Γ i} {B : Family (ext A) j} {f : Value (product A B)}
    (p : Name₀ Γ g) (m : Name₂ A a) (n : Name₂ B b) (w : Name₃ f x) :
    Name₃ (openFn A B f) (applyLast g i j a b x) :=
  alongName (lastType A B)
    (appName (imageName p m (dropName A))
      (imageName (extName p m) n (liftName (extName p m) m (dropName A)))
      (alongName (piNatural A B (drop A)) (actName p (piName m n) w (dropName A))) (lastName A))

theorem openLam (A : Family Γ i) (B : Family (ext A) j) (v : Value B) :
    openFn A B (lam A B v) = v := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨x,w⟩ := witness v
  obtain ⟨a₀⟩ := well m p
  obtain ⟨b₀⟩ := well n (extName p m)
  obtain ⟨x₀⟩ := well w (extName p m) n
  exact (valueEq (extName p m) n (openName p m n (lamName m n w)) w).mpr
    ⟨a₀.unlam b₀ x₀⟩

theorem lamOpen (A : Family Γ i) (B : Family (ext A) j) (f : Value (product A B)) :
    lam A B (openFn A B f) = f := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨x,w⟩ := witness f
  obtain ⟨a₀⟩ := well m p
  obtain ⟨b₀⟩ := well n (extName p m)
  obtain ⟨x₀⟩ := well w p (piName m n)
  exact (valueEq p (piName m n) (lamName m n (openName p m n w)) w).mpr
    ⟨.eta a₀ b₀ x₀⟩

theorem applicationDerived (A : Family Γ i) (B : Family (ext A) j)
    (f : Value (product A B)) (v : Value A) :
    app A B f v = action (openFn A B f) (argument A v) :=
  (congrArg (fun z => app A B z v) (lamOpen A B f).symm).trans
    (beta A B (openFn A B f) v)

theorem openNatural (A : Family Δ i) (B : Family (ext A) j)
    (f : Value (product A B)) (σ : Hom Γ Δ) :
    openFn (image A σ) (image B (lift A σ))
      (along (piNatural A B σ) (action f σ)) = action (openFn A B f) (lift A σ) := by
  let H := lamNatural A B (openFn A B f) σ
  rw [lamOpen] at H
  rw [H,openLam]

end GeneralIIR.CwF

/-! Application is natural for substitutions with arbitrary endpoints. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

theorem argumentComp (A : Family Δ i) (u : Value A) (σ : Hom Γ Δ) :
    comp (argument A u) σ =
      comp (lift A σ) (argument (image A σ) (action u σ)) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨y,v⟩ := witness u
  obtain ⟨s,t⟩ := witness σ
  obtain ⟨a₀⟩ := well m q
  obtain ⟨y₀⟩ := well v q m
  obtain ⟨s₀⟩ := well t p q
  let r := imageName q m t
  exact (homEq p (extName q m) (compName q (argumentName m v) t)
    (compName (extName p r) (liftName p m t) (argumentName r (actName q m v t)))).mpr
    ⟨.plug a₀ y₀ s₀⟩

theorem resultNatural (A : Family Δ i) (B : Family (ext A) j) (u : Value A) (σ : Hom Γ Δ) :
    image (image B (argument A u)) σ =
      image (image B (lift A σ)) (argument (image A σ) (action u σ)) :=
  (imageComp B (argument A u) σ).trans
    ((congrArg (image B) (argumentComp A u σ)).trans
      (imageComp B (lift A σ) (argument (image A σ) (action u σ))).symm)

theorem appNatural (A : Family Δ i) (B : Family (ext A) j)
    (f : Value (product A B)) (u : Value A) (σ : Hom Γ Δ) :
    along (resultNatural A B u σ) (action (app A B f u) σ) =
      app (image A σ) (image B (lift A σ)) (along (piNatural A B σ) (action f σ)) (action u σ) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨a,m⟩ := witness A
  obtain ⟨b,n⟩ := witness B
  obtain ⟨x,w⟩ := witness f
  obtain ⟨y,v⟩ := witness u
  obtain ⟨s,t⟩ := witness σ
  obtain ⟨a₀⟩ := well m q
  obtain ⟨b₀⟩ := well n (extName q m)
  obtain ⟨x₀⟩ := well w q (piName m n)
  obtain ⟨y₀⟩ := well v q m
  obtain ⟨s₀⟩ := well t p q
  let r := imageName q m t
  let e := imageName (extName q m) n (liftName p m t)
  let v' := actName q m v t
  let l := imageName (extName q m) n (argumentName m v)
  let L := imageName q l t
  let R := imageName (extName p r) e (argumentName r v')
  obtain ⟨eq⟩ := (typeEq p L R).mp (resultNatural A B u σ)
  exact (valueEq p R (alongName (resultNatural A B u σ) (actName q l (appName m n w v) t))
    (appName r e (alongName (piNatural A B σ) (actName q (piName m n) w t)) v')).mpr
    ⟨(Tree.appSub a₀ b₀ x₀ y₀ s₀).convert eq⟩

end GeneralIIR.CwF

/-! A constant is a closed section. Its use at any context is exactly its pullback. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

def familyOf (p : Name₀ Γ g) (q : Nonempty (Tree d (.ty g a i))) : Family Γ i :=
  (tRel Γ i).pack a (by obtain ⟨w⟩ := q; exact typeAt p w)

theorem familyName (p : Name₀ Γ g) (q : Nonempty (Tree d (.ty g a i))) :
    Name₂ (familyOf p q) a := ⟨_,rfl⟩

def valueOf {A : Family Γ i} (p : Name₀ Γ g) (q : Name₂ A a)
    (r : Nonempty (Tree d (.has g x a))) : Value A :=
  (vRel A).pack x (by obtain ⟨w⟩ := r; exact valueAt p q w)

theorem valueName {A : Family Γ i} (p : Name₀ Γ g) (q : Name₂ A a)
    (r : Nonempty (Tree d (.has g x a))) :
    Name₃ (valueOf p q r) x := ⟨_,rfl⟩

def Domain (d : Display) : Prop :=
  ∀ s, Nonempty (Tree d (.ty [] (d.type s) (d.level s)))

def target (h : Domain d) (s : IIR.Symbol) : Family (empty d) (d.level s) :=
  familyOf (emptyName d) (h s)

theorem targetName (h : Domain d) (s : IIR.Symbol) :
    Name₂ (target h s) (d.type s) := familyName _ _

def localFamily (h : Domain d) (s : IIR.Symbol) (Γ : Ctx d) : Family Γ (d.level s) :=
  image (target h s) (terminal Γ)

theorem localName (h : Domain d) (s : IIR.Symbol) (Γ : Ctx d) :
    Name₂ (localFamily h s Γ) (d.localType s) :=
  imageName (emptyName d) (targetName h s) (nilName Γ)

def constant (h : Domain d) (s : IIR.Symbol) (Γ : Ctx d) : Value (localFamily h s Γ) :=
  (vRel (localFamily h s Γ)).pack (.const s) (by
    obtain ⟨g,p⟩ := witness Γ
    obtain ⟨c⟩ := well p
    obtain ⟨t⟩ := h s
    exact valueAt p (localName h s Γ) (.constant s c t))

theorem constantName (h : Domain d) (s : IIR.Symbol) (Γ : Ctx d) :
    Name₃ (constant h s Γ) (.const s) := ⟨_,rfl⟩

theorem localNatural (h : Domain d) (s : IIR.Symbol) (σ : Hom Γ Δ) :
    image (localFamily h s Δ) σ = localFamily h s Γ :=
  (imageComp (target h s) (terminal Δ) σ).trans (congrArg (image _) (onlyToEmpty _))

theorem constantNatural (h : Domain d) (s : IIR.Symbol) (σ : Hom Γ Δ) :
    along (localNatural h s σ) (action (constant h s Δ) σ) = constant h s Γ := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨k,q⟩ := witness Δ
  obtain ⟨t,m⟩ := witness σ
  obtain ⟨c⟩ := well p
  obtain ⟨e⟩ := well m p q
  obtain ⟨a₀⟩ := h s
  exact (valueEq p (localName h s Γ)
    (alongName (localNatural h s σ)
       (actName q (localName h s Δ) (constantName h s Δ) m))
    (constantName h s Γ)).mpr ⟨.constSub s c e a₀⟩

theorem closedTarget (h : Domain d) (s : IIR.Symbol) :
    localFamily h s (empty d) = target h s :=
  (congrArg (image (target h s)) (onlyToEmpty (identity _)).symm).trans (imageId _)

def primitive (h : Domain d) (s : IIR.Symbol) : Value (target h s) :=
  along (closedTarget h s) (constant h s (empty d))

theorem constantAsPull (h : Domain d) (s : IIR.Symbol) (Γ : Ctx d) :
    action (primitive h s) (terminal Γ) = constant h s Γ := by
  suffices w : ∀ {A B : Family (empty d) (d.level s)} (e : A = B) (v : Value A),
      action (along e v) (terminal Γ) =
        along (congrArg (fun X => image X (terminal Γ)) e) (action v (terminal Γ)) from
    (w (closedTarget h s) (constant h s (empty d))).trans (constantNatural h s _)
  intro A B e v
  cases e
  rfl

end GeneralIIR.CwF

/-! Every primitive law, its reindexings and its instances on open arguments. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

structure Sorted (d : Display) (l : IIR.Rule → Nat) : Prop where
  ty : ∀ r, Nonempty (Tree d (.ty [] (d.lawType r) (l r)))
  left : ∀ r, Nonempty (Tree d (.has [] (d.lhs r) (d.lawType r)))
  right : ∀ r, Nonempty (Tree d (.has [] (d.rhs r) (d.lawType r)))

namespace Sorted
variable {l : IIR.Rule → Nat} (h : Sorted d l) (r : IIR.Rule)

def lawType : Family (empty d) (l r) := familyOf (emptyName d) (h.ty r)

theorem name : Name₂ (h.lawType r) (d.lawType r) := familyName _ _

def lhs : Value (h.lawType r) := valueOf (emptyName d) (h.name r) (h.left r)
def rhs : Value (h.lawType r) := valueOf (emptyName d) (h.name r) (h.right r)

theorem before : Name₃ (h.lhs r) (d.lhs r) := valueName _ _ _
theorem after : Name₃ (h.rhs r) (d.rhs r) := valueName _ _ _

theorem compute : h.lhs r = h.rhs r := by
  obtain ⟨t⟩ := h.ty r
  obtain ⟨a⟩ := h.left r
  obtain ⟨b⟩ := h.right r
  exact (valueEq (emptyName d) (h.name r) (h.before r) (h.after r)).mpr ⟨.compute r t a b⟩

theorem inContext (σ : Hom Γ Δ) :
    action (action (h.lhs r) (terminal Δ)) σ = action (action (h.rhs r) (terminal Δ)) σ :=
  congrArg (fun v => action (action v (terminal Δ)) σ) (h.compute r)

end Sorted

/-- Successive applications to an arbitrary finite spine, with conversions at the
actual fibres along the way. The type of the result can change at every step. -/
inductive Calls : {i j : Nat} → Family Γ i → Family Γ j → Type where
  | stop {i : Nat} {A : Family Γ i} : Calls A A
  | cast {i j : Nat} {A B : Family Γ i} {C : Family Γ j} (e : A = B) (rest : Calls B C) : Calls A C
  | pass {i j k : Nat} (A : Family Γ i) (B : Family (ext A) j) (v : Value A) {C : Family Γ k}
    (rest : Calls (image B (argument A v)) C) : Calls (product A B) C

-- The inductive recursor computes definitionally. It is not extracted to native code.
noncomputable def Calls.run {A : Family Γ i} {B : Family Γ j} (p : Calls A B) : Value A → Value B :=
  Calls.rec (motive := fun {_ _} A B _ => Value A → Value B)
    (fun {_ _} x => x)
    (fun {_ _ _ _ _} e _ step x => step (along e x))
    (fun {_ _ _} X Y v {_} _ step f => step (app X Y f v)) p

theorem Sorted.atCalls {l : IIR.Rule → Nat} (h : Sorted d l) (r : IIR.Rule)
    {B : Family Γ i} (q : Calls (image (h.lawType r) (terminal Γ)) B) :
    q.run (action (h.lhs r) (terminal Γ)) = q.run (action (h.rhs r) (terminal Γ)) :=
  congrArg (fun v => q.run (action v (terminal Γ))) (h.compute r)

theorem Calls.head {A : Family Γ i} {B : Family (ext A) j} (v : Value A)
    {C : Family Γ k} (tail : Calls (image B (argument A v)) C) (u : Value B) :
    (pass A B v tail).run (lam A B u) = tail.run (action u (argument A v)) :=
  congrArg tail.run (beta A B u v)

end GeneralIIR.CwF
