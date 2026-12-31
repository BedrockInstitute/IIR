module

public import IIR.Preliminaries

@[expose] public section

set_option autoImplicit false

/-! A height-restricted copy of the exact displayed rules. Only universe,
constant and computation introductions have extra bounds. -/
namespace GeneralIIR.Tight
open Stratification.FiniteBounds
structure Window where
  display : Display
  cap : Nat
  cost : Nat → Prop

def Window.Permits (d : Window) (r : Head) :=
  sizeOfHead r ≤ d.cap ∧ ∀ i ∈ dataLevels r, d.cost i

inductive Tree (d : Window) : Cell → Type where
  | empty : Tree d (.ok [])
  | extend {Γ Δ A B i} :
      Tree d (.context Γ Δ) → Tree d (.term Γ A B (.U i)) →
      Tree d (.context (A :: Γ) (B :: Δ))
  | contextSymm {Γ Δ} : Tree d (.context Γ Δ) → Tree d (.context Δ Γ)
  | contextTrans {Γ Δ Θ} : Tree d (.context Γ Δ) → Tree d (.context Δ Θ) →
      Tree d (.context Γ Θ)
  | arrowSymm {Γ Δ σ τ} : Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ τ σ Δ)
  | arrowTrans {Γ Δ σ τ ρ} : Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ τ ρ Δ) →
      Tree d (.arrow Γ σ ρ Δ)
  | symm {Γ t u A} : Tree d (.term Γ t u A) → Tree d (.term Γ u t A)
  | trans {Γ t u v A} : Tree d (.term Γ t u A) → Tree d (.term Γ u v A) →
      Tree d (.term Γ t v A)
  | changeEnds {Γ Γ' Δ Δ' σ τ} :
      Tree d (.context Γ Γ') → Tree d (.context Δ Δ') →
      Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ' σ τ Δ')
  | changeBase {Γ Δ t u A} :
      Tree d (.context Γ Δ) → Tree d (.term Γ t u A) → Tree d (.term Δ t u A)
  | convert {Γ t u A B i} :
      Tree d (.term Γ t u A) → Tree d (.term Γ A B (.U i)) → Tree d (.term Γ t u B)

  | terminal {Γ} : Tree d (.ok Γ) → Tree d (.map Γ .nil [])
  | unique {Γ σ} : Tree d (.map Γ σ []) → Tree d (.arrow Γ σ .nil [])
  | identity {Γ} : Tree d (.ok Γ) → Tree d (.map Γ .id Γ)
  | comp {Γ Δ Δ' Θ σ τ ρ θ} :
      Tree d (.context Δ Δ') → Tree d (.arrow Δ σ τ Θ) → Tree d (.arrow Γ ρ θ Δ) →
      Tree d (.arrow Γ (.comp Δ σ ρ) (.comp Δ' τ θ) Θ)
  | leftId {Γ Δ σ} : Tree d (.map Γ σ Δ) →
      Tree d (.arrow Γ (.comp Δ .id σ) σ Δ)
  | rightId {Γ Δ σ} : Tree d (.map Γ σ Δ) →
      Tree d (.arrow Γ (.comp Γ σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Tree d (.map Θ σ Ξ) → Tree d (.map Δ τ Θ) → Tree d (.map Γ ρ Δ) →
      Tree d (.arrow Γ (.comp Δ (.comp Θ σ τ) ρ) (.comp Θ σ (.comp Δ τ ρ)) Ξ)
  | weaken {Γ A i} : Tree d (.ty Γ A i) → Tree d (.map (A :: Γ) .p Γ)
  | last {Γ A i} : Tree d (.ty Γ A i) →
      Tree d (.has (A :: Γ) .q (pull Γ i A .p))
  | snoc {Γ Δ A A' i σ τ t u} :
      Tree d (.term Δ A A' (.U i)) → Tree d (.arrow Γ σ τ Δ) →
      Tree d (.term Γ t u (pull Δ i A σ)) →
      Tree d (.arrow Γ (.snoc A σ t) (.snoc A' τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Tree d (.ty Δ A i) → Tree d (.map Γ σ Δ) → Tree d (.has Γ t (pull Δ i A σ)) →
      Tree d (.arrow Γ (.comp (A :: Δ) .p (.snoc A σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Tree d (.ty Δ A i) → Tree d (.map Γ σ Δ) → Tree d (.has Γ t (pull Δ i A σ)) →
      Tree d (.term Γ (.sub (A :: Δ) (pull Δ i A .p) .q (.snoc A σ t)) t (pull Δ i A σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Tree d (.ty Θ A i) → Tree d (.map Δ σ Θ) → Tree d (.has Δ t (pull Θ i A σ)) →
      Tree d (.map Γ τ Δ) →
      Tree d (.arrow Γ (.comp Δ (.snoc A σ t) τ)
        (.snoc A (.comp Δ σ τ) (.sub Δ (pull Θ i A σ) t τ)) (A :: Θ))
  | snocId {Γ A i} :
      Tree d (.ty Γ A i) → Tree d (.arrow (A :: Γ) (.snoc A .p .q) .id (A :: Γ))

  | subst {Γ Δ Δ' A A' i t u σ τ} :
      Tree d (.context Δ Δ') → Tree d (.term Δ A A' (.U i)) →
      Tree d (.term Δ t u A) → Tree d (.arrow Γ σ τ Δ) →
      Tree d (.term Γ (.sub Δ A t σ) (.sub Δ' A' u τ) (pull Δ i A σ))
  | substId {Γ A t} :
      Tree d (.has Γ t A) → Tree d (.term Γ (.sub Γ A t .id) t A)
  | substComp {Γ Δ Θ A i σ τ t} :
      Tree d (.ty Θ A i) → Tree d (.has Θ t A) → Tree d (.map Δ σ Θ) → Tree d (.map Γ τ Δ) →
      Tree d (.term Γ (.sub Δ (pull Θ i A σ) (.sub Θ A t σ) τ)
        (.sub Θ A t (.comp Δ σ τ)) (pull Θ i A (.comp Δ σ τ)))
  | univ {Γ} (i : Nat) : Tree d (.ok Γ) → i+1 ≤ d.cap → Tree d (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Tree d (.map Γ σ Δ) → i+1 ≤ d.cap →
      Tree d (.term Γ (.sub Δ (.U (i+1)) (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Tree d (.ty Δ A i) → Tree d (.ty (A :: Δ) B j) → Tree d (.map Γ σ Δ) →
      Tree d (.term Γ (pull Δ (max i j) (.pi A B) σ)
        (.pi (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))) (.U (max i j)))

  | lam {Γ A A' B B' i j t u} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term (A :: Γ) t u B) →
      Tree d (.term Γ (.lam A B t) (.lam A' B' u) (.pi A B))
  | app {Γ A A' B B' i j f g t u} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term Γ f g (.pi A B)) → Tree d (.term Γ t u A) →
      Tree d (.term Γ (.app A B f t) (.app A' B' g u) (inst Γ j A B t))
  | beta {Γ A B i j t u} :
      Tree d (.ty Γ A i) → Tree d (.ty (A :: Γ) B j) →
      Tree d (.has (A :: Γ) t B) → Tree d (.has Γ u A) →
      Tree d (.term Γ (.app A B (.lam A B t) u)
        (.sub (A :: Γ) B t (.atArg A u)) (inst Γ j A B u))
  | eta {Γ A B i j f} :
      Tree d (.ty Γ A i) → Tree d (.ty (A :: Γ) B j) → Tree d (.has Γ f (.pi A B)) →
      Tree d (.term Γ (.lam A B (applyLast Γ i j A B f)) f (.pi A B))
  | lamSub {Γ Δ A B i j t σ} :
      Tree d (.ty Δ A i) → Tree d (.ty (A :: Δ) B j) → Tree d (.has (A :: Δ) t B) →
      Tree d (.map Γ σ Δ) →
      Tree d (.term Γ (.sub Δ (.pi A B) (.lam A B t) σ)
        (.lam (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))
          (.sub (A :: Δ) B t (.lift Γ A σ))) (pull Δ (max i j) (.pi A B) σ))

  | constant {Γ} (s : IIR.Symbol) : Tree d (.ok Γ) → Tree d (.ty [] (d.display.type s) (d.display.level s)) → d.Permits (.inl s) →
      Tree d (.has Γ (.const s) (d.display.localType s))
  | constSub {Γ Δ σ} (s : IIR.Symbol) :
      Tree d (.ok Γ) → Tree d (.map Γ σ Δ) → Tree d (.ty [] (d.display.type s) (d.display.level s)) → d.Permits (.inl s) →
      Tree d (.term Γ (.sub Δ (d.display.localType s) (.const s) σ) (.const s) (d.display.localType s))
  | compute {i} (r : IIR.Rule) :
      Tree d (.ty [] (d.display.lawType r) i) →
      Tree d (.has [] (d.display.lhs r) (d.display.lawType r)) →
      Tree d (.has [] (d.display.rhs r) (d.display.lawType r)) → d.Permits (.inr r) →
      Tree d (.term [] (d.display.lhs r) (d.display.rhs r) (d.display.lawType r))

namespace Tree
variable {d : Window} {g : Cell}
def lower {g : Cell} : Tree d g → GeneralIIR.Tree d.display g
  | .empty => .empty
  | .extend p q => .extend (lower p) (lower q)
  | .contextSymm p => .contextSymm (lower p)
  | .contextTrans p q => .contextTrans (lower p) (lower q)
  | .arrowSymm p => .arrowSymm (lower p)
  | .arrowTrans p q => .arrowTrans (lower p) (lower q)
  | .symm p => .symm (lower p)
  | .trans p q => .trans (lower p) (lower q)
  | .changeEnds p q t => .changeEnds (lower p) (lower q) (lower t)
  | .changeBase p q => .changeBase (lower p) (lower q)
  | .convert p q => .convert (lower p) (lower q)
  | .terminal p => .terminal (lower p)
  | .unique p => .unique (lower p)
  | .identity p => .identity (lower p)
  | .comp p q t => .comp (lower p) (lower q) (lower t)
  | .leftId p => .leftId (lower p)
  | .rightId p => .rightId (lower p)
  | .assoc p q t => .assoc (lower p) (lower q) (lower t)
  | .weaken p => .weaken (lower p)
  | .last p => .last (lower p)
  | .snoc p q t => .snoc (lower p) (lower q) (lower t)
  | .first p q t => .first (lower p) (lower q) (lower t)
  | .second p q t => .second (lower p) (lower q) (lower t)
  | .snocComp p q t u => .snocComp (lower p) (lower q) (lower t) (lower u)
  | .snocId p => .snocId (lower p)
  | .subst p q t u => .subst (lower p) (lower q) (lower t) (lower u)
  | .substId p => .substId (lower p)
  | .substComp p q t u => .substComp (lower p) (lower q) (lower t) (lower u)
  | .univ a p _ => .univ a (lower p)
  | .univSub a p _ => .univSub a (lower p)
  | .pi p q => .pi (lower p) (lower q)
  | .piSub p q t => .piSub (lower p) (lower q) (lower t)
  | .lam p q t => .lam (lower p) (lower q) (lower t)
  | .app p q t u => .app (lower p) (lower q) (lower t) (lower u)
  | .beta p q t u => .beta (lower p) (lower q) (lower t) (lower u)
  | .eta p q t => .eta (lower p) (lower q) (lower t)
  | .lamSub p q t u => .lamSub (lower p) (lower q) (lower t) (lower u)
  | .constant a p q _ => .constant a (lower p) (lower q)
  | .constSub a p q t _ => .constSub a (lower p) (lower q) (lower t)
  | .compute a p q t _ => .compute a (lower p) (lower q) (lower t)

theorem costAppend (F : Nat → Prop) (x y : List Head) :
    Covers F (x ++ y) ↔ Covers F x ∧ Covers F y := by
  refine ⟨fun h => ⟨h.left,h.right⟩,?_⟩
  intro z a i
  exact (List.mem_append.mp i).elim (z.1 a) (z.2 a)
theorem costSingle (F : Nat → Prop) (x : Head) :
    Covers F [x] ↔ ∀ i ∈ dataLevels x, F i := by
  simp [Covers]
theorem costNone (F : Nat → Prop) : Covers F [] := by simp [Covers]

theorem paid (p : Tree d g) :
    basis d.cap p.lower ∧ Covers d.cost (heads p.lower) := by
  induction p <;> simp_all only [basis,heads,lower,costAppend,costNone,costSingle,
    true_and,and_true] <;> grind only [Window.Permits]

theorem valid (p : Tree d g) :
    height p.lower ≤ d.cap ∧ Covers d.cost (heads p.lower) :=
  ⟨(boundBasis _ _ p.paid.1).1,p.paid.2⟩

end Tree
end GeneralIIR.Tight

section
/-! Adapted from Ends, Sections and Binding. To avoid type formation
at cap+1, use the substitution rule from a canonical source type,
normalizing only one substitution of a typed family at a time. -/
namespace GeneralIIR.Tight.Tree

variable {d : Window} {Γ Δ : Context} {σ τ : Arr} {t u A : Term}

def left (p : Tree d (.term Γ t u A)) : Tree d (.has Γ t A) := p.trans p.symm
def right (p : Tree d (.term Γ t u A)) : Tree d (.has Γ u A) := p.symm.trans p
def firstMap (p : Tree d (.arrow Γ σ τ Δ)) : Tree d (.map Γ σ Δ) := p.arrowTrans p.arrowSymm
def secondMap (p : Tree d (.arrow Γ σ τ Δ)) : Tree d (.map Γ τ Δ) := p.arrowSymm.arrowTrans p
def firstCtx (p : Tree d (.context Γ Δ)) : Tree d (.ok Γ) := p.contextTrans p.contextSymm
def secondCtx (p : Tree d (.context Γ Δ)) : Tree d (.ok Δ) := p.contextSymm.contextTrans p

def Ends (d : Window) : Cell → Type
  | .context Γ Δ | .arrow Γ _ _ Δ => Tree d (.ok Γ) × Tree d (.ok Δ)
  | .term Γ _ _ _ => Tree d (.ok Γ)

def ends {g : Cell} : Tree d g → Ends d g
  | .empty => ⟨.empty,.empty⟩
  | .extend c a => ⟨.extend c.firstCtx a.left,.extend c.secondCtx (.changeBase c a.right)⟩
  | .contextSymm v => ⟨v.secondCtx,v.firstCtx⟩
  | .contextTrans p q => ⟨p.firstCtx,q.secondCtx⟩
  | .arrowSymm p | .symm p | .unique p | .leftId p | .rightId p | .substId p => let a := ends p; a
  | .arrowTrans p _ | .trans p _ | .convert p _ => let a := ends p; a
  | .changeEnds p q _ => ⟨p.secondCtx,q.secondCtx⟩
  | .changeBase p _ => p.secondCtx
  | .terminal c => ⟨c,.empty⟩
  | .identity c => ⟨c,c⟩
  | .comp _ p q | .assoc p _ q => ⟨(ends q).1,(ends p).2⟩
  | .weaken a => ⟨.extend (ends a) a,ends a⟩
  | .last a => .extend (ends a) a
  | .snoc a q _ => ⟨(ends q).1,.extend (ends a) a.left⟩
  | .first _ p _ | .second _ _ p => let a := ends p; a
  | .snocComp a _ _ q => ⟨(ends q).1,.extend (ends a) a⟩
  | .snocId a => ⟨.extend (ends a) a,.extend (ends a) a⟩
  | .subst _ _ _ p | .substComp _ _ _ p => (ends p).1
  | .univ _ c _ | .constant _ c _ _ => c
  | .univSub _ p _ | .constSub _ _ p _ _ => (ends p).1
  | .pi p _ | .lam p _ _ | .app p _ _ _ | .beta p _ _ _ | .eta p _ _ => let a := ends p; a
  | .piSub _ _ q | .lamSub _ _ _ q => (ends q).1
  | .compute _ _ _ _ _ => .empty

def base (t : Tree d (.term Γ t u A)) : Tree d (.ok Γ) := t.ends
def fromCtx (s : Tree d (.arrow Γ σ τ Δ)) : Tree d (.ok Γ) := s.ends.1
def toCtx (s : Tree d (.arrow Γ σ τ Δ)) : Tree d (.ok Δ) := s.ends.2

end GeneralIIR.Tight.Tree

namespace GeneralIIR.Tight.Tree

variable {d : Window} {Γ Δ Θ : Context} {σ τ : Arr} {i j : Nat} {t u A B : Term}

def actId (a : Tree d (.ty Γ A i)) :
    Tree d (.term Γ (pull Γ i A .id) A (.U i)) :=
  substId a

def argument (a : Tree d (.ty Γ A i)) (x : Tree d (.has Γ t A)) :
    Tree d (.map Γ (.atArg A t) (A :: Γ)) :=
  snoc a (identity a.base) (x.convert a.actId.symm)

def reflSubst (a : Tree d (.ty Δ A i)) (p : Tree d (.term Δ t u A))
    (s : Tree d (.map Γ σ Δ)) :
    Tree d (.term Γ (.sub Δ A t σ) (.sub Δ A u σ) (pull Δ i A σ)) :=
  subst s.toCtx a p s

end GeneralIIR.Tight.Tree

namespace GeneralIIR.Tight.Section

abbrev Check (d : Window) (c : Cell) := Nonempty (Tree d c)
abbrev Word := Context → Term
abbrev Obj (X : Type) := X → Word
abbrev Body (X : Type) := Obj (X × Word)

structure Base (d : Window) (X : Type) where
  pt : Context → X → Prop
  link : Context → X → Context → X → Arr → Prop
  valid : ∀ {Γ x}, pt Γ x → Check d (.ok Γ)
  more : ∀ {Γ x A i}, pt Γ x → Tree d (.ty Γ A i) → pt (A :: Γ) x
  refl : ∀ {Γ x}, pt Γ x → link Γ x Γ x .id
  proj : ∀ {Γ x A i}, pt Γ x → Tree d (.ty Γ A i) → link (A :: Γ) x Γ x .p
  pair : ∀ {Γ x Δ y σ A i t}, link Γ x Δ y σ → Tree d (.ty Δ A i) →
    Tree d (.has Γ t (pull Δ i A σ)) → link Γ x (A :: Δ) y (.snoc A σ t)
  typing : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → Check d (.map Γ σ Δ)
  fst : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → pt Γ x
  snd : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → pt Δ y
  change : ∀ {Γ x Δ y σ τ}, link Γ x Δ y σ → Tree d (.arrow Γ σ τ Δ) → link Γ x Δ y τ
  chain : ∀ {Γ x Δ y Θ z σ τ}, link Δ y Θ z σ → link Γ x Δ y τ →
    link Γ x Θ z (.comp Δ σ τ)

def point (d : Window) : Base d Unit where
  pt Γ _ := Check d (.ok Γ)
  link Γ _ Δ _ σ := Check d (.map Γ σ Δ)
  valid h := h
  more _ a := ⟨.extend a.base a⟩
  refl h := h.elim fun g => ⟨.identity g⟩
  proj _ a := ⟨.weaken a⟩
  pair h a s := h.elim fun p => ⟨.snoc a p s⟩
  typing h := h
  fst h := h.elim fun p => ⟨p.fromCtx⟩
  snd h := h.elim fun p => ⟨p.toCtx⟩
  change _ k := ⟨k.secondMap⟩
  chain h k := h.elim fun p => k.elim fun q => ⟨.comp p.fromCtx p q⟩

variable {d : Window} {X Y Z : Type} {Γ Δ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}

structure Arrow (E : Base d X) (F : Base d Y) (f : X → Y) : Prop where
  pt : ∀ {Γ x}, E.pt Γ x → F.pt Γ (f x)
  link : ∀ {Γ x Δ y σ}, E.link Γ x Δ y σ → F.link Γ (f x) Δ (f y) σ

theorem Arrow.refl (E : Base d X) : Arrow E E id := ⟨fun h => h,fun h => h⟩

theorem Arrow.comp {f : X → Y} {g : Y → Z} (s : Arrow F G g) (r : Arrow E F f) :
    Arrow E G (g ∘ f) := ⟨fun h => s.pt (r.pt h),fun h => s.link (r.link h)⟩

structure TermAt (E : Base d X) (t A : Obj X) : Prop where
  has : ∀ {Γ x}, E.pt Γ x → Check d (.has Γ (t x Γ) (A x Γ))
  sub : ∀ {Γ x Δ y σ}, E.link Γ x Δ y σ →
    Check d (.term Γ (.sub Δ (A y Δ) (t y Δ) σ) (t x Γ) (A x Γ))

abbrev U (i : Nat) : Word := fun _ => .U i
abbrev Form (E : Base d X) (A : Obj X) (i : Nat) := TermAt E A (fun _ => U i)
abbrev EqAt (E : Base d X) (t u A : Obj X) :=
  ∀ {Γ x}, E.pt Γ x → Check d (.term Γ (t x Γ) (u x Γ) (A x Γ))
abbrev Same (E : Base d X) (A B : Obj X) (i : Nat) := EqAt E A B (fun _ => U i)

theorem TermAt.pull {t A : Obj Y} {f : X → Y} (a : TermAt F t A) (r : Arrow E F f) :
    TermAt E (t ∘ f) (A ∘ f) := ⟨fun h => a.has (r.pt h),fun h => a.sub (r.link h)⟩

theorem universeAt (E : Base d X) (i : Nat) (b : i+1 ≤ d.cap) : Form E (fun _ => U i) (i+1) := by
  constructor
  · intro Γ x p
    obtain ⟨c⟩ := E.valid p
    exact ⟨.univ i c b⟩
  · intro Γ x Δ y σ r
    obtain ⟨s⟩ := E.typing r
    exact ⟨.univSub i s b⟩

theorem TermAt.convert {t A B : Obj X} (a : TermAt E t A) (b : Form E A i)
    (h : Same E A B i) : TermAt E t B := by
  constructor
  · intro Γ x p
    obtain ⟨c⟩ := a.has p
    obtain ⟨e⟩ := h p
    exact ⟨c.convert e⟩
  · intro Γ x Δ y σ r
    obtain ⟨s⟩ := E.typing r
    obtain ⟨v⟩ := a.has (E.snd r)
    obtain ⟨e⟩ := h (E.snd r)
    obtain ⟨m⟩ := h (E.fst r)
    obtain ⟨w⟩ := a.sub r
    obtain ⟨l⟩ := b.sub r
    let z := Tree.subst s.toCtx e v s
    exact ⟨((z.symm.convert l).trans w).convert m⟩

theorem EqAt.rev {t u A : Obj X} (h : EqAt E t u A) : EqAt E u t A := by
  intro Γ x p
  obtain ⟨a⟩ := h p
  exact ⟨a.symm⟩

theorem EqAt.chain {t u v A : Obj X} (h : EqAt E t u A) (k : EqAt E u v A) :
    EqAt E t v A := by
  intro Γ x p
  obtain ⟨a⟩ := h p
  obtain ⟨b⟩ := k p
  exact ⟨a.trans b⟩

end GeneralIIR.Tight.Section

namespace GeneralIIR.Tight.Section

variable {d : Window} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

inductive Later (d : Window) (Γ : Context) : Context → Prop where
  | here : Later d Γ Γ
  | more {Δ A i} : Later d Γ Δ → Tree d (.ty Δ A i) → Later d Γ (A :: Δ)

theorem Later.thenLater (v : Later d Δ Θ) (u : Later d Γ Δ) : Later d Γ Θ := by
  induction v with
  | here => exact u
  | more _ a h => exact h.more a

theorem Later.extend (v : Later d Γ Δ) (p : E.pt Γ x) : E.pt Δ x := by
  induction v with
  | here => exact p
  | more _ a h => exact E.more h a

theorem Later.length (v : Later d Γ Δ) : Γ.length ≤ Δ.length := by
  induction v with
  | here => exact Nat.le_refl _
  | more _ _ h => exact Nat.le.step h

structure Slot (E : Base d X) (a : Obj X) (Γ : Context) (p : X × Word) : Prop where
  pos : E.pt Γ p.1
  use : ∀ {Δ}, Later d Γ Δ → Check d (.has Δ (p.2 Δ) (a p.1 Δ))
  weaken : ∀ {Δ D j}, Later d Γ Δ → Tree d (.ty Δ D j) →
    Check d (.term (D :: Δ) (.sub Δ (a p.1 Δ) (p.2 Δ) .p) (p.2 (D :: Δ)) (a p.1 (D :: Δ)))

structure Along (E : Base d X) (a : Obj X) (Γ : Context) (p : X × Word)
    (Δ : Context) (q : X × Word) (σ : Arr) : Prop where
  left : Slot E a Γ p
  right : Slot E a Δ q
  base : E.link Γ p.1 Δ q.1 σ
  top : Check d (.term Γ (.sub Δ (a q.1 Δ) (q.2 Δ) σ) (p.2 Γ) (a p.1 Γ))

variable {p q r : X × Word}

theorem Slot.more (c : Slot E a Γ p) {D : Term} (b : Tree d (.ty Γ D j)) : Slot E a (D :: Γ) p :=
  ⟨E.more c.pos b,fun h => c.use (h.thenLater (.more .here b)),
    fun h => c.weaken (h.thenLater (.more .here b))⟩

theorem Along.change (h : Form E a i) (u : Along E a Γ p Δ q σ)
    (t : Tree d (.arrow Γ σ τ Δ)) : Along E a Γ p Δ q τ := by
  obtain ⟨y⟩ := u.right.use .here
  obtain ⟨A⟩ := h.has u.right.pos
  obtain ⟨k⟩ := h.sub u.base
  obtain ⟨z⟩ := u.top
  let v := (Tree.subst A.base A y t).convert k
  exact ⟨u.left,u.right,E.change u.base t,⟨v.symm.trans z⟩⟩

theorem Along.comp (h : Form E a i) (v : Along E a Δ q Θ r σ)
    (u : Along E a Γ p Δ q τ) : Along E a Γ p Θ r (.comp Δ σ τ) := by
  obtain ⟨s⟩ := E.typing v.base
  obtain ⟨w⟩ := E.typing u.base
  obtain ⟨A⟩ := h.has v.right.pos
  obtain ⟨z⟩ := v.right.use .here
  obtain ⟨l⟩ := h.sub (E.chain v.base u.base)
  obtain ⟨vh⟩ := h.sub v.base
  obtain ⟨uh⟩ := h.sub u.base
  obtain ⟨vt⟩ := v.top
  obtain ⟨ut⟩ := u.top
  let k := (Tree.substComp A z s w).convert l
  let middle := (Tree.subst s.fromCtx vh.symm vt.symm w).convert uh
  exact ⟨u.left,v.right,E.chain v.base u.base,⟨k.symm.trans (middle.symm.trans ut)⟩⟩

theorem Along.pair (h : Form E a i) (u : Along E a Γ p Δ q σ)
    {D t : Term} (b : Tree d (.ty Δ D j)) (k : Tree d (.has Γ t (pull Δ j D σ))) :
    Along E a Γ p (D :: Δ) q (.snoc D σ t) := by
  let l := E.pair u.base b k
  let proj := E.chain (E.proj u.right.pos b) l
  obtain ⟨s⟩ := E.typing u.base
  obtain ⟨r⟩ := E.typing l
  obtain ⟨A⟩ := h.has u.right.pos
  obtain ⟨z⟩ := u.right.use .here
  obtain ⟨ut⟩ := u.top
  obtain ⟨e⟩ := h.sub proj
  obtain ⟨wh⟩ := h.sub (E.proj u.right.pos b)
  obtain ⟨wt⟩ := u.right.weaken .here b
  let m := Tree.first b s k
  let base := (Tree.subst b.base A z m).convert e
  let g := (Tree.substComp A z (.weaken b) r).convert e
  obtain ⟨y⟩ := h.sub l
  let w := (Tree.subst wh.base wh.symm wt.symm r).convert y
  exact ⟨u.left,u.right.more b,l,⟨w.trans (g.trans (base.trans ut))⟩⟩

def Form.bind (h : Form E a i) : Base d (X × Word) where
  pt := Slot E a
  link := Along E a
  valid p := E.valid p.pos
  more p b := p.more b
  refl p := ⟨p,p,E.refl p.pos,(p.use .here).elim fun t => ⟨.substId t⟩⟩
  proj p b := ⟨p.more b,p,E.proj p.pos b,p.weaken .here b⟩
  pair r b k := Along.pair h r b k
  typing u := E.typing u.base
  fst u := u.left
  snd u := u.right
  change := Along.change h
  chain := Along.comp h

theorem Form.drop (h : Form E a i) : Arrow h.bind E Prod.fst :=
  ⟨fun p => p.pos,fun v => v.base⟩

theorem Form.var (h : Form E a i) : TermAt h.bind Prod.snd (a ∘ Prod.fst) :=
  ⟨fun p => p.use .here,fun v => v.top⟩

theorem TermAt.slot (s : TermAt E f a) (p : E.pt Γ x) : Slot E a Γ (x,f x) :=
  ⟨p,fun l => s.has (l.extend p),fun l b => s.sub (E.proj (l.extend p) b)⟩

theorem TermAt.insert (s : TermAt E f a) (h : Form E a i) :
    Arrow E h.bind (fun x => (x,f x)) :=
  ⟨s.slot,fun l => ⟨s.slot (E.fst l),s.slot (E.snd l),l,s.sub l⟩⟩

end GeneralIIR.Tight.Section

namespace GeneralIIR.Tight.Section

variable {d : Window} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

def bound (A : Word) (n : Nat) : Word
  | [] => .q
  | _ :: Δ => if Δ.length ≤ n then .q else .sub Δ (A Δ) (bound A n Δ) .p

theorem newest (A : Word) (Γ : Context) (D : Term) :
    bound A Γ.length (D :: Γ) = .q :=
  by rw [bound,ite_eq_left (Nat.le_refl _)]

theorem behind {A : Word} {C D : Term} (v : Later d (C :: Γ) Δ) :
    bound A Γ.length (D :: Δ) = .sub Δ (A Δ) (bound A Γ.length Δ) .p := by
  have b := v.length
  simp only [List.length_cons] at b
  rw [bound,ite_eq_right (Nat.not_le_of_lt b)]

theorem Form.young (h : Form E a i) (p : E.pt Γ x) (v : Later d (a x Γ :: Γ) Δ) :
    Check d (.has Δ (bound (a x) Γ.length Δ) (a x Δ)) := by
  obtain ⟨l⟩ := h.has p
  induction v with
  | here =>
    rw [newest]
    obtain ⟨k⟩ := h.sub (E.proj p l)
    exact ⟨(Tree.last l).convert k⟩
  | more r b t =>
    rw [behind r]
    obtain ⟨g⟩ := t
    let q := r.extend (E.more p l)
    obtain ⟨m⟩ := h.has q
    obtain ⟨k⟩ := h.sub (E.proj q b)
    exact ⟨(Tree.reflSubst m g (.weaken b)).convert k⟩

theorem Form.fresh (h : Form E a i) (p : E.pt Γ x) :
    h.bind.pt (a x Γ :: Γ) (x,bound (a x) Γ.length) := by
  obtain ⟨l⟩ := h.has p
  refine ⟨E.more p l,fun v => h.young p v,?_⟩
  intro Δ D j v b
  change Check d (.term _ _ (bound (a x) Γ.length (D :: Δ)) _)
  rw [behind v]
  obtain ⟨g⟩ := h.young p v
  let q := v.extend (E.more p l)
  obtain ⟨m⟩ := h.has q
  obtain ⟨k⟩ := h.sub (E.proj q b)
  exact ⟨(Tree.reflSubst m g (.weaken b)).convert k⟩

theorem Form.visit (h : Form E a i) (p : E.pt Γ x) (s : TermAt E f a) :
    h.bind.link Γ (x,f x) (a x Γ :: Γ) (x,bound (a x) Γ.length)
      (.atArg (a x Γ) (f x Γ)) := by
  obtain ⟨l⟩ := h.has p
  obtain ⟨t⟩ := s.has p
  let k := t.convert l.actId.symm
  refine ⟨s.slot p,h.fresh p,E.pair (E.refl p) l k,?_⟩
  change Check d (.term _ (.sub _ _ (bound (a x) Γ.length (a x Γ :: Γ)) _) _ _)
  rw [newest]
  obtain ⟨e⟩ := h.sub (E.proj p l)
  let r := Tree.argument l t
  obtain ⟨k₀⟩ := h.sub (E.pair (E.refl p) l k)
  let top := (Tree.last l).convert e
  let fix := (Tree.subst e.base e.symm top r).convert k₀
  exact ⟨fix.trans ((Tree.second l (.identity l.base) k).convert l.actId)⟩

theorem Form.lift (h : Form E a i) (v : E.link Γ x Δ y σ) :
    h.bind.link (a x Γ :: Γ) (x,bound (a x) Γ.length)
      (a y Δ :: Δ) (y,bound (a y) Δ.length) (.lift Γ (a y Δ) σ) := by
  obtain ⟨l⟩ := h.has (E.fst v)
  obtain ⟨r⟩ := h.has (E.snd v)
  let e := E.proj (E.fst v) l
  let c := E.chain v e
  obtain ⟨g⟩ := h.sub e
  obtain ⟨m⟩ := h.sub c
  let k := ((Tree.last l).convert g).convert m.symm
  refine ⟨h.fresh (E.fst v), h.fresh (E.snd v),E.pair c r k,?_⟩
  change Check d (.term _ (.sub _ _ (bound (a y) Δ.length (a y Δ :: Δ)) _)
    (bound (a x) Γ.length (a x Γ :: Γ)) _)
  rw [newest,newest]
  obtain ⟨h'⟩ := h.sub (E.proj (E.snd v) r)
  obtain ⟨q⟩ := E.typing c
  let s := Tree.snoc r q k
  obtain ⟨k₀⟩ := h.sub (E.pair c r k)
  let top := (Tree.last r).convert h'
  let fix := (Tree.subst h'.base h'.symm top s).convert k₀
  exact ⟨fix.trans ((Tree.second r q k).convert m)⟩

end GeneralIIR.Tight.Section

end

/-! The bounded application law uses eta at the source context and
both typed restrictions of the abstraction. Substitutions on the body
compose before their types are normalized. -/
namespace GeneralIIR.Tight.Section

variable {d : Window} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

def openBody (a : Obj X) (b : Body X) (x : X) (Γ : Context) : Term :=
  b (x,bound (a x) Γ.length) (a x Γ :: Γ)

def prod (a : Obj X) (b : Body X) : Obj X :=
  fun x Γ => .pi (a x Γ) (openBody a b x Γ)

def abs (a : Obj X) (b v : Body X) : Obj X :=
  fun x Γ => .lam (a x Γ) (openBody a b x Γ) (openBody a v x Γ)

def act (a : Obj X) (b : Body X) (f t : Obj X) : Obj X :=
  fun x Γ => .app (a x Γ) (openBody a b x Γ) (f x Γ) (t x Γ)

def fill (b : Body X) (t : Obj X) : Obj X := fun x => b (x,t x)

variable (h : Form E a i) (k : Form h.bind B j)
include h k

theorem makePi : Form E (prod a B) (max i j) := by
  constructor
  · intro Γ x p
    obtain ⟨l⟩ := h.has p
    obtain ⟨m⟩ := k.has (h.fresh p)
    exact ⟨.pi l m⟩
  · intro Γ x Δ y σ r
    obtain ⟨l⟩ := h.has (E.snd r)
    obtain ⟨m⟩ := k.has (h.fresh (E.snd r))
    obtain ⟨s⟩ := E.typing r
    obtain ⟨e⟩ := h.sub r
    obtain ⟨v⟩ := k.sub (h.lift r)
    let p := Tree.changeBase (.extend s.fromCtx e.symm) v
    exact ⟨(Tree.piSub l m s).trans (.pi e p)⟩

theorem lambda (w : TermAt h.bind C B) : TermAt E (abs a B C) (prod a B) := by
  constructor
  · intro Γ x p
    obtain ⟨l⟩ := h.has p
    obtain ⟨m⟩ := k.has (h.fresh p)
    obtain ⟨t⟩ := w.has (h.fresh p)
    exact ⟨.lam l m t⟩
  · intro Γ x Δ y σ r
    obtain ⟨l⟩ := h.has (E.snd r)
    obtain ⟨m⟩ := k.has (h.fresh (E.snd r))
    obtain ⟨t⟩ := w.has (h.fresh (E.snd r))
    obtain ⟨s⟩ := E.typing r
    obtain ⟨e⟩ := h.sub r
    obtain ⟨v⟩ := k.sub (h.lift r)
    obtain ⟨p⟩ := w.sub (h.lift r)
    let c := Tree.extend s.fromCtx e.symm
    let f := (Tree.lamSub l m t s).convert (.piSub l m s)
    let g := Tree.changeBase c v
    let l' := Tree.lam e g (.changeBase c (p.convert v.symm))
    exact ⟨(f.trans l').convert (.pi e g)⟩

theorem beta (p : TermAt h.bind C B) (w : TermAt E t a) :
    EqAt E (act a B (abs a B C) t) (fill C t) (fill B t) := by
  intro Γ x r
  obtain ⟨l⟩ := h.has r
  obtain ⟨m⟩ := k.has (h.fresh r)
  obtain ⟨v⟩ := p.has (h.fresh r)
  obtain ⟨s⟩ := w.has r
  obtain ⟨e⟩ := k.sub (h.visit r w)
  obtain ⟨z⟩ := p.sub (h.visit r w)
  exact ⟨((Tree.beta l m v s).convert e).trans z⟩

theorem applyEq (p : EqAt E f g (prod a B)) (w : TermAt E t a) (r : EqAt E t u a) :
    EqAt E (act a B f t) (act a B g u) (fill B t) := by
  intro Γ x q
  obtain ⟨l⟩ := h.has q
  obtain ⟨m⟩ := k.has (h.fresh q)
  obtain ⟨v⟩ := p q
  obtain ⟨s⟩ := r q
  obtain ⟨e⟩ := k.sub (h.visit q w)
  exact ⟨(Tree.app l m v s).convert e⟩

omit k in
theorem specialize (s : TermAt h.bind C B) (t : TermAt E f a) :
    TermAt E (fill C f) (fill B f) :=
  s.pull (t.insert h)

end GeneralIIR.Tight.Section

namespace GeneralIIR.Tight.Section

variable {d : Window} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

theorem TermAt.same (p : TermAt E f a) : EqAt E f f a := fun h => p.has h

theorem EqAt.convert (p : EqAt E f g a) (e : Same E a b i) : EqAt E f g b := by
  intro Γ x h
  obtain ⟨a⟩ := p h
  obtain ⟨b⟩ := e h
  exact ⟨a.convert b⟩

theorem EqAt.other (h : Form E a i) (u : TermAt E f a) (p : EqAt E f g a) :
    TermAt E g a := by
  constructor
  · intro Γ x e
    obtain ⟨w⟩ := p e
    exact ⟨w.right⟩
  · intro Γ x Δ y σ r
    obtain ⟨t⟩ := p (E.snd r)
    obtain ⟨v⟩ := p (E.fst r)
    obtain ⟨l⟩ := h.has (E.snd r)
    obtain ⟨e⟩ := h.sub r
    obtain ⟨s⟩ := E.typing r
    obtain ⟨k⟩ := u.sub r
    exact ⟨((Tree.reflSubst l t.symm s).convert e).trans (k.trans v)⟩

theorem Form.atSlot {v : Word} (h : Form E a i) (p : E.pt Γ x) (s : Slot E a Γ (x,v)) :
    h.bind.link Γ (x,v) (a x Γ :: Γ) (x,bound (a x) Γ.length)
      (.atArg (a x Γ) (v Γ)) := by
  obtain ⟨l⟩ := h.has p
  obtain ⟨t⟩ := s.use (Δ := Γ) .here
  let k := t.convert l.actId.symm
  refine ⟨s,h.fresh p,E.pair (E.refl p) l k,?_⟩
  change Check d (.term _ (.sub _ _ (bound (a x) Γ.length (a x Γ :: Γ)) _) _ _)
  rw [newest]
  obtain ⟨e⟩ := h.sub (E.proj p l)
  let r := Tree.argument l t
  obtain ⟨k₀⟩ := h.sub (E.pair (E.refl p) l k)
  let top := (Tree.last l).convert e
  let fix := (Tree.subst e.base e.symm top r).convert k₀
  exact ⟨fix.trans ((Tree.second l (.identity l.base) k).convert l.actId)⟩

theorem Form.diag (h : Form E a i) (s : TermAt E t a) (r : E.link Γ x Δ y σ) :
    Check d (.arrow Γ
      (.comp Δ (.atArg (a y Δ) (t y Δ)) σ)
      (.comp (a x Γ :: Γ) (.lift Γ (a y Δ) σ) (.atArg (a x Γ) (t x Γ))) (a y Δ :: Δ)) := by
  let p := E.fst r
  let q := E.snd r
  obtain ⟨l⟩ := h.has p
  obtain ⟨b⟩ := h.has q
  obtain ⟨z⟩ := E.typing r
  obtain ⟨t₀⟩ := s.has p
  obtain ⟨t₁⟩ := s.has q
  let id₁ := t₁.convert b.actId.symm
  let left := Tree.snocComp b (.identity b.base) id₁ z
  obtain ⟨w⟩ := s.sub r
  obtain ⟨a₀⟩ := h.sub r
  obtain ⟨a₁⟩ := h.sub (E.chain (E.refl q) r)
  let mid := (Tree.subst b.base b.actId.symm t₁ z).convert a₀
  let path₁ := left.arrowTrans (Tree.snoc b (.leftId z) ((mid.symm.trans w).convert a₁.symm))
  let proj := E.proj p l
  let c := E.chain r proj
  let id₀ := t₀.convert l.actId.symm
  let ins := E.pair (E.refl p) l id₀
  obtain ⟨a₂⟩ := h.sub proj
  obtain ⟨a₃⟩ := h.sub c
  obtain ⟨a₄⟩ := h.sub ins
  obtain ⟨a₅⟩ := h.sub (E.chain c ins)
  let i₀ := Tree.argument l t₀
  let last := (Tree.last l).convert a₂
  let right := Tree.snocComp b (.comp l.base z (.weaken l)) (last.convert a₃.symm) i₀
  let q₀ := (Tree.subst a₂.base a₂.symm last i₀).convert a₄
  let q₁ := (Tree.subst a₂.base a₃.symm last i₀).convert a₄
  let q₂ := (Tree.second l (.identity l.base) id₀).convert l.actId
  let t₂ := (q₁.symm.trans (q₀.trans q₂)).convert a₅.symm
  let fn := Tree.first l (.identity l.base) id₀
  let line := (Tree.assoc z (.weaken l) i₀).arrowTrans
    ((Tree.comp l.base z fn).arrowTrans (.rightId z))
  let path₂ := right.arrowTrans (Tree.snoc b line t₂)
  exact ⟨path₁.arrowTrans path₂.arrowSymm⟩

theorem atFresh (h : Form E a i) (k : Form h.bind B j) (u : TermAt E f (prod a B))
    (p : E.pt Γ x) :
    Check d (.has (a x Γ :: Γ) (applyLast Γ i j (a x Γ) (openBody a B x Γ) (f x Γ))
      (openBody a B x Γ)) := by
  obtain ⟨l⟩ := h.has p
  let r := E.proj p l
  obtain ⟨e⟩ := h.sub r
  obtain ⟨w⟩ := k.sub (h.lift r)
  obtain ⟨v⟩ := u.sub r
  let s := h.fresh p
  obtain ⟨b⟩ := k.sub (h.atSlot (E.more p l) s)
  rw [newest] at b
  let j' := Tree.app e.symm w.symm v.left ((Tree.last l).convert e)
  exact ⟨j'.right.convert b⟩

theorem applyTerm (h : Form E a i) (k : Form h.bind B j)
    (u : TermAt E f (prod a B)) (t : TermAt E g a) :
    TermAt E (act a B f g) (fill B g) := by
  constructor
  · exact fun p => applyEq h k u.same t t.same p
  intro Γ x Δ y σ r
  let p := E.snd r
  let q := E.fst r
  obtain ⟨ay⟩ := h.has p
  obtain ⟨by'⟩ := k.has (h.fresh p)
  obtain ⟨ax⟩ := h.has q
  obtain ⟨bx⟩ := k.has (h.fresh q)
  obtain ⟨s⟩ := E.typing r
  obtain ⟨fy⟩ := u.has p
  obtain ⟨ty⟩ := t.has p
  obtain ⟨tx⟩ := t.has q
  obtain ⟨w⟩ := atFresh h k u p
  obtain ⟨i₁⟩ := k.sub (h.visit p t)
  obtain ⟨i₀⟩ := k.sub (h.visit q t)
  obtain ⟨adapt⟩ := k.sub ((t.insert h).link r)
  let vy := h.visit p t
  let vx := h.visit q t
  let up := h.lift r
  obtain ⟨new⟩ := h.bind.typing up
  obtain ⟨sx⟩ := h.bind.typing vx
  obtain ⟨sy⟩ := h.bind.typing vy
  obtain ⟨k₁⟩ := k.sub (h.bind.chain vy ((t.insert h).link r))
  obtain ⟨k₀⟩ := k.sub (h.bind.chain up vx)
  obtain ⟨diag⟩ := h.diag t r
  let expand := (Tree.app ay by' (Tree.eta ay by' fy).symm ty).trans (.beta ay by' w ty)
  let start := (Tree.subst ay.base i₁.symm (expand.convert i₁) s).convert adapt
  let lhs := start.trans ((Tree.substComp by' w sy s).convert k₁)
  let mid := (Tree.subst w.base by' w diag).convert k₁
  obtain ⟨eA⟩ := h.sub r
  obtain ⟨eB⟩ := k.sub up
  obtain ⟨π⟩ := (makePi h k).sub r
  obtain ⟨f'⟩ := u.sub r
  let body := (Tree.reflSubst by' w new).convert eB
  let lo := (Tree.lamSub ay by' w s).convert π
  let eta := (Tree.reflSubst (.pi ay by') (.eta ay by' fy) s).convert π
  let closed := (Tree.lam eA.symm eB.symm body).trans (lo.symm.trans (eta.trans f'))
  let localEq := (Tree.app ax bx closed.symm tx).trans (.beta ax bx body tx)
  let correct := (Tree.subst body.base eB.symm body sx).convert i₀
  let rhs := ((localEq.convert i₀).trans correct).trans
    ((Tree.substComp by' w new sx).convert k₀)
  exact ⟨(lhs.trans mid).trans rhs.symm⟩

end GeneralIIR.Tight.Section
