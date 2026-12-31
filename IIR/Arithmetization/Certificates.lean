module

public import IIR.Verification.Strictness

@[expose] public section

set_option autoImplicit false

/-! Encode a tree externally in preorder using unary numerals. Each node prefixes both
its vector of numbers and its vector of subtrees with their lengths. Cancellation with
an arbitrary suffix makes the boundary between successive subtrees unique. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

inductive Wire : Type where
  | node (tag : Nat) (params : List Nat) (fields : List Wire)

namespace Wire
def digits : Wire → List Nat
  | .node k q f => k :: q.length :: (q ++ f.length :: f.flatMap digits)

def unary : Nat → List Bool
  | 0 => [false]
  | k+1 => true :: unary k

def bits (w : Wire) := w.digits.flatMap unary

end Wire

end SetLogic.Origin

/-! Tags 0 through 7 follow the declaration order of F. Each formula node starts its
numeric fields with the context length. Variable fields use zero-based positions in
that context. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

def form : {n : Nat} → F n → Wire
  | n,.mem x y => .node 0 [n,x.val,y.val] []
  | n,.nmem x y => .node 1 [n,x.val,y.val] []
  | n,.ad x => .node 2 [n,x.val] []
  | n,.nad x => .node 3 [n,x.val] []
  | n,.and A B => .node 4 [n] [form A,form B]
  | n,.or A B => .node 5 [n] [form A,form B]
  | n,.all A => .node 6 [n] [form A]
  | n,.ex A => .node 7 [n] [form A]

private theorem subst₂ {α β γ : Type} {a x : α} {b y : β} (f : α → β → γ)
    (c : a = x) (d : b = y) : f a b = f x y := by
  cases c
  cases d
  rfl

def conclusion (Γ : Seq n) := Wire.node 0 [n] (Γ.map form)

end SetLogic.Origin

/-! Certificates of purity and boundedness follow the six constructors of each
judgement. A bounded quantifier certificate records the variable supplying its bound. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

inductive Plain : {n : Nat} → F n → Type where
  | pos {n : Nat} {x y : Fin n} : Plain (.mem x y)
  | negative {n : Nat} {x y : Fin n} : Plain (.nmem x y)
  | both {n : Nat} {A B : F n} : Plain A → Plain B → Plain (.and A B)
  | join {n : Nat} {A B : F n} : Plain A → Plain B → Plain (.or A B)
  | each {n : Nat} {A : F (n+1)} : Plain A → Plain (.all A)
  | some {n : Nat} {A : F (n+1)} : Plain A → Plain (.ex A)

namespace Plain

def wire : {n : Nat} → {A : F n} → Plain A → Wire
  | n,_,@Plain.pos _ i j => .node 0 [n,i.val,j.val] []
  | n,_,@Plain.negative _ i j => .node 1 [n,i.val,j.val] []
  | n,_,.both a b => .node 2 [n] [wire a,wire b]
  | n,_,.join a b => .node 3 [n] [wire a,wire b]
  | n,_,@Plain.each _ _ a => .node 4 [n] [wire a]
  | n,_,@Plain.some _ _ a => .node 5 [n] [wire a]

theorem sound {A : F n} (a : Plain A) : Pure A := by
  induction a with
  | pos => exact .pos
  | negative => exact .negative
  | both _ _ f g => exact .both f g
  | join _ _ f g => exact .join f g
  | each _ f => exact .each f
  | some _ f => exact .some f

theorem lift {A : F n} (a : Pure A) : Nonempty (Plain A) := by
  induction a with
  | pos => exact ⟨.pos⟩
  | negative => exact ⟨.negative⟩
  | both _ _ f g => exact ⟨.both (Classical.choice f) (Classical.choice g)⟩
  | join _ _ f g => exact ⟨.join (Classical.choice f) (Classical.choice g)⟩
  | each _ f => exact ⟨.each (Classical.choice f)⟩
  | some _ f => exact ⟨.some (Classical.choice f)⟩

end Plain

inductive Small : {n : Nat} → F n → Type where
  | pos {n : Nat} {x y : Fin n} : Small (.mem x y)
  | negated {n : Nat} {x y : Fin n} : Small (.nmem x y)
  | both {n : Nat} {A B : F n} : Small A → Small B → Small (.and A B)
  | either {n : Nat} {A B : F n} : Small A → Small B → Small (.or A B)
  | every {n : Nat} {k : Fin n} {A : F (n+1)} : Small A → Small (ball k A)
  | some {n : Nat} {k : Fin n} {A : F (n+1)} : Small A → Small (bex k A)

namespace Small

def wire : {n : Nat} → {A : F n} → Small A → Wire
  | n,_,@Small.pos _ i j => .node 0 [n,i.val,j.val] []
  | n,_,@Small.negated _ i j => .node 1 [n,i.val,j.val] []
  | n,_,.both a b => .node 2 [n] [wire a,wire b]
  | n,_,.either a b => .node 3 [n] [wire a,wire b]
  | n,_,@Small.every _ k _ a => .node 4 [n,k.val] [wire a]
  | n,_,@Small.some _ k _ a => .node 5 [n,k.val] [wire a]

theorem sound {A : F n} (a : Small A) : Matrix A := by
  induction a with
  | pos => exact .pos
  | negated => exact .negated
  | both _ _ f g => exact .both f g
  | either _ _ f g => exact .either f g
  | every _ f => exact .every f
  | some _ f => exact .some f

theorem lift {A : F n} (a : Matrix A) : Nonempty (Small A) := by
  induction a with
  | pos => exact ⟨.pos⟩
  | negated => exact ⟨.negated⟩
  | both _ _ f g => exact ⟨.both (Classical.choice f) (Classical.choice g)⟩
  | either _ _ f g => exact ⟨.either (Classical.choice f) (Classical.choice g)⟩
  | every _ f => exact ⟨.every (Classical.choice f)⟩
  | some _ f => exact ⟨.some (Classical.choice f)⟩

end Small

end SetLogic.Origin

/-! There are seven kinds of KP axiom leaves. Ind, Sep and Col retain the parameter
count, the formula and its purity or boundedness certificate. AX wraps the leaf in a
base node with tag 0. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

inductive Leaf : F 0 → Type where
  | extAx : Leaf ext
  | ind {n : Nat} (A : F (n+1)) : Plain A → Leaf (close (found A))
  | pairAx : Leaf pair
  | union : Leaf unionAx
  | inf : Leaf infAx
  | sep {n : Nat} (A : F (n+1)) : Small A → Leaf (close (separate A))
  | col {n : Nat} (A : F (n+2)) : Small A → Leaf (close (collect A))

namespace Leaf
variable {C D : F 0}

def wire : {C : F 0} → Leaf C → Wire
  | _,.extAx => .node 0 [] []
  | _,@Leaf.ind n A a => .node 1 [n] [form A,a.wire]
  | _,.pairAx => .node 2 [] []
  | _,.union => .node 3 [] []
  | _,.inf => .node 4 [] []
  | _,@Leaf.sep n A a => .node 5 [n] [form A,a.wire]
  | _,@Leaf.col n A a => .node 6 [n] [form A,a.wire]

theorem sound (w : Leaf C) : KP C := by
  cases w with
  | extAx => exact .extAx
  | ind A u => exact .ind A u.sound
  | pairAx => exact .pairAx
  | union => exact .union
  | inf => exact .inf
  | sep A u => exact .sep A u.sound
  | col A u => exact .col A u.sound

theorem lift (h : KP C) : Nonempty (Leaf C) := by
  cases h with
  | extAx => exact ⟨.extAx⟩
  | ind A u => exact ⟨.ind A (Classical.choice (Plain.lift u))⟩
  | pairAx => exact ⟨.pairAx⟩
  | union => exact ⟨.union⟩
  | inf => exact ⟨.inf⟩
  | sep A u => exact ⟨.sep A (Classical.choice (Small.lift u))⟩
  | col A u => exact ⟨.col A (Classical.choice (Small.lift u))⟩

end Leaf

end SetLogic.Origin

/-! SUB records a target position for each source formula in order. The tags for here
and there are 0 and 1, as are those for the empty selection and extension. Repeated
occurrences remain distinct. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

inductive Slot (A : F n) : Seq n → Type where
  | here {Γ} : Slot A (A :: Γ)
  | there {B Γ} : Slot A Γ → Slot A (B :: Γ)

namespace Slot
variable {A : F n} {Γ : Seq n}

def wire : {Γ : Seq n} → Slot A Γ → Wire
  | _,.here => .node 0 [] []
  | _,.there h => .node 1 [] [wire h]

theorem sound (s : Slot A Γ) : A ∈ Γ := by
  induction s with
  | here => exact .head _
  | there _ ih => exact .tail _ ih

theorem lift (h : A ∈ Γ) : Nonempty (Slot A Γ) := by
  induction h with
  | head => exact ⟨.here⟩
  | tail _ _ ih => exact ⟨.there (Classical.choice ih)⟩

end Slot

inductive Inclusion (Δ : Seq n) : Seq n → Type where
  | nil : Inclusion Δ []
  | cons {A Γ} : Slot A Δ → Inclusion Δ Γ → Inclusion Δ (A :: Γ)

namespace Inclusion
variable {Γ Δ : Seq n}

def wire : {Γ : Seq n} → Inclusion Δ Γ → Wire
  | _,.nil => .node 0 [] []
  | _,.cons a b => .node 1 [] [a.wire,wire b]

theorem sound (s : Inclusion Δ Γ) : Γ ⊆ Δ := by
  induction s with
  | nil => exact List.nil_subset _
  | cons a _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact a.sound
    · exact ih m

theorem lift (h : Γ ⊆ Δ) : Nonempty (Inclusion Δ Γ) := by
  induction Γ with
  | nil => exact ⟨.nil⟩
  | cons a Γ ih =>
    exact ⟨.cons (Classical.choice (Slot.lift (h (.head _))))
      (Classical.choice (ih fun _ t => h (.tail _ t)))⟩

end Inclusion

end SetLogic.Origin

/-! It suffices to derive the sentence giving the local rule using only the KP axioms
listed in L. The size of L alone gives no such guarantee. -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

def leaves (L : Fragment) : AxSet := fun C => C ∈ L.map Subtype.val

theorem enlarge {L R : Fragment} {Γ : Seq n}
    (s : L ⊆ R) (p : Deriv (leaves L) Γ) : Deriv (leaves R) Γ := by
  induction p with
  | init A => exact .init A
  | ax c =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp c
    exact .ax (List.mem_map.mpr ⟨x,s hx,rfl⟩)
  | sub a _ l => exact .sub a l
  | cut A _ _ l r => exact .cut A l r
  | and _ _ l r => exact .and l r
  | or _ l => exact .or l
  | all _ l => exact .all l
  | ex A i _ l => exact .ex A i l
  | fresh _ l => exact .fresh l

def Delivers (B : F 0) : Prop :=
  ∀ {D : Type} (M : Model D), Extensional M → TrueIn M B → LocalRules M

theorem paid_by_leaves {L : Fragment} {B : F 0} (p : Provable (leaves L) B)
    (ok : Delivers B) : Supplies L := by
  intro D M _ em e t
  obtain ⟨z,hz⟩ := t.inhabited
  letI : Nonempty {x // M.mem x e} := ⟨⟨z,hz⟩⟩
  apply ok _ (ext_domain em t.trans)
  apply sound _ p
  intro C c
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp c
  exact (true_domain M e x.val).mpr (t.2.2 x hx)

theorem leaf_system {L : Fragment} {B : F 0} (p : Provable (leaves L) B) (ok : Delivers B)
    {C : F 0} :
    Provable (S₀ (Version.single.system L)) C ↔ Provable (S₀ basis) C :=
  same_theorems .single (paid_by_leaves p ok)

end SetLogic.Seven
