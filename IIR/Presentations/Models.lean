module

public import IIR.Presentations.Axioms

@[expose] public section

set_option autoImplicit false

/-! Derivation of the substitution equation for unary application and identification of its binary spelling, uniformly for all algebras. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

namespace Functions
variable {K : Keys} {R : Judgements K} (H : Functions R)
    {Γ Δ : K.C} {A A' B B' f f' t x : K.T} {s : K.S} {i j : Nat}
include H

theorem natural (a : R.ty Δ A i) (b : R.ty (K.ext Δ A) B j)
    (u : R.has Δ f (K.pi A B)) (σ : R.map Γ s Δ) :
    R.val (K.ext Γ (K.image Δ i A s))
      (K.expose Γ i j (K.image Δ i A s) (K.image (K.ext Δ A) j B (K.lift Γ A s))
        (K.act Δ (K.pi A B) f s))
      (K.act (K.ext Δ A) B (K.expose Δ i j A B f) (K.lift Γ A s))
      (K.image (K.ext Δ A) j B (K.lift Γ A s)) := by
  have a₀ := H.atType a σ
  have σ₁ := H.liftMap a σ
  have b₀ := H.atType b σ₁
  have w := H.openCong a b u
  have t₀ := H.substitute (H.target σ₁) b w σ₁
  have e := H.substitute (H.target σ) (H.pi a b) (H.rev (H.lamOpen a b u)) σ
  have m := H.cast (H.seq e (H.lamSub a b w σ)) (H.piSub a b σ)
  exact H.seq (H.openCong a₀ b₀ m) (H.openLam a₀ b₀ t₀)

theorem spell (a : R.ty Γ A i) (b : R.ty (K.ext Γ A) B j)
    (u : R.has Γ f (K.pi A B)) :
    R.val (K.ext Γ A) (K.spell Γ i j A B f) (K.expose Γ i j A B f) B := by
  have p := H.projection a
  have s₁ := H.liftMap a p
  have a₁ := H.atType a p
  have b₁ := H.atType b s₁
  have f₁ := H.cast (H.substitute (H.target p) (H.pi a b) u p) (H.piSub a b p)
  have k := H.secMap a₁ (H.variableAt a)
  have app := H.use a₁ b₁ f₁ (H.variableAt a)
  have step := H.substitute (H.target k) b₁ (H.natural a b u p) k
  have e := H.cast (H.seq app step) (H.castLast a b)
  have z := H.seq (H.atType b (H.cancel a)) (H.actId b)
  have h := H.openCong a b u
  have v := H.cast (H.actComp b h s₁ k) z
  have r := H.cast (H.substitute (H.target s₁) b h (H.cancel a)) z
  exact H.seq e (H.seq v (H.seq r (H.actId h)))

theorem spelledCong (a : R.val Γ A A' (K.uni i))
    (b : R.val (K.ext Γ A) B B' (K.uni j)) (u : R.val Γ f f' (K.pi A B)) :
    R.val (K.ext Γ A) (K.spell Γ i j A B f) (K.spell Γ i j A' B' f') B := by
  have c := H.extend (H.formed (H.fstVal a)).1 a
  have g := H.spell (H.fstVal (H.rev a)) (H.anchor c (H.fstVal (H.rev b)))
    (H.cast (H.fstVal (H.rev u)) (H.pi a b))
  have v := H.cast (H.anchor (H.crev c) g) (H.rev b)
  exact H.seq (H.spell (H.fstVal a) (H.fstVal b) (H.fstVal u))
    (H.seq (H.openCong a b u) (H.rev v))

end Functions
end Presentation

end GeneralIIR.CwF

/-! Derived equations for spelled calls on the nose. Neither a universe grade nor a codomain is silently changed. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

namespace Functions
variable {K : Keys} {R : Judgements K} (H : Functions R)
    {Γ Δ : K.C} {A A' B B' f f' t x : K.T} {s : K.S} {i j : Nat}
include H

theorem spelledBeta (a : R.ty Γ A i) (b : R.ty (K.ext Γ A) B j)
    (u : R.has (K.ext Γ A) t B) :
    R.val (K.ext Γ A) (K.spell Γ i j A B (K.lam A B t)) t B :=
  H.seq (H.spell a b (H.lam a b u)) (H.openLam a b u)

theorem spelledEta (a : R.ty Γ A i) (b : R.ty (K.ext Γ A) B j)
    (u : R.has Γ f (K.pi A B)) :
    R.val Γ (K.lam A B (K.spell Γ i j A B f)) f (K.pi A B) :=
  H.seq (H.lam a b (H.spell a b u)) (H.lamOpen a b u)

theorem spelledUse (a : R.ty Γ A i) (b : R.ty (K.ext Γ A) B j)
    (u : R.has Γ f (K.pi A B)) (v : R.has Γ x A) :
    R.val Γ (K.use A B f x) (K.act (K.ext Γ A) B (K.spell Γ i j A B f) (K.sec A x))
      (K.atOne Γ j A B x) := by
  have k := H.secMap a v
  exact H.seq (H.use a b u v)
    (H.substitute (H.target k) b (H.rev (H.spell a b u)) k)

theorem closing {y : K.T} (u : R.val (K.ext Γ A) t y B) :
    R.val Γ (K.lam A B t) (K.lam A B y) (K.pi A B) := by
  obtain ⟨c,j₀,b⟩ := H.formed (H.fstVal u)
  obtain ⟨i₀,a⟩ := H.split c
  exact H.lam a b u

end Functions
end Presentation

end GeneralIIR.CwF

/-! Soundness for all presentations on arbitrary carriers. Each chosen label is reinterpreted, including hidden types and intermediate contexts. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

variable {K : Keys} {R : Judgements K} {D : Inventory}

theorem sound (H : Laws D R) {c : Cell} (p : Surface D c) : R.judges c := by
  induction p with
  | empty => exact H.empty
  | extend _ _ a b => exact H.extend a b
  | contextSymm _ a => exact H.crev a
  | contextTrans _ _ a b => exact H.cseq a b
  | arrowSymm _ a => exact H.arev a
  | arrowTrans _ _ a b => exact H.aseq a b
  | symm _ a => exact H.rev a
  | trans _ _ a b => exact H.seq a b
  | changeEnds _ _ _ a b f => exact H.ends a b f
  | changeBase _ _ a t => exact H.anchor a t
  | convert _ _ t a => exact H.cast t a
  | terminal _ c => exact H.terminal c
  | unique _ f => exact H.unique f
  | identity _ c => exact H.id c
  | comp _ _ _ c f g => exact H.comp c f g
  | leftId _ f => exact H.leftId f
  | rightId _ f => exact H.rightId f
  | assoc _ _ _ f g h => exact H.assoc f g h
  | weaken _ a => exact H.projection a
  | last _ a => exact H.variableAt a
  | snoc _ _ _ a f t => exact H.append a f t
  | first _ _ _ a f t => exact H.fst a f t
  | second _ _ _ a f t => exact H.snd a f t
  | snocComp _ _ _ _ a f t g => exact H.appendComp a f t g
  | snocId _ a => exact H.appendId a
  | subst _ _ _ _ c a t f => exact H.substitute c a t f
  | substId _ t => exact H.actId t
  | substComp _ _ _ _ a t f g => exact H.actComp a t f g
  | univ i _ c => exact H.uni i c
  | univSub i _ f => exact H.fixedU i f
  | pi _ _ a b => exact H.pi a b
  | piSub _ _ _ a b f => exact H.piSub a b f
  | lam _ _ _ a b t => exact H.lam a b t
  | openPi _ _ _ a b f => exact H.spelledCong a b f
  | openLam _ _ _ a b t => exact H.spelledBeta a b t
  | abbrevCall _ _ _ _ _ a b f t _ => exact H.spelledUse a b f t
  | eta _ _ _ a b f => exact H.spelledEta a b f
  | lamSub _ _ _ _ a b t f => exact H.lamSub a b t f
  | abstractLast _ t => exact H.closing t
  | constant s _ c => exact H.sym s c
  | constSub s _ _ c f => exact H.stable s c f
  | equation r => exact H.row r

def valid (D : Inventory) (c : Cell) : Prop :=
  ∀ (K : Keys) (R : Judgements K), Laws D R → R.judges c

theorem semantic {c : Cell} (p : Nonempty (Surface D c)) : valid D c := by
  obtain ⟨u⟩ := p
  exact fun _ _ h => sound h u

end Presentation

end GeneralIIR.CwF
