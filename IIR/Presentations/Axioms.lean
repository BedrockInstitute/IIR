module

public import IIR.ShortForm.Counterexample

@[expose] public section

set_option autoImplicit false

/-! Interpretations of the annotated operation keys. All three carriers may change. No derivability relation occurs here. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

/-- A carrier of labels. The adjective 'typed' below concerns the
partial equivalences on these carriers, not arbitrary elements. -/
structure Keys where
  C : Type
  S : Type
  T : Type
  nil : C
  ext : C → T → C
  base : S
  ident : S
  drop : S
  comp : C → S → S → S
  append : T → S → T → S
  uni : Nat → T
  last : T
  symbol : IIR.Symbol → T
  pi : T → T → T
  lam : T → T → T → T
  use : T → T → T → T → T
  act : C → T → T → S → T
  expose : C → Nat → Nat → T → T → T → T

namespace Keys
variable (K : Keys)

mutual
  def con : Context → K.C
    | [] => K.nil
    | a :: g => K.ext (con g) (tm a)
  def hom : Arr → K.S
    | .nil => K.base
    | .id => K.ident
    | .p => K.drop
    | .comp g s t => K.comp (con g) (hom s) (hom t)
    | .snoc a s t => K.append (tm a) (hom s) (tm t)
  def tm : Term → K.T
    | .U i => K.uni i
    | .q => K.last
    | .const s => K.symbol s
    | .pi a b => K.pi (tm a) (tm b)
    | .lam a b t => K.lam (tm a) (tm b) (tm t)
    | .app a b t u => K.use (tm a) (tm b) (tm t) (tm u)
    | .sub g a x f => K.act (con g) (tm a) (tm x) (hom f)
end

abbrev image (Δ : K.C) (i : Nat) (A : K.T) (σ : K.S) :=
  K.act Δ (K.uni i) A σ
abbrev lift (Γ : K.C) (A : K.T) (σ : K.S) :=
  K.append A (K.comp Γ σ K.drop) K.last
abbrev sec (A x : K.T) := K.append A K.ident x
abbrev atOne (Γ : K.C) (j : Nat) (A B x : K.T) :=
  K.image (K.ext Γ A) j B (K.sec A x)
abbrev spell (Γ : K.C) (i j : Nat) (A B f : K.T) :=
  K.use (K.image Γ i A K.drop) (K.image (K.ext Γ A) j B (K.lift (K.ext Γ A) A K.drop))
    (K.act Γ (K.pi A B) f K.drop) K.last

theorem atCall (g : Context) (i j : Nat) (a b f : Term) :
    K.tm (applyLast g i j a b f) = K.spell (K.con g) i j (K.tm a) (K.tm b) (K.tm f) :=
  rfl

theorem atLift (g : Context) (a : Term) (f : Arr) :
    K.hom (.lift g a f) = K.lift (K.con g) (K.tm a) (K.hom f) := rfl

end Keys
end Presentation

end GeneralIIR.CwF

/-! Partial equivalences and the laws of a typed presentation on arbitrary carriers. The premises on terms refer to the left base and the left type. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

structure Judgements (K : Keys) where
  ctx : K.C → K.C → Prop
  arr : K.C → K.S → K.S → K.C → Prop
  val : K.C → K.T → K.T → K.T → Prop

variable {K : Keys}

namespace Judgements
variable (R : Judgements K)
abbrev valid (g : K.C) := R.ctx g g
abbrev map (g : K.C) (f : K.S) (h : K.C) := R.arr g f f h
abbrev has (g : K.C) (x A : K.T) := R.val g x x A
abbrev ty (g : K.C) (A : K.T) (i : Nat) := R.has g A (K.uni i)
def judges : Cell → Prop
  | .context g h => R.ctx (K.con g) (K.con h)
  | .arrow g f s h => R.arr (K.con g) (K.hom f) (K.hom s) (K.con h)
  | .term g x y A => R.val (K.con g) (K.tm x) (K.tm y) (K.tm A)
end Judgements

/-- The object sorts are reflexive parts of PERs. For arbitrary keys,
regularity includes decomposition of a valid annotated telescope. -/
structure Basic (R : Judgements K) : Prop where
  empty : R.valid K.nil
  extend {g h A B i} : R.ctx g h → R.val g A B (K.uni i) → R.ctx (K.ext g A) (K.ext h B)
  crev {g h} : R.ctx g h → R.ctx h g
  cseq {g h e} : R.ctx g h → R.ctx h e → R.ctx g e
  arev {g f s h} : R.arr g f s h → R.arr g s f h
  aseq {g f s t h} : R.arr g f s h → R.arr g s t h → R.arr g f t h
  rev {g t u A} : R.val g t u A → R.val g u t A
  seq {g t u v A} : R.val g t u A → R.val g u v A → R.val g t v A
  ends {g g' h h' s t} :
    R.ctx g g' → R.ctx h h' → R.arr g s t h → R.arr g' s t h'
  anchor {g h t u A} : R.ctx g h → R.val g t u A → R.val h t u A
  cast {g t u A B i} : R.val g t u A → R.val g A B (K.uni i) → R.val g t u B
  source {g f h} : R.map g f h → R.valid g
  target {g f h} : R.map g f h → R.valid h
  formed {g x A} : R.has g x A → R.valid g ∧ ∃ i, R.ty g A i
  split {g A} : R.valid (K.ext g A) → ∃ i, R.ty g A i

structure Category (R : Judgements K) : Prop extends Basic R where
  terminal {Γ} : R.valid Γ → R.map Γ K.base K.nil
  unique {Γ f} : R.map Γ f K.nil → R.arr Γ f K.base K.nil
  id {Γ} : R.valid Γ → R.map Γ K.ident Γ
  comp {Γ Δ Δ' Θ f f' s s'} :
    R.ctx Δ Δ' → R.arr Δ f f' Θ → R.arr Γ s s' Δ →
      R.arr Γ (K.comp Δ f s) (K.comp Δ' f' s') Θ
  leftId {Γ Δ f} : R.map Γ f Δ → R.arr Γ (K.comp Δ K.ident f) f Δ
  rightId {Γ Δ f} : R.map Γ f Δ → R.arr Γ (K.comp Γ f K.ident) f Δ
  assoc {Γ Δ Θ Ξ f s t} :
    R.map Θ f Ξ → R.map Δ s Θ → R.map Γ t Δ →
      R.arr Γ (K.comp Δ (K.comp Θ f s) t) (K.comp Θ f (K.comp Δ s t)) Ξ
  substitute {Γ Δ Δ' A A' i t u s s'} :
    R.ctx Δ Δ' → R.val Δ A A' (K.uni i) → R.val Δ t u A → R.arr Γ s s' Δ →
      R.val Γ (K.act Δ A t s) (K.act Δ' A' u s') (K.image Δ i A s)
  actId {Γ A t} : R.has Γ t A → R.val Γ (K.act Γ A t K.ident) t A
  actComp {Γ Δ Θ A i s t x} :
    R.ty Θ A i → R.has Θ x A → R.map Δ s Θ → R.map Γ t Δ →
      R.val Γ (K.act Δ (K.image Θ i A s) (K.act Θ A x s) t)
        (K.act Θ A x (K.comp Δ s t)) (K.image Θ i A (K.comp Δ s t))
  uni {Γ} (i : Nat) : R.valid Γ → R.ty Γ (K.uni i) (i+1)
  fixedU {Γ Δ f} (i : Nat) : R.map Γ f Δ →
    R.val Γ (K.image Δ (i+1) (K.uni i) f) (K.uni i) (K.uni (i+1))

structure Comprehension (R : Judgements K) : Prop extends Category R where
  projection {Γ A i} : R.ty Γ A i → R.map (K.ext Γ A) K.drop Γ
  variableAt {Γ A i} : R.ty Γ A i → R.has (K.ext Γ A) K.last (K.image Γ i A K.drop)
  append {Γ Δ A A' i s s' t t'} :
    R.val Δ A A' (K.uni i) → R.arr Γ s s' Δ → R.val Γ t t' (K.image Δ i A s) →
      R.arr Γ (K.append A s t) (K.append A' s' t') (K.ext Δ A)
  fst {Γ Δ A i s t} :
    R.ty Δ A i → R.map Γ s Δ → R.has Γ t (K.image Δ i A s) →
      R.arr Γ (K.comp (K.ext Δ A) K.drop (K.append A s t)) s Δ
  snd {Γ Δ A i s t} :
    R.ty Δ A i → R.map Γ s Δ → R.has Γ t (K.image Δ i A s) →
      R.val Γ (K.act (K.ext Δ A) (K.image Δ i A K.drop) K.last (K.append A s t)) t (K.image Δ i A s)
  appendComp {Γ Δ Θ A i s t x} :
    R.ty Θ A i → R.map Δ s Θ → R.has Δ x (K.image Θ i A s) → R.map Γ t Δ →
      R.arr Γ (K.comp Δ (K.append A s x) t)
        (K.append A (K.comp Δ s t) (K.act Δ (K.image Θ i A s) x t)) (K.ext Θ A)
  appendId {Γ A i} :
    R.ty Γ A i → R.arr (K.ext Γ A) (K.append A K.drop K.last) K.ident (K.ext Γ A)
end Presentation

end GeneralIIR.CwF

/-! Only the unary inverse of abstraction is primitive among the application laws. Binary use is admitted as the specified abbreviation. The product laws do not assume binary beta or eta. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

variable {K : Keys} {R : Judgements K}

structure Functions (R : Judgements K) : Prop extends Comprehension R where
  pi {Γ A A' B B' i j} :
    R.val Γ A A' (K.uni i) → R.val (K.ext Γ A) B B' (K.uni j) →
      R.val Γ (K.pi A B) (K.pi A' B') (K.uni (max i j))
  piSub {Γ Δ A B i j s} :
    R.ty Δ A i → R.ty (K.ext Δ A) B j → R.map Γ s Δ →
      R.val Γ (K.image Δ (max i j) (K.pi A B) s)
        (K.pi (K.image Δ i A s) (K.image (K.ext Δ A) j B (K.lift Γ A s))) (K.uni (max i j))
  lam {Γ A A' B B' i j t t'} :
    R.val Γ A A' (K.uni i) → R.val (K.ext Γ A) B B' (K.uni j) →
    R.val (K.ext Γ A) t t' B →
      R.val Γ (K.lam A B t) (K.lam A' B' t') (K.pi A B)
  openCong {Γ A A' B B' i j f f'} :
    R.val Γ A A' (K.uni i) → R.val (K.ext Γ A) B B' (K.uni j) → R.val Γ f f' (K.pi A B) →
      R.val (K.ext Γ A) (K.expose Γ i j A B f) (K.expose Γ i j A' B' f') B
  openLam {Γ A B i j t} :
    R.ty Γ A i → R.ty (K.ext Γ A) B j → R.has (K.ext Γ A) t B →
      R.val (K.ext Γ A) (K.expose Γ i j A B (K.lam A B t)) t B
  lamOpen {Γ A B i j f} :
    R.ty Γ A i → R.ty (K.ext Γ A) B j → R.has Γ f (K.pi A B) →
      R.val Γ (K.lam A B (K.expose Γ i j A B f)) f (K.pi A B)
  lamSub {Γ Δ A B i j t s} :
    R.ty Δ A i → R.ty (K.ext Δ A) B j → R.has (K.ext Δ A) t B → R.map Γ s Δ →
      R.val Γ (K.act Δ (K.pi A B) (K.lam A B t) s)
        (K.lam (K.image Δ i A s) (K.image (K.ext Δ A) j B (K.lift Γ A s))
          (K.act (K.ext Δ A) B t (K.lift Γ A s))) (K.image Δ (max i j) (K.pi A B) s)
  use {Γ A B i j f x} :
    R.ty Γ A i → R.ty (K.ext Γ A) B j → R.has Γ f (K.pi A B) → R.has Γ x A →
      R.val Γ (K.use A B f x)
        (K.act (K.ext Γ A) B (K.expose Γ i j A B f) (K.sec A x)) (K.atOne Γ j A B x)

structure Laws (D : Inventory) (R : Judgements K) : Prop extends Functions R where
  sym {Γ} (s : IIR.Symbol) :
    R.valid Γ → R.has Γ (K.symbol s) (K.tm (D.localType s))
  stable {Γ Δ f} (s : IIR.Symbol) :
    R.valid Γ → R.map Γ f Δ →
      R.val Γ (K.act Δ (K.tm (D.localType s)) (K.symbol s) f) (K.symbol s) (K.tm (D.localType s))
  row (r : IIR.Rule) :
    let e := D.eqn r
    R.val (K.con e.ctx) (K.tm e.left) (K.tm e.right) (K.tm e.result)

namespace Category
variable (H : Category R)
include H

theorem fstMap {Γ Δ : K.C} {f g : K.S} (e : R.arr Γ f g Δ) : R.map Γ f Δ :=
  H.aseq e (H.arev e)

theorem fstVal {Γ : K.C} {x y a : K.T} (e : R.val Γ x y a) : R.has Γ x a :=
  H.seq e (H.rev e)

theorem atType {Γ Δ : K.C} {A B : K.T} {f g : K.S} {i : Nat}
    (a : R.val Δ A B (K.uni i)) (s : R.arr Γ f g Δ) :
    R.val Γ (K.image Δ i A f) (K.image Δ i B g) (K.uni i) :=
  H.cast (H.substitute (H.target (H.fstMap s)) (H.uni i (H.target (H.fstMap s))) a s)
    (H.fixedU i (H.fstMap s))

theorem combine {Γ Δ Θ : K.C} {A : K.T} {s t : K.S} {i : Nat}
    (a : R.ty Θ A i) (u : R.map Δ s Θ) (v : R.map Γ t Δ) :
    R.val Γ (K.image Δ i (K.image Θ i A s) t) (K.image Θ i A (K.comp Δ s t)) (K.uni i) := by
  have c := H.source u
  have e := H.substitute c (H.rev (H.fixedU i u)) (H.atType a u) v
  exact H.seq (H.cast e (H.fixedU i v))
    (H.cast (H.actComp (H.uni i (H.target u)) a u v) (H.fixedU i (H.comp c u v)))

end Category
end Presentation

end GeneralIIR.CwF

/-! Lifting through a binder in an arbitrary presentation and the cancellation of its generic section. Both changes of family are proved judgementally. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

namespace Functions
variable {K : Keys} {R : Judgements K} (H : Functions R)
    {Γ Δ : K.C} {A A' B B' f f' t x : K.T} {s : K.S} {i j : Nat}
include H

theorem liftMap (a : R.ty Δ A i) (σ : R.map Γ s Δ) :
    R.map (K.ext Γ (K.image Δ i A s)) (K.lift Γ A s) (K.ext Δ A) := by
  have c := H.atType a σ
  have p := H.projection c
  exact H.append a (H.comp (H.source σ) σ p) (H.cast (H.variableAt c) (H.combine a σ p))

theorem secMap (a : R.ty Γ A i) (x₀ : R.has Γ x A) :
    R.map Γ (K.sec A x) (K.ext Γ A) :=
  H.append a (H.id (H.formed x₀).1) (H.cast x₀ (H.rev (H.actId a)))

theorem cancel (a : R.ty Γ A i) :
    let Δ := K.ext Γ A
    let T := K.image Γ i A K.drop
    R.arr Δ (K.comp (K.ext Δ T) (K.lift Δ A K.drop) (K.sec T K.last)) K.ident Δ := by
  have p := H.projection a
  have c := H.source p
  have v := H.atType a p
  have u := H.projection v
  have h := H.comp c p u
  have t₀ := H.cast (H.variableAt a) (H.rev (H.actId v))
  have k := H.secMap v (H.variableAt a)
  have first := H.fst v (H.id c) t₀
  have second := H.cast (H.snd v (H.id c) t₀) (H.actId v)
  have e := H.aseq (H.assoc p u k) (H.aseq (H.comp c p first) (H.rightId p))
  have q₀ := H.cast (H.variableAt v) (H.combine a p u)
  have shifted := H.substitute (H.source u) (H.rev (H.combine a p u)) q₀ k
  have moved := H.cast shifted (H.seq (H.combine a h k) (H.atType a e))
  have q := H.cast (H.seq moved second) (H.rev (H.atType a e))
  exact H.aseq (H.aseq (H.appendComp a h q₀ k) (H.append a e q)) (H.appendId a)

theorem castLast (a : R.ty Γ A i) (b : R.ty (K.ext Γ A) B j) :
    let Δ := K.ext Γ A
    R.val Δ (K.atOne Δ j (K.image Γ i A K.drop)
      (K.image Δ j B (K.lift Δ A K.drop)) K.last) B (K.uni j) := by
  have p := H.projection a
  have z := H.liftMap a p
  have k := H.secMap (H.atType a p) (H.variableAt a)
  exact H.seq (H.combine b z k) (H.seq (H.atType b (H.cancel a)) (H.actId b))

end Functions
end Presentation

end GeneralIIR.CwF
