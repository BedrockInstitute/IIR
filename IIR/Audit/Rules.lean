module

public import IIR.Calculus.Arithmetic

@[expose] public section

set_option autoImplicit false

/-!
# A presentation with checked constants and equations

The last three rules require prior derivations for their boundaries.
Application to the last variable, its beta law and substitution into binary
application are derived below. No rule here uses IIR.Deriv.
-/
namespace IIR.Audited
open Goal Expr

inductive Checked : Goal → Prop where
  | empty : Checked (.ctx [] [])
  | extend {Γ Δ A B i} :
      Checked (.ctx Γ Δ) → Checked (.tm Γ A B (.U i)) → Checked (.ctx (A :: Γ) (B :: Δ))
  | symCtx {Γ Δ} : Checked (.ctx Γ Δ) → Checked (.ctx Δ Γ)
  | transCtx {Γ Δ Θ} : Checked (.ctx Γ Δ) → Checked (.ctx Δ Θ) → Checked (.ctx Γ Θ)
  | symSub {Γ σ τ Δ} : Checked (.sub Γ σ τ Δ) → Checked (.sub Γ τ σ Δ)
  | transSub {Γ σ τ υ Δ} :
      Checked (.sub Γ σ τ Δ) → Checked (.sub Γ τ υ Δ) → Checked (.sub Γ σ υ Δ)
  | sym {Γ t u A} : Checked (.tm Γ t u A) → Checked (.tm Γ u t A)
  | trans {Γ t u v A} :
      Checked (.tm Γ t u A) → Checked (.tm Γ u v A) → Checked (.tm Γ t v A)
  | convSub {Γ Γ' σ τ Δ Δ'} :
      Checked (.ctx Γ Γ') → Checked (.ctx Δ Δ') →
      Checked (.sub Γ σ τ Δ) → Checked (.sub Γ' σ τ Δ')
  | convCtx {Γ Δ t u A} : Checked (.ctx Γ Δ) → Checked (.tm Γ t u A) → Checked (.tm Δ t u A)
  | conv {Γ t u A B i} :
      Checked (.tm Γ t u A) → Checked (.tm Γ A B (.U i)) → Checked (.tm Γ t u B)
  | terminal {Γ} : Checked (.ctx Γ Γ) → Checked (.mor Γ .nil [])
  | unique {Γ σ} : Checked (.mor Γ σ []) → Checked (.sub Γ σ .nil [])
  | identity {Γ} : Checked (.ctx Γ Γ) → Checked (.mor Γ .id Γ)
  | comp {Γ Δ Θ σ τ ρ θ} :
      Checked (.sub Δ σ τ Θ) → Checked (.sub Γ ρ θ Δ) →
      Checked (.sub Γ (.comp σ ρ) (.comp τ θ) Θ)
  | leftId {Γ σ Δ} : Checked (.mor Γ σ Δ) → Checked (.sub Γ (.comp .id σ) σ Δ)
  | rightId {Γ σ Δ} : Checked (.mor Γ σ Δ) → Checked (.sub Γ (.comp σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Checked (.mor Θ σ Ξ) → Checked (.mor Δ τ Θ) → Checked (.mor Γ ρ Δ) →
      Checked (.sub Γ (.comp (.comp σ τ) ρ) (.comp σ (.comp τ ρ)) Ξ)
  | wk {Γ A i} :
      Checked (.ty Γ A i) → Checked (.mor (A :: Γ) .p Γ)
  | last {Γ A i} :
      Checked (.ty Γ A i) → Checked (.has (A :: Γ) .q A.wk)
  | snoc {Γ Δ A i σ τ t u} :
      Checked (.ty Δ A i) → Checked (.sub Γ σ τ Δ) → Checked (.tm Γ t u (A.sub σ)) →
      Checked (.sub Γ (.snoc σ t) (.snoc τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Checked (.ty Δ A i) → Checked (.mor Γ σ Δ) → Checked (.has Γ t (A.sub σ)) →
      Checked (.sub Γ (.comp .p (.snoc σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Checked (.ty Δ A i) → Checked (.mor Γ σ Δ) → Checked (.has Γ t (A.sub σ)) →
      Checked (.tm Γ (.sub .q (.snoc σ t)) t (A.sub σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Checked (.ty Θ A i) → Checked (.mor Δ σ Θ) → Checked (.has Δ t (A.sub σ)) →
      Checked (.mor Γ τ Δ) →
      Checked (.sub Γ (.comp (.snoc σ t) τ) (.snoc (.comp σ τ) (t.sub τ)) (A :: Θ))
  | snocId {Γ A i} :
      Checked (.ty Γ A i) → Checked (.sub (A :: Γ) (.snoc .p .q) .id (A :: Γ))
  | subst {Γ Δ t u A σ τ} :
      Checked (.tm Δ t u A) → Checked (.sub Γ σ τ Δ) →
      Checked (.tm Γ (t.sub σ) (u.sub τ) (A.sub σ))
  | substId {Γ t A} :
      Checked (.has Γ t A) → Checked (.tm Γ (t.sub .id) t A)
  | substComp {Γ Δ Θ σ τ t A} :
      Checked (.has Θ t A) → Checked (.mor Δ σ Θ) → Checked (.mor Γ τ Δ) →
      Checked (.tm Γ ((t.sub σ).sub τ) (t.sub (.comp σ τ)) (A.sub (.comp σ τ)))
  | univ {Γ} (i : Nat) : Checked (.ctx Γ Γ) → Checked (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Checked (.mor Γ σ Δ) → Checked (.tm Γ (.sub (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Checked (.tm Γ A A' (.U i)) → Checked (.tm (A :: Γ) B B' (.U j)) →
      Checked (.tm Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Checked (.ty Δ A i) → Checked (.ty (A :: Δ) B j) → Checked (.mor Γ σ Δ) →
      Checked (.tm Γ (.sub (.pi A B) σ) (.pi (A.sub σ) (B.sub σ.lift)) (.U (max i j)))
  | lam {Γ A B i j t u} :
      Checked (.ty Γ A i) → Checked (.ty (A :: Γ) B j) → Checked (.tm (A :: Γ) t u B) →
      Checked (.tm Γ (.lam t) (.lam u) (.pi A B))
  | app {Γ A B f g t u} :
      Checked (.tm Γ f g (.pi A B)) → Checked (.tm Γ t u A) →
      Checked (.tm Γ (.app f t) (.app g u) (B.instantiate t))
  | beta {Γ A B i j t u} :
      Checked (.ty Γ A i) → Checked (.ty (A :: Γ) B j) → Checked (.has (A :: Γ) t B) →
      Checked (.has Γ u A) → Checked (.tm Γ (.app (.lam t) u) (t.instantiate u) (B.instantiate u))
  | eta {Γ A B f} : Checked (.has Γ f (.pi A B)) →
      Checked (.tm Γ (.lam f.applyLast) f (.pi A B))
  | lamSub {Γ Δ A B i j t σ} :
      Checked (.ty Δ A i) → Checked (.ty (A :: Δ) B j) → Checked (.has (A :: Δ) t B) →
      Checked (.mor Γ σ Δ) →
      Checked (.tm Γ (.sub (.lam t) σ) (.lam (t.sub σ.lift)) (.sub (.pi A B) σ))
  | declared {Γ i} (s : Symbol) :
      Checked (.ctx Γ Γ) → Checked (.ty Γ s.type i) → Checked (.has Γ (.const s) s.type)
  | constSub {Γ Δ σ i} (s : Symbol) :
      Checked (.mor Γ σ Δ) → Checked (.ty Δ s.type i) →
      Checked (.tm Γ (s.type.sub σ) s.type (.U i)) →
      Checked (.tm Γ (.sub (.const s) σ) (.const s) s.type)
  | computation {i} (r : Rule) :
      Checked (.ctx [] []) → Checked (.ty [] (Write.run r.law.ty) i) →
      Checked (.has [] (Write.run r.law.lhs) (Write.run r.law.ty)) →
      Checked (.has [] (Write.run r.law.rhs) (Write.run r.law.ty)) →
      Checked (r.law.goal [])

namespace Checked
variable {Γ Δ : Ctx} {A B f g t u : Expr} {σ τ : Sub} {i j : Nat}

theorem left (h : Checked (.tm Γ t u A)) : Checked (.has Γ t A) := h.trans h.sym
theorem right (h : Checked (.tm Γ t u A)) : Checked (.has Γ u A) := h.sym.trans h
theorem source (h : Checked (.sub Γ σ τ Δ)) : Checked (.mor Γ σ Δ) := h.transSub h.symSub
theorem target (h : Checked (.sub Γ σ τ Δ)) : Checked (.mor Γ τ Δ) := h.symSub.transSub h

theorem tySub (h : Checked (.tm Δ A B (.U i))) (v : Checked (.sub Γ σ τ Δ)) :
    Checked (.tm Γ (A.sub σ) (B.sub τ) (.U i)) :=
  (h.subst v).conv (univSub i v.source)

end Checked

namespace Regular
open IIR

variable {Γ Δ : Ctx} {A B t u f g : Expr} {σ : Sub} {i j : Nat}

abbrev context (Γ : Ctx) := Checked (.ctx Γ Γ)
abbrev level (Γ : Ctx) (A : Expr) := ∃ i, Checked (.ty Γ A i)

def product (Γ : Ctx) : Expr → Prop
  | .pi A B => level Γ A ∧ level (A :: Γ) B
  | _ => True

theorem convert (r : Checked (.ctx Γ Δ)) (h : product Γ t) : product Δ t := by
  cases t <;> try exact True.intro
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := h
  exact ⟨⟨i,.convCtx r a⟩,⟨j,.convCtx (.extend r a) b⟩⟩

theorem lift (a : Checked (.ty Δ A i)) (s : Checked (.mor Γ σ Δ)) :
    Checked (.mor (A.sub σ :: Γ) σ.lift (A :: Δ)) := by
  have h := a.tySub s
  have w := Checked.wk h
  have u := Checked.comp s w
  have d := (Checked.substComp a s w).conv (Checked.univSub i u)
  exact Checked.snoc a u ((Checked.last h).conv d)

theorem argument (c : context Γ) (a : Checked (.ty Γ A i)) (v : Checked (.has Γ t A)) :
    Checked (.mor Γ (.atArg t) (A :: Γ)) :=
  Checked.snoc a (.identity c) (v.conv (Checked.substId a).sym)

abbrev split : Goal → Prop
  | .tm Γ t u _ => context Γ → product Γ t ∧ product Γ u
  | _ => True

theorem laws (r : Rule) : split (r.law.goal Γ) := by
  cases r with
  | proj₁ | proj₂ | surjective | singleton | boolean | transport =>
    exact fun _ => ⟨True.intro,True.intro⟩
  | stop r _ | arg r _ | recField r _ | out r | elim r _ =>
    cases r with
    | mk m i j => cases m <;> exact fun _ => ⟨True.intro,True.intro⟩

theorem invert {G : Goal} (d : Checked G) : split G := by
  induction d with
  | sym _ t => exact fun h => (t h).symm
  | trans _ _ p q => exact fun h => ⟨(p h).1,(q h).2⟩
  | convCtx r _ _ p =>
    have h := p (.transCtx r (.symCtx r))
    exact fun _ => ⟨convert r h.1,convert r h.2⟩
  | conv _ _ p _ => exact p
  | second _ _ _ _ _ p | substId _ p | eta _ p =>
    exact fun c => ⟨True.intro,(p c).2⟩
  | pi a b _ _ =>
    intro c
    exact ⟨⟨⟨_,a.left⟩,⟨_,b.left⟩⟩,
      ⟨⟨_,a.right⟩,⟨_,.convCtx (.extend c a) b.right⟩⟩⟩
  | piSub a b s _ _ _ =>
    exact fun _ => ⟨True.intro,⟨⟨_,a.tySub s⟩,⟨_,b.tySub (lift a s)⟩⟩⟩
  | computation r _ _ _ _ _ _ _ _ => exact laws r
  | _ => first | exact True.intro | exact fun _ => ⟨True.intro,True.intro⟩

abbrev regular : Goal → Prop
  | .ctx Γ Δ | .sub Γ _ _ Δ => context Γ ∧ context Δ
  | .tm Γ _ _ A => context Γ ∧ level Γ A

theorem parts (h : context Γ ∧ level Γ (.pi A B)) :
    level Γ A ∧ level (A :: Γ) B := by
  obtain ⟨c,_,s⟩ := h
  exact (invert s c).1

theorem inst (h : context Γ ∧ level Γ (.pi A B)) (r : Checked (.has Γ t A)) :
    level Γ (B.instantiate t) := by
  obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := parts h
  exact ⟨_,b.tySub (argument h.1 a r)⟩

theorem pull (v : level Δ A) (s : Checked (.mor Γ σ Δ)) : level Γ (A.sub σ) := by
  obtain ⟨i,t⟩ := v
  exact ⟨i,t.tySub s⟩

theorem boundaries {G : Goal} (d : Checked G) : regular G := by
  induction d with
  | empty => exact ⟨.empty,.empty⟩
  | extend c t h _ => exact ⟨.extend h.1 t.left,.extend h.2 (.convCtx c t.right)⟩
  | symCtx _ p => exact p.symm
  | transCtx _ _ p q => exact ⟨p.1,q.2⟩
  | symSub _ p | sym _ p | unique _ p | leftId _ p | rightId _ p | substId _ p | eta _ p => exact p
  | transSub _ _ p _ | trans _ _ p _ | first _ _ _ _ p _ => exact p
  | convSub _ _ _ p q _ => exact ⟨p.2,q.2⟩
  | convCtx c _ p q =>
    obtain ⟨_,i,t⟩ := q
    exact ⟨p.2,i,.convCtx c t⟩
  | conv _ t p _ => exact ⟨p.1,_,t.right⟩
  | terminal c _ => exact ⟨c,.empty⟩
  | identity c _ => exact ⟨c,c⟩
  | comp _ _ p q => exact ⟨q.1,p.2⟩
  | assoc _ _ _ p _ r => exact ⟨r.1,p.2⟩
  | wk a p => exact ⟨.extend p.1 a,p.1⟩
  | last a p => exact ⟨.extend p.1 a,_,a.tySub (.wk a)⟩
  | snoc a _ _ p q _ => exact ⟨q.1,.extend p.1 a⟩
  | second _ _ _ _ _ p => exact p
  | snocComp a _ _ _ p _ _ r => exact ⟨r.1,.extend p.1 a⟩
  | snocId a p => exact ⟨.extend p.1 a,.extend p.1 a⟩
  | subst _ s p q => exact ⟨q.1,pull p.2 s.source⟩
  | substComp _ s r p _ v => exact ⟨v.1,pull p.2 (.comp s r)⟩
  | univ _ c _ => exact ⟨c,_,.univ _ c⟩
  | univSub _ _ p => exact ⟨p.1,_,.univ _ p.1⟩
  | pi _ _ p _ => exact ⟨p.1,_,.univ _ p.1⟩
  | piSub _ _ _ _ _ s => exact ⟨s.1,_,.univ _ s.1⟩
  | lam a b _ p _ _ => exact ⟨p.1,_,.pi a b⟩
  | app _ t p _ => exact ⟨p.1,inst p t.left⟩
  | beta a b _ t p _ _ _ => exact ⟨p.1,_,b.tySub (argument p.1 a t)⟩
  | lamSub a b _ s _ _ _ h => exact ⟨h.1,_,(Checked.pi a b).tySub s⟩
  | declared _ c t _ _ => exact ⟨c,_,t⟩
  | constSub _ _ _ t h _ _ => exact ⟨h.1,_,t.right⟩
  | computation _ c t _ _ _ _ _ _ => exact ⟨c,_,t⟩

theorem domains (w : Checked (.tm Γ f g (.pi A B))) :
    ∃ i j, Checked (.ty Γ A i) ∧ Checked (.ty (A :: Γ) B j) := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := parts (boundaries w)
  exact ⟨i,j,a,b⟩

theorem cancel (c : context Γ) (a : Checked (.ty Γ A i)) :
    Checked (.sub (A :: Γ) (.comp (Sub.lift .p) (.atArg .q)) .id (A :: Γ)) := by
  have p := Checked.wk a
  have h := Checked.extend c a
  have d := a.tySub p
  have u := Checked.wk d
  have g := Checked.comp p u
  have v := (Checked.last a).conv (Checked.substId d).sym
  have s := Checked.snoc d (Checked.identity h) v
  have w := Checked.first d (Checked.identity h) v
  have z := (Checked.second d (Checked.identity h) v).conv (Checked.substId d)
  have q := (Checked.last d).conv ((Checked.substComp a p u).conv (Checked.univSub i g))
  have e := (Checked.assoc p u s).transSub ((Checked.comp p w).transSub (Checked.rightId p))
  have n := Checked.snoc a e (z.conv (a.tySub e).sym)
  exact ((Checked.snocComp a g q s).transSub n).transSub (Checked.snocId a)

theorem returnType (c : context Γ) (a : Checked (.ty Γ A i)) (b : Checked (.ty (A :: Γ) B j)) :
    Checked (.tm (A :: Γ) ((B.sub (Sub.lift .p)).instantiate .q) B (.U j)) := by
  have p := Checked.wk a
  have u := lift a p
  have k := argument (.extend c a) (a.tySub p) (Checked.last a)
  have d := (Checked.substComp b u k).conv (Checked.univSub j (Checked.comp u k))
  exact d.trans ((b.tySub (cancel c a)).trans (Checked.substId b))

theorem applyLast (c : context Γ) (a : Checked (.ty Γ A i)) (b : Checked (.ty (A :: Γ) B j))
    (r : Checked (.tm Γ f g (.pi A B))) :
    Checked (.tm (A :: Γ) f.applyLast g.applyLast B) := by
  have p := Checked.wk a
  have h := (r.subst p).conv (Checked.piSub a b p)
  exact (Checked.app h (Checked.last a)).conv (returnType c a b)

theorem unlam (c : context Γ) (a : Checked (.ty Γ A i)) (b : Checked (.ty (A :: Γ) B j))
    (r : Checked (.has (A :: Γ) t B)) :
    Checked (.tm (A :: Γ) (Expr.lam t).applyLast t B) := by
  have p := Checked.wk a
  have u := lift a p
  have k := argument (.extend c a) (a.tySub p) (Checked.last a)
  have l := (Checked.lamSub a b r p).conv (Checked.piSub a b p)
  have m := Checked.app l (Checked.last a)
  have x := Checked.beta (a.tySub p) (b.tySub u) (r.subst u) (Checked.last a)
  have v := (m.trans x).conv (returnType c a b)
  have w := (b.tySub (cancel c a)).trans (Checked.substId b)
  have d := (Checked.substComp r u k).conv w
  exact v.trans (d.trans (((Checked.subst r (cancel c a)).conv w).trans (Checked.substId r)))

end Regular

namespace Regular
open IIR
variable {Γ Δ : Ctx} {A B t f : Expr} {σ : Sub} {i j : Nat}

theorem plug (c : context Γ) (d : context Δ) (a : Checked (.ty Δ A i))
    (v : Checked (.has Δ t A)) (s : Checked (.mor Γ σ Δ)) :
    Checked (.sub Γ (.comp (.atArg t) σ) (.comp σ.lift (.atArg (t.sub σ))) (A :: Δ)) := by
  have v₀ := v.conv (Checked.substId a).sym
  have x := Checked.snocComp a (Checked.identity d) v₀ s
  have e := Checked.leftId s
  have t₁ := v.subst s
  have l := x.transSub (Checked.snoc a e (t₁.conv (a.tySub e).sym))
  have a₁ := a.tySub s
  have u := Checked.wk a₁
  have p := Checked.comp s u
  have q := (Checked.last a₁).conv ((Checked.substComp a s u).conv (Checked.univSub i p))
  have v₁ := t₁.conv (Checked.substId a₁).sym
  have k := Checked.snoc a₁ (Checked.identity c) v₁
  have j₁ := Checked.first a₁ (Checked.identity c) v₁
  have j₂ := (Checked.second a₁ (Checked.identity c) v₁).conv (Checked.substId a₁)
  have y := Checked.snocComp a p q k
  have g := (Checked.assoc s u k).transSub ((Checked.comp s j₁).transSub (Checked.rightId s))
  have r := y.transSub (Checked.snoc a g (j₂.conv (a.tySub g).sym))
  exact l.transSub r.symSub

theorem appSub (c : context Γ) (d : context Δ) (a : Checked (.ty Δ A i))
    (b : Checked (.ty (A :: Δ) B j)) (h : Checked (.has Δ f (.pi A B)))
    (r : Checked (.has Δ t A)) (s : Checked (.mor Γ σ Δ)) :
    Checked (.tm Γ (.sub (.app f t) σ) (.app (f.sub σ) (t.sub σ)) ((B.instantiate t).sub σ)) := by
  have t₁ := r.subst s
  have a₁ := a.tySub s
  have m := lift a s
  have b₁ := b.tySub m
  have u := argument d a r
  have v := argument c a₁ t₁
  have cmp := plug c d a r s
  have w := applyLast d a b h
  have lhs := ((Checked.app h.eta.sym r).trans (Checked.beta a b w r)).subst s
  have l := ((Checked.lamSub a b w s).sym.trans (h.eta.subst s)).conv (Checked.piSub a b s)
  have rhs := (Checked.app l t₁).sym.trans (Checked.beta a₁ b₁ (w.subst m) t₁)
  have e := (Checked.substComp b u s).conv (Checked.univSub j (Checked.comp u s))
  have g := (Checked.substComp b m v).conv (Checked.univSub j (Checked.comp m v))
  have x := ((lhs.conv e).trans (Checked.substComp w u s)).trans (w.subst cmp)
  have y := ((rhs.conv g).trans (Checked.substComp w m v)).conv (b.tySub cmp).sym
  exact (x.trans y.sym).conv e.sym

end Regular

end IIR.Audited

section
namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

structure Base (X : Type) where
  pt : Ctx → X → Prop
  link : Ctx → X → Ctx → X → Sub → Prop
  valid : ∀ {Γ x}, pt Γ x → Checked (.ctx Γ Γ)
  more : ∀ {Γ x A i}, pt Γ x → Checked (.ty Γ A i) → pt (A :: Γ) x
  refl : ∀ {Γ x}, pt Γ x → link Γ x Γ x .id
  proj : ∀ {Γ x A i}, pt Γ x → Checked (.ty Γ A i) → link (A :: Γ) x Γ x .p
  pair : ∀ {Γ x Δ y σ A i t}, link Γ x Δ y σ → Checked (.ty Δ A i) →
    Checked (.has Γ t (A.sub σ)) → link Γ x (A :: Δ) y (.snoc σ t)
  typing : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → Checked (.mor Γ σ Δ)
  fst : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → pt Γ x
  snd : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → pt Δ y
  change : ∀ {Γ x Δ y σ τ}, link Γ x Δ y σ → Checked (.sub Γ σ τ Δ) → link Γ x Δ y τ
  chain : ∀ {Γ x Δ y Θ z σ τ}, link Δ y Θ z σ → link Γ x Δ y τ →
    link Γ x Θ z (.comp σ τ)

def point : Base Unit where
  pt Γ _ := Checked (.ctx Γ Γ)
  link Γ _ Δ _ σ := Checked (.ctx Γ Γ) ∧ Checked (.ctx Δ Δ) ∧ Checked (.mor Γ σ Δ)
  valid h := h
  more g a := .extend g a
  refl h := ⟨h,h,.identity h⟩
  proj h a := ⟨.extend h a,h,.wk a⟩
  pair h a s := ⟨h.1,.extend h.2.1 a,.snoc a h.2.2 s⟩
  typing h := h.2.2
  fst h := h.1
  snd h := h.2.1
  change h k := ⟨h.1,h.2.1,k.target⟩
  chain h k := ⟨k.1,h.2.1,.comp h.2.2 k.2.2⟩

abbrev Obj (X : Type) := X → Term
abbrev atΓ (Γ : Ctx) (T : Obj X) (x : X) := T x Γ.length

structure Arrow (E : Base X) (F : Base Y) (f : X → Y) : Prop where
  pt : ∀ {Γ x}, E.pt Γ x → F.pt Γ (f x)
  link : ∀ {Γ x Δ y σ}, E.link Γ x Δ y σ → F.link Γ (f x) Δ (f y) σ

variable {E : Base X} {F : Base Y} {G : Base Z}

theorem Arrow.refl (E : Base X) : Arrow E E id := ⟨fun h => h,fun h => h⟩

theorem Arrow.comp {f : X → Y} {g : Y → Z} (s : Arrow F G g) (r : Arrow E F f) :
    Arrow E G (g ∘ f) := ⟨fun h => s.pt (r.pt h),fun h => s.link (r.link h)⟩

/-- Substitution yields an expression judgementally equal to the target in its
context. -/
structure TermAt (E : Base X) (t A : Obj X) : Prop where
  has : ∀ {Γ x}, E.pt Γ x → Checked (.has Γ (atΓ Γ t x) (atΓ Γ A x))
  sub : ∀ {Γ x Δ y σ}, E.link Γ x Δ y σ →
    Checked (.tm Γ ((atΓ Δ t y).sub σ) (atΓ Γ t x) (atΓ Γ A x))

abbrev Form (E : Base X) (A : Obj X) (i : Nat) := TermAt E A (fun _ => U i)

theorem TermAt.pull {t A : Obj Y} {f : X → Y} (a : TermAt F t A) (r : Arrow E F f) :
    TermAt E (t ∘ f) (A ∘ f) := ⟨fun h => a.has (r.pt h),fun h => a.sub (r.link h)⟩

theorem univ (E : Base X) (i : Nat) : Form E (fun _ => U i) (i+1) :=
  ⟨fun h => .univ i (E.valid h),fun r => .univSub i (E.typing r)⟩

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

inductive Longer (Γ : Ctx) : Ctx → Prop where
  | here : Longer Γ Γ
  | more {Δ : Ctx} {A : Expr} {i : Nat} : Longer Γ Δ → Checked (.ty Δ A i) → Longer Γ (A :: Δ)

theorem Longer.after (u : Longer Δ Θ) (v : Longer Γ Δ) : Longer Γ Θ := by
  induction u with
  | here => exact v
  | more _ a h => exact h.more a

theorem Longer.extend (u : Longer Γ Δ) (p : E.pt Γ x) : E.pt Δ x := by
  induction u with
  | here => exact p
  | more _ a h => exact E.more h a

theorem Longer.length (u : Longer Γ Δ) : Γ.length ≤ Δ.length := by
  induction u with
  | here => exact Nat.le_refl _
  | more _ _ h => exact Nat.le.step h

structure Choice (E : Base X) (a : Obj X) (Γ : Ctx) (p : X × Term) : Prop where
  pos : E.pt Γ p.1
  use : ∀ {Δ}, Longer Γ Δ → Checked (.has Δ (p.2 Δ.length) (atΓ Δ a p.1))
  weaken : ∀ {Δ B j}, Longer Γ Δ → Checked (.ty Δ B j) →
    Checked (.tm (B :: Δ) (p.2 Δ.length).wk (p.2 (Δ.length+1)) (atΓ (B :: Δ) a p.1))

theorem Choice.more {p : X × Term} (c : Choice E a Γ p)
    (b : Checked (.ty Γ B j)) : Choice E a (B :: Γ) p :=
  ⟨E.more c.pos b,fun h => c.use (h.after (.more .here b)),
    fun h => c.weaken (h.after (.more .here b))⟩

structure Across (E : Base X) (a : Obj X) (Γ : Ctx) (p : X × Term)
    (Δ : Ctx) (q : X × Term) (σ : Sub) : Prop where
  left : Choice E a Γ p
  right : Choice E a Δ q
  base : E.link Γ p.1 Δ q.1 σ
  top : Checked (.tm Γ ((q.2 Δ.length).sub σ) (p.2 Γ.length) (atΓ Γ a p.1))

variable {p q r : X × Term}

theorem Across.change (h : Form E a i) (u : Across E a Γ p Δ q σ)
    (t : Checked (.sub Γ σ τ Δ)) : Across E a Γ p Δ q τ := by
  have v := ((u.right.use .here).subst t).conv (h.sub u.base)
  exact ⟨u.left,u.right,E.change u.base t,v.sym.trans u.top⟩

theorem Across.comp (h : Form E a i) (v : Across E a Δ q Θ r σ)
    (u : Across E a Γ p Δ q τ) : Across E a Γ p Θ r (.comp σ τ) := by
  have l := E.chain v.base u.base
  have k := (Checked.substComp (v.right.use .here) (E.typing v.base)
    (E.typing u.base)).conv (h.sub l)
  exact ⟨u.left,v.right,l,k.sym.trans (((v.top.subst (E.typing u.base)).conv
    (h.sub u.base)).trans u.top)⟩

theorem Across.pair (h : Form E a i) (u : Across E a Γ p Δ q σ)
    (b : Checked (.ty Δ B j)) (k : Checked (.has Γ t (B.sub σ))) :
    Across E a Γ p (B :: Δ) q (.snoc σ t) := by
  have l := E.pair u.base b k
  have proj := E.chain (E.proj u.right.pos b) l
  have m := Checked.first b (E.typing u.base) k
  have base := (u.right.use .here).subst m
  have e := (Checked.substComp (u.right.use .here) (.wk b) (E.typing l)).conv (h.sub proj)
  have w := ((u.right.weaken .here b).subst (E.typing l)).conv (h.sub l)
  exact ⟨u.left,u.right.more b,l,w.sym.trans (e.trans ((base.conv (h.sub proj)).trans u.top))⟩

def Form.bind (h : Form E a i) : Base (X × Term) where
  pt := Choice E a
  link := Across E a
  valid p := E.valid p.pos
  more p b := p.more b
  refl p := ⟨p,p,E.refl p.pos,.substId (p.use .here)⟩
  proj p b := ⟨p.more b,p,E.proj p.pos b,p.weaken .here b⟩
  pair := Across.pair h
  typing u := E.typing u.base
  fst u := u.left
  snd u := u.right
  change := Across.change h
  chain := Across.comp h

theorem Form.drop (h : Form E a i) : Arrow h.bind E Prod.fst :=
  ⟨fun p => p.pos,fun v => v.base⟩

theorem Form.var (h : Form E a i) : TermAt h.bind Prod.snd (a ∘ Prod.fst) :=
  ⟨fun p => p.use .here,fun v => v.top⟩

theorem TermAt.choice (s : TermAt E f a) (p : E.pt Γ x) :
    Choice E a Γ (x,f x) :=
  ⟨p,fun l => s.has (l.extend p),fun l b => s.sub (E.proj (l.extend p) b)⟩

theorem TermAt.insert (s : TermAt E f a) (h : Form E a i) :
    Arrow E h.bind (fun x => (x,f x)) :=
  ⟨s.choice,fun l => ⟨s.choice (E.fst l),s.choice (E.snd l),l,s.sub l⟩⟩

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

theorem behind (v : Longer (A :: Γ) Δ) :
    bound Γ.length (Δ.length + 1) = (bound Γ.length Δ.length).wk := by
  have b := v.length
  simp only [List.length_cons] at b
  unfold bound
  rw [show Δ.length + 1 - Γ.length - 1 = (Δ.length - Γ.length - 1)+1 by omega]
  rfl

theorem Form.young (h : Form E a i) (p : E.pt Γ x)
    (v : Longer (atΓ Γ a x :: Γ) Δ) :
    Checked (.has Δ (bound Γ.length Δ.length) (atΓ Δ a x)) := by
  induction v with
  | here =>
    rw [show bound Γ.length (atΓ Γ a x :: Γ).length = Expr.q by
      unfold bound
      simp only [List.length_cons, Nat.add_sub_cancel_left, Nat.sub_self, Expr.var]]
    exact (Checked.last (h.has p)).conv (h.sub (E.proj p (h.has p)))
  | more r b t =>
    rw [List.length_cons,behind r]
    exact (t.subst (.wk b)).conv (h.sub (E.proj (r.extend (E.more p (h.has p))) b))

theorem Form.fresh (h : Form E a i) (p : E.pt Γ x) :
    h.bind.pt (atΓ Γ a x :: Γ) (x,bound Γ.length) := by
  refine ⟨E.more p (h.has p),fun v => h.young p v,?_⟩
  intro Δ B j v b
  change Checked (.tm _ _ (bound Γ.length (Δ.length+1)) _)
  rw [behind v]
  exact ((h.young p v).subst (.wk b)).conv
    (h.sub (E.proj (v.extend (E.more p (h.has p))) b))

theorem newest (Γ : Ctx) (A : Expr) : bound Γ.length (A :: Γ).length = Expr.q := by
  unfold bound
  simp only [List.length_cons, Nat.add_sub_cancel_left, Nat.sub_self, Expr.var]

theorem Form.visit (h : Form E a i) (p : E.pt Γ x) (s : TermAt E f a) :
    h.bind.link Γ (x,f x) (atΓ Γ a x :: Γ) (x,bound Γ.length)
      (.atArg (atΓ Γ f x)) := by
  have k := (s.has p).conv (h.sub (E.refl p)).sym
  have d := E.valid p
  refine ⟨s.choice p,h.fresh p,E.pair (E.refl p) (h.has p) k,?_⟩
  change Checked (.tm _ ((bound Γ.length (atΓ Γ a x :: Γ).length).sub _) _ _)
  rw [newest]
  exact (Checked.second (h.has p) (.identity d) k).conv (h.sub (E.refl p))

theorem Form.lift (h : Form E a i) (v : E.link Γ x Δ y σ) :
    h.bind.link (atΓ Γ a x :: Γ) (x,bound Γ.length) (atΓ Δ a y :: Δ) (y,bound Δ.length)
      σ.lift := by
  have l := h.has (E.fst v)
  have r := h.has (E.snd v)
  have e := E.proj (E.fst v) l
  have c := E.chain v e
  have k := ((Checked.last l).conv (h.sub e)).conv (h.sub c).sym
  refine ⟨h.fresh (E.fst v),h.fresh (E.snd v),E.pair c r k,?_⟩
  change Checked (.tm _ ((bound Δ.length (atΓ Δ a y :: Δ).length).sub _)
    (bound Γ.length (atΓ Γ a x :: Γ).length) _)
  rw [newest,newest]
  exact (Checked.second r (E.typing c) k).conv (h.sub c)

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

abbrev Family (X : Type) := Obj (X × Term)
def prod (a : Obj X) (b : Family X) : Obj X := fun x => pi (a x) fun v => b (x,v)
def abs (u : Family X) : Obj X := fun x => lam fun v => u (x,v)
def act (f t : Obj X) : Obj X := fun x => f x ⬝ t x
def fill (b : Family X) (t : Obj X) : Obj X := fun x => b (x,t x)

variable {D v : Family X} (h : Form E a i) (d : Form h.bind D j)

include h d
theorem makePi : Form E (prod a D) (max i j) :=
  ⟨fun p => .pi (h.has p) (d.has (h.fresh p)),
   fun r => (Checked.piSub (h.has (E.snd r)) (d.has (h.fresh (E.snd r))) (E.typing r)).trans
     (.pi (h.sub r) (.convCtx (.extend (E.valid (E.fst r)) (h.sub r).sym) (d.sub (h.lift r))))⟩

theorem lambda (w : TermAt h.bind v D) : TermAt E (abs v) (prod a D) := by
  refine ⟨fun p => .lam (h.has p) (d.has (h.fresh p)) (w.has (h.fresh p)),?_⟩
  intro Γ x Δ y σ r
  have l := h.fresh (E.snd r)
  have m := h.fresh (E.fst r)
  have g := (Checked.lamSub (h.has (E.snd r)) (d.has l) (w.has l) (E.typing r)).conv
    ((makePi h d).sub r)
  exact g.trans (.lam (h.has (E.fst r)) (d.has m) (w.sub (h.lift r)))

theorem applyTerm (u : TermAt E f (prod a D)) (t : TermAt E g a) :
    TermAt E (act f g) (fill D g) := by
  refine ⟨fun p => (Checked.app (u.has p) (t.has p)).conv (d.sub (h.visit p t)),?_⟩
  intro Γ x Δ y σ r
  have b := E.snd r
  have c := E.fst r
  have v := ((d.sub (h.visit b t)).tySub (E.typing r)).trans (d.sub ((t.insert h).link r))
  have l := (Regular.appSub (E.valid c) (E.valid b) (h.has b) (d.has (h.fresh b)) (u.has b) (t.has b) (E.typing r)).conv v
  have e := Checked.app (u.sub r) (t.sub r)
  have w := h.sub (E.refl c)
  have o := d.has (h.fresh c)
  have j := Checked.snoc (h.has c) (.identity (E.valid c)) ((t.sub r).conv w.sym)
  exact l.trans (e.conv ((o.tySub j).trans (d.sub (h.visit c t))))

omit d in
theorem specialize (s : TermAt h.bind v D) (t : TermAt E g a) :
    TermAt E (fill v g) (fill D g) :=
  s.pull (t.insert h)

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def Tele : Nat → Type
  | 0 => Term
  | n+1 => Term × (Term → Tele n)

def endAt (a : Term) : Tele 0 := a
def slot {n} (a : Term) (d : Term → Tele n) : Tele (n+1) := (a,d)
abbrev top {n} (t : Tele (n+1)) : Term := (show Term × (Term → Tele n) from t).1
abbrev rest {n} (t : Tele (n+1)) (x : Term) : Tele n :=
  (show Term × (Term → Tele n) from t).2 x

def Tele.write : {n : Nat} → Tele n → Term
  | 0, t => t
  | _+1, t => pi (top t) fun x => write (rest t x)

variable {n : Nat}

abbrev head (v : X → Tele (n+1)) : Obj X := fun x => top (v x)
abbrev tail (v : X → Tele (n+1)) : X × Term → Tele n :=
  fun p => rest (v p.1) p.2

def Valid : {n : Nat} → {X : Type} → Base X → (X → Tele n) → Prop
  | 0, _, E, t => ∃ i, Form E (Tele.write ∘ t) i
  | _+1, _, E, t => ∃ i, ∃ h : Form E (head t) i, Valid h.bind (tail t)

theorem final {v : X → Tele 0} (h : Form E (Tele.write ∘ v) i) : Valid E v :=
  ⟨_,h⟩

theorem next {v : X → Tele (n+1)} (h : Form E (head v) i)
    (p : Valid h.bind (tail v)) : Valid E v :=
  ⟨_,h,p⟩

theorem Valid.form {v : X → Tele n} (g : Valid E v) :
    ∃ i, Form E (Tele.write ∘ v) i := by
  induction n generalizing X with
  | zero => exact g
  | succ n ih =>
    obtain ⟨_,h,p⟩ := g
    obtain ⟨i,d⟩ := ih p
    exact ⟨_,makePi h d⟩

theorem Arrow.pair {s : X → Y} {A : Obj Y} (u : Arrow E F s) (h : Form F A i) :
    Arrow (Form.bind (a := A ∘ s) (i := i) (h.pull u)) h.bind (fun p => (s p.1,p.2)) := by
  have g {Γ : Ctx} {p : X × Term} (v : Choice E (A ∘ s) Γ p) :
      Choice F A Γ (s p.1,p.2) := ⟨u.pt v.pos,v.use,v.weaken⟩
  exact ⟨fun v => g v,fun r => ⟨g r.left,g r.right,u.link r.base,r.top⟩⟩

theorem Valid.pull {s : X → Y} {v : Y → Tele n} (p : Valid F v)
    (u : Arrow E F s) : Valid E (v ∘ s) := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨i,h⟩ := p
    exact final (h.pull u)
  | succ n ih =>
    obtain ⟨_,h,q⟩ := p
    exact next (h.pull u) (ih q (u.pair h))

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

variable {n : Nat}

structure Spine (E : Base X) (f : Obj X) (w : X → Tele n) : Prop where
  valid : Valid E w
  typing : TermAt E f (Tele.write ∘ w)

theorem Spine.app {w : X → Tele (n+1)} (s : Spine E f w) (t : TermAt E g (head w)) :
    Spine E (act f g) (fun x => rest (w x) (g x)) := by
  obtain ⟨_,h,d⟩ := s.valid
  obtain ⟨_,b⟩ := d.form
  exact ⟨d.pull (t.insert h),applyTerm h b s.typing t⟩

theorem Spine.finish {w : X → Tele 1} (s : Spine E f w) (t : TermAt E g (head w)) :
    TermAt E (act f g) (fun x => Tele.write (rest (w x) (g x))) :=
  (s.app t).typing

theorem Form.abstract {D : Family X} {v : Family X} (h : Form E a i)
    (b : Form h.bind D j) (t : TermAt h.bind v D) :
    TermAt E (abs v) (prod a D) := lambda h b t

theorem funSpace (u : Form E a i) (v : Form E b j) :
    Form E (fun x => a x ⟶ b x) (max i j) :=
  makePi u (v.pull u.drop)

theorem use (u : Form E a i) (v : Form E b j)
    (s : TermAt E f (fun x => a x ⟶ b x)) (t : TermAt E g a) :
    TermAt E (act f g) b :=
  applyTerm u (v.pull u.drop) s t

theorem mapType (u : Form E a i) (v : TermAt E f (fun x => a x ⟶ U j))
    (s : TermAt E g a) : Form E (act f g) j :=
  use u (univ E j) v s

theorem funLam {v : Family X} (u : Form E a i) (w : Form E b j)
    (s : TermAt u.bind v (b ∘ Prod.fst)) :
    TermAt E (abs v) (fun x => a x ⟶ b x) :=
  lambda u (w.pull u.drop) s

structure Head (E : Base X) (s : Symbol) (w : X → Tele n) : Prop
    extends Spine E (fun _ => Write.C s) w where
  closed : ∀ x d, Tele.write (w x) d = s.type

theorem fromConst {w : X → Tele n} {s : Symbol} (v : Valid E w)
    (e : ∀ (x : X) (d : Nat), Tele.write (w x) d = s.type) :
    Head E s w := by
  obtain ⟨i,t⟩ := v.form
  refine ⟨⟨v,?_,?_⟩,e⟩
  · intro Γ x p
    change Checked (.has Γ (.const s) (Tele.write (w x) Γ.length))
    rw [e]
    have y := t.has p
    change Checked (.ty Γ (Tele.write (w x) Γ.length) i) at y
    rw [e] at y
    exact .declared s (E.valid p) y
  · intro Γ x Δ y σ r
    change Checked (.tm Γ (.sub (.const s) σ) (.const s) (Tele.write (w x) Γ.length))
    rw [e]
    have z := t.sub r
    have a := t.has (E.snd r)
    change Checked (.ty Δ (Tele.write (w y) Δ.length) i) at a
    change Checked (.tm Γ ((Tele.write (w y) Δ.length).sub σ) (Tele.write (w x) Γ.length) (.U i)) at z
    rw [e] at a
    rw [e,e] at z
    exact .constSub s (E.typing r) a z

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def EqAt (E : Base X) (t u A : Obj X) : Prop :=
  ∀ ⦃Γ x⦄, E.pt Γ x → Checked (.tm Γ (atΓ Γ t x) (atΓ Γ u x) (atΓ Γ A x))

abbrev Same (E : Base X) (t u : Obj X) (i : Nat) := EqAt E t u (fun _ => U i)

theorem TermAt.same (u : TermAt E f a) : EqAt E f f a := fun ⦃_ _⦄ h => u.has h
theorem EqAt.rev (p : EqAt E f g a) : EqAt E g f a := fun ⦃_ _⦄ h => (p h).sym
theorem EqAt.thenEq (p : EqAt E f g a) (q : EqAt E g T a) : EqAt E f T a :=
  fun ⦃_ _⦄ h => (p h).trans (q h)
theorem EqAt.pull {f g a : Obj Y} {w : X → Y} (p : EqAt F f g a) (r : Arrow E F w) :
    EqAt E (f ∘ w) (g ∘ w) (a ∘ w) := fun ⦃_ _⦄ h => p (r.pt h)
theorem TermAt.conv (p : TermAt E f a) (e : Same E a b i) : TermAt E f b :=
  ⟨fun h => (p.has h).conv (e h),fun h => (p.sub h).conv (e (E.fst h))⟩
theorem EqAt.conv (p : EqAt E f g a) (e : Same E a b i) : EqAt E f g b :=
  fun ⦃_ _⦄ h => (p h).conv (e h)
theorem EqAt.right (a₀ : Form E a i) (h : TermAt E f a) (p : EqAt E f g a) : TermAt E g a := by
  refine ⟨fun x => (p x).right,?_⟩
  intro Γ x Δ y σ r
  exact (((p (E.snd r)).sym.subst (E.typing r)).conv (a₀.sub r)).trans ((h.sub r).trans (p (E.fst r)))

variable {D v v' : Family X}

theorem applyEq (h : Form E a i) (d : Form h.bind D j)
    (s : EqAt E f g (prod a D)) (w : TermAt E T a) (u : EqAt E T V a) :
    EqAt E (act f T) (act g V) (fill D T) :=
  fun ⦃_ _⦄ r => (Checked.app (s r) (u r)).conv (d.sub (h.visit r w))

theorem beta (h : Form E a i) (d : Form h.bind D j)
    (p : TermAt h.bind v D) (w : TermAt E T a) :
    EqAt E (act (abs v) T) (fill v T) (fill D T) :=
  fun ⦃_ _⦄ r => ((Checked.beta (h.has r) (d.has (h.fresh r)) (p.has (h.fresh r)) (w.has r)).conv
    (d.sub (h.visit r w))).trans (p.sub (h.visit r w))

theorem applyBeta (h : Form E a i) (d : Form h.bind D j)
    (p : TermAt h.bind v D) (q : TermAt h.bind v' D)
    (s : EqAt E (abs v) (abs v') (prod a D)) (w : TermAt E T a) :
    EqAt E (fill v T) (fill v' T) (fill D T) :=
  (beta h d p w).rev.thenEq ((applyEq h d s w w.same).thenEq (beta h d q w))

end Script

end IIR.Audited

end

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

theorem ofSymbol (E : Base X) (s : Symbol) (t : Term)
    {i : Nat} (a : Form E (fun _ => t) i) (h : ∀ n, t n = s.type) : TermAt E (fun _ => Write.C s) (fun _ => t) := by
  constructor
  · intro Γ x p
    change Checked (.has _ _ (t Γ.length))
    rw [h]
    have u := a.has p
    change Checked (.ty Γ (t Γ.length) i) at u
    rw [h] at u
    exact Checked.declared _ (E.valid p) u
  · intro Γ x Δ y σ r
    change Checked (.tm _ _ _ (t Γ.length))
    rw [h]
    have b := a.has (E.snd r)
    have u := a.sub r
    change Checked (.ty Δ (t Δ.length) i) at b
    change Checked (.tm Γ ((t Δ.length).sub σ) (t Γ.length) (.U i)) at u
    rw [h] at b
    rw [h,h] at u
    exact Checked.constSub _ (E.typing r) b u

theorem one (E : Base X) (i : Nat) : Form E (fun _ => unit i) i :=
  ofSymbol E (.unit i) (U i) (univ E i) fun _ => rfl
theorem sole (E : Base X) (i : Nat) : TermAt E (fun _ => star i) (fun _ => unit i) :=
  ofSymbol E (.star i) (unit i) (one E i) fun _ => rfl
theorem bit (E : Base X) : Form E (fun _ => bool) 0 :=
  ofSymbol E .bool (U 0) (univ E 0) fun _ => rfl
theorem trueBit (E : Base X) : TermAt E (fun _ => yes) (fun _ => bool) :=
  ofSymbol E .yes bool (bit E) fun _ => rfl
theorem falseBit (E : Base X) : TermAt E (fun _ => no) (fun _ => bool) :=
  ofSymbol E .no bool (bit E) fun _ => rfl

def eqPlan (i : Nat) := slot (U i) fun A => slot A fun _ => slot A fun _ => endAt (U i)

theorem eqHead (E : Base X) (i : Nat) :
    Head E (.eq i) (fun _ => eqPlan i) := by
  apply fromConst
  · let h := univ E i
    refine next h (next h.var (next (h.var.pull (Form.drop h.var)) ?_))
    exact final (univ _ i)
  · intro x d
    change (Symbol.eq i).schema d = (Symbol.eq i).schema 0
    simp [Symbol.schema,pi,arrow,bound,U,Nat.add_assoc]

theorem idForm (h : Form E a i) (s : TermAt E f a) (t : TermAt E g a) :
    Form E (fun x => ident i (a x) (f x) (g x)) i :=
  (((eqHead E i).app h).app s).finish t

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def sum (i j : Nat) (a b : Obj X) := fun x => SumTy.mk i j (a x) (b x)
def sumPlan (i j : Nat) := slot (U i) fun A => slot (A ⟶ U j) fun _ => endAt (U (max i j))
def pairPlan (i j : Nat) := slot (U i) fun A => slot (A ⟶ U j) fun B =>
  slot A fun x => slot (B ⬝ x) fun _ => endAt (SumTy.ty ⟨i,j,A,B⟩)

theorem Form.wk {a : Obj Y} {s : X → Y} (h : Form F a i) (r : Arrow E F s) :
    Form E (a ∘ s) i := h.pull r

theorem sumHead (E : Base X) (i j : Nat) :
    Head E (.sigma i j) (fun _ => sumPlan i j) := by
  apply fromConst
  · let h := univ E i
    exact next h (next (funSpace h.var (univ _ j)) (final (univ _ (max i j))))
  · intro x d
    change (Symbol.sigma i j).schema d = (Symbol.sigma i j).schema 0
    simp [Symbol.schema,sums,pi,arrow,bound,U]

theorem sumForm (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j)) :
    Form E (fun x => (sum i j a b x).ty) (max i j) :=
  ((sumHead E i j).app h).finish k

theorem pairHead (E : Base X) (i j : Nat) :
    Head E (.pair i j) (fun _ => pairPlan i j) := by
  apply fromConst
  · let h := univ E i
    let k := funSpace h.var (univ _ j)
    let a : Form k.bind (Prod.snd ∘ Prod.fst) i := h.var.pull k.drop
    let b := mapType (a.wk a.drop) (k.var.pull a.drop) a.var
    refine next h (next k (next a (next b ?_)))
    exact final ((sumForm a k.var).wk (a.drop.comp b.drop))
  · intro x d
    change (Symbol.pair i j).schema d = (Symbol.pair i j).schema 0
    simp [Symbol.schema,sums,pi,arrow,bound,U,SumTy.ty,Write.app,Write.C,Nat.add_assoc]

theorem pack (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j))
    (p : TermAt E f a) (q : TermAt E g (act b f)) :
    TermAt E (fun x => (sum i j a b x).pair (f x) (g x)) (fun x => (sum i j a b x).ty) :=
  ((((pairHead E i j).app h).app k).app p).finish q

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def fstPlan (i j : Nat) := slot (U i) fun A => slot (A ⟶ U j) fun B =>
  slot (SumTy.ty ⟨i,j,A,B⟩) fun _ => endAt A
def sndPlan (i j : Nat) := slot (U i) fun A => slot (A ⟶ U j) fun B =>
  slot (SumTy.ty ⟨i,j,A,B⟩) fun x => endAt (B ⬝ SumTy.fst ⟨i,j,A,B⟩ x)

theorem fstHead (E : Base X) (i j : Nat) :
    Head E (.fst i j) (fun _ => fstPlan i j) := by
  apply fromConst
  · let h := univ E i
    let k := funSpace h.var (univ _ j)
    let a : Form k.bind (Prod.snd ∘ Prod.fst) i := h.var.pull k.drop
    let b := sumForm a k.var
    exact next h (next k (next b (final (a.wk b.drop))))
  · intro x d
    change (Symbol.fst i j).schema d = (Symbol.fst i j).schema 0
    simp [Symbol.schema,sums,pi,arrow,bound,U,SumTy.ty,Write.app,Write.C,Nat.add_assoc]

theorem proj₁ (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j))
    (p : TermAt E f (fun x => (sum i j a b x).ty)) :
    TermAt E (fun x => (sum i j a b x).fst (f x)) a :=
  (((fstHead E i j).app h).app k).finish p

theorem sndHead (E : Base X) (i j : Nat) :
    Head E (.snd i j) (fun _ => sndPlan i j) := by
  apply fromConst
  · let h := univ E i
    let k := funSpace h.var (univ _ j)
    let a : Form k.bind (Prod.snd ∘ Prod.fst) i := h.var.pull k.drop
    let b := sumForm a k.var
    let u := a.wk b.drop
    let v := k.var.pull b.drop
    exact next h (next k (next b (final (mapType u v (proj₁ u v b.var)))))
  · intro x d
    change (Symbol.snd i j).schema d = (Symbol.snd i j).schema 0
    simp [Symbol.schema,sums,pi,arrow,bound,U,SumTy.ty,SumTy.fst,Write.app,Write.C,Nat.add_assoc]

theorem proj₂ (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j))
    (p : TermAt E f (fun x => (sum i j a b x).ty)) :
    TermAt E (fun x => (sum i j a b x).snd (f x)) (fun x => b x ⬝ (sum i j a b x).fst (f x)) :=
  (((sndHead E i j).app h).app k).finish p

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def Cases : Nat → Type
  | 0 => Law
  | n+1 => Term × (Term → Cases n)

def claim (A t u : Term) : Cases 0 := (⟨A,t,u⟩ : Law)
def each {n} (A : Term) (k : Term → Cases n) : Cases (n+1) := (A,k)
abbrev input {n} (t : Cases (n+1)) : Term := (show Term × (Term → Cases n) from t).1
abbrev output {n} (t : Cases (n+1)) (x : Term) : Cases n :=
  (show Term × (Term → Cases n) from t).2 x

def state : {n : Nat} → Cases n → Law
  | 0, t => t
  | _+1, t => bind (input t) fun x => state (output t x)

variable {n : Nat}
abbrev initial (v : X → Cases (n+1)) : Obj X := fun x => input (v x)
abbrev further (v : X → Cases (n+1)) : X × Term → Cases n :=
  fun p => output (v p.1) p.2
abbrev typ (v : X → Cases n) : Obj X := fun x => (state (v x)).ty
abbrev lhs (v : X → Cases n) : Obj X := fun x => (state (v x)).lhs
abbrev rhs (v : X → Cases n) : Obj X := fun x => (state (v x)).rhs

def Checks : {n : Nat} → {X : Type} → Base X → (X → Cases n) → Prop
  | 0, _, E, t => ∃ i, Form E (typ t) i ∧ TermAt E (lhs t) (typ t) ∧ TermAt E (rhs t) (typ t)
  | _+1, _, E, t => ∃ i, ∃ h : Form E (initial t) i, Checks h.bind (further t)

theorem ends {v : X → Cases 0} (h : Form E (typ v) i)
    (l : TermAt E (lhs v) (typ v)) (r : TermAt E (rhs v) (typ v)) : Checks E v :=
  ⟨_,h,l,r⟩

theorem more {v : X → Cases (n+1)} (h : Form E (initial v) i)
    (p : Checks h.bind (further v)) : Checks E v :=
  ⟨_,h,p⟩

theorem Checks.all {v : X → Cases n} (h : Checks E v) :
    ∃ i, Form E (typ v) i ∧ TermAt E (lhs v) (typ v) ∧ TermAt E (rhs v) (typ v) := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_,a,b⟩ := h
    obtain ⟨i,d,l,r⟩ := ih b
    exact ⟨_,makePi a d,lambda a d l,lambda a d r⟩

theorem Checks.pull {s : X → Y} {v : Y → Cases n} (p : Checks F v)
    (u : Arrow E F s) : Checks E (v ∘ s) := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨i,h,l,r⟩ := p
    exact ends (h.wk u) (l.pull u) (r.pull u)
  | succ n ih =>
    obtain ⟨_,h,q⟩ := p
    exact more (h.pull u) (ih q (u.pair h))

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

variable {n : Nat}

structure LawAt (E : Base X) (v : X → Cases n) : Prop where
  ok : Checks E v
  eq : EqAt E (lhs v) (rhs v) (typ v)

theorem LawAt.arg {v : X → Cases (n+1)} (r : LawAt E v)
    (s : TermAt E f (initial v)) :
    LawAt E (fun x => output (v x) (f x)) := by
  obtain ⟨_,h,d⟩ := r.ok
  obtain ⟨_,a,p,q⟩ := d.all
  exact ⟨d.pull (s.insert h),applyBeta h a p q r.eq s⟩

theorem LawAt.pull {v : Y → Cases n} {s : X → Y} (r : LawAt F v) (p : Arrow E F s) :
    LawAt E (v ∘ s) :=
  ⟨r.ok.pull p,r.eq.pull p⟩

structure Equation (E : Base X) (r : Rule) (v : Cases n) : Prop
    extends LawAt E (fun _ => v) where
  closed : ∀ d, r.law.lhs 0 = (state v).lhs d ∧ r.law.rhs 0 = (state v).rhs d ∧
      r.law.ty 0 = (state v).ty d

abbrev fixed (t : Expr) : Obj Unit := fun _ _ => t
def Declared (s : Symbol) := ∃ i, Form point (fixed s.type) i
def Computed (r : Rule) :=
  ∃ i, Form point (fixed (run r.law.ty)) i ∧
    TermAt point (fixed (run r.law.lhs)) (fixed (run r.law.ty)) ∧
    TermAt point (fixed (run r.law.rhs)) (fixed (run r.law.ty))

theorem verifyClosed {n} {v : Cases n} {r : Rule} (h : Checks point (fun _ => v))
    (e : ∀ d, r.law.lhs 0 = (state v).lhs d ∧ r.law.rhs 0 = (state v).rhs d ∧
      r.law.ty 0 = (state v).ty d) :
    Computed r := by
  obtain ⟨i,t,u,w⟩ := h.all
  have a : typ (fun _ : Unit => v) = fixed (run r.law.ty) :=
    funext fun _ => funext fun d => (e d).2.2.symm
  have b : lhs (fun _ : Unit => v) = fixed (run r.law.lhs) :=
    funext fun _ => funext fun d => (e d).1.symm
  have c : rhs (fun _ : Unit => v) = fixed (run r.law.rhs) :=
    funext fun _ => funext fun d => (e d).2.1.symm
  rw [a] at t u w
  rw [b] at u
  rw [c] at w
  exact ⟨i,t,u,w⟩

/-- Closing over a telescope suffices for every instance of a computation law. -/
theorem Computed.openAt {r : Rule} (h : Computed r) (c : Checked (.ctx Γ Γ)) :
    Checked (r.law.goal Γ) := by
  obtain ⟨i,a,l,u⟩ := h
  have ax := Checked.computation r .empty
    (a.has (x := ()) .empty) (l.has (x := ()) .empty) (u.has (x := ()) .empty)
  have q : point.link Γ () [] () .nil := ⟨c,.empty,.terminal c⟩
  exact (l.sub q).sym.trans (((ax.subst (.terminal c)).conv (a.sub q)).trans (u.sub q))

theorem Equation.check {n} {v : Cases n} {r : Rule} (h : Equation point r v) :
    Computed r := verifyClosed h.ok h.closed

theorem constLaw {v : Cases n} (r : Rule) (u : ∀ {Y : Type} (F : Base Y), Checks F (fun _ => v))
    (e : ∀ d, r.law.lhs 0 = (state v).lhs d ∧ r.law.rhs 0 = (state v).rhs d ∧
      r.law.ty 0 = (state v).ty d) :
    Equation E r v := by
  refine ⟨⟨u E,?_⟩,e⟩
  intro Γ x p
  have t := (verifyClosed (r := r) (u point) e).openAt (E.valid p)
  obtain ⟨a,b,c⟩ := e Γ.length
  have q : r.law.goal Γ = Goal.tm Γ (atΓ Γ (lhs (fun _ : X => v)) x)
      (atΓ Γ (rhs (fun _ : X => v)) x) (atΓ Γ (typ (fun _ : X => v)) x) :=
    congr (congr (congrArg (Goal.tm Γ) a) b) c
  exact q ▸ t

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def bitPlan (i : Nat) : Tele 4 :=
  slot (bool ⟶ U i) fun P => slot (P ⬝ yes) fun _ => slot (P ⬝ no) fun _ =>
    slot bool fun b => endAt (P ⬝ b)

theorem bitHead (E : Base X) (i : Nat) :
    Head E (.cases i) (fun _ => bitPlan i) := by
  apply fromConst
  · let h := funSpace (bit E) (univ _ i)
    let y := mapType (bit _) h.var (trueBit _)
    let n := mapType (bit _) (h.var.pull y.drop) (falseBit _)
    let b := bit n.bind
    exact next h (next y (next n (next b (final
      (mapType (bit _) (h.var.pull (y.drop.comp (n.drop.comp b.drop))) b.var)))))
  · intro x d
    change (Symbol.cases i).schema d = (Symbol.cases i).schema 0
    simp [Symbol.schema,pi,arrow,bound,U,Write.bool,yes,no,Write.app,Write.C,Nat.add_assoc]

def choose (i : Nat) (P y n b : Term) := Write.C (.cases i) ⬝ P ⬝ y ⬝ n ⬝ b

theorem byBit (p : TermAt E a (fun _ => bool ⟶ U i))
    (y : TermAt E f (fun x => a x ⬝ yes)) (n : TermAt E g (fun x => a x ⬝ no))
    (s : TermAt E b (fun _ => bool)) :
    TermAt E (fun x => choose i (a x) (f x) (g x) (b x)) (act a b) :=
  ((((bitHead E i).app p).app y).app n).finish s

def bitCases (i : Nat) (b : Bool) :=
  each (bool ⟶ U i) fun P => each (P ⬝ yes) fun y => each (P ⬝ no) fun n =>
  let v := if b then yes else no
  claim (P ⬝ v) (choose i P y n v) (if b then y else n)

theorem bitLaw (E : Base X) (i : Nat) (b : Bool) : Equation E (.boolean i b) (bitCases i b) := by
  apply constLaw (.boolean i b)
  · intro X E
    let h := funSpace (bit E) (univ _ i)
    let y := mapType (bit _) h.var (trueBit _)
    let n := mapType (bit _) (h.var.pull y.drop) (falseBit _)
    let f := h.var.pull (y.drop.comp n.drop)
    let g := y.var.pull n.drop
    let t := n.var
    cases b
    · exact more h (more y (more n (ends (mapType (bit _) f (falseBit _))
        (byBit f g t (falseBit _)) t)))
    · exact more h (more y (more n (ends (mapType (bit _) f (trueBit _))
        (byBit f g t (trueBit _)) g)))
  · intro d
    change (boolEq i b).lhs 0 = (boolEq i b).lhs d ∧
      (boolEq i b).rhs 0 = (boolEq i b).rhs d ∧ (boolEq i b).ty 0 = (boolEq i b).ty d
    cases b <;> simp [boolEq,Write.bind,pi,arrow,lam,bound,U,Write.bool,yes,no,Write.app,Write.C,Nat.add_assoc]

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def firstCases (i j : Nat) :=
  each (U i) fun A => each (A ⟶ U j) fun B =>
  each A fun x => each (B ⬝ x) fun y =>
    let s := SumTy.mk i j A B
    claim A (s.fst (s.pair x y)) x

theorem firstLaw (E : Base X) (i j : Nat) : Equation E (.proj₁ i j) (firstCases i j) := by
  apply constLaw (.proj₁ i j)
  · intro X E
    let h := univ E i
    let k := funSpace h.var (univ _ j)
    let a : Form k.bind (Prod.snd ∘ Prod.fst) i := h.var.pull k.drop
    let b := mapType (a.wk a.drop) (k.var.pull a.drop) a.var
    let r := a.drop.comp b.drop
    let d := a.wk r
    let v := k.var.pull r
    let t := a.var.pull b.drop
    exact more h (more k (more a (more b
      (ends d (proj₁ d v (pack d v t b.var)) t))))
  · intro d
    change (leftEq i j).lhs 0 = (leftEq i j).lhs d ∧
      (leftEq i j).rhs 0 = (leftEq i j).rhs d ∧ (leftEq i j).ty 0 = (leftEq i j).ty d
    simp [leftEq,sumLaw,Write.bind,lam,pi,arrow,SumTy.fst,SumTy.pair,
      bound,Write.C,Write.app,U,Nat.add_assoc]

theorem firstBeta (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j))
    (p : TermAt E f a) (q : TermAt E g (act b f)) :
    EqAt E (fun x => (sum i j a b x).fst ((sum i j a b x).pair (f x) (g x))) f a :=
  (((((firstLaw E i j).arg h).arg k).arg p).arg q).eq

theorem imageSame (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j))
    (p : TermAt E f a) (e : EqAt E f g a) : Same E (act b f) (act b g) j :=
  applyEq h (univ _ j) k.same p e

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def secondCases (i j : Nat) :=
  each (U i) fun A => each (A ⟶ U j) fun B =>
  each A fun x => each (B ⬝ x) fun y =>
    let s := SumTy.mk i j A B
    claim (B ⬝ x) (s.snd (s.pair x y)) y

theorem secondLaw (E : Base X) (i j : Nat) : Equation E (.proj₂ i j) (secondCases i j) := by
  apply constLaw (.proj₂ i j)
  · intro X E
    let h := univ E i
    let k := funSpace h.var (univ _ j)
    let a : Form k.bind (Prod.snd ∘ Prod.fst) i := h.var.pull k.drop
    let b := mapType (a.wk a.drop) (k.var.pull a.drop) a.var
    let r := a.drop.comp b.drop
    let d := a.wk r
    let v := k.var.pull r
    let t := a.var.pull b.drop
    let p := pack d v t b.var
    let q := imageSame d v (proj₁ d v p) (firstBeta d v t b.var)
    exact more h (more k (more a (more b
      (ends (mapType d v t) ((proj₂ d v p).conv q) b.var))))
  · intro d
    change (rightEq i j).lhs 0 = (rightEq i j).lhs d ∧
      (rightEq i j).rhs 0 = (rightEq i j).rhs d ∧ (rightEq i j).ty 0 = (rightEq i j).ty d
    simp [rightEq,sumLaw,Write.bind,lam,pi,arrow,SumTy.snd,SumTy.pair,
      bound,Write.C,Write.app,U,Nat.add_assoc]

theorem secondBeta (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j))
    (p : TermAt E f a) (q : TermAt E g (act b f)) :
    EqAt E (fun x => (sum i j a b x).snd ((sum i j a b x).pair (f x) (g x))) g (act b f) :=
  (((((secondLaw E i j).arg h).arg k).arg p).arg q).eq

def etaCases (i j : Nat) :=
  each (U i) fun A => each (A ⟶ U j) fun B =>
    let s := SumTy.mk i j A B
    each s.ty fun x => claim s.ty (s.pair (s.fst x) (s.snd x)) x

theorem etaLaw (E : Base X) (i j : Nat) : Equation E (.surjective i j) (etaCases i j) := by
  apply constLaw (.surjective i j)
  · intro X E
    let h := univ E i
    let k := funSpace h.var (univ _ j)
    let a : Form k.bind (Prod.snd ∘ Prod.fst) i := h.var.pull k.drop
    let b := sumForm a k.var
    let d := a.wk b.drop
    let v := k.var.pull b.drop
    exact more h (more k (more b (ends (sumForm d v)
      (pack d v (proj₁ d v b.var) (proj₂ d v b.var)) b.var)))
  · intro d
    change (sumEta i j).lhs 0 = (sumEta i j).lhs d ∧
      (sumEta i j).rhs 0 = (sumEta i j).rhs d ∧ (sumEta i j).ty 0 = (sumEta i j).ty d
    simp [sumEta,sumLaw,Write.bind,lam,pi,arrow,SumTy.ty,SumTy.fst,SumTy.snd,SumTy.pair,
      bound,Write.C,Write.app,U,Nat.add_assoc]

def single (i : Nat) := each (unit i) fun x => claim (unit i) x (star i)

theorem unique (E : Base X) (i : Nat) : Equation E (.singleton i) (single i) := by
  apply constLaw (.singleton i)
  · intro X E
    let h := one E i
    exact more h (ends (one _ i) h.var (sole _ i))
  · intro d
    change (Write.sole i).lhs 0 = (Write.sole i).lhs d ∧
      (Write.sole i).rhs 0 = (Write.sole i).rhs d ∧ (Write.sole i).ty 0 = (Write.sole i).ty d
    simp [Write.sole,Write.bind,lam,pi,unit,star,bound,Write.C]

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def reflPlan (i : Nat) :=
  slot (U i) fun A => slot A fun x => endAt (ident i A x x)

theorem reflHead (E : Base X) (i : Nat) :
    Head E (.refl i) (fun _ => reflPlan i) := by
  apply fromConst
  · let h := univ E i
    let a : Form h.bind Prod.snd i := h.var
    exact next h (next a (final (idForm (a.wk a.drop) a.var a.var)))
  · intro x d
    change (Symbol.refl i).schema d = (Symbol.refl i).schema 0
    simp [Symbol.schema,pi,ident,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem reflexive (h : Form E a i) (s : TermAt E f a) :
    TermAt E (fun x => refl i (a x) (f x)) (fun x => ident i (a x) (f x) (f x)) :=
  ((reflHead E i).app h).finish s

def atPath (i j : Nat) (a f : Obj X) : Obj X :=
  fun x => motive i j (a x) (f x)

theorem pathMotive (h : Form E a i) (s : TermAt E f a) (j : Nat) :
    Form E (atPath i j a f) (max i (max i (j+1))) :=
  makePi h (funSpace (idForm (h.wk h.drop) (s.pull h.drop) h.var) (univ _ j))

theorem pathInstance (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E T (atPath i j a f)) (t : TermAt E g a)
    (e : TermAt E b (fun x => ident i (a x) (f x) (g x))) :
    Form E (act (act T g) b) j := by
  let d := idForm (h.wk h.drop) (s.pull h.drop) h.var
  exact mapType (idForm h s t) (applyTerm h (funSpace d (univ _ j)) p t) e

theorem pathBase (h : Form E a i) (s : TermAt E f a) (p : TermAt E T (atPath i j a f)) :
    Form E (fun x => T x ⬝ f x ⬝ refl i (a x) (f x)) j :=
  pathInstance h s p s (reflexive h s)

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def pathPlan (i j : Nat) :=
  slot (U i) fun A => slot A fun x => slot (motive i j A x) fun P =>
  slot (P ⬝ x ⬝ refl i A x) fun _ => slot A fun y => slot (ident i A x y) fun e =>
    endAt (P ⬝ y ⬝ e)

def pathApply (i j : Nat) (A x P b y e : Term) :=
  Write.C (.path i j) ⬝ A ⬝ x ⬝ P ⬝ b ⬝ y ⬝ e

theorem pathHead (E : Base X) (i j : Nat) :
    Head E (.path i j) (fun _ => pathPlan i j) := by
  apply fromConst
  · let h := univ E i
    let A : Form h.bind Prod.snd i := h.var
    let d := A.wk A.drop
    let m := pathMotive d A.var j
    let b := pathBase (d.wk m.drop) (A.var.pull m.drop) m.var
    let r := m.drop.comp b.drop
    let y := d.wk r
    let e := idForm (y.wk y.drop) (A.var.pull (r.comp y.drop)) y.var
    let l := y.drop.comp e.drop
    exact next h (next A (next m (next b (next y (next e (final
      (pathInstance (y.wk l) (A.var.pull (r.comp l)) (m.var.pull (b.drop.comp l))
        (y.var.pull e.drop) e.var)))))))
  · intro x d
    change (Symbol.path i j).schema d = (Symbol.path i j).schema 0
    simp [Symbol.schema,pathType,motive,pi,arrow,ident,refl,bound,U,Write.app,Write.C,Nat.add_assoc]

variable {u z : Obj X}

theorem path (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E T (atPath i j a f))
    (w : TermAt E u (fun x => T x ⬝ f x ⬝ refl i (a x) (f x)))
    (t : TermAt E g a) (e : TermAt E b (fun x => ident i (a x) (f x) (g x))) :
    TermAt E (fun x => pathApply i j (a x) (f x) (T x) (u x) (g x) (b x))
      (act (act T g) b) :=
  ((((((pathHead E i j).app h).app s).app p).app w).app t).finish e

def pathCases (i j : Nat) :=
  each (U i) fun A => each A fun x => each (motive i j A x) fun P =>
  each (P ⬝ x ⬝ refl i A x) fun b =>
  claim (P ⬝ x ⬝ refl i A x) (pathApply i j A x P b x (refl i A x)) b

theorem pathLaw (E : Base X) (i j : Nat) : Equation E (.transport i j) (pathCases i j) := by
  apply constLaw (.transport i j)
  · intro X E
    let h := univ E i
    let A : Form h.bind Prod.snd i := h.var
    let d := A.wk A.drop
    let m := pathMotive d A.var j
    let b := pathBase (d.wk m.drop) (A.var.pull m.drop) m.var
    let r := m.drop.comp b.drop
    let a := d.wk r
    let v := A.var.pull r
    let u := m.var.pull b.drop
    exact more h (more A (more m (more b (ends (pathBase a v u)
      (path a v u b.var v (reflexive a v)) b.var))))
  · intro d
    change (pathEq i j).lhs 0 = (pathEq i j).lhs d ∧
      (pathEq i j).rhs 0 = (pathEq i j).rhs d ∧ (pathEq i j).ty 0 = (pathEq i j).ty d
    simp [pathEq,motive,Write.bind,lam,pi,arrow,ident,refl,bound,Write.C,Write.app,U,Nat.add_assoc]

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

theorem Head.declare {n} {v : Unit → Tele n} {s : Symbol} (h : Head point s v) : Declared s := by
  obtain ⟨i,t⟩ := h.valid.form
  have e : Tele.write ∘ v = fixed s.type := funext fun x => funext (h.closed x)
  rw [e] at t
  exact ⟨i,t⟩

theorem Declared.type {s : Symbol} (h : Declared s) (c : Checked (.ctx Γ Γ)) :
    ∃ i, Checked (.ty Γ s.type i) := by
  obtain ⟨i,t⟩ := h
  exact ⟨i,t.has (x := ()) c⟩

theorem Computed.typed {r : Rule} (h : Computed r) (c : Checked (.ctx Γ Γ)) :
    ∃ i, Checked (.ty Γ (run r.law.ty) i) ∧
      Checked (.has Γ (run r.law.lhs) (run r.law.ty)) ∧
      Checked (.has Γ (run r.law.rhs) (run r.law.ty)) := by
  obtain ⟨i,t,u,v⟩ := h
  exact ⟨i,t.has (x := ()) c,u.has (x := ()) c,v.has (x := ()) c⟩

theorem Computed.natural {r : Rule} (h : Computed r)
    (c : Checked (.ctx Γ Γ)) (d : Checked (.ctx Δ Δ)) (k : Checked (.mor Γ σ Δ)) :
    ∃ i, Checked (.tm Γ ((run r.law.ty).sub σ) (run r.law.ty) (.U i)) ∧
      Checked (.tm Γ ((run r.law.lhs).sub σ) (run r.law.lhs) (run r.law.ty)) ∧
      Checked (.tm Γ ((run r.law.rhs).sub σ) (run r.law.rhs) (run r.law.ty)) := by
  obtain ⟨i,t,u,v⟩ := h
  have m : point.link Γ () Δ () σ := ⟨c,d,k⟩
  exact ⟨i,t.sub m,u.sub m,v.sub m⟩

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def ordinary : Symbol → Prop
  | .sigma .. | .pair .. | .fst .. | .snd .. | .unit .. | .star .. | .bool | .yes
  | .no | .cases .. | .eq .. | .refl .. | .path .. => True
  | _ => False

theorem ordinaryTypes (s : Symbol) (h : ordinary s) : Declared s := by
  cases s with
  | sigma i j => exact (sumHead point i j).declare
  | pair i j => exact (pairHead point i j).declare
  | fst i j => exact (fstHead point i j).declare
  | snd i j => exact (sndHead point i j).declare
  | unit i => exact ⟨i+1,univ point i⟩
  | star i => exact ⟨i,one point i⟩
  | bool => exact ⟨1,univ point 0⟩
  | yes | no => exact ⟨0,bit point⟩
  | cases i => exact (bitHead point i).declare
  | eq i => exact (eqHead point i).declare
  | refl i => exact (reflHead point i).declare
  | path i j => exact (pathHead point i j).declare
  | _ => exact False.elim h

def baseCase : Rule → Prop
  | .proj₁ .. | .proj₂ .. | .surjective .. | .singleton .. | .boolean .. | .transport .. => True
  | _ => False

theorem ordinaryLaws (r : Rule) (h : baseCase r) : Computed r := by
  cases r with
  | proj₁ i j => exact (firstLaw point i j).check
  | proj₂ i j => exact (secondLaw point i j).check
  | surjective i j => exact (etaLaw point i j).check
  | singleton i => exact (unique point i).check
  | boolean i b => exact (bitLaw point i b).check
  | transport i j => exact (pathLaw point i j).check
  | _ => exact False.elim h

end Script

end IIR.Audited
