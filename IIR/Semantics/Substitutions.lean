module

public import IIR.Semantics.Machines

@[expose] public section

set_option autoImplicit false

/-! The partial equivalence relation on environments checks the domain on each side
entry by entry. Relatedness is symmetric and transitive. -/
namespace IIR

namespace Space
variable {A : Type} (V : Space A)

def Env : Ctx → A → A → Prop
  | [],r,s => r = V.zero ∧ s = V.zero
  | a::Γ,r,s => ∃ p x q y, r = V.pair p x ∧ s = V.pair q y ∧ Env Γ p q ∧
      V.has (V.eval a p) = V.has (V.eval a q) ∧ V.has (V.eval a p) (some x) (some y)

variable {V} {Γ : Ctx} {a : Expr} {r s t x y : A}

theorem extend (g : V.Env Γ r s) (e : V.has (V.eval a r) = V.has (V.eval a s))
    (b : V.has (V.eval a r) (some x) (some y)) :
    V.Env (a :: Γ) (V.pair r x) (V.pair s y) := by
  rw [Env]
  exact ⟨r,x,s,y,rfl,rfl,g,e,b⟩

theorem reverse (g : V.Env Γ r s) : V.Env Γ s r := by
  induction Γ generalizing r s with
  | nil => rw [Env] at g ⊢; exact g.symm
  | cons a Γ ih =>
    rw [Env] at g
    obtain ⟨r,x,s,y,rfl,rfl,h,j,b⟩ := g
    exact extend (ih h) j.symm (j ▸ flip b)

theorem follow (g : V.Env Γ r s) (h : V.Env Γ s t) : V.Env Γ r t := by
  induction Γ generalizing r s t with
  | nil => rw [Env] at g h ⊢; exact ⟨g.1,h.2⟩
  | cons a Γ ih =>
    rw [Env] at g h
    obtain ⟨p,x,q,y,rfl,rfl,l,u,i⟩ := g
    obtain ⟨j,z,k,w,e,rfl,m,v,b⟩ := h
    obtain ⟨rfl,rfl⟩ := V.toMachine.pair_inj e
    exact extend (ih l m) (u.trans v) (chain i (u.symm ▸ b))

theorem first (g : V.Env Γ r s) : V.Env Γ r r := follow g (reverse g)
theorem second (g : V.Env Γ r s) : V.Env Γ s s := follow (reverse g) g

end Space

end IIR

/-! Interpret the two types separately in the same environment and compare terms
across two related environments. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

def EqCtx (V : Space A) (Γ Δ : Ctx) := V.Env Γ = V.Env Δ
def Sends (V : Space A) (Γ : Ctx) (σ τ : Sub) (Δ : Ctx) :=
  ∀ ⦃r s⦄, V.Env Γ r s → LiftRel (V.Env Δ) (V.send σ r) (V.send τ s)
def Rel (V : Space A) (Γ : Ctx) (t u a : Expr) :=
  ∀ ⦃r s⦄, V.Env Γ r s → V.has (V.eval a r) (V.eval t r) (V.eval u s)
def Equal (V : Space A) (Γ : Ctx) (t u a : Expr) :=
  V.Rel Γ t u a ∧ V.Rel Γ u t a

def trueAt (V : Space A) : Goal → Prop
  | .ctx Γ Δ => V.EqCtx Γ Δ
  | .sub Γ σ τ Δ => V.Sends Γ σ τ Δ
  | .tm Γ t u a => V.Equal Γ t u a

theorem Equal.reverse (e : V.Equal Γ t u a) : V.Equal Γ u t a := e.symm

theorem Rel.trans (e : V.Rel Γ t u a) (v : V.Rel Γ u b a) : V.Rel Γ t b a :=
  fun _ _ h => chain (e (first h)) (v h)

theorem Equal.trans (e : V.Equal Γ t u a) (q : V.Equal Γ u v a) :
    V.Equal Γ t v a :=
  ⟨e.1.trans q.1,q.2.trans e.2⟩

theorem Equal.left (e : V.Equal Γ t u a) : V.Equal Γ t t a := e.trans e.reverse

theorem type_eq (v : V.Equal Γ a b (.U i)) (w : V.Env Γ r s) :
    V.has (V.eval a r) = V.has (V.eval b s) := by
  have h := v.1 w
  rw [Language.level] at h
  exact agree h

theorem unit (v : V.Rel Γ t t a) : V.Equal Γ t t a := ⟨v,v⟩

theorem sends_rev (e : V.Sends Γ σ τ Δ) : V.Sends Γ τ σ Δ := by
  intro r s h
  obtain ⟨x,y,f,g,v⟩ := e (reverse h)
  exact ⟨y,x,g,f,reverse v⟩

theorem sends_chain (e : V.Sends Γ σ τ Δ) (v : V.Sends Γ τ θ Δ) :
    V.Sends Γ σ θ Δ := by
  intro r s h
  obtain ⟨x,y,f,g,u⟩ := e (first h)
  obtain ⟨z,w,j,l,k⟩ := v h
  obtain rfl := Option.some.inj (g.symm.trans j)
  exact ⟨x,w,f,l,follow u k⟩

theorem convert (h : V.Equal Γ t u a) (v : V.Equal Γ a b (.U i)) :
    V.Equal Γ t u b :=
  ⟨fun _ _ p => type_eq v (first p) ▸ h.1 p,fun _ _ p => type_eq v (first p) ▸ h.2 p⟩

end Space

end IIR

/-! Change of context and type. Equality of contexts extends to all subsequent
dependent terms. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

theorem same_value (h : V.Equal Γ t t a)
    (p : ∀ r, V.Env Γ r r → V.eval u r = V.eval t r) : V.Equal Γ u t a := by
  constructor
  · intro r s g
    rw [p _ (first g)]
    exact h.1 g
  · intro r s g
    rw [p _ (second g)]
    exact h.2 g

theorem same_sub (h : V.Sends Γ σ σ Δ)
    (p : ∀ r, V.Env Γ r r → V.send τ r = V.send σ r) : V.Sends Γ τ σ Δ := by
  intro r s g
  rw [p _ (first g)]
  exact h g

theorem longer (v : V.EqCtx Γ Δ) (h : V.Equal Γ a b (.U i)) :
    V.EqCtx (a :: Γ) (b :: Δ) := by
  funext r s
  unfold EqCtx at v
  rw [Env,Env,← v]
  apply propext
  refine exists_congr fun x => exists_congr fun _ => exists_congr fun y =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun xy => ?_
  rw [← type_eq h (first xy),← type_eq h (second xy)]

theorem change_sub (g : V.EqCtx Γ Δ) (h : V.EqCtx Θ Ξ) (t : V.Sends Γ σ τ Θ) :
    V.Sends Δ σ τ Ξ := by
  unfold EqCtx at g h
  unfold Sends
  rw [← h,← g]
  exact t

theorem change_ctx (g : V.EqCtx Γ Δ) (h : V.Equal Γ t u a) : V.Equal Δ t u a := by
  unfold EqCtx at g
  unfold Equal Rel
  rw [← g]
  exact h

end Space

end IIR

/-! Substitutions form a category with the empty context as terminal object. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

theorem terminal (V : Space A) (Γ : Ctx) : V.Sends Γ .nil .nil [] := by
  intro r s _
  rw [Language.nil,Language.nil,lifted,Env]
  exact ⟨rfl,rfl⟩

theorem unique (h : V.Sends Γ σ σ []) : V.Sends Γ σ .nil [] := by
  apply same_sub (terminal ..)
  intro r g
  obtain ⟨x,y,t,_,v⟩ := h g
  rw [Env] at v
  rw [t,v.1,Language.nil]

theorem id (V : Space A) (Γ : Ctx) : V.Sends Γ .id .id Γ := by
  intro r s h
  rw [Language.ident,Language.ident,lifted]
  exact h

theorem comp (p : V.Sends Δ σ τ Θ) (q : V.Sends Γ ρ θ Δ) :
    V.Sends Γ (.comp σ ρ) (.comp τ θ) Θ := by
  intro r s h
  obtain ⟨x,y,i,j,v⟩ := q h
  rw [Language.comp V.exactApp,Language.comp V.exactApp,i,j]
  exact p v

theorem leftId (p : V.Sends Γ σ σ Δ) : V.Sends Γ (.comp .id σ) σ Δ := by
  apply same_sub p
  intro r h
  obtain ⟨x,_,i,_,_⟩ := p h
  rw [Language.comp V.exactApp,i]
  exact V.ident _

theorem rightId (p : V.Sends Γ σ σ Δ) : V.Sends Γ (.comp σ .id) σ Δ := by
  apply same_sub p
  intro r _
  rw [Language.comp V.exactApp,Language.ident]
  rfl

theorem assoc (p : V.Sends Θ σ σ Ξ) (q : V.Sends Δ τ τ Θ) (u : V.Sends Γ ρ ρ Δ) :
    V.Sends Γ (.comp (.comp σ τ) ρ) (.comp σ (.comp τ ρ)) Ξ := by
  apply same_sub (comp p (comp q u))
  intro r h
  obtain ⟨x,_,i,_,_⟩ := u h
  simp only [Language.comp V.exactApp,i,Option.bind_some]

theorem projection (V : Space A) (Γ : Ctx) (a : Expr) :
    V.Sends (a :: Γ) .p .p Γ := by
  intro r s h
  rw [Env] at h
  obtain ⟨p,x,q,y,rfl,rfl,f,_⟩ := h
  rw [Language.proj,Language.proj,lifted]
  exact f

theorem latest (V : Space A) (Γ : Ctx) (a : Expr) :
    V.Equal (a :: Γ) .q .q a.wk := by
  apply unit
  intro r s h
  rw [Env] at h
  obtain ⟨p,x,q,y,rfl,rfl,_,_,g⟩ := h
  rw [Language.last,Language.last,Language.weak V.exactApp]
  exact g

end Space

end IIR

/-! Pairing of substitutions, the two projections and their naturality laws. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

theorem snoc (p : V.Equal Δ a a (.U i)) (q : V.Sends Γ σ τ Δ)
    (g : V.Equal Γ t u (a.sub σ)) :
    V.Sends Γ (.snoc σ t) (.snoc τ u) (a :: Δ) := by
  intro r s h
  obtain ⟨x,y,i,j,l⟩ := q h
  have v := g.1 h
  rw [Language.subAt V.exactApp _ i] at v
  obtain ⟨b,c,d,e,f,w,m⟩ := v
  rw [Language.snoc V.exactApp,Language.snoc V.exactApp,i,j,f,w]
  exact lifted.mpr (extend l (type_eq p l) ⟨b,c,d,e,rfl,rfl,m⟩)

theorem takeFirst (p : V.Sends Γ σ σ Δ) (g : V.Equal Γ t t a) :
    V.Sends Γ (.comp .p (.snoc σ t)) σ Δ := by
  apply same_sub p
  intro r h
  obtain ⟨x,_,i,_⟩ := p h
  obtain ⟨y,j⟩ := found (g.1 h)
  rw [Language.comp V.exactApp,Language.snoc V.exactApp,i,j]
  exact V.proj ..

theorem takeLast (p : V.Sends Γ σ σ Δ) (g : V.Equal Γ t t a) :
    V.Equal Γ (.sub .q (.snoc σ t)) t a := by
  apply same_value g
  intro r h
  obtain ⟨x,_,i,_⟩ := p h
  obtain ⟨y,j⟩ := found (g.1 h)
  rw [Language.subst V.exactApp,Language.snoc V.exactApp,i,j]
  exact V.last ..

theorem snocComp (p : V.Equal Θ a a (.U i)) (q : V.Sends Δ σ σ Θ)
    (g : V.Equal Δ t t (a.sub σ)) (o : V.Sends Γ τ τ Δ) :
    V.Sends Γ (.comp (.snoc σ t) τ) (.snoc (.comp σ τ) (t.sub τ)) (a :: Θ) := by
  apply sends_rev
  apply same_sub (comp (snoc p q g) o)
  intro r h
  obtain ⟨x,_,i,_⟩ := o h
  simp only [Language.comp V.exactApp,Language.snoc V.exactApp,
    Language.subst V.exactApp,i,Option.bind_some]

theorem snocId (V : Space A) (Γ : Ctx) (a : Expr) :
    V.Sends (a :: Γ) (.snoc .p .q) .id (a :: Γ) := by
  apply same_sub (id ..)
  intro r h
  rw [Env] at h
  obtain ⟨p,x,q,y,rfl,_⟩ := h
  rw [Language.snoc V.exactApp,Language.proj,Language.last,Language.ident]
  rfl

end Space

end IIR

/-! Substitution on terms preserves judgemental equality, identities and composition.
It acts on types in the same way since they are terms of a universe. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

theorem replace (h : V.Equal Δ t u a) (g : V.Sends Γ σ τ Δ) :
    V.Equal Γ (t.sub σ) (u.sub τ) (a.sub σ) := by
  constructor
  · intro r s l
    obtain ⟨x,y,i,j,p⟩ := g l
    rw [Language.subAt V.exactApp _ i,Language.subAt V.exactApp _ i,
      Language.subAt V.exactApp _ j]
    exact h.1 p
  · intro r s l
    obtain ⟨x,y,i,j,p⟩ := sends_rev g l
    obtain ⟨z,w,m,n,v⟩ := g (first l)
    obtain rfl := Option.some.inj (n.symm.trans i)
    rw [Language.subAt V.exactApp _ m,Language.subAt V.exactApp _ i,
      Language.subAt V.exactApp _ j]
    exact chain (flip (h.1 v)) (h.left.1 (follow v p))

theorem substId (h : V.Equal Γ t t a) : V.Equal Γ (t.sub .id) t a :=
  same_value h (fun _ _ => Language.subAt V.exactApp _ (V.ident _))

theorem substComp (p : V.Equal Θ t t a) (q : V.Sends Δ σ σ Θ) (g : V.Sends Γ τ τ Δ) :
    V.Equal Γ ((t.sub σ).sub τ) (t.sub (.comp σ τ)) (a.sub (.comp σ τ)) := by
  apply same_value (replace p (comp q g))
  intro r h
  obtain ⟨x,_,i,_⟩ := g h
  simp only [Language.subst V.exactApp,Language.comp V.exactApp,i,Option.bind_some]

end Space

end IIR
