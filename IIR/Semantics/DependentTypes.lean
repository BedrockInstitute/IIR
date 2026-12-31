module

public import IIR.Semantics.Substitutions

@[expose] public section

set_option autoImplicit false

/-! Criteria for Π-formation and introduction at each finite level. Once the function
is known to be valid, application and η require no further identification of its
universe level. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

def PiForm (V : Space A) (i j : Nat) :=
  ∀ a b c d, V.Q (V.univ i) a b →
    (∀ x y, V.Q a x y → V.has (some (V.univ j)) (V.ap c x) (V.ap d y)) →
    V.Q (V.univ (max i j)) (V.product a c) (V.product b d)

def PiIntro (V : Space A) (l : Nat) :=
  ∀ a b f g, V.Q (V.univ l) (V.product a b) (V.product a b) →
    (∀ x y, V.Q a x y → V.has (V.ap b x) (V.ap f x) (V.ap g y)) →
    V.Q (V.product a b) f g

theorem rel_pi (rule : V.PiForm i j)
    (p : V.Equal Γ a a' (.U i)) (q : V.Equal (a :: Γ) b b' (.U j)) :
    V.Rel Γ (.pi a b) (.pi a' b') (.U (max i j)) := by
  intro r s l
  have e := p.1 l
  rw [Language.level] at e
  obtain ⟨d,h,c,u,m,n,o⟩ := e
  obtain rfl := Option.some.inj h
  rw [Language.level,Language.prod V.exactApp,Language.prod V.exactApp,m,n]
  apply (V.has_ok).mpr
  apply rule _ _ _ _ o
  intro x y t
  have w := type_eq p.left l
  have v := q.1 (extend l w (by rw [m]; exact V.has_ok.mpr t))
  rw [Language.level] at v
  rw [Machine.Exact.curried V.exactApp,Machine.Exact.curried V.exactApp]
  exact v

theorem form (rule : V.PiForm i j)
    (p : V.Equal Γ a a' (.U i)) (q : V.Equal (a :: Γ) b b' (.U j)) :
    V.Equal Γ (.pi a b) (.pi a' b') (.U (max i j)) :=
  ⟨rel_pi rule p q,rel_pi rule p.reverse
    (change_ctx (longer (show V.EqCtx Γ Γ from rfl) p) q.reverse)⟩

theorem function (h : V.Rel Γ f g (.pi a b)) (l : V.Env Γ r s) :
    ∃ c x y, V.eval a r = some c ∧ V.eval f r = some x ∧ V.eval g s = some y ∧
      V.Q (V.product c (V.curry (V.compile b) r)) x y := by
  obtain ⟨k,p,x,y,m,n,o⟩ := h l
  rw [Language.prod V.exactApp,Option.map_eq_some_iff] at p
  obtain ⟨c,j,rfl⟩ := p
  exact ⟨c,x,y,j,m,n,o⟩

end Space

end IIR

/-! Π-formation supports abstraction. Both ordinary application and application to the
last variable use the actual fibre. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

theorem rel_lam (rule : V.PiForm i j) (intro : V.PiIntro (max i j))
    (p : V.Equal Γ a a (.U i)) (q : V.Equal (a :: Γ) b b (.U j))
    (z : V.Rel (a :: Γ) t u b) : V.Rel Γ (.lam t) (.lam u) (.pi a b) := by
  intro r s h
  have v := (form rule p q).1 (first h)
  obtain ⟨c,m⟩ := found (p.1 h)
  rw [Language.level,Language.prod V.exactApp,m] at v
  rw [Language.prod V.exactApp,m,Language.abs,Language.abs]
  apply V.has_ok.mpr
  apply intro _ _ _ _ (V.has_ok.mp v)
  intro x y l
  rw [Machine.Exact.curried V.exactApp,Machine.Exact.curried V.exactApp,
    Machine.Exact.curried V.exactApp]
  exact z (extend h (type_eq p h) (by rw [m]; exact V.has_ok.mpr l))

theorem abstract (rule : V.PiForm i j) (intro : V.PiIntro (max i j))
    (p : V.Equal Γ a a (.U i)) (q : V.Equal (a :: Γ) b b (.U j))
    (z : V.Equal (a :: Γ) t u b) : V.Equal Γ (.lam t) (.lam u) (.pi a b) :=
  ⟨rel_lam rule intro p q z.1,rel_lam rule intro p q z.2⟩

theorem rel_app (p : V.Rel Γ f g (.pi a b)) (v : V.Rel Γ t u a) :
    V.Rel Γ (.app f t) (.app g u) (b.instantiate t) := by
  intro r s h
  obtain ⟨c,x,y,m,i,j,l⟩ := function p h
  have k := v h
  rw [m] at k
  obtain ⟨d,n,z,w,q,r',e⟩ := k
  obtain rfl := Option.some.inj n
  rw [Language.instantiate V.exactApp _ q,Language.app V.exactApp,Language.app V.exactApp,
    i,j,q,r']
  obtain ⟨u,b',g⟩ := V.act l e
  rw [Machine.Exact.curried V.exactApp] at b'
  exact ⟨u,b',g⟩

theorem application (p : V.Equal Γ f g (.pi a b)) (h : V.Equal Γ t u a) :
    V.Equal Γ (.app f t) (.app g u) (b.instantiate t) := by
  refine ⟨rel_app p.1 h.1,?_⟩
  intro r s l
  exact chain (flip (rel_app p.1 h.1 (first l))) (rel_app p.left.1 h.left.1 l)

theorem rel_last (p : V.Rel Γ f g (.pi a b)) :
    V.Rel (a :: Γ) f.applyLast g.applyLast b := by
  intro r s h
  rw [Env] at h
  obtain ⟨r,x,s,y,rfl,rfl,l,_,w⟩ := h
  rw [Language.applied V.exactApp,Language.applied V.exactApp]
  obtain ⟨c,fx,gy,ar,fr,gs,fg⟩ := function p l
  rw [ar] at w
  rw [fr,gs]
  obtain ⟨k,a',q⟩ := V.act fg (V.has_ok.mp w)
  rw [Machine.Exact.curried V.exactApp] at a'
  exact ⟨k,a',q⟩

theorem applyLast (p : V.Equal Γ f g (.pi a b)) :
    V.Equal (a :: Γ) f.applyLast g.applyLast b := ⟨rel_last p.1,rel_last p.2⟩

theorem beta (p : V.Equal Γ a a (.U i)) (z : V.Equal (a :: Γ) t t b)
    (q : V.Equal Γ u u a) :
    V.Equal Γ (.app (.lam t) u) (t.instantiate u) (b.instantiate u) := by
  apply same_value
  · apply unit
    intro r s h
    have w := q.1 h
    obtain ⟨x,m⟩ := found w
    obtain ⟨y,n⟩ := found (flip w)
    rw [m,n] at w
    rw [Language.instantiate V.exactApp _ m,Language.instantiate V.exactApp _ m,
      Language.instantiate V.exactApp _ n]
    exact z.1 (extend h (type_eq p h) w)
  · intro r h
    obtain ⟨x,m⟩ := found (q.1 h)
    exact Language.beta V.exactApp _ m

theorem unlam (z : V.Equal (a :: Γ) t t b) :
    V.Equal (a :: Γ) (Expr.lam t).applyLast t b := by
  apply same_value z
  intro r h
  rw [Env] at h
  obtain ⟨r,x,_,_,rfl,_⟩ := h
  exact Language.unlam V.exactApp _ _ _

end Space

end IIR

/-! Function extensionality is used only in the realisability relation. The closures
before and after substitution may have different program codes. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

theorem pointwise (p : V.Equal Γ f f (.pi a b))
    (k : ∀ r x, V.Env Γ r r → V.eval f r = some x →
      ∃ y, V.eval g r = some y ∧ ∀ w, V.ap y w = V.ap x w) :
    V.Equal Γ g f (.pi a b) := by
  constructor
  · intro r s l
    obtain ⟨c,x,y,m,i,j,z⟩ := function p.1 l
    obtain ⟨u,e,q⟩ := k _ _ (first l) i
    rw [Language.prod V.exactApp,m,e,j]
    exact V.has_ok.mpr (V.ext z (fun w _ => q w) (fun _ _ => rfl))
  · intro r s l
    obtain ⟨c,x,y,m,i,j,z⟩ := function p.1 l
    obtain ⟨u,e,q⟩ := k _ _ (second l) j
    rw [Language.prod V.exactApp,m,i,e]
    exact V.has_ok.mpr (V.ext z (fun _ _ => rfl) (fun w _ => q w))

theorem eta (p : V.Equal Γ f f (.pi a b)) :
    V.Equal Γ (.lam f.applyLast) f (.pi a b) := by
  apply pointwise p
  intro r x _ h
  refine ⟨_,V.abs _ _,?_⟩
  intro w
  rw [Machine.Exact.curried V.exactApp]
  change V.eval f.applyLast (V.pair r w) = _
  rw [Language.applied V.exactApp,h]
  rfl

theorem appSub (p : V.Equal Δ f f (.pi a b)) (h : V.Equal Δ t t a)
    (k : V.Sends Γ σ σ Δ) :
    V.Equal Γ (.sub (.app f t) σ) (.app (f.sub σ) (t.sub σ)) ((b.instantiate t).sub σ) := by
  apply Equal.reverse
  apply same_value (replace (application p h) k)
  intro r l
  obtain ⟨x,_,m,_⟩ := k l
  rw [Language.app V.exactApp,Language.subAt V.exactApp _ m,Language.subAt V.exactApp _ m,
    Language.subAt V.exactApp _ m,Language.app V.exactApp]

theorem lamSub (p : V.Equal Δ (.lam t) (.lam t) (.pi a b)) (k : V.Sends Γ σ σ Δ) :
    V.Equal Γ (.sub (.lam t) σ) (.lam (t.sub σ.lift)) (.sub (.pi a b) σ) := by
  have ap (r x : A) (e : V.send σ r = some x) (w : A) :
      V.ap (V.curry (V.compile (t.sub σ.lift)) r) w =
        V.ap (V.curry (V.compile t) x) w := by
    rw [Machine.Exact.curried V.exactApp,Machine.Exact.curried V.exactApp]
    exact Language.subAt V.exactApp _ (Language.raised V.exactApp e w)
  constructor
  · intro r s l
    obtain ⟨x,y,m,n,o⟩ := k l
    obtain ⟨c,u,v,e,i,j,z⟩ := function p.1 o
    rw [Language.abs] at j
    obtain rfl := Option.some.inj j
    rw [Language.subAt V.exactApp _ m,Language.subAt V.exactApp _ m,V.abs _ s,
      Language.prod V.exactApp,e,i]
    exact V.has_ok.mpr (V.ext z (fun _ _ => rfl) (fun w _ => ap s y n w))
  · intro r s l
    obtain ⟨x,y,m,n,o⟩ := k l
    obtain ⟨c,u,v,e,i,j,z⟩ := function p.1 o
    rw [Language.abs] at i
    obtain rfl := Option.some.inj i
    rw [Language.subAt V.exactApp _ m,Language.abs,Language.subAt V.exactApp _ n,
      Language.prod V.exactApp,e,j]
    exact V.has_ok.mpr (V.ext z (fun w _ => ap r x m w) (fun _ _ => rfl))

end Space

end IIR

/-! Substitution laws for universes and Π-types. Check the two fibre programs
pointwise using the extended substitution. -/
namespace IIR

namespace Space
variable {A : Type} {V : Space A}
variable {Γ Δ Θ Ξ : Ctx} {t u v a b a' b' f g : Expr} {σ τ θ ρ : Sub}
variable {r s x y : A} {i j : Nat}

theorem atUniverse (e : V.Rel Γ t u (.U i)) : V.Equal Γ t u (.U i) := by
  refine ⟨e,?_⟩
  intro r s h
  have q := flip (e (reverse h))
  rw [Language.level] at *
  exact q

theorem piSub (rule : V.PiForm i j)
    (p : V.Equal Δ a a (.U i)) (q : V.Equal (a :: Δ) b b (.U j)) (k : V.Sends Γ σ σ Δ) :
    V.Equal Γ (.sub (.pi a b) σ) (.pi (a.sub σ) (b.sub σ.lift)) (.U (max i j)) := by
  apply atUniverse
  intro r s l
  obtain ⟨x,y,m,n,o⟩ := k l
  have e := p.1 o
  rw [Language.level] at e
  obtain ⟨d,h,c,u,v,w,z⟩ := e
  obtain rfl := Option.some.inj h
  rw [Language.level,Language.subAt V.exactApp _ m,Language.prod V.exactApp,
    Language.prod V.exactApp,Language.subAt V.exactApp _ n,v,w]
  apply V.has_ok.mpr
  apply rule _ _ _ _ z
  intro i' j' g
  have d' := q.1 (extend o (type_eq p o) (by rw [v]; exact V.has_ok.mpr g))
  rw [Language.level] at d'
  rw [Machine.Exact.curried V.exactApp,Machine.Exact.curried V.exactApp]
  change V.has _ (V.eval b _) (V.eval (b.sub σ.lift) _)
  rw [Language.subAt V.exactApp _ (Language.raised V.exactApp n j')]
  exact d'

theorem university (h : V.Q (V.univ (i+1)) (V.univ i) (V.univ i)) :
    V.Equal Γ (.U i) (.U i) (.U (i+1)) := by
  apply unit
  intro r s _
  rw [Language.level,Language.level,Language.level]
  exact V.has_ok.mpr h

theorem univSub (h : V.Q (V.univ (i+1)) (V.univ i) (V.univ i))
    (k : V.Sends Γ σ σ Δ) : V.Equal Γ (.sub (.U i) σ) (.U i) (.U (i+1)) := by
  apply same_value (university h)
  intro r l
  obtain ⟨_,_,m,_⟩ := k l
  rw [Language.subAt V.exactApp _ m,Language.level,Language.level]

theorem constSub {c : Symbol} (p : V.Equal Γ (.const c) (.const c) c.type)
    (k : V.Sends Γ σ σ Δ) : V.Equal Γ (.sub (.const c) σ) (.const c) c.type := by
  apply same_value p
  intro r l
  obtain ⟨_,_,m,_⟩ := k l
  rw [Language.subAt V.exactApp _ m,Language.decl,Language.decl]

end Space

end IIR

/-! Each standard derivation uses only finitely many levels. Specify the conditions to
check up to a given height. -/
namespace IIR

def Levels.top (r : Levels) := max r.data r.sig

def Symbol.cut : Symbol → Nat
  | .sigma i j | .pair i j | .fst i j | .snd i j | .path i j => max i j + 2
  | .unit i | .star i | .cases i | .eq i | .refl i => i + 2
  | .bool | .yes | .no => 2
  | .sig r | .stop r | .arg r | .recField r | .fam r | .intro r | .out r => r.top + 2
  | .fold r l | .elim r l => max r.top l + 2

def Rule.cut : Rule → Nat
  | .proj₁ i j | .proj₂ i j | .surjective i j | .transport i j => max i j + 2
  | .singleton i | .boolean i _ => i + 2
  | .stop r l | .arg r l | .recField r l | .elim r l => max r.top l + 2
  | .out r => r.top + 2

namespace Space
variable {A : Type}

/-- Require the laws for constants and equations only up to n. Soundness of general
judgements is proved separately. -/
structure Laws (V : Space A) (n : Nat) : Prop where
  levels : ∀ i, i+1 ≤ n → V.Q (V.univ (i+1)) (V.univ i) (V.univ i)
  products : ∀ i j, max i j ≤ n → V.PiForm i j
  functions : ∀ i, i ≤ n → V.PiIntro i
  symbols : ∀ s : Symbol, s.cut ≤ n → ∀ Γ, V.Equal Γ (.const s) (.const s) s.type
  equations : ∀ r : Rule, r.cut ≤ n → ∀ Γ, V.trueAt (r.law.goal Γ)

def Valid (g : Goal) := ∃ n, ∀ {A : Type} (V : Space A) {m : Nat},
  n ≤ m → V.Laws m → V.trueAt g

variable {g h k : Goal}

theorem Valid.one (p : Valid g)
    (f : ∀ {A : Type} (V : Space A), V.trueAt g → V.trueAt h) : Valid h := by
  obtain ⟨n,e⟩ := p
  exact ⟨n,fun V _ z w => f V (e V z w)⟩

theorem Valid.two (p : Valid g) (q : Valid h)
    (f : ∀ {A : Type} (V : Space A), V.trueAt g → V.trueAt h → V.trueAt k) : Valid k := by
  obtain ⟨n,e⟩ := p
  obtain ⟨m,b⟩ := q
  exact ⟨max n m,fun V _ z w => f V (e V (by omega) w) (b V (by omega) w)⟩

theorem Valid.three {d} (p : Valid g) (q : Valid h) (r : Valid k)
    (f : ∀ {A : Type} (V : Space A), V.trueAt g → V.trueAt h → V.trueAt k → V.trueAt d) :
    Valid d := by
  obtain ⟨n,e⟩ := p
  obtain ⟨m,b⟩ := q
  obtain ⟨l,c⟩ := r
  exact ⟨max (max n m) l,fun V _ z w =>
    f V (e V (by omega) w) (b V (by omega) w) (c V (by omega) w)⟩

theorem Valid.four {d e} (p : Valid g) (q : Valid h) (r : Valid k) (s : Valid d)
    (f : ∀ {A : Type} (V : Space A), V.trueAt g → V.trueAt h →
      V.trueAt k → V.trueAt d → V.trueAt e) : Valid e := by
  obtain ⟨n,x⟩ := p
  obtain ⟨m,b⟩ := q
  obtain ⟨l,c⟩ := r
  obtain ⟨u,z⟩ := s
  exact ⟨max (max n m) (max l u),fun V _ v w =>
    f V (x V (by omega) w) (b V (by omega) w) (c V (by omega) w) (z V (by omega) w)⟩

end Space

end IIR
