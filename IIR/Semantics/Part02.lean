import IIR.Semantics.Part01

set_option autoImplicit false

section
/-! Π 的形成支撑抽象。函数应用与末位应用都使用实际的纤维。 -/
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

end

section
/-! 函数外延仅在实现关系中使用。代入前后的闭包无需具有相同的程序码。 -/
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

end

section
/-! 宇宙与 Π 的代入法则。两侧纤维程序用真实的延长代入逐点核对。 -/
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

end

section
/-! 标准推导只逐次用到有限个层号。这里规定某个给定高度上实际要验证的条件。 -/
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

/-- 只对截至 n 的常项和方程提出要求。没有关于一般判断可靠性的字段。 -/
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

end

section
/-! 在每一个满足所需有限层规则的实现中，推导给出两端实际求值及其相关性。 -/
namespace IIR

open Space

theorem Deriv.sound {g : Goal} (h : Deriv g) : Valid g := by
  induction h with
  | empty => exact ⟨0,fun _ _ _ _ => rfl⟩
  | extend _ _ p q => exact p.two q fun _ => Space.longer
  | symCtx _ p => exact p.one fun _ => Eq.symm
  | transCtx _ _ p q => exact p.two q fun _ => Eq.trans
  | symSub _ p => exact p.one fun _ => Space.sends_rev
  | transSub _ _ p q => exact p.two q fun _ => Space.sends_chain
  | sym _ p => exact p.one fun _ => Space.Equal.reverse
  | trans _ _ p q => exact p.two q fun _ => Space.Equal.trans
  | convSub _ _ _ p q r => exact p.three q r fun _ => Space.change_sub
  | convCtx _ _ p q => exact p.two q fun _ => Space.change_ctx
  | conv _ _ p q => exact p.two q fun _ => Space.convert
  | terminal => exact ⟨0,fun V _ _ _ => V.terminal _⟩
  | unique _ p => exact p.one fun _ => Space.unique
  | identity => exact ⟨0,fun V _ _ _ => V.id _⟩
  | comp _ _ p q => exact p.two q fun _ => Space.comp
  | leftId _ p => exact p.one fun _ => Space.leftId
  | rightId _ p => exact p.one fun _ => Space.rightId
  | assoc _ _ _ p q r => exact p.three q r fun _ => Space.assoc
  | wk => exact ⟨0,fun V _ _ _ => V.projection _ _⟩
  | last => exact ⟨0,fun V _ _ _ => V.latest _ _⟩
  | snoc _ _ _ p q r => exact p.three q r fun _ => Space.snoc
  | first _ _ _ _ q r => exact q.two r fun _ => Space.takeFirst
  | second _ _ _ _ q r => exact q.two r fun _ => Space.takeLast
  | snocComp _ _ _ _ p q r s => exact p.four q r s fun _ => Space.snocComp
  | snocId => exact ⟨0,fun V _ _ _ => V.snocId _ _⟩
  | subst _ _ p q => exact p.two q fun _ => Space.replace
  | substId _ p => exact p.one fun _ => Space.substId
  | substComp _ _ _ p q r => exact p.three q r fun _ => Space.substComp
  | app _ _ p q => exact p.two q fun _ => Space.application
  | applyLast _ p => exact p.one fun _ => Space.applyLast
  | beta _ _ _ _ p _ r s => exact p.three r s fun _ => Space.beta
  | eta _ p => exact p.one fun _ => Space.eta
  | unlam _ _ _ _ _ r => exact r.one fun _ => Space.unlam
  | appSub _ _ _ p q r => exact p.three q r fun _ => Space.appSub
  | univ i => exact ⟨i+1,fun _ _ e w => university (w.levels i e)⟩
  | univSub i _ p =>
    obtain ⟨a,p⟩ := p
    exact ⟨max a (i+1),fun V _ e w =>
      Space.univSub (w.levels i (by omega)) (p V (by omega) w)⟩
  | declared s => exact ⟨s.cut,fun _ _ e w => w.symbols s e _⟩
  | constSub s _ p =>
    obtain ⟨a,p⟩ := p
    exact ⟨max a s.cut,fun V _ e w =>
      Space.constSub (w.symbols s (by omega) _) (p V (by omega) w)⟩
  | computation r => exact ⟨r.cut,fun _ _ e w => w.equations r e _⟩
  | @pi _ _ _ _ _ i j _ _ p q =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    exact ⟨max a (max b (max i j)),fun V _ e w =>
      form (w.products i j (by omega))
        (p V (by omega) w) (q V (by omega) w)⟩
  | @piSub _ _ _ _ i j _ _ _ _ p q r =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    exact ⟨max a (max b (max c (max i j))),fun V _ e w =>
      Space.piSub (w.products i j (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)⟩
  | @lam _ _ _ i j _ _ _ _ _ p q r =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    exact ⟨max a (max b (max c (max i j))),fun V _ e w =>
      Space.abstract (w.products i j (by omega)) (w.functions _ (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)⟩
  | @lamSub _ _ _ _ i j _ _ _ _ _ _ p q r s =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    obtain ⟨d,s⟩ := s
    exact ⟨max a (max b (max c (max d (max i j)))),fun V _ e w =>
      Space.lamSub (Space.abstract (w.products i j (by omega)) (w.functions _ (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)) (s V (by omega) w)⟩

end IIR

end

section
/-! 从一张内部表抽取任意指定的有限列。每层内部满足 KP 与全部给定二段反射实例，层之间按真成员相接。 -/
namespace IIR

open SetLogic Seven.Graph Seven.Recode Formula
open SetLogic.Triple SetLogic.Increment SetLogic.Rank
namespace Heights
variable {D : Type} {M : Model D} {n : Nat} {S V d h a b x y w : D}

open PR

def Domain (M : Model D) (d : D) :=
  Interior M d Seven.table ∧ Within M d universal.rule

def Nested (M : Model D) : Nat → D → Prop
  | 0, d => Domain M d
  | n+1, d => Domain M d ∧ ∃ e, M.mem e d ∧ Nested M n e

theorem Domain.kp (v : Domain M d) (k : KPRules M) (e : Extensional M) :
    KPRules (onDomain M d) :=
  (kp_rules _).mp (Seven.all_KP k e v.1)

theorem Domain.reflect (v : Domain M d) (k : KPRules M) (e : Extensional M) (b : Basis) :
    TrueIn (onDomain M d) b.rule :=
  Seven.Version.single.asks Seven.supplies_table (v.kp k e)
    (ext_domain e v.1.trans) ((true_domain ..).mpr v.2) b

end Heights

end IIR

end

section
/-! 从实际数码上的可及树读出进步集归纳。秩按当前模型的成员关系严格下降。 -/
namespace IIR

open SetLogic SetLogic.PR
namespace Descent
variable {D A : Type} {M : Model D} {w : D} {q : PR 2}

/-- W α x 表示在 α 有 x 处的自相关结点。关系可包含同一点的若干次登记。 -/
def Readable (M : Model D) (w : D) (W : D → Digits M w → Prop) :=
  ∀ {X : Type} {s : Scope D X} {α : X → D} {x : X → Digits M w},
    s.available α → Named s x → Express M .unbounded s (fun t => W (α t) (x t))

def Drops (f : Frame M w) (q : PR 2) (W : D → Digits M w → Prop) :=
  ∀ α x, W α x → ∀ y, f.arithmetic.rel q y x → ∃ β, M.mem β α ∧ W β y

theorem transfer (f : Frame M w) {W : D → Digits M w → Prop}
    (e : Readable M w W) (d : Drops f q W) (l : ∀ x, ∃ α, W α x) :
    SetInduction M w (f.arithmetic.rel q) := by
  intro X _ step
  let P := fun α => ∀ x : Digits M w, W α x → M.mem x.val X
  have a : Express M .unbounded (Scope.one id) P := by
    unfold P
    apply Express.ball
    apply Express.imp
    · apply e
      · exact Scope.extend_prev _ (Scope.only _)
      exact Named.of_var f.ext (Scope.extend_last _ _)
    · exact Express.mem (Scope.extend_last _ _) (Scope.const _ _)
  have v : ∀ α, P α := by
    apply a.induction f.kp
    intro α ih x t
    apply step
    intro y r
    obtain ⟨β,b,u⟩ := d α x t y r
    exact ih β b y u
  intro x
  obtain ⟨α,t⟩ := l x
  exact v α x t

open Counting
def root := Write.run ℕᵢ
def target (q : PR 2) := atPoint q (Write.bound 0) 1

theorem goal (q : PR 2) : AccAll q = .pi root (target q) := rfl

theorem atNumbers {V : Space A} {t : Expr}
    (p : V.Equal [] t t (AccAll q)) {x : A}
    (n : V.has (V.eval root V.zero) (some x) (some x)) :
    ∃ z, V.has (V.eval (target q) (V.pair V.zero x)) (some z) (some z) := by
  rw [goal] at p
  have a := (Space.applyLast p).1 (Space.extend
    (show V.Env [] V.zero V.zero from ⟨rfl,rfl⟩) rfl n)
  obtain ⟨z,g⟩ := Space.found a
  rw [g] at a
  exact ⟨z,a⟩

end Descent

end IIR

end

section
/-! 按原 PR 码定义 IIR 的证明论序数。以下接合定理明列仍须构造的有限层解释与可及树读回。 -/
namespace IIR

open SetLogic SetLogic.PR
open SetLogic.Ordinal

def Linear (q : PR 2) := Line.Strict (PR.holds q) ∧ Proves q
abbrev Certified := {q : PR 2 // Linear q ∧ WellFounded (PR.holds q)}
def value (c : Certified) : Ord := lineType c.val c.property.1.1 c.property.2
noncomputable def ordinal := sup value

namespace Descent

variable {D A : Type} {M : Model D} {w : D} {q : PR 2}
variable {n : Nat} {V : Space A}

structure Reading (f : Frame M w) (V : Space A) (q : PR 2) where
  num : Digits M w → A
  node : D → Digits M w → Prop
  visible : Readable M w node
  next : Drops f q node
  number : ∀ x, V.has (V.eval root V.zero) (some (num x)) (some (num x))
  rank : ∀ x z, V.has (V.eval (target q) (V.pair V.zero (num x))) (some z) (some z) →
    ∃ α, node α x

theorem read {f : Frame M w} (r : Reading f V q) {t}
    (v : V.Equal [] t t (AccAll q)) : SetInduction M w (f.arithmetic.rel q) := by
  apply transfer f r.visible r.next
  intro x
  obtain ⟨z,h⟩ := atNumbers v (r.number x)
  exact r.rank _ z h

/-- 可用的模型允许按推导的层数另取。取到后须适用于每个 q。 -/
def Build := ∀ n : Nat, ∃ k : Nat, ∀ {D : Type} {M : Model D} {w d : D}
  (f : Frame M w), Heights.Nested M k d →
    ∃ V : Space (Digits M w), V.Laws n ∧ ∀ q, Nonempty (Reading f V q)

end Descent

end IIR

end
