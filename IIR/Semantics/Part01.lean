import IIR.Calculus.Part02

set_option autoImplicit false

section
/-! 部分组合代数的运算接口。只要求实有计算的正向方程，不假设任一程序总停机。 -/
namespace IIR

structure Machine (A : Type) where
  ap : A → A → Option A
  k : A
  k₁ : A → A
  s : A
  s₁ : A → A
  s₂ : A → A → A
  zero : A
  succ : A → A
  pair : A → A → A
  join : A
  join₁ : A → A
  left : A
  right : A
  next : A
  pred : A
  test : A
  test₁ : A → A
  test₂ : A → A → A
  kx : ∀ a, ap k a = some (k₁ a)
  kxy : ∀ a b, ap (k₁ a) b = some a
  sx : ∀ a, ap s a = some (s₁ a)
  sxy : ∀ a b, ap (s₁ a) b = some (s₂ a b)
  sxyz : ∀ {a b x u v w}, ap a x = some u → ap b x = some v →
    ap u v = some w → ap (s₂ a b) x = some w
  mkx : ∀ a, ap join a = some (join₁ a)
  mkxy : ∀ a b, ap (join₁ a) b = some (pair a b)
  fst : ∀ a b, ap left (pair a b) = some a
  snd : ∀ a b, ap right (pair a b) = some b
  inc : ∀ a, ap next a = some (succ a)
  dec : ∀ a, ap pred (succ a) = some a
  tx : ∀ a, ap test a = some (test₁ a)
  txy : ∀ a b, ap (test₁ a) b = some (test₂ a b)
  zcase : ∀ a b, ap (test₂ a b) zero = some a
  scase : ∀ a b n, ap (test₂ a b) (succ n) = some b
  nonzero : ∀ n, succ n ≠ zero

end IIR

end

section
/-! 对不存在的结果传播失败。S 的反向方程保证从已算出的应用反推函数体。 -/
namespace IIR

namespace Machine
variable {A : Type} (m : Machine A)

def Exact : Prop :=
  ∀ {a b x w}, m.ap (m.s₂ a b) x = some w →
    ∃ u v, m.ap a x = some u ∧ m.ap b x = some v ∧ m.ap u v = some w

def call (f x : Option A) : Option A := f.bind fun a => x.bind (m.ap a)
def identity := m.s₂ m.k m.k

theorem identical (x : A) : m.ap m.identity x = some x :=
  m.sxyz (m.kx x) (m.kx x) (m.kxy x (m.k₁ x))

theorem Exact.apply {m : Machine A} (h : m.Exact) (a b x : A) :
    m.ap (m.s₂ a b) x = m.call (m.ap a x) (m.ap b x) := by
  apply Option.ext
  intro y
  simp only [call,Option.bind_eq_some_iff]
  constructor
  · intro v
    obtain ⟨u,w,i,j,k⟩ := h v
    exact ⟨u,i,w,j,k⟩
  · rintro ⟨u,i,w,j,k⟩
    exact m.sxyz i j k

def abstractPair (a : A) := m.s₂ (m.k₁ (m.join₁ a)) m.identity

theorem paired (a b : A) : m.ap (m.abstractPair a) b = some (m.pair a b) :=
  m.sxyz (m.kxy ..) (m.identical _) (m.mkxy ..)

def curry (f a : A) := m.s₂ (m.k₁ f) (m.abstractPair a)

theorem Exact.curried {m : Machine A} (h : m.Exact) (f a b : A) :
    m.ap (m.curry f a) b = m.ap f (m.pair a b) := by
  rw [curry,h.apply,m.kxy,m.paired]
  rfl

theorem pair_inj {a b c d : A} (h : m.pair a b = m.pair c d) : a = c ∧ b = d := by
  have l := m.fst a b
  have r := m.snd a b
  rw [h,m.fst] at l
  rw [h,m.snd] at r
  exact ⟨(Option.some.inj l).symm,(Option.some.inj r).symm⟩

end Machine

end IIR

end

section
/-! 用 S、K 和配对编译在一个环境上求值的程序。函数体关闭后不在形成时求值。 -/
namespace IIR

namespace Machine
variable {A : Type} (m : Machine A)

def thenRun (f g : A) := m.s₂ (m.k₁ g) f
def push (f g : A) := m.s₂ (m.thenRun f m.join) g
def close (f : A) :=
  let arg := m.thenRun (m.thenRun (m.thenRun m.identity m.join) m.k) m.s
  let pairWithInput := m.s₂ arg (m.k₁ m.identity)
  m.thenRun pairWithInput (m.s₁ (m.k₁ f))

theorem closure (f r : A) : m.ap (m.close f) r = some (m.curry f r) := by
  have u := m.sxyz (m.kxy _ r) (m.identical r) (m.mkx r)
  have v := m.sxyz (m.kxy _ r) u (m.kx _)
  have w := m.sxyz (m.kxy _ r) v (m.sx _)
  have q := m.sxyz w (m.kxy m.identity r) (m.sxy _ _)
  exact m.sxyz (m.kxy _ r) q (m.sxy _ _)

def cons (a b : Option A) : Option A := a.bind fun x => b.map (m.pair x)

theorem Exact.seq {m : Machine A} (h : m.Exact) (f g r : A) :
    m.ap (m.thenRun f g) r = (m.ap f r).bind (m.ap g) := by
  rw [thenRun,h.apply,m.kxy]
  rfl

theorem Exact.push {m : Machine A} (h : m.Exact) (f g r : A) :
    m.ap (m.push f g) r = m.cons (m.ap f r) (m.ap g r) := by
  rw [Machine.push,h.apply,h.seq]
  cases m.ap f r with
  | none => rfl
  | some x =>
    change m.call (m.ap m.join x) _ = _
    rw [m.mkx]
    cases m.ap g r with
    | none => rfl
    | some y => exact m.mkxy x y

end Machine

end IIR

end

section
/-! 语法到机器程序的逐结点编译。环境用右端添项的序对表示，延伸代入要求两个分量都可算。 -/
namespace IIR

variable {A : Type}

/-- Π 码包含一个域码与一个可依赖该域的体程序。 -/
structure Language (A : Type) extends Machine A where
  univ : Nat → A
  piTag : A
  sym : Symbol → A

namespace Language
variable (L : Language A)

def product (a b : A) := L.pair L.piTag (L.pair a b)

mutual
  def compile : Expr → A
    | .U i => L.k₁ (L.univ i)
    | .q => L.right
    | .const s => L.k₁ (L.sym s)
    | .pi a b => L.push (L.k₁ L.piTag) (L.push (compile a) (L.close (compile b)))
    | .lam t => L.close (compile t)
    | .app t u => L.s₂ (compile t) (compile u)
    | .sub t σ => L.thenRun (compileSub σ) (compile t)
  def compileSub : Sub → A
    | .nil => L.k₁ L.zero
    | .id => L.identity
    | .p => L.left
    | .comp σ τ => L.thenRun (compileSub τ) (compileSub σ)
    | .snoc σ t => L.push (compileSub σ) (compile t)
end

def eval (t : Expr) (r : A) := L.ap (L.compile t) r
def send (σ : Sub) (r : A) := L.ap (L.compileSub σ) r

theorem last (r x : A) : L.eval .q (L.pair r x) = some x := L.snd ..
theorem proj (r x : A) : L.send .p (L.pair r x) = some r := L.fst ..
theorem nil (r : A) : L.send .nil r = some L.zero := L.kxy ..
theorem ident (r : A) : L.send .id r = some r := L.identical ..
theorem level (i : Nat) (r : A) : L.eval (.U i) r = some (L.univ i) := L.kxy ..
theorem decl (s : Symbol) (r : A) : L.eval (.const s) r = some (L.sym s) := L.kxy ..
theorem abs (t : Expr) (r : A) :
    L.eval (.lam t) r = some (L.curry (L.compile t) r) := L.closure ..

variable {L} (h : L.Exact)
include h

theorem app (t u : Expr) (r : A) :
    L.eval (.app t u) r = L.call (L.eval t r) (L.eval u r) := h.apply ..

theorem comp (σ τ : Sub) (r : A) :
    L.send (.comp σ τ) r = (L.send τ r).bind (L.send σ) := h.seq ..

theorem subst (t : Expr) (σ : Sub) (r : A) :
    L.eval (.sub t σ) r = (L.send σ r).bind (L.eval t) := h.seq ..

theorem snoc (σ : Sub) (t : Expr) (r : A) :
    L.send (.snoc σ t) r = L.cons (L.send σ r) (L.eval t r) := h.push ..

theorem prod (a b : Expr) (r : A) :
    L.eval (.pi a b) r = (L.eval a r).map fun x => L.product x (L.curry (L.compile b) r) := by
  unfold eval
  rw [compile,h.push,h.push,L.toMachine.kxy,L.toMachine.closure]
  cases L.ap (L.compile a) r <;> rfl

end Language

end IIR

end

section
/-! 程序的代入、延长、β 和末变量作用。只在自变量已交出结果时消去 λ。 -/
namespace IIR

namespace Language
variable {A : Type} {L : Language A} {r s y : A} {σ : Sub} {u : Expr}
variable (h : L.Exact)
include h

theorem subAt (t : Expr) (g : L.send σ r = some s) :
    L.eval (t.sub σ) r = L.eval t s := by rw [subst h,g]; rfl

theorem weak (t : Expr) (r x : A) : L.eval t.wk (L.pair r x) = L.eval t r :=
  subAt h _ (L.proj ..)

theorem raised (g : L.send σ r = some s) (x : A) :
    L.send σ.lift (L.pair r x) = some (L.pair s x) := by
  rw [Sub.lift,snoc h,comp h,L.proj,L.last]
  simp only [Option.bind_some,g]
  rfl

theorem instantiate (t : Expr) (g : L.eval u r = some y) :
    L.eval (t.instantiate u) r = L.eval t (L.pair r y) := by
  apply subAt h
  rw [Sub.atArg,snoc h,L.ident,g]
  rfl

theorem applied (t : Expr) (r x : A) :
    L.eval t.applyLast (L.pair r x) = L.call (L.eval t r) (some x) := by
  rw [Expr.applyLast,app h,weak h,L.last]

theorem beta (t : Expr) (g : L.eval u r = some y) :
    L.eval (.app (.lam t) u) r = L.eval (t.instantiate u) r := by
  rw [app h,L.abs,g,instantiate h t g]
  exact h.curried ..

theorem unlam (t : Expr) (r x : A) :
    L.eval (Expr.lam t).applyLast (L.pair r x) = L.eval t (L.pair r x) := by
  rw [applied h,L.abs]
  exact h.curried ..

end Language

end IIR

end

section
/-! 类型由实现码间的部分等价关系解释。任何相关端点都须真实算出。 -/
namespace IIR

variable {A : Type}

def LiftRel (R : A → A → Prop) (x y : Option A) :=
  ∃ a b, x = some a ∧ y = some b ∧ R a b

@[simp] theorem lifted {R : A → A → Prop} {x y : A} :
    LiftRel R (some x) (some y) ↔ R x y := by simp [LiftRel]

/-- Q a x y 表示 x 和 y 在码 a 处相关。各层共用同一解码。 -/
structure Space (A : Type) extends Language A where
  exactApp : toMachine.Exact
  Q : A → A → A → Prop
  symmetric : ∀ {a x y}, Q a x y → Q a y x
  compose : ∀ {a x y z}, Q a x y → Q a y z → Q a x z
  same : ∀ {i a b}, Q (univ i) a b → Q a = Q b
  act : ∀ {a b f g x y}, Q (toLanguage.product a b) f g → Q a x y →
    ∃ c, ap b x = some c ∧ LiftRel (Q c) (ap f x) (ap g y)
  ext : ∀ {a b f g f' g'}, Q (toLanguage.product a b) f g →
    (∀ x, Q a x x → ap f' x = ap f x) → (∀ y, Q a y y → ap g' y = ap g y) →
    Q (toLanguage.product a b) f' g'

namespace Space
variable (V : Space A)

def has (a x y : Option A) := ∃ k, a = some k ∧ LiftRel (V.Q k) x y

@[simp] theorem has_ok {a x y : A} : V.has (some a) (some x) (some y) ↔ V.Q a x y := by
  simp [has]

variable {V} {a b x y z : Option A}

theorem flip (h : V.has a x y) : V.has a y x := by
  obtain ⟨k,r,i,j,p,q,l⟩ := h
  exact ⟨k,r,j,i,q,p,V.symmetric l⟩

theorem chain (h : V.has a x y) (v : V.has a y z) : V.has a x z := by
  obtain ⟨k,r,i,j,p,q,l⟩ := h
  obtain ⟨m,t,u,w,f,g,o⟩ := v
  obtain rfl := Option.some.inj (r.symm.trans t)
  obtain rfl := Option.some.inj (q.symm.trans f)
  exact ⟨k,r,i,w,p,g,V.compose l o⟩

theorem found (h : V.has a x y) : ∃ z, x = some z := by
  obtain ⟨_,_,u,_,j,_⟩ := h
  exact ⟨u,j⟩

theorem agree {i : Nat} (h : V.has (some (V.univ i)) a b) : V.has a = V.has b := by
  obtain ⟨k,g,x,y,rfl,rfl,p⟩ := h
  obtain rfl := Option.some.inj g
  funext u v
  simp [has,V.same p]

end Space

end IIR

end

section
/-! 环境的部分等价关系逐项检查两处的域。相关的环境可以换向或复合。 -/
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

end

section
/-! 同一环境下左右各自解释类型，在两套相关的环境上交叉比较项。 -/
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

end

section
/-! 换域及换型。语境等式能作用到之后的所有依赖项。 -/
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

end

section
/-! 代入组成范畴，空语境是终对象。 -/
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

end

section
/-! 配代入、两投影及其自然性。 -/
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

end

section
/-! 项的替换保判断相等、恒等与复合。类型是宇宙项，采用相同的作用。 -/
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

end

section
/-! 逐个有限层的 Π 形成与引入准则。应用、η 在给定合法函数后不再要求预先辨认宇宙层。 -/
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

end
