module

public import IIR.Calculus.Arithmetic

@[expose] public section

set_option autoImplicit false

/-! Operations of a partial combinatory algebra. The forward equations apply to
defined computations, with no general assumption of termination. -/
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

/-! Propagate failure when a result is absent. The converse equation for S recovers
the evaluation of the body from a defined application. -/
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

/-! Compile programs that run in a single environment using S, K and pairing. Forming
a closure leaves the function body unevaluated. -/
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

/-! Compile each syntax node to a machine program. Environments are pairs extended on
the right, and extending a substitution requires both components to evaluate. -/
namespace IIR

variable {A : Type}

/-- A Π-code contains a domain code and a program for the body that may depend on the
domain argument. -/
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

/-! Substitution, extension, β and application to the last variable at the program
level. Eliminate a λ only once the argument has produced a value. -/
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

/-! Interpret types by partial equivalence relations on realiser codes. Both endpoints
of a related pair must evaluate. -/
namespace IIR

variable {A : Type}

def LiftRel (R : A → A → Prop) (x y : Option A) :=
  ∃ a b, x = some a ∧ y = some b ∧ R a b

@[simp] theorem lifted {R : A → A → Prop} {x y : A} :
    LiftRel R (some x) (some y) ↔ R x y := by simp [LiftRel]

/-- Q a x y means that x and y are related at code a. All levels share the same
decoding. -/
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
