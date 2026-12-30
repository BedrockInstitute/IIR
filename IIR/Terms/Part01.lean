import IIR.Upper.Part27

set_option autoImplicit false

section
/-! 直接在对象推导中处理绑定。点为语境中的变量赋值，箭头携带实际的对象代入。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

structure Base (X : Type) where
  pt : Ctx → X → Prop
  link : Ctx → X → Ctx → X → Sub → Prop
  valid : ∀ {Γ x}, pt Γ x → Deriv (.ctx Γ Γ)
  more : ∀ {Γ x A i}, pt Γ x → Deriv (.ty Γ A i) → pt (A :: Γ) x
  refl : ∀ {Γ x}, pt Γ x → link Γ x Γ x .id
  proj : ∀ {Γ x A i}, pt Γ x → Deriv (.ty Γ A i) → link (A :: Γ) x Γ x .p
  pair : ∀ {Γ x Δ y σ A i t}, link Γ x Δ y σ → Deriv (.ty Δ A i) →
    Deriv (.has Γ t (A.sub σ)) → link Γ x (A :: Δ) y (.snoc σ t)
  typing : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → Deriv (.mor Γ σ Δ)
  fst : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → pt Γ x
  snd : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → pt Δ y
  change : ∀ {Γ x Δ y σ τ}, link Γ x Δ y σ → Deriv (.sub Γ σ τ Δ) → link Γ x Δ y τ
  chain : ∀ {Γ x Δ y Θ z σ τ}, link Δ y Θ z σ → link Γ x Δ y τ →
    link Γ x Θ z (.comp σ τ)

def point : Base Unit where
  pt Γ _ := Deriv (.ctx Γ Γ)
  link Γ _ Δ _ σ := Deriv (.ctx Γ Γ) ∧ Deriv (.ctx Δ Δ) ∧ Deriv (.mor Γ σ Δ)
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

/-- 代入后与目标表达式在相应语境中判断相等。 -/
structure TermAt (E : Base X) (t A : Obj X) : Prop where
  has : ∀ {Γ x}, E.pt Γ x → Deriv (.has Γ (atΓ Γ t x) (atΓ Γ A x))
  sub : ∀ {Γ x Δ y σ}, E.link Γ x Δ y σ →
    Deriv (.tm Γ ((atΓ Δ t y).sub σ) (atΓ Γ t x) (atΓ Γ A x))

abbrev Form (E : Base X) (A : Obj X) (i : Nat) := TermAt E A (fun _ => U i)

theorem TermAt.pull {t A : Obj Y} {f : X → Y} (a : TermAt F t A) (r : Arrow E F f) :
    TermAt E (t ∘ f) (A ∘ f) := ⟨fun h => a.has (r.pt h),fun h => a.sub (r.link h)⟩

theorem univ (E : Base X) (i : Nat) : Form E (fun _ => U i) (i+1) :=
  ⟨fun h => .univ i (E.valid h),fun r => .univSub i (E.typing r)⟩

end Script

end IIR

end

section
/-! 扩张赋值在所有后续弱化中仍可用。复合、换代入和判型都在原 Deriv 内。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

inductive Longer (Γ : Ctx) : Ctx → Prop where
  | here : Longer Γ Γ
  | more {Δ : Ctx} {A : Expr} {i : Nat} : Longer Γ Δ → Deriv (.ty Δ A i) → Longer Γ (A :: Δ)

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
  use : ∀ {Δ}, Longer Γ Δ → Deriv (.has Δ (p.2 Δ.length) (atΓ Δ a p.1))
  weaken : ∀ {Δ B j}, Longer Γ Δ → Deriv (.ty Δ B j) →
    Deriv (.tm (B :: Δ) (p.2 Δ.length).wk (p.2 (Δ.length+1)) (atΓ (B :: Δ) a p.1))

theorem Choice.more {p : X × Term} (c : Choice E a Γ p)
    (b : Deriv (.ty Γ B j)) : Choice E a (B :: Γ) p :=
  ⟨E.more c.pos b,fun h => c.use (h.after (.more .here b)),
    fun h => c.weaken (h.after (.more .here b))⟩

structure Across (E : Base X) (a : Obj X) (Γ : Ctx) (p : X × Term)
    (Δ : Ctx) (q : X × Term) (σ : Sub) : Prop where
  left : Choice E a Γ p
  right : Choice E a Δ q
  base : E.link Γ p.1 Δ q.1 σ
  top : Deriv (.tm Γ ((q.2 Δ.length).sub σ) (p.2 Γ.length) (atΓ Γ a p.1))

variable {p q r : X × Term}

theorem Across.change (h : Form E a i) (u : Across E a Γ p Δ q σ)
    (t : Deriv (.sub Γ σ τ Δ)) : Across E a Γ p Δ q τ := by
  have v := ((u.right.use .here).subst t).conv (h.sub u.base)
  exact ⟨u.left,u.right,E.change u.base t,v.sym.trans u.top⟩

theorem Across.comp (h : Form E a i) (v : Across E a Δ q Θ r σ)
    (u : Across E a Γ p Δ q τ) : Across E a Γ p Θ r (.comp σ τ) := by
  have l := E.chain v.base u.base
  have k := (Deriv.substComp (v.right.use .here) (E.typing v.base)
    (E.typing u.base)).conv (h.sub l)
  exact ⟨u.left,v.right,l,k.sym.trans (((v.top.subst (E.typing u.base)).conv
    (h.sub u.base)).trans u.top)⟩

theorem Across.pair (h : Form E a i) (u : Across E a Γ p Δ q σ)
    (b : Deriv (.ty Δ B j)) (k : Deriv (.has Γ t (B.sub σ))) :
    Across E a Γ p (B :: Δ) q (.snoc σ t) := by
  have l := E.pair u.base b k
  have proj := E.chain (E.proj u.right.pos b) l
  have m := Deriv.first b (E.typing u.base) k
  have base := (u.right.use .here).subst m
  have e := (Deriv.substComp (u.right.use .here) (.wk b) (E.typing l)).conv (h.sub proj)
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

end IIR

end

section
/-! 逐次弱化后的末变量就是 Write.bound。恢复对象语法的实际变量，含显式弱化。 -/
namespace IIR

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
    Deriv (.has Δ (bound Γ.length Δ.length) (atΓ Δ a x)) := by
  induction v with
  | here =>
    rw [show bound Γ.length (atΓ Γ a x :: Γ).length = Expr.q by
      unfold bound
      simp only [List.length_cons, Nat.add_sub_cancel_left, Nat.sub_self, Expr.var]]
    exact (Deriv.last (h.has p)).conv (h.sub (E.proj p (h.has p)))
  | more r b t =>
    rw [List.length_cons,behind r]
    exact (t.subst (.wk b)).conv (h.sub (E.proj (r.extend (E.more p (h.has p))) b))

theorem Form.fresh (h : Form E a i) (p : E.pt Γ x) :
    h.bind.pt (atΓ Γ a x :: Γ) (x,bound Γ.length) := by
  refine ⟨E.more p (h.has p),fun v => h.young p v,?_⟩
  intro Δ B j v b
  change Deriv (.tm _ _ (bound Γ.length (Δ.length+1)) _)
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
  change Deriv (.tm _ ((bound Γ.length (atΓ Γ a x :: Γ).length).sub _) _ _)
  rw [newest]
  exact (Deriv.second (h.has p) (.identity d) k).conv (h.sub (E.refl p))

theorem Form.lift (h : Form E a i) (v : E.link Γ x Δ y σ) :
    h.bind.link (atΓ Γ a x :: Γ) (x,bound Γ.length) (atΓ Δ a y :: Δ) (y,bound Δ.length)
      σ.lift := by
  have l := h.has (E.fst v)
  have r := h.has (E.snd v)
  have e := E.proj (E.fst v) l
  have c := E.chain v e
  have k := ((Deriv.last l).conv (h.sub e)).conv (h.sub c).sym
  refine ⟨h.fresh (E.fst v),h.fresh (E.snd v),E.pair c r k,?_⟩
  change Deriv (.tm _ ((bound Δ.length (atΓ Δ a y :: Δ).length).sub _)
    (bound Γ.length (atΓ Γ a x :: Γ).length) _)
  rw [newest,newest]
  exact (Deriv.second r (E.typing c) k).conv (h.sub c)

end Script

end IIR

end

section
/-! 由显式弱化和配代入推出具名 Π、λ、应用的语法判型。 -/
namespace IIR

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
   fun r => (Deriv.piSub (h.has (E.snd r)) (d.has (h.fresh (E.snd r))) (E.typing r)).trans
     (.pi (h.sub r) (.convCtx (.extend (E.valid (E.fst r)) (h.sub r).sym) (d.sub (h.lift r))))⟩

theorem lambda (w : TermAt h.bind v D) : TermAt E (abs v) (prod a D) := by
  refine ⟨fun p => .lam (h.has p) (d.has (h.fresh p)) (w.has (h.fresh p)),?_⟩
  intro Γ x Δ y σ r
  have l := h.fresh (E.snd r)
  have m := h.fresh (E.fst r)
  have g := (Deriv.lamSub (h.has (E.snd r)) (d.has l) (w.has l) (E.typing r)).conv
    ((makePi h d).sub r)
  exact g.trans (.lam (h.has (E.fst r)) (d.has m) (w.sub (h.lift r)))

theorem applyTerm (u : TermAt E f (prod a D)) (t : TermAt E g a) :
    TermAt E (act f g) (fill D g) := by
  refine ⟨fun p => (Deriv.app (u.has p) (t.has p)).conv (d.sub (h.visit p t)),?_⟩
  intro Γ x Δ y σ r
  have b := E.snd r
  have c := E.fst r
  have v := ((d.sub (h.visit b t)).tySub (E.typing r)).trans (d.sub ((t.insert h).link r))
  have l := (Deriv.appSub (u.has b) (t.has b) (E.typing r)).conv v
  have e := Deriv.app (u.sub r) (t.sub r)
  have w := h.sub (E.refl c)
  have o := d.has (h.fresh c)
  have j := Deriv.snoc (h.has c) (.identity (E.valid c)) ((t.sub r).conv w.sym)
  exact l.trans (e.conv ((o.tySub j).trans (d.sub (h.visit c t))))

omit d in
theorem specialize (s : TermAt h.bind v D) (t : TermAt E g a) :
    TermAt E (fill v g) (fill D g) :=
  s.pull (t.insert h)

end Script

end IIR

end

section
/-! 按参数逐段保存对象 Π 的形成证据。代入任意实际项时，其余参数的证据沿同一个代入搬运。 -/
namespace IIR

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

end IIR

end

section
/-! 部分应用的每一步都给出原语法内的 Deriv。末端的类型按原表达式输出。 -/
namespace IIR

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
  refine ⟨⟨v,?_,?_⟩,e⟩
  · intro Γ x p
    change Deriv (.has Γ (.const s) (Tele.write (w x) Γ.length))
    rw [e]
    exact .declared s (E.valid p)
  · intro Γ x Δ y σ r
    change Deriv (.tm Γ (.sub (.const s) σ) (.const s) (Tele.write (w x) Γ.length))
    rw [e]
    exact .constSub s (E.typing r)

end Script

end IIR

end

section
/-! 判断等式只用原推导。实际 β 把显式配代入换回具名实参。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

def EqAt (E : Base X) (t u A : Obj X) : Prop :=
  ∀ ⦃Γ x⦄, E.pt Γ x → Deriv (.tm Γ (atΓ Γ t x) (atΓ Γ u x) (atΓ Γ A x))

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
  fun ⦃_ _⦄ r => (Deriv.app (s r) (u r)).conv (d.sub (h.visit r w))

theorem beta (h : Form E a i) (d : Form h.bind D j)
    (p : TermAt h.bind v D) (w : TermAt E T a) :
    EqAt E (act (abs v) T) (fill v T) (fill D T) :=
  fun ⦃_ _⦄ r => ((Deriv.beta (h.has r) (d.has (h.fresh r)) (p.has (h.fresh r)) (w.has r)).conv
    (d.sub (h.visit r w))).trans (p.sub (h.visit r w))

theorem applyBeta (h : Form E a i) (d : Form h.bind D j)
    (p : TermAt h.bind v D) (q : TermAt h.bind v' D)
    (s : EqAt E (abs v) (abs v') (prod a D)) (w : TermAt E T a) :
    EqAt E (fill v T) (fill v' T) (fill D T) :=
  (beta h d p w).rev.thenEq ((applyEq h d s w w.same).thenEq (beta h d q w))

end Script

end IIR

end

section
/-! 在任意赋值上取出原文普通常项。各层的单位与布尔的两个项均保留。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

theorem ofSymbol (E : Base X) (s : Symbol) (t : Term)
    (h : ∀ n, t n = s.type) : TermAt E (fun _ => Write.C s) (fun _ => t) := by
  constructor
  · intro Γ x p
    change Deriv (.has _ _ (t Γ.length))
    rw [h]
    exact Deriv.declared _ (E.valid p)
  · intro Γ x Δ y σ r
    change Deriv (.tm _ _ _ (t Γ.length))
    rw [h]
    exact Deriv.constSub _ (E.typing r)

theorem one (E : Base X) (i : Nat) : Form E (fun _ => unit i) i :=
  ofSymbol E (.unit i) (U i) fun _ => rfl
theorem sole (E : Base X) (i : Nat) : TermAt E (fun _ => star i) (fun _ => unit i) :=
  ofSymbol E (.star i) (unit i) fun _ => rfl
theorem bit (E : Base X) : Form E (fun _ => bool) 0 :=
  ofSymbol E .bool (U 0) fun _ => rfl
theorem trueBit (E : Base X) : TermAt E (fun _ => yes) (fun _ => bool) :=
  ofSymbol E .yes bool fun _ => rfl
theorem falseBit (E : Base X) : TermAt E (fun _ => no) (fun _ => bool) :=
  ofSymbol E .no bool fun _ => rfl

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

end IIR

end

section
/-! 对象依赖和与配对的显式参数。左右层互相独立。 -/
namespace IIR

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

end IIR

end

section
/-! 成对投影。第二投影保留对首项的依赖。 -/
namespace IIR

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

end IIR

end

section
/-! 把全称闭包形式的原判断等式逐个参数打开。每条实际等式都须先检查两边的判型。 -/
namespace IIR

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

end IIR

end
