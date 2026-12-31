module

public import IIR.Language.Erasure

@[expose] public section

set_option autoImplicit false

/-!
# Families of typed terms with displayed substitution data

A point in a base at the annotated context Γ is an assignment to the
parameters. Validity and links are propositions, but each formula at a
point is an actual recursively labelled term. Paths along links keep the
annotated type of the source and the intermediate context.
-/
namespace GeneralIIR.Section

abbrev Check (d : Display) (c : Cell) := Nonempty (Tree d c)
abbrev Word := Context → Term
abbrev Obj (X : Type) := X → Word
abbrev Body (X : Type) := Obj (X × Word)

structure Base (d : Display) (X : Type) where
  pt : Context → X → Prop
  link : Context → X → Context → X → Arr → Prop
  valid : ∀ {Γ x}, pt Γ x → Check d (.ok Γ)
  more : ∀ {Γ x A i}, pt Γ x → Tree d (.ty Γ A i) → pt (A :: Γ) x
  refl : ∀ {Γ x}, pt Γ x → link Γ x Γ x .id
  proj : ∀ {Γ x A i}, pt Γ x → Tree d (.ty Γ A i) → link (A :: Γ) x Γ x .p
  pair : ∀ {Γ x Δ y σ A i t}, link Γ x Δ y σ → Tree d (.ty Δ A i) →
    Tree d (.has Γ t (pull Δ i A σ)) → link Γ x (A :: Δ) y (.snoc A σ t)
  typing : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → Check d (.map Γ σ Δ)
  fst : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → pt Γ x
  snd : ∀ {Γ x Δ y σ}, link Γ x Δ y σ → pt Δ y
  change : ∀ {Γ x Δ y σ τ}, link Γ x Δ y σ → Tree d (.arrow Γ σ τ Δ) → link Γ x Δ y τ
  chain : ∀ {Γ x Δ y Θ z σ τ}, link Δ y Θ z σ → link Γ x Δ y τ →
    link Γ x Θ z (.comp Δ σ τ)

def point (d : Display) : Base d Unit where
  pt Γ _ := Check d (.ok Γ)
  link Γ _ Δ _ σ := Check d (.map Γ σ Δ)
  valid h := h
  more _ a := ⟨.extend a.base a⟩
  refl h := h.elim fun g => ⟨.identity g⟩
  proj _ a := ⟨.weaken a⟩
  pair h a s := h.elim fun p => ⟨.snoc a p s⟩
  typing h := h
  fst h := h.elim fun p => ⟨p.fromCtx⟩
  snd h := h.elim fun p => ⟨p.toCtx⟩
  change _ k := ⟨k.secondMap⟩
  chain h k := h.elim fun p => k.elim fun q => ⟨.comp p.fromCtx p q⟩

variable {d : Display} {X Y Z : Type} {Γ Δ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}

structure Arrow (E : Base d X) (F : Base d Y) (f : X → Y) : Prop where
  pt : ∀ {Γ x}, E.pt Γ x → F.pt Γ (f x)
  link : ∀ {Γ x Δ y σ}, E.link Γ x Δ y σ → F.link Γ (f x) Δ (f y) σ

theorem Arrow.refl (E : Base d X) : Arrow E E id := ⟨fun h => h,fun h => h⟩

theorem Arrow.comp {f : X → Y} {g : Y → Z} (s : Arrow F G g) (r : Arrow E F f) :
    Arrow E G (g ∘ f) := ⟨fun h => s.pt (r.pt h),fun h => s.link (r.link h)⟩

structure TermAt (E : Base d X) (t A : Obj X) : Prop where
  has : ∀ {Γ x}, E.pt Γ x → Check d (.has Γ (t x Γ) (A x Γ))
  sub : ∀ {Γ x Δ y σ}, E.link Γ x Δ y σ →
    Check d (.term Γ (.sub Δ (A y Δ) (t y Δ) σ) (t x Γ) (A x Γ))

abbrev U (i : Nat) : Word := fun _ => .U i
abbrev Form (E : Base d X) (A : Obj X) (i : Nat) := TermAt E A (fun _ => U i)
abbrev EqAt (E : Base d X) (t u A : Obj X) :=
  ∀ {Γ x}, E.pt Γ x → Check d (.term Γ (t x Γ) (u x Γ) (A x Γ))
abbrev Same (E : Base d X) (A B : Obj X) (i : Nat) := EqAt E A B (fun _ => U i)

theorem TermAt.pull {t A : Obj Y} {f : X → Y} (a : TermAt F t A) (r : Arrow E F f) :
    TermAt E (t ∘ f) (A ∘ f) := ⟨fun h => a.has (r.pt h),fun h => a.sub (r.link h)⟩

theorem universeAt (E : Base d X) (i : Nat) : Form E (fun _ => U i) (i+1) := by
  constructor
  · intro Γ x p
    obtain ⟨c⟩ := E.valid p
    exact ⟨.univ i c⟩
  · intro Γ x Δ y σ r
    obtain ⟨s⟩ := E.typing r
    exact ⟨.univSub i s⟩

theorem TermAt.convert {t A B : Obj X} (a : TermAt E t A) (b : Form E A i)
    (h : Same E A B i) : TermAt E t B := by
  constructor
  · intro Γ x p
    obtain ⟨c⟩ := a.has p
    obtain ⟨e⟩ := h p
    exact ⟨c.convert e⟩
  · intro Γ x Δ y σ r
    obtain ⟨s⟩ := E.typing r
    obtain ⟨v⟩ := a.has (E.snd r)
    obtain ⟨e⟩ := h (E.snd r)
    obtain ⟨m⟩ := h (E.fst r)
    obtain ⟨w⟩ := a.sub r
    obtain ⟨l⟩ := b.sub r
    let z := Tree.subst s.toCtx e v s
    exact ⟨((z.symm.convert l).trans w).convert m⟩

theorem EqAt.rev {t u A : Obj X} (h : EqAt E t u A) : EqAt E u t A := by
  intro Γ x p
  obtain ⟨a⟩ := h p
  exact ⟨a.symm⟩

theorem EqAt.chain {t u v A : Obj X} (h : EqAt E t u A) (k : EqAt E u v A) :
    EqAt E t v A := by
  intro Γ x p
  obtain ⟨a⟩ := h p
  obtain ⟨b⟩ := k p
  exact ⟨a.trans b⟩

end GeneralIIR.Section

/-! Extend an assignment by a word available under all later weakenings.
The link records the exact source type at the substituted endpoint. -/
namespace GeneralIIR.Section

variable {d : Display} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

inductive Later (d : Display) (Γ : Context) : Context → Prop where
  | here : Later d Γ Γ
  | more {Δ A i} : Later d Γ Δ → Tree d (.ty Δ A i) → Later d Γ (A :: Δ)

theorem Later.thenLater (v : Later d Δ Θ) (u : Later d Γ Δ) : Later d Γ Θ := by
  induction v with
  | here => exact u
  | more _ a h => exact h.more a

theorem Later.extend (v : Later d Γ Δ) (p : E.pt Γ x) : E.pt Δ x := by
  induction v with
  | here => exact p
  | more _ a h => exact E.more h a

theorem Later.length (v : Later d Γ Δ) : Γ.length ≤ Δ.length := by
  induction v with
  | here => exact Nat.le_refl _
  | more _ _ h => exact Nat.le.step h

structure Slot (E : Base d X) (a : Obj X) (Γ : Context) (p : X × Word) : Prop where
  pos : E.pt Γ p.1
  use : ∀ {Δ}, Later d Γ Δ → Check d (.has Δ (p.2 Δ) (a p.1 Δ))
  weaken : ∀ {Δ D j}, Later d Γ Δ → Tree d (.ty Δ D j) →
    Check d (.term (D :: Δ) (.sub Δ (a p.1 Δ) (p.2 Δ) .p) (p.2 (D :: Δ)) (a p.1 (D :: Δ)))

structure Along (E : Base d X) (a : Obj X) (Γ : Context) (p : X × Word)
    (Δ : Context) (q : X × Word) (σ : Arr) : Prop where
  left : Slot E a Γ p
  right : Slot E a Δ q
  base : E.link Γ p.1 Δ q.1 σ
  top : Check d (.term Γ (.sub Δ (a q.1 Δ) (q.2 Δ) σ) (p.2 Γ) (a p.1 Γ))

variable {p q r : X × Word}

theorem Slot.more (c : Slot E a Γ p) {D : Term} (b : Tree d (.ty Γ D j)) : Slot E a (D :: Γ) p :=
  ⟨E.more c.pos b,fun h => c.use (h.thenLater (.more .here b)),
    fun h => c.weaken (h.thenLater (.more .here b))⟩

theorem Along.change (h : Form E a i) (u : Along E a Γ p Δ q σ)
    (t : Tree d (.arrow Γ σ τ Δ)) : Along E a Γ p Δ q τ := by
  obtain ⟨y⟩ := u.right.use .here
  obtain ⟨A⟩ := h.has u.right.pos
  obtain ⟨k⟩ := h.sub u.base
  obtain ⟨z⟩ := u.top
  let v := (Tree.subst A.base A y t).convert k
  exact ⟨u.left,u.right,E.change u.base t,⟨v.symm.trans z⟩⟩

theorem Along.comp (h : Form E a i) (v : Along E a Δ q Θ r σ)
    (u : Along E a Γ p Δ q τ) : Along E a Γ p Θ r (.comp Δ σ τ) := by
  obtain ⟨s⟩ := E.typing v.base
  obtain ⟨w⟩ := E.typing u.base
  obtain ⟨A⟩ := h.has v.right.pos
  obtain ⟨z⟩ := v.right.use .here
  obtain ⟨l⟩ := h.sub (E.chain v.base u.base)
  obtain ⟨vh⟩ := h.sub v.base
  obtain ⟨uh⟩ := h.sub u.base
  obtain ⟨vt⟩ := v.top
  obtain ⟨ut⟩ := u.top
  let k := (Tree.substComp A z s w).convert l
  let middle := Tree.subst s.fromCtx vh (vt.convert vh.symm) w
  let e := (Tree.actComp A s w).trans l
  exact ⟨u.left,v.right,E.chain v.base u.base,⟨k.symm.trans ((middle.convert e).trans ut)⟩⟩

theorem Along.pair (h : Form E a i) (u : Along E a Γ p Δ q σ)
    {D t : Term} (b : Tree d (.ty Δ D j)) (k : Tree d (.has Γ t (pull Δ j D σ))) :
    Along E a Γ p (D :: Δ) q (.snoc D σ t) := by
  let l := E.pair u.base b k
  let proj := E.chain (E.proj u.right.pos b) l
  obtain ⟨s⟩ := E.typing u.base
  obtain ⟨r⟩ := E.typing l
  obtain ⟨A⟩ := h.has u.right.pos
  obtain ⟨z⟩ := u.right.use .here
  obtain ⟨ut⟩ := u.top
  obtain ⟨e⟩ := h.sub proj
  obtain ⟨wh⟩ := h.sub (E.proj u.right.pos b)
  obtain ⟨wt⟩ := u.right.weaken .here b
  let m := Tree.first b s k
  let base := (Tree.subst b.base A z m).convert e
  let g := (Tree.substComp A z (.weaken b) r).convert e
  let top := Tree.subst wh.base wh (wt.convert wh.symm) r
  let w := top.convert ((Tree.actComp A (.weaken b) r).trans e)
  exact ⟨u.left,u.right.more b,l,⟨w.symm.trans (g.trans (base.trans ut))⟩⟩

def Form.bind (h : Form E a i) : Base d (X × Word) where
  pt := Slot E a
  link := Along E a
  valid p := E.valid p.pos
  more p b := p.more b
  refl p := ⟨p,p,E.refl p.pos,(p.use .here).elim fun t => ⟨.substId t⟩⟩
  proj p b := ⟨p.more b,p,E.proj p.pos b,p.weaken .here b⟩
  pair r b k := Along.pair h r b k
  typing u := E.typing u.base
  fst u := u.left
  snd u := u.right
  change := Along.change h
  chain := Along.comp h

theorem Form.drop (h : Form E a i) : Arrow h.bind E Prod.fst :=
  ⟨fun p => p.pos,fun v => v.base⟩

theorem Form.var (h : Form E a i) : TermAt h.bind Prod.snd (a ∘ Prod.fst) :=
  ⟨fun p => p.use .here,fun v => v.top⟩

theorem TermAt.slot (s : TermAt E f a) (p : E.pt Γ x) : Slot E a Γ (x,f x) :=
  ⟨p,fun l => s.has (l.extend p),fun l b => s.sub (E.proj (l.extend p) b)⟩

theorem TermAt.insert (s : TermAt E f a) (h : Form E a i) :
    Arrow E h.bind (fun x => (x,f x)) :=
  ⟨s.slot,fun l => ⟨s.slot (E.fst l),s.slot (E.snd l),l,s.sub l⟩⟩

end GeneralIIR.Section

/-! Fresh variables include the displayed type of every weakening. -/
namespace GeneralIIR.Section

variable {d : Display} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

def bound (A : Word) (n : Nat) : Word
  | [] => .q
  | _ :: Δ => if Δ.length ≤ n then .q else .sub Δ (A Δ) (bound A n Δ) .p

theorem boundErase (A : Word) (n : Nat) (Γ : Context) :
    (bound A n Γ).erase = IIR.Write.bound n Γ.length := by
  induction Γ with
  | nil => simp [bound,IIR.Write.bound,IIR.Expr.var,Term.erase]
  | cons D Γ ih =>
    rw [bound]
    split
    next h =>
      unfold IIR.Write.bound
      rw [show (D :: Γ).length - n - 1 = 0 by simp only [List.length_cons]; omega]
      rfl
    next h =>
      change IIR.Expr.wk (bound A n Γ).erase = _
      rw [ih]
      unfold IIR.Write.bound
      rw [show (D :: Γ).length - n - 1 = (Γ.length - n - 1)+1 by
        simp only [List.length_cons]; omega]
      rfl

theorem newest (A : Word) (Γ : Context) (D : Term) :
    bound A Γ.length (D :: Γ) = .q :=
  by rw [bound,ite_eq_left (Nat.le_refl _)]

theorem behind {A : Word} {C D : Term} (v : Later d (C :: Γ) Δ) :
    bound A Γ.length (D :: Δ) = .sub Δ (A Δ) (bound A Γ.length Δ) .p := by
  have b := v.length
  simp only [List.length_cons] at b
  rw [bound,ite_eq_right (Nat.not_le_of_lt b)]

theorem Form.young (h : Form E a i) (p : E.pt Γ x) (v : Later d (a x Γ :: Γ) Δ) :
    Check d (.has Δ (bound (a x) Γ.length Δ) (a x Δ)) := by
  obtain ⟨l⟩ := h.has p
  induction v with
  | here =>
    rw [newest]
    obtain ⟨k⟩ := h.sub (E.proj p l)
    exact ⟨(Tree.last l).convert k⟩
  | more r b t =>
    rw [behind r]
    obtain ⟨g⟩ := t
    let q := r.extend (E.more p l)
    obtain ⟨m⟩ := h.has q
    obtain ⟨k⟩ := h.sub (E.proj q b)
    exact ⟨(Tree.reflSubst m g (.weaken b)).convert k⟩

theorem Form.fresh (h : Form E a i) (p : E.pt Γ x) :
    h.bind.pt (a x Γ :: Γ) (x,bound (a x) Γ.length) := by
  obtain ⟨l⟩ := h.has p
  refine ⟨E.more p l,fun v => h.young p v,?_⟩
  intro Δ D j v b
  change Check d (.term _ _ (bound (a x) Γ.length (D :: Δ)) _)
  rw [behind v]
  obtain ⟨g⟩ := h.young p v
  let q := v.extend (E.more p l)
  obtain ⟨m⟩ := h.has q
  obtain ⟨k⟩ := h.sub (E.proj q b)
  exact ⟨(Tree.reflSubst m g (.weaken b)).convert k⟩

theorem Form.visit (h : Form E a i) (p : E.pt Γ x) (s : TermAt E f a) :
    h.bind.link Γ (x,f x) (a x Γ :: Γ) (x,bound (a x) Γ.length)
      (.atArg (a x Γ) (f x Γ)) := by
  obtain ⟨l⟩ := h.has p
  obtain ⟨t⟩ := s.has p
  let k := t.convert l.actId.symm
  refine ⟨s.slot p,h.fresh p,E.pair (E.refl p) l k,?_⟩
  change Check d (.term _ (.sub _ _ (bound (a x) Γ.length (a x Γ :: Γ)) _) _ _)
  rw [newest]
  obtain ⟨e⟩ := h.sub (E.proj p l)
  let r := Tree.argument l t
  let fix := (Tree.subst e.base e (.last l) r).convert
    ((Tree.actComp l (.weaken l) r).trans
      ((l.action (Tree.first l (.identity l.base) k)).trans l.actId))
  exact ⟨fix.symm.trans ((Tree.second l (.identity l.base) k).convert l.actId)⟩

theorem Form.lift (h : Form E a i) (v : E.link Γ x Δ y σ) :
    h.bind.link (a x Γ :: Γ) (x,bound (a x) Γ.length)
      (a y Δ :: Δ) (y,bound (a y) Δ.length) (.lift Γ (a y Δ) σ) := by
  obtain ⟨l⟩ := h.has (E.fst v)
  obtain ⟨r⟩ := h.has (E.snd v)
  let e := E.proj (E.fst v) l
  let c := E.chain v e
  obtain ⟨g⟩ := h.sub e
  obtain ⟨m⟩ := h.sub c
  let k := ((Tree.last l).convert g).convert m.symm
  refine ⟨h.fresh (E.fst v), h.fresh (E.snd v),E.pair c r k,?_⟩
  change Check d (.term _ (.sub _ _ (bound (a y) Δ.length (a y Δ :: Δ)) _)
    (bound (a x) Γ.length (a x Γ :: Γ)) _)
  rw [newest,newest]
  obtain ⟨h'⟩ := h.sub (E.proj (E.snd v) r)
  obtain ⟨q⟩ := E.typing c
  let s := Tree.snoc r q k
  let fix := (Tree.subst h'.base h' (.last r) s).convert
    ((Tree.actComp r (.weaken r) s).trans ((r.action (Tree.first r q k)).trans m))
  exact ⟨fix.symm.trans ((Tree.second r q k).convert m)⟩

end GeneralIIR.Section

/-! Naturality of binary application as a theorem of the labelled rules. -/
namespace GeneralIIR.Tree

variable {d : Display} {Γ Δ : Context} {A B t f : Term} {i j : Nat} {σ : Arr}

def plug (a : Tree d (.ty Δ A i)) (v : Tree d (.has Δ t A)) (s : Tree d (.map Γ σ Δ)) :
    Tree d (.arrow Γ (.comp Δ (.atArg A t) σ)
      (.comp (pull Δ i A σ :: Γ) (.lift Γ A σ) (.atArg (pull Δ i A σ) (.sub Δ A t σ)))
      (A :: Δ)) :=
  let v₀ := v.convert a.actId.symm
  let x := snocComp a (identity a.base) v₀ s
  let e := leftId s
  let q₀ := (subst a.base a.actId v₀ s).convert (actComp a (identity a.base) s)
  let left := x.arrowTrans (snoc a e q₀)
  let a₁ := action a s
  let t₁ := reflSubst a v s
  let u := weaken a₁
  let p := comp s.fromCtx s u
  let q := (last a₁).convert (actComp a s u)
  let v₁ := t₁.convert a₁.actId.symm
  let k := argument a₁ t₁
  let j₁ := first a₁ (identity s.fromCtx) v₁
  let j₂ := (second a₁ (identity s.fromCtx) v₁).convert a₁.actId
  let y := snocComp a p q k
  let g := (assoc s u k).arrowTrans ((comp s.fromCtx s j₁).arrowTrans (rightId s))
  let src := subst u.fromCtx (actComp a s u).symm q k
  let eq := ((src.convert ((actComp a p k).trans (action a g))).trans j₂).convert (action a g).symm
  let right := y.arrowTrans (snoc a g eq)
  left.arrowTrans right.arrowSymm

def appSub (a : Tree d (.ty Δ A i)) (b : Tree d (.ty (A :: Δ) B j))
    (f₀ : Tree d (.has Δ f (.pi A B))) (r : Tree d (.has Δ t A)) (s : Tree d (.map Γ σ Δ)) :
    Tree d (.term Γ (.sub Δ (inst Δ j A B t) (.app A B f t) σ)
      (.app (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))
        (.sub Δ (.pi A B) f σ) (.sub Δ A t σ)) (pull Δ j (inst Δ j A B t) σ)) :=
  let t₁ := reflSubst a r s
  let a₁ := action a s
  let m := lifted a s
  let b₁ := action b m
  let u := argument a r
  let v := argument a₁ t₁
  let cmp := plug a r s
  let w := atLast a b f₀
  let ba := instantiate a b r
  let lhs := reflSubst ba ((app a b (eta a b f₀).symm r).trans (beta a b w r)) s
  let l := ((lamSub a b w s).symm.trans (reflSubst (pi a b) (eta a b f₀) s)).convert
    (piSub a b s)
  let rhs := (app a₁ b₁ l t₁).symm.trans (beta a₁ b₁ (reflSubst b w m) t₁)
  let e := actComp b u s
  let g := actComp b m v
  let x := ((lhs.convert e).trans (substComp b w u s)).trans (subst w.base b w cmp)
  let y := ((rhs.convert g).trans (substComp b w m v)).convert (action b cmp).symm
  (x.trans y.symm).convert e.symm

end GeneralIIR.Tree

/-! Open Π formation, abstraction and β with all domain annotations present. -/
namespace GeneralIIR.Section

variable {d : Display} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

def openBody (a : Obj X) (b : Body X) (x : X) (Γ : Context) : Term :=
  b (x,bound (a x) Γ.length) (a x Γ :: Γ)

def prod (a : Obj X) (b : Body X) : Obj X :=
  fun x Γ => .pi (a x Γ) (openBody a b x Γ)

def abs (a : Obj X) (b v : Body X) : Obj X :=
  fun x Γ => .lam (a x Γ) (openBody a b x Γ) (openBody a v x Γ)

def act (a : Obj X) (b : Body X) (f t : Obj X) : Obj X :=
  fun x Γ => .app (a x Γ) (openBody a b x Γ) (f x Γ) (t x Γ)

def fill (b : Body X) (t : Obj X) : Obj X := fun x => b (x,t x)

variable (h : Form E a i) (k : Form h.bind B j)
include h k

theorem makePi : Form E (prod a B) (max i j) := by
  constructor
  · intro Γ x p
    obtain ⟨l⟩ := h.has p
    obtain ⟨m⟩ := k.has (h.fresh p)
    exact ⟨.pi l m⟩
  · intro Γ x Δ y σ r
    obtain ⟨l⟩ := h.has (E.snd r)
    obtain ⟨m⟩ := k.has (h.fresh (E.snd r))
    obtain ⟨s⟩ := E.typing r
    obtain ⟨e⟩ := h.sub r
    obtain ⟨v⟩ := k.sub (h.lift r)
    let p := Tree.changeBase (.extend s.fromCtx e.symm) v
    exact ⟨(Tree.piSub l m s).trans (.pi e p)⟩

theorem lambda (w : TermAt h.bind C B) : TermAt E (abs a B C) (prod a B) := by
  constructor
  · intro Γ x p
    obtain ⟨l⟩ := h.has p
    obtain ⟨m⟩ := k.has (h.fresh p)
    obtain ⟨t⟩ := w.has (h.fresh p)
    exact ⟨.lam l m t⟩
  · intro Γ x Δ y σ r
    obtain ⟨l⟩ := h.has (E.snd r)
    obtain ⟨m⟩ := k.has (h.fresh (E.snd r))
    obtain ⟨t⟩ := w.has (h.fresh (E.snd r))
    obtain ⟨s⟩ := E.typing r
    obtain ⟨e⟩ := h.sub r
    obtain ⟨v⟩ := k.sub (h.lift r)
    obtain ⟨p⟩ := w.sub (h.lift r)
    let c := Tree.extend s.fromCtx e.symm
    let f := (Tree.lamSub l m t s).convert (.piSub l m s)
    let g := Tree.changeBase c v
    let l' := Tree.lam e g (.changeBase c (p.convert v.symm))
    exact ⟨(f.trans l').convert (.pi e g)⟩

theorem beta (p : TermAt h.bind C B) (w : TermAt E t a) :
    EqAt E (act a B (abs a B C) t) (fill C t) (fill B t) := by
  intro Γ x r
  obtain ⟨l⟩ := h.has r
  obtain ⟨m⟩ := k.has (h.fresh r)
  obtain ⟨v⟩ := p.has (h.fresh r)
  obtain ⟨s⟩ := w.has r
  obtain ⟨e⟩ := k.sub (h.visit r w)
  obtain ⟨z⟩ := p.sub (h.visit r w)
  exact ⟨((Tree.beta l m v s).convert e).trans z⟩

theorem applyEq (p : EqAt E f g (prod a B)) (w : TermAt E t a) (r : EqAt E t u a) :
    EqAt E (act a B f t) (act a B g u) (fill B t) := by
  intro Γ x q
  obtain ⟨l⟩ := h.has q
  obtain ⟨m⟩ := k.has (h.fresh q)
  obtain ⟨v⟩ := p q
  obtain ⟨s⟩ := r q
  obtain ⟨e⟩ := k.sub (h.visit q w)
  exact ⟨(Tree.app l m v s).convert e⟩

omit k in
theorem specialize (s : TermAt h.bind C B) (t : TermAt E f a) :
    TermAt E (fill C f) (fill B f) :=
  s.pull (t.insert h)

end GeneralIIR.Section

/-! Application with conversion of both source and target displays. -/
namespace GeneralIIR.Section

variable {d : Display} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

theorem TermAt.same (p : TermAt E f a) : EqAt E f f a := fun h => p.has h

theorem EqAt.convert (p : EqAt E f g a) (e : Same E a b i) : EqAt E f g b := by
  intro Γ x h
  obtain ⟨a⟩ := p h
  obtain ⟨b⟩ := e h
  exact ⟨a.convert b⟩

theorem EqAt.other (h : Form E a i) (u : TermAt E f a) (p : EqAt E f g a) :
    TermAt E g a := by
  constructor
  · intro Γ x e
    obtain ⟨w⟩ := p e
    exact ⟨w.right⟩
  · intro Γ x Δ y σ r
    obtain ⟨t⟩ := p (E.snd r)
    obtain ⟨v⟩ := p (E.fst r)
    obtain ⟨l⟩ := h.has (E.snd r)
    obtain ⟨e⟩ := h.sub r
    obtain ⟨s⟩ := E.typing r
    obtain ⟨k⟩ := u.sub r
    exact ⟨((Tree.reflSubst l t.symm s).convert e).trans (k.trans v)⟩

theorem applyTerm (h : Form E a i) (k : Form h.bind B j)
    (u : TermAt E f (prod a B)) (t : TermAt E g a) :
    TermAt E (act a B f g) (fill B g) := by
  constructor
  · exact fun p => applyEq h k u.same t t.same p
  · intro Γ x Δ y σ r
    let p := E.snd r
    let q := E.fst r
    obtain ⟨A⟩ := h.has p
    obtain ⟨D⟩ := k.has (h.fresh p)
    obtain ⟨s⟩ := E.typing r
    obtain ⟨F⟩ := u.has p
    obtain ⟨T⟩ := t.has p
    obtain ⟨e⟩ := k.sub (h.visit p t)
    obtain ⟨v⟩ := k.sub ((t.insert h).link r)
    let natural := (Tree.action e s).trans v
    let first := Tree.subst A.base e (.app A D F T) s
    let start := (first.symm.trans (Tree.appSub A D F T s)).convert natural
    obtain ⟨eA⟩ := h.sub r
    obtain ⟨eD⟩ := k.sub (h.lift r)
    let change := Tree.extend s.fromCtx eA.symm
    let cmp := Tree.changeBase change eD
    obtain ⟨eF⟩ := u.sub r
    obtain ⟨eT⟩ := t.sub r
    let pair := Tree.pi eA cmp
    let next := Tree.app eA cmp (eF.convert pair.symm) (eT.convert eA.symm)
    obtain ⟨w⟩ := k.sub (h.visit q t)
    let sec := Tree.snoc eA (.identity s.fromCtx)
      ((eT.convert eA.symm).convert eA.left.actId.symm)
    let term := Tree.subst change.contextSymm (.univ j cmp.base) cmp sec
    let target := (term.convert (.univSub j sec.firstMap)).trans w
    exact ⟨start.trans (next.convert target)⟩

end GeneralIIR.Section

/-! Using a closed declaration at every assignment. The declaration used in the
syntax is a single term read at the empty context, while an occurrence at Γ
is typed by an explicitly transported representative. -/
namespace GeneralIIR.Section

variable {d : Display} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

def K (t : Word) : Obj X := fun _ => t

def cst (s : IIR.Symbol) : Word := fun _ => .const s

def Declared (d : Display) (s : IIR.Symbol) (A : Word) (i : Nat) : Prop :=
  d.level s = i ∧ d.type s = A []

theorem pointMap (E : Base d X) : Arrow E (point d) (fun _ => ()) :=
  ⟨fun e => E.valid e, fun r => E.typing r⟩

theorem fixed {A : Word} (E : Base d X) (p : Form (point d) (K A) i) :
    Form E (K A) i :=
  p.pull (pointMap E)

theorem declared {s : IIR.Symbol} {A : Word} (E : Base d X)
    (k : Declared d s A i) (p : Form (point d) (K A) i) :
    TermAt E (K (cst s)) (K A) := by
  have c : Check d (.ty [] (d.type s) (d.level s)) := by
    rw [k.1,k.2]
    exact p.has (Γ := []) (x := ()) ⟨.empty⟩
  have eq : ∀ {Γ x}, E.pt Γ x → Check d (.term Γ (d.localType s) (A Γ) (.U i)) := by
    intro Γ x h
    obtain ⟨g⟩ := E.valid h
    unfold Display.localType
    rw [k.1,k.2]
    exact p.sub (Γ := Γ) (Δ := []) (x := ()) (y := ()) (σ := .nil) ⟨.terminal g⟩
  obtain ⟨a₀⟩ := c
  constructor
  · intro Γ x h
    obtain ⟨g⟩ := E.valid h
    obtain ⟨e⟩ := eq h
    exact ⟨(Tree.constant s g a₀).convert e⟩
  · intro Γ x Δ y σ r
    obtain ⟨u⟩ := E.typing r
    obtain ⟨p₀⟩ := eq (E.snd r)
    obtain ⟨q₀⟩ := eq (E.fst r)
    obtain ⟨w⟩ := (fixed E p).sub r
    let actual := Tree.constSub s u.fromCtx u a₀
    let change := Tree.subst u.toCtx p₀.symm ((Tree.constant s u.toCtx a₀).convert p₀) u
    exact ⟨(change.convert w).trans (actual.convert q₀)⟩

def Computed (d : Display) (r : IIR.Rule) (A t u : Word) : Prop :=
  d.lawType r = A [] ∧ d.lhs r = t [] ∧ d.rhs r = u []

theorem computation {r : IIR.Rule} {A t u : Word}
    (E : Base d X) (e : Computed d r A t u)
    (a₀ : Form (point d) (K A) i)
    (v : TermAt (point d) (K t) (K A)) (w : TermAt (point d) (K u) (K A)) :
    EqAt E (K t) (K u) (K A) := by
  have empty : (point d).pt [] () := ⟨.empty⟩
  obtain ⟨z⟩ := a₀.has empty
  obtain ⟨l⟩ := v.has empty
  obtain ⟨m⟩ := w.has empty
  have main : Check d (.term [] (t []) (u []) (A [])) := by
    rw [← e.1,← e.2.1,← e.2.2]
    refine ⟨.compute (i := i) r ?_ ?_ ?_⟩
    · rw [e.1]; exact z
    · rw [e.1,e.2.1]; exact l
    · rw [e.1,e.2.2]; exact m
  obtain ⟨law⟩ := main
  intro Γ x p
  obtain ⟨c⟩ := E.valid p
  have h : (point d).link Γ () [] () .nil := ⟨.terminal c⟩
  obtain ⟨a⟩ := a₀.sub h
  obtain ⟨b⟩ := v.sub h
  obtain ⟨f⟩ := w.sub h
  exact ⟨b.symm.trans (((Tree.reflSubst z law (.terminal c)).convert a).trans f)⟩

end GeneralIIR.Section
