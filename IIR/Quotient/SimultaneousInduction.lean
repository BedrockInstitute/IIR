module

public import IIR.Quotient.Judgments

@[expose] public section

set_option autoImplicit false

/-! Substructures of the quotient. Only the unary application is required. No closure assumption mentions a word, a choice of representatives or a derivation. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display}

structure Predicates (d : Display) where
  c : Ctx d → Prop
  h : ∀ {Γ Δ : Ctx d}, Hom Γ Δ → Prop
  t : ∀ {Γ : Ctx d} {i}, Family Γ i → Prop
  v : ∀ {Γ : Ctx d} {i} {A : Family Γ i}, Value A → Prop

namespace Predicates

variable (P : Predicates d)

def map {Γ Δ : Ctx d} (f : Hom Γ Δ) := P.c Γ ∧ P.c Δ ∧ P.h f
def ty {Γ : Ctx d} {i} (A : Family Γ i) := P.c Γ ∧ P.t A
def tm {Γ : Ctx d} {i} {A : Family Γ i} (u : Value A) := P.ty A ∧ P.v u

end Predicates

structure Subsyntax (D : Domain d) extends Predicates d where
  base : c (empty d)
  stop {Γ : Ctx d} : c Γ → h (terminal Γ)
  units {Γ : Ctx d} : c Γ → h (identity Γ)
  compose {Γ Δ Θ : Ctx d} {f : Hom Δ Θ} {g : Hom Γ Δ} :
    toPredicates.map f → toPredicates.map g → h (comp f g)
  shift {Γ Δ : Ctx d} {i} {A : Family Δ i} {f : Hom Γ Δ} :
    toPredicates.ty A → toPredicates.map f → t (image A f)
  act {Γ Δ : Ctx d} {i} {A : Family Δ i} {u : Value A} {f : Hom Γ Δ} :
    toPredicates.tm u → toPredicates.map f → v (action u f)
  extend {Γ : Ctx d} {i} {A : Family Γ i} : toPredicates.ty A → c (ext A)
  first {Γ : Ctx d} {i} {A : Family Γ i} : toPredicates.ty A → h (drop A)
  second {Γ : Ctx d} {i} {A : Family Γ i} : toPredicates.ty A → v (last A)
  pair {Γ Δ : Ctx d} {i} {A : Family Δ i} {f : Hom Γ Δ} {u : Value (image A f)} :
    toPredicates.map f → toPredicates.ty A → toPredicates.tm u → h (append f A u)
  univ {Γ : Ctx d} (i : Nat) : c Γ → t (uni Γ i)
  naming {Γ : Ctx d} {i} {A : Family Γ i} : toPredicates.ty A → v (code A)
  reading {Γ : Ctx d} {i} {u : Value (uni Γ i)} : toPredicates.tm u → t (decode u)
  prod {Γ : Ctx d} {i j} {A : Family Γ i} {B : Family (ext A) j} :
    toPredicates.ty A → toPredicates.ty B → t (product A B)
  abstracting {Γ : Ctx d} {i j} {A : Family Γ i} {B : Family (ext A) j} {u : Value B} :
    toPredicates.ty A → toPredicates.tm u → v (lam A B u)
  applying {Γ : Ctx d} {i j} {A : Family Γ i} {B : Family (ext A) j} {f : Value (product A B)} :
    toPredicates.ty A → toPredicates.ty B → toPredicates.tm f → v (openFn A B f)
  symbol (s : IIR.Symbol) : toPredicates.ty (target D s) → v (primitive D s)

end GeneralIIR.CwF

/-! Membership at any chosen representative, including changes of both endpoints. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Subsyntax
variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}
variable {D : Domain d} {P : Subsyntax D}

def C (P : Subsyntax D) (g : Context) := ∃ Γ : Ctx d, Name₀ Γ g ∧ P.c Γ
def H (P : Subsyntax D) (g : Context) (s : Arr) (h : Context) :=
  ∃ (Γ Δ : Ctx d) (f : Hom Γ Δ), Name₀ Γ g ∧ Name₀ Δ h ∧ Name₁ f s ∧ P.map f
def T (P : Subsyntax D) (g : Context) (a : Term) (i : Nat) :=
  ∃ (Γ : Ctx d) (A : Family Γ i), Name₀ Γ g ∧ Name₂ A a ∧ P.ty A
def V (P : Subsyntax D) (g : Context) (x a : Term) :=
  ∃ (Γ : Ctx d) (i : Nat) (A : Family Γ i) (u : Value A),
      Name₀ Γ g ∧ Name₂ A a ∧ Name₃ u x ∧ P.tm u

theorem C.take (u : P.C g) (p : Name₀ Γ g) : P.c Γ := by
  obtain ⟨Δ,q,b⟩ := u
  exact same q p ▸ b

theorem T.over (u : P.T g a i) (p : Name₀ Γ g) :
    ∃ A : Family Γ i, Name₂ A a ∧ P.ty A := by
  obtain ⟨Γ',A',p',q',b⟩ := u
  cases same p' p
  exact ⟨A',q',b⟩

theorem V.over {A : Family Γ i} (u : P.V g x a) (p : Name₀ Γ g) (q : Name₂ A a) :
    ∃ v : Value A, Name₃ v x ∧ P.tm v := by
  obtain ⟨Γ',j,A',u',p',q',k',b⟩ := u
  cases same p' p
  obtain ⟨a₀⟩ := well q p
  obtain ⟨a₁⟩ := well q' p
  cases Grade.unique a₀ a₁
  cases same q' q
  exact ⟨u',k',b⟩

theorem H.over (u : P.H g s h) (p : Name₀ Γ g) (q : Name₀ Δ h) :
    ∃ f : Hom Γ Δ, Name₁ f s ∧ P.map f := by
  obtain ⟨Γ',Δ',f',p',q',k',b⟩ := u
  cases same p' p
  cases same q' q
  exact ⟨f',k',b⟩

theorem H.take {f : Hom Γ Δ} (u : P.H g s h)
    (p : Name₀ Γ g) (q : Name₀ Δ h) (k : Name₁ f s) : P.map f := by
  obtain ⟨_,n,b⟩ := u.over p q
  exact same n k ▸ b

theorem T.take {A : Family Γ i} (u : P.T g a i)
    (p : Name₀ Γ g) (q : Name₂ A a) : P.ty A := by
  obtain ⟨_,n,b⟩ := u.over p
  exact same n q ▸ b

theorem V.take {A : Family Γ i} {u : Value A} (l : P.V g x a)
    (p : Name₀ Γ g) (q : Name₂ A a) (k : Name₃ u x) : P.tm u := by
  obtain ⟨_,n,b⟩ := l.over p q
  exact same n k ▸ b

theorem C.next (u : P.C g) (e : Tree d (.context g h)) : P.C h := by
  obtain ⟨Γ,p,c⟩ := u
  exact ⟨Γ,move p ⟨e⟩,c⟩

theorem H.next (u : P.H g s h) (e : Tree d (.arrow g s t h)) : P.H g t h := by
  obtain ⟨Γ,Δ,f,p,q,k,c⟩ := u
  exact ⟨Γ,Δ,f,p,q,move k (homAt p q e),c⟩

theorem H.base (u : P.H g s h) (e : Tree d (.context g r))
    (v : Tree d (.context h m)) : P.H r s m := by
  obtain ⟨Γ,Δ,f,p,q,k,c⟩ := u
  exact ⟨Γ,Δ,f,move p ⟨e⟩,move q ⟨v⟩,k,c⟩

theorem V.next (u : P.V g x a) (e : Tree d (.term g x y a)) : P.V g y a := by
  obtain ⟨Γ,l,A,v,p,q,k,c⟩ := u
  exact ⟨Γ,l,A,v,p,q,move k (valueAt p q e),c⟩

theorem V.base (u : P.V g x a) (e : Tree d (.context g h)) : P.V h x a := by
  obtain ⟨Γ,l,A,v,p,q,k,c⟩ := u
  exact ⟨Γ,l,A,v,move p ⟨e⟩,q,k,c⟩

theorem V.cast (u : P.V g x a) (e : Tree d (.term g a b (.U i))) : P.V g x b := by
  obtain ⟨Γ,l,A,v,p,q,k,c⟩ := u
  obtain ⟨a₀⟩ := well q p
  cases Grade.unique e.left a₀
  exact ⟨Γ,i,A,v,p,move q (typeAt p e),k,c⟩

end Subsyntax

end GeneralIIR.CwF

/-! Formation under context extension and substitution. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Subsyntax
variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}
variable {D : Domain d} {P : Subsyntax D}

theorem T.base (u : P.T g a i) : P.C g := by
  obtain ⟨Γ,A,p,_,h⟩ := u
  exact ⟨Γ,p,h.1⟩

theorem T.code (u : P.T g a i) : P.V g a (.U i) := by
  obtain ⟨Γ,A,p,q,G⟩ := u
  exact ⟨Γ,_,_,_,p,uniName Γ i,codeName q,⟨G.1,P.univ _ G.1⟩,P.naming G⟩

theorem V.read (u : P.V g a (.U i)) : P.T g a i := by
  obtain ⟨Γ,_,_,_,p,_⟩ := id u
  obtain ⟨v,r,G⟩ := u.over p (uniName Γ i)
  exact ⟨Γ,_,p,decodeName r,G.1.1,P.reading G⟩

theorem T.extend (u : P.T g a i) : P.C (a :: g) := by
  obtain ⟨Γ,A,p,q,G⟩ := u
  exact ⟨_,extName p q,P.extend G⟩

theorem C.terminal (u : P.C g) : P.H g .nil [] := by
  obtain ⟨Γ,p,c⟩ := u
  exact ⟨Γ,_,_,p,emptyName d,nilName Γ,c,P.base,P.stop c⟩

theorem C.id (u : P.C g) : P.H g .id g := by
  obtain ⟨Γ,p,c⟩ := u
  exact ⟨Γ,Γ,_,p,p,idName Γ,c,c,P.units c⟩

theorem H.compose (f : P.H h s r) (u : P.H g t h) : P.H g (.comp h s t) r := by
  obtain ⟨Δ,Θ,b,p,q,n,G⟩ := f
  obtain ⟨Γ,_,_,w,_⟩ := id u
  obtain ⟨e,v,J⟩ := u.over w p
  exact ⟨Γ,Θ,_,w,q,compName p n v,J.1,G.2.1,P.compose G J⟩

theorem T.drop (u : P.T g a i) : P.H (a :: g) .p g := by
  obtain ⟨Γ,A,p,q,G⟩ := u
  exact ⟨_,Γ,_,extName p q,p,dropName A,P.extend G,G.1,P.first G⟩

theorem T.last (u : P.T g a i) : P.V (a :: g) .q (pull g i a .p) := by
  obtain ⟨Γ,A,p,q,G⟩ := u
  have c := P.extend G
  have f : P.map (GeneralIIR.CwF.drop A) := ⟨c,G.1,P.first G⟩
  exact ⟨_,i,_,_,extName p q,imageName p q (dropName A),lastName A,
    ⟨c,P.shift G f⟩,P.second G⟩

theorem H.append (f : P.H g s h) (t : P.T h a i)
    (u : P.V g x (pull h i a s)) : P.H g (.snoc a s x) (a :: h) := by
  obtain ⟨Γ,Δ,b,p,q,n,G⟩ := f
  obtain ⟨A,r,I⟩ := t.over q
  obtain ⟨v,k,J⟩ := u.over p (imageName q r n)
  exact ⟨Γ,_,_,p,extName q r,appendName r n k,G.1,P.extend I,P.pair G I J⟩

theorem V.act (u : P.V h x a) (t : P.T h a i) (f : P.H g s h) :
    P.V g (.sub h a x s) (pull h i a s) := by
  obtain ⟨Γ,Δ,b,p,q,n,G⟩ := f
  obtain ⟨A,r,I⟩ := t.over q
  obtain ⟨v,k,J⟩ := u.over q r
  exact ⟨Γ,i,_,_,p,imageName q r n,actName q r k n,⟨G.1,P.shift I G⟩,P.act J G⟩

theorem C.uni (u : P.C g) (i : Nat) : P.T g (.U i) (i+1) := by
  obtain ⟨Γ,p,c⟩ := u
  exact ⟨Γ,_,p,uniName Γ i,c,P.univ _ c⟩

theorem T.shift (u : P.T h a i) (f : P.H g s h) : P.T g (pull h i a s) i := by
  obtain ⟨Γ,Δ,b,p,q,n,G⟩ := f
  obtain ⟨A,r,I⟩ := u.over q
  exact ⟨Γ,_,p,imageName q r n,G.1,P.shift I G⟩

theorem V.type (u : P.V g x a) (b : Tree d (.ty g a i)) : P.T g a i := by
  obtain ⟨Γ,l,A,v,p,q,n,G⟩ := u
  obtain ⟨a₀⟩ := well q p
  cases Grade.unique b a₀
  exact ⟨Γ,A,p,q,G.1⟩

end Subsyntax

end GeneralIIR.CwF

/-! Obtaining binary application from the unary operation in a substructure. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Subsyntax
variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}
variable {D : Domain d} {P : Subsyntax D}

theorem T.prod (u : P.T g a i) (v : P.T (a :: g) b j) :
    P.T g (.pi a b) (max i j) := by
  obtain ⟨Γ,A,p,q,G⟩ := u
  obtain ⟨B,n,I⟩ := v.over (extName p q)
  exact ⟨Γ,_,p,piName q n,G.1,P.prod G I⟩

theorem T.lam (u : P.T g a i) (v : P.T (a :: g) b j) (w : P.V (a :: g) x b) :
    P.V g (.lam a b x) (.pi a b) := by
  obtain ⟨Γ,A,p,q,G⟩ := u
  obtain ⟨B,n,I⟩ := v.over (extName p q)
  obtain ⟨t,l,J⟩ := w.over (extName p q) n
  exact ⟨Γ,_,_,_,p,piName q n,lamName q n l,⟨G.1,P.prod G I⟩,P.abstracting G J⟩

theorem T.apply (u : P.T g a i) (v : P.T (a :: g) b j) (w : P.V g x (.pi a b))
    (e : P.V g y a) : P.V g (.app a b x y) (inst g j a b y) := by
  obtain ⟨Γ,A,p,q,G⟩ := u
  obtain ⟨B,n,I⟩ := v.over (extName p q)
  obtain ⟨t,l,J⟩ := w.over p (piName q n)
  obtain ⟨r,k,V⟩ := e.over p q
  have c : P.tm (along (imageId A).symm r) := by
    suffices f : ∀ {B : Family Γ i} (e : A = B), P.tm (along e r) from f _
    rintro B rfl
    exact V
  have m : P.map (argument A r) := ⟨G.1,I.1,P.pair ⟨G.1,G.1,P.units G.1⟩ G c⟩
  have j₀ : P.tm (openFn A B t) := ⟨I,P.applying G I J⟩
  refine ⟨Γ,j,_,_,p,imageName (extName p q) n (argumentName q k),appName q n l k,
    ⟨G.1,P.shift I m⟩,?_⟩
  rw [applicationDerived]
  exact P.act j₀ m

theorem T.constant (u : P.C g) (s : IIR.Symbol) (i₀ : P.T [] (d.type s) (d.level s)) :
    P.V g (.const s) (d.localType s) := by
  obtain ⟨Γ,p,c⟩ := u
  let p₀ := i₀.take (emptyName d) (targetName D s)
  have r : P.map (terminal Γ) := ⟨c,P.base,P.stop c⟩
  have v : P.tm (primitive D s) := ⟨p₀,P.symbol s p₀⟩
  refine ⟨Γ,_,_,_,p,localName D s Γ,constantName D s Γ,⟨c,P.shift p₀ r⟩,?_⟩
  rw [← constantAsPull]
  exact P.act v r

end Subsyntax

end GeneralIIR.CwF

/-! No proper substructure of the syntax. Each rule is checked on its source judgement. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Subsyntax
variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}
variable {D : Domain d} {P : Subsyntax D}

def hit (P : Subsyntax D) : Cell → Prop
  | .context g _ => P.C g
  | .arrow g s _ h => P.H g s h
  | .term g x _ a => P.V g x a

theorem all (P : Subsyntax D) {c : Cell} (e : Tree d c) : P.hit c := by
  induction e with
  | empty => exact ⟨_,emptyName d,P.base⟩
  | extend _ _ _ v => exact V.read v |>.extend
  | contextSymm c ih => exact C.next ih c
  | contextTrans _ _ x _ => exact x
  | arrowSymm f ih => exact H.next ih f
  | arrowTrans _ _ x _ => exact x
  | symm t ih => exact V.next ih t
  | trans _ _ x _ => exact x
  | changeEnds p q _ _ _ x => exact H.base x p q
  | changeBase p _ _ x => exact V.base x p
  | convert _ e x _ => exact V.cast x e
  | terminal _ x => exact C.terminal x
  | unique _ x => exact x
  | identity _ x => exact C.id x
  | comp _ _ _ _ x y => exact H.compose x y
  | leftId f x => exact H.next x (Tree.leftId f).arrowSymm
  | rightId f x => exact H.next x (Tree.rightId f).arrowSymm
  | assoc _ _ _ x y z => exact H.compose (H.compose x y) z
  | weaken _ x => exact T.drop (V.read x)
  | last _ x => exact T.last (V.read x)
  | snoc _ _ _ a f x => exact H.append f (V.read a) x
  | first a f x _ m _ => exact H.next m (Tree.first a f x).arrowSymm
  | second a f x _ _ u => exact V.next u (Tree.second a f x).symm
  | snocComp _ _ _ _ a f x g => exact H.compose (H.append f (V.read a) x) g
  | snocId a h =>
    exact H.next (C.id (T.extend (V.read h))) (Tree.snocId a).arrowSymm
  | subst _ _ _ _ _ a t f => exact V.act t (V.read a) f
  | substId t x => exact V.next x (Tree.substId t).symm
  | substComp a₀ _ f₀ g₀ a t f g =>
    exact (V.act (V.act t (V.read a) f) (T.shift (V.read a) f) g).cast (a₀.actComp f₀ g₀)
  | univ i _ x => exact T.code (C.uni x i)
  | univSub i f h =>
    obtain ⟨Γ,_,_,p,_,_,G⟩ := h
    exact V.next (T.code (C.uni ⟨Γ,p,G.1⟩ i)) (Tree.univSub i f).symm
  | pi _ _ a b => exact T.code (T.prod (V.read a) (V.read b))
  | piSub _ _ _ a b f => exact T.code (T.shift (T.prod (V.read a) (V.read b)) f)
  | lam _ _ _ a b t => exact T.lam (V.read a) (V.read b) t
  | app _ _ _ _ a b t x => exact T.apply (V.read a) (V.read b) t x
  | beta _ _ _ _ a b t x =>
    exact T.apply (V.read a) (V.read b) (T.lam (V.read a) (V.read b) t) x
  | eta a b f _ _ x => exact V.next x (Tree.eta a b f).symm
  | lamSub _ _ _ _ a b t f =>
    exact V.act (T.lam (V.read a) (V.read b) t) (T.prod (V.read a) (V.read b)) f
  | constant s _ _ g a => exact T.constant g s (V.read a)
  | constSub s g f a c _ v =>
    exact V.next (T.constant c s (V.read v)) (Tree.constSub s g f a).symm
  | compute _ _ _ _ _ t _ => exact t

end Subsyntax

end GeneralIIR.CwF

/-! Simultaneous induction into predicates on all four carriers. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Subsyntax
variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}
variable {D : Domain d} {P : Subsyntax D}

theorem contexts (P : Subsyntax D) (Γ : Ctx d) : P.c Γ := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h⟩ := well p
  exact C.take (P.all h) p

theorem arrows (P : Subsyntax D) (f : Hom Γ Δ) : P.h f := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨s,n⟩ := witness f
  obtain ⟨e⟩ := well n p q
  exact (H.take (P.all e) p q n).2.2

theorem families (P : Subsyntax D) (A : Family Γ i) : P.t A := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,q⟩ := witness A
  obtain ⟨e⟩ := well q p
  exact (T.take (V.read (P.all e)) p q).2

theorem terms (P : Subsyntax D) {A : Family Γ i} (u : Value A) : P.v u := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,q⟩ := witness A
  obtain ⟨x,n⟩ := witness u
  obtain ⟨e⟩ := well n p q
  exact (V.take (P.all e) p q n).2

theorem generated (P : Subsyntax D) :
    (∀ Γ, P.c Γ) ∧
    (∀ {Γ Δ} (σ : Hom Γ Δ), P.h σ) ∧
    (∀ {Γ i} (A : Family Γ i), P.t A) ∧
    (∀ {Γ i} {A : Family Γ i} (t : Value A), P.v t) :=
  ⟨P.contexts,P.arrows,P.families,P.terms⟩

end Subsyntax

end GeneralIIR.CwF
