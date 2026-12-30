import IIR.Terms.Part03

set_option autoImplicit false

section
/-! 原生 IR 与一般 IIR 中一等签名、三个构造子与依赖消去的全部判型边界。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem Algebra.recBeta {l} (m : Algebra E r I O P z y d l) (p : Scheme E r I O)
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    EqAt E (act (runFold r l I O P z y d)
      (fun x => (spec r I O x).recField (a x) (u x) (S x)))
      (act (act (ix r (act d a) u) S) (continued (runFold r l I O P z y d) S))
      (act P (fun x => (spec r I O x).recField (a x) (u x) (S x))) := by
  rcases r with ⟨_|k,i,j⟩
  · exact (((m.start p (deltaLaw E _ l)).arg h).arg t).eq
  · exact ((((m.start p (deltaLaw E _ l)).arg h).arg g).arg t).eq

end Script

end IIR

end

section
/-! 给多次 λ 应用保存每一层 β 证据所需的域与末端。展开后只使用原项。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

structure Flex (E : Base X) (r : Levels) (a e : Obj X) (i : Nat) : Prop
    extends Binder E r a e i where
  across : ∀ {Y : Type} {F : Base Y} {m : Y → X}, Arrow F E m →
    Binder F r (a ∘ m) (e ∘ m) i

theorem Flex.pull {m : Y → X} (h : Flex E r a g i) (p : Arrow F E m) :
    Flex F r (a ∘ m) (g ∘ m) i :=
  ⟨h.across p,fun t => h.across (p.comp t)⟩

theorem Index.flex (p : Index E r I) :
    Flex E r I (fun _ => star 0) (ixLevel r) :=
  ⟨p.binder,fun u => (p.pull u).binder⟩

theorem Index.flexMap (p : Index E r I) (h : Form E a i) :
    Flex E r (fun x => a x ⟶ I x) (fun _ => lam fun _ => star 0) (max i (ixLevel r)) :=
  ⟨p.mapper h,fun u => (p.pull u).mapper (h.wk u)⟩

inductive Body : Type → Type 1 where
  | ret {X : Type} (T t : Obj X) : Body X
  | param {X : Type} (a : Obj X) (c : Body (X × Term)) : Body X
  | opt {X : Type} (r : Levels) (a e : Obj X) (c : Body (X × Term)) : Body X

namespace Body

def term : {X : Type} → Body X → Obj X
  | _, .ret _ t => t
  | _, .param _ b => abs b.term
  | _, .opt r _ e b => optionalLam r e b.term

def type : {X : Type} → Body X → Obj X
  | _, .ret T _ => T
  | _, .param a b => prod a b.type
  | _, .opt r a e b => optional r a e b.type

def Ready : {X : Type} → Body X → Base X → Prop
  | _, .ret T t, E => ∃ i, Form E T i ∧ TermAt E t T
  | _, .param a b, E => ∃ i, ∃ h : Form E a i, b.Ready h.bind
  | _, .opt r a e b, E => ∃ i, ∃ h : Flex E r a e i, b.Ready h.domain.bind

theorem give (h : Form E a i) (t : TermAt E f a) : (ret a f).Ready E := ⟨_,h,t⟩
theorem atParam {b : Body (X × Term)} (h : Form E a i) (t : b.Ready h.bind) :
    (param a b).Ready E := ⟨_,h,t⟩
theorem atOpt {b : Body (X × Term)} (h : Flex E r a g i) (t : b.Ready h.domain.bind) :
    (opt r a g b).Ready E := ⟨_,h,t⟩

theorem Ready.out {p : Body X} (s : p.Ready E) :
    ∃ i, Form E p.type i ∧ TermAt E p.term p.type := by
  induction p with
  | ret => exact s
  | param a p ih =>
    obtain ⟨_,h,b⟩ := s
    obtain ⟨_,d,w⟩ := ih b
    exact ⟨_,makePi h d,lambda h d w⟩
  | opt r a e p ih =>
    obtain ⟨_,h,b⟩ := s
    obtain ⟨_,d,w⟩ := ih b
    exact ⟨_,h.form d,h.intro d w⟩

theorem Ready.has {p : Body X} (s : p.Ready E) : TermAt E p.term p.type := by
  obtain ⟨_,_,q⟩ := s.out
  exact q
end Body

end Script

end IIR

end

section
/-! 在后续语境里搬运整个方法，保留每个依赖参数的判型。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

namespace Body

def reindex : {X Y : Type} → Body Y → (X → Y) → Body X
  | _,_, .ret T t, m => .ret (T ∘ m) (t ∘ m)
  | _,_, .param a b, m => .param (a ∘ m) (b.reindex fun p => (m p.1,p.2))
  | _,_, .opt r a e b, m => .opt r (a ∘ m) (e ∘ m) (b.reindex fun p => (m p.1,p.2))

theorem term_reindex (p : Body Y) (m : X → Y) : (p.reindex m).term = p.term ∘ m := by
  induction p generalizing X with
  | ret => rfl
  | param a b ih => rw [reindex,term,ih]; rfl
  | opt r a e b ih => rw [reindex,term,ih]; rfl

theorem type_reindex (p : Body Y) (m : X → Y) : (p.reindex m).type = p.type ∘ m := by
  induction p generalizing X with
  | ret => rfl
  | param a b ih => rw [reindex,type,ih]; rfl
  | opt r a e b ih => rw [reindex,type,ih]; rfl

theorem Ready.pull {s : X → Y} {p : Body Y} (h : p.Ready F) (a : Arrow E F s) :
    (p.reindex s).Ready E := by
  induction p generalizing X with
  | ret =>
    obtain ⟨i,q,b⟩ := h
    exact give (q.wk a) (b.pull a)
  | param b c ih =>
    obtain ⟨i,q,b⟩ := h
    exact atParam (q.wk a) (ih b (a.pair q))
  | opt r b e c ih =>
    obtain ⟨i,q,b⟩ := h
    exact atOpt (q.pull a) (ih b (a.pair q.domain))

def place (b : Body (X × Term)) (t : Obj X) := b.reindex fun x => (x,t x)
end Body

structure Reduces (E : Base X) (f : Obj X) (b : Body X) : Prop where
  ready : b.Ready E
  equal : EqAt E f b.term b.type

theorem Body.Ready.identity {q : Body X} (h : q.Ready E) :
    Reduces E q.term q := ⟨h,h.has.same⟩

end Script

end IIR

end

section
/-! 方法多次依赖应用的 β 链。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {D : Family X} {e : Obj X}
theorem Binder.congr (h : Binder E r a e i) (b : Form h.domain.bind D j)
    (s : EqAt E f g (optional r a e D)) (t : TermAt E v a) :
    EqAt E (ix r f v) (ix r g v) (fill D v) := by
  rcases r with ⟨_|k,l,m⟩
  · obtain ⟨u,c⟩ := h.trivial rfl
    exact EqAt.conv s (sameFill h.domain b u t (c t))
  · exact applyEq h.domain b s t t.same

variable {B : Body (X × Term)}

theorem Reduces.arg (h : Reduces E f (.param a B)) (t : TermAt E v a) :
    Reduces E (act f v) (B.place v) := by
  obtain ⟨_,u,d⟩ := h.ready
  obtain ⟨_,w,s⟩ := d.out
  refine ⟨d.pull (t.insert u),?_⟩
  rw [Body.place,Body.term_reindex,Body.type_reindex]
  exact (applyEq u w h.equal t t.same).thenEq (beta u w s t)

theorem Reduces.index (h : Reduces E f (.opt r a e B)) (t : TermAt E v a) :
    Reduces E (ix r f v) (B.place v) := by
  obtain ⟨_,u,d⟩ := h.ready
  obtain ⟨_,w,s⟩ := d.out
  refine ⟨d.pull (t.insert u.domain),?_⟩
  rw [Body.place,Body.term_reindex,Body.type_reindex]
  exact (u.congr w h.equal t).thenEq (u.beta w s t)

end Script

end IIR

end

section
/-! 三个子句按原文的实际参数排列，尾端仍保留 P 在相应签名上的应用。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

structure Branches (X : Type) where
  base : X → Term → Term → Term
  arg : X → Term → Term → Term → Term
  step : X → Term → Term → Term → Term → Term

namespace Branches
variable (c : Branches X)

def over (m : Y → X) : Branches Y := ⟨c.base ∘ m,c.arg ∘ m,c.step ∘ m⟩

def terminal (r : Levels) (I O P : Obj X) : Body X :=
  .opt r I (fun _ => star 0)
    (.param (fun q => ix r O (fun _ => q.2) q.1)
      (.ret (fun q => P q.1.1 ⬝ (spec r I O q.1.1).stop q.1.2 q.2)
        (fun q => c.base q.1.1 q.1.2 q.2)))

def ordinaryField (r : Levels) (I O P : Obj X) : Body X :=
  .param (fun _ => U r.i)
    (.param (fun q => q.2 ⟶ sigTy r I O q.1)
      (.param (fun q => pi q.1.2 fun a => P q.1.1 ⬝ (q.2 ⬝ a))
        (.ret (fun q => P q.1.1.1 ⬝ (spec r I O q.1.1.1).arg q.1.1.2 q.1.2)
          (fun q => c.arg q.1.1.1 q.1.1.2 q.1.2 q.2))))

def recursiveField (r : Levels) (I O P : Obj X) : Body X :=
  .param (fun _ => U r.i)
    (.opt r (fun q => q.2 ⟶ I q.1) (fun _ => lam fun _ => star 0)
      (.param (fun q => (spec r I O q.1.1).results q.1.2 q.2 ⟶ sigTy r I O q.1.1)
        (.param (fun q => pi ((spec r I O q.1.1.1).results q.1.1.2 q.1.2) fun x =>
          P q.1.1.1 ⬝ (q.2 ⬝ x))
          (.ret (fun q => P q.1.1.1.1 ⬝ (spec r I O q.1.1.1.1).recField
            q.1.1.1.2 q.1.1.2 q.1.2)
            (fun q => c.step q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)))))

def run (l : Nat) (r : Levels) (I O P : Obj X) : Obj X :=
  runFold r l I O P (c.terminal r I O P).term (c.ordinaryField r I O P).term
    (c.recursiveField r I O P).term

end Branches

end Script

end IIR

end

section
/-! 一次核验子句即可在任意后续环境下形成折叠。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

structure Action (E : Base X) (r : Levels) (I O P : Obj X) (c : Branches X) (l : Nat) : Prop where
  motive : TermAt E P (overSig r I O l)
  base : ∀ {Y : Type} {F : Base Y} {m : Y → X} {z o}, Arrow F E m →
    TermAt F z (I ∘ m) → TermAt F o (ix r (O ∘ m) z) →
    TermAt F (fun t => c.base (m t) (z t) (o t))
      (fun t => P (m t) ⬝ (spec r I O (m t)).stop (z t) (o t))
  arg : ∀ {Y : Type} {F : Base Y} {m : Y → X} {a S h}, Arrow F E m →
    Form F a r.i → TermAt F S (fun t => a t ⟶ sigTy r I O (m t)) →
    TermAt F h (through a (P ∘ m) S) →
    TermAt F (fun t => c.arg (m t) (a t) (S t) (h t))
      (fun t => P (m t) ⬝ (spec r I O (m t)).arg (a t) (S t))
  step : ∀ {Y : Type} {F : Base Y} {m : Y → X} {a u S h}, Arrow F E m →
    Form F a r.i → TermAt F u (fun t => a t ⟶ I (m t)) →
    TermAt F S (fun t => (spec r I O (m t)).results (a t) (u t) ⟶ sigTy r I O (m t)) →
    TermAt F h (through (branchOut r (I ∘ m) (O ∘ m) a u) (P ∘ m) S) →
    TermAt F (fun t => c.step (m t) (a t) (u t) (S t) (h t))
      (fun t => P (m t) ⬝ (spec r I O (m t)).recField (a t) (u t) (S t))

namespace Action
variable {c : Branches X} {l : Nat}

theorem pull {m : Y → X} (w : Action E r I O P c l) (p : Arrow F E m) :
    Action F r (I ∘ m) (O ∘ m) (P ∘ m) (c.over m) l :=
  ⟨w.motive.pull p,fun q => w.base (p.comp q),
    fun q => w.arg (p.comp q),fun q => w.step (p.comp q)⟩

theorem done (w : Action E r I O P c l) (p : Scheme E r I O) :
    (c.terminal r I O P).Ready E := by
  let u := p.ty
  let v := (p.pull u.drop).output u.var
  let k := u.drop.comp v.drop
  let b := u.var.pull v.drop
  let q := p.pull k
  exact Body.atOpt p.flex (Body.atParam v
    (Body.give (q.readSig (w.motive.pull k) (q.stop b v.var)) (w.base k b v.var)))
end Action

end Script

end IIR

end

section
/-! 折叠方法的类型由各支的对象推导给出，递归支读出整族。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

namespace Action
variable {c : Branches X} {l : Nat}

theorem normal (w : Action E r I O P c l) (p : Scheme E r I O) :
    (c.ordinaryField r I O P).Ready E := by
  let h := univ E r.i
  let a : Form h.bind Prod.snd r.i := h.var
  let s := funSpace a (p.sig.wk h.drop)
  let m := h.drop.comp s.drop
  let b := (p.pull m).allSig (w.motive.pull m) (a.wk s.drop) s.var
  let n := m.comp b.drop
  let v := a.wk (s.drop.comp b.drop)
  let t := s.var.pull b.drop
  let q := p.pull n
  exact Body.atParam h (Body.atParam s (Body.atParam b
    (Body.give (q.readSig (w.motive.pull n) (q.arg v t)) (w.arg n v t b.var))))

theorem branching (w : Action E r I O P c l) (p : Scheme E r I O) :
    (c.recursiveField r I O P).Ready E := by
  let h := univ E r.i
  let a : Form h.bind Prod.snd r.i := h.var
  let b := (p.pull h.drop).flexMap a
  let j := b.domain
  let n := h.drop.comp j.drop
  let q := p.pull n
  let u := q.results (a.wk j.drop) j.var
  let s := funSpace u q.sig
  let m := n.comp s.drop
  let t := (p.pull m).allSig (w.motive.pull m) (u.wk s.drop) s.var
  let k := m.comp t.drop
  let l₀ := s.drop.comp t.drop
  let v := a.wk (j.drop.comp l₀)
  let f := j.var.pull l₀
  let g := s.var.pull t.drop
  let z := p.pull k
  exact Body.atParam h (Body.atOpt b (Body.atParam s (Body.atParam t
    (Body.give (z.readSig (w.motive.pull k) (z.recField v f g))
      (w.step k v f g t.var)))))

theorem algebra (w : Action E r I O P c l) (p : Scheme E r I O) :
    Algebra E r I O P (c.terminal r I O P).term (c.ordinaryField r I O P).term
      (c.recursiveField r I O P).term l :=
  ⟨w.motive,(w.done p).has,(w.normal p).has,(w.branching p).has⟩

theorem typed (w : Action E r I O P c l) (p : Scheme E r I O) :
    TermAt E (c.run l r I O P) (sectionFn (sigTy r I O) P) :=
  p.fold (w.algebra p)

theorem run (w : Action E r I O P c l) (p : Scheme E r I O)
    (s : TermAt E S (sigTy r I O)) :
    TermAt E (act (c.run l r I O P) S) (act P S) :=
  atSection p.sig w.motive (w.typed p) s

end Action

end Script

end IIR

end

section
/-! 由原有三式在任意已检验方法上保留判断计算，无需语义反射。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

namespace Action
variable {c : Branches X} {l : Nat}

theorem atStop (w : Action E r I O P c l) (p : Scheme E r I O)
    (s : TermAt E z I) (t : TermAt E v (ix r O z)) :
    EqAt E (act (c.run l r I O P) (fun x => (spec r I O x).stop (z x) (v x)))
      (fun x => c.base x (z x) (v x)) (act P (fun x => (spec r I O x).stop (z x) (v x))) := by
  have u := ((w.done p).identity.index s).arg t
  exact ((w.algebra p).endBeta p s t).thenEq u.equal

theorem atArg (w : Action E r I O P c l) (p : Scheme E r I O)
    (h : Form E a r.i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    EqAt E (act (c.run l r I O P) (fun x => (spec r I O x).arg (a x) (S x)))
      (fun x => c.arg x (a x) (S x) (continued (c.run l r I O P) S x))
      (act P (fun x => (spec r I O x).arg (a x) (S x))) := by
  have r₀ := mapped p (w.algebra p) h t
  have v := (((w.normal p).identity.arg h).arg t).arg r₀
  exact ((w.algebra p).argBeta p h t).thenEq v.equal

theorem atRec (w : Action E r I O P c l) (p : Scheme E r I O)
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    EqAt E (act (c.run l r I O P) (fun x => (spec r I O x).recField (a x) (u x) (S x)))
      (fun x => c.step x (a x) (u x) (S x) (continued (c.run l r I O P) S x))
      (act P (fun x => (spec r I O x).recField (a x) (u x) (S x))) := by
  have k := mapped p (w.algebra p) (p.results h g) t
  have v := ((((w.branching p).identity.arg h).index g).arg t).arg k
  exact ((w.algebra p).recBeta p h g t).thenEq v.equal

end Action

end Script

end IIR

end

section
/-! 原判断等式下的依赖同余与层号换写。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem Form.level (h : Form E a i) (e : i = j) : Form E a j := e ▸ h

theorem lamEq {D s t : Family X} (h : Form E a i) (d : Form h.bind D j)
    (p : EqAt h.bind s t D) :
    EqAt E (abs s) (abs t) (prod a D) :=
  fun ⦃_ _⦄ q => .lam (h.has q) (d.has (h.fresh q)) (p (h.fresh q))

theorem arrowEq (h : Form E a i) (w : Form E b j)
    (s : EqAt E f g (fun x => a x ⟶ b x)) (t : TermAt E u a) (e : EqAt E u v a) :
    EqAt E (act f u) (act g v) b :=
  applyEq h (w.wk h.drop) s t e

theorem piEq {D D' : Family X} (h : Form E a i) (z : Same E a b i)
    (w : Same h.bind D D' j) : Same E (prod a D) (prod b D') (max i j) :=
  fun ⦃_ _⦄ q => .pi (z q) (w (h.fresh q))

theorem funEq (h : Form E a i) (z : Same E a b i) (w : Same E f g j) :
    Same E (fun x => a x ⟶ f x) (fun x => b x ⟶ g x) (max i j) :=
  piEq h z (w.pull h.drop)

theorem sumRight (h : Form E a i) (p : TermAt E f (fun x => a x ⟶ U j))
    (e : EqAt E f g (fun x => a x ⟶ U j)) :
    Same E (fun x => (sum i j a f x).ty) (fun x => (sum i j a g x).ty) (max i j) :=
  arrowEq (funSpace h (univ E j)) (univ E (max i j)) ((sumHead E i j).app h).typing.same p e

theorem constBeta (h : Form E a i) (t : TermAt E v a) (b : Form E f j) :
    Same E (fun x => lam (fun _ => f x) ⬝ v x) f j :=
  beta h (univ _ j) (b.wk h.drop) t

theorem letType {D : Family X} (h : Form E a i) (d : Form h.bind D j)
    (t : TermAt E v a) :
    Same E (act (abs D) v) (fill D v) j :=
  beta h (univ _ j) d t

theorem chooseType {D : Family X} (h : Form E a i) (d : Form h.bind D j) :
    TermAt E (abs D) (fun x => a x ⟶ U j) :=
  lambda h (univ _ j) d

end Script

end IIR

end

section
/-! 先固定任意已有族与解码。指标层决定载体的实际层，输出层不限制在其下。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem fieldLevel (r : Levels) : max r.i r.data = r.data := by
  rcases r with ⟨_|k,i,j⟩ <;> simp [Levels.data] <;> omega

theorem positionLevel (r : Levels) : max (ixLevel r) r.data = r.data := by
  rcases r with ⟨_|k,i,j⟩ <;> simp [Levels.data,ixLevel] <;> omega

theorem familyLevel (r : Levels) : max (ixLevel r) (r.data+1) = r.data+1 :=
  Nat.max_eq_right (Nat.le.step ((positionLevel r) ▸ Nat.le_max_left ..))

def atRoot (r : Levels) (I O T : Obj X) : Obj X :=
  fun x => (spec r I O x).bindIx fun z => (spec r I O x).atIndex (T x) z ⟶
    (spec r I O x).output z

structure Decoder (E : Base X) (r : Levels) (I O T v : Obj X) : Prop extends Scheme E r I O where
  carrier : TermAt E T (familyAt r I r.data)
  readout : TermAt E v (atRoot r I O T)

theorem Decoder.pull {m : Y → X} (h : Decoder E r I O T v) (p : Arrow F E m) :
    Decoder F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) :=
  ⟨h.toScheme.pull p,h.carrier.pull p,h.readout.pull p⟩

theorem Decoder.fiber (d : Decoder E r I O T v) (s : TermAt E z I) :
    Form E (ix r T z) r.data := d.read d.carrier s

theorem Scheme.answer (p : Scheme E r I O) (c : TermAt E T (familyAt r I r.data))
    (s : TermAt E z I) : Form E (fun x => ix r T z x ⟶ ix r O z x) (max r.data r.j) :=
  funSpace (p.read c s) (p.output s)

theorem cutoff (r : Levels) (j : Nat) :
    capped r (ixLevel r) (max r.data j) = max r.data j := by
  rcases r with ⟨_|k,i,t⟩ <;> simp [capped,Levels.data,ixLevel] <;> omega

theorem Scheme.atRootType (p : Scheme E r I O) (c : TermAt E T (familyAt r I r.data)) :
    Form E (atRoot r I O T) (max r.data r.j) :=
  (p.binder.form ((p.pull p.ty.drop).answer (c.pull p.ty.drop) p.ty.var)).level (cutoff ..)

theorem Decoder.inspect (d : Decoder E r I O T v) (s : TermAt E z I) :
    TermAt E (ix r v z) (fun x => ix r T z x ⟶ ix r O z x) :=
  d.binder.apply ((d.pull d.ty.drop).answer (d.carrier.pull d.ty.drop) d.ty.var) d.readout s

end Script

end IIR

end

section
/-! 递归位置族和按位置取值的依赖函数。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def branches (r : Levels) (T a u : Obj X) : Obj X :=
  fun x => pi (a x) fun t => ix r T (fun _ => u x ⬝ t) x
def decoded (r : Levels) (v u f : Obj X) : Obj X :=
  fun x => lam fun t => ix r v (fun _ => u x ⬝ t) x ⬝ (f x ⬝ t)

variable (c : Decoder E r I O T v) (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
include c h m

theorem Decoder.fields : Form E (branches r T a u) r.data := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  exact (makePi h (d.fiber i)).level (fieldLevel _)

theorem Decoder.child (p : TermAt E f (branches r T a u)) (t : TermAt E g a) :
    TermAt E (act f g) (ix r T (act u g)) := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  exact applyTerm h (d.fiber i) p t

theorem Decoder.values (p : TermAt E f (branches r T a u)) :
    TermAt E (decoded r v u f) (branchOut r I O a u) := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  let z := d.child (h.wk h.drop) (m.pull h.drop) (p.pull h.drop) h.var
  exact lambda h (d.output i) (use (d.fiber i) (d.output i) (d.inspect i) z)

end Script

end IIR

end

section
/-! 用两复合为判断相等的层提升保留末端相等证。运输取原 J 的实际表达式。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def simple (a : Obj X) : Obj X := fun x => lam fun _ => a x

theorem constant (h : Form E a i) (d : Form E b j) : TermAt E (simple b) (fun x => a x ⟶ U j) :=
  chooseType h (d.wk h.drop)

theorem timesForm (h : Form E a i) (d : Form E b j) :
    Form E (fun x => (times i j (a x) (b x)).ty) (max i j) :=
  sumForm h (constant h d)

theorem pairOf (h : Form E a i) (d : Form E b j) (p : TermAt E f a) (q : TermAt E g b) :
    TermAt E (fun x => (times i j (a x) (b x)).pair (f x) (g x))
      (fun x => (times i j (a x) (b x)).ty) :=
  pack h (constant h d) p (q.conv (constBeta h p d).rev)

theorem project (h : Form E a i) (d : Form E b j)
    (p : TermAt E f (fun x => (times i j (a x) (b x)).ty)) :
    TermAt E (fun x => (times i j (a x) (b x)).fst (f x)) a :=
  proj₁ h (constant h d) p

def moveFam (P : Obj X) : Obj X := fun x => lam fun y => lam fun _ => P x ⬝ y

theorem moveMotive (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E P (fun x => a x ⟶ U j)) : TermAt E (moveFam P) (atPath i j a f) := by
  let d := idForm (h.wk h.drop) (s.pull h.drop) h.var
  let w := mapType (h.wk h.drop) (p.pull h.drop) h.var
  exact lambda h (funSpace d (univ _ j)) (constant d w)

theorem moveBeta (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E P (fun x => a x ⟶ U j))
    (t : TermAt E g a) (e : TermAt E b (fun x => ident i (a x) (f x) (g x))) :
    Same E (act (act (moveFam P) g) b) (act P g) j := by
  let d := idForm (h.wk h.drop) (s.pull h.drop) h.var
  let w := mapType (h.wk h.drop) (p.pull h.drop) h.var
  have k := beta h (funSpace d (univ _ j)) (constant d w) t
  exact (arrowEq (idForm h s t) (univ E j) k e e.same).thenEq
    (constBeta (idForm h s t) e (mapType h p t))

theorem move (h : Form E a i) (p : TermAt E P (fun x => a x ⟶ U j))
    (s : TermAt E f a) (t : TermAt E g a)
    (e : TermAt E b (fun x => ident i (a x) (f x) (g x)))
    (k : TermAt E v (act P f)) :
    TermAt E (fun x => transport i j (a x) (P x) (f x) (g x) (b x) (v x)) (act P g) :=
  (path h s (moveMotive h s p) (k.conv (moveBeta h s p s (reflexive h s)).rev)
    t e).conv (moveBeta h s p t e)

end Script

end IIR

end
