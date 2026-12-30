import IIR.Terms.Part01

set_option autoImplicit false

section
/-! 把语境中的实参送入原计算规则，结论仍是原语法的平行判断。 -/
namespace IIR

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

theorem original (r : Rule) {v : X → Cases n} (u : Checks E v)
    (e : ∀ (x : X) (Γ : Ctx), r.law.goal Γ =
      .tm Γ (atΓ Γ (lhs v) x) (atΓ Γ (rhs v) x) (atΓ Γ (typ v) x)) :
    LawAt E v := by
  refine ⟨u,?_⟩
  intro Γ x p
  rw [← e]
  exact Deriv.computation _ (E.valid p)

structure Equation (E : Base X) (r : Rule) (v : Cases n) : Prop
    extends LawAt E (fun _ => v) where
  closed : ∀ d, r.law.lhs 0 = (state v).lhs d ∧ r.law.rhs 0 = (state v).rhs d ∧
      r.law.ty 0 = (state v).ty d

theorem constLaw {v : Cases n} (r : Rule) (u : Checks E (fun _ => v))
    (e : ∀ d, r.law.lhs 0 = (state v).lhs d ∧ r.law.rhs 0 = (state v).rhs d ∧
      r.law.ty 0 = (state v).ty d) :
    Equation E r v := by
  refine ⟨?_,e⟩
  apply original r u
  intro x Γ
  obtain ⟨a,b,c⟩ := e Γ.length
  exact congr (congr (congrArg (Goal.tm Γ) a) b) c

end Script

end IIR

end

section
/-! 布尔在任意目标宇宙的依赖消去与两条开放判断计算。 -/
namespace IIR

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
  · let h := funSpace (bit E) (univ _ i)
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

end IIR

end

section
/-! 依赖和第一投影的开放 β，与第二投影判型共用。 -/
namespace IIR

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
  · let h := univ E i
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

end IIR

end

section
/-! 第二投影 β 中，值的类型通过第一投影 β 转换。另证开放的和 η 与单位 η。 -/
namespace IIR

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
  · let h := univ E i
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
  · let h := univ E i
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
  · let h := one E i
    exact more h (ends (one _ i) h.var (sole _ i))
  · intro d
    change (Write.sole i).lhs 0 = (Write.sole i).lhs d ∧
      (Write.sole i).rhs 0 = (Write.sole i).rhs d ∧ (Write.sole i).ty 0 = (Write.sole i).ty d
    simp [Write.sole,Write.bind,lam,pi,unit,star,bound,Write.C]

end Script

end IIR

end

section
/-! 身份型、反身证与依赖目标和路径的动机。 -/
namespace IIR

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

end IIR

end

section
/-! 任意层 J，反身时为判定计算。 -/
namespace IIR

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

end Script

end IIR

end

section
/-! 普通情形以 0 层单位供应被省略的指标，常项的实际形参保持不变。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def ixLevel (r : Levels) := match r.shape with
  | .plain => 0
  | .indexed k => k

def familyAt (r : Levels) (I : Obj X) (l : Nat) : Obj X :=
  fun x => match r.shape with
  | .plain => U l
  | .indexed _ => I x ⟶ U l

def spec (r : Levels) (I O : Obj X) := fun x => Params.mk r (I x) (O x)
def ix (r : Levels) (f v : Obj X) : Obj X :=
  fun x => match r.shape with
  | .plain => f x
  | .indexed _ => f x ⬝ v x

structure Index (E : Base X) (r : Levels) (I : Obj X) : Prop where
  ty : Form E I (ixLevel r)
  skip : r.shape = .plain → I = fun _ => unit 0

structure Scheme (E : Base X) (r : Levels) (I O : Obj X) : Prop extends Index E r I where
  outputs : TermAt E O (familyAt r I r.j)

theorem Index.pull {m : Y → X} (h : Index E r I) (p : Arrow F E m) :
    Index F r (I ∘ m) := ⟨h.ty.wk p,fun k => by rw [h.skip k]; rfl⟩

theorem Scheme.pull {m : Y → X} (h : Scheme E r I O) (p : Arrow F E m) :
    Scheme F r (I ∘ m) (O ∘ m) :=
  ⟨h.toIndex.pull p,h.outputs.pull p⟩

theorem Index.family (h : Index E r I) (l : Nat) :
    Form E (familyAt r I l) (max (ixLevel r) (l+1)) := by
  rcases r with ⟨_|k,i,j⟩
  · simp only [ixLevel, Nat.zero_max]
    exact univ E l
  · exact funSpace h.ty (univ E l)

theorem Index.read {l} (h : Index E r I) (f : TermAt E O (familyAt r I l))
    (s : TermAt E v I) : Form E (ix r O v) l := by
  rcases r with ⟨_|k,i,j⟩
  · exact f
  · exact mapType h.ty f s

theorem Scheme.output (h : Scheme E r I O) (s : TermAt E v I) :
    Form E (fun x => (spec r I O x).output (v x)) r.j :=
  h.read h.outputs s

theorem Scheme.basic (i : Nat) (q : Form E O j) :
    Scheme E ⟨.plain,i,j⟩ (fun _ => unit 0) O :=
  ⟨⟨one E 0,fun _ => rfl⟩,q⟩

theorem Scheme.full (i : Nat) (p : Form E I k) (q : TermAt E O (fun x => I x ⟶ U j)) :
    Scheme E ⟨.indexed k,i,j⟩ I O :=
  ⟨⟨p,fun e => by cases e⟩,q⟩

end Script

end IIR

end

section
/-! 条件形参只在普通 IR 中省略。此时指标为单位，所有实际指标及指标函数判断相等。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def capped (r : Levels) (n m : Nat) := match r.shape with
  | .plain => m
  | .indexed _ => max n m

def optional (r : Levels) (a e : Obj X) (D : Family X) : Obj X :=
  fun x => match r.shape with
  | .plain => D (x,e x)
  | .indexed _ => pi (a x) fun t => D (x,t)

def optionalLam (r : Levels) (e : Obj X) (D : Family X) : Obj X :=
  fun x => match r.shape with
  | .plain => D (x,e x)
  | .indexed _ => lam fun t => D (x,t)

structure Binder (E : Base X) (r : Levels) (a e : Obj X) (l : Nat) : Prop where
  domain : Form E a l
  trivial : r.shape = .plain → TermAt E e a ∧ ∀ {u}, TermAt E u a → EqAt E e u a

theorem Index.binder (s : Index E r I) :
    Binder E r I (fun _ => star 0) (ixLevel r) := by
  refine ⟨s.ty,?_⟩
  intro b
  rw [s.skip b]
  exact ⟨sole _ _,fun t => ((unique E 0).arg t).eq.rev⟩

theorem unitArr (h : Form E a i) (s : TermAt E f (fun x => a x ⟶ unit 0)) :
    EqAt E (fun _ => lam fun _ => star 0) f (fun x => a x ⟶ unit 0) := by
  intro Γ x p
  have m := h.fresh p
  have v := s.has p
  have e := (one E 0).pull h.drop
  let t : TermAt h.bind (fun q => f q.1 ⬝ q.2) (fun _ => unit 0) :=
    use (h.wk h.drop) (one _ 0) (s.pull h.drop) h.var
  have l := ((unique _ 0).arg t).eq.rev m
  change Deriv (.tm (atΓ Γ a x :: Γ) (.const (.star 0))
    (.app (f x (atΓ Γ a x :: Γ).length) (bound Γ.length (atΓ Γ a x :: Γ).length))
    (.const (.unit 0))) at l
  rw [newest] at l
  have j := (s.sub (E.proj p (h.has p))).sym
  have q := h.var.has m
  change Deriv (.has _ (bound Γ.length (atΓ Γ a x :: Γ).length) _) at q
  rw [newest] at q
  let z := h.wk h.drop
  have k := Deriv.snoc (z.has m) (.identity (h.bind.valid m)) (q.conv (z.sub (h.bind.refl m)).sym)
  have u := (Deriv.app j q).conv (Deriv.constSub (.unit 0) k)
  exact (Deriv.lam (h.has p) (e.has m) (l.trans u)).trans v.eta

theorem Index.mapper (s : Index E r I) (h : Form E a i) :
    Binder E r (fun x => a x ⟶ I x) (fun _ => lam fun _ => star 0)
      (max i (ixLevel r)) := by
  refine ⟨funSpace h s.ty,?_⟩
  intro b
  rw [s.skip b]
  exact ⟨funLam h (one _ 0) (sole _ 0),fun t => unitArr h t⟩

end Script

end IIR

end

section
/-! 实参代入与可选绑定的降阶。省略时在原推导里用判断等式替换，不增加外延公理。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {D L : Family X} {e : Obj X} {l : Nat}

theorem sameFill (h : Form E a i) (b : Form h.bind D j)
    (s : TermAt E f a) (t : TermAt E g a) (q : EqAt E f g a) :
    Same E (fill D f) (fill D g) j := by
  intro Γ x p
  have m := h.fresh p
  have k := Deriv.snoc (h.has p) (.identity (E.valid p)) ((q p).conv (h.sub (E.refl p)).sym)
  exact (b.sub (h.visit p s)).sym.trans (((b.has m).tySub k).trans (b.sub (h.visit p t)))

theorem sameBody (h : Form E a i) (b : Form h.bind D j) (c : TermAt h.bind L D)
    (s : TermAt E f a) (t : TermAt E g a) (q : EqAt E f g a) :
    EqAt E (fill L f) (fill L g) (fill D f) := by
  intro Γ x p
  have m := h.fresh p
  have k := Deriv.snoc (h.has p) (.identity (E.valid p)) ((q p).conv (h.sub (E.refl p)).sym)
  have u := ((c.has m).subst k).conv (b.sub (h.visit p s))
  have o := (c.sub (h.visit p t)).conv ((sameFill h b s t q).rev p)
  exact (c.sub (h.visit p s)).sym.trans (u.trans o)

theorem Binder.form (h : Binder E r a e i) (b : Form h.domain.bind D j) :
    Form E (optional r a e D) (capped r i j) := by
  rcases r with ⟨_|k,l,m⟩
  · exact b.pull ((h.trivial rfl).1.insert h.domain)
  · exact makePi h.domain b

theorem Binder.intro (h : Binder E r a e i) (b : Form h.domain.bind D j)
    (c : TermAt h.domain.bind L D) :
    TermAt E (optionalLam r e L) (optional r a e D) := by
  rcases r with ⟨_|k,l,m⟩
  · exact specialize h.domain c (h.trivial rfl).1
  · exact lambda h.domain b c

theorem Binder.apply (h : Binder E r a e i) (b : Form h.domain.bind D j)
    (s : TermAt E f (optional r a e D)) (t : TermAt E g a) :
    TermAt E (ix r f g) (fill D g) := by
  rcases r with ⟨_|k,l,m⟩
  · obtain ⟨u,v⟩ := h.trivial rfl
    exact s.conv (sameFill h.domain b u t (v t))
  · exact applyTerm h.domain b s t

theorem Binder.beta (h : Binder E r a e i) (b : Form h.domain.bind D j)
    (c : TermAt h.domain.bind L D) (t : TermAt E g a) :
    EqAt E (ix r (optionalLam r e L) g) (fill L g) (fill D g) := by
  rcases r with ⟨_|k,l,m⟩
  · obtain ⟨u,v⟩ := h.trivial rfl
    exact (sameBody h.domain b c u t (v t)).conv (sameFill h.domain b u t (v t))
  · exact Script.beta h.domain b c t

end Script

end IIR

end

section
/-! 常项依次取指标与输出。无指标的版本只部分应用一次。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {n : Nat}

def arity (r : Levels) (n : Nat) : Nat :=
  match r.shape with
  | .plain => n
  | .indexed _ => n+1

def parameters (r : Levels) (t : Params → Tele n) : Tele (arity r n+1) :=
  match r with
  | ⟨.plain,i,j⟩ => slot (U j) fun O => t ⟨⟨.plain,i,j⟩,unit 0,O⟩
  | ⟨.indexed k,i,j⟩ => slot (U k) fun I => slot (I ⟶ U j) fun O => t ⟨⟨.indexed k,i,j⟩,I,O⟩

def parameterLaw (r : Levels) (t : Params → Cases n) : Cases (arity r n+1) :=
  match r with
  | ⟨.plain,i,j⟩ => each (U j) fun O => t ⟨⟨.plain,i,j⟩,unit 0,O⟩
  | ⟨.indexed k,i,j⟩ => each (U k) fun I => each (I ⟶ U j) fun O => t ⟨⟨.indexed k,i,j⟩,I,O⟩

theorem beginHead (E : Base X) (r : Levels) (t : Params → Tele n)
    (valid : ∀ {Y : Type} {F : Base Y} {I O}, Scheme F r I O →
      Valid F (fun y => t (spec r I O y))) :
    Valid E (fun _ => parameters r t) := by
  rcases r with ⟨_|k,i,j⟩
  · let h := univ E j
    exact next h (valid (Scheme.basic i (show Form h.bind Prod.snd j from h.var)))
  · let h := univ E k
    let a : Form h.bind Prod.snd k := h.var
    let b := funSpace a (univ _ j)
    exact next h (next b (valid (Scheme.full i (a.wk b.drop) b.var)))

theorem beginLaw (E : Base X) (r : Levels) (t : Params → Cases n)
    (valid : ∀ {Y : Type} {F : Base Y} {I O}, Scheme F r I O →
      Checks F (fun y => t (spec r I O y))) :
    Checks E (fun _ => parameterLaw r t) := by
  rcases r with ⟨_|k,i,j⟩
  · let h := univ E j
    exact more h (valid (Scheme.basic i (show Form h.bind Prod.snd j from h.var)))
  · let h := univ E k
    let a : Form h.bind Prod.snd k := h.var
    let b := funSpace a (univ _ j)
    exact more h (more b (valid (Scheme.full i (a.wk b.drop) b.var)))

theorem Scheme.tag (h : Scheme E r I O) {s : Symbol} {t : Params → Tele n}
    (c : Head E s (fun _ => parameters r t)) :
    Spine E (fun x => (spec r I O x).tag s) (fun x => t (spec r I O x)) := by
  rcases r with ⟨_|k,i,j⟩
  · obtain rfl := h.skip rfl
    exact c.app h.outputs
  · exact (c.app h.ty).app h.outputs

theorem Scheme.begin (h : Scheme E r I O) {s : Rule} {t : Params → Cases n}
    (c : Equation E s (parameterLaw r t)) :
    LawAt E (fun x => t (spec r I O x)) := by
  rcases r with ⟨_|k,i,j⟩
  · obtain rfl := h.skip rfl
    exact c.arg h.outputs
  · exact (c.arg h.ty).arg h.outputs

end Script

end IIR

end

section
/-! 可选实参对常项与等式使用同一规则。普通版本用指定默认项在语法中实例化。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {n : Nat}

def accepted (r : Levels) (a e : Term) (t : Term → Tele n) : Tele (arity r n) :=
  match r with
  | ⟨.plain,_,_⟩ => t e
  | ⟨.indexed _,_,_⟩ => slot a t

def admitted (r : Levels) (a e : Term) (t : Term → Cases n) : Cases (arity r n) :=
  match r with
  | ⟨.plain,_,_⟩ => t e
  | ⟨.indexed _,_,_⟩ => each a t

variable {e : Obj X}

theorem Binder.next (h : Binder E r a e i) {D : X × Term → Tele n}
    (b : Valid h.domain.bind D) :
    Valid E (fun x => accepted r (a x) (e x) fun v => D (x,v)) := by
  rcases r with ⟨_|k,l,m⟩
  · exact b.pull ((h.trivial rfl).1.insert h.domain)
  · exact Script.next h.domain b

theorem Binder.more (h : Binder E r a e i) {D : X × Term → Cases n}
    (b : Checks h.domain.bind D) :
    Checks E (fun x => admitted r (a x) (e x) fun v => D (x,v)) := by
  rcases r with ⟨_|k,l,m⟩
  · exact b.pull ((h.trivial rfl).1.insert h.domain)
  · exact Script.more h.domain b

theorem Binder.take (h : Binder E r a e i) (D : X → Term → Tele n)
    (t : Spine E f (fun x => accepted r (a x) (e x) (D x))) (s : TermAt E v a)
    (c : r.shape = .plain → ∀ x, D x (e x) = D x (v x)) :
    Spine E (ix r f v) (fun x => D x (v x)) := by
  rcases r with ⟨_|k,l,m⟩
  · have q : (fun x => D x (v x)) = fun x => D x (e x) := (funext (c rfl)).symm
    rw [q]
    exact t
  · exact t.app s

end Script

end IIR

end
