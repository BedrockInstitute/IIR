import IIR.Closure.Part06

set_option autoImplicit false

section
/-! 给编译所得的同一公式重新代入，不必重选任何应答。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code change)
variable {k : Nat}

theorem boundedSomeMove (i : Nat) (F t I : Obj X) (A B : Panel X) (m : Y → X) :
    boundedSome i F t I A B ∘ m =
      boundedSome i (F ∘ m) (t ∘ m) (I ∘ m) (A ∘ m) (B ∘ m) := rfl

theorem matrixMove (i : Nat) (c : Code k) (F t : Obj X) (ρ : Fin k → Obj X) (m : Y → X) :
    matrixAt i c F t ρ ∘ m = matrixAt i c (F ∘ m) (t ∘ m) (change ρ m) := by
  induction c generalizing X Y with
  | mem x y => exact containsMove i F t (ρ x) (ρ y) m
  | deny p h => rw [matrixAt,matrixAt,negateMove,h]
  | meet p q h l => rw [matrixAt,matrixAt,conjoinMove,h,l]
  | seek y p h =>
    have e : Function.curry (matrixAt i p (next F) (next t) (onBranches i F (ρ y) ρ)) ∘ m =
        Function.curry (matrixAt i p (next (F ∘ m)) (next (t ∘ m))
          (onBranches i (F ∘ m) (change ρ m y) (change ρ m))) := by
      let u : Y × Term → X × Term := fun q => (m q.1,q.2)
      have g : change (onBranches i F (ρ y) ρ) u =
          onBranches i (F ∘ m) (change ρ m y) (change ρ m) :=
        branchChange i F (ρ y) ρ (m ∘ Prod.fst) Prod.snd
      have z := h (next F) (next t) (onBranches i F (ρ y) ρ) u
      rw [g] at z
      exact congrArg Function.curry z
    rw [matrixAt,matrixAt,boundedSomeMove,e]
    rfl

theorem branchBody (i : Nat) (c : Code (k+1)) (F t y : Obj X) (ρ : Fin k → Obj X)
    (m : Y → X) (a : Obj Y) :
    atIndex (Function.curry (matrixAt i c (next F) (next t) (onBranches i F y ρ)) ∘ m) a =
    matrixAt i c (F ∘ m) (t ∘ m)
      (SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m)) := by
  have e := matrixMove i c (next F) (next t) (onBranches i F y ρ) (fun u => (m u,a u))
  rw [branchChange] at e
  exact e

end Mahlo.VTree.Guard

end IIR

end

section
/-! 所有原有界式在每个开放环境中都有同一个局部守卫解释。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code Env change openAt)
variable {k : Nat}

def MatrixHolds (i : Nat) (c : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {F t : Obj X} {M : Room X} {D : Grid X},
    Sense E i i F M D → Lit E F M D t → ∀ {ρ : Fin k → Obj X},
    Env E i (Name i F) ρ →
    Represents E i F M D (matrixAt i c F t ρ) (Bounded.val i i (Name i F) M (values i F M D) c ρ)

theorem belowAtArg (i : Nat) (F y : Obj X) (M : Room X) (D : Grid X)
    (p : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) (a : Obj Y) :
    Place.right (atChild i (Name i F) y (openAt i i (Name i F) M (values i F M D) p ρ) ∘ m) a =
    Bounded.val i i (Name i (F ∘ m)) (M.to m) (values i (F ∘ m) (M.to m) (D ∘ m))
      p (SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m)) := by
  change Place.right (openAt i i (Name i F) M (values i F M D) p ρ ∘ m)
    (below i (Name i (F ∘ m)) (y ∘ m) a) = _
  rw [Bounded.shiftOpen,nameMove,valueMove,Bounded.entry]

theorem branchTest {c : Code (k+1)} (p : MatrixHolds i c)
    (s : Sense E i i F M D) (h : Lit E F M D t) {ρ : Fin k → Obj X}
    (d : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Indexed E i F M D (Ix i (Name i F) y)
      (Function.curry (matrixAt i c (next F) (next t) (onBranches i F y ρ)))
      (atChild i (Name i F) y (openAt i i (Name i F) M (values i F M D) c ρ)) := by
  refine ⟨size s.namesTy y₀,?_⟩
  intro Y L m a r a₀
  rw [branchBody,belowAtArg]
  exact p (s.pull r) (h.pull r) ((d.pull r).more ((decode (s.pull r)).sub (y₀.pull r) a₀))

theorem matrixSound (i : Nat) (c : Code k) : MatrixHolds i c := by
  induction c with
  | mem x y =>
    intro X E F t M D s h ρ d
    exact membership s h (d x) (d y)
  | deny p a =>
    intro X E F t M D s h ρ d
    exact (a s h d).not s h
  | meet p q a b =>
    intro X E F t M D s h ρ d
    exact (a s h d).and s h (b s h d)
  | seek y c a =>
    intro X E F t M D s h ρ d
    exact (gatesRead s (size s.namesTy (d y)) (gates s.namesTy (d y))).some
      s h (branchTest a s h d (d y))

end Mahlo.VTree.Guard

end IIR

end

section
/-! 在源场一次形成公式。任意合法新场的解释均逐位置读回同一原有界断言。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X}

def localCode (i : Nat) (M : Room X) (c : Code k) (ρ : Fin k → Obj X) :=
  matrixAt i c (family i M.pt) (bright i) ρ

def evaluated (i : Nat) (M N : Room X) (π : Place.Row X) (c : Code k) (ρ : Fin k → Obj X) :=
  Bounded.val i i (localNames i M) N
    (values i (family i M.pt) N (forwards N π (words M))) c ρ

theorem localMove (i : Nat) (M : Room X) (c : Code k) (ρ : Fin k → Obj X) (m : Y → X) :
    localCode i M c ρ ∘ m = localCode i (M.to m) c (change ρ m) :=
  matrixMove i c (family i M.pt) (bright i) ρ m

theorem localMeaning (u : View E i i M N π) (c : Code k)
    (d : Env E i (localNames i M) ρ) (w₀ : Here E N w) :
    Has E (meaning i M N π (localCode i M c ρ)) w ↔ Has E (evaluated i M N π c ρ) w :=
  (matrixSound i c (along u) (litAlong u) d).atPoint w₀

theorem codeTyped (p : Site E i M) (c : Code k)
    (d : Env E i (localNames i M) ρ) : TermAt E (localCode i M c ρ) (localNames i M) :=
  (matrixSound i c (localWords p) (alwaysOn p) d).code

end Mahlo.VTree.Guard

end IIR

end

section
/-! 把新名字作为真实对象变量绑定一次。函数体原地编译，应用规则以原演算的 β 证明。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X}

def withName (i : Nat) (M : Room X) (c : Code (k+1)) (ρ : Fin k → Obj X) :=
  localCode i (M.to Prod.fst) c (SetLogic.cons Prod.snd (change ρ Prod.fst))

def predicate (i : Nat) (M : Room X) (c : Code (k+1)) (ρ : Fin k → Obj X) :=
  abs (withName i M c ρ)

theorem withNameAt (p : Site E i M) (c : Code (k+1))
    (d : Env E i (localNames i M) ρ) :
    TermAt (names (localWords p).namesTy).bind (withName i M c ρ) (next (localNames i M)) := by
  let h := names (localWords p).namesTy
  exact codeTyped (p.pull h.drop) c ((d.pull h.drop).more h.var)

theorem predicateAt (p : Site E i M) (c : Code (k+1))
    (d : Env E i (localNames i M) ρ) :
    TermAt E (predicate i M c ρ) (line (Name i (localNames i M)) (localNames i M)) :=
  funLam (names (localWords p).namesTy) (localWords p).namesTy (withNameAt p c d)

theorem predicateBeta (p : Site E i M) (c : Code (k+1))
    (d : Env E i (localNames i M) ρ) (x₀ : TermAt E x (Name i (localNames i M))) :
    EqAt E (act (predicate i M c ρ) x) (localCode i M c (SetLogic.cons x ρ)) (localNames i M) := by
  let h := names (localWords p).namesTy
  have e : fill (withName i M c ρ) x = localCode i M c (SetLogic.cons x ρ) := by
    refine (localMove i (M.to Prod.fst) c (SetLogic.cons Prod.snd (change ρ Prod.fst))
      (fun q => (q,x q))).trans ?_
    rw [Bounded.consChange]
    rfl
  rw [← e]
  exact Script.beta h ((localWords p).namesTy.wk h.drop) (withNameAt p c d) x₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 开放谓词可先于未来位置和新输入一次形成。沿实际投影应用后，逐点读回原矩阵。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X}

theorem predicateMove (i : Nat) (M : Room X) (c : Code (k+1)) (ρ : Fin k → Obj X)
    (m : Y → X) :
    predicate i M c ρ ∘ m = predicate i (M.to m) c (change ρ m) := by
  have h := localMove i (M.to Prod.fst) c (SetLogic.cons Prod.snd (change ρ Prod.fst))
    (fun r : Y × _ => (m r.1,r.2))
  rw [Bounded.consChange] at h
  exact congrArg abs h

theorem atName (u : View E i i M N π) (c : Code (k+1))
    (d : Env E i (localNames i M) ρ) (x₀ : TermAt E x (Name i (localNames i M)))
    (w₀ : Here E N w) :
    Has E (meaning i M N π (act (predicate i M c ρ) x)) w ↔
      Has E (evaluated i M N π c (SetLogic.cons x ρ)) w := by
  let h := read u
  let f := use h.namesTy h.syntaxTy (predicateAt u.source c d) x₀
  let e := h.guardEq f (codeTyped u.source c (d.more x₀)) (predicateBeta u.source c d x₀) w₀
  exact Iff.trans ⟨fun z => z.byEq e,fun z => z.byEq e.rev⟩ (localMeaning u c (d.more x₀) w₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 把首个对象变量经任意有类型的名字族送入二元矩阵。后一个变量仍为完整名字域。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code Env change)
variable {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}

def relation (i : Nat) (M : Room X) (c : Code (k+2)) (ρ : Fin k → Obj X) (u : Family X) :=
  abs (predicate i (M.to Prod.fst) c (SetLogic.cons u (change ρ Prod.fst)))

def queries (i : Nat) (M : Room X) := line (Name i (localNames i M)) (localNames i M)

theorem relationMove (i : Nat) (M : Room X) (c : Code (k+2)) (ρ : Fin k → Obj X)
    (u : Family X) (m : Y → X) :
    relation i M c ρ u ∘ m =
      relation i (M.to m) c (change ρ m) (u ∘ fun q => (m q.1,q.2)) := by
  have h := predicateMove i (M.to Prod.fst) c (SetLogic.cons u (change ρ Prod.fst))
    (fun r : Y × Term => (m r.1,r.2))
  rw [Bounded.consChange] at h
  exact congrArg abs h

theorem queryType (p : Site E i M) : Form E (queries i M) (i+1) :=
  let h := (localWords p).namesTy
  (funSpace (names h) h).level (Nat.max_self _)

theorem relationAt (p : Site E i M) (c : Code (k+2))
    (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (Name i (localNames i M)))) :
    TermAt E (relation i M c ρ u) (line I (queries i M)) :=
  funLam b (queryType p) (predicateAt (p.pull b.drop) c ((d.pull b.drop).more v))

theorem relationBeta (p : Site E i M) (c : Code (k+2))
    (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (Name i (localNames i M))))
    (x₀ : TermAt E x I) :
    EqAt E (act (relation i M c ρ u) x)
      (predicate i M c (SetLogic.cons (fill u x) ρ)) (queries i M) := by
  have e := predicateMove i (M.to Prod.fst) c (SetLogic.cons u (change ρ Prod.fst))
    (fun q => (q,x q))
  rw [Bounded.consChange] at e
  change fill _ x = predicate i M c (SetLogic.cons (fill u x) ρ) at e
  rw [← e]
  exact Script.beta b ((queryType p).wk b.drop)
    (predicateAt (p.pull b.drop) c ((d.pull b.drop).more v)) x₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 先给首项，再对一切实有名字作第二次应用。两次使用同一份原对象函数。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code Env change)
variable {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}

theorem response (v₀ : View E i i M N π) (c : Code (k+2))
    (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (Name i (localNames i M))))
    (x₀ : TermAt E x I) (y₀ : TermAt E y (Name i (localNames i M))) (w₀ : Here E N w) :
    Has E (meaning i M N π (act (act (relation i M c ρ u) x) y)) w ↔
      Has E (evaluated i M N π c (SetLogic.cons y (SetLogic.cons (fill u x) ρ))) w := by
  let h := read v₀
  let p := v₀.source
  have a : TermAt E (fill u x) (Name i (localNames i M)) := v.pull (x₀.insert b)
  let q := d.more a
  let f := use b (queryType p) (relationAt p c d b v) x₀
  let r := relationBeta p c d b v x₀
  let m := applyEq h.namesTy (h.syntaxTy.wk h.namesTy.drop) r y₀ y₀.same
  let e := h.guardEq (use h.namesTy h.syntaxTy f y₀)
    (use h.namesTy h.syntaxTy (predicateAt p c q) y₀) m w₀
  exact Iff.trans ⟨fun z => z.byEq e,fun z => z.byEq e.rev⟩ (atName v₀ c q y₀ w₀)

theorem respond {N : Room Y} {π : Place.Row Y} {x y w : Obj Y}
    (c : Code (k+2)) (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (Name i (localNames i M))))
    (r : Arrow L E m) (s : View L i i (M.to m) N π)
    (x₀ : TermAt L x (I ∘ m)) (y₀ : TermAt L y (Name i (localNames i (M.to m)))) (w₀ : Here L N w) :
    Has L (meaning i (M.to m) N π (act (act (relation i M c ρ u ∘ m) x) y)) w ↔
      Has L (evaluated i (M.to m) N π c (SetLogic.cons y
        (SetLogic.cons (fun q => u (m q,x q)) (change ρ m)))) w := by
  rw [relationMove]
  exact response s c (d.pull r) (b.wk r) (v.pull (r.pair b)) x₀ y₀ w₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 统一读取单个请求和给定首项后的二元请求。可在新语境决定输入，可在其后再选投影。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code Env change)
variable {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}

open Menu Survey Survey.Registering
variable {p : Obj X}

def candidates (i : Nat) (M : Room X) := Name i (localNames i M)

structure Answers (E : Base X) (i : Nat) (M : Room X) (f : Obj X) (c : Code (k+1))
    (ρ : Fin k → Obj X) : Prop where
  code : TermAt E f (queries i M)
  matchesAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {x w : Obj Y},
    Arrow L E m → View L i i (M.to m) N π → TermAt L x (candidates i (M.to m)) →
    Here L N w →
    (Has L (meaning i (M.to m) N π (act (f ∘ m) x)) w ↔
      Has L (evaluated i (M.to m) N π c (SetLogic.cons x (change ρ m))) w)

theorem askTwo (s : Site E i M) (c : Code (k+2))
    (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (candidates i M))) (x₀ : TermAt E x I) :
    Answers E i M (act (relation i M c ρ u) x) c (SetLogic.cons (fill u x) ρ) := by
  refine ⟨use b (queryType s) (relationAt s c d b v) x₀,?_⟩
  intro Y L m N π y w r h y₀ w₀
  rw [Bounded.consChange]
  exact respond c d b v r h (x₀.pull r) y₀ w₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 一张小名单的拒绝等价于所有换基和所有实项上都不能给出继续位置的正答。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Bounded (Code Env change)
variable {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}

open Menu Survey Survey.Registering
variable {p : Obj X}

def Absent (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (A f p w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x v : Obj Y}, Arrow L E m →
    TermAt L x (classOf i A p ∘ m) → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
    Has L (meaning i (M.to m) (N.to m) (π ∘ m)
      (act (f ∘ m) (item i (A ∘ m) (p ∘ m) x))) v → Halt L (N.to m) v

theorem absent {A : Obj X} (s : View E i i M N π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (p₀ : Ready E i A p) (w₀ : Here E N w) :
    Has E (reject i M N π A f p) w ↔ Absent E i M N π A f p w := by
  constructor
  · intro q Y L m x v r x₀ v₀ j e
    have l : Has L (reject i (M.to m) (N.to m) (π ∘ m) (A ∘ m) (f ∘ m) (p ∘ m)) (w ∘ m) := by
      rw [← moveReject]
      exact q.pull r
    let u := Registering.take (s.pull r) (b.wk r) (h.pull r) (p₀.pull r) (w₀.pull r) l x₀
    let t := use (b.wk r) ((read s).syntaxTy.wk r) (h.pull r) (itemAt (b.wk r) (p₀.pull r) x₀)
    exact (s.pull r).target.refute ((read (s.pull r)).light (.refl _) t).typed
      (w₀.pull r) u v₀ j e
  · intro q
    refine Registering.introduce s b h p₀ w₀ ?_
    intro Y L m x r x₀
    let t := use (b.wk r) ((read s).syntaxTy.wk r) (h.pull r) (itemAt (b.wk r) (p₀.pull r) x₀)
    refine (s.pull r).target.dismiss ((read (s.pull r)).light (.refl _) t).typed (w₀.pull r) ?_
    intro Z K n v j v₀ y g
    change Has K (meaning i (M.to m) (N.to m) (π ∘ m)
      (act (f ∘ m) (item i (A ∘ m) (p ∘ m) x)) ∘ n) v at g
    rw [meaningMove] at g
    exact q (r.comp j) (x₀.pull j) v₀ y g

end Mahlo.VTree.Guard

end IIR

end

section
/-! 把已给小名单上的拒绝请求编译为单个原场名字。逐项应用与枚举器复合的等式来自 β。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

def listedAt (i : Nat) (A f p : Obj X) := Grove.moves f (guardAt i A p)

def refusal (i : Nat) (M : Room X) (A f p : Obj X) :=
  plainFamily i (family i M.pt) (bright i) (classOf i A p) (listedAt i A f p)

def accepted (i : Nat) (M : Room X) (A f p : Obj X) :=
  negate i (family i M.pt) (bright i) (refusal i M A f p)

variable (s : Site E i M) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (p₀ : Ready E i A p)
include s b h p₀

theorem listedTyped :
    TermAt E (listedAt i A f p) (line (classOf i A p) (localNames i M)) :=
  VTree.compose (arity b p₀) b (localWords s).namesTy h (gateAt b p₀)

theorem listedBeta (x₀ : TermAt E x (classOf i A p)) :
    EqAt E (act (listedAt i A f p) x) (act f (item i A p x)) (localNames i M) :=
  composeBeta (arity b p₀) b (localWords s).namesTy h (gateAt b p₀) x₀

theorem refusalTyped : TermAt E (refusal i M A f p) (localNames i M) :=
  let a := localWords s
  make a.syntaxTy (arity b p₀) (ignoreAt (arity b p₀) a.syntaxTy (alwaysOn s).typed)
    (listedTyped s b h p₀)

theorem acceptedTyped : TermAt E (accepted i M A f p) (localNames i M) :=
  negateAt (localWords s).syntaxTy (alwaysOn s).typed (refusalTyped s b h p₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 在任何有效投影上，名单拒绝和编码后的拒绝有相同读数。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

variable (s : View E i i M N π) (j : Form E A (i+1))
    (h : TermAt E f (question i M A)) (p₀ : Ready E i A p)
include s j h p₀

theorem listedItem (w₀ : Here E N w) (x₀ : TermAt E x (classOf i A p)) :
    Has E (Place.no N (meaning i M N π (act (listedAt i A f p) x))) w ↔
    Has E (Place.no N (meaning i M N π (act f (item i A p x)))) w := by
  let v := (read s).syntaxTy
  exact Registering.change s (use (arity j p₀) v (listedTyped s.source j h p₀) x₀)
    (use j v h (itemAt j p₀ x₀)) (listedBeta s.source j h p₀ x₀) w₀

theorem refusalTruth (w₀ : Here E N w) :
    Has E (meaning i M N π (refusal i M A f p)) w ↔
      Has E (reject i M N π A f p) w := by
  let k := arity j p₀
  let a := listedTyped s.source j h p₀
  let v := ((read s).guards k a).stops s.target
  refine (stopRule (along s) (litAlong s) k a w₀).trans ?_
  constructor
  · intro t
    refine Registering.introduce s j h p₀ w₀ ?_
    intro Y L m x r x₀
    let l := (v.pull r).apply (w₀.pull r) (t.pull r) x₀
    change Has L (Place.no (N.to m)
      (Place.right (values i (family i M.pt) N (forwards N π (words M)) ∘ m)
        (act (listedAt i A f p ∘ m) x))) (w ∘ m) at l
    rw [valueMove] at l
    exact (listedItem (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) (w₀.pull r) x₀).mp l
  · intro t
    refine v.bring w₀ ?_
    intro Y L m x r x₀
    have g : Has L (reject i M N π A f p ∘ m) (w ∘ m) := t.pull r
    rw [moveReject] at g
    let e := Registering.take (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) (w₀.pull r) g x₀
    change Has L (Place.no (N.to m)
      (Place.right (values i (family i M.pt) N (forwards N π (words M)) ∘ m)
        (act (listedAt i A f p ∘ m) x))) (w ∘ m)
    rw [valueMove]
    exact (listedItem (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) (w₀.pull r) x₀).mpr e

omit s j h p₀ in
theorem refusalMove (i : Nat) (M : Room X) (A f p : Obj X) (m : Y → X) :
    refusal i M A f p ∘ m = refusal i (M.to m) (A ∘ m) (f ∘ m) (p ∘ m) := rfl

theorem refusalOn {v : Obj Y} (r : Arrow L E m) (v₀ : Here L (N.to m) v) :
    Has L (meaning i M N π (refusal i M A f p) ∘ m) v ↔
      Has L (reject i M N π A f p ∘ m) v := by
  rw [meaningMove,moveReject,refusalMove]
  exact refusalTruth (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) v₀

theorem acceptedTruth (w₀ : Here E N w) :
    Has E (meaning i M N π (accepted i M A f p)) w ↔
      Has E (Place.no N (reject i M N π A f p)) w := by
  let a := refusalTyped s.source j h p₀
  have b₀ : Fits E N i (meaning i M N π (refusal i M A f p)) :=
    ((read s).light (Arrow.refl _) a).typed
  exact (negative (along s) (litAlong s) a w₀).trans
    (s.target.exchange b₀ (Registering.valid s j h p₀).typed w₀ (refusalOn s j h p₀))

end Mahlo.VTree.Guard

end IIR

end

section
/-! 把每份实登名单的拒绝记录为已登记守卫。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

def Scoped (E : Base X) (i : Nat) (M : Room X) (W V C A f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → Hull.Has L (A ∘ m) (W ∘ m) (V ∘ m) x →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) (act (f ∘ m) x)

theorem Scoped.pull (u : Scoped E i M W V C A f) (r : Arrow L E m) :
    Scoped L i (M.to m) (W ∘ m) (V ∘ m) (C ∘ m) (A ∘ m) (f ∘ m) :=
  fun k => u (r.comp k)

theorem Blocks.pull (u : Blocks E i M W B C) (r : Arrow L E m) :
    Blocks L i (M.to m) (W ∘ m) (B ∘ m) (C ∘ m) := fun k => u (r.comp k)

theorem Reminder.pull (h : Reminder E i M a π T b₀ W D C) (r : Arrow L E m) :
    Reminder L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (W ∘ m) (D ∘ m) (C ∘ m) := fun k => h (r.comp k)

theorem Blocks.receipt (u : Blocks E i M W B C) (s : Site E i M)
    (h : Form E A (i+1)) (b : TermAt E f (question i M A))
    (l : Scoped E i M W V C A f) (k : Recorded E i W B V A q) :
    Hull.Has E (localNames i M) W C (refusal i M A f q) := by
  let g := arity h k.typed
  refine u (.refl _) g k.width (listedTyped s h b k.typed) ?_
  let c := k.pull g.drop
  let y := itemAt (h.wk g.drop) c.typed g.var
  have t := l g.drop y (k.slots g.drop g.var)
  exact transfer t (listedBeta (s.pull g.drop) (h.wk g.drop)
    (b.pull g.drop) c.typed g.var).rev

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 局部拒绝已结算时，守卫覆盖令任何后继实场继续结算。条件只用沿位置向前保持。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

theorem Understood.promote (u : View E i i M a.room π)
    (k : Projection E i a d σ) (v : Projection E i d e unitRow)
    (s : Form E A (i+1)) (z : TermAt E f (question i M A)) (t : Ready E i A q)
    (g : Travels E a.room H)
    (c : Understood E i M d e (raw σ π) (refusal i M A f q))
    (h : submit i M π H A f E id d σ q) :
    bought i e (submit i M π H A f) σ q E id := by
  intro Y L m b p r b₀ l Z K n w j w₀ f₀ x₀
  let a₀ := ((v.pull r).compose l.obeys).view
  let y := (u.compose k.view).pull r
  have t₀ := (refusalOn (y.compose a₀) (s.wk r) (z.pull r) (t.pull r) j w₀).mpr x₀
  let o := c r b₀ l.obeys
  let x := (o.agrees j w₀).mpr t₀
  refine (a₀.pull j).run (o.before.typed.pull j) w₀ x ?_
  intro T U p' w' r' v' wv t'
  let s₁ := j.comp r'
  let s₂ := r.comp s₁
  let y₀ := a₀.maps s₁ v'
  let h₀ := (refusalOn y (s.wk r) (z.pull r) (t.pull r) s₁ y₀).mp t'
  have a' : Has U (reject i M d.room (raw σ π) A f q ∘ (m ∘ (n ∘ p')))
      (atW (eval p ∘ n ∘ p') w') := by
    rw [moveReject]
    rw [moveReject] at h₀
    exact h₀
  let m₀ := k.view.maps s₂ y₀
  let d' := k.compose ((v.pull (.refl _)))
  let q₁ := ((d'.pull r).compose l.obeys).view
  have k' := g s₂ (q₁.maps s₁ (w₀.pull r')) m₀
    (q₁.future s₁ (w₀.pull r') v' wv) (f₀.pull r')
  exact a₀.finish s₁ v' (h s₂ y₀ k' a')

end Dates
end Survey
end Place

end IIR.Mahlo

end
