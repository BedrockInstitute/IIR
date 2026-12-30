import IIR.Reflection.Part11

set_option autoImplicit false

section
/-! 原 W 消去的计算。没有指定初始值的类型上元素之外的额外见证。 -/
namespace IIR.Mahlo
open Write Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

def mode (i j : Nat) (I T z y : Obj X) : Grove.Handler X :=
  fun q a _ t => act (visit i j I T (process i y) (beginWith z) (hold a)) (hold t) q

def route (i j : Nat) (I T z y : Obj X) :=
  Grove.iterate i j (slot i I) (arity i I) T (mode i j I T z y)

variable (h : Form E I i) (c : Form E T j) (z₀ : TermAt E z T)
  (y₀ : TermAt E y (line T (line I T)))
include h c z₀ y₀
theorem accept : Grove.Step E i (slot i I) (arity i I) T (mode i j I T z y) := by
  intro Y L m a b t r k _ l
  let H := h.wk r
  let C := c.wk r
  let v := visitAt H C (processAt H C (y₀.pull r)) (beginAt H C (z₀.pull r)) k
  let u := l.conv (funEq ((plan H).field k) (lower H k) C.same)
  exact use (funSpace (edgeAt H k) C) C v u

theorem routeAt : TermAt E (route i j I T z y) (line (list i I) T) :=
  (plan h).iterates c (accept h c z₀ y₀)

theorem launch : EqAt E (act (route i j I T z y) (nil i I)) z T := by
  let n := blankAt h
  let b := (plan h).field n
  let r := routeAt h c z₀ y₀
  let k := (plan h).iteratesBeta c (accept h c z₀ y₀) n (abortAt h)
  let p := visitBeta h c (processAt h c y₀) (beginAt h c z₀) false (noEntry h)
  let q := (compose b (listAt h) c r (abortAt h)).conv
    (funEq b (release h (falseBit E) (noEntry h)) c.same)
  let d := mapType (bit E) (widthAt E i) (falseBit E)
  exact k.thenEq ((arrowEq (funSpace d c) c p q q.same).thenEq (beginBeta h c z₀ q))

theorem push (a₀ : TermAt E a (list i I)) (x₀ : TermAt E x I) :
    EqAt E (act (route i j I T z y) (cons i I a x))
      (app₂ y (act (route i j I T z y) a) x) T := by
  let n := indexAt h x₀
  let b := (plan h).field n
  let a₁ := priorAt h x₀ a₀
  let r := routeAt h c z₀ y₀
  let k := (plan h).iteratesBeta c (accept h c z₀ y₀) n a₁
  let p := visitBeta h c (processAt h c y₀) (beginAt h c z₀) true (addEntry h x₀)
  let src := compose b (listAt h) c r a₁
  let q := src.conv (funEq b (release h (trueBit E) (addEntry h x₀)) c.same)
  let d := mapType (bit E) (widthAt E i) (trueBit E)
  have e₀ : EqAt E (act (route i j I T z y) (cons i I a x))
      (invoke i y x (Grove.moves (route i j I T z y) (simple a))) T :=
    k.thenEq ((arrowEq (funSpace d c) c p q q.same).thenEq
      (processBeta h c y₀ x₀ (src.conv (funEq b (atWidth h x₀) c.same))))
  let point := (Script.sole E i).conv (atWidth h x₀).rev
  let s := composeBeta b (listAt h) c r a₁ point
  let s₁ := use b (listAt h) a₁ point
  let e₁ := beta b ((listAt h).wk b.drop) (a₀.pull b.drop) point
  let e₂ := s.thenEq (arrowEq (listAt h) c r.same s₁ e₁)
  let v := use b c src point
  exact e₀.thenEq (arrowEq h c (arrowEq c (funSpace h c) y₀.same v e₂) x₀ x₀.same)

end Trails

end IIR.Mahlo

end

section
/-! 把当前状态及新任务两个变量的对象推导沿路径迭代。新任务和旧状态可随任意代换变化。 -/
namespace IIR.Mahlo
open Write Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

open Survey
variable {s : Twin X}

def path (i j : Nat) (I T z : Obj X) (s : Twin X) :=
  route i j I T z (abs (abs s))

variable (h : Form E I i) (c : Form E T j)
  (d : TermAt (h.wk c.drop).bind s (again T))
include h c d

theorem binary : TermAt E (abs (abs s)) (line T (line I T)) :=
  funLam c (funSpace h c) (funLam (h.wk c.drop) (c.wk c.drop) d)

theorem atPair (a₀ : TermAt E a T) (x₀ : TermAt E x I) :
    EqAt E (app₂ (abs (abs s)) a x) (onTwo s id a x) T := by
  let v := funLam (h.wk c.drop) (c.wk c.drop) d
  let e := beta c ((funSpace h c).wk c.drop) v a₀
  let t := d.pull (along (along (Arrow.refl E) c a₀ |>.comp h.drop) (h.wk c.drop) h.var)
  exact (arrowEq h c e x₀ x₀.same).thenEq (beta h (c.wk h.drop) t x₀)

variable (z₀ : TermAt E z T)
include z₀

theorem pathAt : TermAt E (path i j I T z s) (line (list i I) T) :=
  routeAt h c z₀ (binary h c d)

theorem startAt : EqAt E (act (path i j I T z s) (nil i I)) z T :=
  launch h c z₀ (binary h c d)
theorem continueAt (a₀ : TermAt E a (list i I)) (x₀ : TermAt E x I) :
    EqAt E (act (path i j I T z s) (cons i I a x))
      (onTwo s id (act (path i j I T z s) a) x) T :=
  (push h c z₀ (binary h c d) a₀ x₀).thenEq
    (atPair h c d (use (listAt h) c (pathAt h c d z₀) a₀) x₀)

omit h c d z₀ in
theorem recode {s : Twin X} (m : Y → X) :
    path i j I T z s ∘ m = path i j (I ∘ m) (T ∘ m) (z ∘ m)
      (s ∘ fun y => ((m y.1.1,y.1.2),y.2)) := rfl
theorem continueAfter {a x : Obj Y} (r : Arrow L E m)
    (a₀ : TermAt L a (list i (I ∘ m))) (x₀ : TermAt L x (I ∘ m)) :
    EqAt L (act (path i j I T z s ∘ m) (cons i (I ∘ m) a x))
      (onTwo s m (act (path i j I T z s ∘ m) a) x) (T ∘ m) := by
  let p := c.wk r
  let q := along (r.comp p.drop) c p.var
  let f := (h.wk c.drop).wk q
  let k := along (q.comp f.drop) (h.wk c.drop) f.var
  rw [recode]
  exact continueAt (h.wk r) p (d.pull k) (z₀.pull r) a₀ x₀

end Trails

end IIR.Mahlo

end

section
/-! 在任意开放语境中按真实有限前缀给出已到的状态和延续。
    解释宽度直接取已知的小列表，后继地址可自由换成等价的显示码。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {R : Rate X} {T : Obj X} {b₀ : Field (X × Term)} {o : Obj (X × Term)}
  {s : Twin X}

def consTrail (i : Nat) (I : Obj X) : Twin X :=
  Trails.cons i (again I) (Prod.snd ∘ Prod.fst) Prod.snd

theorem consTrailAt (h : Form E I i) :
    TermAt (h.wk (Trails.listAt h).drop).bind (consTrail i I) (again (Trails.list i I)) := by
  let l := Trails.listAt h
  let j₀ := h.wk l.drop
  exact Trails.consAt (j₀.wk j₀.drop) (l.var.pull j₀.drop) j₀.var

def interpretation (f : Obj X) (y : X × Term) : X × Term := (y.1, f y.1 ⬝ y.2)

end Survey
end Place

end IIR.Mahlo

end
