import IIR.Arithmetic.Part04

set_option autoImplicit false

section
/-! 指定自然数名字及其换基。覆盖含义只要求任何实际成员局部等名于某个对象自然数，可以在延伸位置上给出。 -/
namespace IIR

namespace Endpoint
open Write Script Script.Arithmetic Script.Arithmetic.Path Beth
open SetLogic (PR)
variable {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

open Beth.Frame Beth.Diagram
open SetLogic (cons F)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

abbrev Index (w : Place) := {x : Obj w.X // Num w.base x}
def shift (a : Go q w v) (x : Index w) : Index v :=
  ⟨x.val ∘ a.subst,x.property.pull a.weakening⟩

def writeAt (a : Go q w v) (x : N.At w) : N.At v := (frame q N).send a x

abbrev Args (N : Names) (n : Nat) (w : Place) := Fin n → N.At w
def moveAt (a : Go q w v) (e : Args N n w) : Args N n v := fun i => writeAt a (e i)

/-- 只要求原语言公式沿这两个实参转移，若有外延模型可由其外延性支付。 -/
def SameAt (d : Diagram (frame q N)) (x y : N.At w) : Prop :=
  ∀ {k : Nat} (e : Args N k w) (A : F (k+1)), d.Holds (w := w) (cons x e) A →
    d.Holds (w := w) (cons y e) A

structure Numerals (q : PR 2) (N : Names) where
  name : ∀ {w : Place}, Index w → N.At w
  change : ∀ {w v} (a : Go q w v) (x : Index w), writeAt a (name x) = name (shift a x)

structure Natural (d : Diagram (frame q N)) (l : Numerals q N) (o : N.At w) : Prop where
  intro : ∀ {v} (a : Go q w v) (t : Index v),
    d.Has (w := v) (l.name t) (writeAt a o)
  cover : ∀ {v} (a : Go q w v) (x : N.At v), d.Has (w := v) x (writeAt a o) →
    (∀ {u} (b : Go q v u) (t : Index u), SameAt d (l.name t) (writeAt b x) → End q u) →
    End q v

variable {l : Numerals q N} {o : N.At w}

theorem Natural.forward (s : Natural d l o) (a : Go q w v) :
    Natural d l (writeAt a o) :=
  ⟨fun b => s.intro (link a b),fun b => s.cover (link a b)⟩

theorem Natural.enumerate {e : Args N n w} {j : Fin n} {A : F (n+1)}
    (s : Natural d l (e j))
    (h : ∀ {v} (a : Go q w v) (t : Index v), d.Holds (w := v) (cons (l.name t) (moveAt a e)) A) :
    d.Holds (w := w) e (SetLogic.ball j A) := by
  refine bounded (d := d) (w := w) (ρ := e) (B := A) (x := j) ?_
  intro v a x p
  apply (d.val A).stable
  intro z b r
  have t := ship (d := d) (w := v) (v := z) b p
  refine s.cover (link a b) (writeAt b x) t ?_
  intro u c i eq
  have y := h (link (link a b) c) i
  apply r c
  rw [insert,insert]
  exact eq _ A y

end Endpoint

end IIR

end

section
/-! 用原 Progress 的自由变量排列检验自然数、测试子集和程序图。这里只需从原真边到图成员的方向。 -/
namespace IIR

namespace Endpoint
open Write Script Script.Arithmetic Script.Arithmetic.Path Beth
open SetLogic (PR)
variable {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

open Beth.Frame Beth.Diagram
open SetLogic (cons F)
open SetLogic.PR (Good)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

abbrev Sat (d : Diagram (frame q N)) (w : Place) (e : Args N n w) (A : F n) :=
  d.Holds (w := w) e A
abbrev Mem (d : Diagram (frame q N)) (w : Place) (x y : N.At w) :=
  d.Has (w := w) x y

def key (i j : Fin n) : F (n+2) :=
  SetLogic.PR.Arith.Holds (up₂ i) (up₂ j) 0 v₁

def prior (i j k : Fin n) : F (n+1) :=
  SetLogic.ball i.succ (SetLogic.imp (key i j) (.mem 0 (up₂ k)))

structure Test (d : Diagram (frame q N)) (l : Numerals q N)
    (e : Args N n w) (i j k : Fin n) : Prop where
  nat : Natural d l (e i)
  subset : ∀ {v} (a : Go q w v) (t : N.At v), Mem d v t (writeAt a (e k)) →
      Mem d v t (writeAt a (e i))
  sign : ∀ {v} (a : Go q w v) (x : Index v),
      Mem d v (l.name x) (writeAt a (e k)) ↔ Away v.base q x.val v.term
  trueEdge : ∀ {v} (a : Go q w v) (x y : Index v),
      Have v.base (holds q y.val x.val) →
      Sat d v (cons (l.name y) (cons (l.name x) (moveAt a e))) (key i j)

variable {e : Args N n w} {l : Numerals q N} {i j k : Fin n}

theorem Test.move (s : Test d l e i j k) (a : Go q w v) : Test d l (moveAt a e) i j k :=
  ⟨s.nat.forward a,fun b => s.subset (link a b),fun b => s.sign (link a b),
     fun b => s.trueEdge (link a b)⟩

theorem Test.part (s : Test d l e i j k) : Sat d w e (SetLogic.subeq k i) := by
  refine bounded (d := d) (w := w) (ρ := e) (x := k) (B := .mem 0 i.succ) ?_
  intro v a x h
  exact (lookup (d := d) (w := v) (cons x (moveAt a e)) 0 i.succ).mpr (s.subset a x h)

theorem Test.before (s : Test d l e i j k) (x y : Index w)
    (a : Sat d w (cons (l.name x) e) (prior i j k))
    (r : Have w.base (holds q y.val x.val)) : Away w.base q y.val w.term := by
  let h := here q w
  apply (s.sign h y).mp
  let t := cons (l.name y) (cons (l.name x) e)
  apply (lookup (d := d) (w := w) t 0 (up₂ k)).mp
  refine applyAt (A := key i j) ?_ (s.trueEdge h x y r)
  exact Diagram.read (d := d) (w := w) (ρ := cons (l.name x) e)
    (B := SetLogic.imp (key i j) (.mem 0 (up₂ k))) (x := i.succ)
    a (l.name y) (s.nat.intro h y)

end Endpoint

end IIR

end

section
/-! 原集合归纳的进步性通过实际前驱路径取得。对扩展语境中的新自然数作同一次证明，随后读出原可及性。 -/
namespace IIR

namespace Endpoint
open Write Script Script.Arithmetic Script.Arithmetic.Path Beth
open SetLogic (PR)
variable {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

open Beth.Frame Beth.Diagram
open SetLogic (cons F)
open SetLogic.PR (Good)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

variable {e : Args N n w} {l : Numerals q N} {i j k : Fin n}

theorem Test.atNumber (s : Test d l e i j k) (x : Index w)
    (p : Sat d w (cons (l.name x) e) (prior i j k)) :
    Mem d w (l.name x) (e k) := by
  apply (s.sign (here q w) x).mpr
  apply advance x.property w.num
  intro Y F m z r t h
  let v : Place := ⟨Y,F,w.term ∘ m,w.num.pull r⟩
  let a : Go q w v := Go.wk q w r
  let b : Index v := ⟨z,t⟩
  refine (s.move a).before (shift a x) b ?_ h
  rw [← l.change]
  have h₀ : d.Holds (w := v) ((frame q N).move a (cons (l.name x) e)) (prior i j k) :=
    stronger (d := d) (ρ := cons (l.name x) e) (w := w) (v := v) (A := prior i j k) a p
  rw [insert] at h₀
  exact fun {u} => @h₀ u

theorem Test.progress (s : Test d l e i j k) : Sat d w e (Progress i j k) := by
  refine s.nat.enumerate (A := SetLogic.imp (prior i j k) (.mem 0 k.succ)) ?_
  intro v a x
  apply Diagram.imply
  intro u b p
  rw [insert] at p ⊢
  change Sat d u (cons (writeAt b (l.name x)) (moveAt (link a b) e)) (prior i j k) at p
  rw [l.change] at p
  apply (lookup (d := d) (w := u)
    (cons (writeAt b (l.name x)) (moveAt (link a b) e)) 0 k.succ).mpr
  rw [SetLogic.cons_zero,SetLogic.cons_succ,l.change]
  exact (s.move (link a b)).atNumber (shift b x) p

theorem Test.recover (s : Test d l e i j k) (p : Sat d w e (TI i j k)) : End q w := by
  let t : Index w := ⟨w.term,w.num⟩
  have a : Sat d w e (SetLogic.imp (Progress i j k) (SetLogic.ball i (.mem 0 k.succ))) := by
    exact Diagram.applyAt (d := d) (ρ := e) (w := w) (A := SetLogic.subeq k i)
      (B := SetLogic.imp (Progress i j k) (SetLogic.ball i (.mem 0 k.succ))) p s.part
  have h : Sat d w e (SetLogic.ball i (.mem 0 k.succ)) := by
    exact Diagram.applyAt (d := d) (ρ := e) (w := w) (A := Progress i j k)
      (B := SetLogic.ball i (.mem 0 k.succ)) a s.progress
  apply Path.recover (q := q) w.num
  apply (s.sign (here q w) t).mp
  apply (lookup (d := d) (w := w) (cons (l.name t) e) 0 k.succ).mp
  exact Diagram.read (d := d) (w := w) (ρ := e) (B := .mem 0 k.succ) (x := i)
    h (l.name t) (s.nat.intro (here q w) t)

end Endpoint

end IIR

end

section
/-! 在对象语境中分情况并保留数值相等证。以原始递归选择器核验其两条分支。 -/
namespace IIR

namespace Script.Arithmetic
namespace Addition
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m : Obj X} {D : Family X} {p q r : PR 2}

def vanishes (x : Obj X) := equalN x (K Counting.zero)

theorem van (i : Num E x) : Form E (vanishes x) 0 := idForm (nat _) i (start E)

end Addition
end Script.Arithmetic

end IIR

end

section
/-! 原类型论中的相等检验。两次截断减法归零给出同一类型的元素。 -/
namespace IIR

namespace Script.Arithmetic.Multiple
open Write Counting Addition
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m : Obj X} {D : Family X} {p q r : PR 2}

theorem reversePath (i : Num E x) (j : Num E y) (e : IsEqual E x y) :
    IsEqual E y x :=
  along (idForm (nat _) (nat E).var (i.pull (nat E).drop)) i j e (reflAt i)

theorem continuePath (i : Num E x) (j : Num E y) (k : Num E z)
    (e : IsEqual E x y) (d : IsEqual E y z) : IsEqual E x z :=
  along (idForm (nat _) (i.pull (nat E).drop) (nat E).var) j k d e

def testPair (x y : Obj X) : Obj X :=
  fun t => vanishes (minus x y) t ⟶ (vanishes (minus y x) t ⟶ equalN x y t)

def pointwise (x : Obj X) : Family X := testPair (x ∘ Prod.fst) Prod.snd

def comparison (x : Obj X) := prod (K ℕᵢ) (pointwise x)

theorem matchForm (i : Num E x) (j : Num E y) : Form E (testPair x y) 0 :=
  funSpace (van (diff i j)) (funSpace (van (diff j i)) (idForm (nat E) i j))

theorem comparisonForm (i : Num E x) : Form E (comparison x) 0 :=
  makePi (nat E) (matchForm (i.pull (nat E).drop) (nat E).var)

theorem applyMatch (i : Num E x) (j : Num E y) (r : Have E (comparison x))
    (u : IsEqual E (minus x y) (K Counting.zero))
    (v : IsEqual E (minus y x) (K Counting.zero)) : IsEqual E x y := by
  let a := Have.atArg r (nat E) (matchForm (i.pull (nat E).drop) (nat E).var) j
  let b := Have.use a (van (diff i j)) (funSpace (van (diff j i)) (idForm (nat E) i j)) u
  exact Have.use b (van (diff j i)) (idForm (nat E) i j) v

theorem giveMatch (i : Num E x) (j : Num E y)
    (w : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      IsEqual F (minus (x ∘ f) (y ∘ f)) (K Counting.zero) →
      IsEqual F (minus (y ∘ f) (x ∘ f)) (K Counting.zero) → IsEqual F (x ∘ f) (y ∘ f)) :
    Have E (testPair x y) := by
  let a := van (diff i j)
  let b := van (diff j i)
  let c := idForm (nat E) i j
  let d := b.wk a.drop
  exact imply a (funSpace b c) (imply d (c.wk a.drop)
    (w (a.drop.comp d.drop) (given (a.var.pull d.drop)) (given d.var)))

theorem atZero (i : Num E x) (h : IsEqual E (minus (K Counting.zero) x) (K Counting.zero)) :
    IsEqual E x (K Counting.zero) :=
  h.convert (pathTypeEq (diff (start E) i) i (start E) (start E) (baseDiff i) (start E).same)

end Script.Arithmetic.Multiple

end IIR

end

section
/-! 同步后继的判等，沿原对象归纳构造比较的正确性。 -/
namespace IIR

namespace Script.Arithmetic.Multiple
open Write Counting Addition
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m : Obj X} {D : Family X} {p q r : PR 2}

theorem reduce (i : Num E x) (j : Num E y)
    (w : IsEqual E (minus (succ x) (succ y)) (K Counting.zero)) :
    IsEqual E (minus x y) (K Counting.zero) :=
  continuePath (diff i j) (diff (increment i) (increment j)) (start E)
    (reversePath (diff (increment i) (increment j)) (diff i j) (shift i j)) w

theorem pairAt (i : Num E x) (j : Num E y) (r : Have E (comparison x)) :
    Have E (testPair (succ x) (succ y)) := by
  apply giveMatch (increment i) (increment j)
  intro Y F f e u v
  let a := i.pull e
  let b := j.pull e
  let p := applyMatch a b (r.pull e) (reduce a b u) (reduce b a v)
  exact congruence (increment (nat F).var) a b p

theorem emptyLeft (j : Num E y) : Have E (testPair (K Counting.zero) y) := by
  apply giveMatch (start E) j
  intro Y F f e u _
  exact reversePath (j.pull e) (start F) (atZero (j.pull e) u)

theorem emptyRight (i : Num E x) : Have E (testPair x (K Counting.zero)) := by
  apply giveMatch i (start E)
  exact fun e _ v => atZero (i.pull e) v

theorem advance (i : Num E x) (r : Have E (comparison x)) :
    Have E (comparison (succ x)) := by
  let a := nat E
  let t := i.pull a.drop
  let b := nat a.bind
  let z := matchForm (increment (t.pull b.drop)) b.var
  let w := pairAt (t.pull b.drop) b.var (r.pull (a.drop.comp b.drop))
  exact abstractArg a (matchForm (increment t) a.var)
    (splitNumber z (emptyRight (increment t)) w a.var)

theorem decide (i : Num E x) : Have E (comparison x) := by
  let a := nat E
  let z := abstractArg a (matchForm (start a.bind) a.var) (emptyLeft a.var)
  let b := comparisonForm a.var
  exact induct (D := comparison Prod.snd) b z (advance (a.var.pull b.drop) (given b.var)) i

theorem agree (i : Num E x) (j : Num E y)
    (u : Have E (vanishes (minus x y))) (v : Have E (vanishes (minus y x))) :
    IsEqual E x y :=
  applyMatch i j (decide i) u v

end Script.Arithmetic.Multiple

end IIR

end

section
/-! 在任意开放语境内按自然数是否为零分支。结论是一个原对象类型，不要求元理论判定两个开放项的值。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

variable {A : Obj X} {l : Nat}

theorem byZero (i : Num E x) (p : Form E A l)
    (z : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      IsEqual F (x ∘ f) (K Counting.zero) → Have F (A ∘ f))
    (s : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      Have F (positive (x ∘ f)) → Have F (A ∘ f)) : Have E A := by
  let a := nat E
  let b := idForm (nat E) i (start E)
  let c := idForm (nat a.bind) (i.pull a.drop) (increment a.var)
  let h := funSpace (idForm (nat a.bind) (i.pull a.drop) a.var) (p.wk a.drop)
  let h₀ := imply b p (z b.drop (given b.var))
  have hp := fromJudgment (test (increment a.var)) (start a.bind) (nextCheck a.var)
  let f := a.drop.comp c.drop
  have hi := i.pull f
  have hj := (increment a.var).pull c.drop
  have hr := Multiple.reversePath hi hj (given c.var)
  let hu := along (positiveAt (nat _).var) hj hi hr (hp.pull c.drop)
  let hs := imply c (p.wk a.drop) (s f hu)
  exact Have.use (splitNumber h h₀ hs i) (idForm a i i) p (reflAt i)

theorem compareOpen (i : Num E x) (j : Num E y) (p : Form E A l)
    (lt : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      Have F (holds lessCode (x ∘ f) (y ∘ f)) → Have F (A ∘ f))
    (eq : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      IsEqual F (x ∘ f) (y ∘ f) → Have F (A ∘ f))
    (gt : ∀ {Y : Type} {F : Base Y} {f : Y → X}, Arrow F E f →
      Have F (holds lessCode (y ∘ f) (x ∘ f)) → Have F (A ∘ f)) : Have E A := by
  refine byZero (diff i j) p ?_ (fun e h => lt e h)
  intro Y F f e u
  refine byZero (diff (j.pull e) (i.pull e)) (p.wk e) ?_ (fun t h => gt (e.comp t) h)
  intro Z G g t v
  exact eq (e.comp t) (Multiple.agree (i.pull (e.comp t)) (j.pull (e.comp t)) (u.pull t) v)

end Script.Arithmetic.Path

end IIR

end

section
/-! 同名关系自带未来位置上的两种成员替换。用多量化一个参数的方法保持换基，不向模型索要语法级判等。 -/
namespace IIR

namespace Endpoint
open Write Script Script.Arithmetic Script.Arithmetic.Path Beth
open SetLogic (PR)
variable {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

open Beth.Frame Beth.Diagram
open SetLogic (cons F)
open SetLogic.PR (Good)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

variable {a b : N.At w}

theorem rightMember (h : SameAt d a b) (r : Go q w v) (t : N.At v)
    (e : Mem d v t (writeAt r a)) : Mem d v t (writeAt r b) := by
  let u : Args N 1 w := fun _ => a
  let y := cons b u
  have z : Sat d w (cons a u) (.all (SetLogic.imp (.mem 0 2) (.mem 0 1))) := by
    intro v f t
    apply Diagram.imply
    intro i k p
    rw [insert,insert] at p ⊢
    have prem := (Diagram.lookup (d := d) (w := i) _ 0 2).mp p
    exact (Diagram.lookup (d := d) (w := i) _ 0 1).mpr prem
  let σ : Args N 3 v := cons t (moveAt r y)
  have j : Sat d v σ (SetLogic.imp (.mem 0 2) (.mem 0 1)) := h u (.all (SetLogic.imp (.mem 0 2) (.mem 0 1))) z r t
  exact (Diagram.lookup (d := d) (w := v) σ 0 1).mp
    (applyAt (n := 3) (d := d) (w := v) (B := .mem 0 1) (A := .mem 0 2) (ρ := σ) (fun {i} => @j i)
      ((Diagram.lookup (d := d) (w := v) σ 0 2).mpr e))

theorem leftMember (h : SameAt d a b) (r : Go q w v) (t : N.At v)
    (e : Mem d v (writeAt r a) t) : Mem d v (writeAt r b) t := by
  let u : Args N 1 w := fun _ => a
  let y := cons b u
  have z : Sat d w (cons a u) (.all (SetLogic.imp (.mem 2 0) (.mem 1 0))) := by
    intro v f t
    apply Diagram.imply
    intro i k p
    rw [insert,insert] at p ⊢
    have prem := (Diagram.lookup (d := d) (w := i) _ 2 0).mp p
    exact (Diagram.lookup (d := d) (w := i) _ 1 0).mpr prem
  let σ : Args N 3 v := cons t (moveAt r y)
  have j : Sat d v σ (SetLogic.imp (.mem 2 0) (.mem 1 0)) := h u (.all (SetLogic.imp (.mem 2 0) (.mem 1 0))) z r t
  exact (Diagram.lookup (d := d) (w := v) σ 1 0).mp
    (applyAt (n := 3) (d := d) (w := v) (B := .mem 1 0) (A := .mem 2 0) (ρ := σ) (fun {i} => @j i)
      ((Diagram.lookup (d := d) (w := v) σ 2 0).mpr e))

end Endpoint

end IIR

end

section
/-! 任一能读出严格小于且排除自成员的自然数表示，都将模型同名反射到对象相等的局部消去律。 -/
namespace IIR

namespace Endpoint
open Write Script Script.Arithmetic Script.Arithmetic.Path Beth
open SetLogic (PR)
variable {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

open Beth.Frame Beth.Diagram
open SetLogic (cons F)
open SetLogic.PR (Good)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

variable {l : Numerals q N}

structure Ordinals (d : Diagram (frame q N)) (l : Numerals q N) : Prop where
  lt : ∀ {w} (x y : Index w), Have w.base (holds lessCode x.val y.val) →
    Mem d w (l.name x) (l.name y)
  irrefl : ∀ {w} (y : Index w), Mem d w (l.name y) (l.name y) → End q w

theorem Ordinals.eqCase (o : Ordinals d l) (x y : Index w)
    (e : SameAt d (l.name x) (l.name y))
    (k : ∀ {v} (a : Go q w v), IsEqual v.base (shift a x).val (shift a y).val → End q v) :
    End q w := by
  refine compareOpen x.property y.property (member q w.num) ?_ ?_ ?_
  · intro Y F f r h
    let a := Go.wk q w r
    have s := o.lt (shift a x) (shift a y) h
    rw [← l.change,← l.change] at s
    apply o.irrefl (shift a y)
    rw [← l.change]
    exact leftMember e a _ s
  · exact fun r => k (Go.wk q w r)
  · intro Y F f r h
    let a := Go.wk q w r
    have s := o.lt (shift a y) (shift a x) h
    rw [← l.change,← l.change] at s
    apply o.irrefl (shift a y)
    rw [← l.change]
    exact rightMember e a _ s

theorem descendPath (x : Index w) (a : Go q w v)
    (p : Travel w.base q x.val w.term) :
    Travel v.base q (shift a x).val v.term :=
  Path.compose (q := q) (x.property.pull a.weakening) (w.num.pull a.weakening) v.num
    (carryPath p a.weakening) a.along

theorem Ordinals.puncture (o : Ordinals d l) (x y : Index w)
    (e : SameAt d (l.name x) (l.name y)) (h : Away w.base q x.val w.term)
    (t : Travel w.base q y.val w.term) : End q w := by
  refine o.eqCase x y e ?_
  intro v a p
  let i := (shift a x).property
  let j := (shift a y).property
  let r := nat v.base
  have b : Over v.base (route q Prod.snd (v.term ∘ Prod.fst)) 0 :=
    routeType q r.var (v.num.pull r.drop)
  have s := along b j i (Multiple.reversePath i j p) (descendPath y a t)
  exact cross (q := q) i (w.num.pull a.weakening) v.num (h.pull a.weakening) a.along s

end Endpoint

end IIR

end

section
/-! 同一成员规则有两个实例。全选给自然数组，按路径不相遇选择给归纳用的测试子集，覆盖时允许名字只在未来世界出现。 -/
namespace IIR

namespace Endpoint
open Write Script Script.Arithmetic Script.Arithmetic.Path Beth
open SetLogic (PR)
variable {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

open Beth.Frame Beth.Diagram
open SetLogic (cons F)
open SetLogic.PR (Good)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

abbrev Guard (_q : PR 2) := ∀ {w : Place}, Index w → Prop
def chosen (q : PR 2) : Guard q := fun {w} x => Away w.base q x.val w.term

structure Selection (d : Diagram (frame q N)) (l : Numerals q N)
    (P : Guard q) (o : N.At w) : Prop where
  enter : ∀ {v} (a : Go q w v) (x : Index v), P x → Mem d v (l.name x) (writeAt a o)
  cover : ∀ {v} (a : Go q w v) (y : N.At v), Mem d v y (writeAt a o) →
    (∀ {u} (b : Go q v u) (x : Index u), P x → SameAt d (l.name x) (writeAt b y) →
      End q u) → End q v

variable {l : Numerals q N} {P : Guard q} {o t : N.At w}

theorem Selection.subset (h : Selection d l P t) (k : Natural d l o)
    (a : Go q w v) (y : N.At v) (m : Mem d v y (writeAt a t)) :
    Mem d v y (writeAt a o) := by
  apply d.mem.stable
  intro u b fail
  refine h.cover (link a b) (writeAt b y) (ship (d := d) (w := v) b m) ?_
  intro r c x _ e
  apply fail c
  rw [← past,Pair,insert]
  change Mem d r (writeAt c (writeAt b y)) (writeAt (link (link a b) c) o)
  exact leftMember e (here q r) _ (k.intro (link (link a b) c) x)

theorem Selection.sign (h : Selection d l (chosen q) t) (k : Ordinals d l)
    (a : Go q w v) (x : Index v) :
    Mem d v (l.name x) (writeAt a t) ↔ Away v.base q x.val v.term := by
  refine ⟨?_,h.enter a x⟩
  intro m
  apply (site q v.base).dismiss (coneType q x.property) v.num
  intro Y F f z r i path come
  let u : Place := ⟨Y,F,z,i⟩
  let b : Go q v u := ⟨f,r,path⟩
  refine h.cover (link a b) (writeAt b (l.name x)) (ship (d := d) (w := v) b m) ?_
  intro s c y away eq
  change SameAt d (l.name y) (writeAt (link b c) (l.name x)) at eq
  rw [l.change] at eq
  exact k.puncture y (shift (link b c) x) eq away (descendPath (shift b x) c come)

end Endpoint

end IIR

end
