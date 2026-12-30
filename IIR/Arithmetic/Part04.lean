import IIR.Arithmetic.Part03

set_option autoImplicit false

section
/-! 从任意合法的递归字段取出前驱函数及末端的真实相等证，并沿此证把结论送到目标指标。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def segmentAt (q : SetLogic.PR 2) (n : Obj X) : Obj X := fun x => Counting.node q (n x)

theorem restoreIndex (t : Num E n) (y : Num E m) (u : TermAt E f (address q m))
    (s : TermAt E b (Cargo q n (followAt q m f))) : IsEqual E m n := by
  let v := (reader q E).values (below q y) (index q y) u
  let e := unchanged (argsType q y) (access E).sig (closing y) v
  let a := switch q t (inputFor q y u) (closing y) e
  let k := (sole E 0).conv (constBeta (nat E) y (one _ 0)).rev
  let h := s.conv (a.thenEq ((reader q E).endEq y k t))
  exact given (project (idForm (nat E) y t) (one E 0) h)

theorem fromSegment (p : Over E D l) (r : Have E (progressive q D)) (t : Num E n)
    (y : Num E m) (s : TermAt E b (Cargo q n (segmentAt q m)))
    (a : Have E (premiseAt q l D (segmentAt q m) n b)) : Have E (fill D n) := by
  let k := motivation q p
  let z := below q y
  let i := index q y
  let g := endBranch q y
  let c := k.recParts z t i g s
  let h := k.eachBranch z i c.1
  let os := k.values z i c.1
  let w := use (argsType q y) (access E).sig g os
  let v := k.ihForm w t c.2
  obtain ⟨_,b₀⟩ := a
  let u := b₀.conv (k.ihRec t z i g s)
  let b₁ := project h v u
  let a₁ := previousAll p y c.1 b₁
  exact along p y t (restoreIndex t y c.1 c.2) (pay p r y a₁)

theorem fromEntry (p : Over E D l) (r : Have E (progressive q D)) (t : Num E n)
    (s : TermAt E b (Cargo q n (K (tree q))))
    (a : Have E (premiseAt q l D (K (tree q)) n b)) : Have E (fill D n) := by
  let k := motivation q p
  let f := nodes q E
  let c := k.argParts (nat E) t f s
  let e := k.ihArg t (nat E) f s
  let y := c.1
  let v := use (nat E) (access E).sig f y
  let w := segment q y
  let u := beta (nat E) ((access E).sig.wk (nat E).drop) (segment q (nat E).var) y
  let z := replaceNode p t v w u c.2
  let b₀ := c.2.conv (switch q t v w u)
  exact fromSegment p r t y b₀ (a.convert (e.thenEq z))

end Transfinite

end Arithmetic

end Script

end IIR

end

section
/-! 把单步进步性构造成原始 IIR 的消去方法，再在任意已有的可及证上求值。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def basis (q : SetLogic.PR 2) (l : Nat) (D : Family X) :=
  provesStep acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive D)
def givenNode (q : SetLogic.PR 2) (l : Nat) (D : Family X) (n f : Obj X) :=
  support acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive D) n f
def localCase (q : SetLogic.PR 2) (l : Nat) (D : Family X) (n : Obj X) :=
  inductiveCase acc.r l (K acc.I) (K acc.O) (K (tree q)) (motive D) n

variable (p : Over E D l) (r : Have E (progressive q D))
include p r

theorem oneNode (t : Num E n) (s : TermAt E b (Cargo q n (K (tree q)))) :
    Have E (givenNode q l D n b) := by
  let a := premisesType p t (accessible q E) s
  let k := motivation q p
  let h := k.intro k.signature t s
  let u := fromEntry (reindex p a.drop) (r.pull a.drop) (t.pull a.drop)
    (s.pull a.drop) (given a.var)
  exact imply a (k.test t h) (u.convert ((betaAt p t h).pull a.drop).rev)

theorem underIndex (t : Num E n) : Have E (localCase q l D n) := by
  let k := motivation q p
  let a := k.input k.signature t
  let i := t.pull a.drop
  let e := oneNode (q := q) (reindex p a.drop) (r.pull a.drop) i a.var
  let u := abstractArg a ((k.pull a.drop).methodType i a.var) e
  exact u

theorem method : Have E (basis q l D) := by
  let a := nat E
  let k := motivation q p
  let e := underIndex (q := q) (reindex p a.drop) (r.pull a.drop) a.var
  let u := abstractArg a ((k.pull a.drop).caseType a.var) e
  exact u

theorem onProof (t : Num E n) (w : Have E (Reached q n)) : Have E (fill D n) := by
  obtain ⟨_,h⟩ := method p r
  obtain ⟨_,a⟩ := w
  let k := motivation q p
  exact given ((k.get (k.eliminate h) t a).conv (betaAt p t a))

end Transfinite

end Arithmetic

end Script

end IIR

end

section
/-! 把原可及树展开到任意实前驱。在原目标上作依赖消去，得到该前驱自身的可及树。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

def node (q : PR 2) : Family X := Reached q Prod.snd
def children (q : PR 2) : Family X := Prior q Prod.snd

theorem nodeType (q : PR 2) (E : Base X) : Over E (node q) 0 :=
  member q (nat E).var
theorem kidsType (q : PR 2) (E : Base X) : Over E (children q) 0 :=
  initialType q (nodeType q _) (nat E).var

theorem assemble (r : Num E x) (u₀ : Have E (Prior q x)) : Have E (Reached q x) := by
  obtain ⟨_,w⟩ := u₀
  exact given (attachTerm q r w)

theorem grow (q : PR 2) (E : Base X) : Have E (progressive q (children q)) := by
  apply byStep q (kidsType q E)
  intro Y F m n r i h₀
  apply Transfinite.enough (nodeType q _) q i
  intro Z G a y d s j e
  exact assemble j (examine (kidsType q G) (i.pull s) (h₀.pull s) j (given e))

theorem descend (i : Num E x) (j : Num E y) (r : Have E (holds q y x))
    (w : Have E (Reached q x)) : Have E (Reached q y) := by
  let s := Transfinite.onProof (kidsType q E) (grow q E) i w
  exact examine (nodeType q E) i s j r

theorem complete (h₀ : Have (nat point).bind (Reached q Prod.snd)) : Proves q := by
  obtain ⟨_,k₀⟩ := h₀
  exact ⟨_,(lambda (nat point) (nodeType q point) k₀).has (x := ()) Deriv.empty⟩

end Script.Arithmetic.Path

end IIR

end

section
/-! 在原自然数类型上收集一份小依赖见证。取出的是两个带代入律的对象项。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

def someIndex (D : Family X) : Obj X :=
  fun x => (sum 0 0 (K ℕᵢ) (abs D) x).ty

theorem someType (p : Over E D 0) : Form E (someIndex D) 0 :=
  sumForm (nat E) (chooseType (nat E) p)

theorem giveSome (p : Over E D 0) (i : Num E n) (v : Have E (fill D n)) :
    Have E (someIndex D) := by
  obtain ⟨_,h⟩ := v
  exact given (pack (nat E) (chooseType (nat E) p) i (h.conv (letType (nat E) p i).rev))

theorem getSome (p : Over E D 0) (v : Have E (someIndex D)) :
    ∃ n, Num E n ∧ Have E (fill D n) := by
  obtain ⟨_,h⟩ := v
  let j := chooseType (nat E) p
  let t := proj₁ (nat E) j h
  exact ⟨_,t,given ((proj₂ (nat E) j h).conv (letType (nat E) p t))⟩

def andAt (a b : Obj X) : Obj X := fun x => (times 0 0 (a x) (b x)).ty

theorem giveBoth (s : Form E a 0) (r : Form E b 0) (h : Have E a) (k : Have E b) :
    Have E (andAt a b) := by
  obtain ⟨_,v⟩ := h
  obtain ⟨_,u⟩ := k
  exact given (pairOf s r v u)

theorem getBoth (s : Form E a 0) (r : Form E b 0) (v : Have E (andAt a b)) :
    Have E a ∧ Have E b := by
  obtain ⟨_,p⟩ := v
  let t := project s r p
  exact ⟨given t,given ((proj₂ s (constant s r) p).conv (constBeta s t r))⟩

theorem splitAt (d : Over E D 0) (base : Have E (fill D (K Counting.zero)))
    (step : ∀ {Y : Type} {F : Base Y} {m : Y → X} {v : Obj Y}, Arrow F E m → Num F v →
       Have F (fill (rebase D m) v) → Have F (fill (rebase D m) (succ v)))
    (t : Num E n) : Have E (fill D n) :=
  induct d base (step ((nat E).drop.comp d.drop) ((nat E).var.pull d.drop) (given d.var)) t

end Script.Arithmetic.Path

end IIR

end

section
/-! 以终点为参数，对步数递归生成一元小谓词。起点在该谓词中即有一条该长度的真实前驱链。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

abbrev Class (E : Base X) (p : Obj X) := TermAt E p (K (ℕᵢ ⟶ U 0))
def pathSort : Family X := K (ℕᵢ ⟶ U 0)
def endpoint (y : Obj X) : Obj X := abs (equalN Prod.snd (y ∘ Prod.fst))
def linkAt (q : PR 2) (x f : Obj X) : Family X :=
  andAt (holds q Prod.snd (x ∘ Prod.fst)) (act (f ∘ Prod.fst) Prod.snd)
def more (q : PR 2) (f : Obj X) : Obj X :=
  abs (someIndex (linkAt q Prod.snd (f ∘ Prod.fst)))
def forward (q : PR 2) : Success X := fun _ _ p => more q (K p) ()
def rows (q : PR 2) (y k : Obj X) : Obj X :=
  act (runNat 1 pathSort (endpoint y) (forward q)) k
def stepN (q : PR 2) (x y k : Obj X) : Obj X :=
  act (rows q y k) x

theorem rowType (E : Base X) : Form E (K (ℕᵢ ⟶ U 0)) 1 :=
  funSpace (nat E) (univ E 0)
theorem endpointType (j : Num E y) : Class E (endpoint y) :=
  chooseType (nat E) (idForm (nat _) (nat E).var (j.pull (nat E).drop))
theorem fieldType (q : PR 2) (i : Num E x) (v : Class E f) : Over E (linkAt q x f) 0 :=
  timesForm (relates q (nat E).var (i.pull (nat E).drop))
    (mapType (nat _) (v.pull (nat E).drop) (nat E).var)
theorem moreType (q : PR 2) (v : Class E f) : Class E (more q f) :=
  chooseType (nat E) (someType (fieldType q (nat E).var (v.pull (nat E).drop)))
theorem pathCourse (q : PR 2) (j : Num E y) : Course E 1 pathSort (endpoint y) (forward q) :=
  ⟨rowType _,endpointType j,fun _ _ h => moreType q h⟩

theorem covered (q : PR 2) (j : Num E y) (s : Num E k) : Class E (rows q y k) :=
  (pathCourse q j).apply s

theorem leg (q : PR 2) (i : Num E x) (j : Num E y) (s : Num E k) :
    Form E (stepN q x y k) 0 := mapType (nat E) (covered q j s) i

theorem nilEq (q : PR 2) (i : Num E x) (j : Num E y) :
    Same E (stepN q x y (K Counting.zero)) (equalN x y) 0 :=
  (arrowEq (nat E) (univ E 0) (pathCourse q j).beginEq i i.same).thenEq
    (letType (nat E) (idForm (nat _) (nat E).var (j.pull (nat E).drop)) i)

theorem consEq (q : PR 2) (i : Num E x) (j : Num E y) (s : Num E k) :
    Same E (stepN q x y (succ k)) (someIndex (linkAt q x (rows q y k))) 0 :=
  (arrowEq (nat E) (univ E 0) ((pathCourse q j).endEq s) i i.same).thenEq
    (letType (nat E)
      (someType (fieldType q (nat E).var ((covered q j s).pull (nat E).drop))) i)

end Script.Arithmetic.Path

end IIR

end

section
/-! 逐项建立前驱路径的零长、添边和实分解。开放路径的长度为对象自然数，不受元层的固定上界限制。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

def trail (q : PR 2) (x y : Obj X) : Family X :=
  stepN q (x ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd
def route (q : PR 2) (x y : Obj X) : Obj X := someIndex (trail q x y)

abbrev Travel (E : Base X) (q : PR 2) (x y : Obj X) := Have E (route q x y)
theorem trailType (q : PR 2) (i : Num E x) (j : Num E y) : Over E (trail q x y) 0 :=
  leg q (i.pull (nat E).drop) (j.pull (nat E).drop) (nat E).var
theorem routeType (q : PR 2) (i : Num E x) (j : Num E y) : Form E (route q x y) 0 :=
  someType (trailType q i j)
theorem stationary (q : PR 2) (i : Num E x) : Travel E q x x :=
  giveSome (trailType q i i) (start E) ((reflAt i).convert (nilEq q i i).rev)

theorem link (i : Num E x) (j : Num E y) (t : Num E z) (s : Num E k)
    (e : Have E (holds q y x)) (v : Have E (stepN q y z k)) :
    Have E (stepN q x z (succ k)) :=
  (giveSome (fieldType q i (covered q t s)) j
    (giveBoth (relates q j i) (leg q j t s) e v)).convert (consEq q i t s).rev

theorem unlink (i : Num E x) (j : Num E y) (s : Num E k)
    (v : Have E (stepN q x y (succ k))) :
    ∃ m, Num E m ∧ Have E (holds q m x) ∧ Have E (stepN q m y k) := by
  obtain ⟨_,t,a⟩ := getSome (fieldType q i (covered q j s)) (v.convert (consEq q i j s))
  exact ⟨_,t,getBoth (relates q t i) (leg q t j s) a⟩

theorem first (i : Num E x) (j : Num E y) (t : Num E z)
    (e : Have E (holds q y x)) (v : Travel E q y z) : Travel E q x z := by
  obtain ⟨_,s,r⟩ := getSome (trailType q j t) v
  exact giveSome (trailType q i t) (increment s) (link i j t s e r)

theorem step (i : Num E x) (j : Num E y) (e : Have E (holds q y x)) : Travel E q x y :=
  first i j j e (stationary q j)

end Script.Arithmetic.Path

end IIR

end

section
/-! 沿路径反向搬运任意小谓词。在原类型论对长度做归纳，归纳假设保留可变起点。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

def Back (E : Base X) (q : PR 2) (D : Family X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {x y}, Arrow F E m → Num F x → Num F y →
    Have F (holds q y x) → Have F (fill (rebase D m) y) → Have F (fill (rebase D m) x)

def cell (q : PR 2) (D : Family X) (y k : Obj X) : Family X :=
  fun a => stepN q Prod.snd (y ∘ Prod.fst) (k ∘ Prod.fst) a ⟶ D a
def goal (q : PR 2) (D : Family X) (y k : Obj X) : Obj X :=
  prod (K ℕᵢ) (cell q D y k)
def demand (q : PR 2) (D : Family X) (y : Obj X) : Family X :=
  goal q (rebase D Prod.fst) (y ∘ Prod.fst) Prod.snd

theorem cellType (q : PR 2) (p : Over E D 0) (j : Num E y) (s : Num E k) :
    Over E (cell q D y k) 0 :=
  funSpace (leg q (nat E).var (j.pull (nat E).drop) (s.pull (nat E).drop)) p

theorem demandType (q : PR 2) (p : Over E D 0) (j : Num E y) :
    Over E (demand q D y) 0 :=
  makePi (nat _) (cellType q (reindex p (nat E).drop) (j.pull (nat E).drop) (nat E).var)

theorem conclude (p : Over E D 0) (j : Num E y) (s : Num E k)
    (v : Have E (goal q D y k)) (i : Num E x) (u : Have E (stepN q x y k)) :
    Have E (fill D x) :=
  (v.atArg (nat E) (cellType q p j s) i).use (leg q i j s) (atNumber p i) u

theorem establish (q : PR 2) (p : Over E D 0) (j : Num E y) (s : Num E k)
    (v : ∀ {Y : Type} {F : Base Y} {m : Y → X} {x}, Arrow F E m → Num F x →
       Have F (stepN q x (y ∘ m) (k ∘ m)) → Have F (fill (rebase D m) x)) :
    Have E (goal q D y k) := by
  let a := nat E
  let b := leg q a.var (j.pull a.drop) (s.pull a.drop)
  exact abstractArg a (cellType q p j s) (imply b p
    (v (a.drop.comp b.drop) (a.var.pull b.drop) (given b.var)))

theorem reverse (i : Num E x) (j : Num E y) (e : IsEqual E x y) :
    IsEqual E y x :=
  along (D := equalN Prod.snd (x ∘ Prod.fst))
    (idForm (nat _) (nat E).var (i.pull (nat E).drop)) i j e (reflAt i)

theorem fold (p : Over E D 0) (b : Back E q D) (i : Num E x) (j : Num E y)
    (w : Travel E q x y) (v : Have E (fill D y)) : Have E (fill D x) := by
  obtain ⟨_,s,l⟩ := getSome (trailType q i j) w
  refine conclude p j s (splitAt (demandType q p j) ?_ ?_ s) i l
  · apply establish q p j (start E)
    intro Y F m z e t a
    let r := j.pull e
    exact along (reindex p e) r t (reverse t r (a.convert (nilEq q t r))) (v.pull e)
  · intro Y F m z e t ih
    apply establish q (reindex p e) (j.pull e) (increment t)
    intro Z G h u a n₀ path
    let c := e.comp a
    obtain ⟨_,r,r₀,w₀⟩ := unlink n₀ (j.pull c) (t.pull a) path
    exact b c n₀ r r₀ (conclude (reindex p c) (j.pull c) (t.pull a) (ih.pull a) r w₀)

end Script.Arithmetic.Path

end IIR

end

section
/-! 给第一层覆盖构造实际基座。位置是对象自然数，沿原前驱路径移动，停机断言正是指定程序的原可及性。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

open Mahlo.Place

theorem compose (i : Num E x) (j : Num E y) (t : Num E z)
    (u₀ : Travel E q x y) (v₀ : Travel E q y z) : Travel E q x z := by
  have p : Over E (route q Prod.snd (z ∘ Prod.fst)) 0 :=
    routeType q (nat E).var (t.pull (nat E).drop)
  have a : Back E q (route q Prod.snd (z ∘ Prod.fst)) := by
    intro Y F m r s b r₀ s₀ e w
    exact first (q := q) (z := z ∘ m) r₀ s₀ (t.pull b) e w
  exact fold (D := route q Prod.snd (z ∘ Prod.fst)) (q := q) p a i j u₀ v₀

def kept (q : PR 2) (z : Obj X) : Family X :=
  fun p => atPoint q p.2 ⟶ atPoint q (z p.1)
theorem carried (i : Num E x) (j : Num E y) (u₀ : Travel E q x y)
    (v₀ : Have E (Reached q x)) : Have E (Reached q y) := by
  have p : Over E (kept q y) 0 :=
    funSpace (nodeType q E) (member q (j.pull (nat E).drop))
  let a := member q j
  have b₀ : Have E (fill (kept q y) y) := imply a a (given a.var)
  apply Have.use (fold p ?_ i j u₀ b₀) (member q i) a v₀
  intro Y F m l r f₀ l₀ r₀ e w
  let b := member q l₀
  let d := member q (j.pull f₀)
  exact imply b d ((w.pull b.drop).use (member q (r₀.pull b.drop)) (d.wk b.drop)
    (descend (l₀.pull b.drop) (r₀.pull b.drop) (e.pull b.drop) (given b.var)))

def room (q : PR 2) : Room X where
  pt := K ℕᵢ
  rel := fun _ x y => route q (K x) (K y) ()
  stop := fun _ x => atPoint q x

theorem site (q : PR 2) (E : Base X) : Site E 0 (room q) where
  points := nat E
  passage _ := routeType q
  bottom _ := member q
  stay _ := stationary q
  chain _ := compose (q := q)
  pass _ := carried (q := q)

end Script.Arithmetic.Path

end IIR

end

section
/-! 实际测试子集的谓词。某数的所有后继世界与当前位置的所有后继世界相交之处均停止。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

open Mahlo.Place

def cone (q : PR 2) (x : Obj X) : Mahlo.Place.Row X :=
  fun t y => route q (K (x t)) (K y) ()

def avoid (q : PR 2) (x : Obj X) : Mahlo.Place.Row X :=
  Mahlo.Place.no (room q) (cone q x)

abbrev Away (E : Base X) (q : PR 2) (x w : Obj X) := Has E (avoid q x) w

theorem coneType (q : PR 2) (i : Num E x) : Fits E (room q) 0 (cone q x) :=
  fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ r j => routeType q (i.pull r) j
theorem stable (q : PR 2) (i : Num E x) : Fixed E (room q) 0 (avoid q x) :=
  (site q E).negative (coneType q i) (fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ r j t a w => compose (q := q) (i.pull r) j t w a)

theorem cross (i : Num E x) (j : Num E y) (t : Num E z) (w : Away E q x y)
    (p : Travel E q y z) (r : Travel E q x z) : Have E (Reached q z) :=
  (site q E).refute (coneType q i) j w t p r

theorem pay (i : Num E x) (j : Num E y) (w : Away E q x y)
    (p : Travel E q y x) : Have E (Reached q x) :=
  cross i j i w p (stationary q i)

theorem recover (i : Num E x) (w : Away E q x x) : Have E (Reached q x) :=
  pay i i w (stationary q i)

def asks (E : Base X) (q : PR 2) (x y : Obj X) : Prop :=
  ∀ {Y : Type} {F : Base Y} {m : Y → X} {z : Obj Y}, Arrow F E m →
    Num F z → Have F (holds q z (x ∘ m)) → Away F q z (y ∘ m)

theorem atRoot (i : Num E x) (j : Num E y) (p : Travel E q y x)
    (h : asks (E := E) q x y) : Have E (Reached q x) := by
  apply assemble i
  apply Transfinite.enough (nodeType q _) q i
  intro Y F m z _ e l d
  let b := j.pull e
  let a := i.pull e
  exact pay (q := q) l b (h e l (given d))
    (compose b a l (p.pull e) (step a l (given d)))

end Script.Arithmetic.Path

end IIR

end

section
/-! 每次到达共同位置时实拆一条内部路径。零步用前驱可及性造树，正步沿首边调用原进步假设。 -/
namespace IIR

namespace Script.Arithmetic.Path
open Write Counting
open SetLogic (PR)
variable {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

open Mahlo.Place

theorem carryPath {m : Y → X} (p : Travel E q x y) (r : Arrow F E m) :
    Travel F q (x ∘ m) (y ∘ m) := Have.pull (m := m) (a := route q x y) p r

theorem asks.pull {m : Y → X} (h : asks E q x y) (r : Arrow F E m) :
    asks F q (x ∘ m) (y ∘ m) :=
  fun s => h (r.comp s)

theorem atSame (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (e : IsEqual E x z) : Have E (Reached q z) := by
  have a : Over E (route q (y ∘ Prod.fst) Prod.snd) 0 :=
    routeType q (j.pull (nat E).drop) (nat E).var
  let b := along a t i (reverse i t e) p
  exact along (nodeType q E) i t e (atRoot i j b h)

theorem afterEdge (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (s : Num E k) (e : Have E (stepN q x z (succ k))) :
    Have E (Reached q z) := by
  obtain ⟨_,u,r,w⟩ := unlink i t s e
  exact cross (q := q) u j t (h (Arrow.refl E) u r) p
    (giveSome (trailType q u t) s w)

def meeting (q : PR 2) (x z : Obj X) : Family X :=
  fun a => trail q x z a ⟶ atPoint q (z a.1)

theorem meet (i : Num E x) (j : Num E y) (t : Num E z) (p : Travel E q y z)
    (h : asks E q x y) (r : Travel E q x z) : Have E (Reached q z) := by
  obtain ⟨_,s,w⟩ := getSome (trailType q i t) r
  let f := member q t
  have d : Over E (meeting q x z) 0 := funSpace (trailType q i t) (f.wk (nat E).drop)
  apply Have.use (splitNumber d ?_ ?_ s) (leg q i t s) f w
  · let v₀ := leg q i t (start E)
    let e := v₀.drop
    exact imply v₀ f (atSame (q := q) (i.pull e) (j.pull e) (t.pull e) (carryPath p e)
      (h.pull e) ((given v₀.var).convert ((nilEq q i t).pull e)))
  · let a := nat E
    let b := leg q (i.pull a.drop) (t.pull a.drop) (increment a.var)
    let u := a.drop.comp b.drop
    exact imply b (f.wk a.drop) (afterEdge (q := q) (i.pull u) (j.pull u) (t.pull u) (carryPath p u)
      (h.pull u) (a.var.pull b.drop) (given b.var))

theorem advance (i : Num E x) (j : Num E y) (h : asks E q x y) :
    Away E q x y :=
  (site q E).dismiss (coneType q i) j
    (fun e t₀ p => meet (i.pull e) (j.pull e) t₀ p (h.pull e))

end Script.Arithmetic.Path

end IIR

end

section
/-! 把开放对象语境和实际前驱位置组成一类可换基的世界。新名字可含新变量。 -/
namespace IIR

namespace Endpoint
open Write Script Script.Arithmetic Script.Arithmetic.Path Beth
open SetLogic (PR)
variable {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}

structure Place where
  X : Type
  base : Base X
  term : Obj X
  num : Num base term

structure Go (q : PR 2) (w v : Place) : Type 1 where
  subst : v.X → w.X
  weakening : Arrow v.base w.base subst
  along : Travel v.base q (w.term ∘ subst) v.term

variable {w v u : Place}

def Go.wk (q : PR 2) (w : Place) {Y} {L : Base Y} {f : Y → w.X} (r : Arrow L w.base f) :
    Go q w ⟨Y,L,w.term ∘ f,w.num.pull r⟩ :=
  ⟨f,r,stationary q (w.num.pull r)⟩

def here (q : PR 2) (w : Place) : Go q w w :=
  ⟨id,Arrow.refl w.base,stationary q w.num⟩

def link (a : Go q w v) (b : Go q v u) : Go q w u :=
  ⟨a.subst ∘ b.subst,a.weakening.comp b.weakening,
    compose (q := q) (w.num.pull (a.weakening.comp b.weakening))
      (v.num.pull b.weakening) u.num (carryPath a.along b.weakening) b.along⟩

abbrev End (q : PR 2) (w : Place) := Have w.base (Reached q w.term)

theorem later (a : Go q w v) (h : End q w) : End q v :=
  carried (q := q) (w.num.pull a.weakening) v.num a.along (h.pull a.weakening)

def start : Place :=
  let b := nat point
  ⟨Unit × Term,b.bind,Prod.snd,b.var⟩

theorem read (h : End q start) : Proves q := complete h

/-- 名字域的规范只管开放表达式和换基；不要求每个世界的名字都来自先前世界。 -/
structure Names where
  admits : {X : Type} → Base X → Obj X → Prop
  defaultName : ∀ {X : Type} (E : Base X), {x : Obj X // admits E x}
  change : ∀ {X Y : Type} {E : Base X} {L : Base Y} {f : Y → X} {x},
    Arrow L E f → admits E x → admits L (x ∘ f)

abbrev Names.At (N : Names) (w : Place) := {x : Obj w.X // N.admits w.base x}
abbrev frame (q : PR 2) (N : Names) : Beth.Frame where
  World := Place
  D := N.At
  Map := Go q
  stay := here q _
  comp := link
  send a b := ⟨b.val ∘ a.subst,N.change a.weakening b.property⟩
  here _ := rfl
  path _ _ _ := rfl
  stop := End q
  keep := later
  seed w := N.defaultName w.base

end Endpoint

end IIR

end
