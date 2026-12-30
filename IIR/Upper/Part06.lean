import IIR.Upper.Part05

set_option autoImplicit false

section
/-! 读出真实已发码的函数作用、外延和引入，以及函数码的混合层比较。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {p : Rules A} {n : Nat}
variable (s : Checks m p n T)
include s

namespace Checks

theorem symmetry (h : Q m T k x y) : Q m T k y x :=
  (s.sound (s.clean h)).rev h

theorem transitive (h : Q m T k x y) (g : Q m T k y z) : Q m T k x z :=
  (s.sound (s.clean h)).comp h g

theorem action (h : Q m T (arrow m a b) f g) (q : Q m T a x y) :
    ∃ c, m.ap b x = some c ∧ LiftRel (Q m T c) (m.ap f x) (m.ap g y) := by
  rw [(s.origin.correct.product a b (s.clean h)).2] at h
  obtain ⟨u,v,l,r,c,k,e⟩ := h _ _ q
  exact ⟨c,k,u,v,l,r,e⟩

theorem pointwise {f' g'} (h : Q m T (arrow m a b) f g)
    (u : ∀ x, Q m T a x x → m.ap f' x = m.ap f x)
    (v : ∀ y, Q m T a y y → m.ap g' y = m.ap g y) :
    Q m T (arrow m a b) f' g' := by
  obtain ⟨k,t⟩ := s.origin.correct.product a b (s.clean h)
  rw [t] at h ⊢
  intro x y r
  rw [u x (k.1.2.left r),v y (k.1.2.right r)]
  exact h x y r

theorem arrowForm (h : TypeEq m T a c) (g : Over m T a b d) :
    TypeEq m T (arrow m a b) (arrow m c d) := by
  have p := s.sound h.1
  have q := s.closed.product (g.left ⟨h.1,p⟩)
  have r := s.closed.product (g.right ⟨h,p⟩)
  exact ⟨q,r,(s.origin.correct.product a b q).2.trans
    ((g.pi ⟨h,p⟩).trans (s.origin.correct.product c d r).2.symm)⟩

theorem sigmaForm (h : TypeEq m T a c) (g : Over m T a b d) :
    TypeEq m T (sum m a b) (sum m c d) := by
  have p := s.sound h.1
  have q := s.closed.sum (g.left ⟨h.1,p⟩)
  have r := s.closed.sum (g.right ⟨h,p⟩)
  exact ⟨q,r,(s.origin.correct.sigma a b q).2.trans
    ((g.sigma ⟨h,p⟩).trans (s.origin.correct.sigma c d r).2.symm)⟩

end Checks
end Table

end IIR

end

section
/-! 以层列的末表解释任何项的解码。有效的宇宙相等在所有较高层给出同一关系。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

variable (s : Series m p n T)
variable (e : m.Exact) (sym : Symbol → Digits M w)

namespace Series

include s in
theorem agree {i : Nat} (q : Q m T (tower m i) x y) : Q m T x = Q m T y := by
  obtain ⟨R,v,j,l⟩ := s.lower i ((s.checks.below i).mp (s.checks.clean q))
  rw [l] at q
  exact (Stable.eq j.stable q).2.2

include s in
theorem level {i : Nat} (h : i+1 < n) :
    Q m T (tower m (i+1)) (tower m i) (tower m i) := by
  obtain ⟨S,v,_,j⟩ := s.lower _ h
  rw [j]
  have g := (v.checks.below i).mpr (Nat.lt_succ_self _)
  exact ⟨g,g,rfl⟩

def world (s : Series m p n T) (e : m.Exact) (sym : Symbol → Digits M w) :
    Space (Digits M w) where
  toMachine := m
  exactApp := e
  Q := Q m T
  univ := tower m
  piTag := label m 1
  sym := sym
  symmetric := fun {_ _ _} h => s.checks.symmetry h
  compose := fun {_ _ _ _} h g => s.checks.transitive h g
  same := fun {_ _ _} h => s.agree h
  act := fun {_ _ _ _ _ _} h q => s.checks.action h q
  ext := fun {_ _ _ _ _ _} h x y => s.checks.pointwise h x y

theorem piIntro (l : Nat) : (s.world e sym).PiIntro l := by
  intro a b f g t h
  have u := s.checks.clean t
  obtain ⟨S,v,j,d⟩ := s.lower _ ((s.checks.below l).mp u)
  change Q m T (tower m l) (arrow m a b) (arrow m a b) at t
  rw [d] at t
  change Q m T (arrow m a b) f g
  rw [(s.checks.origin.correct.product a b (j.stable t.1).1).2]
  intro x y r
  obtain ⟨c,w,z,k,p,q,o⟩ := h _ _ r
  exact ⟨z,k,p,q,c,w,o⟩

end Series
namespace Series
include s in
theorem align {i j : Nat} (b : j < n) (u : i ≤ j)
    (a c f g : Digits M w) (h : Q m T (tower m i) a c)
    (l : ∀ x y, Q m T a x y → LiftRel (Q m T (tower m j)) (m.ap f x) (m.ap g y)) :
    ∃ S, Series m p j S ∧ Extends m S T ∧ Q m T (tower m j) = TypeEq m S ∧
      TypeEq m S a c ∧ Over m S a f g := by
  obtain ⟨S,v,d,z⟩ := s.lower _ b
  have e := s.subtype u b h
  rw [z] at e
  refine ⟨_,v,d,z,e,?_⟩
  intro x y r
  rw [(d.stable e.1).2] at r
  have p := l _ _ r
  rw [z] at p
  exact p

theorem piForm {i j : Nat} (b : max i j < n) : (s.world e sym).PiForm i j := by
  intro a c f g h l
  obtain ⟨S,v,d,z,k,o⟩ := s.align b (Nat.le_max_left ..) a c f g h (by
    intro x y r
    obtain ⟨_,t,u,w,y,l,p⟩ := l _ _ r
    obtain rfl := Option.some.inj t
    exact ⟨u,w,y,l,s.subtype (Nat.le_max_right ..) b p⟩)
  change Q m T (tower m (max i j)) (arrow m a f) (arrow m c g)
  rw [z]
  exact v.checks.arrowForm k o

end Series

end
end Table

end IIR

end

section
/-! 按两个实际求值结果刻画类型。Π 的结果纤维可同时读取两边
实参。形成检查只在本张表进行，可在任意底层或末层使用。 -/
namespace IIR.Ordinary
open Table
variable {A : Type} {m : Machine A} {T : A → Prop} {p : Rules A} {n : Nat}
  {R : Relation A} {S : A → A → Relation A} {x y : A}
  {l r : Option A}

def Describes (m : Machine A) (T : A → Prop) (l r : Option A) (R : Relation A) :=
  ∃ a b, l = some a ∧ r = some b ∧ TypeEq m T a b ∧ Q m T a = R

def All (m : Machine A) (R : Relation A) (S : A → A → Relation A) : Relation A :=
  fun f g => ∀ x y, R x y → LiftRel (S x y) (m.ap f x) (m.ap g y)

def Both (m : Machine A) (R : Relation A) (S : A → A → Relation A) : Relation A :=
  fun t u => ∃ x y z w, t = m.pair x z ∧ u = m.pair y w ∧ R x y ∧ S x y z w

namespace Describes

theorem known {a b : A} (e : TypeEq m T a b) :
    Describes m T (some a) (some b) (Q m T a) := ⟨_,_,rfl,rfl,e,rfl⟩

theorem both {a b : A} (h : Describes m T (some a) (some b) R) :
    TypeEq m T a b ∧ Q m T a = R := by
  obtain ⟨_,_,l,r,e,t⟩ := h
  obtain rfl := Option.some.inj l
  obtain rfl := Option.some.inj r
  exact ⟨e,t⟩

theorem self (h : Has m T x) :
    Describes m T (some x) (some x) (Q m T x) := known ⟨h,h,rfl⟩

theorem per (d : Describes m T l r R) (s : Checks m p n T) : Per R := by
  obtain ⟨_,_,_,_,h,rfl⟩ := d
  exact s.sound h.1

theorem rev (d : Describes m T l r R) : Describes m T r l R := by
  obtain ⟨a,b,x,y,h,t⟩ := d
  exact ⟨b,a,y,x,(typeEqPer m T).rev h,h.2.2.symm.trans t⟩

theorem fiber {b : A} (d : Describes m T (m.ap b x) r R) :
    Fiber m T b x = R := by
  obtain ⟨a,_,e,_,_,rfl⟩ := d
  funext u v
  simp [Fiber,e]

theorem over {a b d : A}
    (h : ∀ x y, Q m T a x y → Describes m T (m.ap b x) (m.ap d y) (S x y)) :
    Over m T a b d := by
  intro x y t
  obtain ⟨_,_,f,g,u,_⟩ := h x y t
  exact ⟨_,_,f,g,u⟩

theorem product {b d : A} (s : Checks m p n T)
    (dom : Describes m T l r R)
    (cod : ∀ x y, R x y → Describes m T (m.ap b x) (m.ap d y) (S x y)) :
    Describes m T (l.map (fun a => arrow m a b)) (r.map (fun c => arrow m c d))
      (All m R S) := by
  obtain ⟨a,c,rfl,rfl,t,rfl⟩ := dom
  have g := s.arrowForm t (over cod)
  refine ⟨_,_,rfl,rfl,g,?_⟩
  rw [(s.origin.correct.product a b g.1).2]
  funext u v
  unfold Pi All
  apply propext
  exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun h => by
    rw [(cod x y h).fiber]

theorem sigma {b d : A} (s : Checks m p n T)
    (dom : Describes m T l r R)
    (cod : ∀ x y, R x y → Describes m T (m.ap b x) (m.ap d y) (S x y)) :
    Describes m T (l.map (fun a => sum m a b)) (r.map (fun c => sum m c d))
      (Both m R S) := by
  obtain ⟨a,c,rfl,rfl,t,rfl⟩ := dom
  have g := s.sigmaForm t (over cod)
  refine ⟨_,_,rfl,rfl,g,?_⟩
  rw [(s.origin.correct.sigma a b g.1).2]
  funext u v
  unfold Table.Sigma Both
  apply propext
  exact exists_congr fun x => exists_congr fun y => exists_congr fun z => exists_congr fun w =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => by
      rw [(cod x y h).fiber]

end Describes

end IIR.Ordinary

end

section
/-! 签名码的三个构造子共用标签，但各自保留原字段。
普通版补入的内部指标不改变外部的应用项数。 -/
namespace IIR.Table
variable {A : Type} (m : Machine A)

def stopAt (z o : A) := mark m 0 (m.pair z o)
def argAt (a b : A) := mark m 1 (m.pair a b)
def recAt (a j b : A) := mark m 2 (m.pair a (m.pair j b))

end IIR.Table

end

section
/-! 载体用不同首标记录普通和带指标两种形状。索引所在宇宙不改变键。 -/
namespace IIR.Table
variable {A : Type} (m : Machine A)

def plainKey (s : A) := mark m 0 (m.pair (pt m) s)
def indexedKey (i s : A) := mark m 1 (m.pair i s)

end IIR.Table

end

section
/-! 把单参程序作用到从右结合的序对上。所有部分应用都能算出闭包。
完整应用保持 Option 等式，不要求末端程序停机。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def tag (n : Nat) : A := m.join₁ (Table.label m n)
def two (g : A) : A := m.s₂ (m.k₁ (m.s₁ (m.k₁ g))) m.join
def two₁ (g x : A) : A := m.s₂ (m.k₁ g) (m.join₁ x)

theorem tag_at (n : Nat) (x : A) :
    m.ap (tag m n) x = some (Table.mark m n x) := m.mkxy _ _

theorem two_at (g x : A) :
    m.ap (two m g) x = some (two₁ m g x) :=
  m.sxyz (m.kxy ..) (m.mkx _) (m.sxy ..)

theorem two_end {m : Machine A} (h : m.Exact) (g x y : A) :
    m.ap (two₁ m g x) y = m.ap g (m.pair x y) := by
  rw [two₁,h.apply,m.kxy,m.mkxy]
  rfl

def makeTwo := m.s₂ (m.thenRun (m.thenRun (m.thenRun m.k m.s) m.k) m.s) (m.k₁ m.join)

theorem makeTwo_at (g : A) : m.ap (makeTwo m) g = some (two m g) := by
  have a := m.sxyz (m.kxy m.s g) (m.kx g) (m.sx _)
  have b := m.sxyz (m.kxy m.k g) a (m.kx _)
  have c := m.sxyz (m.kxy m.s g) b (m.sx _)
  exact m.sxyz c (m.kxy _ g) (m.sxy ..)

def three (g : A) : A := m.thenRun (two m g) (makeTwo m)
def three₁ (g x : A) := two m (two₁ m g x)
def three₂ (g x y : A) := two₁ m (two₁ m g x) y

theorem three_at (g x : A) :
    m.ap (three m g) x = some (three₁ m g x) :=
  m.sxyz (m.kxy ..) (two_at ..) (makeTwo_at ..)

theorem three_next (g x y : A) :
    m.ap (three₁ m g x) y = some (three₂ m g x y) := two_at .. 

theorem three_end {m : Machine A} (h : m.Exact) (g x y z : A) :
    m.ap (three₂ m g x y) z = m.ap g (m.pair x (m.pair y z)) := by
  rw [three₂,two_end h,two_end h]

end IIR.Realize

end

section
/-! 普通常项。层参数在语法与类型中保留，数值程序可共用。
布尔消去只对两种实际构造值给出计算律，路径消去取第四参。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def sigma := two m (tag m 2)
def pair := m.k₁ (m.k₁ m.join)
def fst := m.k₁ (m.k₁ m.left)
def snd := m.k₁ (m.k₁ m.right)
def unit := Table.pt m
def star := m.zero
def bool := Table.two m
def yes := m.zero
def no := m.succ m.zero
def cases := m.k₁ m.test
def eq := three m (tag m 5)
def refl := m.k₁ (m.k₁ m.zero)
def path := m.k₁ (m.k₁ (m.k₁ (m.thenRun m.k m.k)))

theorem sigma_at (a : A) :
    m.ap (sigma m) a = some (two₁ m (tag m 2) a) := two_at ..

theorem sigma_end {m : Machine A} (h : m.Exact) (a b : A) :
    m.ap (two₁ m (tag m 2) a) b = some (Table.sum m a b) := by
  rw [two_end h]
  exact tag_at ..

theorem pair_at (a : A) : m.ap (pair m) a = some (m.k₁ m.join) := m.kxy ..
theorem pair_next (b : A) : m.ap (m.k₁ m.join) b = some m.join := m.kxy ..
theorem pair_left (x : A) : m.ap m.join x = some (m.join₁ x) := m.mkx x
theorem pair_end (x y : A) : m.ap (m.join₁ x) y = some (m.pair x y) := m.mkxy ..

theorem fst_at (a : A) : m.ap (fst m) a = some (m.k₁ m.left) := m.kxy ..
theorem fst_next (b : A) : m.ap (m.k₁ m.left) b = some m.left := m.kxy ..
theorem fst_end (x y : A) : m.ap m.left (m.pair x y) = some x := m.fst ..

theorem snd_at (a : A) : m.ap (snd m) a = some (m.k₁ m.right) := m.kxy ..
theorem snd_next (b : A) : m.ap (m.k₁ m.right) b = some m.right := m.kxy ..
theorem snd_end (x y : A) : m.ap m.right (m.pair x y) = some y := m.snd ..

theorem cases_at (p : A) : m.ap (cases m) p = some m.test := m.kxy ..
theorem cases_left (u : A) : m.ap m.test u = some (m.test₁ u) := m.tx ..
theorem cases_right (u v : A) : m.ap (m.test₁ u) v = some (m.test₂ u v) := m.txy ..
theorem cases_yes (u v : A) : m.ap (m.test₂ u v) (yes m) = some u := m.zcase ..
theorem cases_no (u v : A) : m.ap (m.test₂ u v) (no m) = some v := m.scase ..

theorem eq_at (a : A) :
    m.ap (eq m) a = some (three₁ m (tag m 5) a) := three_at ..
theorem eq_next (a x : A) :
    m.ap (three₁ m (tag m 5) a) x = some (three₂ m (tag m 5) a x) := three_next ..

theorem eq_end {m : Machine A} (h : m.Exact) (a x y : A) :
    m.ap (three₂ m (tag m 5) a x) y = some (Table.path m a x y) := by
  rw [three_end h]
  exact tag_at ..

theorem refl_at (a : A) : m.ap (refl m) a = some (m.k₁ m.zero) := m.kxy ..
theorem refl_end (x : A) : m.ap (m.k₁ m.zero) x = some m.zero := m.kxy ..

theorem path_at (a : A) :
    m.ap (path m) a = some (m.k₁ (m.k₁ (m.thenRun m.k m.k))) := m.kxy ..
theorem path_base (x : A) :
    m.ap (m.k₁ (m.k₁ (m.thenRun m.k m.k))) x = some (m.k₁ (m.thenRun m.k m.k)) :=
  m.kxy ..
theorem path_motive (p : A) :
    m.ap (m.k₁ (m.thenRun m.k m.k)) p = some (m.thenRun m.k m.k) := m.kxy ..
theorem path_given (u : A) :
    m.ap (m.thenRun m.k m.k) u = some (m.k₁ (m.k₁ u)) :=
  m.sxyz (m.kxy ..) (m.kx u) (m.kx _)
theorem path_other (u y : A) : m.ap (m.k₁ (m.k₁ u)) y = some (m.k₁ u) := m.kxy ..
theorem path_end (u e : A) : m.ap (m.k₁ u) e = some u := m.kxy ..

end IIR.Realize

end

section
/-! 实际的签名形成及三种构造。带指标版的索引层不进入数值程序。
dropIO 仅用于不读取 I、O 的常项，两种调用的实参数量与原语法一致。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def dropIO : Shape → A → A
  | .plain, f => m.k₁ f
  | .indexed _, f => m.k₁ (m.k₁ f)

theorem drop_one (f o : A) :
    m.ap (dropIO m .plain f) o = some f := m.kxy ..
theorem drop_index (k : Nat) (f i : A) :
    m.ap (dropIO m (.indexed k) f) i = some (m.k₁ f) := m.kxy ..
theorem drop_output (f o : A) :
    m.ap (m.k₁ f) o = some f := m.kxy ..

def fill (z : A) := m.s₂ m.identity (m.k₁ z)
theorem fill_at {m : Machine A} (h : m.Exact) (z f : A) :
    m.ap (fill m z) f = m.ap f z := by
  rw [fill,h.apply,m.identical,m.kxy]
  rfl

def schemaTag (i : Nat) := m.thenRun (m.join₁ (Table.tower m i)) (tag m 6)
def sig (i : Nat) : Shape → A
  | .indexed _ => two m (schemaTag m i)
  | .plain => m.thenRun m.k (two₁ m (schemaTag m i) (Table.pt m))

theorem sig_index (i k : Nat) (x : A) :
    m.ap (sig m i (.indexed k)) x = some (two₁ m (schemaTag m i) x) := two_at ..

theorem sig_end {m : Machine A} (h : m.Exact) (i : Nat) (x o : A) :
    m.ap (two₁ m (schemaTag m i) x) o = some (Table.schema m (Table.tower m i) x o) := by
  rw [two_end h]
  exact m.sxyz (m.kxy ..) (m.mkxy ..) (tag_at ..)

theorem sig_plain {m : Machine A} (h : m.Exact) (i : Nat) (o : A) :
    m.ap (sig m i .plain) o =
      some (Table.schema m (Table.tower m i) (Table.pt m) (m.k₁ o)) :=
  m.sxyz (m.kxy ..) (m.kx o) (sig_end h ..)

def stopCore : Shape → A
  | .plain => two₁ m (tag m 0) m.zero
  | .indexed _ => two m (tag m 0)

def stop (s : Shape) := dropIO m s (stopCore m s)
def arg (s : Shape) := dropIO m s (two m (tag m 1))

theorem stop_index (k : Nat) (z : A) :
    m.ap (stopCore m (.indexed k)) z = some (two₁ m (tag m 0) z) := two_at ..
theorem stop_end {m : Machine A} (h : m.Exact) (z o : A) :
    m.ap (two₁ m (tag m 0) z) o = some (Table.stopAt m z o) := by
  rw [two_end h]
  exact tag_at ..

theorem stop_plain {m : Machine A} (h : m.Exact) (o : A) :
    m.ap (stopCore m .plain) o = some (Table.stopAt m m.zero o) := stop_end h ..

theorem arg_at (a : A) :
    m.ap (two m (tag m 1)) a = some (two₁ m (tag m 1) a) := two_at ..
theorem arg_end {m : Machine A} (h : m.Exact) (a b : A) :
    m.ap (two₁ m (tag m 1) a) b = some (Table.argAt m a b) := by
  rw [two_end h]
  exact tag_at ..

def recCore : Shape → A
  | .plain => m.thenRun (three m (tag m 2)) (fill m (m.k₁ m.zero))
  | .indexed _ => three m (tag m 2)

def recField (s : Shape) := dropIO m s (recCore m s)

theorem rec_at (k : Nat) (a : A) :
    m.ap (recCore m (.indexed k)) a = some (three₁ m (tag m 2) a) := three_at ..
theorem rec_index (a j : A) :
    m.ap (three₁ m (tag m 2) a) j = some (three₂ m (tag m 2) a j) := three_next ..
theorem rec_plain {m : Machine A} (h : m.Exact) (a : A) :
    m.ap (recCore m .plain) a = some (three₂ m (tag m 2) a (m.k₁ m.zero)) := by
  rw [recCore,h.seq,three_at,Option.bind_some,fill_at h]
  exact rec_index ..

theorem rec_end {m : Machine A} (h : m.Exact) (a j b : A) :
    m.ap (three₂ m (tag m 2) a j) b = some (Table.recAt m a j b) := by
  rw [three_end h]
  exact tag_at ..

end IIR.Realize

end

section
/-! 载体的键只用指标域和签名，构造子保留收到的整个值。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

theorem fam_end {m : Machine A} (h : m.Exact) (p z : A) :
    m.ap (two₁ m (tag m 7) p) z = some (Table.family m p z) := by
  rw [two_end h]
  exact tag_at ..

def introCore : Shape → A
  | .plain => m.k₁ m.identity
  | .indexed _ => m.k₁ (m.k₁ m.identity)

def intro (s : Shape) := dropIO m s (introCore m s)

theorem intro_signature (k : Nat) (t : A) :
    m.ap (introCore m (.indexed k)) t = some (m.k₁ m.identity) := m.kxy ..
theorem intro_index (z : A) : m.ap (m.k₁ m.identity) z = some m.identity := m.kxy ..
theorem intro_plain (t : A) :
    m.ap (introCore m .plain) t = some m.identity := m.kxy ..
theorem intro_end (v : A) : m.ap m.identity v = some v := m.identical _

end IIR.Realize

end

section
/-! 数值程序的延迟自调。组成闭包时不执行程序体。
自调律两侧都是部分应用，不能从该等式推出任何输入有返回值。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def after (x y : A) := m.s₂ (m.thenRun (m.thenRun y m.k) m.s) x

theorem after_at {m : Machine A} {x y r a b : A}
    (u : m.ap x r = some a) (v : m.ap y r = some b) :
    m.ap (after m x y) r = some (m.thenRun a b) := by
  have i := m.sxyz (m.kxy m.k r) v (m.kx b)
  have j := m.sxyz (m.kxy m.s r) i (m.sx _)
  exact m.sxyz j u (m.sxy ..)

def makePair := after m (m.k₁ m.identity) m.join
def diagonal := after m (makePair m) m.identity
def prepare := m.push (m.thenRun m.left (diagonal m)) m.right
def driver (g : A) := m.thenRun (prepare m) g
def loop (g : A) := m.curry (driver m g) (driver m g)
def makeLoop := m.thenRun (after m (m.k₁ (prepare m)) m.identity) (diagonal m)

theorem makePair_at (f : A) :
    m.ap (makePair m) f = some (m.abstractPair f) :=
  after_at (m.kxy ..) (m.mkx _)

theorem diagonal_at (f : A) :
    m.ap (diagonal m) f = some (m.curry f f) :=
  after_at (makePair_at ..) (m.identical _)

theorem prepare_at (f x : A) :
    m.ap (prepare m) (m.pair f x) = some (m.pair (m.curry f f) x) := by
  have a := m.sxyz (m.kxy (diagonal m) _) (m.fst f x) (diagonal_at ..)
  have b := m.sxyz (m.kxy m.join _) a (m.mkx _)
  exact m.sxyz b (m.snd ..) (m.mkxy ..)

theorem makeLoop_at (g : A) : m.ap (makeLoop m) g = some (loop m g) := by
  have a := after_at (m.kxy (prepare m) g) (m.identical _)
  exact m.sxyz (m.kxy ..) a (diagonal_at ..)

theorem loop_at {m : Machine A} (h : m.Exact) (g x : A) :
    m.ap (loop m g) x = m.ap g (m.pair (loop m g) x) := by
  rw [loop,h.curried,driver,h.seq,prepare_at]
  rfl

def tie (body : A) := m.thenRun (m.close body) (makeLoop m)
def tied (body r : A) := loop m (m.curry body r)

theorem tie_at (body r : A) : m.ap (tie m body) r = some (tied m body r) :=
  m.sxyz (m.kxy ..) (m.closure ..) (makeLoop_at ..)

theorem tied_at {m : Machine A} (h : m.Exact) (body r x : A) :
    m.ap (tied m body r) x = m.ap body (m.pair r (m.pair (tied m body r) x)) := by
  rw [tied,loop_at h,h.curried]

end IIR.Realize

end

section
/-! 三种签名分支只执行选中的那一支。载荷可另有参数，
用 q 在当前环境中读取标签。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def choose (q u v : A) := m.s₂ (m.thenRun q (m.test₂ u v)) m.identity
def dispatch (q u v w : A) := choose m q u (choose m (m.thenRun q m.pred) v w)

variable {m} (h : m.Exact) {q r : A}
include h

theorem choose_zero (e : m.ap q r = some m.zero) (u v : A) :
    m.ap (choose m q u v) r = m.ap u r := by
  rw [choose,h.apply,h.seq,e,Option.bind_some,m.zcase,m.identical]
  rfl

theorem choose_succ (n : A) (e : m.ap q r = some (m.succ n)) (u v : A) :
    m.ap (choose m q u v) r = m.ap v r := by
  rw [choose,h.apply,h.seq,e,Option.bind_some,m.scase,m.identical]
  rfl

theorem dispatch_stop (e : m.ap q r = some (Table.label m 0)) (u v w : A) :
    m.ap (dispatch m q u v w) r = m.ap u r := choose_zero h e .. 

theorem dispatch_arg (e : m.ap q r = some (Table.label m 1)) (u v w : A) :
    m.ap (dispatch m q u v w) r = m.ap v r := by
  rw [dispatch,choose_succ h m.zero e]
  apply choose_zero h
  rw [h.seq,e,Option.bind_some]
  exact m.dec _

theorem dispatch_rec (e : m.ap q r = some (Table.label m 2)) (u v w : A) :
    m.ap (dispatch m q u v w) r = m.ap w r := by
  rw [dispatch,choose_succ h (m.succ m.zero) e]
  apply choose_succ h m.zero
  rw [h.seq,e,Option.bind_some]
  exact m.dec _

end IIR.Realize

end

section
/-! 折叠程序从环境读出三个代数及原样的自调地址。
延迟的 h 先运行签名续项，再运行同一折叠。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def delay (f b : A) := m.thenRun b f
theorem delay_at {m : Machine A} (h : m.Exact) (f b x : A) :
    m.ap (delay m f b) x = (m.ap b x).bind (m.ap f) := h.seq ..

def give (t : Option A) (x : A) := t.bind fun g => m.ap g x
theorem call_value (t : Option A) (x : A) :
    m.call t (some x) = give m t x := rfl
theorem call_first (t x : A) :
    m.call (some t) (some x) = m.ap t x := rfl

theorem give_some (g x : A) : give m (some g) x = m.ap g x := rfl

theorem after_run {m : Machine A} (h : m.Exact) (a b r : A) :
    m.ap (after m a b) r =
      (m.ap b r).bind (fun y => (m.ap a r).map (fun x => delay m y x)) := by
  rw [after,h.apply,h.seq,h.seq]
  cases m.ap b r with
  | none => rfl
  | some y =>
    simp only [Option.bind_some,m.kx,m.sx]
    cases m.ap a r with
    | none => rfl
    | some x => exact m.sxy ..

namespace Arms
def algebra (i s d : A) := m.pair i (m.pair s d)
def env (i s d f t : A) := m.pair (algebra m i s d) (m.pair f t)
def kind := m.thenRun (m.thenRun m.right m.right) m.left
def payload := m.thenRun (m.thenRun m.right m.right) m.right
def first := m.thenRun (payload m) m.left
def last := m.thenRun (payload m) m.right
def idx := m.thenRun (last m) m.left
def tail := m.thenRun (last m) m.right
def functor := m.thenRun m.right m.left
def stopAlg := m.thenRun m.left m.left
def argAlg := m.thenRun (m.thenRun m.left m.right) m.left
def recAlg := m.thenRun (m.thenRun m.left m.right) m.right

def onStop : Shape → A
  | .plain => m.s₂ (stopAlg m) (last m)
  | .indexed _ => m.s₂ (m.s₂ (stopAlg m) (first m)) (last m)
def onArg := m.s₂ (m.s₂ (m.s₂ (argAlg m) (first m)) (last m))
  (after m (last m) (functor m))
def onRec : Shape → A
  | .plain => m.s₂ (m.s₂ (m.s₂ (recAlg m) (first m)) (tail m))
      (after m (tail m) (functor m))
  | .indexed _ => m.s₂ (m.s₂ (m.s₂ (m.s₂ (recAlg m) (first m)) (idx m)) (tail m))
      (after m (tail m) (functor m))
def body (p : Shape) := dispatch m (kind m) (onStop m p) (onArg m) (onRec m p)

variable (i s d f : A)
theorem kind_at (n : Nat) (x : A) :
    m.ap (kind m) (env m i s d f (Table.mark m n x)) = some (Table.label m n) :=
  m.sxyz (m.kxy ..) (m.sxyz (m.kxy ..) (m.snd ..) (m.snd ..)) (m.fst ..)

variable {m} (h : m.Exact)
include h
theorem plain_stop (z o : A) :
    m.ap (body m .plain) (env m i s d f (Table.stopAt m z o)) = m.ap i o := by
  rw [body,Table.stopAt,dispatch_stop h (kind_at m i s d f 0 (m.pair z o))]
  simp only [onStop,stopAlg,last,payload,h.apply,h.seq,env,algebra,Table.mark,
    m.fst,m.snd,Option.bind_some,call_first]

theorem indexed_stop (k : Nat) (z o : A) :
    m.ap (body m (.indexed k)) (env m i s d f (Table.stopAt m z o)) =
      give m (m.ap i z) o := by
  rw [body,Table.stopAt,dispatch_stop h (kind_at m i s d f 0 (m.pair z o))]
  simp only [onStop,stopAlg,first,last,payload,h.apply,h.seq,env,algebra,Table.mark,
    m.fst,m.snd,Option.bind_some,call_value,give_some]

theorem on_arg (p : Shape) (a b : A) :
    m.ap (body m p) (env m i s d f (Table.argAt m a b)) =
      give m (give m (m.ap s a) b) (delay m f b) := by
  rw [body,Table.argAt,dispatch_arg h (kind_at m i s d f 1 (m.pair a b))]
  simp only [onArg,argAlg,first,last,payload,functor,h.apply,h.seq,env,algebra,
    Table.mark,m.fst,m.snd,Option.bind_some,call_value,give_some,after_run h,Option.map_some]

theorem plain_rec (a j b : A) :
    m.ap (body m .plain) (env m i s d f (Table.recAt m a j b)) =
      give m (give m (m.ap d a) b) (delay m f b) := by
  rw [body,Table.recAt,dispatch_rec h (kind_at m i s d f 2 (m.pair a (m.pair j b)))]
  simp only [onRec,recAlg,first,tail,last,payload,functor,h.apply,h.seq,env,algebra,
    Table.mark,m.fst,m.snd,Option.bind_some,call_value,give_some,after_run h,Option.map_some]

theorem indexed_rec (k : Nat) (a j b : A) :
    m.ap (body m (.indexed k)) (env m i s d f (Table.recAt m a j b)) =
      give m (give m (give m (m.ap d a) j) b) (delay m f b) := by
  rw [body,Table.recAt,dispatch_rec h (kind_at m i s d f 2 (m.pair a (m.pair j b)))]
  simp only [onRec,recAlg,first,idx,tail,last,payload,functor,h.apply,h.seq,env,algebra,
    Table.mark,m.fst,m.snd,Option.bind_some,call_value,give_some,after_run h,Option.map_some]

end Arms

end IIR.Realize

end
