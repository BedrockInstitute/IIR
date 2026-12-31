module

public import IIR.Upper.Universes

@[expose] public section

set_option autoImplicit false

/-! Decode terms using the final table of the level sequence. A valid universe
equality gives the same relation at every higher level. -/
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

/-! Describe a type by two evaluation results. The result fibre of a Π-type may
inspect both arguments. Formation is checked in the current table alone, whether at
the base or final level. -/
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

/-! The three signature constructors use a common tagging scheme with distinct tags
and retain their original fields. The internal index added in the ordinary case leaves
the external arity unchanged. -/
namespace IIR.Table
variable {A : Type} (m : Machine A)

def stopAt (z o : A) := mark m 0 (m.pair z o)
def argAt (a b : A) := mark m 1 (m.pair a b)
def recAt (a j b : A) := mark m 2 (m.pair a (m.pair j b))

end IIR.Table

/-! Different leading tags distinguish ordinary and indexed carriers. The universe
level of the index does not affect the key. -/
namespace IIR.Table
variable {A : Type} (m : Machine A)

def plainKey (s : A) := mark m 0 (m.pair (pt m) s)
def indexedKey (i s : A) := mark m 1 (m.pair i s)

end IIR.Table

/-! Apply a unary program to right-associated pairs. Each proper partial application
yields a closure. Full application preserves equality in Option without requiring
termination of the final program. -/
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

/-! Ordinary constants retain level parameters in the syntax and types but may share a
numerical program. Boolean elimination has computation laws only for the two
constructor values. Path elimination returns the fourth argument. -/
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

/-! Signature formation and the three constructors. The indexed program omits the
universe level of the index. Use dropIO only for constants that ignore I and O,
retaining the syntactic arity of each calling convention. -/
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
