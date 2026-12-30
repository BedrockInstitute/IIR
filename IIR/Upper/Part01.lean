import IIR.Finite.Part02

set_option autoImplicit false

section
/-! 标签 0–13 分别编码 K、S、配对、两投影、后继、前驱、零测试及它们的部分应用。
唯一递归条款要求三个实际前提，严格地算出两支，再把第一支用到第二支上。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open SetLogic.Test SetLogic.Action SetLogic.Action.Rules
variable {N : Type} {a : Ops N} {n : Nat} {f : Frame M w}

namespace Codes

def kx : Test.Rule :=
  ⟨1, out (constant 0) (.var 0) (name 1 (.var 0) .zero), []⟩
def kxy : Test.Rule :=
  ⟨2, out (name 1 (.var 0) .zero) (.var 1) (.var 0), []⟩
def sx : Test.Rule :=
  ⟨1, out (constant 2) (.var 0) (name 3 (.var 0) .zero), []⟩
def sxy : Test.Rule :=
  ⟨2, out (name 3 (.var 0) .zero) (.var 1) (name 4 (.var 0) (.var 1)), []⟩
def sxyz : Test.Rule :=
  ⟨6, out (name 4 (.var 0) (.var 1)) (.var 2) (.var 5),
    [out (.var 0) (.var 2) (.var 3), out (.var 1) (.var 2) (.var 4),
     out (.var 3) (.var 4) (.var 5)]⟩
def mkx : Test.Rule :=
  ⟨1, out (constant 5) (.var 0) (name 6 (.var 0) .zero), []⟩
def mkxy : Test.Rule :=
  ⟨2, out (name 6 (.var 0) .zero) (.var 1) (.join (.var 0) (.var 1)), []⟩
def fst : Test.Rule :=
  ⟨2, out (constant 7) (.join (.var 0) (.var 1)) (.var 0), []⟩
def snd : Test.Rule :=
  ⟨2, out (constant 8) (.join (.var 0) (.var 1)) (.var 1), []⟩
def inc : Test.Rule :=
  ⟨1, out (constant 9) (.var 0) (.succ (.var 0)), []⟩
def dec : Test.Rule :=
  ⟨1, out (constant 10) (.succ (.var 0)) (.var 0), []⟩
def tx : Test.Rule :=
  ⟨1, out (constant 11) (.var 0) (name 12 (.var 0) .zero), []⟩
def txy : Test.Rule :=
  ⟨2, out (name 12 (.var 0) .zero) (.var 1) (name 13 (.var 0) (.var 1)), []⟩
def zcase : Test.Rule :=
  ⟨2, out (name 13 (.var 0) (.var 1)) .zero (.var 0), []⟩
def scase : Test.Rule :=
  ⟨3, out (name 13 (.var 0) (.var 1)) (.succ (.var 2)) (.var 1), []⟩

def rules : Test.Program :=
  [kx, kxy, sx, sxy, sxyz, mkx, mkxy, fst, snd, inc, dec, tx, txy, zcase, scase]

end Codes

def Branch (b : Ops N) (Q : N → Prop) (i : Nat) (p q x y : N) : Prop :=
  match i with
  | 0 => y = tag b 1 x b.zero
  | 1 => y = p
  | 2 => y = tag b 3 x b.zero
  | 3 => y = tag b 4 p x
  | 4 => ∃ u v, Q (cell b p x u) ∧ Q (cell b q x v) ∧ Q (cell b u v y)
  | 5 => y = tag b 6 x b.zero
  | 6 => y = b.join p x
  | 7 => ∃ z, x = b.join y z
  | 8 => ∃ z, x = b.join z y
  | 9 => y = b.succ x
  | 10 => x = b.succ y
  | 11 => y = tag b 12 x b.zero
  | 12 => y = tag b 13 p x
  | 13 => (x = b.zero ∧ y = p) ∨ (∃ j, x = b.succ j ∧ y = q)
  | _ => False

open Codes

set_option maxHeartbeats 600000 in
theorem readRule {Q : N → Prop} {c : N} (t : Acts a rules Q c) :
    ∃ i p q x y, c = cell a (tag a i p q) x y ∧ Branch a Q i p q x y := by
  obtain ⟨d,m,v,rfl,h⟩ := t
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Fin 1 → N at v
    exact ⟨0,a.zero,a.zero,v 0,_,rfl,rfl⟩
  · change Fin 2 → N at v
    exact ⟨1,v 0,a.zero,v 1,_,rfl,rfl⟩
  · change Fin 1 → N at v
    exact ⟨2,a.zero,a.zero,v 0,_,rfl,rfl⟩
  · change Fin 2 → N at v
    exact ⟨3,v 0,a.zero,v 1,_,rfl,rfl⟩
  · change Fin 6 → N at v
    exact ⟨4,v 0,v 1,v 2,v 5,rfl,v 3,v 4,
      h _ (.head _),h _ (.tail _ (.head _)),h _ (.tail _ (.tail _ (.head _)))⟩
  · change Fin 1 → N at v
    exact ⟨5,a.zero,a.zero,v 0,_,rfl,rfl⟩
  · change Fin 2 → N at v
    exact ⟨6,v 0,a.zero,v 1,_,rfl,rfl⟩
  · change Fin 2 → N at v
    exact ⟨7,a.zero,a.zero,a.join (v 0) (v 1),v 0,rfl,v 1,rfl⟩
  · change Fin 2 → N at v
    exact ⟨8,a.zero,a.zero,a.join (v 0) (v 1),v 1,rfl,v 0,rfl⟩
  · change Fin 1 → N at v
    exact ⟨9,a.zero,a.zero,v 0,_,rfl,rfl⟩
  · change Fin 1 → N at v
    exact ⟨10,a.zero,a.zero,a.succ (v 0),v 0,rfl,rfl⟩
  · change Fin 1 → N at v
    exact ⟨11,a.zero,a.zero,v 0,_,rfl,rfl⟩
  · change Fin 2 → N at v
    exact ⟨12,v 0,a.zero,v 1,_,rfl,rfl⟩
  · change Fin 2 → N at v
    exact ⟨13,v 0,v 1,a.zero,v 0,rfl,.inl ⟨rfl,rfl⟩⟩
  · change Fin 3 → N at v
    exact ⟨13,v 0,v 1,a.succ (v 2),v 1,rfl,.inr ⟨v 2,rfl,rfl⟩⟩

variable {Q : Digits M w → Prop} {k p q x y : Digits M w}

theorem exposed (h : Acts f.ops rules Q (cell f.ops k x y)) :
    ∃ i p q, k = tag f.ops i p q ∧ Branch f.ops Q i p q x y := by
  obtain ⟨i,p,q,u,v,e,r⟩ := readRule h
  obtain ⟨b,rfl,rfl⟩ := cell_inj f.pair_law e
  exact ⟨i,p,q,b,r⟩

theorem readTag (h : Acts f.ops rules Q (cell f.ops (tag f.ops n p q) x y)) :
    Branch f.ops Q n p q x y := by
  obtain ⟨i,u,v,b,r⟩ := exposed h
  obtain ⟨d,rfl,rfl⟩ := cell_inj f.pair_law b
  obtain ⟨G,g⟩ := f.ops_graph
  obtain rfl := digit_inj (f := f) (G := G) ⟨rfl,rfl,g⟩ d
  exact r

end
end IIR.Numeric

end

section
/-! 对模型内的行号 i 作有界谓词归纳。只降低左侧的一次计算，右侧仍可来自任意行。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open SetLogic.Action Codes
variable {f : Frame M w} {R : D}

theorem Branch.one {Q V : Digits M w → Prop} {p q x y z : Digits M w} {n : Nat}
    (h : ∀ a b u v, Q (cell f.ops a b u) → V (cell f.ops a b v) → u = v)
    (m : Branch f.ops Q n p q x y) (t : Branch f.ops V n p q x z) : y = z := by
  match n with
  | 0 => exact Eq.trans m (Eq.symm t)
  | 1 => exact Eq.trans m (Eq.symm t)
  | 2 => exact Eq.trans m (Eq.symm t)
  | 3 => exact Eq.trans m (Eq.symm t)
  | 4 =>
    obtain ⟨u,v,a,b,c⟩ := m
    obtain ⟨u',v',a',b',c'⟩ := t
    obtain rfl := h _ _ _ _ a a'
    obtain rfl := h _ _ _ _ b b'
    exact h _ _ _ _ c c'
  | 5 => exact Eq.trans m (Eq.symm t)
  | 6 => exact Eq.trans m (Eq.symm t)
  | 7 =>
    obtain ⟨_,e⟩ := m
    obtain ⟨_,d⟩ := t
    exact (f.pair_law.inject (e.symm.trans d)).1
  | 8 =>
    obtain ⟨_,e⟩ := m
    obtain ⟨_,d⟩ := t
    exact (f.pair_law.inject (e.symm.trans d)).2
  | 9 => exact Eq.trans m (Eq.symm t)
  | 10 => exact f.succ_inj (Eq.trans (Eq.symm m) t)
  | 11 => exact Eq.trans m (Eq.symm t)
  | 12 => exact Eq.trans m (Eq.symm t)
  | 13 =>
    rcases m with ⟨e,a⟩|⟨j,e,a⟩ <;> rcases t with ⟨d,b⟩|⟨k,d,b⟩
    · exact a.trans b.symm
    · exact (f.succ_ne_zero _ (d.symm.trans e)).elim
    · exact (f.succ_ne_zero _ (e.symm.trans d)).elim
    · exact a.trans b.symm
  | _+14 => exact False.elim m

theorem namedCell (f : Frame M w) {a x y : X → Digits M w}
    (ha : Named s a) (hx : Named s x) (hy : Named s y) :
    Named s (fun z => cell f.ops (a z) (x z) (y z)) :=
  namedJoin f (z := fun t => f.ops.join (x t) (y t)) ha (namedJoin f hx hy)

theorem Full.single (h : Full f (Acts f.ops rules) R) :
    ∀ i a x y z, Mark f R i (cell f.ops a x y) → Done f R (cell f.ops a x z) → y = z := by
  let P i := ∀ a x y z, Mark f R i (cell f.ops a x y) → Done f R (cell f.ops a x z) → y = z
  have d : Express M .bounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.ball
    apply Express.ball
    apply Express.ball
    apply Express.ball
    apply Express.imp
    · apply visibleMark
      · exact Scope.const _ _
      · apply Named.of_var f.ext
        exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _
          (Scope.extend_prev _ (Scope.only _))))
      · apply namedCell
        · apply Named.of_var f.ext
          exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _
            (Scope.extend_last _ _)))
        · apply Named.of_var f.ext
          exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _))
        · apply Named.of_var f.ext
          exact Scope.extend_prev _ (Scope.extend_last _ _)
    apply Express.imp
    · apply visibleDone
      apply namedCell
      · apply Named.of_var f.ext
        exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _
          (Scope.extend_last _ _)))
      · apply Named.of_var f.ext
        exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _))
      · exact Named.of_var f.ext (Scope.extend_last _ _)
    · apply Named.equal
      · apply Named.of_var f.ext
        exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Named.of_var f.ext (Scope.extend_last _ _)
  apply d.on_digits f.kp
  intro i ih a x y z l r
  obtain ⟨n,p,q,rfl,v⟩ := exposed ((h i _).mp l)
  exact Branch.one (fun a x y z ⟨j,m,k⟩ => ih j m a x y z k) v (readTag ((h.act _).mp r))

end
end IIR.Numeric

end

section
/-! 在实际数域上读取组合子作用。未取到输出时返回 none。
S 的逆向方程从同一张全表逐项拆出三次子计算。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open SetLogic.Test SetLogic.Action Codes Classical
variable (f : Frame M w)

def Runs (a x y : Digits M w) : Prop := Done f (book f rules) (cell f.ops a x y)

def answer (a x : Digits M w) : Option (Digits M w) :=
  if h : ∃ y, Runs f a x y then some h.choose else none

theorem answer_iff (a x y) : answer f a x = some y ↔ Runs f a x y := by
  unfold answer
  split
  next u =>
    constructor
    · intro h
      exact Option.some.inj h ▸ u.choose_spec
    · intro h
      obtain ⟨i,t⟩ := u.choose_spec
      exact congrArg some ((bookFull f rules).single i a x _ y t h)
  next u => exact ⟨(fun h => by cases h),fun h => (u ⟨y,h⟩).elim⟩

theorem visibleRuns {a b c : X → Digits M w}
    (ha : Named s a) (hb : Named s b) (hc : Named s c) :
    Express M .bounded s (fun t => Runs f (a t) (b t) (c t)) :=
  visibleDone f (book f rules) (z := fun t => cell f.ops (a t) (b t) (c t))
    (namedCell f ha hb hc)

def machine : Machine (Digits M w) where
  ap := answer f
  k := basic f.ops 0
  k₁ a := tag f.ops 1 a f.zero
  s := basic f.ops 2
  s₁ a := tag f.ops 3 a f.zero
  s₂ := tag f.ops 4
  zero := f.zero
  succ := f.succ
  pair := f.ops.join
  join := basic f.ops 5
  join₁ a := tag f.ops 6 a f.zero
  left := basic f.ops 7
  right := basic f.ops 8
  next := basic f.ops 9
  pred := basic f.ops 10
  test := basic f.ops 11
  test₁ a := tag f.ops 12 a f.zero
  test₂ := tag f.ops 13
  kx a :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.kx (by simp [rules])
      (fun _ => a) (by intro _ m; cases m))
  kxy a b :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.kxy (by simp [rules])
      (PR.args a b) (by intro _ m; cases m))
  sx a :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.sx (by simp [rules])
      (fun _ => a) (by intro _ m; cases m))
  sxy a b :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.sxy (by simp [rules])
      (PR.args a b) (by intro _ m; cases m))
  sxyz {a b x u v z} l r c := by
    apply (answer_iff f _ _ _).mpr
    apply (bookFull f rules).fire Codes.sxyz (by simp [rules])
      (cons a (cons b (cons x (cons u (PR.args v z)))))
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact (answer_iff f _ _ _).mp l
    rcases List.mem_cons.mp m with rfl|m
    · exact (answer_iff f _ _ _).mp r
    rw [List.mem_singleton.mp m]
    exact (answer_iff f _ _ _).mp c
  mkx a :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.mkx (by simp [rules])
      (fun _ => a) (by intro _ m; cases m))
  mkxy a b :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.mkxy (by simp [rules])
      (PR.args a b) (by intro _ m; cases m))
  fst a b :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.fst (by simp [rules])
      (PR.args a b) (by intro _ m; cases m))
  snd a b :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.snd (by simp [rules])
      (PR.args a b) (by intro _ m; cases m))
  inc a :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.inc (by simp [rules])
      (fun _ => a) (by intro _ m; cases m))
  dec a :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.dec (by simp [rules])
      (fun _ => a) (by intro _ m; cases m))
  tx a :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.tx (by simp [rules])
      (fun _ => a) (by intro _ m; cases m))
  txy a b :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.txy (by simp [rules])
      (PR.args a b) (by intro _ m; cases m))
  zcase a b :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.zcase (by simp [rules])
      (PR.args a b) (by intro _ m; cases m))
  scase a b c :=
    (answer_iff f _ _ _).mpr ((bookFull f rules).fire Codes.scase (by simp [rules])
      (cons a (PR.args b c)) (by intro _ m; cases m))
  nonzero := f.succ_ne_zero

theorem exactMachine : (machine f).Exact := by
  intro a b x z e
  have h := (answer_iff f (tag f.ops 4 a b) x z).mp e
  obtain ⟨u,v,p,q,r⟩ := readTag (((bookFull f rules).act _).mp h)
  exact ⟨u,v,(answer_iff f _ _ _).mpr p,(answer_iff f _ _ _).mpr q,
    (answer_iff f _ _ _).mpr r⟩

theorem visibleAp {a b c : X → Digits M w}
    (ha : Named s a) (hb : Named s b) (hc : Named s c) :
    Express M .bounded s (fun t => (machine f).ap (a t) (b t) = some (c t)) :=
  (visibleRuns f ha hb hc).transport (fun _ => (answer_iff f _ _ _).symm)

end
end IIR.Numeric

end

section
/-! 在共享同一 ω 的两个域之间搬移数字和任意原始递归程序。
绝对性在 Good 的有界公式上使用，内域中的整组验算图直接充当母域中的见证。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open Arith
variable {d : D} {n : Nat}

theorem matrix_same {A : F n} (q : Matrix A) (t : Transitive M d)
    (v : Fin n → {x // M.mem x d}) :
    Sat (onDomain M d) v A ↔ Sat M (Subtype.val ∘ v) A :=
  (sat_domain M d v A).trans (q.absolute t (fun i => (v i).property))

abbrev Inner (M : Model D) {d w : D} (h : M.mem w d) :=
  Digits (onDomain M d) ⟨w,h⟩

def down (t : Transitive M d) (h : M.mem w d) (i : Digits M w) : Inner M h :=
  ⟨⟨i.val,t h i.property⟩,i.property⟩

def forget {h : M.mem w d} (i : Inner M h) : Digits M w := ⟨i.val.val,i.property⟩

variable {h : M.mem w d}
theorem down_inj (t : Transitive M d) : Function.Injective (down t h) :=
  fun {_ _} e => congrArg forget e

variable (f : Frame M w) (u : Frame (onDomain M d) ⟨w,h⟩) (t : Transitive M d)

theorem sameAt (g : {x // M.mem x d}) (v : Fin n → Digits M w) (y : Digits M w) :
    u.At g (down t h ∘ v) (down t h y) ↔ f.At g.val v y := by
  let ρ := cons g (cons (down t h y).val (fun i => (down t h (v i)).val))
  have q := matrix_same (A := At 0 up₂ v₁) mAt t ρ
  rw [satAt u,satAt f] at q
  exact q

theorem sameRun (q : PR n) (v : Fin n → Digits M w) :
    u.arithmetic.run q (down t h ∘ v) = down t h (f.arithmetic.run q v) := by
  obtain ⟨ρ,m,p⟩ := good_realized u.correct q
  have a := good_root u.correct m p
  have b := good_root f.correct (congrArg Subtype.val m) ((matrix_same (matrix_good q) t ρ).mp p)
  exact (a _ _).mp ((sameAt f u t _ _ _).mpr ((b v _).mpr rfl))

theorem args_down (i j : Digits M w) :
    down t h ∘ args i j = args (down t h i) (down t h j) := by
  funext a
  have e : a = 0 ∨ a = 1 := by omega
  rcases e with rfl|rfl <;> rfl

theorem sameJoin (i j : Digits M w) :
    u.ops.join (down t h i) (down t h j) = down t h (f.ops.join i j) := by
  have e := sameRun f u t Algebra.join (args i j)
  rw [args_down] at e
  exact e

theorem sameTerm (v : Fin n → Digits M w) (r : Test.Tm n) :
    r.eval u.ops (down t h ∘ v) = down t h (r.eval f.ops v) := by
  have e := sameRun f u t (Algebra.code r) v
  rw [Algebra.code_ok _ Frame.smaller,Algebra.code_ok _ Frame.smaller] at e
  exact e

end
end IIR.Numeric

end

section
/-! 内域验算表提升到外域后满足同一全表方程。
逐行比较发生在外域中，允许每次进入新的内域，各自取得不同的图。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open SetLogic.Action
variable {d : D} {h : M.mem w d}
variable (f : Frame M w) (u : Frame (onDomain M d) ⟨w,h⟩) (t : Transitive M d)

theorem sameMark (R : {x // M.mem x d}) (i z : Digits M w) :
    Mark u R (down t h i) (down t h z) ↔ Mark f R.val i z := by
  unfold Mark
  rw [sameJoin f u t]
  rfl

theorem sameEarlierIn (R : {x // M.mem x d}) (i z : Digits M w) :
    Earlier u R (down t h i) (down t h z) ↔ Earlier f R.val i z := by
  constructor
  · rintro ⟨j,l,b⟩
    exact ⟨forget j,l,(sameMark f u t R (forget j) z).mp b⟩
  · rintro ⟨j,l,b⟩
    exact ⟨down t h j,l,(sameMark f u t R j z).mpr b⟩

theorem sameActs (R : {x // M.mem x d}) (P : Test.Program) (i z : Digits M w) :
    Acts u.ops P (Earlier u R (down t h i)) (down t h z) ↔
      Acts f.ops P (Earlier f R.val i) z := by
  constructor
  · rintro ⟨c,m,v,e,a⟩
    let q := forget ∘ v
    have r (p : Test.Tm c.arity) : p.eval u.ops v = down t h (p.eval f.ops q) :=
      sameTerm f u t q p
    refine ⟨c,m,q,down_inj t ((r _).symm.trans e),?_⟩
    intro p b
    exact (sameEarlierIn f u t _ _ _).mp ((r p) ▸ a p b)
  · rintro ⟨c,m,v,rfl,a⟩
    refine ⟨c,m,down t h ∘ v,sameTerm f u t v c.out,?_⟩
    intro p b
    rw [sameTerm f u t]
    exact (sameEarlierIn f u t _ _ _).mpr (a p b)

include t in
theorem fullOutside {P : Test.Program} {R : {x // M.mem x d}}
    (b : Full u (Acts u.ops P) R) : Full f (Acts f.ops P) R.val := by
  intro i z
  exact (sameMark f u t R i z).symm.trans
    ((b _ _).trans (sameActs f u t R P i z))

theorem sameDone (P : Test.Program) (z : Digits M w) :
    Done u (book u P) (down t h z) ↔ Done f (book f P) z := by
  refine Iff.trans ?_ ((fullOutside f u t (bookFull u P)).outcome (bookFull f P) z)
  constructor
  · rintro ⟨i,m⟩
    exact ⟨forget i,(sameMark f u t _ (forget i) z).mp m⟩
  · rintro ⟨i,m⟩
    exact ⟨down t h i,(sameMark f u t _ i z).mpr m⟩

theorem sameAp (i j v : Digits M w) :
    (machine u).ap (down t h i) (down t h j) = some (down t h v) ↔
      (machine f).ap i j = some v := by
  refine (answer_iff u _ _ _).trans (Iff.trans ?_ (answer_iff f i j v).symm)
  unfold Runs cell
  rw [sameJoin f u t,sameJoin f u t]
  exact sameDone f u t _ _

end
end IIR.Numeric

end

section
/-! 任意传递的 KP 内域都含应用图。Seven.table 的实例用母模型对相对化纯式的归纳，
由七项和传递性、内部无穷见证得到内域 KP。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open Arith
variable {d v : D} (f : Frame M w)

include f

theorem digitsIncluded (u : Frame M v) : ∀ i : Digits M w, M.mem i.val v := by
  let P (i : Digits M w) := M.mem i.val v
  have p : Express M .bounded (Scope.one Subtype.val) P :=
    Express.mem (Scope.only _) (Scope.const _ v)
  apply f.induction p
  · unfold P
    rw [equalZero f.ext f.emp u.emp]
    exact u.zero.property
  · intro i m
    unfold P
    rw [equalNext f.ext (f.follows i) (u.follows ⟨i.val,m⟩)]
    exact (u.succ ⟨i.val,m⟩).property

theorem digitsUnique (u : Frame M v) : w = v :=
  f.ext w v fun x =>
    ⟨fun h => digitsIncluded f u ⟨x,h⟩,fun h => digitsIncluded u f ⟨x,h⟩⟩

theorem holdsDigits (t : Transitive M d) (k : KPRules (onDomain M d)) :
    ∃ h : M.mem w d, Frame (onDomain M d) ⟨w,h⟩ := by
  have e := ext_domain f.ext t
  obtain ⟨⟨v,m⟩,p⟩ := Origin.has_natural k e
  let ρ := cons (⟨v,m⟩ : {x // M.mem x d}) Fin.elim0
  have eq : v = w := digitsUnique ⟨f.kp,f.ext,(satNatSet f.ext _ _).mp
    ((matrix_same (A := NatSet 0) mNatSet t ρ).mp ((satNatSet e _ _).mpr p))⟩ f
  subst v
  exact ⟨m,k,e,p⟩

end
end IIR.Numeric

end

section
/-! 数字谓词的有界表达对换参数和添变量保持。算子可读取正负两侧，不要求单调。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

def E {D X : Type} {M : Model D} {w : D} (s : Scope D X)
    (R : X → Digits M w → Prop) :=
  ∀ {Y : Type} {t : Scope D Y} {π : Y → X}, s.map t π →
    ∀ i : Y → Digits M w, Named t i → Express M .bounded t (fun y => R (π y) (i y))

def Bounded {D : Type} (M : Model D) (w : D) (F : Operator (Digits M w)) :=
  ∀ {X : Type} {s : Scope D X} {R : X → Digits M w → Prop} {i : X → Digits M w},
    E s R → Named s i → Express M .bounded s (fun x => F (R x) (i x))

def Condition {D : Type} (M : Model D) (w : D)
    (P : (Digits M w → Prop) → (Digits M w → Prop) → Prop) :=
  ∀ {X : Type} {s : Scope D X} {R S : X → Digits M w → Prop},
    E s R → E s S → Express M .bounded s (fun x => P (R x) (S x))

variable {R S : X → Digits M w → Prop} {F : Operator (Digits M w)} {π : Y → X}

theorem E.use (h : E s R) {i : X → Digits M w} (g : Named s i) :
    Express M .bounded s (fun x => R x (i x)) := h (π := id) (fun a => a) i g

theorem E.map (h : E s R) (a : s.map t π) : E t (fun y => R (π y)) :=
  fun {_ _ _} b => h (Scope.chain a b)

theorem E.under (h : E s R) (z : Y → D) : E (s.extend z) (fun x => R x.1) :=
  h.map (t := s.extend z) (π := Prod.fst) (s.pull _ _)

theorem Bounded.act (h : Bounded M w F) (a : E s R) : E s (fun x => F (R x)) :=
  fun {_ _ _} b i r => h (a.map b) (i := i) r

def Lookup (M : Model D) {w : D} (A : D) (i : Digits M w) : Prop := M.mem i.val A

theorem E.lookup {A : X → D} (r : s.available A) :
    E (M := M) (w := w) s (fun x => Lookup M (A x)) := by
  intro Y t π d i a
  apply a.use (P := fun y z => M.mem z.val (A (π y)))
  exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ (d r))

theorem E.fixed (A : D) : E (M := M) (w := w) s (fun _ => Lookup M A) :=
  E.lookup (s.const A)

end
end IIR.Epoch

end

section
/-! 在不同集合域上复用同一条数值公式。读数双射同时保持配对和部分作用。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

structure View (m : Machine A) (M : Model D) (w : D) where
  frame : Frame M w
  code : A → Digits M w
  read : Digits M w → A
  back : ∀ i, read (code i) = i
  forth : ∀ i, code (read i) = i
  pair : ∀ i j, frame.ops.join (code i) (code j) = code (m.pair i j)
  apply : ∀ i j z, (machine frame).ap (code i) (code j) = some (code z) ↔ m.ap i j = some z

def actual (f : Frame M w) : View (machine f) M w where
  frame := f
  code := id
  read := id
  back _ := rfl
  forth _ := rfl
  pair _ _ := rfl
  apply _ _ _ := Iff.rfl

def within (f : Frame M w) {d : D} (t : Transitive M d) (h : M.mem w d)
    (u : Frame (onDomain M d) ⟨w,h⟩) :
    View (machine f) (onDomain M d) ⟨w,h⟩ where
  frame := u
  code := down t h
  read := forget
  back _ := rfl
  forth _ := rfl
  pair := sameJoin f u t
  apply := sameAp f u t

variable (v : View m M w)
theorem injective : Function.Injective v.code :=
  fun {x y} e => (v.back x).symm.trans ((congrArg v.read e).trans (v.back y))

def Term (s : Scope D X) (a : X → A) := Named s (fun x => v.code (a x))

variable {v} {a b c : X → A}

theorem Term.change (a' : Term v s a) (h : s.map t π) : Term v t (fun y => a (π y)) :=
  fun {_ _ _} z => a' (Scope.chain h z)

theorem Term.const (v : View m M w) (a : A) : Term v s (fun _ => a) :=
  Named.fixed v.frame.ext _

theorem Term.pair (h : Term v s a) (g : Term v s b) :
    Term v s (fun x => m.pair (a x) (b x)) := by
  have u : Named s (fun x => v.frame.ops.join (v.code (a x)) (v.code (b x))) :=
    namedJoin v.frame (s := s) (i := fun x => v.code (a x)) (z := fun x => v.code (b x)) h g
  simp only [v.pair] at u
  exact @u

theorem Term.equal (h : Term v s a) (g : Term v s b) :
    Express M .bounded s (fun x => a x = b x) :=
  (Named.equal h g).transport fun _ => (injective v).eq_iff

theorem Term.apply (h : Term v s a) (g : Term v s b) (r : Term v s c) :
    Express M .bounded s (fun x => m.ap (a x) (b x) = some (c x)) :=
  (visibleAp v.frame h g r).transport fun _ => v.apply ..
end
end Arithmetic

end IIR

end
