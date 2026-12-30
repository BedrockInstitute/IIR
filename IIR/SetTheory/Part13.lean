import IIR.SetTheory.Part12

set_option autoImplicit false

section
/-! 用截断减法测试严格小于。对固定第二参数归纳，保留减尽或加回原值两种情况。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def switch (p q r : PR n) : PR n :=
  .comp (.prec (.var (0 : Fin 2)) (.var 3)) (cons p (args q r))
def flip (p : PR n) : PR n := switch p one .null

namespace Tools
variable (t : Tools a lt)
include t

end Tools

end Algebra
end SetLogic.PR

end

section
/-! 逐次取半与奇偶位。位解释只在标准自然数一侧使用。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

def parity : PR 1 := .prec one (flip (.var 1))
def half : PR 1 :=
  .prec .null (switch (unary parity (.var 0)) (inc (.var 1)) (.var 1))
def shift : PR 2 := .prec (.var 0) (unary half (.var 1))
def bit : PR 2 := unary parity (binary shift (.var 1) (.var 0))

end Algebra
end SetLogic.PR

end

section
/-! 把有限规则表的测试语言编译成原 PR 语法。标准侧和任意内部数域满足同一正确性定理。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {N : Type}
namespace Algebra
variable {a : Algebra N} {lt : N → N → Prop}

open Test

def inputs (a : Algebra N) (lt : N → N → Prop) :=
  Tools.operations a lt (fun v i => a.apply₂ bit v i = a.zero)

def code {n : Nat} : Tm n → PR n
  | .zero => .null
  | .var i => .var i
  | .succ x => inc (code x)
  | .join x y => binary join (code x) (code y)

theorem code_ok (a : Algebra N) (lt : N → N → Prop) (v : Fin n → N) (x : Tm n) :
    a.run (code x) v = x.eval (inputs a lt) v := by
  induction x with
  | zero => exact a.null _
  | var i => exact a.var _ _
  | succ x h => rw [code, a.run_inc, h]; rfl
  | join x y h g => rw [code, a.run_binary, h, g]; rfl

namespace Tools
variable (t : Tools a lt)
include t

end Tools

end Algebra
end SetLogic.PR

end

section
/-! 内部数值的名字可随有界量词搬动。用实际图见证替换复合项。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w : D} {s : Scope D X} {t : Scope D Y}
def Named (s : Scope D X) (u : X → Digits M w) :=
  ∀ {Y : Type} {t : Scope D Y} {π : Y → X} (_d : s.map t π) (z : Y → Digits M w),
    t.available (fun y => (z y).val) → Express M .bounded t (fun y => u (π y) = z y)

namespace Named
variable {p q : X → Digits M w}
theorem of_var (e : Extensional M) (v : s.available (fun x => (p x).val)) : Named s p := by
  intro Y t π d z h
  exact (Express.eq e (d v) h).transport fun _ => Subtype.ext_iff.symm

theorem fixed (e : Extensional M) (i : Digits M w) : Named s (fun _ => i) :=
  of_var e (s.const _)

theorem under (h : Named s p) (z : Y → D) : Named (s.extend z) (fun y => p y.1) :=
  fun {_ _ _} d => h (Scope.chain (s.pull _ _) d)

theorem use {P : X → Digits M w → Prop} (h : Named s p)
    (k : Express M c (s.extend Subtype.val) (fun y => P y.1 y.2)) :
    Express M c s (fun x => P x (p x)) := by
  have b := h (π := Prod.fst) (t := s.extend (Subtype.val : Digits M w → D)) (s.pull _ _) Prod.snd
    (s.extend_last Subtype.val)
  have v : Express M c (s.extend Subtype.val) (fun y : X × Digits M w => p y.1 = y.2) := by
    cases c
    · exact b
    · exact b.pure
  refine (Express.bex (p := fun x y => p x = y ∧ P x y) (v.and k)).transport ?_
  intro x
  simp

theorem equal (b : Named s p) (d : Named s q) :
    Express M .bounded s (fun x => p x = q x) := by
  apply d.use (P := fun x z => p x = z)
  exact b (s.pull _ _) Prod.snd (s.extend_last _)

theorem lower (b : Named s p) (d : Named s q) :
    Express M .bounded s (fun x => M.mem (p x).val (q x).val) := by
  apply d.use (P := fun x z => M.mem (p x).val z.val)
  apply Named.use (b.under (Subtype.val : Digits M w → D)) (P := fun (x : X × Digits M w) z => M.mem z.val x.2.val)
  exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_last _ _))

theorem lift {v : X → Fin n → Digits M w} {r : (Fin n → Digits M w) → Digits M w}
    (a : Frame.Numeric M w r) (b : ∀ i, Named s (fun x => v x i)) :
    Named s (fun x => r (v x)) := by
  intro Y t π d z h
  let P (y : Y) (u : Fin n → Digits M w) := (∀ i, v (π y) i = u i) ∧ r u = z y
  have g : Express M .bounded t (fun y => ∃ u, P y u) := by
    unfold P
    apply Express.someVec
    apply Express.and
    · apply Express.finite _ w
      exact fun i => b i (Scope.chain d (t.before w M n)) (fun x => x.2 i) (t.coordinate i)
    · exact a Prod.snd (fun x => z x.1) t.coordinate (t.before w M n h)
  refine g.transport ?_
  intro y
  constructor
  · rintro ⟨u,k,l⟩
    exact (congrArg r (funext k)).trans l
  · exact fun r => ⟨_,fun _ => rfl,r⟩

theorem run (f : Frame M w) (q : PR n) {v : X → Fin n → Digits M w}
    (r : ∀ i, Named s (fun x => v x i)) : Named s (fun x => f.arithmetic.run q (v x)) :=
  lift (f.calculate q).spec r
end Named
end SetLogic.PR

end

section
/-! 把有界测试程序用于实际数域。这里只对有界式调用 KP 的集合归纳。 -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

def smaller (i j : Digits M w) := M.mem i.val j.val
def ops := f.arithmetic.inputs (smaller (M := M) (w := w))

theorem name₁ (q : PR 1) {p : X → Digits M w} (u : Named s p) :
    Named s (fun x => f.arithmetic.app q (p x)) := by
  apply Named.run f q
  intro i
  have : i = 0 := by omega
  subst i
  exact @u

theorem name₂ (q : PR 2) {p r : X → Digits M w} (u : Named s p) (v : Named s r) :
    Named s (fun x => f.arithmetic.apply₂ q (p x) (r x)) := by
  apply Named.run f q
  intro i
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · exact @u
  · exact @v

theorem first_name (q : PR (n+1)) (v : Fin n → Digits M w) {p : X → Digits M w}
    (u : Named s p) : Named s (fun x => f.arithmetic.run q (cons (p x) v)) := by
  apply Named.run f q
  intro i
  cases i using Fin.cases with
  | zero => exact @u
  | succ i =>
    simp only [cons_succ]
    exact Named.fixed f.ext _

def tools : Algebra.Tools f.arithmetic smaller where
  term := Named (Scope.one Subtype.val)
  showP := Express M .bounded (Scope.one Subtype.val)
  var := Named.of_var f.ext (Scope.only _)
  const i := Named.fixed f.ext i
  unary q h := f.name₁ q h
  binary q h k := f.name₂ q h k
  test q v := f.first_name q v (Named.of_var f.ext (Scope.only _))
  equal u v := Named.equal u v
  lower u v := Named.lower u v
  both u v := u.and v
  or u v := u.or v
  iff u v := u.iff v
  neg u := u.not
  some q v := by
    apply Express.bex
    apply Express.and
    · exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _))
    · apply Named.equal _ (Named.fixed f.ext f.zero)
      apply f.first_name
      exact Named.of_var f.ext (Scope.extend_last _ _)
  induction := f.induction
  cases := f.cases
  positive := f.succ_ne_zero
  inj := f.succ_inj
  least i := f.emp _
  irref i := f.no_self _
  trans {i j k} u v := f.nat.hereditary _ k.property v u
  linear i j := (f.nat.linear _ i.property _ j.property).imp_right fun v => v.imp_left Subtype.ext
  below := f.below

theorem pair_law : Action.Law f.ops := f.tools.law _

theorem pair_left_lt (i j : Digits M w) : M.mem i.val (f.ops.join i j).val :=
  f.tools.pair_left i j
theorem pair_right_lt (i j : Digits M w) : M.mem j.val (f.ops.join i j).val :=
  f.tools.pair_right i j

theorem ops_graph : ∃ G, ∀ i j v, f.At G (args i j) v ↔ f.ops.join i j = v := by
  obtain ⟨G,g⟩ := f.correct.graphs Algebra.join
  exact ⟨G, fun i j => g (args i j)⟩

end
end Frame
end SetLogic.PR

end

section
/-! KP 可证七项表给任意固定叶表。反向逐项提出旧表应有的条件。
    条件在七项表上由 domain_rules 实现。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

/-- 只问固定叶表及传递、弱无穷能否支付八式与统一句。
    这里不预设 h 内的模式分离、收集或集合归纳。 -/
def Supplies (L : Fragment) : Prop :=
  ∀ {D : Type} (M : Model D), KPRules M → Extensional M →
    ∀ h, Interior M h L → LocalRules (onDomain M h)

theorem supplies_table : Supplies table :=
  fun _ k _ _ t => domain_rules k t

theorem Supplies.get {L : Fragment} (give : Supplies L)
    (k : KPRules M) (em : Extensional M) (t : Interior M h L) :
    Interior M h table := by
  have u := internal_KP k em t.trans (give M k em h t)
  have m := (kp_rules _).mpr u
  exact ⟨t.trans,t.2.1,fun c _ => (true_domain M h c.val).mp (m c.property)⟩

end SetLogic.Seven

end

section
/-! 码本身属于传递域即足够，所有实际子部件可在域内重新取得。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

open Recode
variable {a b c e : D}

theorem shape_parts (t : Transitive M h) (p : M.mem e h) (q : shape M.mem n e a b) :
    M.mem a h ∧ M.mem b h := by
  obtain ⟨_,_,_,y,x⟩ := q
  have r := right_part t p y
  exact ⟨left_part t r x,right_part t r x⟩

theorem glyph_down (t : Transitive M h) (p : M.mem e h) (q : glyph M.mem n e) :
    glyph (onDomain M h).mem n ⟨e,p⟩ := by
  induction n generalizing e with
  | zero => exact (empty_abs t _).mpr q
  | succ n ih =>
    obtain ⟨i,r,u⟩ := q
    exact ⟨⟨i,t p r.1⟩,(single_abs t _ _).mpr r,ih _ u⟩

theorem Encoded.down (p : Encoded M.mem A e) (em : Extensional M)
    (t : Transitive M h) (u : M.mem e h) :
    Encoded (onDomain M h).mem A ⟨e,u⟩ := by
  induction p with
  | pos i j l r st =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .pos i j (glyph_down t b l) (glyph_down t c r) ((shape_abs em t _ _ _).mpr st)
  | neg i j l r st =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .neg i j (glyph_down t b l) (glyph_down t c r) ((shape_abs em t _ _ _).mpr st)
  | both _ _ st l r =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .both (l b) (r c) ((shape_abs em t _ _ _).mpr st)
  | either _ _ st l r =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .either (l b) (r c) ((shape_abs em t _ _ _).mpr st)
  | every i l _ st r =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .every i (glyph_down t b l) (r c) ((shape_abs em t _ _ _).mpr st)
  | some i l _ st r =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .some i (glyph_down t b l) (r c) ((shape_abs em t _ _ _).mpr st)

end SetLogic.Seven

end

section
/-! 单一验算式 U 取 的具体展开，混合验算式 C 另有第二支。
    此处只定比较使用的两种码，未声称 U 与未展开的所有旧写法相同。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

def U : F 3 := (verify 2 1 0).form

inductive Version where
  | single
  | tagged

def Version.system (L : Fragment) : Version → Basis
  | .single => ⟨L,U,(verify 2 1 0).cert⟩
  | .tagged => ⟨L,C,bounded⟩

def Version.wrap (m : D → D → Prop) (q b : D) : Version → Prop
  | .single => b = q
  | .tagged => ∃ z, Graph.empty m z ∧ Graph.ordered m b z q

def Version.param (v : Version) (m : D → D → Prop) (B : F 3) (x b : D) : Prop :=
  ∃ z a e q, Graph.empty m z ∧ Graph.ordered m a x z ∧
    Encoded m B e ∧ Graph.ordered m q e a ∧ v.wrap m q b

variable {v : Version} {B : F 3} {x b : D}

theorem Version.make (v : Version) (s : LocalRules M) (a : Matrix B) (x : D) :
    ∃ b, v.param M.mem B x b := by
  obtain ⟨z,iz⟩ := s.zero
  obtain ⟨p,w⟩ := s.link x z
  obtain ⟨e,g⟩ := s.encode a
  obtain ⟨q,t⟩ := s.link e p
  cases v with
  | single => exact ⟨q,z,p,e,q,iz,w,g,t,rfl⟩
  | tagged =>
    obtain ⟨r,f⟩ := s.link z q
    exact ⟨r,z,p,e,q,iz,w,g,t,z,iz,f⟩

theorem Version.wrap_down {q : D} (s : v.wrap M.mem q b)
    (t : Transitive M h) (hb : M.mem b h) :
    ∃ hq : M.mem q h, v.wrap (onDomain M h).mem ⟨q,hq⟩ ⟨b,hb⟩ := by
  cases v with
  | single =>
    change b = q at s
    subst q
    exact ⟨hb,rfl⟩
  | tagged =>
    obtain ⟨z,iz,op⟩ := s
    exact ⟨Recode.right_part t hb op,⟨z,Recode.left_part t hb op⟩,
      (Recode.empty_abs t _).mpr iz,(ordered_domain t _ _ _).mpr op⟩

theorem Version.param_down (s : v.param M.mem B x b) (em : Extensional M)
    (t : Transitive M h) (hb : M.mem b h) :
    ∃ hx : M.mem x h, v.param (onDomain M h).mem B ⟨x,hx⟩ ⟨b,hb⟩ := by
  obtain ⟨z,a,e,q,iz,w,g,k,u⟩ := s
  obtain ⟨hq,j⟩ := v.wrap_down u t hb
  have he := Recode.left_part t hq k
  have ha := Recode.right_part t hq k
  have hz := Recode.right_part t ha w
  exact ⟨Recode.left_part t ha w,⟨z,hz⟩,⟨a,ha⟩,⟨e,he⟩,⟨q,hq⟩,
    (Recode.empty_abs t _).mpr iz,(ordered_domain t _ _ _).mpr w,g.down em t he,
    (ordered_domain t _ _ _).mpr k,j⟩

end SetLogic.Seven

end

section
/-! 由参数中的有限码局部验证每个输入。存在包只承诺该输入的一张实票。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

variable {v : Version} {B : F 3} {p b e a q : D}

theorem Version.ticket_iff (L : Fragment) (E : LeftSubst M.mem)
    (t : Graph.ordered M.mem q e a) (s : v.wrap M.mem q b) (x Y : D) :
    Sat M (three Y x b) (v.system L).delta ↔ ticket M.mem e x a Y := by
  cases v with
  | single =>
    change b = q at s
    subst b
    refine (holds_verify M (three Y x q) 2 1 0).trans ?_
    change Graph.verify M.mem q x Y ↔ ticket M.mem e x a Y
    constructor
    · intro r
      obtain ⟨_,_,f,g,u⟩ := r.elim_pair t
      exact ticket_congr E u f g
    · exact fun g => t.unpack_intro g
  | tagged =>
    obtain ⟨_,z,g⟩ := s
    exact (sat_C M (three Y x b)).trans (primary_audit E z t g)

theorem Version.param_iff (L : Fragment) (s : v.param M.mem B p b)
    (em : Extensional M) (k : KPRules M) :
    Sat M (one b) (v.system L).total ↔ ∀ x, ∃ y, Sat M (three y x p) B := by
  let g := Recode.kp_valid k
  obtain ⟨z,a,e,q,iz,u,i,t,w⟩ := s
  have r := g.local_rules (model_left ((kp_rules M).mpr k)) ⟨z,iz⟩ k.inf
  have data : Listed M.mem (one p) a := .push (.zero z) u
  change (∀ x, ∃ Y, Sat M (three Y x b) (v.system L).delta) ↔ _
  apply forall_congr'
  intro x
  constructor
  · rintro ⟨Y,f⟩
    obtain ⟨y,_,d⟩ := ((v.ticket_iff L r.subst t w x Y).mp f).reply
    exact ⟨y,(r.reply_value em i data x y).mp d⟩
  · rintro ⟨y,d⟩
    obtain ⟨Y,f⟩ := g.present ((r.reply_value em i data x y).mpr d)
    exact ⟨Y,(v.ticket_iff L r.subst t w x Y).mpr f⟩

end SetLogic.Seven

end
