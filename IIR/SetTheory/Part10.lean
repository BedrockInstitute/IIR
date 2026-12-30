import IIR.SetTheory.Part09

set_option autoImplicit false

section
/-! 只假定模型外延；NatSet 的元素仍可以是非标准数。 -/
namespace SetLogic.PR.Arith
open Seven.Graph
variable {D : Type} {M : Model D} {n : Nat} {w : D}

theorem satSame (ρ : Fin n → D) (x y : Fin n) :
    Sat M ρ (eqv x y) ↔ same M.mem (ρ x) (ρ y) := by
  simp only [eqv, Sat, sat_subeq, same, sub]

theorem satEq (e : Extensional M) (ρ : Fin n → D) (x y : Fin n) :
    Sat M ρ (eqv x y) ↔ ρ x = ρ y := by
  rw [sat_eqv]
  exact ⟨e _ _, fun h z => by rw [h]⟩

theorem satEmpty (ρ : Fin n → D) (x : Fin n) :
    Sat M ρ (Empty x) ↔ empty M.mem (ρ x) := by
  simp [Empty, Sat, empty]

theorem satNext (e : Extensional M) (ρ : Fin n → D) (x y : Fin n) :
    Sat M ρ (Next x y) ↔ Follows M (ρ x) (ρ y) := by
  simp only [Next, Sat, sat_subeq, sat_ball, satEq e, cons_zero, cons_succ, Follows, sub]

theorem satNatSet (e : Extensional M) (ρ : Fin n → D) (i : Fin n) :
    Sat M ρ (NatSet i) ↔ Natural M (ρ i) := by
  simp only [NatSet, Ordinal, Sat, sat_tran, sat_ball, sat_bex, satEq e, satEmpty, satNext e,
    v₁, cons_zero, cons_succ]
  constructor
  · rintro ⟨⟨tr, her, lin⟩, z, c, p⟩
    exact ⟨tr, her, lin, z, c, p⟩
  · intro h
    exact ⟨⟨h.trans, h.hereditary, h.linear⟩, h.first, h.closed, h.cases⟩

theorem satUnordered (ρ : Fin n → D) (a b p : Fin n) :
    Sat M ρ (Unordered a b p) ↔ exactPair M.mem (ρ p) (ρ a) (ρ b) := by
  simp only [Unordered, Sat, sat_ball, satSame, cons_zero, cons_succ, exactPair, allIn]

theorem satPairOf (ρ : Fin n → D) (a b p : Fin n) :
    Sat M ρ (PairOf a b p) ↔ ordered M.mem (ρ p) (ρ a) (ρ b) := by
  simp only [PairOf, Sat, sat_bex, satUnordered, up₂, v₁, cons_zero, cons_succ]
  constructor
  · rintro ⟨s, hs, ⟨ha, _, hx⟩, t, ht, h1, h2⟩
    exact ⟨s, hs, t, ht, ⟨ha, fun z hz => (hx z hz).elim id id⟩, h1, h2⟩
  · rintro ⟨s, hs, t, ht, ⟨ha, hx⟩, h1, h2⟩
    exact ⟨s, hs, ⟨ha, ha, fun z hz => .inl (hx z hz)⟩, t, ht, h1, h2⟩

theorem equalZero (e : Extensional M) {x y : D}
    (a : empty M.mem x) (b : empty M.mem y) : x = y :=
  e _ _ (fun _ => (empty_same a b).right)

theorem equalNext (e : Extensional M) {x y z : D}
    (a : Follows M x y) (b : Follows M x z) : y = z := by
  refine e _ _ (fun r => ⟨fun h => ?_, fun h => ?_⟩)
  · rcases a.2.2 r h with h' | rfl
    · exact b.2.1 _ h'
    · exact b.1
  · rcases b.2.2 r h with h' | rfl
    · exact a.2.1 _ h'
    · exact a.1

end SetLogic.PR.Arith

end

section
/-! 用内域的标准有序对读任意图。反向构造 Tuple 时，下一层元组确实出现在所读对的一个元素中。 -/

namespace SetLogic.PR
open Seven.Graph
variable {D : Type} {M : Model D} {m k n : Nat} {w : D}

def Frame.read (f : Frame M w) (g : D) (x : Fin k → D) (y : D) := M.mem (f.tuple x y) g

namespace Arith
variable (f : Frame M w)

theorem pair_eq {x y z : D} : ordered M.mem z x y ↔ z = f.pair x y := by
  let S := Horn.modelStock f.kp
  constructor
  · intro o
    have h := ordered_same S.ext o (S.paired x y) (.refl ..) (.refl ..)
    exact f.ext _ _ (fun _ => h.right)
  · exact fun e => e.symm ▸ S.paired x y

theorem satTuple (ρ : Fin n → D) (xs : Args k n) (y t : Fin n) :
    Sat M ρ (Tuple xs y t) ↔ ρ t = f.tuple (fun i => ρ (xs i)) (ρ y) := by
  induction k generalizing n with
  | zero => exact satEq f.ext ρ t y
  | succ k ih =>
    rw [Tuple, Frame.tuple]
    simp only [Sat, sat_bex, satPairOf, ih, up₂, cons_zero, cons_succ]
    constructor
    · rintro ⟨_, _, d, _, hp, rfl⟩
      exact (pair_eq f).mp hp
    · intro h
      have o := (pair_eq f).mpr h
      obtain ⟨_, _, p, hp, _, hp', _⟩ := o
      exact ⟨p, hp, _, hp'.2.1, (pair_eq f).mpr h, rfl⟩

theorem satAt (ρ : Fin n → D) (g : Fin n) (xs : Args k n) (y : Fin n) :
    Sat M ρ (At g xs y) ↔ f.read (ρ g) (fun i => ρ (xs i)) (ρ y) := by
  simp [At, satTuple f, Frame.read]

theorem holdsAt {a : Algebra (Digits M w)} (h : f.Correct a) {ρ : Fin n → D}
    {i g x y : Fin n} {u v : Digits M w} (hw : ρ i = w) (hu : ρ x = u.val) (hv : ρ y = v.val) :
    Sat M ρ (Holds i g x y) ↔ f.At (ρ g) (args u v) a.zero := by
  rw [Holds, sat_bex, hw]
  have main : ∀ z : D,
      Sat M (cons z ρ) (At g.succ (args x.succ y.succ) 0) ↔
      f.read (ρ g) (fun j => (args u v j).val) z := by
    intro z
    rw [satAt f]
    have he : (fun j => cons z ρ (args x.succ y.succ j)) = fun j => (args u v j).val := by
      funext j
      cases j using Fin.cases with
      | zero => exact hu
      | succ k =>
        cases k using Fin.cases with
        | zero => exact hv
        | succ k => exact Fin.elim0 k
    rw [he]
    rfl
  simp only [Sat, satEmpty, cons_zero, main]
  constructor
  · rintro ⟨z, _, hz, hg⟩
    rw [equalZero f.ext hz h.first] at hg
    exact hg
  · exact fun hg => ⟨_, a.zero.property, h.first, hg⟩

end Arith
end SetLogic.PR

end

section
/-! 每次新绑定变量都往环境左端加入。block k 的最内层变量读取输入向量零位。 -/
namespace SetLogic.PR.Arith
variable {D : Type} {M : Model D} {k m n : Nat} {w : D}

def push : {k : Nat} → (Fin k → D) → (Fin n → D) → Fin (n+k) → D
  | 0, _, ρ => ρ
  | _+1, x, ρ => cons (x 0) (push (fun i => x i.succ) ρ)

theorem push_skip (x : Fin k → D) (ρ : Fin n → D) (i : Fin n) :
    push x ρ (skip k i) = ρ i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

theorem push_front (x : Fin k → D) (ρ : Fin n → D) (i : Fin k) :
    push x ρ (front k n i) = x i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih _ i

def values (x : Fin k → Digits M w) : Fin k → D := fun i => (x i).val

theorem uncons (x : Fin (k+1) → D) : cons (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> rfl

theorem values_cons (v : Digits M w) (x : Fin k → Digits M w) :
    values (cons v x) = cons v.val (values x) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem allDigits (_f : Frame M w) {P : D → Prop} :
    (∀ x, M.mem x w → P x) ↔ ∀ x : Digits M w, P x.val :=
  ⟨fun h x => h x x.property, fun h x hx => h ⟨x, hx⟩⟩

theorem someDigits (_f : Frame M w) {P : D → Prop} :
    (∃ x, M.mem x w ∧ P x) ↔ ∃ x : Digits M w, P x.val :=
  ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨x, h⟩ => ⟨x, x.property, h⟩⟩

theorem satBlock {ρ : Fin n → D} {u : Fin n} (f : Frame M w) (hw : ρ u = w) (A : F (n+k)) :
    Sat M ρ (block k u A) ↔ ∀ x : Fin k → Digits M w, Sat M (push (values x) ρ) A := by
  induction k with
  | zero => exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [block, ih]
    simp only [sat_ball, push_skip, hw, allDigits f]
    constructor
    · exact fun h x => h (fun i => x i.succ) (x 0)
    · exact fun h x v => h (cons v x)

end SetLogic.PR.Arith

end

section
/-! 函数图的全性和唯一性仅在数域上陈述。 -/
namespace SetLogic.PR
variable {D : Type} {M : Model D} {w : D} {k l m n : Nat}

def Frame.TotalSingle (f : Frame M w) (k : Nat) (g : D) : Prop :=
  ∀ x : Fin k → Digits M w, (∃ y, f.At g x y) ∧
    (∀ y z, f.At g x y → f.At g x z → y = z)

def Frame.Displays (f : Frame M w) (g : D) (r : (Fin k → Digits M w) → Digits M w) : Prop :=
  ∀ x y, f.At g x y ↔ r x = y

theorem Frame.Displays.single {f : Frame M w} {g : D} {r : (Fin k → Digits M w) → Digits M w}
    (d : f.Displays g r) : f.TotalSingle k g :=
  fun x => ⟨⟨_, (d x _).mpr rfl⟩, fun y z hy hz => ((d x y).mp hy).symm.trans ((d x z).mp hz)⟩

theorem Frame.TotalSingle.by_result {f : Frame M w} {g : D}
    (s : f.TotalSingle k g) {r : (Fin k → Digits M w) → Digits M w}
    (h : ∀ x y, f.At g x y → r x = y) : f.Displays g r := by
  intro x y
  refine ⟨h x y, fun e => ?_⟩
  obtain ⟨z, hz⟩ := (s x).1
  rw [← e, h x z hz]
  exact hz

theorem Frame.TotalSingle.by_law {f : Frame M w} {g : D} (s : f.TotalSingle k g)
    {r : (Fin k → Digits M w) → Digits M w} (h : ∀ x, f.At g x (r x)) : f.Displays g r := by
  intro x y
  exact ⟨fun hy => (s x).2 _ _ (h x) hy, fun e => e ▸ h x⟩

namespace Arith
variable (f : Frame M w) {ρ : Fin n → D} {u : Fin n}

theorem satFunction (hw : ρ u = w) (g : Fin n) :
    Sat M ρ (Function k u g) ↔ f.TotalSingle k (ρ g) := by
  simp only [Function, satBlock f hw, Sat, Total, Single, sat_bex, sat_ball, sat_imp, satEq f.ext,
    satAt f, v₁, up₂, cons_zero, cons_succ, push_skip, push_front, hw, allDigits f, someDigits f]
  unfold Frame.TotalSingle
  simp only [Subtype.ext_iff]
  rfl

theorem satTogether (ρ : Fin n → D) (u : Fin n) (hs : Args l n) (xs : Args k n)
    (ys : Args l n) : Sat M ρ (Together u hs xs ys) ↔
    ∀ i, f.read (ρ (hs i)) (fun j => ρ (xs j)) (ρ (ys i)) := by
  induction l with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => (satEq f.ext _ _ _).mpr rfl⟩
  | succ l ih =>
    rw [Together, Sat, satAt f, ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

theorem satNull (hw : ρ u = w) (g : Fin n) :
    Sat M ρ (NullLaw k u g) ↔
    ∀ (x : Fin k → Digits M w) y, f.At (ρ g) x y → Seven.Graph.empty M.mem y.val := by
  simp only [NullLaw, satBlock f hw, sat_ball, sat_imp, satAt f, satEmpty, cons_zero,
    cons_succ, push_skip, push_front, hw, allDigits f]
  rfl

theorem satVar (hw : ρ u = w) (i : Fin k) (g : Fin n) :
    Sat M ρ (VarLaw i u g) ↔
    ∀ (x : Fin k → Digits M w) y, f.At (ρ g) x y → y.val = (x i).val := by
  simp only [VarLaw, satBlock f hw, sat_ball, sat_imp, satAt f, satEq f.ext, cons_zero,
    cons_succ, push_skip, push_front, hw, allDigits f]
  rfl

theorem satSuccessor (hw : ρ u = w) (g : Fin n) :
    Sat M ρ (NextLaw u g) ↔
    ∀ (x y : Digits M w), f.At (ρ g) (cons x Fin.elim0) y → Follows M x.val y.val := by
  simp only [NextLaw, sat_ball, sat_imp, satAt f, satNext f.ext, v₁, up₂, cons_zero,
    cons_succ, hw, allDigits f]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have eq : (fun i => cons y.val (cons x.val ρ) (cons v₁ Fin.elim0 i)) =
      values (cons x Fin.elim0) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  rw [eq]
  rfl

end Arith
end SetLogic.PR

end

section
/-! 基例与递推例分别读两棵子图。步图输入依次为旧首数、旧值、尾参。 -/
namespace SetLogic.PR.Arith
variable {D : Type} {M : Model D} {w : D} {k l n : Nat} (f : Frame M w)
    {ρ : Fin n → D} {u : Fin n}

theorem map_cons (ρ : Fin n → D) (x : Fin n) (xs : Args k n) :
    (fun i => ρ (cons x xs i)) = cons (ρ x) (fun i => ρ (xs i)) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem satComp (hw : ρ u = w) (g r : Fin n) (hs : Args l n) :
    Sat M ρ (CompLaw k u g r hs) ↔
    ∀ (x : Fin k → Digits M w) (y : Fin l → Digits M w),
      (∀ i, f.At (ρ (hs i)) x (y i)) → ∀ z, f.At (ρ r) y z → f.At (ρ g) x z := by
  rw [CompLaw, satBlock f hw]
  apply forall_congr'
  intro x
  have hw' : push (values x) ρ (skip k u) = w := (push_skip ..).trans hw
  rw [satBlock f hw']
  simp only [CompBody, sat_imp, satTogether f, satAt f, sat_ball, push_skip, push_front,
    cons_zero, cons_succ, hw, allDigits f]
  rfl

theorem at_read (g : D) (x : Fin k → Digits M w) (y : Digits M w) :
    f.At g x y ↔ f.read g (values x) y.val := Iff.rfl

theorem satRec (hw : ρ u = w) (g z h : Fin n) :
    Sat M ρ (RecLaw k u g z h) ↔
    ∀ x : Fin k → Digits M w,
      (∀ i : Digits M w, Seven.Graph.empty M.mem i.val →
        ∀ y, f.At (ρ z) x y → f.At (ρ g) (cons i x) y) ∧
      (∀ i j : Digits M w, Follows M i.val j.val →
        ∀ y, f.At (ρ g) (cons i x) y →
          ∀ t, f.At (ρ h) (cons i (cons y x)) t → f.At (ρ g) (cons j x) t) := by
  rw [RecLaw, satBlock f hw]
  simp only [Base, Step, Sat, sat_imp, satAt f, sat_ball, satEmpty, satNext f.ext, map_cons,
    push_skip, push_front, v₁, v₂, v₃, up₂, up₃, up₄, cons_zero, cons_succ, hw, allDigits f]
  simp only [at_read, values_cons]

end SetLogic.PR.Arith

end

section
/-! 递归图验证所用的内部归纳式。参数是数域、两张图和固定尾参，归纳从模型的集合归纳逐步实例化。 -/
namespace SetLogic.PR.Arith
variable {D : Type} {M : Model D} {w : D} {k : Nat} (f : Frame M w)

def check (k : Nat) : F (k+4) :=
  let xs : Args (k+1) (k+5) := cons v₁ (fun i => (up₄ i).succ)
  imp (.mem 0 v₁) (ball v₁ (imp (At v₃ xs 0) (At (up₄ 0) xs 0)))

theorem mCheck (k : Nat) : Matrix (check k) := mImp .pos (.every (mImp mAt mAt))

def fixed (w g h : D) (x : Fin k → Digits M w) : Fin (k+3) → D :=
  cons w (cons g (cons h (values x)))

theorem satCheck (g h : D) (x : Fin k → Digits M w) (i : D) :
    Sat M (cons i (fixed w g h x)) (check k) ↔
    ∀ hi : M.mem i w, ∀ y, f.At g (cons ⟨i, hi⟩ x) y → f.At h (cons ⟨i, hi⟩ x) y := by
  simp only [check, fixed, sat_imp, Sat, sat_ball, satAt f, v₁, v₃, up₃, up₄, map_cons,
    cons_succ, cons_zero, allDigits f, at_read, values_cons]

theorem graph_induction (g h : D) (x : Fin k → Digits M w)
    (step : ∀ i : Digits M w,
      (∀ j : Digits M w, M.mem j.val i.val → ∀ z, f.At g (cons j x) z → f.At h (cons j x) z) →
      ∀ y, f.At g (cons i x) y → f.At h (cons i x) y) :
    ∀ i y, f.At g (cons i x) y → f.At h (cons i x) y := by
  have bound := f.kp.induction (check k) (mCheck k).pure (fixed w g h x)
  have s : ∀ v, Sat M (cons v (fixed w g h x)) (check k) := by
    apply bound
    intro v ih
    rw [satCheck f]
    intro hv
    exact step ⟨v, hv⟩ (fun j hj => (satCheck f _ _ _ _).mp (ih j hj) j.property)
  exact fun i => (satCheck f _ _ _ i).mp (s i) i.property

end SetLogic.PR.Arith

end

section
/-! 即使解读给定的非标准数，递归也只使用 check 的内部归纳。模型中任取的参照图充当计算结果的有界比较对象。 -/
namespace SetLogic.PR.Arith
open Seven.Graph
variable {D : Type} {M : Model D} {w : D} {k l n : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)} (ha : f.Correct a)
    {ρ : Fin n → D} {u : Fin n} (hw : ρ u = w)
include hw ha

theorem null_spec (g : Fin n) :
    (f.TotalSingle k (ρ g) ∧ Sat M ρ (NullLaw k u g)) ↔
      f.Displays (ρ g) (a.run (n := k) .null) := by
  rw [satNull f hw]
  constructor
  · rintro ⟨s, h⟩
    refine s.by_result (fun x y hy => ?_)
    rw [a.null]
    exact Subtype.ext (equalZero f.ext ha.first (h x y hy))
  · exact fun d => ⟨d.single, fun x y hy => by rw [← (d x y).mp hy, a.null]; exact ha.first⟩

omit ha in
theorem var_spec (g : Fin n) (i : Fin k) :
    (f.TotalSingle k (ρ g) ∧ Sat M ρ (VarLaw i u g)) ↔
      f.Displays (ρ g) (a.run (.var i)) := by
  rw [satVar f hw]
  constructor
  · rintro ⟨s, h⟩
    refine s.by_result (fun x y hy => ?_)
    rw [a.var]
    exact Subtype.ext (h x y hy).symm
  · exact fun d => ⟨d.single, fun x y hy => by rw [← (d x y).mp hy, a.var]⟩

theorem next_spec (g : Fin n) :
    (f.TotalSingle 1 (ρ g) ∧ Sat M ρ (NextLaw u g)) ↔
      f.Displays (ρ g) (a.run .next) := by
  rw [satSuccessor f hw]
  constructor
  · rintro ⟨s, h⟩
    refine s.by_result (fun x y hy => ?_)
    have e : cons (x 0) Fin.elim0 = x := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
    rw [a.next]
    exact Subtype.ext (equalNext f.ext (ha.next _) (h (x 0) y (e.symm ▸ hy)))
  · refine fun d => ⟨d.single, fun x y hy => ?_⟩
    rw [← (d _ _).mp hy, a.next]
    exact ha.next x

omit ha in
theorem comp_spec (g r : Fin n) (hs : Args l n) {p : PR l} {gs : Fin l → PR k}
    (outer : f.Displays (ρ r) (a.run p)) (inner : ∀ i, f.Displays (ρ (hs i)) (a.run (gs i))) :
    (f.TotalSingle k (ρ g) ∧ Sat M ρ (CompLaw k u g r hs)) ↔
      f.Displays (ρ g) (a.run (.comp p gs)) := by
  rw [satComp f hw]
  constructor
  · rintro ⟨s, h⟩
    refine s.by_law (fun x => ?_)
    rw [a.comp]
    exact h x _ (fun i => (inner i x _).mpr rfl) _ ((outer _ _).mpr rfl)
  · refine fun d => ⟨d.single, fun x y hs' z hz => (d x z).mpr ?_⟩
    rw [a.comp, show (fun i => a.run (gs i) x) = y from funext (fun i => (inner i x _).mp (hs' i))]
    exact (outer y z).mp hz

theorem rec_spec (g r h : Fin n) {z : PR k} {s : PR (k+2)}
    (base : f.Displays (ρ r) (a.run z)) (step : f.Displays (ρ h) (a.run s)) :
    (f.TotalSingle (k+1) (ρ g) ∧ Sat M ρ (RecLaw k u g r h)) ↔
      f.Displays (ρ g) (a.run (.prec z s)) := by
  rw [satRec f hw]
  constructor
  · rintro ⟨single, laws⟩
    obtain ⟨ref, can⟩ := ha.graphs (.prec z s)
    have covers (x : Fin k → Digits M w) :
        ∀ i y, f.At ref (cons i x) y → f.At (ρ g) (cons i x) y := by
      apply graph_induction f
      intro i ih y hy
      have hy' := (can _ _).mp hy
      rcases f.nat.cases _ i.property with zero | ⟨t, ht, st⟩
      · have e : i = a.zero := Subtype.ext (equalZero f.ext zero ha.first)
        rw [e, a.base] at hy'
        exact (laws x).1 _ zero y ((base _ _).mpr hy')
      · let j : Digits M w := ⟨t, f.nat.trans i.property ht⟩
        have e : i = a.succ j := Subtype.ext (equalNext f.ext st (ha.next j))
        rw [e, a.step] at hy'
        exact (laws x).2 j i st _ (ih j ht _ ((can _ _).mpr rfl)) y ((step _ _).mpr hy')
    refine single.by_law (fun r => ?_)
    rw [← uncons r]
    exact covers _ _ _ ((can _ _).mpr rfl)
  · refine fun d => ⟨d.single, fun x => ⟨?_, ?_⟩⟩
    · intro i zero y hy
      apply (d _ _).mpr
      rw [show i = a.zero from Subtype.ext (equalZero f.ext zero ha.first), a.base]
      exact (base x y).mp hy
    · intro i j st y hy t ht
      apply (d _ _).mpr
      rw [show j = a.succ i from Subtype.ext (equalNext f.ext st (ha.next i)),
        a.step, (d _ _).mp hy]
      exact (step _ _).mp ht

end SetLogic.PR.Arith

end

section
/-! 读任意图列时只拆 Def 中现有的两张子表。复合先读外图，再按各内函数的首位取图。 -/
namespace SetLogic.PR.Arith
variable {D : Type} {M : Model D} {w : D} {k l n : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)}
    {ρ : Fin n → D} {u : Fin n}

theorem read_roots (gs : Fin l → PR k)
    (ih : ∀ i G, Sat M ρ (Def (gs i) u G) → f.Displays (ρ (G 0)) (a.run (gs i)))
    (r : Ren (counts gs) n) (h : Sat M ρ (Defs gs u r)) :
    ∀ i, f.Displays (ρ (roots gs r i)) (a.run (gs i)) := by
  induction l with
  | zero => exact fun i => Fin.elim0 i
  | succ l rec =>
    intro i
    cases i using Fin.cases with
    | zero => exact ih 0 (first (count (gs 0)+1) r) h.1
    | succ i =>
      exact rec (fun j => gs j.succ) (fun j => ih j.succ) (rest (count (gs 0)+1) r) h.2 i

theorem decode (ha : f.Correct a) (hw : ρ u = w) (q : PR k) (G : Table q n) :
    Sat M ρ (Def q u G) ↔
      f.Displays (ρ (G 0)) (a.run q) ∧ Sat M ρ (Children q u (fun i => G i.succ)) := by
  induction q with
  | null =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    exact and_congr (null_spec ha hw _) Iff.rfl
  | next =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    exact and_congr (next_spec ha hw _) Iff.rfl
  | var i =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    exact and_congr (var_spec hw _ i) Iff.rfl
  | comp p gs hp hgs =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    apply and_congr_left
    intro kids
    let r : Ren (count (.comp p gs)) n := fun i => G i.succ
    let fr := first (count p+1) r
    let sr := rest (count p+1) r
    have outer := ((hp fr).mp kids.1).1
    have inner := read_roots gs (f := f) (a := a) (ρ := ρ) (u := u)
      (fun i R s => ((hgs i R).mp s).1) sr kids.2
    exact comp_spec hw (G 0) (fr 0) (roots gs sr) outer inner
  | prec z s hz hs =>
    rw [Def, node, Sat, Sat, satFunction f hw, ← and_assoc]
    apply and_congr_left
    intro kids
    let r : Ren (count (.prec z s)) n := fun i => G i.succ
    let fr := first (count z+1) r
    let sr := rest (count z+1) r
    have base := ((hz fr).mp kids.1).1
    have step := ((hs sr).mp kids.2).1
    exact rec_spec ha hw (G 0) (fr 0) (sr 0) base step

end SetLogic.PR.Arith

end

section
/-! 从每个子程序已有的数值图拼出参数列。列的次序直接由语法中的 first 和 rest 检验。 -/
namespace SetLogic.PR.Arith
variable {D : Type} {M : Model D} {w : D} {k l m n : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)}

def Fits (M : Model D) (w : D) (q : PR k) :=
  ∃ V : Fin (count q+1) → D, ∀ {n} (ρ : Fin n → D) (u : Fin n) (r : Table q n),
    ρ u = w → (∀ i, ρ (r i) = V i) → Sat M ρ (Def q u r)

theorem takeHead {ρ : Fin n → D} {r : Ren (m+k) n} {V : Fin k → D} {W : Fin m → D}
    (h : ∀ i, ρ (r i) = push V W i) : ∀ i, ρ (first k r i) = V i :=
  fun i => (h _).trans (push_front V W i)

theorem takeTail {ρ : Fin n → D} {r : Ren (m+k) n} {V : Fin k → D} {W : Fin m → D}
    (h : ∀ i, ρ (r i) = push V W i) : ∀ i, ρ (rest k r i) = W i :=
  fun i => (h _).trans (push_skip V W i)

theorem merge (gs : Fin l → PR k) (ih : ∀ i, Fits M w (gs i)) :
    ∃ W : Fin (counts gs) → D, ∀ {n} (ρ : Fin n → D) (u : Fin n) (r : Ren (counts gs) n),
      ρ u = w → (∀ i, ρ (r i) = W i) → Sat M ρ (Defs gs u r) := by
  induction l with
  | zero => exact ⟨Fin.elim0, fun ρ u _ _ _ => (satSame ρ u u).mpr (.refl ..)⟩
  | succ l rec =>
    obtain ⟨V, head⟩ := ih 0
    obtain ⟨W, tail⟩ := rec (fun i => gs i.succ) (fun i => ih i.succ)
    refine ⟨push V W, ?_⟩
    intro n ρ u r hw h
    exact ⟨head ρ u (first (count (gs 0)+1) r) hw (takeHead h),
      tail ρ u (rest (count (gs 0)+1) r) hw (takeTail h)⟩

theorem leaf (ha : f.Correct a) (q : PR k)
    (h : ∀ {n} (u : Fin n) (r : Ren (count q) n), Children q u r = eqv u u) : Fits M w q := by
  obtain ⟨g, d⟩ := ha.graphs q
  refine ⟨fun _ => g, ?_⟩
  intro n ρ u r hw h'
  rw [decode ha hw, h, h' 0]
  exact ⟨d, (satSame _ _ _).mpr (.refl ..)⟩

theorem assemble (ha : f.Correct a) (q : PR k) : Fits M w q := by
  induction q with
  | null | next | var _ =>
    exact leaf ha _ (fun _ _ => rfl)
  | comp p gs hp hgs =>
    obtain ⟨V, head⟩ := hp
    obtain ⟨W, tail⟩ := merge gs hgs
    obtain ⟨g, d⟩ := ha.graphs (.comp p gs)
    refine ⟨cons g (push V W), ?_⟩
    intro n ρ u r hw h
    refine (decode ha hw _ _).mpr ⟨by rw [h 0]; exact d, ?_⟩
    let s : Ren (count (.comp p gs)) n := fun i => r i.succ
    have t : ∀ i, ρ (s i) = push V W i := fun i => h i.succ
    exact ⟨head ρ u (first (count p+1) s) hw (takeHead t),
      tail ρ u (rest (count p+1) s) hw (takeTail t)⟩
  | prec z s hz hs =>
    obtain ⟨V, head⟩ := hz
    obtain ⟨W, tail⟩ := hs
    obtain ⟨g, d⟩ := ha.graphs (.prec z s)
    refine ⟨cons g (push V W), ?_⟩
    intro n ρ u r hw h
    refine (decode ha hw _ _).mpr ⟨by rw [h 0]; exact d, ?_⟩
    let v : Ren (count (.prec z s)) n := fun i => r i.succ
    have t : ∀ i, ρ (v i) = push V W i := fun i => h i.succ
    exact ⟨head ρ u (first (count z+1) v) hw (takeHead t),
      tail ρ u (rest (count z+1) v) hw (takeTail t)⟩

end SetLogic.PR.Arith

end

section
/-! 在任一固定数域及完整图解释上解开进步、归纳与搜索。归纳量词遍历模型的元素。 -/
namespace SetLogic.PR

namespace Arith
variable {D : Type} {M : Model D} {w : D} {n : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)} (ha : f.Correct a)
    {q : PR 2} {ρ : Fin n → D} {u g : Fin n} (hw : ρ u = w) (hg : f.Displays (ρ g) (a.run q))
include ha hw hg

theorem satProgress (X : Fin n) :
    Sat M ρ (Progress u g X) ↔
      ∀ x : Digits M w, (∀ y : Digits M w, a.rel q y x → M.mem y.val (ρ X)) → M.mem x.val (ρ X) := by
  simp only [Progress, sat_ball, sat_imp, Sat, cons_zero, cons_succ, hw, allDigits f]
  refine forall_congr' (fun x => imp_congr ?_ Iff.rfl)
  refine forall_congr' (fun y => imp_congr ?_ Iff.rfl)
  exact (holdsAt f ha (ρ := cons y.val (cons x.val ρ))
      (g := up₂ g) (i := up₂ u) hw (x := 0) (y := v₁) (u := y) (v := x) rfl rfl).trans (hg _ _)

theorem satTI (X : Fin n) :
    Sat M ρ (TI u g X) ↔ Seven.Graph.sub M.mem (ρ X) w →
      (∀ x : Digits M w, (∀ y : Digits M w, a.rel q y x → M.mem y.val (ρ X)) → M.mem x.val (ρ X)) →
        ∀ x : Digits M w, M.mem x.val (ρ X) := by
  simp only [TI, sat_imp, satProgress ha hw hg, sat_ball, Sat, sat_subeq, cons_zero, cons_succ,
    hw, allDigits f, Seven.Graph.sub]

theorem satSetTI :
    Sat M ρ (SetTI u g) ↔ SetInduction M w (a.rel q) := by
  rw [SetTI, Sat, SetInduction]
  exact forall_congr' (fun X => satTI (ρ := cons X ρ) (u := u.succ) (g := g.succ) ha hw hg 0)

end Arith
end SetLogic.PR

end

section
/-! Good 的外层自然数域和根图分别读下标 0 和 1。正向可直接组表，反向需要对任一 NatSet 有模型内全部原始递归图的实现。 -/
namespace SetLogic.PR
open Arith
variable {D : Type} {M : Model D} {w : D} {k : Nat}
    {f : Frame M w} {a : Algebra (Digits M w)}

theorem good_natural (e : Extensional M) {q : PR k} {ρ : Fin (count q + 2) → D}
    (h : Sat M ρ (Good q)) : Natural M (ρ 0) :=
  (satNatSet e _ _).mp h.1

theorem good_root {q : PR k} {ρ : Fin (count q + 2) → D}
    (ha : f.Correct a) (hw : ρ 0 = w) (h : Sat M ρ (Good q)) :
    f.Displays (ρ v₁) (a.run q) :=
  ((decode ha hw q Fin.succ).mp h.2).1

theorem good_realized (ha : f.Correct a) (q : PR k) :
    ∃ ρ : Fin (count q + 2) → D, ρ 0 = w ∧ Sat M ρ (Good q) := by
  obtain ⟨V, row⟩ := assemble ha q
  exact ⟨cons w V, rfl, (satNatSet f.ext _ _).mpr f.nat, row _ _ Fin.succ rfl (fun _ => rfl)⟩

theorem use_wf (ha : f.Correct a) {q : PR 2} (h : TrueIn M (WF q)) :
    SetInduction M w (a.rel q) := by
  obtain ⟨ρ, hw, good⟩ := good_realized ha q
  exact (satSetTI ha hw (good_root ha hw good)).mp
    ((sat_imp M ρ _ _).mp ((sat_close M _).mp h ρ) good)

end SetLogic.PR

end

section
/-! 两种合格解释都读取同一张按第一种解释组出的合法图列。它们的值在任意内部输入上相同。 -/
namespace SetLogic.PR
open Arith
variable {D : Type} {M : Model D} {w : D} {k : Nat}
    {f : Frame M w} {a b : Algebra (Digits M w)}

theorem wf_from_one_per_frame (k : KPRules M) (e : Extensional M) (q : PR 2)
    (s : ∀ w, ∀ f : Frame M w, ∃ a, f.Correct a ∧ SetInduction M w (a.rel q)) :
    TrueIn M (WF q) := by
  rw [WF, sat_close]
  intro ρ
  rw [sat_imp]
  intro good
  let f : Frame M (ρ 0) := ⟨k, e, good_natural e good⟩
  obtain ⟨a, ha, hi⟩ := s _ f
  exact (satSetTI ha rfl (good_root ha rfl good)).mpr hi

end SetLogic.PR

end
