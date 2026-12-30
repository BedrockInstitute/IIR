import IIR.SetTheory.Part03

set_option autoImplicit false

section
/-! 有序对的拆分在任意关系上按双向包含成立。构造同余另用 ext 的语义。
    不要求模型中的相等命题等于外部 Lean 等号。 -/

namespace SetLogic.Seven.Graph
variable {D : Type} {m : D → D → Prop}
variable {x y z a b c p q r s : D}

/-- 外延公理实际给出的左位置代换。 -/
def LeftSubst (m : D → D → Prop) : Prop :=
  ∀ ⦃x y z⦄, same m x y → m x z → m y z

theorem same.refl (m : D → D → Prop) (x : D) : same m x x :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem same.symm (h : same m x y) : same m y x := ⟨h.2, h.1⟩

theorem same.trans (h : same m x y) (g : same m y z) : same m x z :=
  ⟨fun u h' => g.1 u (h.1 u h'), fun u h' => h.2 u (g.2 u h')⟩

theorem same.right (h : same m x y) : m z x ↔ m z y := ⟨h.1 _, h.2 _⟩

theorem empty_same (h : empty m x) (k : empty m y) : same m x y :=
  ⟨fun u h' => (h u h').elim, fun u k' => (k u k').elim⟩

theorem single_congr (E : LeftSubst m) (h : single m z x)
    (hz : same m z c) (hx : same m x a) : single m c a :=
  ⟨hz.1 a (E hx h.1), fun w hw => (h.2 w (hz.2 _ hw)).trans hx⟩

theorem exactPair_congr (E : LeftSubst m) (h : exactPair m z x y)
    (hz : same m z c) (hx : same m x a) (hy : same m y b) : exactPair m c a b :=
  ⟨hz.1 a (E hx h.1), hz.1 b (E hy h.2.1), fun w hw =>
    (h.2.2 w (hz.2 _ hw)).imp (·.trans hx) (·.trans hy)⟩

theorem ordered_congr (E : LeftSubst m) (h : ordered m z x y)
    (hz : same m z c) (hx : same m x a) (hy : same m y b) : ordered m c a b := by
  obtain ⟨u, hu, v, hv, su, pv, pz⟩ := h
  exact ⟨u, hz.1 u hu, v, hz.1 v hv,
    single_congr E su (.refl _ _) hx, exactPair_congr E pv (.refl _ _) hx hy,
    exactPair_congr E pz hz (.refl _ _) (.refl _ _)⟩

theorem single_same (E : LeftSubst m) (h : single m z x) (g : single m c a)
    (hx : same m x a) : same m z c :=
  ⟨fun w hw => E (hx.symm.trans (h.2 w hw).symm) g.1,
   fun w hw => E (hx.trans (g.2 w hw).symm) h.1⟩

theorem exactPair_sub (E : LeftSubst m) (h : exactPair m z x y)
    (g : exactPair m c a b) (hx : same m x a) (hy : same m y b) : sub m z c := by
  intro w hw
  rcases h.2.2 w hw with xw | yw
  · exact E (xw.trans hx).symm g.1
  · exact E (yw.trans hy).symm g.2.1

theorem exactPair_same (E : LeftSubst m) (h : exactPair m z x y) (g : exactPair m c a b)
    (hx : same m x a) (hy : same m y b) : same m z c :=
  ⟨exactPair_sub E h g hx hy, exactPair_sub E g h hx.symm hy.symm⟩

theorem ordered_same (E : LeftSubst m) (h : ordered m z x y) (g : ordered m c a b)
    (hx : same m x a) (hy : same m y b) : same m z c := by
  obtain ⟨u, _, v, _, su, pv, pz⟩ := h
  obtain ⟨w, _, t, _, sw, pt, pc⟩ := g
  exact exactPair_same E pz pc (single_same E su sw hx) (exactPair_same E pv pt hx hy)

theorem ordered_common (h : ordered m z x y) (h₁ : m p z) : m x p := by
  obtain ⟨u, _, v, _, su, pv, pz⟩ := h
  rcases pz.2.2 p h₁ with e | e
  · exact e.2 x su.1
  · exact e.2 x pv.1

theorem ordered_mem (h : ordered m z x y) (h₁ : m p z) (h₂ : m q p) :
    same m q x ∨ same m q y := by
  obtain ⟨u, _, v, _, su, pv, pz⟩ := h
  rcases pz.2.2 p h₁ with e | e
  · exact .inl (su.2 q (e.1 q h₂))
  · exact pv.2.2 q (e.1 q h₂)

theorem ordered_injective (h : ordered m z x y) (g : ordered m c a b)
    (hz : same m z c) : same m x a ∧ same m y b := by
  have h' := h
  obtain ⟨u, hu, v, hv, su, pv, _⟩ := h'
  have hx := (su.2 _ (ordered_common g (hz.1 _ hu))).symm
  refine ⟨hx, ?_⟩
  rcases ordered_mem g (hz.1 _ hv) pv.2.1 with ya | yb
  · obtain ⟨_, _, t, ht, _, pt, _⟩ := g
    rcases ordered_mem h (hz.2 _ ht) pt.2.1 with bx | by'
    · exact (ya.trans hx.symm).trans bx.symm
    · exact by'.symm
  · exact yb

theorem ordered_unique (h : ordered m z x y) (g : ordered m z a b) :
    same m x a ∧ same m y b := ordered_injective h g (.refl _ _)

theorem ext_left {M : Model D} (h : TrueIn M ext) : LeftSubst M.mem := by
  simp only [TrueIn, ext, Sat, sat_imp, eqv, subeq, sat_ball] at h
  exact h

theorem model_left {M : Model D} (h : Models M KP) : LeftSubst M.mem :=
  ext_left (h .extAx)

end SetLogic.Seven.Graph

end

section
/-! 一次携带固定多个存在量词。每个见证都在 A 中，重名由语法中的变量处理。 -/
namespace SetLogic.Horn
open Seven Seven.Expr
variable {D : Type} {k n : Nat}

theorem cons_map {S : Type} (f : S → D) (d : S) (v : Fin k → S) :
    f ∘ cons d v = cons (f d) (f ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem cons_eta (v : Fin (k+1) → D) : cons (v 0) (v ∘ Fin.succ) = v := by
  funext i
  cases i using Fin.cases <;> rfl

end SetLogic.Horn

end

section
/-! 按双向包含构造所有有限集及语法项。只在存在性证明里选取代表。 -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {m : D → D → Prop}

structure Stock (m : D → D → Prop) where
  ext : LeftSubst m
  finite : List D → D
  contents : ∀ xs x, m x (finite xs) ↔ ∃ y ∈ xs, same m x y

namespace Stock
variable (S : Stock m)

theorem member {x : D} {xs : List D} (h : x ∈ xs) : m x (S.finite xs) :=
  (S.contents xs x).mpr ⟨x,h,.refl ..⟩

theorem void : empty m (S.finite []) := by
  intro x h
  obtain ⟨_,h',_⟩ := (S.contents _ x).mp h
  contradiction

theorem one (x : D) : single m (S.finite [x]) x := by
  refine ⟨S.member List.mem_cons_self, fun w hw => ?_⟩
  obtain ⟨z,hz,h⟩ := (S.contents _ w).mp hw
  simpa [List.mem_singleton.mp hz] using h

theorem two (x y : D) : exactPair m (S.finite [x,y]) x y := by
  refine ⟨S.member List.mem_cons_self, S.member (by simp), fun w hw => ?_⟩
  obtain ⟨z,hz,h⟩ := (S.contents _ w).mp hw
  simp at hz
  rcases hz with rfl | rfl
  · exact .inl h
  · exact .inr h

def mkPair (x y : D) := S.finite [S.finite [x], S.finite [x,y]]

theorem paired (x y : D) : ordered m (S.mkPair x y) x y :=
  ⟨_, (S.two _ _).1, _, (S.two _ _).2.1, S.one _, S.two _ _, S.two _ _⟩

end Stock
end SetLogic.Horn

end

section
/-! 仅用 KP 的弱配对、弱并和两个固定分离实例，在任意模型内保存任意外给有限表。 -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {M : Model D}

theorem same_iff (x y : D) : same M.mem x y ↔ Same M x y :=
  ⟨fun h _ => h.right, fun h => ⟨fun z => (h z).mp, fun z => (h z).mpr⟩⟩

def insertTest : F 3 := .or (.mem 0 2) (eqv 0 1)

theorem insert_rule (K : KPRules M) (x b : D) :
    ∃ c, ∀ z, M.mem z c ↔ M.mem z b ∨ same M.mem z x := by
  obtain ⟨t,ht,_⟩ := K.pair x x
  obtain ⟨p,bp,tp⟩ := K.pair b t
  obtain ⟨u,un⟩ := K.union p
  have valid : Matrix insertTest := .either .pos (Seven.Expr.same 0 1).cert
  obtain ⟨c,hc⟩ := K.sep insertTest valid (cons x (cons b Fin.elim0)) u
  refine ⟨c, fun z => ?_⟩
  have hz := hc z
  simp only [insertTest, Sat, sat_eqv] at hz
  change M.mem z c ↔ M.mem z u ∧ (M.mem z b ∨ Same M z x) at hz
  rw [hz, same_iff]
  refine and_iff_right_of_imp ?_
  rintro (h | h)
  · exact un _ bp _ h
  · exact K.ext _ _ _ (fun w => (h w).symm) (un _ tp _ ht)

theorem finite_rule (K : KPRules M) (xs : List D) :
    ∃ c, ∀ z, M.mem z c ↔ ∃ y ∈ xs, same M.mem z y := by
  induction xs with
  | nil =>
    obtain ⟨d,_⟩ := K.inf
    obtain ⟨c,hc⟩ := K.sep (n := 0) (.and (.mem 0 0) (.nmem 0 0))
      (.both .pos .negated) Fin.elim0 d
    exact ⟨c, fun z => by simp [hc,Sat]⟩
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := insert_rule K x b
    exact ⟨c, fun z => by simp [hc,hb,or_comm]⟩

noncomputable def modelStock (K : KPRules M) : Stock M.mem where
  ext := model_left ((kp_rules M).mpr K)
  finite xs := Classical.choose (finite_rule K xs)
  contents xs := Classical.choose_spec (finite_rule K xs)

end SetLogic.Horn

end

section
/-! 可定义性证书将关系模型上的断言编译为 的实际公式。
    纯式用于集合归纳，有界式可做分离和收集。等号仅在外延商上读作 Lean 等号。 -/

namespace SetLogic
namespace Formula

inductive Class where
  | bounded
  | unbounded

abbrev Rel (n : Nat) := (D : Type) → Model D → (Fin n → D) → Prop
abbrev Val (n : Nat) := (D : Type) → Model D → (Fin n → D) → D
abbrev Body (n : Nat) := (D : Type) → Model D → (Fin n → D) → D → Prop

variable {n k : Nat} {c : Class}

def Good (c : Class) (A : F n) : Prop :=
  match c with
  | .bounded => Matrix A
  | .unbounded => Pure A

structure Defines (c : Class) (P : Rel n) where
  form : F n
  valid : Good c form
  spec : ∀ {D : Type} (M : Model D), Extensional M → ∀ ρ, Sat M ρ form ↔ P D M ρ

structure Index (f : Val n) where
  pos : Fin n
  read : ∀ D M ρ, f D M ρ = ρ pos

def Index.var (i : Fin n) : Index (n := n) (fun _ _ ρ => ρ i) := ⟨i, fun _ _ _ => rfl⟩

def enter (p : Body n) : Rel (n+1) :=
  fun D M ρ => p D M (fun i => ρ i.succ) (ρ 0)

theorem Good.isPure {A : F n} (a : Good c A) : Pure A := by
  cases c with
  | bounded => exact Matrix.pure a
  | unbounded => exact a

namespace Defines
variable {P Q : Rel n} {x y : Val n} {p : Body n}

def weaken (h : Defines .bounded P) : Defines .unbounded P :=
  ⟨h.form, h.valid.isPure, h.spec⟩

def mem (i : Index x) (j : Index y) :
    Defines c (n := n) (fun D M ρ => M.mem (x D M ρ) (y D M ρ)) where
  form := .mem i.pos j.pos
  valid := by cases c <;> constructor
  spec M _ ρ := by rw [i.read, j.read]; rfl

def eq (i : Index x) (j : Index y) :
    Defines c (n := n) (fun D M ρ => x D M ρ = y D M ρ) where
  form := eqv i.pos j.pos
  valid := by
    have a := Matrix.both (matrix_subeq i.pos j.pos) (matrix_subeq j.pos i.pos)
    cases c with
    | bounded => exact a
    | unbounded => exact a.pure
  spec M e ρ := by
    rw [i.read, j.read, sat_eqv]
    exact ⟨e _ _, fun h _ => by rw [h]⟩

def conj (a : Defines c P) (b : Defines c Q) :
    Defines c (n := n) (fun D M ρ => P D M ρ ∧ Q D M ρ) where
  form := .and a.form b.form
  valid := by
    cases c with
    | bounded => exact Matrix.both a.valid b.valid
    | unbounded => exact Pure.both a.valid b.valid
  spec M e ρ := by rw [Sat, a.spec M e, b.spec M e]

def disj (a : Defines c P) (b : Defines c Q) :
    Defines c (n := n) (fun D M ρ => P D M ρ ∨ Q D M ρ) where
  form := .or a.form b.form
  valid := by
    cases c with
    | bounded => exact Matrix.either a.valid b.valid
    | unbounded => exact Pure.join a.valid b.valid
  spec M e ρ := by rw [Sat, a.spec M e, b.spec M e]

def not (a : Defines c P) :
    Defines c (n := n) (fun D M ρ => ¬ P D M ρ) where
  form := neg a.form
  valid := by
    cases c with
    | bounded => exact Matrix.dual a.valid
    | unbounded => exact Pure.dual a.valid
  spec M e ρ := by rw [sat_neg, a.spec M e]

def implies (a : Defines c P) (b : Defines c Q) :
    Defines c (n := n) (fun D M ρ => P D M ρ → Q D M ρ) where
  form := imp a.form b.form
  valid := (a.not.disj b).valid
  spec M e ρ := by rw [sat_imp, a.spec M e, b.spec M e]

def all (a : Defines .unbounded (enter p)) :
    Defines .unbounded (n := n) (fun D M ρ => ∀ z, p D M ρ z) where
  form := .all a.form
  valid := Pure.each a.valid
  spec M e ρ := by simp only [Sat, a.spec M e, enter, cons_zero, cons_succ]

def ex (a : Defines .unbounded (enter p)) :
    Defines .unbounded (n := n) (fun D M ρ => ∃ z, p D M ρ z) where
  form := .ex a.form
  valid := Pure.some a.valid
  spec M e ρ := by simp only [Sat, a.spec M e, enter, cons_zero, cons_succ]

def ball (i : Index x) (a : Defines c (enter p)) :
    Defines c (n := n) (fun D M ρ => ∀ z, M.mem z (x D M ρ) → p D M ρ z) where
  form := SetLogic.ball i.pos a.form
  valid := by
    cases c with
    | bounded => exact Matrix.every a.valid
    | unbounded => exact Pure.each (.join .negative a.valid)
  spec M e ρ := by simp only [sat_ball, a.spec M e, i.read, enter, cons_zero, cons_succ]

def bex (i : Index x) (a : Defines c (enter p)) :
    Defines c (n := n) (fun D M ρ => ∃ z, M.mem z (x D M ρ) ∧ p D M ρ z) where
  form := SetLogic.bex i.pos a.form
  valid := by
    cases c with
    | bounded => exact Matrix.some a.valid
    | unbounded => exact Pure.some (.both .pos a.valid)
  spec M e ρ := by simp only [sat_bex, a.spec M e, i.read, enter, cons_zero, cons_succ]

def change (a : Defines c P) (h : ∀ {D} (M : Model D), Extensional M →
    ∀ ρ, P D M ρ ↔ Q D M ρ) : Defines c Q :=
  ⟨a.form, a.valid, fun M e ρ => (a.spec M e ρ).trans (h M e ρ)⟩

def place (a : Defines c P) (r : Ren n k) :
    Defines c (n := k) (fun D M ρ => P D M (ρ ∘ r)) where
  form := ren r a.form
  valid := by
    cases c with
    | bounded => exact Matrix.rename a.valid r
    | unbounded => exact Pure.rename a.valid r
  spec M e ρ := (sat_ren ..).trans (a.spec M e _)

variable {D : Type} {M : Model D}

theorem induction {Q : Rel (n+1)} (a : Defines c Q)
    (k : KPRules M) (e : Extensional M) (ρ : Fin n → D) :
    SetInd M (fun x => Q D M (cons x ρ)) := by
  have s := k.induction a.form a.valid.isPure ρ
  simpa only [a.spec M e] using s

theorem sep {Q : Rel (n+1)} (a : Defines .bounded Q)
    (k : KPRules M) (e : Extensional M) (ρ : Fin n → D) :
    CanSeparate M (fun x => Q D M (cons x ρ)) := by
  have s := k.sep a.form a.valid ρ
  simpa only [a.spec M e] using s

theorem col {Q : Rel (n+2)} (a : Defines .bounded Q)
    (k : KPRules M) (e : Extensional M) (ρ : Fin n → D) :
    CanCollect M (fun x y => Q D M (cons y (cons x ρ))) := by
  have s := k.col a.form a.valid ρ
  simpa only [a.spec M e] using s

end Defines

end Formula
end SetLogic

end

section
/-! 按局部检查合并记录。传递的是实际见证，界 b 上的全称从不换界。 -/

namespace SetLogic.Seven.Graph

variable {D : Type} {m : D → D → Prop} {A A' R R' r : D}

theorem subset_id (m : D → D → Prop) (x : D) : sub m x x := fun _ h => h

theorem some_up {P Q : D → Prop} (h : sub m A A')
    (step : ∀ x, P x → Q x) : someIn m A P → someIn m A' Q := by
  rintro ⟨x, hx, px⟩
  exact ⟨x, h x hx, step x px⟩

theorem tag_up {k : Nat} {x : D} (a : sub m A A') :
    tag m k A x → tag m k A' x := by
  induction k generalizing x with
  | zero => exact id
  | succ k ih =>
    rw [tag, tag]
    exact some_up a fun _ => And.imp id (ih (x := _))

theorem tagged_up {k : Nat} {x y : D} (a : sub m A A') :
    tagged m k A r x y → tagged m k A' r x y :=
  some_up a fun _ => some_up a fun _ => And.imp (tag_up a) id

theorem lookupRow_up {i d x : D} (a : sub m A A') :
    lookupRow m A r i d x → lookupRow m A' r i d x :=
  some_up a fun _ => some_up a fun _ => some_up a fun _ => And.imp (tag_up a) id

theorem truthRow_up {e d : D} (a : sub m A A') :
    truthRow m A r e d → truthRow m A' r e d := tagged_up a

theorem lookup_up {i d x : D} (a : sub m A A') (b : sub m R R') :
    lookup m A R i d x → lookup m A' R' i d x :=
  some_up b fun _ => lookupRow_up a

theorem truth_up {e d : D} (a : sub m A A') (b : sub m R R') :
    truth m A R e d → truth m A' R' e d :=
  some_up b fun _ => truthRow_up a

theorem here_up (a : sub m A A') : here m A r → here m A' r :=
  some_up a fun _ => some_up a fun _ => some_up a fun _ => some_up a fun _ =>
    And.imp (lookupRow_up a) id

theorem there_up (a : sub m A A') (b : sub m R R') : there m A R r → there m A' R' r :=
  some_up a fun _ => some_up a fun _ => some_up a fun _ => some_up a fun _ =>
    some_up a fun _ => some_up a fun _ =>
      And.imp (lookupRow_up a) (And.imp id (And.imp id (lookup_up a b)))

theorem instruction_up {k : Nat} {K K' : D → D → D → Prop} (a : sub m A A')
    (step : ∀ i j d, K i j d → K' i j d) :
    instruction m k A r K → instruction m k A' r K' :=
  some_up a fun _ => some_up a fun i => some_up a fun j => some_up a fun d =>
    And.imp (truthRow_up a) (And.imp (tagged_up a) (step i j d))

theorem pushed_up {e y d : D} (a : sub m A A') (b : sub m R R') :
    pushed m A R e y d → pushed m A' R' e y d :=
  some_up a fun _ => And.imp id (truth_up a b)

theorem pos_up (a : sub m A A') (b : sub m R R') : posRow m A R r → posRow m A' R' r :=
  instruction_up a fun _ _ _ => some_up a fun _ => some_up a fun _ =>
    And.imp (lookup_up a b) (And.imp (lookup_up a b) id)

theorem neg_up (a : sub m A A') (b : sub m R R') : negRow m A R r → negRow m A' R' r :=
  instruction_up a fun _ _ _ => some_up a fun _ => some_up a fun _ =>
    And.imp (lookup_up a b) (And.imp (lookup_up a b) id)

theorem and_up (a : sub m A A') (b : sub m R R') : andRow m A R r → andRow m A' R' r :=
  instruction_up a fun _ _ _ => And.imp (truth_up a b) (truth_up a b)

theorem or_up (a : sub m A A') (b : sub m R R') : orRow m A R r → orRow m A' R' r :=
  instruction_up a fun _ _ _ => Or.imp (truth_up a b) (truth_up a b)

theorem all_up (a : sub m A A') (b : sub m R R') : allRow m A R r → allRow m A' R' r :=
  instruction_up a fun _ _ _ => some_up a fun _ =>
    And.imp (lookup_up a b) (fun old y hy => pushed_up a b (old y hy))

theorem ex_up (a : sub m A A') (b : sub m R R') : exRow m A R r → exRow m A' R' r :=
  instruction_up a fun _ _ _ => some_up a fun x =>
    And.imp (lookup_up a b) (some_up (subset_id m x) fun _ => pushed_up a b)

theorem check_up (a : sub m A A') (b : sub m R R') :
    check m A R r → check m A' R' r :=
  Or.imp (here_up a) (Or.imp (there_up a b)
    (Or.imp (pos_up a b) (Or.imp (neg_up a b)
      (Or.imp (and_up a b) (Or.imp (or_up a b)
        (Or.imp (all_up a b) (ex_up a b)))))))

theorem book_enlarge (a : sub m A A') (h : book m A R) : book m A' R :=
  fun r hr => check_up a (subset_id m R) (h r hr)

variable {W Z R₀ : D}

/-- Z 可以取 ⋃⋃W，或两次上包公理给出的更大集合。 -/
def covers (m : D → D → Prop) (W Z : D) :=
  ∀ Y, m Y W → ∀ X, m X Y → sub m X Z

def selected (m : D → D → Prop) (W r : D) :=
  ∃ Y, m Y W ∧ ∃ A, m A Y ∧ ∃ R, m R Y ∧ book m A R ∧ m r R

def filtered (m : D → D → Prop) (W Z R₀ : D) :=
  ∀ r, m r R₀ ↔ m r Z ∧ selected m W r

theorem keep_table {Y : D} (u : covers m W Z) (s : filtered m W Z R₀)
    (y : m Y W) (a : m A Y) (b : m R Y) (h : book m A R) :
    sub m R R₀ :=
  fun r hr => (s r).mpr ⟨u Y y R b r hr, Y, y, A, a, R, b, h, hr⟩

/-- 只有来自某张合格表的行能通过筛选。该表的每一个子引用仍可用。 -/
theorem join_books (u : covers m W Z) (s : filtered m W Z R₀) : book m Z R₀ := by
  intro r hr
  obtain ⟨_, Y, y, A₁, a, R₁, b, h, hr₁⟩ := (s r).mp hr
  exact check_up (u Y y A₁ a) (keep_table u s y a b h) (h r hr₁)

theorem keep_pack {Y e x a : D} (u : covers m W Z) (s : filtered m W Z R₀)
    (y : m Y W) (p : pack m e x a Y) :
    someIn m Z (fun v => ordered m v x a ∧ truth m Z R₀ e v) := by
  obtain ⟨A₁, ha, R₁, hb, v, hv, hvx, h, t⟩ := p
  exact ⟨v, u Y y A₁ ha v hv, hvx, truth_up (u Y y A₁ ha) (keep_table u s y ha hb h) t⟩

theorem simultaneous {X e a : D}
    (u : covers m W Z) (s : filtered m W Z R₀)
    (p : ∀ x, m x X → ∃ Y, m Y W ∧ pack m e x a Y) :
    book m Z R₀ ∧ ∀ x, m x X → someIn m Z (fun v => ordered m v x a ∧ truth m Z R₀ e v) := by
  refine ⟨join_books u s, ?_⟩
  intro x hx
  obtain ⟨_, y, h⟩ := p x hx
  exact keep_pack u s y h

end SetLogic.Seven.Graph

end

section
/-! 在任意抽象模型内逐项读取七项。只使用模型中的成员和互含。 -/

namespace SetLogic.Seven
open Graph
variable {D : Type} (M : Model D)

/-- 按顺序读取 L⋆，不附加 Ext 或模型的外部良基性。 -/
def Valid : Prop := ∀ e, e ∈ table → TrueIn M e.val

namespace Valid
variable {M} (v : Valid M)
include v

theorem upper_pair (x y : D) :
    ∃ z, M.mem x z ∧ M.mem y z := by
  have h : TrueIn M pair := v ⟨pair, .pairAx⟩ (List.mem_cons_self ..)
  simp only [TrueIn, pair, Sat] at h
  exact h x y

theorem upper_union (x : D) :
    ∃ z, ∀ t, M.mem t x → sub M.mem t z := by
  have h : TrueIn M unionAx := v ⟨unionAx, .union⟩ (List.mem_cons.mpr (.inr (List.mem_cons_self ..)))
  simp only [TrueIn, unionAx, Sat, sat_ball] at h
  exact h x

theorem filter_rows (W Z : D) : ∃ R, filtered M.mem W Z R := by
  have h := v (sepEntry sRow) (by unfold table; simp only [List.mem_cons, or_true, true_or])
  change TrueIn M (close (separate sRow.form)) at h
  have a := (sat_close M _).mp h (cons W Fin.elim0)
  simp only [separate, Sat, sat_ball, sat_imp, sat_ren, sat_sRow] at a
  obtain ⟨R, p, q⟩ := a Z
  exact ⟨R, fun r => ⟨p r, fun e => q r e.1 e.2⟩⟩

theorem filter_pack (W e a X : D) :
    ∃ Z, ∀ x, M.mem x Z ↔ M.mem x X ∧ ∃ Y, M.mem Y W ∧ Graph.pack M.mem e x a Y := by
  have h := v (sepEntry sPack) (by unfold table; simp only [List.mem_cons, or_true, true_or])
  change TrueIn M (close (separate sPack.form)) at h
  have g := (sat_close M _).mp h (cons W (cons e (cons a Fin.elim0)))
  simp only [separate, Sat, sat_ball, sat_imp, sat_ren, sat_sPack] at g
  obtain ⟨Z, p, q⟩ := g X
  exact ⟨Z, fun x => ⟨p x, fun t => q x t.1 t.2⟩⟩

theorem exact_pair (x y : D) :
    ∃ z, Graph.exactPair M.mem z x y := by
  obtain ⟨U, hx, hy⟩ := v.upper_pair x y
  have h := v (sepEntry sPair) (by unfold table; simp only [List.mem_cons, or_true, true_or])
  change TrueIn M (close (separate sPair.form)) at h
  have g := (sat_close M _).mp h (cons x (cons y Fin.elim0))
  simp only [separate, Sat, sat_ball, sat_imp, sat_ren, sat_sPair] at g
  obtain ⟨z, into, ofmem⟩ := g U
  refine ⟨z, ofmem x hx (.inl ?_), ofmem y hy (.inr ?_), fun r hr => (into r hr).2⟩
  · exact ⟨subset_id _ x, subset_id _ x⟩
  · exact ⟨subset_id _ y, subset_id _ y⟩

theorem exact_union (X : D) : ∃ Z, ∀ x, M.mem x Z ↔ ∃ u, M.mem u X ∧ M.mem x u := by
  obtain ⟨U, upper⟩ := v.upper_union X
  have h := v (sepEntry sUnion) (by unfold table; simp only [List.mem_cons, or_true, true_or])
  change TrueIn M (close (separate sUnion.form)) at h
  have g := (sat_close M _).mp h (cons X Fin.elim0)
  simp only [separate, Sat, sat_ball, sat_imp, sat_ren, sat_sUnion] at g
  obtain ⟨Z, into, ofmem⟩ := g U
  refine ⟨Z, fun x => ⟨fun h => (into x h).2, ?_⟩⟩
  rintro ⟨u, a, b⟩
  exact ofmem x (upper u a x b) ⟨u, a, b⟩

theorem col (p X : D) (h : ∀ x, M.mem x X → ∃ Y, Graph.audit M.mem Y x p) :
    ∃ W, ∀ x, M.mem x X → ∃ Y, M.mem Y W ∧ Graph.audit M.mem Y x p := by
  have k := v colEntry (by unfold table; simp only [List.mem_cons, or_true, true_or])
  change TrueIn M (close (collect C)) at k
  have g := (sat_close M _).mp k (cons p Fin.elim0)
  simp only [collect, Sat, sat_ball, sat_imp, sat_bex, sat_ren, sat_C] at g
  exact g X h

theorem cover_and_filter (W : D) :
    ∃ Z R, covers M.mem W Z ∧ filtered M.mem W Z R := by
  obtain ⟨U, u⟩ := v.upper_union W
  obtain ⟨Z, z⟩ := v.upper_union U
  obtain ⟨R, r⟩ := v.filter_rows W Z
  exact ⟨Z, R, fun Y y A a => z A (u Y y A a), r⟩

/-- 对整个实到 W 中任意合格包，同时保留所有根行，允许 W 混入无用项。 -/
theorem merge_all (W X e a : D)
    (h : ∀ x, M.mem x X → ∃ Y, M.mem Y W ∧ Graph.pack M.mem e x a Y) :
    ∃ Z R, Graph.book M.mem Z R ∧ ∀ x, M.mem x X →
      someIn M.mem Z (fun w => Graph.ordered M.mem w x a ∧ Graph.truth M.mem Z R e w) := by
  obtain ⟨Z, R, u, s⟩ := v.cover_and_filter W
  exact ⟨Z, R, simultaneous u s h⟩

end Valid

theorem valid_of_KP {M : Model D} (h : Models M KP) : Valid M :=
  fun c _ => h c.property

end SetLogic.Seven

end
