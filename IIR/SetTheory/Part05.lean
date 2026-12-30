import IIR.SetTheory.Part04

set_option autoImplicit false

section
/-! 任意模型内的实收。用同一张表的上界构造有界包，允许任意内部码。 -/

namespace SetLogic.Seven
variable {D : Type}

namespace Graph
variable (m : D → D → Prop)

/-- 有表实际给出一笔查址或一笔真值。 -/
def readAt (i d x : D) : Prop := ∃ A R, book m A R ∧ lookup m A R i d x
def proved (e d : D) : Prop := ∃ A R, book m A R ∧ truth m A R e d

def answer (e x a : D) : Prop := ∃ v, ordered m v x a ∧ proved m e v
def reply (e y x a : D) : Prop :=
  ∃ v w, ordered m v x a ∧ ordered m w y v ∧ proved m e w

def ticket (e x a Y : D) : Prop :=
  someIn m Y fun y => someIn m Y fun A => someIn m Y fun R =>
    someIn m A fun v => someIn m A fun w =>
      ordered m v x a ∧ ordered m w y v ∧ book m A R ∧ truth m A R e w

variable {m} {e x a Y d : D}

theorem proved.empty_witness (h : proved m e d) : ∃ z, empty m z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ht, _⟩ := h
  obtain ⟨z, _, _, z0⟩ := ht
  exact ⟨z, z0⟩

theorem pack.answer (h : pack m e x a Y) : answer m e x a := by
  obtain ⟨A, _, R, _, v, _, hv, b, t⟩ := h
  exact ⟨v, hv, A, R, b, t⟩

theorem ticket.reply (h : ticket m e x a Y) : ∃ y, m y Y ∧ reply m e y x a := by
  obtain ⟨y, hy, A, _, R, _, v, _, w, _, hv, hw, b, t⟩ := h
  exact ⟨y, hy, v, w, hv, hw, A, R, b, t⟩

/-- 若输入为空，它本身是零标签。否则由一次实收的行内标签取到零。 -/
theorem input_empty_tag {X : D} (h : ∀ x, m x X → ∃ e d, proved m e d) :
    ∃ z, empty m z := by
  by_cases l : ∃ x, m x X
  · obtain ⟨x, hx⟩ := l
    obtain ⟨_, _, p⟩ := h x hx
    exact p.empty_witness
  · exact ⟨X, fun x hx => l ⟨x, hx⟩⟩

end Graph
open Graph

namespace Valid
variable {M : Model D} (v : Valid M)
include v

theorem singleton (x : D) : ∃ z, Graph.single M.mem z x := by
  obtain ⟨z, hz, _, hs⟩ := v.exact_pair x x
  exact ⟨z, hz, fun u hu => (hs u hu).elim id id⟩

theorem make_ordered (x y : D) : ∃ z, Graph.ordered M.mem z x y := by
  obtain ⟨p, hp⟩ := v.singleton x
  obtain ⟨q, hq⟩ := v.exact_pair x y
  obtain ⟨z, hz⟩ := v.exact_pair p q
  exact ⟨z, p, hz.1, q, hz.2.1, hp, hq, hz⟩

theorem put (A x : D) : ∃ B, sub M.mem A B ∧ M.mem x B := by
  obtain ⟨s, hs⟩ := v.singleton x
  obtain ⟨p, ha, hp⟩ := v.upper_pair A s
  obtain ⟨B, hb⟩ := v.upper_union p
  exact ⟨B, hb A ha, hb s hp x hs.1⟩

theorem package {e x a : D} (h : answer M.mem e x a) :
    ∃ Y, Graph.pack M.mem e x a Y := by
  obtain ⟨w, hw, A, R, b, t⟩ := h
  obtain ⟨B, j, k⟩ := v.put A w
  obtain ⟨Y, y, u⟩ := v.upper_pair B R
  exact ⟨Y, B, y, R, u, w, k, hw, book_enlarge j b, truth_up j (subset_id _ R) t⟩

theorem present {e y x a : D} (h : reply M.mem e y x a) :
    ∃ Y, ticket M.mem e x a Y := by
  obtain ⟨u, w, hu, hw, A, R, b, t⟩ := h
  obtain ⟨B, j, ku⟩ := v.put A u
  obtain ⟨C, k, kw⟩ := v.put B w
  obtain ⟨Y, cy, ry⟩ := v.upper_pair C R
  obtain ⟨Z, i, hy⟩ := v.put Y y
  have m : sub M.mem A C := fun a h => k _ (j a h)
  exact ⟨Z, y, hy, C, i _ cy, R, i _ ry, u, k _ ku, w, kw, hu, hw, book_enlarge m b,
    truth_up m (subset_id _ R) t⟩

end Valid
end SetLogic.Seven

end

section
/-! 在互含同余下拆包。只在语义中使用代换，不向 L⋆ 增加公理。 -/

namespace SetLogic.Seven.Graph
variable {D : Type} {m : D → D → Prop}
variable {e f x y i j p q d a b u r R A Y z s : D}

theorem ordered.unpack_intro {K : D → D → Prop} (h : ordered m p x y) (k : K x y) :
    unpack m p K := by
  obtain ⟨u, hu, v, hv, u', v', p'⟩ := h
  exact ⟨u, hu, x, u'.1, v, hv, y, v'.2.1, ⟨u, hu, v, hv, u', v', p'⟩, k⟩

theorem unpack.elim_pair {K : D → D → Prop} (h : unpack m p K)
    (hp : ordered m p x y) : ∃ x' y', same m x' x ∧ same m y' y ∧ K x' y' := by
  obtain ⟨_, _, x', _, _, _, y', _, h', k⟩ := h
  have g := ordered_unique h' hp
  exact ⟨x', y', g.1, g.2, k⟩

variable (E : LeftSubst m)
include E

theorem lookupRow_congr (h : lookupRow m A r i d x)
    (hi : same m i j) (hd : same m d a) (hx : same m x y) : lookupRow m A r j a y := by
  obtain ⟨t, ht, q, hq, s, hs, e, g, f, l⟩ := h
  exact ⟨t, ht, q, hq, s, hs, e, g, ordered_congr E f (.refl _ _) hi (.refl _ _),
    ordered_congr E l (.refl _ _) hd hx⟩

theorem truthRow_congr (h : truthRow m A r e d)
    (he : same m e f) (hd : same m d a) : truthRow m A r f a := by
  obtain ⟨t, ht, q, hq, e, g, l⟩ := h
  exact ⟨t, ht, q, hq, e, g, ordered_congr E l (.refl _ _) he hd⟩

theorem lookup_congr (h : lookup m A R i d x)
    (hi : same m i j) (hd : same m d a) (hx : same m x y) : lookup m A R j a y := by
  obtain ⟨r, hr, hw⟩ := h
  exact ⟨r, hr, lookupRow_congr E hw hi hd hx⟩

theorem truth_congr (h : truth m A R e d)
    (he : same m e f) (hd : same m d a) : truth m A R f a := by
  obtain ⟨r, hr, hw⟩ := h
  exact ⟨r, hr, truthRow_congr E hw he hd⟩

theorem readAt_congr (h : readAt m i d x)
    (hi : same m i j) (hd : same m d a) (hx : same m x y) : readAt m j a y := by
  obtain ⟨A, R, g, h⟩ := h
  exact ⟨A, R, g, lookup_congr E h hi hd hx⟩

theorem proved_congr (h : proved m e d)
    (he : same m e f) (hd : same m d a) : proved m f a := by
  obtain ⟨A, R, g, h⟩ := h
  exact ⟨A, R, g, truth_congr E h he hd⟩

theorem pack_congr (h : pack m e x a Y) (he : same m e f) (ha : same m a b) :
    pack m f x b Y := by
  obtain ⟨A, hA, R, hR, v, hv, p, g, t⟩ := h
  exact ⟨A, hA, R, hR, v, hv, ordered_congr E p (.refl _ _) (.refl _ _) ha, g,
    truth_congr E t he (.refl _ _)⟩

theorem ticket_congr (h : ticket m e x a Y) (he : same m e f) (ha : same m a b) :
    ticket m f x b Y := by
  obtain ⟨y, hy, A, hA, R, hR, v, hv, w, hw, p, q, g, t⟩ := h
  exact ⟨y, hy, A, hA, R, hR, v, hv, w, hw, ordered_congr E p (.refl _ _) (.refl _ _) ha,
    q, g, truth_congr E t he (.refl _ _)⟩

theorem primary_audit (hz : empty m z) (hq : ordered m q e a) (hp : ordered m p z q) :
    audit m Y x p ↔ ticket m e x a Y := by
  constructor
  · rintro (h | h)
    · obtain ⟨_, _, _, eq, _, g⟩ := h.elim_pair hp
      obtain ⟨_, _, ee, ea, k⟩ := g.elim_pair
        (ordered_congr E hq eq.symm (.refl _ _) (.refl _ _))
      exact ticket_congr E k ee ea
    · obtain ⟨_, _, ez, _, ⟨u, hu, _⟩, _⟩ := h.elim_pair hp
      exact (hz u (ez.1 u hu)).elim
  · intro h
    exact .inl (hp.unpack_intro ⟨hz, hq.unpack_intro h⟩)

theorem secondary_audit (hz : empty m z) (hs : single m s z) (hu : ordered m u f a)
    (hq : ordered m q e u) (hp : ordered m p s q) :
    audit m Y x p ↔ pack m e x a Y ∨ pack m f x a Y := by
  constructor
  · rintro (h | h)
    · obtain ⟨_, _, es, _, g, _⟩ := h.elim_pair hp
      exact (g z (es.2 z hs.1)).elim
    · obtain ⟨_, _, _, eq, _, g⟩ := h.elim_pair hp
      obtain ⟨_, _, ee, eu, k⟩ := g.elim_pair
        (ordered_congr E hq eq.symm (.refl _ _) (.refl _ _))
      obtain ⟨_, _, ef, ea, pp⟩ := k.elim_pair
        (ordered_congr E hu eu.symm (.refl _ _) (.refl _ _))
      exact pp.imp (fun l => pack_congr E l ee ea) (fun l => pack_congr E l ef ea)
  · intro h
    exact .inr (hp.unpack_intro ⟨⟨z, hs.1, hz, hs⟩, hq.unpack_intro (hu.unpack_intro h)⟩)

end SetLogic.Seven.Graph

end

section
/-! 七项表的合表、互补分离和收集。e 和 f 在整个模型上量化，不检查语法证书。 -/

namespace SetLogic.Seven.Valid
open Graph
variable {D : Type} {M : Model D} (v : Valid M) (E : LeftSubst M.mem)
include v E

theorem joint_packages (X e f a : D)
    (h : ∀ x, M.mem x X → answer M.mem e x a ∨ answer M.mem f x a) :
    ∃ W, ∀ x, M.mem x X → ∃ Y, M.mem Y W ∧
        (Graph.pack M.mem e x a Y ∨ Graph.pack M.mem f x a Y) := by
  obtain ⟨z, hz⟩ := input_empty_tag (X := X) (m := M.mem) (by
    intro x hx
    rcases h x hx with ⟨w, _, g⟩ | ⟨w, _, g⟩
    · exact ⟨e, w, g⟩
    · exact ⟨f, w, g⟩)
  obtain ⟨s, hs⟩ := v.singleton z
  obtain ⟨u, hu⟩ := v.make_ordered f a
  obtain ⟨q, hq⟩ := v.make_ordered e u
  obtain ⟨p, hp⟩ := v.make_ordered s q
  have hit : ∀ x, M.mem x X → ∃ Y, Graph.audit M.mem Y x p := by
    intro x hx
    rcases h x hx with g | g
    · obtain ⟨Y, k⟩ := v.package g
      exact ⟨Y, (secondary_audit E hz hs hu hq hp).mpr (.inl k)⟩
    · obtain ⟨Y, k⟩ := v.package g
      exact ⟨Y, (secondary_audit E hz hs hu hq hp).mpr (.inr k)⟩
  obtain ⟨W, get⟩ := v.col p X hit
  refine ⟨W, fun x hx => ?_⟩
  obtain ⟨Y, yw, r⟩ := get x hx
  exact ⟨Y, yw, (secondary_audit E hz hs hu hq hp).mp r⟩

/-- 可在实际全称行中直接读取同一张表里的每个 y::a。 -/
theorem joint_answers (X e a : D) (h : ∀ x, M.mem x X → answer M.mem e x a) :
    ∃ Z R, Graph.book M.mem Z R ∧ ∀ x, M.mem x X →
      Graph.pushed M.mem Z R e x a := by
  obtain ⟨W, collect⟩ := v.joint_packages E X e e a (fun x hx => .inl (h x hx))
  apply v.merge_all W X e a
  intro x hx
  obtain ⟨Y, hw, k⟩ := collect x hx
  exact ⟨Y, hw, k.elim id id⟩

theorem complementary (X e f a : D)
    (exhaust : ∀ x, M.mem x X → answer M.mem e x a ∨ answer M.mem f x a)
    (exclusive : ∀ x, M.mem x X → answer M.mem e x a → answer M.mem f x a → False) :
    ∃ Z, ∀ x, M.mem x Z ↔ M.mem x X ∧ answer M.mem e x a := by
  obtain ⟨W, collect⟩ := v.joint_packages E X e f a exhaust
  obtain ⟨Z, get⟩ := v.filter_pack W e a X
  refine ⟨Z, fun x => (get x).trans ?_⟩
  constructor
  · rintro ⟨hx, _, _, g⟩
    exact ⟨hx, g.answer⟩
  · rintro ⟨hx, g⟩
    obtain ⟨Y, hw, p | q⟩ := collect x hx
    · exact ⟨hx, Y, hw, p⟩
    · exact (exclusive x hx g q.answer).elim

theorem collect_replies (X e a : D) (h : ∀ x, M.mem x X → ∃ y, reply M.mem e y x a) :
    ∃ B, ∀ x, M.mem x X → ∃ y, M.mem y B ∧ reply M.mem e y x a := by
  obtain ⟨z, hz⟩ := input_empty_tag (X := X) (m := M.mem) (by
    intro x hx
    obtain ⟨_, _, w, _, _, g⟩ := h x hx
    exact ⟨e, w, g⟩)
  obtain ⟨q, hq⟩ := v.make_ordered e a
  obtain ⟨p, hp⟩ := v.make_ordered z q
  have hit : ∀ x, M.mem x X → ∃ Y, Graph.audit M.mem Y x p := by
    intro x hx
    obtain ⟨_, g⟩ := h x hx
    obtain ⟨Y, k⟩ := v.present g
    exact ⟨Y, (primary_audit E hz hq hp).mpr k⟩
  obtain ⟨W, get⟩ := v.col p X hit
  obtain ⟨B, upper⟩ := v.upper_union W
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨Y, hw, hy⟩ := get x hx
  obtain ⟨y, hy, k⟩ := ((primary_audit E hz hq hp).mp hy).reply
  exact ⟨y, upper Y hw y hy, k⟩

end SetLogic.Seven.Valid

end

section
/-! 任意模型里的标签相异、查址行唯一解包及真假行互斥。 -/

namespace SetLogic.Seven.Graph
variable {D : Type} {m : D → D → Prop} {A B R e f x y z i j p q d a b u r : D}

theorem sub.refl (m : D → D → Prop) (x : D) : sub m x x := subset_id _ _

theorem sub.trans (h : sub m x y) (k : sub m y z) : sub m x z :=
  fun u t => k _ (h u t)

theorem single_injective (h : single m x i) (g : single m y j) (k : same m x y) :
    same m i j := g.2 i (k.1 _ h.1)

theorem tag_number {k l : Nat} (h : tag m k A x) (g : tag m l B y) (e : same m x y) :
    k = l := by
  induction k generalizing l x y with
  | zero =>
    cases l with
    | zero => rfl
    | succ l =>
      obtain ⟨i, _, hy, _⟩ := g
      exact (h i (e.2 i hy.1)).elim
  | succ k ih =>
    obtain ⟨i, _, hx, kx⟩ := h
    cases l with
    | zero => exact (g i (e.1 i hx.1)).elim
    | succ l =>
      obtain ⟨j, _, hy, ly⟩ := g
      exact congrArg Nat.succ (ih kx ly (single_injective hx hy e))

theorem tag.empty_root {k : Nat} (h : tag m k A x) : ∃ z, empty m z := by
  induction k generalizing x with
  | zero => exact ⟨x, h⟩
  | succ k ih =>
    obtain ⟨_, _, _, h⟩ := h
    exact ih h

theorem tagged_parts {k l : Nat} (h : tagged m k A e i j) (g : tagged m l B f a b)
    (w : same m e f) : k = l ∧ same m i a ∧ same m j b := by
  obtain ⟨_, _, _, _, t, u, r⟩ := h
  obtain ⟨_, _, _, _, s, v, q⟩ := g
  have pr := ordered_injective u v w
  exact ⟨tag_number t s pr.1, ordered_injective r q pr.2⟩

theorem lookup_parts (h : lookupRow m A r i d x) (g : lookupRow m B r j a y) :
    same m i j ∧ same m d a ∧ same m x y := by
  obtain ⟨_, _, _, _, _, _, _, u, v, w⟩ := h
  obtain ⟨_, _, _, _, _, _, _, p, q, s⟩ := g
  have i := ordered_injective v q (ordered_unique u p).2
  exact ⟨i.1, ordered_injective w s i.2⟩

theorem no_lookup_truth (h : lookupRow m A r i d x) (g : truthRow m B r e a) : False := by
  obtain ⟨_, _, _, _, _, _, z, k, _⟩ := h
  obtain ⟨_, _, _, _, one, j, _⟩ := g
  exact Nat.noConfusion (tag_number z one (ordered_unique k j).1)

theorem truth_parts (h : truthRow m A r e d) (g : truthRow m B r f a) :
    same m e f ∧ same m d a := (tagged_parts h g (.refl _ _)).2

variable (E : LeftSubst m)
include E

theorem tagged_row {k : Nat} (h : tagged m k A r i j) (hr : same m r p) :
    tagged m k A p i j := by
  obtain ⟨t, ht, q, hq, tt, u, v⟩ := h
  exact ⟨t, ht, q, hq, tt, ordered_congr E u hr (.refl _ _) (.refl _ _), v⟩

theorem lookup_row (h : lookupRow m A r i d x) (hr : same m r p) :
    lookupRow m A p i d x := by
  obtain ⟨t, ht, q, hq, s, hs, tt, u, v⟩ := h
  exact ⟨t, ht, q, hq, s, hs, tt, ordered_congr E u hr (.refl _ _) (.refl _ _), v⟩

theorem answer_congr (h : answer m e x a)
    (he : same m e f) (hx : same m x y) (ha : same m a b) : answer m f y b := by
  obtain ⟨w, p, h⟩ := h
  exact ⟨w, ordered_congr E p (.refl _ _) hx ha, proved_congr E h he (.refl _ _)⟩

end SetLogic.Seven.Graph

end

section
/-! 并入两张实表并接一条新行。有限参数逐个加入，不把模型当成良基域。 -/

namespace SetLogic.Seven.Valid
open Graph
variable {D : Type} {M : Model D} (v : Valid M) {A B R S r z : D}
include v

theorem join_two (h : Graph.book M.mem A R) (g : Graph.book M.mem B S) :
    ∃ Z T, Graph.book M.mem Z T ∧ sub M.mem A Z ∧ sub M.mem R T ∧
      sub M.mem B Z ∧ sub M.mem S T := by
  obtain ⟨u, ha, hr⟩ := v.upper_pair A R
  obtain ⟨w, hb, hs⟩ := v.upper_pair B S
  obtain ⟨W, hu, hw⟩ := v.upper_pair u w
  obtain ⟨Z, T, k, p⟩ := v.cover_and_filter W
  exact ⟨Z, T, join_books k p, k u hu A ha, keep_table k p hu ha hr h,
    k w hw B hb, keep_table k p hw hb hs g⟩

theorem add_row (h : Graph.book M.mem A R)
    (k : ∀ x, same M.mem r x → Graph.check M.mem A R x) :
    ∃ T, Graph.book M.mem A T ∧ M.mem r T := by
  obtain ⟨s, hs⟩ := v.singleton r
  obtain ⟨p, hr, h₀, hp⟩ := v.exact_pair R s
  obtain ⟨T, hu⟩ := v.exact_union p
  have b : sub M.mem R T := fun x hx => (hu x).mpr ⟨R, hr, hx⟩
  refine ⟨T, ?_, (hu r).mpr ⟨s, h₀, hs.1⟩⟩
  intro x hx
  apply check_up (.refl _ _) b
  obtain ⟨t, ht, m⟩ := (hu x).mp hx
  rcases hp t ht with e | e
  · exact h x (e.1 x m)
  · exact k x (hs.2 x (e.1 x m)).symm

/-- 外部有限清单，只作构造证明的参数。 -/
theorem put_list (A : D) (xs : List D) :
    ∃ B, sub M.mem A B ∧ ∀ x, x ∈ xs → M.mem x B := by
  induction xs with
  | nil => exact ⟨A, .refl _ _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨B, b, k⟩ := ih
    obtain ⟨C, c, hx⟩ := v.put B x
    refine ⟨C, b.trans c, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | e
    · exact hx
    · exact c y (k y e)

theorem make_lookup (A i d x : D) (zero : Graph.empty M.mem z) :
    ∃ B r, sub M.mem A B ∧ Graph.lookupRow M.mem B r i d x := by
  obtain ⟨s, hs⟩ := v.make_ordered d x
  obtain ⟨q, hq⟩ := v.make_ordered i s
  obtain ⟨r, hr⟩ := v.make_ordered z q
  obtain ⟨B, b, k⟩ := v.put_list A [z,q,s]
  exact ⟨B, r, b, z, k z (by simp), q, k q (by simp), s, k s (by simp), zero, hr, hq, hs⟩

theorem make_truth (A e d : D) (zero : Graph.empty M.mem z) :
    ∃ B r, sub M.mem A B ∧ Graph.truthRow M.mem B r e d := by
  obtain ⟨t, ht⟩ := v.singleton z
  obtain ⟨q, hq⟩ := v.make_ordered e d
  obtain ⟨r, hr⟩ := v.make_ordered t q
  obtain ⟨B, b, k⟩ := v.put_list A [z,t,q]
  exact ⟨B, r, b, t, k t (by simp), q, k q (by simp),
    ⟨z, k z (by simp), ht, zero⟩, hr, hq⟩

end SetLogic.Seven.Valid

end

section
/-! 两条变量读址等式。变量既允许空标签也允许任意内部对象的单元素集。 -/

namespace SetLogic.Seven
variable {D : Type}

namespace Graph
variable {m : D → D → Prop} {A R r i d x k b a : D}

theorem instruction.get {n : Nat} {K : D → D → D → Prop}
    (h : instruction m n A r K) : ∃ e d, truthRow m A r e d := by
  obtain ⟨e, _, _, _, _, _, d, _, g, _⟩ := h
  exact ⟨e, d, g⟩

theorem checked_lookup (p : check m A R r) (u : lookupRow m A r i d x) :
    here m A r ∨ there m A R r := by
  have f : (∃ e d, truthRow m A r e d) → here m A r ∨ there m A R r := by
    rintro ⟨_, _, g⟩
    exact (no_lookup_truth u g).elim
  rcases p with h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr h
  · exact f (instruction.get h)
  · exact f (instruction.get h)
  · exact f (instruction.get h)
  · exact f (instruction.get h)
  · exact f (instruction.get h)
  · exact f (instruction.get h)

theorem readAt.zero (h : readAt m i d x) (hz : empty m i) (pd : ordered m d b a) :
    same m x b := by
  obtain ⟨_, _, g, r, hr, u⟩ := h
  rcases checked_lookup (g r hr) u with l | l
  · obtain ⟨_, _, _, _, _, _, _, _, l, _, w⟩ := l
    have h := lookup_parts u l
    exact h.2.2.trans (ordered_injective w pd h.2.1.symm).1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, l, t, _⟩ := l
    exact (hz _ ((lookup_parts u l).1.2 _ t.1)).elim

theorem readAt.step (E : LeftSubst m) (h : readAt m k d x) (hs : single m k i)
    (pd : ordered m d b a) : readAt m i a x := by
  obtain ⟨A, R, g, r, hr, u⟩ := h
  rcases checked_lookup (g r hr) u with l | l
  · obtain ⟨_, _, _, _, _, _, _, _, l, e, _⟩ := l
    exact (e _ ((lookup_parts u l).1.1 _ hs.1)).elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, l, t, w, s⟩ := l
    have h := lookup_parts l u
    exact readAt_congr E ⟨A, R, g, s⟩ (single_injective t hs h.1)
      (ordered_injective w pd h.2.1).2 h.2.2

end Graph
open Graph

namespace Valid
variable {M : Model D} (v : Valid M) (E : LeftSubst M.mem) {i d x k b a : D}
include v E

theorem lookup_zero (hz : Graph.empty M.mem i) (pd : Graph.ordered M.mem d b a) :
    readAt M.mem i d x ↔ same M.mem x b := by
  refine ⟨fun h => h.zero hz pd, fun hx => ?_⟩
  obtain ⟨A, r, _, lr⟩ := v.make_lookup i i d b hz
  obtain ⟨B, j, w⟩ := v.put_list A [i,d,b,a]
  have l := lookupRow_up j lr
  have g : Graph.book M.mem B i := fun z zi => (hz z zi).elim
  obtain ⟨T, bt, ht⟩ := v.add_row (r := r) g (by
    intro r' h
    exact .inl ⟨i, w i (by simp), d, w d (by simp), b, w b (by simp), a, w a (by simp),
      lookup_row E l h, hz, pd⟩)
  exact ⟨B, T, bt, r, ht, lookupRow_congr E l (.refl _ _) (.refl _ _) hx.symm⟩

theorem lookup_next (hs : Graph.single M.mem k i) (pd : Graph.ordered M.mem d b a) :
    readAt M.mem k d x ↔ readAt M.mem i a x := by
  refine ⟨fun h => h.step E hs pd, fun h => ?_⟩
  obtain ⟨A, R, g, s⟩ := h
  have h' := s
  obtain ⟨_, _, z, _, _, _, _, _, hz, _⟩ := h'
  obtain ⟨C, r, j, lr⟩ := v.make_lookup A k d x hz
  obtain ⟨B, f, w⟩ := v.put_list C [k,i,d,x,b,a]
  have l := lookupRow_up f lr
  have b' := j.trans f
  obtain ⟨T, bt, ht⟩ := v.add_row (r := r) (book_enlarge b' g) (by
    intro r' h
    exact .inr (.inl ⟨k, w k (by simp), i, w i (by simp), d, w d (by simp),
      x, w x (by simp), b, w b (by simp), a, w a (by simp), lookup_row E l h, hs, pd,
      lookup_up b' (.refl _ _) s⟩))
  exact ⟨B, T, bt, r, ht, l⟩

end Valid
end SetLogic.Seven

end

section
/-! 六条真值等式的右端。ready 在指定表内核实，effect 让每个引用自带实表。 -/

namespace SetLogic.Seven.Graph
variable {D : Type} (m : D → D → Prop)

def effect (i j d : D) : Nat → Prop
  | 0 => ∃ x y, readAt m i d x ∧ readAt m j d y ∧ m x y
  | 1 => ∃ x y, readAt m i d x ∧ readAt m j d y ∧ ¬m x y
  | 2 => proved m i d ∧ proved m j d
  | 3 => proved m i d ∨ proved m j d
  | 4 => ∃ b, readAt m i d b ∧ ∀ y, m y b → answer m j y d
  | 5 => ∃ b, readAt m i d b ∧ ∃ y, m y b ∧ answer m j y d
  | _ + 6 => False

def ready (A R i j d : D) : Nat → Prop
  | 0 => someIn m A fun x => someIn m A fun y =>
    lookup m A R i d x ∧ lookup m A R j d y ∧ m x y
  | 1 => someIn m A fun x => someIn m A fun y =>
    lookup m A R i d x ∧ lookup m A R j d y ∧ ¬m x y
  | 2 => truth m A R i d ∧ truth m A R j d
  | 3 => truth m A R i d ∨ truth m A R j d
  | 4 => someIn m A fun b => lookup m A R i d b ∧ allIn m b (fun y => pushed m A R j y d)
  | 5 => someIn m A fun b => lookup m A R i d b ∧ someIn m b (fun y => pushed m A R j y d)
  | _ + 6 => False

variable {m} {A B R S i j e f d a x y r : D} {k : Nat}

theorem ready_up (h : sub m A B) (g : sub m R S) (w : ready m A R i j d k) :
    ready m B S i j d k := by
  match k with
  | 0 | 1 =>
    obtain ⟨x, hx, y, hy, l, r, p⟩ := w
    exact ⟨x, h _ hx, y, h _ hy, lookup_up h g l, lookup_up h g r, p⟩
  | 2 => exact ⟨truth_up h g w.1, truth_up h g w.2⟩
  | 3 => exact Or.imp (truth_up h g) (truth_up h g) w
  | 4 =>
    obtain ⟨b, hb, l, p⟩ := w
    exact ⟨b, h _ hb, lookup_up h g l, fun y hy => pushed_up h g (p y hy)⟩
  | 5 =>
    obtain ⟨b, hb, l, y, hy, p⟩ := w
    exact ⟨b, h _ hb, lookup_up h g l, y, hy, pushed_up h g p⟩
  | _ + 6 => exact w

theorem pushed.answer (g : book m A R) (h : pushed m A R j y d) : answer m j y d := by
  obtain ⟨v, _, p, t⟩ := h
  exact ⟨v, p, A, R, g, t⟩

theorem ready.effect (g : book m A R) (w : ready m A R i j d k) : effect m i j d k := by
  match k with
  | 0 | 1 =>
    obtain ⟨x, _, y, _, l, r, p⟩ := w
    exact ⟨x, y, ⟨A, R, g, l⟩, ⟨A, R, g, r⟩, p⟩
  | 2 => exact ⟨⟨A, R, g, w.1⟩, ⟨A, R, g, w.2⟩⟩
  | 3 => exact Or.imp (fun l => ⟨A, R, g, l⟩) (fun r => ⟨A, R, g, r⟩) w
  | 4 =>
    obtain ⟨b, _, l, p⟩ := w
    exact ⟨b, ⟨A, R, g, l⟩, fun y hy => (p y hy).answer g⟩
  | 5 =>
    obtain ⟨b, _, l, y, hy, p⟩ := w
    exact ⟨b, ⟨A, R, g, l⟩, y, hy, p.answer g⟩
  | _ + 6 => exact w

theorem effect_congr (E : LeftSubst m) (h : effect m i j d k)
    (he : same m i e) (hf : same m j f) (hd : same m d a) : effect m e f a k := by
  match k with
  | 0 | 1 =>
    obtain ⟨x, y, l, r, p⟩ := h
    exact ⟨x, y, readAt_congr E l he hd (.refl _ _), readAt_congr E r hf hd (.refl _ _), p⟩
  | 2 => exact ⟨proved_congr E h.1 he hd, proved_congr E h.2 hf hd⟩
  | 3 => exact Or.imp (fun l => proved_congr E l he hd) (fun r => proved_congr E r hf hd) h
  | 4 =>
    obtain ⟨b, l, p⟩ := h
    exact ⟨b, readAt_congr E l he hd (.refl _ _),
      fun y hy => answer_congr E (p y hy) hf (.refl _ _) hd⟩
  | 5 =>
    obtain ⟨b, l, y, hy, p⟩ := h
    exact ⟨b, readAt_congr E l he hd (.refl _ _), y, hy, answer_congr E p hf (.refl _ _) hd⟩
  | _ + 6 => exact h

end SetLogic.Seven.Graph

end

section
/-! 从任意合格真值行直接读出右端。内部码无须来自标准语法树。 -/

namespace SetLogic.Seven.Graph
variable {D : Type} {m : D → D → Prop}
variable {A B R i j e d r : D} {k : Nat}

theorem read_instruction (p : check m A R r) (u : truthRow m A r e d) :
    ∃ k e i j d, truthRow m A r e d ∧ tagged m k A e i j ∧ ready m A R i j d k := by
  rcases p with h | h | h | h | h | h | h | h
  · obtain ⟨_, _, _, _, _, _, _, _, l, _⟩ := h
    exact (no_lookup_truth l u).elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, l, _⟩ := h
    exact (no_lookup_truth l u).elim
  · obtain ⟨e, _, i, _, j, _, d, _, t, op, z⟩ := h
    exact ⟨0, e, i, j, d, t, op, z⟩
  · obtain ⟨e, _, i, _, j, _, d, _, t, op, z⟩ := h
    exact ⟨1, e, i, j, d, t, op, z⟩
  · obtain ⟨e, _, i, _, j, _, d, _, t, op, z⟩ := h
    exact ⟨2, e, i, j, d, t, op, z⟩
  · obtain ⟨e, _, i, _, j, _, d, _, t, op, z⟩ := h
    exact ⟨3, e, i, j, d, t, op, z⟩
  · obtain ⟨e, _, i, _, j, _, d, _, t, op, z⟩ := h
    exact ⟨4, e, i, j, d, t, op, z⟩
  · obtain ⟨e, _, i, _, j, _, d, _, t, op, z⟩ := h
    exact ⟨5, e, i, j, d, t, op, z⟩

theorem write_instruction (he : m e A) (hi : m i A) (hj : m j A) (hd : m d A)
    (r₀ : truthRow m A r e d) (y : tagged m k A e i j)
    (w : ready m A R i j d k) : check m A R r := by
  match k with
  | 0 => exact .inr (.inr (.inl ⟨e, he, i, hi, j, hj, d, hd, r₀, y, w⟩))
  | 1 => exact .inr (.inr (.inr (.inl ⟨e, he, i, hi, j, hj, d, hd, r₀, y, w⟩)))
  | 2 => exact .inr (.inr (.inr (.inr (.inl ⟨e, he, i, hi, j, hj, d, hd, r₀, y, w⟩))))
  | 3 => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨e, he, i, hi, j, hj, d, hd, r₀, y, w⟩)))))
  | 4 => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e, he, i, hi, j, hj, d, hd, r₀, y, w⟩))))))
  | 5 => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨e, he, i, hi, j, hj, d, hd, r₀, y, w⟩)))))))
  | _ + 6 => exact False.elim w

theorem proved.read (E : LeftSubst m) (h : proved m e d) (t : tagged m k B e i j) :
    effect m i j d k := by
  obtain ⟨A, R, g, r, hr, u⟩ := h
  obtain ⟨_, _, _, _, _, h', y, w⟩ := read_instruction (g r hr) u
  obtain ⟨he, hd⟩ := truth_parts h' u
  obtain ⟨rfl, hi, hj⟩ := tagged_parts y t he
  exact effect_congr E (w.effect g) hi hj hd

end SetLogic.Seven.Graph

end

section
/-! 给指定的六种行形，逐行构造合格证书。全称式只收解出的 b 上的子表。 -/

namespace SetLogic.Seven.Valid
open Graph
variable {D : Type} {M : Model D} (v : Valid M) (E : LeftSubst M.mem)
variable {A B R i j e d r : D} {k : Nat}
include v E

theorem prepare (w : effect M.mem i j d k) :
    ∃ A R, Graph.book M.mem A R ∧ ready M.mem A R i j d k := by
  match k with
  | 0 | 1 =>
    obtain ⟨x, y, ⟨_, _, g, l⟩, ⟨_, _, h, s⟩, p⟩ := w
    obtain ⟨U, T, b, ia, ir, ib, is'⟩ := v.join_two g h
    obtain ⟨V, iv, pos⟩ := v.put_list U [x,y]
    exact ⟨V, T, book_enlarge iv b, x, pos _ (by simp), y, pos _ (by simp),
      lookup_up (ia.trans iv) ir l, lookup_up (ib.trans iv) is' s, p⟩
  | 2 =>
    obtain ⟨⟨_, _, g, l⟩, ⟨_, _, h, s⟩⟩ := w
    obtain ⟨U, T, b, ia, ir, ib, is'⟩ := v.join_two g h
    exact ⟨U, T, b, truth_up ia ir l, truth_up ib is' s⟩
  | 3 =>
    rcases w with ⟨A, R, g, l⟩ | ⟨A, R, g, l⟩
    · exact ⟨A, R, g, Or.inl l⟩
    · exact ⟨A, R, g, Or.inr l⟩
  | 4 =>
    obtain ⟨b, ⟨_, _, g, l⟩, all⟩ := w
    obtain ⟨_, _, h, s⟩ := v.joint_answers E b j d all
    obtain ⟨U, T, t, ia, ir, ib, is'⟩ := v.join_two g h
    obtain ⟨V, iv, vb⟩ := v.put U b
    exact ⟨V, T, book_enlarge iv t, b, vb, lookup_up (ia.trans iv) ir l,
      fun y hy => pushed_up (ib.trans iv) is' (s y hy)⟩
  | 5 =>
    obtain ⟨b, ⟨_, _, g, l⟩, y, hy, z, hz, _, _, h, s⟩ := w
    obtain ⟨U, T, t, ia, ir, ib, is'⟩ := v.join_two g h
    obtain ⟨V, iv, pos⟩ := v.put_list U [b,z]
    exact ⟨V, T, book_enlarge iv t, b, pos _ (by simp), lookup_up (ia.trans iv) ir l,
      y, hy, z, pos _ (by simp), hz, truth_up (ib.trans iv) is' s⟩
  | _ + 6 => exact False.elim w

omit E in
theorem combine (U A : D) : ∃ V, sub M.mem U V ∧ sub M.mem A V := by
  obtain ⟨p, hp, ha⟩ := v.upper_pair U A
  obtain ⟨V, j⟩ := v.upper_union p
  exact ⟨V, j _ hp, j _ ha⟩

/-- 两边均不检验 e 的子项是否为合法公式。 -/
theorem evaluation (p : Graph.tagged M.mem k B e i j) :
    proved M.mem e d ↔ effect M.mem i j d k := by
  refine ⟨fun h => h.read E p, fun w => ?_⟩
  have p' := p
  obtain ⟨_, _, _, _, t, _⟩ := p'
  obtain ⟨_, hz⟩ := t.empty_root
  obtain ⟨A, R, g, h⟩ := v.prepare E w
  obtain ⟨U, ia, ib⟩ := v.combine A B
  obtain ⟨V, r, iu, l⟩ := v.make_truth U e d hz
  obtain ⟨Z, iv, pos⟩ := v.put_list V [e,i,j,d]
  have az := ia.trans (iu.trans iv)
  have bz := ib.trans (iu.trans iv)
  have l' := truthRow_up iv l
  obtain ⟨T, gt, rt⟩ := v.add_row (r := r) (book_enlarge az g) (by
    intro u hu
    exact write_instruction (pos _ (by simp)) (pos _ (by simp)) (pos _ (by simp))
      (pos _ (by simp)) (tagged_row E l' hu) (tagged_up bz p) (ready_up az (.refl _ _) h))
  exact ⟨Z, T, gt, r, rt, l'⟩

end SetLogic.Seven.Valid

end
