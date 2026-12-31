module

public import IIR.SetTheory.Satisfaction

@[expose] public section

set_option autoImplicit false

/-! Read the seven clauses separately in any abstract model, using only its membership
relation and mutual inclusion. -/

namespace SetLogic.Seven
open Graph
variable {D : Type} (M : Model D)

/-- Read L⋆ in order without assuming Ext or external well-foundedness of the model. -/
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

/-- Preserve all root rows of all valid packages in the given W at once. W may also
contain irrelevant objects. -/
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

/-! In any model, construct a bounded package using a bound for the same table. The
codes may be arbitrary internal objects. -/

namespace SetLogic.Seven
variable {D : Type}

namespace Graph
variable (m : D → D → Prop)

/-- A table witnesses one actual lookup or truth judgement. -/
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

/-- An empty input serves as tag zero. Otherwise recover zero from a tag in a
witnessed row. -/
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

/-! Unpack using congruence for mutual inclusion. Substitution is used in the
semantics and adds no axiom to L⋆. -/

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

/-! Merge tables and derive separation by complementary tests and collection from the
seven clauses. The codes e and f range over the entire model without a syntax
certificate. -/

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

/-- Read each y::a directly in the same table as the witnessed universal row. -/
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

/-! In any model, distinguish tags, unpack lookup rows uniquely and prove that truth
and falsity rows are incompatible. -/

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

/-! Combine two witnessed tables and append a new row. Add the finite parameters
individually without assuming that the model is well-founded. -/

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

/-- The externally finite list is a parameter only of the construction proof. -/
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
