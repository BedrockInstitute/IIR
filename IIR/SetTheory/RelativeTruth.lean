module

public import IIR.SetTheory.TestTables

@[expose] public section

set_option autoImplicit false

/-! Two equations for variable lookup. A variable tag can be empty or the singleton of
any internal object. -/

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

/-! Right-hand sides of the six truth equations. The predicate ready checks references
in a specified table, while effect lets each reference supply its own table. -/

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

/-! Read the right-hand side directly from any valid truth row. Internal codes need
not arise from standard syntax trees. -/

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

/-! Build certificates for the six specified row shapes one row at a time. For
universal quantification, collect subtables only over the decoded b. -/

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

/-- Neither side checks whether the constituents of e are well-formed formulas. -/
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

/-! Express external conditions on row shapes using just tags and ordered pairs,
without assuming an auxiliary set for unpacking. -/

namespace SetLogic.Seven
variable {D : Type}

namespace Graph
variable (m : D → D → Prop)

/-- Tags use fixed finite numbers. This external numbering places no restriction on
the internal variable indices in lookup_next. -/
def glyph : Nat → D → Prop
  | 0, t => empty m t
  | k+1, t => ∃ u, single m t u ∧ glyph k u

def shape (k : Nat) (e i j : D) : Prop :=
  ∃ t q, glyph m k t ∧ ordered m e t q ∧ ordered m q i j

theorem glyph_of_tag {k : Nat} {A t : D} (h : tag m k A t) : glyph m k t := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih =>
    obtain ⟨u, _, hu, g⟩ := h
    exact ⟨u, hu, ih g⟩

end Graph
open Graph

namespace Valid
variable {M : Model D} (v : Valid M) {t e i j d : D} {k : Nat}
include v

theorem bound_glyph (h : glyph M.mem k t) : ∃ A, Graph.tag M.mem k A t := by
  induction k generalizing t with
  | zero => exact ⟨t, h⟩
  | succ k ih =>
    obtain ⟨u, hu, g⟩ := h
    obtain ⟨A, a⟩ := ih g
    obtain ⟨B, b, ub⟩ := v.put A u
    exact ⟨B, u, ub, hu, tag_up b a⟩

theorem bounded_shape :
    shape M.mem k e i j ↔ ∃ A, Graph.tagged M.mem k A e i j := by
  constructor
  · rintro ⟨t, q, ht, p, u⟩
    obtain ⟨A, g⟩ := v.bound_glyph ht
    obtain ⟨B, b, w⟩ := v.put_list A [t,q]
    exact ⟨B, t, w _ (by simp), q, w _ (by simp), tag_up b g, p, u⟩
  · rintro ⟨_, t, _, q, _, ht, p, u⟩
    exact ⟨t, q, glyph_of_tag _ ht, p, u⟩

theorem eval_shape (E : LeftSubst M.mem) (p : shape M.mem k e i j) :
    proved M.mem e d ↔ effect M.mem i j d k := by
  obtain ⟨_, g⟩ := v.bounded_shape.mp p
  exact v.evaluation E g

theorem divide (E : LeftSubst M.mem) (X e f a : D)
    (disjoint : ∀ x, M.mem x X → (answer M.mem e x a ↔ ¬answer M.mem f x a)) :
    ∃ Z, sub M.mem Z X ∧ ∀ x, M.mem x X → (M.mem x Z ↔ answer M.mem e x a) := by
  have joint (x : D) (hx : M.mem x X) : answer M.mem e x a ∨ answer M.mem f x a := by
    by_cases h : answer M.mem f x a
    · exact .inr h
    · exact .inl ((disjoint x hx).mpr h)
  obtain ⟨Z, z⟩ := v.complementary E X e f a joint (fun x hx g => (disjoint x hx).mp g)
  exact ⟨Z, fun x h => ((z x).mp h).1,
    fun x hx => ⟨fun h => ((z x).mp h).2, fun h => (z x).mpr ⟨hx,h⟩⟩⟩

end Valid
end SetLogic.Seven

/-! Derive all the local semantic conditions in d from ambient KP and the original
assertion inside(d,L⋆). -/

namespace SetLogic.Seven
open Graph
variable {D : Type}

/-- Only the finite operations, row equations and two uniform conditions are required
here. -/
structure LocalRules (M : Model D) : Prop where
  subst : LeftSubst M.mem
  zero : ∃ z, Graph.empty M.mem z
  pair : ∀ x y, ∃ z, Graph.exactPair M.mem z x y
  union : ∀ b, ∃ u, ∀ x, M.mem x u ↔ ∃ z, M.mem z b ∧ M.mem x z
  inf : ∃ x, Infinite M x
  read_zero : ∀ {z d x b a}, Graph.empty M.mem z → Graph.ordered M.mem d b a →
    (readAt M.mem z d x ↔ same M.mem x b)
  read_next : ∀ {k i d x b a}, Graph.single M.mem k i → Graph.ordered M.mem d b a →
    (readAt M.mem k d x ↔ readAt M.mem i a x)
  eval : ∀ {n e i j d}, shape M.mem n e i j →
    (proved M.mem e d ↔ effect M.mem i j d n)
  separate : ∀ X e f a,
    (∀ x, M.mem x X → (answer M.mem e x a ↔ ¬answer M.mem f x a)) →
      ∃ Z, sub M.mem Z X ∧ ∀ x, M.mem x X → (M.mem x Z ↔ answer M.mem e x a)
  collect : ∀ X e a, (∀ x, M.mem x X → ∃ y, reply M.mem e y x a) →
    ∃ B, ∀ x, M.mem x X → ∃ y, M.mem y B ∧ reply M.mem e y x a

variable {M : Model D} {d : D}

theorem Valid.local_rules (v : Valid M) (E : LeftSubst M.mem)
    (z : ∃ x, Graph.empty M.mem x) (i : ∃ x, Infinite M x) : LocalRules M :=
  ⟨E, z, v.exact_pair, v.exact_union, i, fun h p => v.lookup_zero E h p,
    fun h p => v.lookup_next E h p, fun h => v.eval_shape E h, v.divide E, v.collect_replies E⟩

/-- Mutual inclusion agrees inside and outside a transitive domain. -/
theorem same_domain (tr : Transitive M d) {x y : {x // M.mem x d}} :
    same (onDomain M d).mem x y ↔ Same M x.val y.val := by
  constructor
  · intro h z
    exact ⟨fun f => h.1 ⟨z, tr x.property f⟩ f, fun f => h.2 ⟨z, tr y.property f⟩ f⟩
  · intro h
    exact ⟨fun z f => (h z.val).mp f, fun z f => (h z.val).mpr f⟩

theorem domain_subst (ext : BaseExt M) (tr : Transitive M d) : LeftSubst (onDomain M d).mem :=
  fun x y z h => ext x.val y.val z.val ((same_domain tr).mp h)

theorem domain_valid (h : Interior M d table) : Valid (onDomain M d) :=
  fun c hc => (true_domain M d c.val).mpr (h.2.2 c hc)

theorem domain_inf (h : Interior M d table) : ∃ x, Infinite (onDomain M d) x := by
  obtain ⟨x, hx, ⟨y, hy⟩, step⟩ := h.2.1
  refine ⟨⟨x,hx⟩, ⟨⟨y,h.trans hx hy⟩, hy⟩, fun a ha => ?_⟩
  obtain ⟨b, hb, ab⟩ := step a.val ha
  exact ⟨⟨b, h.trans hx hb⟩, hb, ab⟩

/-- Use ambient induction on x ∉ d alone to obtain an empty set in d. -/
theorem domain_zero (k : KPRules M) (h : Interior M d table) :
    ∃ z, Graph.empty (onDomain M d).mem z := by
  apply Classical.byContradiction
  intro bad
  have g : SetInd M (fun x => ¬M.mem x d) :=
    k.induction (.nmem 0 1) .negative (cons d Fin.elim0)
  obtain ⟨x, hx⟩ := h.inhabited
  exact g (fun a ih ha => bad ⟨⟨a,ha⟩, fun y f => ih y.val f y.property⟩) x hx

theorem domain_rules (k : KPRules M) (h : Interior M d table) :
    LocalRules (onDomain M d) :=
  (domain_valid h).local_rules (domain_subst k.ext h.trans) (domain_zero k h) (domain_inf h)

end SetLogic.Seven

/-! Express the internal relations L and H directly by pure bounded formulas of the
ambient model for use in set induction and separation. -/

namespace SetLogic.Seven
open Expr
variable {D : Type} {M : Model D} {n : Nat} {h : D}

theorem absolute_expr (tr : Transitive M h) (ρ : Fin n → {x // M.mem x h}) (e : Expr n) :
    Holds (onDomain M h) ρ e ↔ Holds M (Subtype.val ∘ ρ) e :=
  (sat_domain M h ρ e.form).trans (e.cert.absolute tr (fun i => (ρ i).property))

theorem ordered_domain (tr : Transitive M h) (p x y : {x // M.mem x h}) :
    Graph.ordered (onDomain M h).mem p x y ↔ Graph.ordered M.mem p.val x.val y.val := by
  let ρ := cons p (cons x (cons y Fin.elim0))
  exact (holds_ordered _ ρ 0 1 2).symm.trans
    ((absolute_expr tr ρ _).trans (holds_ordered M _ 0 1 2))

theorem book_domain (tr : Transitive M h) (A R : {x // M.mem x h}) :
    Graph.book (onDomain M h).mem A R ↔ Graph.book M.mem A.val R.val := by
  let ρ := cons A (cons R Fin.elim0)
  exact (holds_book _ ρ 0 1).symm.trans ((absolute_expr tr ρ _).trans (holds_book M _ 0 1))

theorem lookup_domain (tr : Transitive M h) (A R i d x : {x // M.mem x h}) :
    Graph.lookup (onDomain M h).mem A R i d x ↔
      Graph.lookup M.mem A.val R.val i.val d.val x.val := by
  let ρ := cons A (cons R (cons i (cons d (cons x Fin.elim0))))
  exact (holds_lookup _ ρ 0 1 2 3 4).symm.trans
    ((absolute_expr tr ρ _).trans (holds_lookup M _ 0 1 2 3 4))

theorem truth_domain (tr : Transitive M h) (A R e d : {x // M.mem x h}) :
    Graph.truth (onDomain M h).mem A R e d ↔ Graph.truth M.mem A.val R.val e.val d.val := by
  let ρ := cons A (cons R (cons e (cons d Fin.elim0)))
  exact (holds_truth _ ρ 0 1 2 3).symm.trans
    ((absolute_expr tr ρ _).trans (holds_truth M _ 0 1 2 3))

end SetLogic.Seven

namespace SetLogic.Formula

macro "formula_step" : tactic =>
  `(tactic| first
    | apply Defines.mem
    | apply Index.var
    | apply Defines.eq
    | apply Defines.conj
    | apply Defines.disj
    | apply Defines.iff
    | apply Defines.not
    | apply Defines.ball
    | apply Defines.bex
    | apply Defines.implies
    | apply Defines.all
    | apply Defines.ex
    | unfold enter)

macro "compile_formula" : tactic =>
  `(tactic| repeat' formula_step)
end SetLogic.Formula

/-! Substitute parameters in verified predicates and unpack ordered pairs with bounded
quantifiers. -/
namespace SetLogic.Formula
open Seven
variable {n : Nat} {c : Class}

def at1 {P : (D : Type) → Model D → D → Prop}
    (d : Defines c (n := 1) (fun D M ρ => P D M (ρ 0)))
    {v0 : Val n} (i0 : Index v0) :
    Defines c (n := n) (fun D M ρ => P D M (v0 D M ρ)) := by
  refine (d.place (cons i0.pos Fin.elim0)).change ?_
  intro D M _ ρ
  rw [i0.read]
  rfl

def at2 {P : (D : Type) → Model D → D → D → Prop}
    (d : Defines c (n := 2) (fun D M ρ => P D M (ρ 0) (ρ 1)))
    {v0 v1 : Val n} (i0 : Index v0) (i1 : Index v1) :
    Defines c (n := n) (fun D M ρ => P D M (v0 D M ρ) (v1 D M ρ)) := by
  refine (d.place (cons i0.pos (cons i1.pos Fin.elim0))).change ?_
  intro D M _ ρ
  rw [i0.read, i1.read]
  rfl

def at3 {P : (D : Type) → Model D → D → D → D → Prop}
    (d : Defines c (n := 3) (fun D M ρ => P D M (ρ 0) (ρ 1) (ρ 2)))
    {v0 v1 v2 : Val n} (i0 : Index v0) (i1 : Index v1) (i2 : Index v2) :
    Defines c (n := n) (fun D M ρ => P D M (v0 D M ρ) (v1 D M ρ) (v2 D M ρ)) := by
  refine (d.place (cons i0.pos (cons i1.pos (cons i2.pos Fin.elim0)))).change ?_
  intro D M _ ρ
  rw [i0.read, i1.read, i2.read]
  rfl

def at4 {P : (D : Type) → Model D → D → D → D → D → Prop}
    (d : Defines c (n := 4) (fun D M ρ => P D M (ρ 0) (ρ 1) (ρ 2) (ρ 3)))
    {v0 v1 v2 v3 : Val n} (i0 : Index v0) (i1 : Index v1) (i2 : Index v2) (i3 : Index v3) :
    Defines c (n := n) (fun D M ρ => P D M (v0 D M ρ) (v1 D M ρ) (v2 D M ρ) (v3 D M ρ)) := by
  refine (d.place (cons i0.pos (cons i1.pos (cons i2.pos (cons i3.pos Fin.elim0))))).change ?_
  intro D M _ ρ
  rw [i0.read, i1.read, i2.read, i3.read]
  rfl

def at5 {P : (D : Type) → Model D → D → D → D → D → D → Prop}
    (d : Defines c (n := 5) (fun D M ρ => P D M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)))
    {v0 v1 v2 v3 v4 : Val n} (i0 : Index v0) (i1 : Index v1) (i2 : Index v2) (i3 : Index v3) (i4 : Index v4) :
    Defines c (n := n) (fun D M ρ => P D M (v0 D M ρ) (v1 D M ρ) (v2 D M ρ) (v3 D M ρ) (v4 D M ρ)) := by
  refine (d.place (cons i0.pos (cons i1.pos (cons i2.pos (cons i3.pos (cons i4.pos Fin.elim0)))))).change ?_
  intro D M _ ρ
  rw [i0.read, i1.read, i2.read, i3.read, i4.read]
  rfl

def at6 {P : (D : Type) → Model D → D → D → D → D → D → D → Prop}
    (d : Defines c (n := 6) (fun D M ρ => P D M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)))
    {v0 v1 v2 v3 v4 v5 : Val n} (i0 : Index v0) (i1 : Index v1) (i2 : Index v2) (i3 : Index v3) (i4 : Index v4) (i5 : Index v5) :
    Defines c (n := n) (fun D M ρ => P D M (v0 D M ρ) (v1 D M ρ) (v2 D M ρ) (v3 D M ρ) (v4 D M ρ) (v5 D M ρ)) := by
  refine (d.place (cons i0.pos (cons i1.pos (cons i2.pos (cons i3.pos (cons i4.pos (cons i5.pos Fin.elim0))))))).change ?_
  intro D M _ ρ
  rw [i0.read, i1.read, i2.read, i3.read, i4.read, i5.read]
  rfl

def dPair (c : Class) :
    Defines c (n := 3) (fun _ M ρ => Graph.ordered M.mem (ρ 0) (ρ 1) (ρ 2)) :=
  ⟨(Seven.ordered 0 1 2).form, by
    have a := (Seven.ordered (n := 3) 0 1 2).cert
    cases c with
    | bounded => exact a
    | unbounded => exact a.pure, fun M _ ρ => holds_ordered M ρ 0 1 2⟩

def dEmpty (c : Class) :
    Defines c (n := 1) (fun _ M ρ => Graph.empty M.mem (ρ 0)) :=
  ⟨(Seven.empty 0).form, by
    have a := (Seven.empty (n := 1) 0).cert
    cases c with
    | bounded => exact a
    | unbounded => exact a.pure, fun M _ ρ => holds_empty M ρ 0⟩

def op {p x y : Val n} (i : Index p) (j : Index x) (k : Index y) :
    Defines c (n := n) (fun D M ρ => Graph.ordered M.mem (p D M ρ) (x D M ρ) (y D M ρ)) :=
  at3 (P := fun _ M => Graph.ordered M.mem) (dPair c) i j k

def nil {p : Val n} (i : Index p) :
    Defines c (n := n) (fun D M ρ => Graph.empty M.mem (p D M ρ)) :=
  at1 (P := fun _ M => Graph.empty M.mem) (dEmpty c) i

def project {p : Val n} {B : (D : Type) → Model D → (Fin n → D) → D → D → Prop}
    (i : Index p)
    (b : Defines .bounded (n := n+2)
      (fun D M σ => B D M (fun j => σ j.succ.succ) (σ 1) (σ 0))) :
    Defines .bounded (n := n) (fun D M ρ =>
      ∃ x y, Graph.ordered M.mem (p D M ρ) x y ∧ B D M ρ x y) := by
  let e : Expr (n+2) := ⟨b.form, b.valid⟩
  let v : Expr n := Seven.unpack i.pos fun x y g =>
    Expr.mk (ren (cons y (cons x g)) e.form) (e.cert.rename _)
  refine ⟨v.form, v.cert, ?_⟩
  intro D M _e ρ
  change Holds M ρ v ↔ _
  simp only [v, Seven.unpack, Expr.exUnion, Expr.ex₁, holds_some, holds_conj,
    holds_ordered, cons_zero, cons_succ, Function.comp_apply, i.read]
  constructor
  · rintro ⟨_, _, x, _, _, _, y, _, h, hb⟩
    refine ⟨x, y, h, ?_⟩
    change Sat M _ (ren _ b.form) at hb
    rw [sat_ren, b.spec M _e] at hb
    exact hb
  · rintro ⟨x,y,h,body⟩
    obtain ⟨s,hs,t,ht,u,w,_⟩ := id h
    refine ⟨s,hs,x,u.1,t,ht,y,w.2.1,h,?_⟩
    change Sat M _ (ren _ b.form)
    rw [sat_ren, b.spec M _e]
    exact body

macro "pair_step" : tactic =>
  `(tactic| first | apply SetLogic.Formula.project | apply SetLogic.Formula.op | apply SetLogic.Formula.nil | formula_step)

end SetLogic.Formula
