module

public import IIR.Verification.Search

@[expose] public section

set_option autoImplicit false

/-! Apply the bounded testing program to the given numerical domain. This argument
uses KP set induction only for bounded formulas. -/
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

theorem test_ok (b : Test.B n) (v : Fin n → Digits M w) :
    f.arithmetic.run (Algebra.compile b) v = f.zero ↔ b.eval f.ops v :=
  f.tools.compile_ok b v

theorem test_def (b : Test.B n) {v : X → Fin n → Digits M w}
    (d : ∀ i, s.available (fun x => (v x i).val)) :
    Express M .bounded s (fun x => b.eval f.ops (v x)) :=
  ((f.calculate (Algebra.compile b)).spec v (fun _ => f.zero) d (s.const _)).transport
    fun x => f.test_ok b (v x)

end
end Frame
end SetLogic.PR

/-! Search with bounds that vary with the environment. Two membership steps suffice to
recover the second coordinate from an actual ordered pair row. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

theorem find_member {B : X → D} {p : X → D → Prop}
    (u : s.available B)
    (a : Express M .bounded (s.extend id) (fun t => p t.1 t.2)) :
    Express M .bounded s (fun x => ∃ y, M.mem y (B x) ∧ p x y) := by
  obtain ⟨n,ρ,h,A,b,t⟩ := a.pop f.zero.val
  let j : Ren (n+1) (n+2) := up Fin.succ
  refine ⟨n+1,cons B ρ,?_,SetLogic.bex 0 (ren j A),Matrix.some (Matrix.rename b j),?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact u
    | succ i => rw [cons_succ]; exact h _
  · intro x
    rw [sat_bex]
    apply exists_congr
    intro y
    rw [sat_ren]
    have e : cons y (fun i => cons B ρ i x) ∘ j = cons y (fun i => ρ i x) := by
      funext i
      cases i using Fin.cases <;> simp [j,up]
    rw [e]
    exact and_congr_right (fun _ => t (x,y))

def DecodesAt (R : D) (i : Digits M w) (x : D) := M.mem (f.pair i.val x) R

variable {R v : X → D} {i : X → Digits M w}

theorem decodes_def (r : s.available R)
    (d : s.available (fun x => (i x).val)) (t : s.available v) :
    Express M .bounded s (fun x => f.DecodesAt (R x) (i x) (v x)) := by
  have q : Express M .bounded s (fun x => ∃ c, M.mem c (R x) ∧
      ordered M.mem c (i x).val (v x)) := by
    apply f.find_member r
    exact Express.ord f.ext (Scope.extend_last _ _) (Scope.extend_prev _ d) (Scope.extend_prev _ t)
  refine q.transport ?_
  intro x
  constructor
  · rintro ⟨c,h,e⟩
    rw [f.pair_iff.mp e] at h
    exact h
  · exact fun h => ⟨_,h,f.paired _ _⟩

theorem read_at {P : X → D → Prop} (r : s.available R)
    (d : s.available (fun x => (i x).val))
    (p : Express M .bounded (s.extend id) (fun y => P y.1 y.2)) :
    Express M .bounded s (fun x => ∃ y, f.DecodesAt (R x) (i x) y ∧ P x y) := by
  let r₁ := s.extend (@id D)
  let r₂ := r₁.extend (@id D)
  let r₃ := r₂.extend (@id D)
  let π := fun y : ((X × D) × D) × D => (y.1.1.1,y.2)
  have m : r₁.map r₃ π := by
    rintro z (rfl|⟨b,h,e⟩)
    · exact Scope.extend_last _ _
    · rw [show z = fun y => b y.1 from funext e]
      exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ h))
  have q : Express M .bounded s (fun x => ∃ c, M.mem c (R x) ∧
      ∃ b, M.mem b c ∧ ∃ y, M.mem y b ∧ ordered M.mem c (i x).val y ∧ P x y) := by
    apply f.find_member r
    apply f.find_member (Scope.extend_last _ _)
    apply f.find_member (Scope.extend_last _ _)
    apply Express.and
    · exact Express.ord f.ext (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _)))
        (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ d))) (Scope.extend_last _ _)
    · exact p.reindex m
  refine q.transport ?_
  intro x
  constructor
  · rintro ⟨c,h,b,_,y,_,e,t⟩
    rw [f.pair_iff.mp e] at h
    exact ⟨y,h,t⟩
  · rintro ⟨y,h,t⟩
    obtain ⟨b,u,v⟩ := f.last_part (i x).val y
    exact ⟨_,h,b,u,y,v,f.paired _ _,t⟩

end
end Frame
end SetLogic.PR

/-! Verify records locally. Without a decomposition only zero is allowed. With one,
both child records must belong to the current table. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

def DecodeLine (R : D) (i : Digits M w) (x : D) :=
  ((¬∃ j k, f.ops.join j k = i) ∧ x = f.zero.val) ∨
    ∃ j k, f.ops.join j k = i ∧ ∃ y, f.DecodesAt R j y ∧
      ∃ z, f.DecodesAt R k z ∧ x = f.pair y z

def DecodeTable (R : D) := ∀ i x, f.DecodesAt R i x → f.DecodeLine R i x

def Decodes (i : Digits M w) (x : D) := ∃ R, f.DecodeTable R ∧ f.DecodesAt R i x

variable {R v : X → D} {i j k : X → Digits M w}

theorem join_def (d : s.available (fun x => (i x).val))
    (e : s.available (fun x => (j x).val)) (h : s.available (fun x => (k x).val)) :
    Express M .bounded s (fun x => f.ops.join (j x) (k x) = i x) :=
  Named.equal (f.name₂ (p := j) (r := k) Algebra.join
    (Named.of_var f.ext e) (Named.of_var f.ext h)) (Named.of_var f.ext d)

theorem decode_line_def (r : s.available R)
    (d : s.available (fun x => (i x).val)) (t : s.available v) :
    Express M .bounded s (fun x => f.DecodeLine (R x) (i x) (v x)) := by
  unfold DecodeLine
  apply Express.or
  · apply Express.and
    · apply Express.not
      apply Express.bex
      apply Express.bex
      apply f.join_def
      · exact Scope.extend_prev _ (Scope.extend_prev _ d)
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Scope.extend_last _ _
    · exact Express.eq f.ext t (s.const _)
  · apply Express.bex
    apply Express.bex
    apply Express.and
    · apply f.join_def
      · exact Scope.extend_prev _ (Scope.extend_prev _ d)
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Scope.extend_last _ _
    · apply f.read_at
      · exact Scope.extend_prev _ (Scope.extend_prev _ r)
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      apply f.read_at
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ r))
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      simp only [← f.pair_iff]
      exact Express.ord f.ext
        (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ t))))
        (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)

theorem decode_table_def (r : s.available R) :
    Express M .bounded s (fun x => f.DecodeTable (R x)) := by
  have d : Express M .bounded s (fun x => ∀ i, ¬ ∃ y,
      f.DecodesAt (R x) i y ∧ ¬ f.DecodeLine (R x) i y) := by
    apply Express.ball
    apply Express.not
    apply f.read_at
    · exact Scope.extend_prev _ r
    · exact Scope.extend_last _ _
    apply Express.not
    apply f.decode_line_def
    · exact Scope.extend_prev _ (Scope.extend_prev _ r)
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Scope.extend_last _ _
  exact d.transport fun _ => by simp [DecodeTable]

theorem decode_def (d : s.available (fun x => (i x).val)) (t : s.available v) :
    Express M .unbounded s (fun x => f.Decodes (i x) (v x)) := by
  letI := f.kp.nonempty
  unfold Decodes
  apply Express.ex
  apply Express.pure (c := .bounded)
  apply Express.and
  · exact f.decode_table_def (Scope.extend_last _ _)
  · apply f.decodes_def
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ d
    · exact Scope.extend_prev _ t

end
end Frame
end SetLogic.PR

/-! The two child values may come from different tables. Take the exact union,
preserve the existing rows and append the parent row. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

theorem decoder_union (R S : D) : ∃ U, ∀ x, M.mem x U ↔ M.mem x R ∨ M.mem x S := by
  obtain ⟨p,r,s⟩ := f.kp.pair R S
  obtain ⟨B,b⟩ := f.kp.union p
  have d : Express M .bounded (Scope.one id) (fun x => M.mem x R ∨ M.mem x S) :=
    (Express.mem (Scope.only _) (Scope.const _ _)).or
      (Express.mem (Scope.only _) (Scope.const _ _))
  obtain ⟨n,ρ,A,m,h⟩ := d.expose w
  obtain ⟨U,c⟩ := f.kp.sep A m ρ B
  refine ⟨U,fun x => ?_⟩
  change ∀ x, Sat M (cons x ρ) A ↔ M.mem x R ∨ M.mem x S at h
  simp only [c,h]
  exact ⟨And.right,fun e => ⟨e.elim (b R r x) (b S s x),e⟩⟩

variable {R S x y : D} {i j k : Digits M w}

theorem raise_decode (b : sub M.mem R S) (h : f.DecodeLine R i x) : f.DecodeLine S i x := by
  rcases h with z|⟨j,k,e,l,p,r,q,t⟩
  · exact .inl z
  · exact .inr ⟨j,k,e,l,b _ p,r,b _ q,t⟩

theorem join_tables (r : f.DecodeTable R) (s : f.DecodeTable S) :
    ∃ U, f.DecodeTable U ∧ sub M.mem R U ∧ sub M.mem S U := by
  obtain ⟨U,h⟩ := f.decoder_union R S
  have left : sub M.mem R U := fun x p => (h x).mpr (.inl p)
  have right : sub M.mem S U := fun x p => (h x).mpr (.inr p)
  refine ⟨U,?_,left,right⟩
  intro i x m
  rcases (h _).mp m with t|t
  · exact f.raise_decode left (r i x t)
  · exact f.raise_decode right (s i x t)

theorem add_decode (r : f.DecodeTable R) (h : f.DecodeLine R i x) :
    f.Decodes i x := by
  obtain ⟨S,s⟩ := f.plus (f.pair i.val x) R
  have inc : sub M.mem R S := fun a d => (s _).mpr (.inl d)
  refine ⟨S,?_,(s _).mpr (.inr rfl)⟩
  intro j y m
  apply f.raise_decode inc
  rcases (s _).mp m with p|p
  · exact r j y p
  · obtain ⟨e,rfl⟩ := f.inject p
    exact Subtype.ext e ▸ h

theorem decode_leaf (h : ¬ ∃ j k, f.ops.join j k = i) : f.Decodes i f.zero.val :=
  f.add_decode (R := f.zero.val) (fun _ _ d => (f.emp _ d).elim) (.inl ⟨h,rfl⟩)

theorem decode_join (p : f.Decodes j x) (q : f.Decodes k y) :
    f.Decodes (f.ops.join j k) (f.pair x y) := by
  obtain ⟨R,r,d⟩ := p
  obtain ⟨S,s,e⟩ := q
  obtain ⟨U,h,l,m⟩ := f.join_tables r s
  exact f.add_decode h (.inr ⟨j,k,rfl,x,l _ d,y,m _ e,rfl⟩)

end
end Frame
end SetLogic.PR

/-! Use membership induction for just two specified pure formulas. The decomposition
witness supplies the child numbers, and pairing in the numerical domain makes both
strictly smaller. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

theorem decode_total : ∀ i, ∃ x, f.Decodes i x := by
  letI := f.kp.nonempty
  let P (i : Digits M w) := ∃ x, f.Decodes i x
  have d : Express M .unbounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.ex
    apply f.decode_def
    · exact Scope.extend_prev _ (Scope.only _)
    · exact Scope.extend_last _ _
  apply d.on_digits f.kp
  intro i ih
  by_cases h : ∃ j k, f.ops.join j k = i
  · obtain ⟨j,k,rfl⟩ := h
    obtain ⟨x,p⟩ := ih j (f.pair_left_lt j k)
    obtain ⟨y,q⟩ := ih k (f.pair_right_lt j k)
    exact ⟨_,f.decode_join p q⟩
  · exact ⟨_,f.decode_leaf h⟩

theorem decode_unique : ∀ i x y, f.Decodes i x → f.Decodes i y → x = y := by
  letI := f.kp.nonempty
  let P (i : Digits M w) := ∀ x y, f.Decodes i x → f.Decodes i y → x = y
  have d : Express M .unbounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.all
    apply Express.all
    apply Express.imp
    · apply f.decode_def
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
    apply Express.imp
    · apply f.decode_def
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
      · exact Scope.extend_last _ _
    · exact Express.eq f.ext (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
  apply d.on_digits f.kp
  rintro i ih x y ⟨R,r,a⟩ ⟨S,s,b⟩
  rcases r i x a with ⟨n,h⟩|⟨j,k,rfl,l,u,m,v,rfl⟩
  · rcases s i y b with ⟨_,g⟩|⟨j,k,e,_⟩
    · exact h.trans g.symm
    · exact (n ⟨j,k,e⟩).elim
  · rcases s _ y b with ⟨n,_⟩|⟨j',k',e,l',u',m',v',rfl⟩
    · exact (n ⟨j,k,rfl⟩).elim
    · obtain ⟨rfl,rfl⟩ := f.pair_law.inject e
      exact congr (congrArg f.pair
        (ih _ (f.pair_left_lt _ _) _ _ ⟨R,r,u⟩ ⟨S,s,u'⟩))
        (ih _ (f.pair_right_lt _ _) _ _ ⟨R,r,v⟩ ⟨S,s,v'⟩)

def expand (i : Digits M w) : D := (f.decode_total i).choose

theorem expand_spec (i : Digits M w) : f.Decodes i (f.expand i) :=
  (f.decode_total i).choose_spec

theorem expand_eq {i : Digits M w} {x : D} (h : f.Decodes i x) : f.expand i = x :=
  f.decode_unique i _ _ (f.expand_spec i) h

theorem expand_zero : f.expand f.zero = f.zero.val := by
  apply f.expand_eq
  apply f.decode_leaf
  rintro ⟨j,k,h⟩
  exact f.pair_law.positive j k h

theorem expand_join (i j : Digits M w) :
    f.expand (f.ops.join i j) = f.pair (f.expand i) (f.expand j) :=
  f.expand_eq (f.decode_join (f.expand_spec i) (f.expand_spec j))

end
end Frame
end SetLogic.PR

/-! Collect the actual records over the entire numerical domain. With the resulting
set as a parameter, the decoding function has a boundedly definable graph. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

def DecodeFor (i : Digits M w) (R : D) := f.DecodeTable R ∧ ∃ x, f.DecodesAt R i x

theorem decode_for_def {i : X → Digits M w} {R : X → D}
    (d : s.available (fun x => (i x).val)) (r : s.available R) :
    Express M .bounded s (fun x => f.DecodeFor (i x) (R x)) := by
  have q : Express M .bounded s (fun x => ∃ y, f.DecodesAt (R x) (i x) y ∧ y = y) := by
    apply f.read_at r d
    exact Express.eq f.ext (Scope.extend_last _ _) (Scope.extend_last _ _)
  exact ((f.decode_table_def r).and q).transport fun _ => by simp [DecodeFor]

theorem decoder_collection :
    ∃ S, ∀ i, ∃ R, M.mem R S ∧ f.DecodeFor i R := by
  have d : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun t : Digits M w × D => f.DecodeFor t.1 t.2) :=
    f.decode_for_def (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
  apply Express.collect (p := f.DecodeFor) d f.kp
  intro i
  obtain ⟨R,h,q⟩ := f.expand_spec i
  exact ⟨R,h,_,q⟩

theorem expand_bounded {u : X → Digits M w} {v : X → D}
    (a : s.available (fun x => (u x).val)) (b : s.available v) :
    Express M .bounded s (fun x => f.expand (u x) = v x) := by
  obtain ⟨S,h⟩ := f.decoder_collection
  have d : Express M .bounded s (fun x => ∃ R : Digits M S,
      f.DecodeTable R.val ∧ f.DecodesAt R.val (u x) (v x)) := by
    apply Express.bex
    apply Express.and
    · exact f.decode_table_def (Scope.extend_last _ _)
    · apply f.decodes_def
      · exact Scope.extend_last _ _
      · exact Scope.extend_prev _ a
      · exact Scope.extend_prev _ b
  refine d.transport ?_
  intro x
  constructor
  · rintro ⟨R,r,e⟩
    exact f.expand_eq ⟨R.val,r,e⟩
  · intro e
    obtain ⟨R,m,r,t,q⟩ := h (u x)
    have k := (f.expand_eq ⟨R,r,q⟩).symm.trans e
    exact ⟨⟨R,m⟩,r,k ▸ q⟩

theorem expand_def {u : X → Digits M w} {v : X → D}
    (a : s.available (fun x => (u x).val)) (b : s.available v) :
    Express M .unbounded s (fun x => f.expand (u x) = v x) :=
  (f.expand_bounded a b).pure

end
end Frame
end SetLogic.PR

/-! Row induction on the proof table requires only that a pure formula of the ambient
domain define the class of hits. Even nonstandard numerical codes give results in
every such closed class. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

open Test Algebra

theorem mark_name {i j : X → Digits M w} (h : Named s i) (g : Named s j) :
    Express M .bounded s (fun x => f.ops.mark (i x) (j x)) :=
  Named.equal (f.name₂ bit h g) (Named.fixed f.ext f.zero)

theorem row_induction {Q : Digits M w → Prop} (d : Express M c (Scope.one Subtype.val) Q) :
    RowInduction f.ops Q := by
  intro V k
  have e : Express M .unbounded (Scope.one Subtype.val) (Row f.ops Q V k) := by
    unfold Row
    apply Express.imp
    · exact Express.mem (Scope.only _) (Scope.const _ _)
    apply Express.ball
    apply Express.imp
    · exact Express.mem (Scope.extend_last _ _) (Scope.const _ _)
    apply Express.imp
    · apply Express.pure
      apply f.mark_name (Named.fixed f.ext _)
      apply f.name₂ join
      · exact Named.of_var f.ext (Scope.extend_prev _ (Scope.only _))
      · exact Named.of_var f.ext (Scope.extend_last _ _)
    · exact d.pure.reindex (Scope.from_one (Scope.extend_last _ _))
  exact e.on_digits f.kp

theorem read_hit {Q : Digits M w → Prop} (d : Express M c (Scope.one Subtype.val) Q)
    {P : Program} (h : Closed f.ops P Q) {b u : Digits M w}
    (p : (hit P).eval f.ops (args b u)) : Q u :=
  hit_sound h (f.row_induction d) p

end
end Frame
end SetLogic.PR
