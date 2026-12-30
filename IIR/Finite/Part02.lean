import IIR.Finite.Part01

set_option autoImplicit false

section
/-! 用有界收集取每个内数长度的一张表，再分离共同的行。对任意两张全表有逐行比较。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {f : Frame M w} {F : Operator (Digits M w)} {R S : D} {k : Digits M w}

theorem Visible.covers (v : Visible f F) :
    ∃ B, ∀ k, ∃ R, M.mem R B ∧ Segment f F R k := by
  have e : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun x : Digits M w × D => Segment f F x.2 x.1) := by
    apply v.segment
    · exact Scope.extend_last _ _
    · apply Named.of_var f.ext
      exact Scope.extend_prev _ (Scope.only _)
  letI := f.kp.nonempty
  refine Express.collect e f.kp (f.induction (Express.ex e.pure) ?_ ?_)
  · exact ⟨w,fun _ u => (f.emp _ u).elim⟩
  · rintro k ⟨R,p⟩
    exact v.succ p

theorem Visible.build (v : Visible f F) : ∃ H, Full f F H := by
  obtain ⟨B,q⟩ := v.covers
  let P (i z : Digits M w) :=
    ∃ R : Digits M B, ∃ k : Digits M w, M.mem i.val k.val ∧
      Segment f F R.val k ∧ Mark f R.val i z
  obtain ⟨H,c⟩ := chart f P (by
    intro X s i z hi hz
    have hi₁ : Named (s.extend (Subtype.val : Digits M B → D)) (fun x => i x.1) := hi.under _
    have hz₁ : Named (s.extend (Subtype.val : Digits M B → D)) (fun x => z x.1) := hz.under _
    unfold P
    apply Express.bex
    apply Express.bex
    apply Express.and
    · exact Named.lower (hi₁.under _) (Named.of_var f.ext (Scope.extend_last _ _))
    apply Express.and
    · apply v.segment
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Named.of_var f.ext (Scope.extend_last _ _)
    · exact visibleMark f (Scope.extend_prev _ (Scope.extend_last _ _))
        (hi₁.under _) (hz₁.under _))

  refine ⟨H,?_⟩
  intro i z
  obtain ⟨R,hR,t⟩ := q (f.succ i)
  have past (j : Digits M w) (a : M.mem j.val (f.succ i).val) (x) :
      Mark f H j x ↔ Mark f R j x := by
    rw [c]
    exact ⟨fun ⟨_,_,b,p,l⟩ => (p.agree t b a x).mp l,
      fun h => ⟨⟨R,hR⟩,_,a,t,h⟩⟩
  rw [past i (f.follows i).1,t i (f.follows i).1,
    sameEarlier (f := f) (R := H) (S := R) (i := i)
      (fun j a => past j (f.below.mpr (.inl a)))]

theorem Full.segment (r : Full f F R) (k) : Segment f F R k := fun i _ => r i

theorem Full.same (r : Full f F R) (t : Full f F S) (i z) :
    Mark f R i z ↔ Mark f S i z :=
  (r.segment _).agree (t.segment _) (f.follows i).1 (f.follows i).1 z

def Done (f : Frame M w) (R : D) (z : Digits M w) :=
  ∃ i, Mark f R i z

theorem visibleDone (f : Frame M w) (R : D) {z : X → Digits M w} (hz : Named s z) :
    Express M .bounded s (fun x => Done f R (z x)) := by
  unfold Done
  apply Express.bex
  exact visibleMark f (Scope.const _ _) (Named.of_var f.ext (Scope.extend_last _ _)) (hz.under _)

theorem Full.outcome (r : Full f F R) (t : Full f F S) (z) : Done f R z ↔ Done f S z :=
  exists_congr fun i => r.same t i z

end
end IIR.Numeric

end

section
/-! 固定有限 Horn 规则的每步可表达性，及所生成的域内全表。项中的变量仍量化所有内部数。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open SetLogic.Test
variable {N : Type} {n : Nat} {R : D} {f : Frame M w}

def Acts (a : Ops N) (P : Program) : Operator N :=
  fun Q z => ∃ c ∈ P, ∃ v, c.out.eval a v = z ∧ ∀ t ∈ c.args, Q (t.eval a v)

theorem namedTerm (f : Frame M w) (t : Tm n) :
    Named (s.vector w M n) (fun x => t.eval f.ops x.2) := by
  induction t with
  | zero => exact Named.fixed f.ext f.zero
  | var i => exact Named.of_var f.ext (s.coordinate i)
  | succ t u =>
    exact f.name₁ (s := s.vector w M n) (p := fun x => t.eval f.ops x.2) .next u
  | join t r u v =>
    exact namedJoin f (s := s.vector w M n) (i := fun x => t.eval f.ops x.2)
      (z := fun x => r.eval f.ops x.2) u v

theorem namedBefore {z : X → Digits M w} (h : Named s z) :
    Named (s.vector w M n) (fun y => z y.1) :=
  fun {_ _ _} d => h (Scope.chain (s.before w M n) d)

theorem finiteAll {A : Type} (seed : D) (V : A → X → Prop)
    (L : List A) (t : ∀ a, Express M .bounded s (V a)) :
    Express M .bounded s (fun x => ∀ a ∈ L, V a x) := by
  induction L with
  | nil =>
    have p := Express.mem (c := .bounded) (M := M) (s.const seed) (s.const seed)
    exact (p.imp p).transport fun _ => by simp
  | cons a L ih =>
    exact ((t a).and ih).transport fun _ => by simp

theorem visibleRules (f : Frame M w) (P : Program) : Visible f (Acts f.ops P) := by
  intro X s R i z hR hi hz
  let V (c : Test.Rule) (x : X) := ∃ v : Fin c.arity → Digits M w,
      c.out.eval f.ops v = z x ∧ ∀ t ∈ c.args, Earlier f (R x) (i x) (t.eval f.ops v)
  have vis (c) : Express M .bounded s (V c) := by
    unfold V
    apply Express.someVec
    apply Express.and
    · exact Named.equal (namedTerm f _) (namedBefore hz)
    · apply finiteAll w
      intro t
      exact visibleEarlier f ((s.before w M _) hR) (namedBefore hi) (namedTerm f t)
  exact (finiteAll w (fun c x => ¬ V c x) P (fun c => (vis c).not)).not.transport
    fun x => by simp only [Acts,V]; simp

def book (f : Frame M w) (P : Program) : D := (Visible.build (f := f) (F := Acts f.ops P) (visibleRules f P)).choose

theorem bookFull (f : Frame M w) (P : Program) :
    Full f (Acts f.ops P) (book f P) := (Visible.build (f := f) (F := Acts f.ops P) (visibleRules f P)).choose_spec

end
end IIR.Numeric

end

section
/-! 有限合取的所有旧证同处一行之前，故各行之并满足原 Horn 方程。 -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open SetLogic.Test

variable {f : Frame M w} {R : D} {P : Program}

theorem together {A : Type} (f : Frame M w) (L : List A) (read : A → Digits M w)
    (h : ∀ t ∈ L, Done f R (read t)) :
    ∃ i, ∀ t ∈ L, Earlier f R i (read t) := by
  induction L with
  | nil => exact ⟨f.zero, fun _ p => by cases p⟩
  | cons t L ih =>
    obtain ⟨j,b⟩ := h t (.head _)
    obtain ⟨i,q⟩ := ih (fun u m => h u (.tail _ m))
    refine ⟨f.ops.join j i,?_⟩
    intro u m
    rcases List.mem_cons.mp m with rfl|p
    · exact ⟨j,f.pair_left_lt j i,b⟩
    · obtain ⟨k,a,r⟩ := q u p
      exact ⟨k,f.nat.hereditary _ (f.ops.join j i).property (f.pair_right_lt j i) a,r⟩

theorem Full.act (h : Full f (Acts f.ops P) R) (z) :
    Done f R z ↔ Acts f.ops P (Done f R) z := by
  constructor
  · rintro ⟨i,l⟩
    obtain ⟨c,m,v,e,a⟩ := (h i z).mp l
    refine ⟨c,m,v,e,?_⟩
    intro t b
    obtain ⟨j,_,q⟩ := a t b
    exact ⟨j,q⟩
  · rintro ⟨c,m,v,e,a⟩
    obtain ⟨i,b⟩ := together f c.args (fun t => t.eval f.ops v) a
    exact ⟨i,(h i z).mpr ⟨c,m,v,e,b⟩⟩

theorem Full.fire (h : Full f (Acts f.ops P) R) :
    Closed f.ops P (Done f R) :=
  fun c m v a => (h.act _).mpr ⟨c,m,v,rfl,a⟩

end
end IIR.Numeric

end
