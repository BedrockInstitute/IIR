module

public import IIR.Upper.FiniteModels

@[expose] public section

set_option autoImplicit false

/-! Naturality of decoding and fibres. Ordinary codes test only arguments in their
actual domains. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

theorem Ready.pi (h : Ready m T a b) (s : Sound m T) : Per (Pi m T a b) where
  rev e x y r := by
    obtain ⟨u,v,i,j,t⟩ := e _ _ (h.1.2.rev r)
    rw [← h.2.fiber r] at t
    exact ⟨v,u,j,i,(h.per s (h.1.2.left r)).rev t⟩
  comp e k x y r := by
    obtain ⟨u,v,i,j,t⟩ := e _ _ (h.1.2.left r)
    obtain ⟨v',w,j',p,z⟩ := k _ _ r
    obtain rfl := Option.some.inj (j.symm.trans j')
    exact ⟨u,w,i,p,(h.per s (h.1.2.left r)).comp t z⟩

theorem Ready.sigma (h : Ready m T a b) (s : Sound m T) : Per (Sigma m T a b) where
  rev e := by
    obtain ⟨x,y,u,v,rfl,rfl,r,t⟩ := e
    rw [h.2.fiber r] at t
    exact ⟨y,x,v,u,rfl,rfl,h.1.2.rev r,(h.per s (h.1.2.right r)).rev t⟩
  comp e k := by
    obtain ⟨x,y,u,v,rfl,rfl,r,t⟩ := e
    obtain ⟨y',z,v',w,j,rfl,q,l⟩ := k
    obtain ⟨rfl,rfl⟩ := pairEq.mp j
    rw [← h.2.fiber r] at l
    exact ⟨x,z,u,w,rfl,rfl,h.1.2.comp r q,(h.per s (h.1.2.left r)).comp t l⟩

theorem Over.flip (h : Over m T a b d) (p : Per (Q m T a)) : Over m T a d b := by
  intro x y r
  obtain ⟨i,j,m',n,z⟩ := h _ _ (p.rev r)
  exact ⟨j,i,n,m',(typeEqPer m T).rev z⟩

theorem Over.chain (h : Over m T a b d) (g : Over m T a d e) (p : Per (Q m T a)) :
    Over m T a b e := by
  intro x y r
  obtain ⟨i,j,f,k,t⟩ := h _ _ (p.left r)
  obtain ⟨j',l,k',u,v⟩ := g _ _ r
  obtain rfl := Option.some.inj (k.symm.trans k')
  exact ⟨i,l,f,u,(typeEqPer m T).comp t v⟩

theorem Over.left (h : Over m T a b d) (p : Domain m T a) : Ready m T a b :=
  ⟨p,h.chain (h.flip p.2) p.2⟩

theorem Over.right (h : Over m T a b d) (p : Same m T a c) : Ready m T c d := by
  refine ⟨⟨p.1.2.1,p.1.2.2 ▸ p.2⟩,?_⟩
  unfold Over
  rw [← p.1.2.2]
  exact (h.flip p.2).chain h p.2

theorem Over.pi (h : Over m T a b d) (p : Same m T a c) :
    Pi m T a b = Pi m T c d := by
  funext f g
  unfold Pi
  rw [← p.1.2.2]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  rw [h.fiber (p.2.left r)]

theorem Over.sigma (h : Over m T a b d) (p : Same m T a c) :
    Sigma m T a b = Sigma m T c d := by
  funext f g
  unfold Sigma
  rw [← p.1.2.2]
  apply propext
  refine exists_congr fun x => exists_congr fun y => exists_congr fun u =>
    exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun r => ?_
  rw [h.fiber (p.2.left r)]

end Table

end IIR

/-! The decoding of an issued type code persists across stages, so dependent products
and sums already formed remain unchanged. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

theorem Stable.domain (h : Stable m T S) (p : Domain m T a) : Domain m S a :=
  ⟨(h p.1).1,(h p.1).2 ▸ p.2⟩

theorem Stable.eq (h : Stable m T S) (p : TypeEq m T a b) : TypeEq m S a b :=
  ⟨(h p.1).1,(h p.2.1).1,((h p.1).2.symm.trans p.2.2).trans (h p.2.1).2⟩

theorem Stable.over (h : Stable m T S) (q : Has m T a) (p : Over m T a b d) :
    Over m S a b d := by
  intro x y r
  rw [← (h q).2] at r
  obtain ⟨u,v,i,j,k⟩ := p _ _ r
  exact ⟨u,v,i,j,h.eq k⟩

theorem Stable.ready (h : Stable m T S) (p : Ready m T a b) : Ready m S a b :=
  ⟨h.domain p.1,h.over p.1.1 p.2⟩

theorem Stable.fiber (h : Stable m T S) (p : Ready m T a b) (r : Q m T a x y) :
    Fiber m T b x = Fiber m S b x := by
  obtain ⟨i,j,m',_,p⟩ := p.2 _ _ r
  funext u v
  simp [Fiber,m',(h p.1).2]

theorem Stable.pi (h : Stable m T S) (p : Ready m T a b) :
    Pi m T a b = Pi m S a b := by
  funext f g
  unfold Pi
  rw [← (h p.1.1).2]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  rw [h.fiber p r]

theorem Stable.sigma (h : Stable m T S) (p : Ready m T a b) :
    Sigma m T a b = Sigma m S a b := by
  funext f g
  unfold Sigma
  rw [← (h p.1.1).2]
  apply propext
  refine exists_congr fun x => exists_congr fun y => exists_congr fun u =>
    exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun r => ?_
  rw [h.fiber p r]

theorem Stable.ident (h : Stable m T S) (p : Has m T a) (x y : A) :
    Identity m T a x y = Identity m S a x y := by
  unfold Identity
  rw [(h p).2]

theorem Stable.chain (h : Stable m T S) (k : Stable m S H) : Stable m T H :=
  fun {_} p => ⟨(k (h p).1).1,(h p).2.trans (k (h p).1).2⟩

end Table

end IIR

/-! When a code is first registered, store all positive entries of its relation at
once. Later stages use this same decoding. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

structure Rules (A : Type) where
  valid : Predicate A → A → Prop
  relation : Predicate A → A → Relation A
  more : Predicate A → A → Prop

variable (m : Machine A) (r₀ : Rules A) (T : Predicate A)

def Aux (T : Predicate A) (a : A) := T (mark m 2 a)

/-- Issue a code only for a partial equivalence relation. A candidate containing an
invalid program need not be issued. -/
def Grants (a : A) := r₀.valid T a ∧ Per (r₀.relation T a)
def Adds (a : A) := ¬ Has m T a ∧ Grants r₀ T a

def new (z : A) :=
  (∃ a, z = badge m a ∧ Adds m r₀ T a) ∨
  (∃ a x y, z = edge m a x y ∧ Adds m r₀ T a ∧ r₀.relation T a x y) ∨
  (∃ a, z = mark m 2 a ∧ r₀.more T a)

def Clean := ∀ {a x y}, Q m T a x y → Has m T a

def Empty : Predicate A := fun _ => False
def join (T S : Predicate A) : Predicate A := fun z => T z ∨ S z

def step (m : Machine A) (r₀ : Rules A) (T S : Predicate A) :=
  new m r₀ (join T S)

theorem badgeNew {a : A} : Has m (new m r₀ T) a ↔ Adds m r₀ T a := by
  simp only [Has,new,badge,edge,markEq]
  simp

theorem edgeNew {a x y : A} :
    Q m (new m r₀ T) a x y ↔ Adds m r₀ T a ∧ r₀.relation T a x y := by
  simp only [Q,new,badge,edge,markEq,pairEq]
  simp
  constructor
  · rintro ⟨i,j,k,⟨rfl,rfl,rfl⟩,v⟩
    exact v
  exact fun h => ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩

theorem auxNew {a : A} : Aux m (new m r₀ T) a ↔ r₀.more T a := by
  simp only [Aux,new,badge,edge,markEq]
  simp

end Table

end IIR

/-! Iterate any boundedly definable one-step operation through the internal numerical
heights of the model. Recursion can inspect only strictly earlier rows. -/
namespace IIR.Numeric
open SetLogic SetLogic.PR
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

abbrev Operator (N : Type) := (N → Prop) → N → Prop
variable (f : Frame M w)

def Mark (R : D) (i z : Digits M w) := M.mem (f.ops.join i z).val R
def Earlier (R : D) (i z : Digits M w) :=
  ∃ j : Digits M w, M.mem j.val i.val ∧ Mark f R j z

def Segment (F : Operator (Digits M w)) (R : D) (k : Digits M w) :=
  ∀ i : Digits M w, M.mem i.val k.val →
    ∀ z, Mark f R i z ↔ F (Earlier f R i) z

def Full (F : Operator (Digits M w)) (R : D) :=
  ∀ i z, Mark f R i z ↔ F (Earlier f R i) z

def Visible (F : Operator (Digits M w)) : Prop :=
  ∀ {X : Type} {s : Scope D X} {R : X → D} {i z : X → Digits M w},
    s.available R → Named s i → Named s z →
    Express M .bounded s (fun x => F (Earlier f (R x) (i x)) (z x))

theorem namedJoin {i z : X → Digits M w} (hi : Named s i) (hz : Named s z) :
    Named s (fun x => f.ops.join (i x) (z x)) := f.name₂ Algebra.join hi hz

theorem visibleMark {R : X → D} {i z : X → Digits M w}
    (hR : s.available R) (hi : Named s i) (hz : Named s z) :
    Express M .bounded s (fun x => Mark f (R x) (i x) (z x)) := by
  apply Named.use (namedJoin f hi hz) (P := fun x u => M.mem u.val (R x))
  exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ hR)

theorem visibleEarlier {R : X → D} {i z : X → Digits M w}
    (hR : s.available R) (hi : Named s i) (hz : Named s z) :
    Express M .bounded s (fun x => Earlier f (R x) (i x) (z x)) := by
  unfold Earlier
  apply Express.bex
  apply Express.and
  · exact Named.lower (Named.of_var f.ext (Scope.extend_last _ _)) (hi.under _)
  · exact visibleMark f (Scope.extend_prev _ hR)
      (Named.of_var f.ext (Scope.extend_last _ _)) (hz.under _)

variable {f} {F : Operator (Digits M w)}
theorem Visible.segment (v : Visible f F) {R : X → D} {k : X → Digits M w}
    (hR : s.available R) (hk : Named s k) :
    Express M .bounded s (fun x => Segment f F (R x) (k x)) := by
  unfold Segment
  apply Express.ball
  apply Express.imp
  · exact Named.lower (Named.of_var f.ext (Scope.extend_last _ _)) (hk.under _)
  apply Express.ball
  apply Express.iff
  · apply visibleMark
    · exact Scope.extend_prev _ (Scope.extend_prev _ hR)
    · apply Named.of_var f.ext
      exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Named.of_var f.ext (Scope.extend_last _ _)
  · apply v
    · exact Scope.extend_prev _ (Scope.extend_prev _ hR)
    · apply Named.of_var f.ext
      exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Named.of_var f.ext (Scope.extend_last _ _)

variable {i j k l : Digits M w} {R S : D}

theorem sameEarlier (p : ∀ j : Digits M w, M.mem j.val i.val →
    ∀ z, Mark f R j z ↔ Mark f S j z) : Earlier f R i = Earlier f S i := by
  funext z
  exact propext (exists_congr fun _ => and_congr_right fun h => p _ h z)

theorem Segment.agree (p : Segment f F R k) (q : Segment f F S l)
    (a : M.mem i.val k.val) (b : M.mem i.val l.val) :
    ∀ z, Mark f R i z ↔ Mark f S i z := by
  let P (u : Digits M w) :=
    M.mem u.val k.val → M.mem u.val l.val → ∀ z, Mark f R u z ↔ Mark f S u z
  have d : Express M .bounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.imp (Express.mem (Scope.only _) (Scope.const _ _))
    apply Express.imp (Express.mem (Scope.only _) (Scope.const _ _))
    apply Express.ball
    apply Express.iff <;> apply visibleMark
    all_goals first | exact Scope.const _ _
                      | apply Named.of_var f.ext; exact Scope.extend_prev _ (Scope.only _)
                      | exact Named.of_var f.ext (Scope.extend_last _ _)
  suffices ∀ u, P u from this i a b
  apply d.on_digits f.kp
  intro u ih c d z
  rw [p u c z,q u d z]
  rw [sameEarlier (f := f) (R := R) (S := S) (i := u)
        (fun j m => ih j m (f.nat.hereditary _ k.property c m)
          (f.nat.hereditary _ l.property d m))]

/-- Collect any bounded predicate of two internal numbers into a table indexed by
pairs. -/
theorem chart (f : Frame M w) (P : Digits M w → Digits M w → Prop)
    (e : ∀ {X : Type} {s : Scope D X} {i z : X → Digits M w},
      Named s i → Named s z → Express M .bounded s (fun x => P (i x) (z x))) :
    ∃ R, ∀ i z, Mark f R i z ↔ P i z := by
  let Q (x : Digits M w) := ∃ i z, f.ops.join i z = x ∧ P i z
  have q : Express M .bounded (Scope.one Subtype.val) Q := by
    unfold Q
    apply Express.bex
    apply Express.bex
    apply Express.and
    · apply Named.equal
      · apply namedJoin
        · apply Named.of_var f.ext
          exact Scope.extend_prev _ (Scope.extend_last _ _)
        · exact Named.of_var f.ext (Scope.extend_last _ _)
      · apply Named.of_var f.ext
        exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
    · apply e
      · apply Named.of_var f.ext
        exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Named.of_var f.ext (Scope.extend_last _ _)
  obtain ⟨U,_,u⟩ := q.sep f.kp
  refine ⟨U,fun i z => (u (f.ops.join i z)).trans ⟨?_,fun h => ⟨i,z,rfl,h⟩⟩⟩
  rintro ⟨j,t,b,c⟩
  obtain ⟨rfl,rfl⟩ := f.pair_law.inject b
  exact c

theorem Visible.succ (v : Visible f F) (p : Segment f F R k) :
    ∃ S, Segment f F S (f.succ k) := by
  let P (i z : Digits M w) :=
    (M.mem i.val k.val ∧ Mark f R i z) ∨ (i = k ∧ F (Earlier f R k) z)
  obtain ⟨S,c⟩ := chart f P (by
    intro X s i z hi hz
    unfold P
    have hk := @Named.fixed D X M w s f.ext k
    exact ((Named.lower hi hk).and (visibleMark f (s.const _) hi hz)).or
      ((Named.equal hi hk).and (v (s.const _) hk hz)))
  have old (i : Digits M w) (a : M.mem i.val k.val) (z) : Mark f R i z ↔ Mark f S i z := by
    have b : i ≠ k := fun q => f.no_self _ (q ▸ a)
    rw [c]
    simp only [P,a,b,true_and,false_and,or_false]
  refine ⟨S,?_⟩
  intro i d z
  rcases f.below.mp d with a|rfl
  · rw [← old i a,p i a,sameEarlier (f := f) (R := R) (S := S) (i := i)
        (fun j b => old j (f.nat.hereditary _ k.property a b))]
  · rw [c,← sameEarlier old]
    simp only [P,f.no_self,false_and,true_and,false_or]

end
end IIR.Numeric

/-! Use bounded collection to obtain a table for each internal numerical length and
then separate the common rows. Any two full tables can be compared row by row. -/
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

/-! Definability of each step of the fixed finite Horn rules and the full table they
generate in the domain. Variables in the terms still range over all internal numbers. -/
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

/-! All earlier witnesses for a finite conjunction occur before a common row. The
union of the rows therefore satisfies the original Horn equation. -/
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

/-! Tags 0–13 encode K, S, pairing, the two projections, successor, predecessor, zero
testing and their partial applications. The only recursive clause has three actual
premises. It evaluates both branches before applying the first result to the second. -/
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
