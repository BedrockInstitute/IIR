module

public import IIR.Upper.Stages

@[expose] public section

set_option autoImplicit false

/-! Invert each of the three signature tags separately without requiring equal codes
for the continuation programs. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

theorem headStop {o : A} (e : Roll m T c R (stopAt m z o) y) :
    ∃ i u, y = stopAt m i u ∧ Ended m T c z o i u := by
  rcases e with ⟨a,b,i,u,h,rfl,q⟩|⟨a,b,i,u,h,_⟩|⟨a,j,b,i,k,u,h,_⟩
  · obtain ⟨rfl,rfl⟩ := (show z = a ∧ o = b by simpa [stopAt,markEq,pairEq] using h)
    exact ⟨_,_,rfl,q⟩
  · simp [stopAt,argAt,markEq] at h
  simp [stopAt,recAt,markEq] at h

theorem headArg (e : Roll m T c R (argAt m a b) y) :
    ∃ i u, y = argAt m i u ∧ Q m T c.small a i ∧ Calls m (Q m T a) R b u := by
  rcases e with ⟨a',b',i,u,h,_⟩|⟨a',b',i,u,h,rfl,q⟩|⟨a',j,b',i,k,u,h,_⟩
  · simp [stopAt,argAt,markEq] at h
  · obtain ⟨rfl,rfl⟩ := (show a = a' ∧ b = b' by simpa [argAt,markEq,pairEq] using h)
    exact ⟨_,_,rfl,q⟩
  simp [argAt,recAt,markEq] at h

theorem headRec (e : Roll m T c R (recAt m a j b) y) :
    ∃ i k u, y = recAt m i k u ∧ Q m T c.small a i ∧ Pairs m T c a j k ∧
      Calls m (Vals m T c a j) R b u := by
  rcases e with ⟨a',b',i,u,h,_⟩|⟨a',b',i,u,h,_⟩|⟨a',j',b',i,k,u,h,rfl,q⟩
  · simp [stopAt,recAt,markEq] at h
  · simp [argAt,recAt,markEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := (show a = a' ∧ j = j' ∧ b = b' by simpa [recAt,markEq,pairEq] using h)
  exact ⟨_,_,_,rfl,q⟩

end Table

end IIR

/-! Invert one layer of the right signature, then use the transitivity hypotheses for
the children of the left signature to obtain the intermediate point. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

theorem Calls.follow (g : Per R)
    (p : Calls m R (Follow L₀) f k) (q : Calls m R L₀ k i) :
    Calls m R L₀ f i := by
  intro x y r
  obtain ⟨u,v,b,d,t⟩ := p _ _ (g.left r)
  obtain ⟨v',w,d',l,h⟩ := q _ _ r
  obtain rfl := Option.some.inj (d.symm.trans d')
  exact ⟨u,w,b,l,t.2 _ h⟩

theorem Ended.comp (s : Sound m T) (t : Based m T c)
    (u : Ended m T c x a y b) (v : Ended m T c y b z e) :
    Ended m T c x a z e := by
  have p := v.2
  rw [← t.2.2.fiber u.1] at p
  exact ⟨t.2.1.2.comp u.1 v.1,(t.2.per s (t.2.1.2.left u.1)).comp u.2 p⟩

theorem Roll.comp (s : Sound m T) (t : Based m T c)
    (e : Roll m T c (Follow R) x y) (b : Roll m T c R y z) : Roll m T c R x z := by
  have h := s t.1.1
  rcases e with ⟨a,b',u,v,rfl,rfl,p⟩|⟨a,b',u,v,rfl,rfl,q,p⟩|⟨a,j,b',u,l,v,rfl,rfl,q,p,o⟩
  · obtain ⟨i,d,rfl,g⟩ := headStop b
    exact .inl ⟨a,b',i,d,rfl,rfl,Ended.comp s t p g⟩
  · obtain ⟨i,d,rfl,g,r⟩ := headArg b
    have k := t.1.2 _ _ q
    rw [← k.2.2] at r
    exact .inr (.inl ⟨a,b',i,d,rfl,rfl,h.comp q g,Calls.follow (s k.1) p r⟩)
  obtain ⟨i,k,d,rfl,g,e,r⟩ := headRec b
  have v := t.1.2 _ _ q
  have u := s v.1
  have m' := Pairs.per t u
  rw [← Vals.change t v p u] at r
  unfold Pairs at e
  rw [← v.2.2] at e
  exact .inr (.inr ⟨a,j,b',i,k,d,rfl,rfl,h.comp q g,m'.comp p e,
    Calls.follow (Vals.per t s u (m'.left p)) o r⟩)

end Table

end IIR

/-! Transfer the four relations observable by signatures between domain tables. The
two output programs may differ. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

structure Align (m : Machine A) (T S : Predicate A) (c d : Params A) : Prop where
  small : Q m T c.small = Q m S d.small
  data : ∀ {a b}, Q m T c.small a b → Q m T a = Q m S a
  index : Q m T c.index = Q m S d.index
  output : ∀ {x y}, Q m T c.index x y → Fiber m T c.output x = Fiber m S d.output x

theorem Stable.usable (t : Stable m T S) (e : Usable m T u) : Usable m S u := by
  refine ⟨(t e.1).1,?_⟩
  intro a b h
  rw [← (t e.1).2] at h
  exact Stable.eq t (e.2 _ _ h)

theorem Stable.based (t : Stable m T S) (e : Based m T c) : Based m S c :=
  ⟨Stable.usable t e.1,Stable.ready t e.2⟩

theorem Stable.align (t : Stable m T S) (e : Based m T c) :
    Align m T S c c where
  small := (t e.1.1).2
  data p := (t (e.1.2 _ _ p).1).2
  index := (t e.2.1.1).2
  output p := Stable.fiber t e.2 p

namespace Align
theorem rev (t : Align m T S c d) : Align m S T d c where
  small := t.small.symm
  data h := (t.data (t.small.symm ▸ h)).symm
  index := t.index.symm
  output h := (t.output (t.index.symm ▸ h)).symm

end Align

namespace Align
theorem pairs (t : Align m T S c d) (h : Q m T c.small a b) :
    Pairs m T c a = Pairs m S d a := by
  unfold Pairs
  rw [t.index,t.data h]

theorem vals (t : Align m T S c d) (h : Q m T c.small a b)
    (p : Pairs m T c a i j) : Vals m T c a i = Vals m S d a i := by
  funext f g
  unfold Vals
  rw [← t.data h]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  obtain ⟨u,v,l,_,q⟩ := p _ _ r
  simp [l,t.output q]

theorem roll (t : Align m T S c d) (p : Roll m T c R x y) : Roll m S d R x y := by
  rcases p with ⟨a,b,u,v,rfl,rfl,h,q⟩|⟨a,b,u,v,rfl,rfl,h,p⟩|⟨a,j,b,u,l,v,rfl,rfl,h,p,q⟩
  · exact .inl ⟨a,b,u,v,rfl,rfl,t.index ▸ h,t.output h ▸ q⟩
  · exact .inr (.inl ⟨a,b,u,v,rfl,rfl,t.small ▸ h,t.data h ▸ p⟩)
  exact .inr (.inr ⟨a,j,b,u,l,v,rfl,rfl,t.small ▸ h,t.pairs h ▸ p,t.vals h p ▸ q⟩)
end Align

theorem Extends.sig (h : Extends m T S) (g : Sig m T c a b) : Sig m S c a b :=
  h.grows g

theorem Extends.sigStep (h : Extends m T S) (p : SigStep m T c a b) :
    SigStep m S c a b :=
  ⟨Stable.based h.stable p.1,(Stable.align h.stable p.1).roll
    (p.2.map fun _ _ => h.sig)⟩

end Table

end IIR

/-! The signature environment carries only three numbers. One program represents the
output family. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

variable {k : X → A} {c : X → Params A} {F G : X → Relation A}

instance bundle (v : View m M w) : Kind v (Params A) where
  seen {_} s c := Seen v s (fun x => (c x).small) ∧ Seen v s (fun x => (c x).index) ∧
    Seen v s (fun x => (c x).output)
  shift e h := ⟨e.1.map h,e.2.1.map h,e.2.2.map h⟩

theorem Seen.small (z : Seen v s c) : Seen v s (fun t => (c t).small) := z.ok.1
theorem Seen.index (z : Seen v s c) : Seen v s (fun t => (c t).index) := z.ok.2.1
theorem Seen.output (z : Seen v s c) : Seen v s (fun t => (c t).output) := z.ok.2.2

theorem Seen.params (a' : Seen v s a) (b' : Seen v s b) (d' : Seen v s d) :
    Seen v s (fun t => Params.mk (a t) (b t) (d t)) := ⟨a',b',d'⟩

theorem Seen.packet (v : View m M w) (c : Params A) : Seen v s (fun _ => c) :=
  ⟨Seen.fixed v _,Seen.fixed v _,Seen.fixed v _⟩

theorem Seen.based (q : Seen v s R) (h : Seen v s c) :
    Seen v s (fun t => Based m (R t) (c t)) := by
  refine Seen.and (Seen.and (q.badge h.small) ?_) (q.ready h.index h.output)
  have b := h.small
  repeat' first | apply Seen.rel | apply Seen.types | arithmetic_fact

theorem Seen.sig (q : Seen v s R) (h : Seen v s c) (e : Seen v s x) (t : Seen v s y) :
    Seen v s (fun z => Sig m (R z) (c z) (x z) (y z)) := by
  unfold Sig Aux Params.entry Params.code schema mark
  have i := h.small
  have j := h.index
  have k := h.output
  check_arithmetic

theorem Seen.pairs (q : Seen v s R) (h : Seen v s c) (r : Seen v s a)
    (d : Seen v s x) (u : Seen v s y) :
    Seen v s (fun t => Pairs m (R t) (c t) (a t) (x t) (y t)) := by
  have i := h.index
  unfold Pairs LiftRel
  repeat' first | apply Seen.rel | arithmetic_fact

theorem Seen.vals (q : Seen v s R) (h : Seen v s c) (r : Seen v s a) (l : Seen v s j)
    (d : Seen v s x) (u : Seen v s y) :
    Seen v s (fun t => Vals m (R t) (c t) (a t) (j t) (x t) (y t)) := by
  have e := h.output
  unfold Vals LiftRel
  repeat' first | apply Seen.rel | apply Seen.fiber | arithmetic_fact

theorem Seen.relation {p : X → Relation A} (q : Seen v s p)
    (e : Seen v s x) (t : Seen v s y) : Seen v s (fun z => p z (x z) (y z)) :=
  (q.use e).use t

end
end Arithmetic

end IIR

/-! Read signature pairs and their one-step unfoldings in the same numerical domain as
the elements and index programs. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

variable {k : X → A} {c : X → Params A} {F G : X → Relation A}

theorem Seen.sigRel (q : Seen v s R) (h : Seen v s c) :
    Seen v s (fun t => Sig m (R t) (c t)) := by
  apply Seen.lam
  intro Y u π i a b
  apply Seen.lam
  intro Z l τ j x d
  exact (q.map (Scope.chain i j)).sig (h.map (Scope.chain i j)) (b.map j) d

theorem Seen.valRel (q : Seen v s R) (h : Seen v s c) (r : Seen v s a) (f : Seen v s j) :
    Seen v s (fun t => Vals m (R t) (c t) (a t) (j t)) := by
  apply Seen.lam
  intro Y u π i a b
  apply Seen.lam
  intro Z l τ j x d
  have k : s.map l (fun z => π (τ z)) := Scope.chain i j
  exact (q.map k).vals (h.map k) (r.map k) (f.map k) (b.map j) d

theorem Seen.calls (q : Seen v s F) (h : Seen v s G)
    (a' : Seen v s a) (b' : Seen v s b) :
    Seen v s (fun t => Calls m (F t) (G t) (a t) (b t)) := by
  unfold Calls LiftRel
  repeat' first | apply Seen.relation | arithmetic_fact

macro "sig_fact" : tactic => `(tactic|
  first
  | assumption
  | apply Seen.based
  | apply Seen.sig
  | apply Seen.calls
  | apply Seen.onCode
  | apply Seen.valRel
  | apply Seen.pairs
  | apply Seen.vals
  | apply Seen.fiber
  | apply Seen.rel
  | apply Seen.packet
  | apply Seen.small
  | apply Seen.index
  | apply Seen.output
  | arithmetic_fact)

set_option maxHeartbeats 600000 in
theorem Seen.roll (q : Seen v s R) (h : Seen v s c) (g : Seen v s F)
    (a' : Seen v s a) (b' : Seen v s b) :
    Seen v s (fun t => Roll m (R t) (c t) (F t) (a t) (b t)) := by
  unfold Roll stopAt argAt recAt mark Ended
  repeat' sig_fact

end
end Arithmetic

end IIR

/-! Specify the behaviour of the additional rules only at signature addresses. Other
auxiliary entries remain available for carriers. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

structure SupportsSig (m : Machine A) (p : Rules A) : Prop where
  step : ∀ T (c : Params A) x y, p.more T (c.entry m x y) ↔ SigStep m T c x y
  valid : ∀ T (c : Params A), p.valid T (c.code m) ↔ Solid m T c
  relation : ∀ T (c : Params A), p.relation T (c.code m) = Sig m T c

def Claims (m : Machine A) (c : Params A) (R : Relation A) (z : A) :=
  ∀ x y, z = c.entry m x y → R x y

theorem claims_iff :
    validOn m (Claims m c R) T ↔ (∀ x y, Sig m T c x y → R x y) := by
  constructor
  · exact fun h x y u => h _ u x y rfl
  rintro h _ p x y rfl
  exact h x y p

theorem Params.additional (m : Machine A) (c : Params A) : Additional m (c.code m) :=
  .inl ⟨_,rfl⟩

theorem Claims.visible {D : Type} {M : SetLogic.Model D} {w : D}
    {v : Arithmetic.View m M w} (c : Params A)
    (h : Arithmetic.Basic v R) : Arithmetic.Basic v (Claims m c R) := by
  unfold Arithmetic.Basic
  apply Arithmetic.Seen.lam
  intro X s π u x t
  have q := Arithmetic.Basic.any h s
  unfold Claims Params.entry mark
  repeat' first | apply Arithmetic.Seen.eq | apply Arithmetic.Seen.relation | arithmetic_fact

end Table

end IIR

/-! Induct structurally on the given signature pairs. The motive may refer to the
entire final table and must be expressible by a bounded formula over the numerical
domain of the ambient model. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

open Arithmetic Numeric
variable {f : Frame M w}
variable {P : Predicate (Digits M w)}

variable {u : Params (Digits M w)} {R : Relation (Digits M w)}
variable (series : Series (machine f) p n T) (law : SupportsSig (machine f) p)

include series law

theorem deriveSig (q : Basic (actual f) R)
    (step : ∀ x y, Based (machine f) T u → Roll (machine f) T u R x y → R x y)
    {x y} (g : Sig (machine f) T u x y) : R x y := by
  refine claims_iff.mp (series.induct (Claims.visible u q) ?_) x y g
  intro S a _ _ b z h i j e
  subst z
  obtain ⟨t,v⟩ := (law.step ..).mp h
  exact step _ _ (Stable.based a.stable t)
    ((Stable.align a.stable t).roll (v.map (claims_iff.mp b)))

theorem unroll {x y} (g : Sig (machine f) T u x y) :
    SigStep (machine f) T u x y := by
  have q : Basic (actual f) (Sig (machine f) T u) :=
    (series.basic).sigRel (Seen.packet ..)
  refine claims_iff.mp (series.induct (Claims.visible u ?_) ?_) x y g
  · apply Seen.lam
    intro X s π _ a h
    apply Seen.lam
    intro Y t ρ e b v
    exact ((series.basic.any t).based (Seen.packet ..)).and
      ((series.basic.any t).roll (Seen.packet ..) (q.any t) (h.map e) v)
  rintro S a _ _ _ z h i j rfl
  exact a.sigStep ((law.step ..).mp h)

end
end Table

end IIR
