module

public import IIR.Upper.Relations

@[expose] public section

set_option autoImplicit false

/-! Locate the table of first registration. In addition to persistence of decoding,
obtain a definition of the entire preceding table in the ambient model and entrywise
inclusion. -/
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

theorem Series.last (h : Series (machine f) p n T) :
    ∃ (r : Run M w (machine f)) (a : D), r.rules = base (machine f) p ∧
      Basic (actual f) r.seed ∧ Mahlo r a ∧ T = r.state a := by
  cases h with
  | first g l e => exact ⟨_,_,g,by rw [e]; exact Basic.empty _,l,rfl⟩
  | next s g l e => exact ⟨_,_,g,by rw [e]; exact s.basic.raise _,l,rfl⟩

theorem Run.extendsAt (r : Run M w m) (e : Origin.Ordinal M a) (h : M.mem i a) :
    Extends m (r.state i) (r.state a) :=
  ⟨r.keep e h,fun {_} p => r.later e h p⟩

theorem Series.retained (s : Series (machine f) p n T) (e : Additional (machine f) k)
    (h : Has (machine f) T k) :
    ∃ S, Basic (actual f) S ∧ Extends (machine f) S T ∧ p.valid S k ∧
      Q (machine f) T k = p.relation S k := by
  have l (r : Run M w (machine f)) (a : D) (g : r.rules = base (machine f) p)
      (u : Basic (actual f) r.seed) (o : Origin.Ordinal M a)
      (b : ∃ i, M.mem i a ∧ r.award i k) :
      ∃ S, Basic (actual f) S ∧ Extends (machine f) S (r.state a) ∧ p.valid S k ∧
        Q (machine f) (r.state a) k = p.relation S k := by
    obtain ⟨i,x,v⟩ := b
    have d := v.2.1
    have c := r.decode o x v
    rw [g,moreYes _ _ _ e] at d
    rw [g,moreRel _ _ _ e] at c
    exact ⟨_,Run.basic u (o.lower x),r.extendsAt o x,d,c⟩
  induction s with
  | @first r a g o y =>
    rcases (r.has o.ordinal _).mp h with b|b
    · rw [y] at b; exact False.elim b
    exact l r a g (by rw [y]; exact Basic.empty _) o.ordinal b
  | @next r a n B v g o y ih =>
    rcases (r.has o.ordinal _).mp h with b|b
    · rw [y,hasRaise] at b
      rcases b with b|rfl
      · obtain ⟨U,u,z,d,t⟩ := ih b
        have j : Extends (machine f) B (r.state a) := by
          refine ⟨(extendsSeed y o v.checks).1,?_⟩
          intro z h
          apply Or.inl
          rw [y]
          exact Or.inl h
        exact ⟨_,u,z.chain j,d,(j.stable b).2.symm.trans t⟩
      simp [Additional,tower,markEq] at e
    exact l r a g (by rw [y]; exact v.basic.raise _) o.ordinal b

end
end Table

end IIR

/-! Every issued signature code decodes to the signature relation generated over the
final table. Aligned parameter lists have the same extension. -/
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

theorem completeSig (h : Based (machine f) T u) : Solid (machine f) T u := by
  obtain ⟨r,a,g,_,l,rfl⟩ := series.last
  exact l.solid g law h

theorem sameSig {v : Params (Digits M w)} (h : Based (machine f) T u)
    (j : Based (machine f) T v) (z : Align (machine f) T T u v) :
    Sig (machine f) T u = Sig (machine f) T v := by
  funext x y
  exact propext ⟨signatureMin series law series.basic z (completeSig series law j),
    signatureMin series law series.basic z.rev (completeSig series law h)⟩

theorem earlierSig (g : Basic (actual f) S) (h : Extends (machine f) S T)
    (z : Solid (machine f) S u) :
    Sig (machine f) S u = Sig (machine f) T u := by
  funext x y
  exact propext ⟨h.sig,signatureMin series law g (Stable.align h.stable z.1).rev z⟩

theorem readSig (a : Has (machine f) T (u.code (machine f))) :
    Based (machine f) T u ∧ Q (machine f) T (u.code (machine f)) = Sig (machine f) T u := by
  obtain ⟨S,g,h,z,k⟩ := series.retained (Params.additional ..) a
  rw [law.valid] at z
  rw [law.relation] at k
  exact ⟨Stable.based h.stable z.1,k.trans (earlierSig series law g h z)⟩

end
end Table

end IIR

/-! Reflect the signature environment. First obtain the same signature relation on a
lower limit table inside the domain, then issue the code. -/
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

theorem Mahlo.basedBefore {u : Params (Digits M w)} (l : Mahlo r a)
    (h : Based m (r.state a) u) : ∃ i, M.mem i a ∧ Limit r i ∧ Based m (r.state i) u := by
  obtain ⟨j,q,e⟩ := (l.based u).early h
  have b : Condition₂ m (fun _ T => Based m T u) := by
    intro _ _ _ v X s R T _ t
    exact t.based (.packet ..)
  obtain ⟨i,t,x,z⟩ := l.reflect b (fun _ _ => ⟨j,q,e⟩)
  obtain ⟨d,g⟩ := x.some
  obtain ⟨k,u',p⟩ := z d g
  exact ⟨_,t,x,Stable.based (r.keep x.ordinal u') p⟩

include series law

theorem issueSig (h : Based (machine f) T u) : Has (machine f) T (u.code (machine f)) := by
  obtain ⟨r,a,g,b,l,rfl⟩ := series.last
  obtain ⟨i,t,x,z⟩ := l.basedBefore h
  have v := x.solid g law z
  have y := earlierSig series law (Run.basic b x.ordinal) (r.extendsAt l.ordinal t) v
  apply r.accept l.ordinal t
  rw [g,Grants,moreYes _ _ _ (Params.additional ..),moreRel _ _ _ (Params.additional ..),
    law.valid,law.relation,y]
  exact ⟨v,signaturePer series law (l.solid g law h)⟩

theorem formSig {v : Params (Digits M w)} (h : Based (machine f) T u)
    (j : Based (machine f) T v) (z : Align (machine f) T T u v) :
    TypeEq (machine f) T (u.code (machine f)) (v.code (machine f)) := by
  have a := issueSig series law h
  have b := issueSig series law j
  exact ⟨a,b,(readSig series law a).2.trans
    ((sameSig series law h j z).trans (readSig series law b).2.symm)⟩

end
end Table

end IIR

/-! Put the three signature constructors and the independent carrier rules in one
table. Leading tags distinguish their auxiliary addresses. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

variable (m)
def inject (p : Rules A) : Rules A where
  valid T k :=
    (∃ u i o, k = schema m u i o ∧ Solid m T ⟨u,i,o⟩) ∨
    (∃ t, k = mark m 7 t) ∧ p.valid T k
  relation T k x y :=
    (∃ u i o, k = schema m u i o ∧ Sig m T ⟨u,i,o⟩ x y) ∨
    (∃ t, k = mark m 7 t) ∧ p.relation T k x y
  more T z :=
    (∃ u i o x y, z = Params.entry m ⟨u,i,o⟩ x y ∧ SigStep m T ⟨u,i,o⟩ x y) ∨
    (∃ w, z = mark m 1 w ∧ p.more T w)

theorem supports (p : Rules A) : SupportsSig m (inject m p) where
  valid T c := by
    cases c
    simp [inject,Params.code,schema,markEq,pairEq,and_assoc]
  relation T c := by
    cases c
    funext x y
    simp [inject,Params.code,schema,markEq,pairEq,and_assoc]
  step T c x y := by
    cases c
    simp [inject,Params.entry,Params.code,schema,markEq,pairEq,and_assoc]

theorem injectValid (p : Rules A) (T : Predicate A) (a x : A) :
    (inject m p).valid T (family m a x) ↔ p.valid T (family m a x) := by
  simp [inject,schema,family,markEq]

theorem injectRelation (p : Rules A) (T : Predicate A) (a x : A) :
    (inject m p).relation T (family m a x) = p.relation T (family m a x) := by
  funext u v
  simp [inject,schema,family,markEq]

theorem injectStep (p : Rules A) (T : Predicate A) (z : A) :
    (inject m p).more T (mark m 1 z) ↔ p.more T z := by
  simp [inject,Params.entry,markEq]

end Table

end IIR

/-! The three signature constructors, the pre-fixed point test and the registration
rules are all bounded tests in the model. -/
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

theorem Seen.solid (q : Seen v s R) (h : Seen v s c) :
    Seen v s (fun t => Solid m (R t) (c t)) := by
  refine (q.based h).and ?_
  apply Seen.all
  apply Seen.all
  have r := q.down.down
  have k := h.down.down
  exact (r.roll k (r.sigRel k) (Seen.new _ _).down (Seen.new ..)).imp
    (r.sig k (Seen.new _ _).down (Seen.new ..))

theorem Seen.stepSig (q : Seen v s R) (h : Seen v s c) (e : Seen v s x) (t : Seen v s y) :
    Seen v s (fun z => SigStep m (R z) (c z) (x z) (y z)) :=
  (q.based h).and (q.roll h (q.sigRel h) e t)

theorem Local.inject {p : Rules A} (h : Local v p) : Local v (Table.inject m p) where
  valid := by
    intro X s T k b q
    simp only [Table.inject,schema,mark]
    repeat' first | apply h.valid | apply Seen.solid | arithmetic_fact | apply Seen.params
  rel := by
    intro X s T k x y b q l r
    simp only [Table.inject,schema,mark]
    repeat' first | apply h.rel | apply Seen.sig | arithmetic_fact | apply Seen.params
  more := by
    intro X s T k b q
    simp only [Table.inject,Params.entry,Params.code,schema,mark]
    repeat' first | apply h.more | apply Seen.stepSig | arithmetic_fact | apply Seen.params

theorem extend {p : Rules A} (t : FiniteRules m p) : FiniteRules m (Table.inject m p) :=
  fun v => (t v).inject

end
end Arithmetic

end IIR

/-! Given the universe of any specified small level and a prepared output family, form
the signature code and verify the extension of the issued code. -/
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

theorem Series.usable (s : Series m p n T) (i : Nat) (b : i < n) :
    Usable m T (tower m i) := by
  obtain ⟨R,h,q,e⟩ := s.lower i b
  refine ⟨(s.checks.below _).mpr b,?_⟩
  rw [e]
  exact fun _ _ h => Stable.eq q.stable h

theorem matchOutput {A : Type} {m : Machine A} {T : Predicate A} {i j u x y : A}
    (h : Same m T i j) (g : Over m T i x y) :
    Align m T T ⟨u,i,x⟩ ⟨u,j,y⟩ where
  small := rfl
  data _ := rfl
  index := h.1.2.2
  output a := g.fiber (h.2.left a)

include series law in
theorem sigAt {i : Nat} (b : i < n) {I J O P}
    (h : TypeEq (machine f) T I J) (g : Over (machine f) T I O P) :
    TypeEq (machine f) T
      (schema (machine f) (tower (machine f) i) I O)
      (schema (machine f) (tower (machine f) i) J P) := by
  have s := series.checks.sound h.1
  have v := series.usable _ b
  exact formSig (u := ⟨tower (machine f) i,I,O⟩) (v := ⟨tower (machine f) i,J,P⟩)
    series law ⟨v,g.left ⟨h.1,s⟩⟩ ⟨v,g.right ⟨h,s⟩⟩ (matchOutput ⟨h,s⟩ g)

end
end Table

end IIR

/-! Equivalent index and output families yield equal signature types in the specified
universe of the given level sequence. -/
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

theorem highSig {i j : Nat} (b : i < j) (l : j < n)
    {I J O P : Digits M w}
    (h : Q (machine f) T (tower (machine f) j) I J)
    (g : ∀ x y, Q (machine f) T I x y → LiftRel (Q (machine f) T (tower (machine f) j))
      ((machine f).ap O x) ((machine f).ap P y)) :
    Q (machine f) T (tower (machine f) j)
      (schema (machine f) (tower (machine f) i) I O)
      (schema (machine f) (tower (machine f) i) J P) := by
  obtain ⟨S,s,_,q,k,o⟩ := series.align l (Nat.le_refl j) _ _ _ _ h g
  rw [q]
  exact sigAt s law b k o

end
end Table

end IIR
