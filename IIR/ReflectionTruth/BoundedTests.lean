module

public import IIR.ReflectionTruth.Satisfaction

@[expose] public section

set_option autoImplicit false

section
/-! Preserve the coordinate map for parameters and interpret every quantifier over the
specified set. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Relativized
open LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

def clip : {k l : Nat} → Fin l → SetLogic.Ren k l → Code k → Code l
  | _, _, _, r, .mem a b => .mem (r a) (r b)
  | _, _, d, r, .deny p => .deny (clip d r p)
  | _, _, d, r, .meet p q => .meet (clip d r p) (clip d r q)
  | _, _, d, r, .seek y p =>
    .seek d (.meet (.mem 0 (r y).succ) (clip d.succ (SetLogic.up r) p))

omit [Recipes] [Book] [WithTrees] in
theorem restrictNo (d : Fin l) (P : SetLogic.F l) :
    SetLogic.restrict d (SetLogic.neg P) = SetLogic.neg (SetLogic.restrict d P) := by
  induction P with
  | and _ _ a b | or _ _ a b => simp only [SetLogic.neg,SetLogic.restrict,a,b]
  | all _ a | ex _ a => simp only [SetLogic.neg,SetLogic.restrict,SetLogic.ball,SetLogic.bex,a]
  | _ => rfl

omit [Recipes] [Book] [WithTrees] in
theorem clipOf (d : Fin l) (r : SetLogic.Ren k l) (P : Code k) :
    Bounded.formula (clip d r P) =
      SetLogic.restrict d (SetLogic.ren r (Bounded.formula P)) := by
  induction P generalizing l with
  | mem => rfl
  | deny _ h =>
    rw [clip,Bounded.formula,Bounded.formula,SetLogic.ren_neg,restrictNo,h]
  | meet _ _ a b =>
    rw [clip,Bounded.formula,Bounded.formula,SetLogic.ren,SetLogic.restrict,a,b]
  | seek _ _ p =>
    simp only [clip,Bounded.formula,SetLogic.bex,SetLogic.ren,SetLogic.restrict,p]
    rfl

end Relativized
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Use a transitive domain at each position. Require membership only for parameters
used by the original formula. The domain name need not belong to itself. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Relativized
open LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

def Transmits (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X)
    (z : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x y : Obj Y},
    Arrow L E m → Here L (N.to m) v → TermAt L x (Name i (F ∘ m)) →
    TermAt L y (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) y (z ∘ m)) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x y) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x (z ∘ m)) v

structure Based (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X)
    (d : Fin l) (r : SetLogic.Ren k l) (η : Fin l → Obj X) (w : Obj X) : Prop where
  s : Sense E i j F N D
  env : Env E i F η
  here : Here E N w
  down : Transmits E i j F N D (η d)
  stored : TogetherIn E i j F N D (η d) (η ∘ r) w

namespace Based
variable (h : Based E i j F N D d₁ g₁ η w)
include h
omit [WithTrees] in
theorem source : Env E i F (η ∘ g₁) := fun t => h.env (g₁ t)

theorem jump [Deep j] [Deep i] {v : Obj Y} (r : Arrow L E m)
    (v₀ : Here L (N.to m) v) (e : Way L (N.to m) (w ∘ m) v) :
    Based L i j (F ∘ m) (N.to m) (D ∘ m) d₁ g₁ (change η m) v :=
  ⟨h.s.pull r,h.env.pull r,v₀,fun u => h.down (r.comp u),
    h.stored.later h.s h.source (h.env d₁) h.here r v₀ e⟩

omit [WithTrees] in
theorem more (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x (η d₁)) w) :
    Based E i j F N D d₁.succ (SetLogic.up g₁) (SetLogic.cons x η) w := by
  refine ⟨h.s,h.env.more x₀,h.here,h.down,?_⟩
  rw [SetLogic.cons_up]
  exact TogetherIn.more h.stored x₁

end Based
end Relativized
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Prove both directions of the bounded interpretation under change of base and
arbitrary reindexing of parameters. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Relativized
open LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

def Exact (p : Code k) :=
  ∀ {X : Type} {E : Base X} {i j l : Nat} [Deep i] [Deep j] {F : Obj X} {N : Room X}
    {D : Grid X} {d : Fin l} {r : SetLogic.Ren k l} {η : Fin l → Obj X} {w : Obj X},
    Based E i j F N D d r η w →
    (Meant E i j F N D (clip d r p) η w ↔
      Meant E i j F N D p (η ∘ r) w)

theorem joined [Deep i] [Deep j] (s : Sense E i j F N D) (e : Env E i F ρ) (w₀ : Here E N w)
    (p q : Code k) :
    Meant E i j F N D (.meet p q) ρ w ↔
      Meant E i j F N D p ρ w ∧ Meant E i j F N D q ρ w :=
  paired (Meant.valid s e p) (Meant.valid s e q) w₀

omit [WithTrees] in
theorem apart [Deep j] [Deep i] (h : Based E i j F N D d₁ g₁ η w)
    (p : Code (k+1)) (a : Exact p)
    (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x (η d₁)) w) :
    Meant E i j F N D (clip d₁.succ (SetLogic.up g₁) p) (SetLogic.cons x η) w ↔
      Meant E i j F N D p (SetLogic.cons x (η ∘ g₁)) w := by
  have b := a (h.more x₀ x₁)
  rw [SetLogic.cons_up] at b
  exact b

end Relativized
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! For bounded existence only the passage from the original formula into the
subdomain uses transitivity. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Relativized
open LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

theorem seek (d : Fin k) (p : Code (k+1)) (a : Exact p) :
    Exact (.seek d p) := by
  intro X E i j l di dj F N D u r ρ w h
  rw [clip]
  constructor
  · intro y
    refine y.choose h.s h.env h.here (Meant.valid h.s h.source (.seek d p)) ?_
    intro Y L m v x j₀ v₀ b x₀ x₁ z
    rw [Bounded.shiftVal]
    let q := h.jump j₀ v₀ b
    obtain ⟨c,f⟩ := (joined q.s (q.env.more x₀) v₀ _ _).mp z
    exact Meant.item q.s q.source v₀ x₀ c ((apart q p a x₀ x₁).mp f)
  · intro y
    let c := Code.meet (.mem 0 (r d).succ) (clip u.succ (SetLogic.up r) p)
    refine y.choose h.s h.source h.here (Meant.valid h.s h.env (.seek u c)) ?_
    intro Y L m v x j₀ v₀ b x₀ x₁ z
    rw [Bounded.shiftVal]
    let q := h.jump j₀ v₀ b
    have g := q.down (.refl L) v₀ x₀ (q.source d) (q.stored d) x₁
    exact Meant.item q.s q.env v₀ x₀ g ((joined q.s (q.env.more x₀) v₀ _ _).mpr
      ⟨x₁,(apart q p a x₀ g).mpr z⟩)

end Relativized
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! To preserve negation, apply the result for the subformula anew at each successor.
Its truth at the current position alone does not justify the argument there. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Relativized
open LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

theorem flip (p : Code k) (a : Exact p) : Exact (.deny p) := by
  intro X E i j l di dj F N D u r ρ w h
  rw [clip]
  constructor
  · intro y
    refine h.s.site.dismiss (Meant.valid h.s h.source p).typed h.here ?_
    intro Y L m v j₀ v₀ b z
    rw [Bounded.shiftVal] at z
    let q := h.jump j₀ v₀ b
    exact q.s.site.against (Meant.valid q.s q.env (clip u r p)).typed v₀
      (y.push h.s h.env h.here j₀ v₀ b) ((a q).mpr z)
  · intro y
    refine h.s.site.dismiss (Meant.valid h.s h.env (clip u r p)).typed h.here ?_
    intro Y L m v j₀ v₀ b z
    rw [Bounded.shiftVal] at z
    let q := h.jump j₀ v₀ b
    exact q.s.site.against (Meant.valid q.s q.source p).typed v₀
      (y.push h.s h.source h.here j₀ v₀ b) ((a q).mp z)

theorem exactClip (p : Code k) : Exact p := by
  induction p with
  | mem => intro;intros;exact Iff.rfl
  | deny q a => exact flip q a
  | meet p q a b =>
    intro X E i j l di dj F N D u r ρ w h
    rw [clip,joined h.s h.env h.here,joined h.s h.source h.here,a h,b h]
  | seek d q a => exact seek d q a

end Relativized
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Renaming commutes with relativisation of the object formula. Parameters retain
their reverse de Bruijn indexing throughout. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Relativized
open LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

omit [Recipes] [Book] [WithTrees] in
theorem renRestrict (r : SetLogic.Ren k l) (d : Fin k) (A : SetLogic.F k) :
    SetLogic.ren r (SetLogic.restrict d A) =
      SetLogic.restrict (r d) (SetLogic.ren r A) := by
  induction A generalizing l with
  | and _ _ a b | or _ _ a b => simp only [SetLogic.ren,SetLogic.restrict,a,b]
  | all _ a | ex _ a =>
    simp only [SetLogic.ren,SetLogic.restrict,SetLogic.ball,SetLogic.bex,a]
    rfl
  | _ => rfl

omit [Recipes] [Book] [WithTrees] in
theorem renamed (r : SetLogic.Ren k l) (p : Code k) :
    Bounded.formula (LocalTruth.relabel r p) = SetLogic.ren r (Bounded.formula p) := by
  induction p generalizing l with
  | mem => rfl
  | deny _ a => rw [LocalTruth.relabel,Bounded.formula,Bounded.formula,SetLogic.ren_neg,a]
  | meet _ _ a b => rw [LocalTruth.relabel,Bounded.formula,Bounded.formula,SetLogic.ren,a,b]
  | seek _ _ a =>
    simp only [LocalTruth.relabel,Bounded.formula,SetLogic.ren,SetLogic.bex,a]
    rfl

omit [Recipes] [Book] [WithTrees] in
theorem formulaAll (d : Fin k) (p : Code (k+1)) :
    Bounded.formula (LocalTruth.each d p) = SetLogic.ball d (Bounded.formula p) := by
  simp only [LocalTruth.each,Bounded.formula,SetLogic.bex,SetLogic.neg,SetLogic.ball,SetLogic.neg_neg]

omit [Recipes] [Book] [WithTrees] in
theorem formulaInto (p q : Code k) :
    Bounded.formula (LocalTruth.into p q) = SetLogic.imp (Bounded.formula p) (Bounded.formula q) := by
  simp only [LocalTruth.into,Bounded.formula,SetLogic.neg,SetLogic.imp,SetLogic.neg_neg]

end Relativized
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Take the universal closure of a standard formula with parameters, keeping the
exact syntax of the restriction operator. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Relativized
open LocalTruth

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

omit [Recipes] [Book] [WithTrees] in
theorem swapSuccessor (k : Nat) :
    (LocalTruth.swap k ∘ Fin.succ) = SetLogic.up (Fin.succ : SetLogic.Ren k (k+1)) := by
  funext t
  cases t using Fin.cases <;> rfl

omit [Recipes] [Book] [WithTrees] in
theorem wrapOf (p : Code (k+2)) {A : SetLogic.F (k+1)}
    (h : Bounded.formula p = Tower.limit A) :
    Bounded.formula (LocalTruth.wrap p) = Tower.limit (.all A) := by
  unfold LocalTruth.wrap
  rw [formulaAll,renamed,h]
  unfold Tower.limit SetLogic.wk
  rw [renRestrict,SetLogic.ren_comp,swapSuccessor]
  rfl

omit [Recipes] [Book] [WithTrees] in
theorem foldOf (p : Code (k+1)) {A : SetLogic.F k}
    (h : Bounded.formula p = Tower.limit A) :
    Bounded.formula (foldCode p) = Tower.limit (SetLogic.close A) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (LocalTruth.wrap p) (wrapOf p h)

def output (p : Code (k+1)) : Code (k+1) :=
  .seek 0 (clip (Fin.succ 0) (SetLogic.up Fin.succ) p)

omit [Recipes] [Book] [WithTrees] in
theorem formulaOutput (p : Code (k+1)) :
    Bounded.formula (output p) = Tower.limit (.ex (Bounded.formula p)) := by
  rw [output,Bounded.formula,clipOf]
  rfl

end Relativized
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

end

/-! A pure existential formula restricted to a subdomain is equivalent to relative
existence there for its original matrix. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def search (d : Fin l) (r : SetLogic.Ren k l) (b : Code (k+1)) :=
  Code.seek d (clip d.succ (SetLogic.up r) b)

omit [Recipes] [Book] [WithTrees] in
theorem searchOf (d : Fin l) (r : SetLogic.Ren k l) (b : Code (k+1)) :
    Bounded.formula (search d r b) =
      SetLogic.restrict d (SetLogic.ren r (.ex (Bounded.formula b))) := by
  rw [search,Bounded.formula,clipOf]
  rfl

theorem answer [Deep i] [Deep j] (h : Based E i j F N D d₁ g₁ η w) (b : Code (k+1)) :
    Meant E i j F N D (search d₁ g₁ b) η w ↔
      Meant E i j F N D (.seek d₁ (LocalTruth.relabel (SetLogic.up g₁) b)) η w := by
  let s := h.s
  constructor
  · intro z
    refine z.choose s h.env h.here (Meant.valid s h.env _) ?_
    intro Y L m v x r v₀ e x₀ u q
    rw [Bounded.shiftVal]
    let t := h.jump r v₀ e
    refine Meant.item t.s t.env v₀ x₀ u ?_
    rw [Meant,rewire,SetLogic.cons_up]
    exact (apart t b (exactClip b) x₀ u).mp q
  · intro z
    refine z.choose s h.env h.here (Meant.valid s h.env _) ?_
    intro Y L m v x r v₀ e x₀ u q
    rw [Bounded.shiftVal]
    let t := h.jump r v₀ e
    rw [Meant,rewire,SetLogic.cons_up] at q
    refine Meant.item t.s t.env v₀ x₀ u ?_
    exact (apart t b (exactClip b) x₀ u).mpr q

end Tax
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Encode totality in the same domain by the original formula. The two variables of
the totality assertion precede the parameters, which retain their original order. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def ask (d : Fin l) (r : SetLogic.Ren k l) (P : Code (k+2)) :=
  LocalTruth.each d (search d.succ (SetLogic.up r) P)

omit [Recipes] [Book] [WithTrees] in
theorem askOf (d : Fin l) (r : SetLogic.Ren k l) (P : Code (k+2)) :
    Bounded.formula (ask d r P) =
      SetLogic.restrict d (SetLogic.ren r (.all (.ex (Bounded.formula P)))) := by
  rw [ask,formulaAll,searchOf]
  rfl

theorem asked [Deep i] [Deep j] (h : Based E i j F N D d₁ g₁ η w) (P : Code (k+2)) :
    Meant E i j F N D (ask d₁ g₁ P) η w ↔
      AllSolved E i j F N D (Bounded.binary i j F N D P (η ∘ g₁)) (η d₁) (η d₁) w := by
  rw [← readColumn h.s h.env h.here P g₁ d₁ d₁]
  constructor
  · intro u
    refine Meant.all h.s h.env h.here ?_
    intro Y L m v x r v₀ g x₀ x₁
    let t := h.jump r v₀ g
    let q := (u.push h.s h.env h.here r v₀ g).member t.s t.env t.here x₀ x₁
    exact (answer (t.more x₀ x₁) P).mp q
  · intro u
    refine Meant.all h.s h.env h.here ?_
    intro Y L m v x r v₀ g x₀ x₁
    let t := h.jump r v₀ g
    let q := (u.push h.s h.env h.here r v₀ g).member t.s t.env t.here x₀ x₁
    exact (answer (t.more x₀ x₁) P).mpr q

end Tax
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Reduce the premise of internal collection to totality in the same domain.
Membership of x in the domain and transitivity remove the sole additional restriction. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def prior (x d : Fin l) (r : SetLogic.Ren k l) (P : Code (k+2)) :=
  LocalTruth.each d (LocalTruth.into (.mem 0 x.succ) (search d.succ (SetLogic.up r) P))

omit [Recipes] [Book] [WithTrees] in
theorem priorOf (x d : Fin l) (r : SetLogic.Ren k l) (P : Code (k+2)) :
    Bounded.formula (prior x d r P) =
      SetLogic.restrict d (SetLogic.ball x (.ex (SetLogic.ren (SetLogic.up (SetLogic.up r)) (Bounded.formula P)))) := by
  rw [prior,formulaAll,formulaInto,searchOf]
  rfl

theorem recastPrior [Deep i] [Deep j] (h : Based E i j F N D d₁ g₁ η w) (P : Code (k+2))
    (e : Has E (member i j F N D (η x₁) (η d₁)) w)
    (z : Meant E i j F N D (prior x₁ d₁ g₁ P) η w) :
    Meant E i j F N D (LocalTruth.column P g₁ x₁ d₁) η w := by
  refine Meant.all h.s h.env h.here ?_
  intro Y L m v y r v₀ g y₀ y₁
  let t := h.jump r v₀ g
  let u := (h.s.memberAt (h.env x₁) (h.env d₁)).move r (h.here.pull r) v₀ g (e.pull r)
  let a := h.down r v₀ y₀ (t.env x₁) u y₁
  let b := (z.push h.s h.env h.here r v₀ g).member t.s t.env v₀ y₀ a
  exact (answer (t.more y₀ a) P).mp (b.mp t.s (t.env.more y₀) v₀ y₁)

end Tax
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! The original formula already bounds each reply by the witness set y. Only one
further bounded existential is needed outside it. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

omit [Recipes] [Book] [WithTrees] in
theorem rewriteTwice {n : Nat} (f : SetLogic.Ren l n) (r : SetLogic.Ren k l) (P : Code k) :
    LocalTruth.relabel f (LocalTruth.relabel r P) = LocalTruth.relabel (f ∘ r) P := by
  induction P generalizing l n with
  | mem => rfl
  | deny _ h => simp only [LocalTruth.relabel,h]
  | meet _ _ a b => simp only [LocalTruth.relabel,a,b]
  | seek _ p h =>
    simp only [LocalTruth.relabel,h,SetLogic.up_comp]
    rfl

def small (P : Code (k+2)) :=
  LocalTruth.column P SetLogic.shift₂ (Fin.succ 0) 0

def store (P : Code (k+2)) :=
  search (l:=k+2) (Fin.succ 0) (SetLogic.up Fin.succ) (small P)

omit [Recipes] [Book] [WithTrees] in
theorem storeOf (P : Code (k+2)) :
    Bounded.formula (store P) =
      SetLogic.restrict (Fin.succ 0)
        (SetLogic.ren (SetLogic.up Fin.succ) (.ex
          (SetLogic.ball 1 (SetLogic.bex 1 (SetLogic.ren (SetLogic.up (SetLogic.up SetLogic.shift₂)) (Bounded.formula P)))))) := by
  rw [store,searchOf,small,LocalTruth.column,formulaAll,Bounded.formula,LocalTruth.slot,Relativized.renamed]
  rfl

omit [Recipes] [Book] [WithTrees] in
theorem unpack (P : Code (k+2)) :
    LocalTruth.relabel (SetLogic.up (SetLogic.up Fin.succ)) (small P) = LocalTruth.found P := by
  unfold small LocalTruth.found LocalTruth.column LocalTruth.each LocalTruth.slot
  simp only [LocalTruth.relabel,rewriteTwice,SetLogic.up_comp]
  rfl

end Tax
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Use the exact syntax of the relativised SetLogic.collect, including universal
closure. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def trigger (P : Code (k+2)) :=
  prior (l:=k+2) 0 (Fin.succ 0) SetLogic.shift₂ P

def row (P : Code (k+2)) := LocalTruth.into (trigger P) (store P)
def clause (P : Code (k+2)) := LocalTruth.each 0 (row P)
def exactCode (P : Code (k+2)) := foldCode (clause P)

def before (A : SetLogic.F (k+2)) :=
  SetLogic.ball (n:=k+1) 0 (.ex (SetLogic.ren (SetLogic.up (SetLogic.up Fin.succ)) A))

def after (A : SetLogic.F (k+2)) :=
  SetLogic.F.ex (n:=k+1) (SetLogic.ball 1 (SetLogic.bex 1 (SetLogic.ren (SetLogic.up (SetLogic.up SetLogic.shift₂)) A)))

omit [Recipes] [Book] [WithTrees] in
theorem triggerOf (P : Code (k+2)) :
    Bounded.formula (trigger P) =
      SetLogic.restrict (Fin.succ 0) (SetLogic.ren (SetLogic.up Fin.succ) (before (Bounded.formula P))) := by
  rw [trigger,priorOf]
  unfold before
  rw [SetLogic.ball,SetLogic.ball,SetLogic.ren,SetLogic.ren,SetLogic.ren,SetLogic.ren,SetLogic.ren_comp,
    SetLogic.up_comp,SetLogic.up_comp]
  rfl

omit [Recipes] [Book] [WithTrees] in
theorem rowOf (P : Code (k+2)) :
    Bounded.formula (row P) =
      SetLogic.restrict (Fin.succ 0) (SetLogic.ren (SetLogic.up Fin.succ)
        (SetLogic.imp (before (Bounded.formula P)) (after (Bounded.formula P)))) := by
  rw [row,formulaInto,triggerOf,storeOf,SetLogic.imp,SetLogic.imp,SetLogic.ren,SetLogic.ren_neg,
    SetLogic.restrict,restrictNo]
  rfl

omit [Recipes] [Book] [WithTrees] in
theorem clauseOf (P : Code (k+2)) :
    Bounded.formula (clause P) = Tower.limit (SetLogic.collect (Bounded.formula P)) := by
  rw [clause,formulaAll,rowOf]
  rfl

omit [Recipes] [Book] [WithTrees] in
theorem exactCodeOf (P : Code (k+2)) :
    Bounded.formula (exactCode P) =
      SetLogic.restrict 0 (SetLogic.embed (SetLogic.close (SetLogic.collect (Bounded.formula P)))) := by
  rw [exactCode,foldOf _ (clauseOf P)]
  have e : (Fin.succ : SetLogic.Ren 0 1) = Fin.elim0 := by funext x;exact Fin.elim0 x
  unfold Tower.limit SetLogic.wk
  rw [e]
  rfl

end Tax
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! On a single table pass from a collection certificate to the original closed
collection sentence. The input set x needs only relative membership in the domain,
with no chosen address. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

theorem shift [Deep i] [Deep j] (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (P : Code (k+2))
    (e : Env E i F ρ) (w₀ : Here E N w) (a : TogetherIn E i j F N D z ρ w)
    (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x z) w)
    (q : Meant E i j F N D (LocalTruth.account P) (SetLogic.cons x (SetLogic.cons z ρ)) w)
    (v : Meant E i j F N D (trigger P) (SetLogic.cons x (SetLogic.cons z ρ)) w) :
    Meant E i j F N D (store P) (SetLogic.cons x (SetLogic.cons z ρ)) w := by
  let b := (e.more z₀).more x₀
  have u : Based E i j F N D (Fin.succ 0) SetLogic.shift₂
      (SetLogic.cons x (SetLogic.cons z ρ)) w := ⟨s,b,w₀,h,a⟩
  have m := recastPrior (x₁:=0) u P x₁ v
  have n := q.mp s b w₀ m
  have r : Based E i j F N D (0 : Fin (k+1)) (Fin.succ : SetLogic.Ren k (k+1))
      (SetLogic.cons z ρ) w := ⟨s,e.more z₀,w₀,h,a⟩
  apply (answer (r.more x₀ x₁) (small P)).mpr
  rw [unpack]
  exact n

end Tax
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Apply the original formula within the same domain for every input x and every
later point satisfying the premise. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

theorem fromRecord [Deep i] [Deep j] (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (P : Code (k+2))
    (e : Env E i F ρ) (w₀ : Here E N w) (p : TogetherIn E i j F N D z ρ w)
    (q : Meant E i j F N D (LocalTruth.ledger P) (SetLogic.cons z ρ) w) :
    Meant E i j F N D (clause P) (SetLogic.cons z ρ) w := by
  refine Meant.all s (e.more z₀) w₀ ?_
  intro Y L m v x r v₀ t x₀ x₁
  have b := (q.push s (e.more z₀) w₀ r v₀ t).member
    (s.pull r) ((e.more z₀).pull r) v₀ x₀ x₁
  rw [Bounded.consChange] at b ⊢
  let u := ((e.pull r).more (z₀.pull r)).more x₀
  refine Meant.intro (s.pull r) u v₀ ?_
  intro Z K n y a y₀ g d
  let k := r.comp a
  let f := s.site.chain k (w₀.pull k) (v₀.pull a) y₀ (t.pull a) g
  let x₂ := ((s.pull r).memberAt x₀ (z₀.pull r)).move a (v₀.pull a) y₀ g (x₁.pull a)
  have c := b.push (s.pull r) u v₀ a y₀ g
  rw [Bounded.consChange,Bounded.consChange] at c d ⊢
  exact shift (s.pull k) (z₀.pull k) (fun q => h (k.comp q)) P (e.pull k) y₀
    (p.later s e z₀ w₀ k y₀ f) (x₀.pull a) x₂ c d

end Tax
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Instantiate the universal closure one member parameter at a time. Each step needs
only the successors of the current position, with no prior assumption throughout the
field. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def Reissue (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X)
    (z : Obj X) (C B : Code (k+1)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {η : Fin k → Obj Y},
    Arrow L E m → Here L (N.to m) v → Env L i (F ∘ m) η →
      TogetherIn L i j (F ∘ m) (N.to m) (D ∘ m) (z ∘ m) η v →
      Meant L i j (F ∘ m) (N.to m) (D ∘ m) C (SetLogic.cons (z ∘ m) η) v →
      Meant L i j (F ∘ m) (N.to m) (D ∘ m) B (SetLogic.cons (z ∘ m) η) v

theorem up [Deep i] [Deep j] {C B : Code (k+2)} (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Reissue E i j F N D z C B) :
    Reissue E i j F N D z (LocalTruth.wrap C) (LocalTruth.wrap B) := by
  intro Y L m v θ r v₀ p d q
  let e := p.more (z₀.pull r)
  refine Meant.all (s.pull r) e v₀ ?_
  intro Z K n u y a u₀ g y₀ j₀
  have t := (q.push (s.pull r) e v₀ a u₀ g).member (s.pull (r.comp a))
    (e.pull a) u₀ y₀ j₀
  rw [Meant,Bounded.consChange,rewire,swapAt] at t ⊢
  let x := d.later (s.pull r) p (z₀.pull r) v₀ a u₀ g
  exact h (r.comp a) u₀ ((p.pull a).more y₀) (TogetherIn.more x j₀) t

theorem reissue [Deep i] [Deep j] {C B : Code (k+1)} (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E N w) (h : Reissue E i j F N D z C B)
    (v : Meant E i j F N D (foldCode C) (unitEnv z) w) :
    Meant E i j F N D (foldCode B) (unitEnv z) w := by
  induction k with
  | zero =>
    exact h (.refl E) (η:=Fin.elim0) w₀ (fun z => Fin.elim0 z) (fun z => Fin.elim0 z) v
  | succ k ih => exact ih (up s z₀ h) v

end Tax
end VTree.Guard.Outer

end Annotated.Layered.Mahlo
