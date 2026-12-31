module

public import IIR.Sites.Semantics

@[expose] public section

set_option autoImplicit false

/-! Interpret each quantifier in the domain by assigning members to its variables. The
elimination rules for negation, implication and existence still range over all
successors at the same level. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem pushAt (a : Step flat w v) (p : At w ρ A) :
    At v (move a ρ) A := (localDiagram.val A).push (w:=w) (v:=v) (ρ:=ρ) a p

theorem moveCons (a : Step flat w v) (x : w.D) (ρ : w.args k) :
    move a (cons x ρ) = cons (send a x) (move a ρ) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem progress (a : Step flat w v) (p : Real w d ρ A) :
    Real v (send a d) (move a ρ) A := by
  let h := pushAt a (A:=limit A) (ρ:=cons d ρ) p
  rw [moveCons] at h
  exact h

theorem atNeg (w : World) (ρ : w.args k) (A : F k) :
    At w ρ (neg A) ↔ ∀ {v} (a : Step flat w v), At v (move a ρ) A → v.endAt := by
  change (localDiagram.val (neg A)).atW (w:=w) ρ ↔ _
  rw [Diagram.opposite]
  rfl

theorem realNeg (d : w.D) (ρ : w.args k) (A : F k) :
    Real w d ρ (neg A) ↔ ∀ {v} (a : Step flat w v),
      Real v (send a d) (move a ρ) A → v.endAt := by
  unfold Real
  rw [limitNeg,atNeg]
  simp only [moveCons]

theorem realImp (d : w.D) (ρ : w.args k) (A B : F k) :
    Real w d ρ (imp A B) ↔
      ∀ {v} (a : Step flat w v), Real v (send a d) (move a ρ) A →
        Real v (send a d) (move a ρ) B := by
  unfold Real
  rw [limitImpl]
  constructor
  · intro h v a
    have z : At v (move a (cons d ρ)) (imp (limit A) (limit B)) := pushAt (ρ:=cons d ρ) (A:=imp (limit A) (limit B)) a h
    rw [moveCons] at z
    exact Diagram.applyAt (d:=localDiagram) (w:=v) (A:=limit A) (B:=limit B)
      (ρ:=cons (send a d) (move a ρ)) z
  · intro g
    apply Diagram.imply (d:=localDiagram) (w:=w) (A:=limit A) (B:=limit B) (ρ:=cons d ρ)
    intro v a
    rw [Frame.insert (M:=frame flat) (w:=w) (v:=v) (ρ:=ρ) a d]
    exact g a

theorem realAll (d : w.D) (ρ : w.args k) (A : F (k+1)) :
    Real w d ρ (.all A) ↔ ∀ {v} (a : Step flat w v) (x : v.D),
      inside v x (send a d) → Real v (send a d) (cons x (move a ρ)) A := by
  let R := SetLogic.restrict 1 (ren (up Fin.succ) A)
  change At w (cons d ρ) (ball 0 R) ↔ _
  constructor
  · intro h v a x p
    have t : At v (move a (cons d ρ)) (ball 0 R) := pushAt (ρ:=cons d ρ) (A:=ball 0 R) a h
    rw [moveCons] at t
    exact (added (w:=v) (send a d) x (move a ρ) A).mp (Diagram.read (M:=frame flat) (d:=localDiagram) (w:=v) (x:=0)
      (ρ:=cons (send a d) (move a ρ)) (B:=R) t x p)
  · intro h
    refine Diagram.bounded (d:=localDiagram) (w:=w) (x:=0) (ρ:=cons d ρ) (B:=R) ?_
    intro v a x p
    rw [Frame.insert (M:=frame flat) (w:=w) (v:=v) (ρ:=ρ) a d]
    exact (added _ _ _ _).mpr (h a x p)

theorem realNow {C : F (k+1)} (p : Real w d ρ (.all C)) (x : w.D) (h : inside w x d) :
    Real w d (cons x ρ) C := (realAll d ρ C).mp p (.stay _) x h

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Eliminate internal existence against denial at any future position. No single
choice of witnesses for all inputs is made. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

def Reject (w : World) (d : w.D) (ρ : w.args k) (C : F (k+1)) :=
  ∀ {v} (a : Step flat w v) (x : v.D), inside v x (send a d) →
    Real v (send a d) (cons x (move a ρ)) C → v.endAt

theorem missed (d : w.D) (ρ : w.args k) (C : F (k+1)) :
    Real w d ρ (.all (neg C)) ↔ Reject w d ρ C := by
  rw [realAll]
  constructor
  · intro p v a x e
    exact (realNeg _ _ _).mp (p a x e) (.stay _)
  · intro h v a x e
    apply (realNeg _ _ _).mpr
    intro u b
    rw [moveCons]
    exact h (.comp a b) (send b x) (persist b e)

theorem realEx (d : w.D) (ρ : w.args k) (C : F (k+1)) :
    Real w d ρ (.ex C) ↔ ∀ {v} (a : Step flat w v),
      Reject v (send a d) (move a ρ) C → v.endAt := by
  have e : SetLogic.F.ex C = neg (.all (neg C)) := by simp only [neg,Bounded.involution]
  rw [e,realNeg]
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr (missed _ _ _) Iff.rfl

end VTree.Tower

end Annotated.Layered.Mahlo

/-! In a transitive domain a member can instantiate a restricted quantifier directly.
If the bounding set belongs to the domain, transitivity puts each new witness there
too. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

def Hereditary (w : World) (d : w.D) :=
  ∀ {v} (a : Step flat w v) (x y : v.D), inside v x (send a d) → inside v y x →
    inside v y (send a d)
def Within (w : World) (d : w.D) (ρ : w.args k) := ∀ t, inside w (ρ t) d

theorem Hereditary.sendOn (h : Hereditary w d) (a : Step flat w v) :
    Hereditary v (send a d) := fun {_} b => h (.comp a b)
theorem Within.sendOn (h : Within w d ρ) (a : Step flat w v) : Within v (send a d) (move a ρ) :=
  fun t => persist a (h t)
omit [WithTrees] in
theorem Within.more (h : Within w d ρ) (p : inside w x d) : Within w d (cons x ρ) := by
  intro t
  cases t using Fin.cases with
  | zero => exact p
  | succ t => exact h t

theorem realBall (h : Hereditary w d) (ρ : w.args k) (i : Fin k) (C : F (k+1))
    (p : inside w (ρ i) d) : Real w d ρ (ball i C) ↔
      ∀ {v} (a : Step flat w v) (x : v.D), inside v x (send a (ρ i)) →
        Real v (send a d) (cons x (move a ρ)) C := by
  change Real w d ρ (.all (imp (.mem 0 i.succ) C)) ↔ _
  rw [realAll]
  constructor
  · intro f v a x r
    let q := h a (send a (ρ i)) x (persist a p) r
    exact (realImp (send a d) (cons x (move a ρ)) (.mem 0 i.succ) C).mp (f a x q) (.stay _) r
  · intro f v a x _
    rw [realImp]
    intro u b
    rw [moveCons]
    exact f (.comp a b) (send b x)

def RejectBelow (w : World) (d x : w.D) (ρ : w.args k) (C : F (k+1)) :=
  ∀ {v} (a : Step flat w v) (z : v.D), inside v z (send a x) →
    Real v (send a d) (cons z (move a ρ)) C → v.endAt

theorem realBex (h : Hereditary w d) (ρ : w.args k) (i : Fin k) (C : F (k+1))
    (p : inside w (ρ i) d) :
    Real w d ρ (bex i C) ↔ ∀ {v} (a : Step flat w v),
      RejectBelow v (send a d) (send a (ρ i)) (move a ρ) C → v.endAt := by
  unfold bex
  rw [realEx]
  constructor
  · intro g v a f
    apply g a
    intro u b z _ q
    exact f b z q.1 q.2
  · intro g v a f
    apply g a
    intro u b z r t
    have i₀ := persist (Step.comp a b) p
    exact f b z (h (.comp a b) _ z i₀ r) ⟨r,t⟩

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Bounded absoluteness in a transitive domain allows the domain of interpretation to
change. Every parameter used must belong to that domain. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

def RejectOutside (w : World) (x : w.D) (ρ : w.args k) (C : F (k+1)) :=
  ∀ {v} (a : Step flat w v) (z : v.D), inside v z (send a x) →
    At v (cons z (move a ρ)) C → v.endAt

theorem atBex (w : World) (ρ : w.args k) (i : Fin k) (C : F (k+1)) :
    At w ρ (bex i C) ↔ ∀ {v} (a : Step flat w v),
      RejectOutside v (send a (ρ i)) (move a ρ) C → v.endAt := by
  constructor
  · intro h v a f
    apply h a
    intro u b z t r
    change At t (move r (cons z (move b (move a ρ)))) (.and (.mem 0 i.succ) C) → _
    erw [moveCons r z (move b (move a ρ))]
    intro h₀
    exact f (.comp b r) (send r z) h₀.1 h₀.2
  · intro h v a f
    apply h a
    intro u b z p q
    exact f b z (Step.stay _) ⟨p,q⟩

theorem absolute (C : Code k) (h : Hereditary w d) (f : Within w d ρ) :
    Real w d ρ (formula C) ↔ At w ρ (formula C) := by
  induction C generalizing w with
  | mem _ _ => exact Iff.rfl
  | meet _ _ a b => exact and_congr (a h f) (b h f)
  | deny C a =>
    rw [formula,realNeg,atNeg]
    constructor
    · intro g v e z
      exact g e ((a (h.sendOn e) (f.sendOn e)).mpr z)
    · intro g v e z
      exact g e ((a (h.sendOn e) (f.sendOn e)).mp z)
  | seek i C a =>
    rw [formula,realBex h ρ i _ (f i),atBex]
    constructor
    · intro g v e z
      apply g e
      intro u b x r
      let j := Step.comp e b
      exact fun p => z b x r
        ((a (h.sendOn j) ((f.sendOn j).more (h j _ _ (persist j (f i)) r))).mp p)
    · intro g v e z
      apply g e
      intro u b x r
      let j := Step.comp e b
      exact fun p => z b x r
        ((a (h.sendOn j) ((f.sendOn j).more (h j _ _ (persist j (f i)) r))).mpr p)

theorem matrixAbsolute (a : SetLogic.Matrix A) (h : Hereditary w d) (f : Within w d ρ) :
    Real w d ρ A ↔ At w ρ A := by
  obtain ⟨C,rfl⟩ := Bounded.reify a
  exact absolute C h f

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Eliminate a domain parameter by proving the conclusion for each preimage at every
successor. A fixed interpretation at the starting position would miss parameters
introduced by extension. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

variable {C : Code (k+2)} {b : w.D}

theorem stableReal (w : World) (d : w.D) (ρ : w.args k) (A : F k)
    (p : ∀ {v} (a : Step flat w v),
      (∀ {u} (b : Step flat v u),
        Real u (send b (send a d)) (move b (move a ρ)) A → u.endAt) → v.endAt) :
    Real w d ρ A := by
  refine (localDiagram.val (limit A)).stable (w:=w) (ρ:=cons d ρ) ?_
  intro v a r
  apply p a
  intro u b
  change _ → (frame flat).stop u
  have e : At u (move b (move a (cons d ρ))) (limit A) → u.endAt := r b
  erw [moveCons a d ρ,moveCons] at e
  exact e

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Closing the quantifiers requires only arbitrary arguments from the domain.
Transfer the conclusion to the IIR.Beth model, distinguishing successors at the same
level from those reached by moving to a higher level. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

variable {C : Code (k+2)} {b : w.D}

omit [Recipes] [Book] [WithTrees] in
theorem pureNeg (h : SetLogic.Pure A) : SetLogic.Pure (neg A) := by
  induction h with
  | pos => exact .negative
  | negative => exact .pos
  | both _ _ p q => exact .join p q
  | join _ _ p q => exact .both p q
  | each _ p => exact .some p
  | some _ p => exact .each p

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Form a pair of arbitrary old sets and a bound for the union of an old set. Use the
given witnesses directly in the bounded conclusion. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem boundAt (w : World) (ρ : w.args k) (i : Fin k) (C : F (k+1)) :
    At w ρ (ball i C) ↔ ∀ {v} (a : Step flat w v) (x : v.D), inside v x (send a (ρ i)) →
      At v (cons x (move a ρ)) C := by
  constructor
  · intro h v a x p
    exact Diagram.read (M:=frame flat) (d:=localDiagram) (B:=C) (x:=i) (w:=v)
      (ρ:=move a ρ) (pushAt (A:=ball i C) (ρ:=ρ) a h) x p
  · exact fun h => Diagram.bounded (M:=frame flat) (d:=localDiagram) (w:=w) (ρ:=ρ)
      (x:=i) (B:=C) h

theorem impAt (w : World) (ρ : w.args k) (A B : F k) :
    At w ρ (imp A B) ↔ ∀ {v} (a : Step flat w v), At v (move a ρ) A → At v (move a ρ) B := by
  constructor
  · intro h v a
    exact Diagram.applyAt (M:=frame flat) (d:=localDiagram) (w:=v) (ρ:=move a ρ)
      (A:=A) (B:=B) (pushAt (A:=imp A B) (ρ:=ρ) a h)
  · exact fun h => Diagram.imply (M:=frame flat) (d:=localDiagram) (w:=w) (ρ:=ρ)
      (A:=A) (B:=B) h

end VTree.Tower

end Annotated.Layered.Mahlo

/-! For a bounded formula with parameters, select children of the old name using its
guards. After a change of base, membership gives both old membership and the bounded
test at the transported parameters. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

omit [Recipes] [Book] [WithTrees] in
theorem matrixNeg (h : SetLogic.Matrix A) : SetLogic.Matrix (neg A) := by
  induction h with
  | pos => exact .negated
  | negated => exact .pos
  | both _ _ p q => exact .either p q
  | either _ _ p q => exact .both p q
  | every _ p => exact .some p
  | some _ p => exact .every p

omit [Recipes] [Book] [WithTrees] in
theorem matrixRen (h : SetLogic.Matrix A) (r : Ren k n) : SetLogic.Matrix (ren r A) := by
  induction h generalizing n with
  | pos => exact .pos
  | negated => exact .negated
  | both _ _ p q => exact .both (p r) (q r)
  | either _ _ p q => exact .either (p r) (q r)
  | @every _ x _ _ p => exact .every (x:=r x) (p (up r))
  | @some _ x _ _ p => exact .some (x:=r x) (p (up r))

theorem atRename (w : World) (ρ : w.args n) (f : Ren k n) (A : F k) :
    At w ρ (ren f A) ↔ At w (ρ ∘ f) A := by
  change localDiagram.Holds (w:=w) ρ _ ↔ _
  unfold Diagram.Holds
  rw [Diagram.renamed]
  rfl

variable (C : Code (k+1))

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Prove each bounded instance of KP separation with any finite number of old
parameters. Both inclusions use the same semantics for change of base. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem atBoth (w : World) (ρ : w.args k) (A B : F k) :
    At w ρ (.and A B) ↔ At w ρ A ∧ At w ρ B := Iff.rfl

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Extensionality holds in every transitive domain. At the given position read the
two inclusions under all open changes of base, then substitute equal names one
argument at a time. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem equalAt (ρ : w.args k) (i j : Fin k) :
    At w ρ (SetLogic.eqv i j) ↔ related w (ρ i) (ρ j) := by
  rw [SetLogic.eqv,atBoth,SetLogic.subeq,SetLogic.subeq,boundAt,boundAt,extent flat]
  constructor
  · exact fun g {_} a z => ⟨g.1 a z,g.2 a z⟩
  · exact fun g => ⟨fun {_} a z => (g a z).mp,fun {_} a z => (g a z).mpr⟩

theorem extBody (h : Hereditary w d) (ρ : w.args 3) (g : Within w d ρ) :
    Real w d ρ (imp (SetLogic.eqv 2 1) (imp (.mem 2 0) (.mem 1 0))) := by
  rw [realImp]
  intro v a f
  have e : At v (move a ρ) (SetLogic.eqv 2 1) :=
    (matrixAbsolute (.both (.every .pos) (.every .pos)) (h.sendOn a) (g.sendOn a)).mp f
  rw [equalAt] at e
  rw [realImp]
  intro u b
  exact (resize (relay b e) (relatedRefl (send b (send a (ρ 0))))).mp

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Prove open set induction for a bounded motive. At every successor in this domain
the premise can be applied repeatedly to all members available there. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

abbrev motive (w : World) (ρ : w.args k) (C : Code (k+1)) :=
  Bounded.openAt w.height w.height w.F w.room (words w.height w.room) C (values w ρ)

theorem openAfter (ρ : w.args k) (C : Code (k+1))
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (s : Here L (w.room.to m) t)
    (y : (w.after r s).D) :
    Has L (Place.right (motive w ρ C ∘ m) y.val) t ↔
      At (w.after r s) (cons y (w.past r s ∘ ρ)) (formula C) := by
  rw [show At _ _ _ ↔ _ from matrixAt (blank flat) (w.after r s) (cons y (w.past r s ∘ ρ)) C]
  unfold reads test
  rw [valuesCons,← Bounded.entry]
  unfold motive
  rw [Bounded.shiftOpen]
  rfl

theorem memberAt (ρ : w.args k) (C : Code (k+1)) (x : w.D)
    (h : MemberStep w.base w.height w.height w.F w.room (words w.height w.room)
      (motive w ρ C) x.val w.term) (a : Step flat w v) (y : v.D) (p : inside v y (send a x)) :
    At v (cons y (move a ρ)) (formula C) := by
  revert y
  refine single a (fun v f => ∀ y, inside v y (f x) → At v (cons y (f ∘ ρ)) (formula C)) ?_
  intro Y L m t r s e z q
  exact (openAfter ρ C r s z).mp (h r s e z.property q)

theorem matrixTI {A : F (k+1)} (g : SetLogic.Matrix A) (ρ : w.args k) (x : w.D)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (s : Here L (w.room.to m) t) (y : (w.after r s).D),
      (∀ {u} (b : Step flat (w.after r s) u) (z : u.D), inside u z (send b y) →
        At u (cons z (move b (w.past r s ∘ ρ))) A) →
      At (w.after r s) (cons y (w.past r s ∘ ρ)) A) :
    At w (cons x ρ) A := by
  obtain ⟨C,rfl⟩ := Bounded.reify g
  let p := (Bounded.semantics (localWords w.site) C).scope (valuesAt w ρ)
  suffices o : Has w.base (Place.right (motive w ρ C) x.val) w.term by
    rw [show At _ _ _ ↔ _ from matrixAt (blank flat) w (cons x ρ) C]
    unfold reads test
    rw [valuesCons,← Bounded.entry]
    exact o
  refine (localWords w.site).setInduction p.dataAt p.same x.property w.here ?_
  intro Y L m t y r y₀ h z
  let b : (w.after r h).D := ⟨y,y₀⟩
  apply (openAfter ρ C r h b).mpr
  apply step r h b
  intro v a t
  refine memberAt _ _ _ ?_ a t
  have e : motive w ρ C ∘ m = motive (w.after r h) (w.past r h ∘ ρ) C :=
    Bounded.shiftOpen C (values w ρ) m
  rw [← e]
  exact z

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Put transitivity, current membership and internal progressiveness in the premise
of the induction motive. This lets us use name induction in open contexts unrelated by
reachability to the current point, provided we establish the premise again there. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem tranAt (ρ : w.args k) (i : Fin k) : At w ρ (SetLogic.tran i) ↔ Hereditary w (ρ i) := by
  rw [SetLogic.tran,SetLogic.subeq,boundAt]
  constructor
  · intro h v a x y p q
    exact (boundAt v (cons x (move a ρ)) 0 (.mem 0 i.succ.succ)).mp (h a x p) (.stay _) y q
  · intro h v a x p
    rw [boundAt]
    intro u b y q
    exact h (.comp a b) _ y (persist b p) q

def inductionPremise (A : F (k+1)) : F k :=
  .all (imp (ball 0 (ren (up Fin.succ) A)) A)
omit [Recipes] [Book] [WithTrees] in
theorem purePremise {A : F (k+1)} (g : SetLogic.Pure A) :
    SetLogic.Pure (inductionPremise A) :=
  .each (.join (pureNeg (.each (.join .negative (pureRen g (up Fin.succ))))) g)

def inductBelow (A : F (k+1)) : F (k+2) :=
  imp (.and (SetLogic.tran 1) (.and (.mem 0 1)
    (SetLogic.restrict 1 (ren SetLogic.shift₂ (inductionPremise A)))))
    (SetLogic.restrict 1 (ren (up Fin.succ) A))

omit [Recipes] [Book] [WithTrees] in
theorem belowBound {A : F (k+1)} (g : SetLogic.Pure A) :
    SetLogic.Matrix (inductBelow A) :=
  .either (matrixNeg (.both (.every (.every .pos))
    (.both .pos (restricted (pureRen (purePremise g) SetLogic.shift₂) 1))))
    (restricted (pureRen g (up Fin.succ)) 1)

theorem premiseAt (d x : w.D) (ρ : w.args k) (A : F (k+1)) :
    At w (cons x (cons d ρ)) (SetLogic.restrict 1 (ren SetLogic.shift₂ (inductionPremise A))) ↔
      Real w d ρ (inductionPremise A) := by
  rw [namedAt]
  rfl

theorem isMember (ρ : w.args k) (i j : Fin k) :
    At w ρ (.mem i j) ↔ inside w (ρ i) (ρ j) := Iff.rfl

theorem belowAt (d x : w.D) (ρ : w.args k) (A : F (k+1)) :
    At w (cons x (cons d ρ)) (inductBelow A) ↔
    ∀ {v} (a : Step flat w v), Hereditary v (send a d) → inside v (send a x) (send a d) →
      Real v (send a d) (move a ρ) (inductionPremise A) →
      Real v (send a d) (cons (send a x) (move a ρ)) A := by
  rw [inductBelow,impAt]
  simp only [moveCons,atBoth,tranAt,isMember,premiseAt,added,SetLogic.cons_zero]
  constructor
  · exact fun f {_} a t p q => f a ⟨t,p,q⟩
  · exact fun f {_} a h => f a h.1 h.2.1 h.2.2

end VTree.Tower

end Annotated.Layered.Mahlo

/-! Obtain internal set induction for every pure formula by applying induction only to
the bounded motive constructed above. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem skipOne (d x y : w.D) (ρ : w.args k) (A : F (k+1)) :
    Real w d (cons y (cons x ρ)) (ren (up Fin.succ) A) ↔ Real w d (cons y ρ) A := by
  have e : cons y (cons x ρ) ∘ up Fin.succ = cons y ρ := by
    funext t
    cases t using Fin.cases <;> rfl
  rw [realRename,e]

theorem premiseUse (d x : w.D) (ρ : w.args k) (A : F (k+1))
    (t : Hereditary w d) (p : inside w x d) (g : Real w d ρ (inductionPremise A))
    (h : ∀ {v} (a : Step flat w v) (y : v.D), inside v y (send a x) →
      Real v (send a d) (cons y (move a ρ)) A) : Real w d (cons x ρ) A := by
  have q : Real w d (cons x ρ) (imp (ball 0 (ren (up Fin.succ) A)) A) :=
    realNow (C:=imp (ball 0 (ren (up Fin.succ) A)) A) g x p
  rw [realImp] at q
  have f : Real w d (cons x ρ) (ball 0 (ren (up Fin.succ) A)) := by
    rw [realBall t (cons x ρ) 0 (ren (up Fin.succ) A) p]
    intro u b y z
    rw [moveCons,skipOne]
    exact h b y z
  exact q (.stay _) f

theorem belowStep (d x : w.D) (ρ : w.args k) (A : F (k+1))
    (ih : ∀ {v} (a : Step flat w v) (y : v.D), inside v y (send a x) →
      At v (cons y (move a (cons d ρ))) (inductBelow A)) :
    At w (cons x (cons d ρ)) (inductBelow A) := by
  rw [belowAt]
  intro v a t p g
  refine premiseUse _ _ _ _ t p g ?_
  intro u b y z
  have r : At u (cons y (move (.comp a b) (cons d ρ))) (inductBelow A) := ih (.comp a b) y z
  rw [moveCons,belowAt] at r
  exact r (.stay _) (t.sendOn b) (t b _ y (persist b p) z) (progress b (A:=inductionPremise A) g)

theorem eachBelow {A : F (k+1)} (q : SetLogic.Pure A) (d x : w.D) (ρ : w.args k) :
    At w (cons x (cons d ρ)) (inductBelow A) := by
  apply matrixTI (belowBound q) (cons d ρ) x
  intro Y L m t r h y
  have e : w.past r h ∘ cons d ρ = cons (w.past r h d) (w.past r h ∘ ρ) := by
    funext t
    cases t using Fin.cases <;> rfl
  rw [e]
  exact belowStep _ _ _ _

theorem inFoundation {A : F (k+1)} (g : SetLogic.Pure A) (ρ : w.args k)
    (h : Hereditary w d) : Real w d ρ (SetLogic.found A) := by
  rw [SetLogic.found,realImp]
  intro v a s
  rw [realAll]
  intro u b x p
  have z : At u (cons x (cons (send b (send a d)) (move b (move a ρ)))) (inductBelow A) := eachBelow g (send b (send a d)) x (move b (move a ρ))
  rw [belowAt] at z
  exact z (.stay _) (h.sendOn (.comp a b)) p (progress b (A:=inductionPremise A) s)

end VTree.Tower

end Annotated.Layered.Mahlo
