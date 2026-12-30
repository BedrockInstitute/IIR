import IIR.Forcing.Part04

set_option autoImplicit false

section
/-! 在传递域内，受限量词的变量可以由一个实成员直接绑定。
    只要给出下界集在域内，便可通过传递性回收任意新见证。 -/
namespace IIR.Mahlo
open Write Script Beth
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

end IIR.Mahlo

end

section
/-! 传递域内的有界绝对性。判断域可换，所用参数都须是该域的实成员。 -/
namespace IIR.Mahlo
open Write Script Beth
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

end IIR.Mahlo

end

section
/-! 由各个实际原像上的结论消去任意域内参数。
    对每个后继域均要求原像上的结论，不能先固定参数在本位的解释再扩大域。 -/
namespace IIR.Mahlo
open Write Script Beth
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

end IIR.Mahlo

end

section
/-! 封闭量词只要求域内任意实参。最后把结论送至允许升层的原 Beth 模型，
    不将同层后继等同于所有升层后继。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

variable {C : Code (k+2)} {b : w.D}

theorem pureNeg (h : SetLogic.Pure A) : SetLogic.Pure (neg A) := by
  induction h with
  | pos => exact .negative
  | negative => exact .pos
  | both _ _ p q => exact .join p q
  | join _ _ p q => exact .both p q
  | each _ p => exact .some p
  | some _ p => exact .each p

end VTree.Tower

end IIR.Mahlo

end

section
/-! 两个任意旧集合的配对，以及旧集合的并。在有界后件上直接调用实际见证。 -/
namespace IIR.Mahlo
open Write Script Beth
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

end IIR.Mahlo

end

section
/-! 选取带实参的原有界式，按旧名的真实门取子名。后续换基的成员关系
    同时给回旧成员和新参数下的有界判据。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem matrixNeg (h : SetLogic.Matrix A) : SetLogic.Matrix (neg A) := by
  induction h with
  | pos => exact .negated
  | negated => exact .pos
  | both _ _ p q => exact .either p q
  | either _ _ p q => exact .both p q
  | every _ p => exact .some p
  | some _ p => exact .every p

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

end IIR.Mahlo

end

section
/-! 原 KP 逐个有界式分离，允许任意多个旧参数。两个包含在同一换基逻辑上证得。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem atBoth (w : World) (ρ : w.args k) (A B : F k) :
    At w ρ (.and A B) ↔ At w ρ A ∧ At w ρ B := Iff.rfl

end VTree.Tower

end IIR.Mahlo

end

section
/-! 外延律在任意传递域内成立。其证明在同一位置沿所有开放换基读取两个包含，
    再用同名关系逐参数代入。 -/
namespace IIR.Mahlo
open Write Script Beth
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

end IIR.Mahlo

end

section
/-! 对有界动机的开放集合归纳。前件可在任意本域后继，以该后继上的
    所有实际成员反复使用。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

abbrev motive (w : World) (ρ : w.args k) (C : Code (k+1)) :=
  Bounded.openAt w.height w.height w.F w.room (words w.room) C (values w ρ)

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
    (h : MemberStep w.base w.height w.height w.F w.room (words w.room)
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

end IIR.Mahlo

end

section
/-! 集合归纳的动机把传递性、当前成员资格与域内进步性一起置入前件。
    这使名字归纳可用于与当前点没有可达关系的其他开语境，那里仍须重新证前件。 -/
namespace IIR.Mahlo
open Write Script Beth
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
theorem purePremise {A : F (k+1)} (g : SetLogic.Pure A) :
    SetLogic.Pure (inductionPremise A) :=
  .each (.join (pureNeg (.each (.join .negative (pureRen g (up Fin.succ))))) g)

def inductBelow (A : F (k+1)) : F (k+2) :=
  imp (.and (SetLogic.tran 1) (.and (.mem 0 1)
    (SetLogic.restrict 1 (ren SetLogic.shift₂ (inductionPremise A)))))
    (SetLogic.restrict 1 (ren (up Fin.succ) A))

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

end IIR.Mahlo

end

section
/-! 全体纯式的域内集合归纳。实际归纳只作用在上件的有界动机。 -/
namespace IIR.Mahlo
open Write Script Beth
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

end IIR.Mahlo

end
