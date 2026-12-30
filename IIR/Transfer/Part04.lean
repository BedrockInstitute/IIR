import IIR.Transfer.Part03

set_option autoImplicit false

section
/-! 成员检验对原分枝枚举有界存在，子比较跨层读为集合相等。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
theorem checksMove (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X)
    (m : Y → X) (a : Obj Y) :
    Place.right (checks i j (Name i F) M D false x y ∘ m) a =
      logicalEq i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m)
        (below i (Name i (F ∘ m)) (y ∘ m) a) := by
  unfold logicalEq similar
  rw [← nameMove,← computeAlong i j (Name i F) M D m]
  rfl

variable (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s x₀ y₀

theorem testEach :
    Indexed E i j F M D (Ix i (Name i F) y) (memberTests i F t x y)
      (checks i j (Name i F) M D false x y) := by
  refine ⟨size s.target.syntaxTy y₀,?_⟩
  intro Y L m a r a₀
  rw [memberTestsMove,checksMove]
  let u := s.pull r
  exact equality u (x₀.pull r) ((u.target).sub (y₀.pull r) a₀)

theorem membership :
    Represents E i j F M D (containsName i F t x y)
      (member i j (Name i F) M D x y) :=
  (gatesRead s (size s.target.syntaxTy y₀) (gates s.target.syntaxTy y₀)).some s (testEach s x₀ y₀)

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 全有界矩阵保真。目标场层级由输入的语义律指定，原式及其代码与层级无关。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
open Bounded (Code Env change openAt)
variable {k : Nat}

def MatrixHolds (i j : Nat) (c : Code k) : Prop :=
  ∀ {X : Type} {E : Base X} {F t : Obj X} {M : Room X} {D : Grid X},
    Laws E i j F t M D → ∀ {ρ : Fin k → Obj X},
    Env E i (Name i F) ρ →
    Represents E i j F M D (matrixAt i c F t ρ) (Bounded.val i j (Name i F) M D c ρ)

theorem belowAtArg (i j : Nat) (F y : Obj X) (M : Room X) (D : Grid X)
    (p : Code (k+1)) (ρ : Fin k → Obj X) (m : Y → X) (a : Obj Y) :
    Place.right (atChild i (Name i F) y (openAt i j (Name i F) M D p ρ) ∘ m) a =
    Bounded.val i j (Name i (F ∘ m)) (M.to m) (D ∘ m)
      p (SetLogic.cons (below i (Name i (F ∘ m)) (y ∘ m) a) (change ρ m)) := by
  change Place.right (openAt i j (Name i F) M D p ρ ∘ m)
    (below i (Name i (F ∘ m)) (y ∘ m) a) = _
  rw [Bounded.shiftOpen,nameMove,Bounded.entry]

theorem branchTest {c : Code (k+1)} (p : MatrixHolds i j c)
    (s : Laws E i j F t M D) {ρ : Fin k → Obj X}
    (d : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Indexed E i j F M D (Ix i (Name i F) y)
      (Function.curry (matrixAt i c (next F) (next t) (onBranches i F y ρ)))
      (atChild i (Name i F) y (openAt i j (Name i F) M D c ρ)) := by
  refine ⟨size s.target.syntaxTy y₀,?_⟩
  intro Y L m a r a₀
  rw [branchBody,belowAtArg]
  exact p (s.pull r) ((d.pull r).more ((s.target.pull r).sub (y₀.pull r) a₀))

theorem matrixSound (i j : Nat) (c : Code k) : MatrixHolds i j c := by
  induction c with
  | mem x y =>
    intro X E F t M D s ρ d
    exact membership s (d x) (d y)
  | deny p a =>
    intro X E F t M D s ρ d
    exact (a s d).not s
  | meet p q a b =>
    intro X E F t M D s ρ d
    exact (a s d).and s (b s d)
  | seek y c a =>
    intro X E F t M D s ρ d
    exact (gatesRead s (size s.target.syntaxTy (d y)) (gates s.target.syntaxTy (d y))).some
      s (branchTest a s d (d y))

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 新位置全场读回每一有界矩阵。原有代码保持在小守卫语言中。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

theorem Interpretation.matrix (s : Interpretation E i M a π c G)
    (B : Code k) (h : Env E i (localNames i M) ρ) (w₀ : Here E c.room w) :
    Force E i M a π (c.entry w) (localCode i M B ρ) ↔
      Has E (Bounded.val i (i+1) (localNames i M) c.room G B ρ) w := by
  have v := s.positions.actual w₀
  have d := Model.matrixSound i (i+1) B (Model.outer v.origin.source s) h
  exact (s.here d.code w₀).symm.trans (d.atPoint w₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在全部未来投影上解释一致的请求，在新位置的稳定读数上也一致。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

theorem answerForce (s : Valid E i M a π p) {B : Code (k+1)}
    (h : Env E i (localNames i M) ρ) (f₀ : Answers E i M f B ρ)
    (y₀ : TermAt E y (candidates i M)) :
    Force E i M a π p (act f y) ↔ Force E i M a π p (localCode i M B (SetLogic.cons y ρ)) := by
  have e : ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y} {w : Obj Y},
      Arrow L E m → Projection L i (a.to m) d σ → Here L d.room w →
      (Has L (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (act f y ∘ m)) w ↔
       Has L (meaning i (M.to m) d.room (Place.raw σ (π ∘ m))
         (localCode i M B (SetLogic.cons y ρ) ∘ m)) w) := by
    intro Y L m d σ w r b w₀
    let V := (s.origin.pull r).compose b.view
    rw [localMove,Bounded.consChange]
    exact (f₀.matchesAt r V (y₀.pull r) w₀).trans
      (localMeaning V B ((h.pull r).more (y₀.pull r)) w₀).symm
  exact ⟨fun k => Force.implies k fun r _ b w₀ => (e r b w₀).mp,
    fun k => Force.implies k fun r _ b w₀ => (e r b w₀).mpr⟩

theorem Interpretation.answer (s : Interpretation E i M a π c G) {B : Code (k+1)}
    (h : Env E i (localNames i M) ρ) (f₀ : Answers E i M f B ρ)
    (y₀ : TermAt E y (candidates i M)) (w₀ : Here E c.room w) :
    Force E i M a π (c.entry w) (act f y) ↔
      Has E (Bounded.val i (i+1) (localNames i M) c.room G B (SetLogic.cons y ρ)) w :=
  (answerForce (s.positions.actual w₀) h f₀ y₀).trans (s.matrix B (h.more y₀) w₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在任意后继语境和实际候选上刻画无答。否定行允许先后改变住所和候选。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

structure Replies (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) (f : Obj X) (D : Grid X) : Prop where
  rows : Batch E c.room (i+1) (i+1) (candidates i M) D
  correct : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w y : Obj Y},
    Arrow L E m → Here L (c.room.to m) w → TermAt L y (candidates i M ∘ m) →
    (Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry w) (act (f ∘ m) y) ↔
      Has L (Place.right (D ∘ m) y) w)

theorem Replies.pull (s : Replies E i M a π c f D) (h : Arrow L E m) :
    Replies L i (M.to m) (a.to m) (π ∘ m) (c.to m) (f ∘ m) (D ∘ m) :=
  ⟨s.rows.pull h,fun j => s.correct (h.comp j)⟩

theorem Step.noAnswer (z : Step E i M a π p q σ)
    (s : Valid E i M a π p) (v : Valid E i M a π q) (h : NoAnswer E i M a π p f) :
    NoAnswer E i M a π q f := by
  intro Y L m t τ y r t₀ b
  exact h r t₀ ((z.pull r).compose b (s.pull r) (v.pull r) t₀)

theorem Replies.none (s : Replies E i M a π c f D)
    (b : Ledger E i M a π c) (w₀ : Here E c.room w) :
    NoAnswer E i M a π (c.entry w) f ↔
      Has E (gather (candidates i M) (denied c.room D)) w := by
  let d := s.rows.stops b.site
  constructor
  · intro h
    apply d.bring w₀
    intro Y L m y j y₀
    apply (b.site.pull j).dismiss (s.rows.item j y₀).typed (w₀.pull j)
    intro Z K n z k z₀ r t
    let u := j.comp k
    let l := b.pull u
    obtain ⟨σ,e⟩ := (l.later (w₀.pull u) z₀).mp r
    exact (l.stopAt z₀).mpr (h u (l.actual z₀) e (y₀.pull k)
      ((s.correct u z₀ (y₀.pull k)).mpr t))
  · intro h Y L m p σ y j p₀ e y₀ z
    let l := b.pull j
    obtain ⟨v,v₀,r,u,k⟩ := l.advance (w₀.pull j) p₀ e
    apply k
    exact l.site.refute (s.rows.item j y₀).typed (w₀.pull j)
      ((d.pull j).apply (w₀.pull j) (h.pull j) y₀) v₀ r
      ((s.correct j v₀ y₀).mp (u.force p₀ (l.actual v₀) z))

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 二元关系的全称存在与所有实际投影的全答等价。一方向沿后继取代表，反向只须传回终结。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}
variable {R : Place.Matrix X}

def solutions (N : Room X) (A : Obj X) (R : Place.Matrix X) : Grid X :=
  fun z x => someAt N A (slice R (hold x)) z

structure Inquiry (E : Base X) (i j : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) (I f : Obj X) (R : Place.Matrix X) : Prop where
  inputs : Form E I j
  replies : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (I ∘ m) →
    Replies L i (M.to m) (a.to m) (π ∘ m) (c.to m) (act (f ∘ m) x) (slice (R ∘ m) x)

namespace Inquiry
variable (s : Inquiry E i j M a π c I f R) (book : Ledger E i M a π c)
include s book

theorem typed : Batch E c.room j (i+1) I (solutions c.room (candidates i M) R) := by
  refine ⟨s.inputs,?_⟩
  intro Y L m x r x₀
  exact ((s.replies r x₀).rows.anyRow (book.site.pull r)).levelAt (by omega)

theorem total (w₀ : Here E c.room w) :
    All E i M a π (c.entry w) I f ↔
      Has E (gather I (solutions c.room (candidates i M) R)) w := by
  let u := s.typed book
  constructor
  · intro h
    apply u.bring w₀
    intro Y L m x r x₀
    let d := s.replies r x₀
    let l := book.pull r
    apply l.site.dismiss (d.rows.stops l.site).fits (w₀.pull r)
    intro Z K n v j v₀ e k
    let t := l.pull j
    obtain ⟨σ,z⟩ := (t.later (w₀.pull (r.comp j)) v₀).mp e
    exact (t.stopAt v₀).mpr (h (r.comp j) (t.actual v₀) z (x₀.pull j)
      (((d.pull j).none t v₀).mpr k))
  · intro h Y L m p σ x r p₀ e x₀ t
    let d := s.replies r x₀
    let l := book.pull r
    obtain ⟨v,v₀,g,z,k⟩ := l.advance (w₀.pull r) p₀ e
    apply k
    have l₀ := l.actual v₀
    exact l.site.refute (d.rows.stops l.site).fits (w₀.pull r)
      ((u.pull r).apply (w₀.pull r) (h.pull r) x₀) v₀ g
      ((d.none l v₀).mp (z.noAnswer p₀ l₀ t))

end Inquiry

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 全称存在采用集合语义原有的二元矩阵与相对存在，不对姓名另作编码。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}
variable {R : Place.Matrix X}

def demand (i : Nat) (M : Room X) (c : Table X) (G : Grid X)
    (B : Code (k+2)) (ρ : Fin k → Obj X) : Place.Row X :=
  gather (candidates i M)
    (solutions c.room (candidates i M) (Bounded.binary i (i+1) (localNames i M) c.room G B ρ))

theorem scriptMove (i : Nat) (M : Room X) (B : Code (k+2)) (ρ : Fin k → Obj X) (m : Y → X) :
    script i M B ρ ∘ m = script i (M.to m) B (change ρ m) :=
  relationMove i M B ρ Prod.snd m

theorem Interpretation.two (s : Interpretation E i M a π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (x₀ : TermAt E x (candidates i M)) (y₀ : TermAt E y (candidates i M))
    (w₀ : Here E c.room w) :
    Force E i M a π (c.entry w) (act (act (script i M B ρ) x) y) ↔
      Has E (holds (Bounded.binary i (i+1) (localNames i M) c.room G B ρ) x y) w := by
  have v := s.positions.actual w₀
  let d := (read v.view).namesTy
  rw [Bounded.binaryAt]
  exact s.answer (h.more x₀) (askTwo v.origin.source B h d d.var x₀) y₀ w₀

theorem Interpretation.questions (s : Interpretation E i M a π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ) :
    Inquiry E i (i+1) M a π c (candidates i M) (script i M B ρ)
      (Bounded.binary i (i+1) (localNames i M) c.room G B ρ) := by
  refine ⟨s.names.namesTy,?_⟩
  intro Y L m x r x₀
  refine ⟨⟨s.names.namesTy.wk r,?_⟩,?_⟩
  · intro Z K n y j y₀
    exact (Bounded.regular s.names B h).fixed (r.comp j) (x₀.pull j) y₀
  · intro Z K n w y j w₀ y₀
    let v := r.comp j
    change Force K i _ _ _ _ (act (act (script i M B ρ ∘ (m ∘ n)) (x ∘ n)) y) ↔
      Has K (holds (Bounded.binary i (i+1) (localNames i M) c.room G B ρ ∘ (m ∘ n)) (x ∘ n) y) w
    rw [scriptMove,Bounded.binaryChange]
    exact (s.pull v).two B (h.pull v) (x₀.pull j) y₀ w₀

theorem Interpretation.total (s : Interpretation E i M a π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ) (w₀ : Here E c.room w) :
    All E i M a π (c.entry w) (candidates i M) (script i M B ρ) ↔
      Has E (demand i M c G B ρ) w :=
  (s.questions B h).total s.positions w₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 将任意有限组实际参数并入旧有小名单。所有命中均为原演算的判断相等。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates

def Listed (E : Base X) (i : Nat) (A y x : Obj X) :=
  ∃ v, TermAt E v (classOf i A y) ∧ EqAt E (item i A y v) x A

theorem Listed.more (h : Listed E i I y x) (r : Includes E i I y z) :
    Listed E i I z x := by
  obtain ⟨v,v₀,t⟩ := h
  obtain ⟨u,u₀,g⟩ := r (Arrow.refl E) v₀
  exact ⟨u,u₀,g.rev.thenEq t⟩

theorem Listed.register {W B A : Obj X} (h : Listed E i I y x)
    (s : Recorded E i W B A I y) : Hull.Has E I W A x := by
  obtain ⟨v,v₀,t⟩ := h
  exact Survey.Dates.transfer (s.slots (Arrow.refl E) v₀) t

theorem arguments (s : Form E I (i+1)) (u₀ : Ready E i I y)
    (h : ∀ v, TermAt E (ρ v) I) :
    ∃ z, Ready E i I z ∧ Includes E i I y z ∧ ∀ v, Listed E i I z (ρ v) := by
  induction k with
  | zero =>
    exact ⟨y,u₀,Includes.stay s u₀,fun v => Fin.elim0 v⟩
  | succ k step =>
    obtain ⟨z,z₀,g,hz⟩ := step (ρ:=fun v => ρ v.succ) (fun v => h v.succ)
    obtain ⟨l,l₀,p,q⟩ := Menu.together s z₀ (singleAt s (h 0))
    refine ⟨l,l₀,g.chain p,?_⟩
    intro v
    cases v using Fin.cases with
    | zero => exact Listed.more ⟨_,singleHit s (h 0)⟩ q
    | succ v => exact (hz v).more p

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 从全场二段式获得实际小域，一次登记公式全部参数。种子名单由原有限赋值构造。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates

def Inscribed (E : Base X) (i : Nat) (M : Room X)
    (W A : Obj X) (ρ : Fin k → Obj X) :=
  ∀ v, Hull.Has E (candidates i M) W A (ρ v)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 同一批登记名构成集合，原名的任一真实分枝仍在集合中。无需比较姓名的语法。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}

theorem familyAlong (i : Nat) (F z W A : Obj X) (m : Y → X) :
    plainFamily i F z W A ∘ m = plainFamily i (F ∘ m) (z ∘ m) (W ∘ m) (A ∘ m) := rfl

theorem memberAlong (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    member i j F N D x y ∘ m =
      member i j (F ∘ m) (N.to m) (D ∘ m) (x ∘ m) (y ∘ m) := rfl

namespace House
variable (s : Sense E i j F N D) (on₀ : Lit E F N D z)
variable (b₀ : Branches E i W V A C F)
include s on₀ b₀

theorem occupants :
    Shows E i j F N D W (unrestricted j) A (plainFamily i F z W A) :=
  s.entire on₀ b₀.base.small b₀.names

theorem enter (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (d : Hull.Has E (Name i F) W A x) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  obtain ⟨u,u₀,e⟩ := d
  exact s.each on₀ b₀.base.small b₀.names w₀ u₀ x₀ e

theorem belowEntry (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w) (d : Hull.Has E (Name i F) W A y)
    (h : Has E (member i j F N D x y) w) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  let U := (occupants s on₀ b₀).code
  refine s.byMember x₀ y₀ w₀ (s.memberAt x₀ U) h ?_
  intro Y L m v r l v₀ _ r₀ _ e₀
  let t := s.pull l
  let r₁ := t.sub (y₀.pull l) r₀
  obtain ⟨u,u₀,e⟩ := d
  let k := b₀.parts l (y₀.pull l) ⟨_,u₀.pull l,e.pull l⟩ r₀
  rw [memberAlong,familyAlong]
  exact t.changeMember r₁ (x₀.pull l) (occupants t (on₀.pull l) (b₀.pull l)).code v₀ (t.sym (x₀.pull l) r₁ v₀ e₀)
    (enter t (on₀.pull l) (b₀.pull l) r₁ v₀ k.1)

theorem transitive (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w) (h : Has E (member i j F N D y (plainFamily i F z W A)) w)
    (p : Has E (member i j F N D x y) w) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  let d := occupants s on₀ b₀
  refine d.casesAt s y₀ w₀ (s.memberAt x₀ d.code) h ?_
  intro Y L m v r l v₀ q r₀ _ e₀
  let t := s.pull l
  let h₀ := (s.memberAt x₀ y₀).move l (w₀.pull l) v₀ q (p.pull l)
  let h₁ := use (b₀.base.small.wk l) t.namesTy (b₀.names.pull l) r₀
  rw [memberAlong] at h₀
  rw [memberAlong,familyAlong]
  exact belowEntry t (on₀.pull l) (b₀.pull l) (x₀.pull l) h₁ v₀ ⟨_,r₀,h₁.same⟩
    (t.changeSet (x₀.pull l) (y₀.pull l) h₁ v₀ e₀ h₀)

end House

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 每个投影都接受空名字作真守卫。由此同时给出新位置上的全开名字。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}

def topGate (i : Nat) (M : Room X) := empty i (family i M.pt)

theorem topMove (i : Nat) (M : Room X) (m : Y → X) :
    topGate i M ∘ m = topGate i (M.to m) := by cases i <;> rfl

theorem liveTop (s : Valid E i M a π p) :
    Live E i M π p (topGate i M) := by
  intro Y L m b σ w r _ t w₀ _
  rw [topMove]
  exact trueAt (along ((s.view.pull r).compose t.view)) w₀

theorem Interpretation.lit (s : Interpretation E i M a π c G) (b : Site E i M) :
    Lit E (localNames i M) c.room G (topGate i M) := by
  have h : TermAt E (topGate i M) (localNames i M) := emptyAt (localWords b).syntaxTy
  refine ⟨h,?_⟩
  intro Y L m v r v₀
  have d := (s.positions.pull r).actual v₀
  apply (s.reads r (h.pull r) v₀).mpr
  apply liveForce d (h.pull r)
  rw [topMove]
  exact liveTop d

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在外场给出集合名及其任意后继下的传递性和参数容纳。它还保留原登记表，未声称满足全部反射公理。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}

structure TransitiveDomain (E : Base X) (i j : Nat) (F : Obj X) (N : Room X)
    (D : Grid X) (u : Obj X) (ρ : Fin k → Obj X) : Prop where
  typed : TermAt E u (Name i F)
  contains : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (N.to m) v → ∀ n,
      Has L (member i j (F ∘ m) (N.to m) (D ∘ m) (ρ n ∘ m) (u ∘ m)) v
  transitive : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x y : Obj Y},
    Arrow L E m → Here L (N.to m) v → TermAt L x (Name i (F ∘ m)) →
    TermAt L y (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) y (u ∘ m)) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x y) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x (u ∘ m)) v

theorem House.bundle (s : Sense E i j F N D) (on₀ : Lit E F N D z)
    (b₀ : Branches E i W V A C F) (h : Env E i F ρ)
    (a₀ : ∀ v, Hull.Has E (Name i F) W A (ρ v)) :
    TransitiveDomain E i j F N D (plainFamily i F z W A) ρ := by
  refine ⟨(occupants s on₀ b₀).code,?_,?_⟩
  · intro Y L m v r v₀ n
    obtain ⟨x,x₀,e⟩ := a₀ n
    rw [familyAlong]
    exact enter (s.pull r) (on₀.pull r) (b₀.pull r) ((h n).pull r) v₀ ⟨_,x₀.pull r,e.pull r⟩
  · intro Y L m v x y r v₀ x₀ y₀
    rw [familyAlong]
    exact transitive (s.pull r) (on₀.pull r) (b₀.pull r) x₀ y₀ v₀

def domain (i : Nat) (M : Room X) (W A : Obj X) :=
  plainFamily i (localNames i M) (topGate i M) W A

end Outer
end Mahlo.VTree.Guard

end IIR

end
