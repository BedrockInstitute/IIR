import IIR.Lower.Part01

set_option autoImplicit false

section
/-! 若在任何后继都不能同时给出这些收集证，就会拒绝前一件的实际回复。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {S : List Index} {B : Data}

def Excluded (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Grid X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Data) (S : List Index) (w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v W V A C : Obj Y},
    Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      Intact L i (M.to m) W A S →
      Issued L i (M.to m) (N.to m) (G ∘ m) (R ∘ m) (change ρ m) B v W V A C →
      Halt L (N.to m) v

theorem Excluded.pull (z : Excluded E i M N G R ρ B S w) (r : Arrow L E m) :
    Excluded L i (M.to m) (N.to m) (G ∘ m) (R ∘ m) (change ρ m) B S (w ∘ m) :=
  fun u => z (r.comp u)

theorem Excluded.impossible (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) c.room G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E c.room w)
    (z : Excluded E i M c.room G R ρ B S w)
    (e₀ : Intact E i M W A S) (b : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ)
    (u : Live E i M π p (bill i M W A f y B)) : Stop E i M π p := by
  obtain ⟨t,t₀,r,j,l⟩ := s.positions.advance w₀ b e
  apply l
  exact z (.refl _) t₀ r e₀ (readAt s v h y₀ q₀ p₀ h₀ g t₀ b j u)

theorem Excluded.refute (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) c.room G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E c.room w) (z : Excluded E i M c.room G R ρ B S w)
    (e₀ : Intact E i M W A S) (b : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ) :
    Refute E i M a π p (bill i M W A f y B) := by
  intro Y L m t τ r d k u
  rw [billMove] at u
  exact Excluded.impossible (s.pull r) (v.pull r) (h.pull r) (y₀.pull r) (q₀.pull r)
    (p₀.pull r) (h₀.pull r) (pullInscribed g r) (w₀.pull r) (Excluded.pull z r) (e₀.pull r)
    d ((e.pull r).compose k ((s.positions.actual w₀).pull r) (b.pull r) d) u

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 以实际全答和新守卫的反问取得停止。未将未生效的候选预付为实值。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {S : List Index} {B : Data}

theorem Excluded.pay (s : Interpretation E i M a π c G)
    (P : Code (k+2)) (h : Env E i (localNames i M) ρ) (w₀ : Here E c.room w)
    (z : Excluded E i M c.room G
      (Bounded.binary i (i+1) (localNames i M) c.room G P ρ) ρ B S w)
    (b : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ)
    (u₀ : All E i M a π p (candidates i M) (script i M P ρ)) :
    Response E i M p.field (p.route π) p.test p.prior := by
  obtain ⟨W,V,A,C,v,t,j₀,d,τ,j,y,d₀,g,y₀,u⟩ := teamBill b P h u₀ B S
  let a₁ := (inputs b P h).ask
  let k := servesAt b.view v.base.small v.names a₁ y₀.typed
  let r := meetAt b.view k (available b.view v B)
  apply Response.before g
  exact Refute.reclaim (Excluded.refute s v a₁ y₀ (s.questions P h)
    (Bounded.regular s.names P h) h t w₀ z j₀ b e) b r d₀ g.down y₀.typed u

theorem beginAt (s : Interpretation E i M a π c G)
    (P : Code (k+2)) (B : Data) (S : List Index)
    (h : Env E i (localNames i M) ρ) (w₀ : Here E c.room w)
    (u₀ : Has E (demand i M c G P ρ) w)
    (z : Excluded E i M c.room G
      (Bounded.binary i (i+1) (localNames i M) c.room G P ρ) ρ B S w) :
    Halt E c.room w := by
  have l : All E i M a π (c.entry w) (candidates i M) (script i M P ρ) :=
    (s.total P h w₀).mpr u₀
  let b := s.positions.actual w₀
  apply (s.positions.stopAt w₀).mpr
  apply b.stops
  intro Y L m d σ j d₀ u
  let t := b.pull j
  obtain ⟨v,e⟩ := focusStep t d₀ u (u.view.form t.small) (rawGrows u.view t.rising)
    (fun _ _ y => y)
  apply unfocus t u v
  have l₁ : All L i (M.to m) (a.to m) (π ∘ m) (focus ((c.entry w).to m) d σ _)
      (candidates i (M.to m)) (script i M P ρ ∘ m) :=
    Step.all e t v (All.later l j)
  rw [scriptMove] at l₁
  have z₁ : Excluded L i (M.to m) (c.to m).room (G ∘ m)
      (Bounded.binary i (i+1) (localNames i M) c.room G P ρ ∘ m)
      (change ρ m) B S (w ∘ m) := Excluded.pull z j
  rw [Bounded.binaryChange] at z₁
  exact Excluded.pay (s.pull j) P (h.pull j) (w₀.pull j) z₁ v e l₁

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 相对存在的同一座内域同时含实参、收首问全部输入、满足任意给定有限张分离表和收集表。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem extractList (s : Interpretation E i M a π c G)
    (P : Code (k+2)) (B : Data) (S : List Index) (h : Env E i (localNames i M) ρ)
    (w₀ : Here E c.room w) (u₀ : Has E (demand i M c G P ρ) w) (q : Fixed E c.room j Q)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v W V A C : Obj Y},
      Arrow L E m → Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      Intact L i (M.to m) W A S →
      Issued L i (M.to m) (c.room.to m) (G ∘ m)
        (Bounded.binary i (i+1) (localNames i M) c.room G P ρ ∘ m)
        (change ρ m) B v W V A C → Has L (Q ∘ m) v) : Has E Q w := by
  let t := s.names.site
  refine q.extract w₀ (t.dismiss (t.fitsNo q.typed) w₀ ?_)
  intro Y L m v r v₀ e n₀
  have h₁ : Has L (demand i M c G P ρ ∘ m) v :=
    (((s.questions P h).typed s.positions).valid t).move r (w₀.pull r) v₀ e (u₀.pull r)
  rw [demandMove] at h₁
  refine beginAt (s.pull r) P B S (h.pull r) v₀ h₁ ?_
  intro Z K n u W V A C b u₁ e₁ e₂ g
  let p := r.comp b
  refine (t.pull p).refute (q.typed.pull p) (v₀.pull b) (n₀.pull b) u₁ e₁ ?_
  refine f₀ p u₁ (t.chain p (w₀.pull p) (v₀.pull b) u₁ (e.pull b) e₁)
    (W:=W) (V:=V) (A:=A) (C:=C) e₂ ?_
  change Issued K i ((M.to m).to n) ((c.room.to m).to n) ((G ∘ m) ∘ n)
    ((Bounded.binary i (i+1) (localNames i M) c.room G P ρ ∘ m) ∘ n)
    (change (change ρ m) n) B u W V A C
  rw [Bounded.binaryChange]
  exact g

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 有界式的作用域可改为当前点的实际名字。沿恒等投影升一级，只作读数变换。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Column
open Coexist Imprint Relativized
open Speech
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem directly (s : Site E j N) (h : Kept E N N (direct X) k l P Q)
    (w₀ : Here E N w) : Has E P w ↔ Has E Q w :=
  ⟨fun p => h.liftAt (View.idAt s) w₀ p,
   fun q => h.before.extract w₀ ((h.here w₀).mpr q)⟩

def upper (s : Sense E i (i+1) F N D) (w₀ : Here E N w) (e : Env E i F ρ) :
    (point s.site w₀).args k :=
  fun x => ⟨_,(shiftAt s (View.idAt s.site) (Nat.le_refl _)).map (e x)⟩

theorem atPoint (s : Sense E i (i+1) F N D) (w₀ : Here E N w) (e : Env E i F ρ)
    (P : Code k) :
    Meant E i (i+1) F N D P ρ w ↔
      Tower.At (point s.site w₀) (upper s w₀ e) (Bounded.formula P) := by
  let t := shiftAt s (View.idAt s.site) (Nat.le_refl _)
  have b := Bounded.portable i (i+1) (i+1) P t (seated s.site) e
  exact (directly s.site b w₀).trans
    (Tower.matrixAt (Tower.blank Tower.flat) (point s.site w₀) (upper s w₀ e) P).symm

end Column
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 传递名字上的外延与集合归纳，无需这些名字形成预选的列。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Valid

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

def Always (C : F k) := ∀ {w : World} {d : w.D} {ρ : w.args k},
  Hereditary w d → Within w d ρ → Real w d ρ C

theorem Always.quantify (u : Always C) : Always (.all C) := by
  intro w d ρ h t
  rw [realAll]
  intro v a x p
  exact u (h.sendOn a) ((t.sendOn a).more p)

theorem Always.closure (u : Always A) : Always (SetLogic.close A) := by
  induction k with
  | zero => exact u
  | succ k ih => exact ih u.quantify

theorem ext : Always SetLogic.ext := by
  apply Always.quantify
  apply Always.quantify
  apply Always.quantify
  intro w d ρ h t
  exact extBody h ρ t

theorem foundation (h : SetLogic.Pure C) : Always (SetLogic.close (SetLogic.found C)) :=
  Always.closure (A:=SetLogic.found C) (by intro w d ρ u _; exact inFoundation h ρ u)

theorem apply {P : F 0} (h : Always P) (a : Hereditary w d) :
    At w (fun _ : Fin 1 => d) (SetLogic.restrict 0 (SetLogic.embed P)) :=
  (Segment.Matching.closeOff P w (fun _ => d)).mpr (h a (fun i => Fin.elim0 i))

theorem infinite (a : Hereditary w d)
    (h : At w (fun _ => d) (SetLogic.bex (0 : Fin 1) (SetLogic.infinite 0))) :
    At w (fun _ : Fin 1 => d) (SetLogic.restrict 0 (SetLogic.embed SetLogic.infAx)) := by
  apply (Segment.Matching.closeOff SetLogic.infAx w (fun _ => d)).mpr
  rw [atBex] at h
  rw [SetLogic.infAx,realEx]
  intro v r u
  refine h r ?_
  intro l p x y t
  refine u p x y ((matrixAbsolute (infiniteMatrix 0) (a.sendOn (.comp r p)) ?_).mpr ?_)
  · intro i
    cases i using Fin.cases with
    | zero => exact y
    | succ i => exact Fin.elim0 i
  have f := (atRename l (cons x (move p (move r (fun _ : Fin 1 => d))))
    (fun _ : Fin 1 => (0 : Fin 2)) (SetLogic.infinite 0)).mp
  have e : ren (fun _ : Fin 1 => (0 : Fin 2)) (SetLogic.infinite 0) = SetLogic.infinite 0 := rfl
  rw [e] at f
  have e₁ : (cons x (move p (move r (fun _ : Fin 1 => d)))) ∘ (fun _ : Fin 1 => (0 : Fin 2)) =
      cons x (move p (move r Fin.elim0)) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  rw [e₁] at f
  exact f t

end Valid
end VTree.Tower

end IIR.Mahlo

end

section
/-! 用一张表记录需要额外实付的分离与收集。每一公式仍量化域内全部实参数。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Valid
open Guard.Outer

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

def WithinAxiom (w : World) (d : w.D) (B : F 0) :=
  At w (fun _ : Fin 1 => d) (SetLogic.restrict 0 (SetLogic.embed B))

structure Paid (w : World) (d : w.D) (S : List Imprint.Index) (B : Folio.Data) : Prop where
  basic : At w (fun _ : Fin 1 => d) (SetLogic.inside 0 [])
  pair : WithinAxiom w d SetLogic.pair
  join : WithinAxiom w d SetLogic.unionAx
  cut : ∀ p ∈ S, WithinAxiom w d (SetLogic.close (SetLogic.separate (formula p.2)))
  bill : ∀ p ∈ B, WithinAxiom w d (SetLogic.close (SetLogic.collect (formula p.2)))

variable {S S₀ : List Imprint.Index} {R R₀ : Folio.Data}

theorem Paid.less (p : Paid w d S R) (t : S₀ ⊆ S) (r : R₀ ⊆ R) :
    Paid w d S₀ R₀ :=
  ⟨p.basic,p.pair,p.join,fun _ h => p.cut _ (t h),fun _ h => p.bill _ (r h)⟩

theorem Paid.hereditary (p : Paid w d S R) : Hereditary w d :=
  (tranAt (fun _ : Fin 1 => d) 0).mp p.basic.1

theorem Paid.hasInfinity (p : Paid w d S R) : WithinAxiom w d SetLogic.infAx :=
  infinite p.hereditary p.basic.2

def Handles (S : List Imprint.Index) (B : Folio.Data) (A : F 0) :=
  ∀ {w : World} {d : w.D}, Paid w d S B → WithinAxiom w d A

theorem one {A : F 0} (a : SetLogic.KP A) :
    ∃ S R, Handles S R A := by
  cases a with
  | extAx => exact ⟨[],[],fun p => apply ext p.hereditary⟩
  | ind _ h => exact ⟨[],[],fun p => apply (foundation h) p.hereditary⟩
  | pairAx => exact ⟨[],[],fun p => p.pair⟩
  | union => exact ⟨[],[],fun p => p.join⟩
  | inf => exact ⟨[],[],fun p => p.hasInfinity⟩
  | @sep k A h =>
    obtain ⟨P,rfl⟩ := Bounded.reify h
    exact ⟨[⟨k,P⟩],[],fun p => p.cut _ (.head _)⟩
  | @col k A h =>
    obtain ⟨P,rfl⟩ := Bounded.reify h
    exact ⟨[],[⟨k,P⟩],fun p => p.bill _ (.head _)⟩

end Valid
end VTree.Tower

end IIR.Mahlo

end

section
/-! 由任意外部有限 KP 公理表提取实际需登记的矩阵。不同公理可有不同数目的自由参数。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Column
open Coexist Imprint Relativized
open Speech
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Tower.Valid

def Includes (S : List Index) (B : Folio.Data) (L : SetLogic.Fragment) :=
  ∀ {w : Tower.World} {d : w.D}, Paid w d S B →
    Tower.At w (fun _ : Fin 1 => d) (SetLogic.inside 0 L)

theorem fragment (L : SetLogic.Fragment) : ∃ S R, Includes S R L := by
  induction L with
  | nil => exact ⟨[],[],fun p => p.basic⟩
  | cons v L ih =>
    obtain ⟨S,R,h⟩ := one v.property
    obtain ⟨T,Q,z⟩ := ih
    refine ⟨S ++ T,R ++ Q,?_⟩
    intro w d p
    have l : Paid w d S R := p.less (by simp) (by simp)
    have r : Paid w d T Q := p.less (by simp) (by simp)
    rw [SetLogic.inside,Tower.atBoth]
    exact ⟨h l,z r⟩

structure Terms (L : SetLogic.Fragment) where
  conditions : List Index
  charges : Folio.Data
  works : Includes conditions charges L
  script : Code 1
  syntaxAt : Bounded.formula script = SetLogic.inside 0 L

theorem chooseTerms (L : SetLogic.Fragment) : Nonempty (Terms L) := by
  obtain ⟨S,R,h⟩ := fragment L
  obtain ⟨P,b⟩ := Bounded.reify (SetLogic.matrix_inside (0 : Fin 1) L)
  exact ⟨⟨S,R,h,P,b⟩⟩

end Column
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 每个登记好的实际 W 域可作为传递的真实名字来解释。意外嵌套的外延与归纳式在此处处理。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Column
open Coexist Imprint Relativized
open Speech
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Tower.Valid

def raised (s : Sense E i (i+1) F N D) (w₀ : Here E N w) (z₀ : TermAt E z (Name i F)) :
    (point s.site w₀).D := upper s w₀ (unitAt z₀) 0

theorem test (s : Sense E i (i+1) F N D) (w₀ : Here E N w) (z₀ : TermAt E z (Name i F))
    {q : Code 1} {p : SetLogic.F 1} (h : Bounded.formula q = p) :
    Meant E i (i+1) F N D q (unitEnv z) w ↔
    Tower.At (point s.site w₀) (fun _ : Fin 1 => raised s w₀ z₀) p := by
  have e : upper s w₀ (unitAt z₀) = (fun _ : Fin 1 => raised s w₀ z₀) := by
    funext t
    have u : t = 0 := by omega
    subst t
    rfl
  rw [atPoint s w₀ (unitAt z₀),h,e]

variable {S : List Index} {B : Folio.Data}

theorem paid (s : Setting E i (i+1) M N D W V A C) (t : Intact E i M W A S)
    (w₀ : Here E N w)
    (h : Folio.Issued E i M N D R ρ B w W V A C) :
    Paid (point s.laws.target.site w₀) (raised s.laws.target w₀ h.domain.typed) S B := by
  let r := s.laws.target
  let d := h.domain.typed
  refine ⟨(test r w₀ d (basicOf 0)).mp (basicAt s t (unitAt d) 0 rfl w₀),
    (test r w₀ d literalPair).mp (pairActual s t w₀),
    (test r w₀ d literalUnion).mp (gatherActual s t w₀),?_,?_⟩
  · rintro ⟨k,P⟩ e
    exact (test r w₀ d (literalSep P)).mp (sliceActual s t w₀ P e)
  · rintro ⟨k,P⟩ e
    exact (test r w₀ d (Tax.exactCodeOf P)).mp
      (Tax.fromActual r w₀ (h.select r w₀ ⟨k,P⟩ (.tail _ e)))

theorem Terms.meets {L : SetLogic.Fragment} (b : Terms L) (s : Setting E i (i+1) M N D W V A C)
    (t : Intact E i M W A b.conditions) (w₀ : Here E N w)
    (h : Folio.Issued E i M N D R ρ b.charges w W V A C) :
    Meant E i (i+1) (localNames i M) N D b.script (unitEnv (Outer.domain i M W A)) w :=
  (test s.laws.target w₀ h.domain.typed b.syntaxAt).mpr (b.works (paid s t w₀ h))

end Column
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把附加表的全部合取接到指定反射原式。表本身可随每条公理独立选择。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Column
open Coexist Imprint Relativized
open Speech
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {U₀ : SetLogic.Fragment}
open Recite
open Bounded (image)

def request (g : Terms U₀) (P : Code (k+2)) : Code (k+1) :=
  .meet (Recite.relabel (Tax.root k) (g.script))
    (Tax.retain (k:=k) Fin.succ 0 (Tax.ask 0 Fin.succ P))

theorem requestOf (g : Terms U₀) (P : Code (k+2)) :
    Bounded.formula (request g P) =
      Tower.Ledger.localAsk U₀ (Bounded.formula P) := by
  rw [request,Bounded.formula,Relativized.renamed,g.syntaxAt,Tax.insideRoot,Tax.retainOf,Tax.askOf]
  rfl

theorem receives (g : Terms U₀) (P : Code (k+2))
    (s : Setting E i (i+1) M N D W V A C)
    (t : Imprint.Intact E i M W A g.conditions) (w₀ : Here E N w)
    (e : Env E i (localNames i M) ρ)
    (h : Folio.Issued E i M N D
      (Bounded.binary i (i+1) (localNames i M) N D P ρ) ρ g.charges w W V A C) :
    Meant E i (i+1) (localNames i M) N D (request g P)
      (SetLogic.cons (domain i M W A) ρ) w := by
  let a := s.laws.target
  let u := e.more h.domain.typed
  refine (Relativized.joined a u w₀ _ _).mpr ⟨?_,?_⟩
  · rw [Meant,rewire,Tax.rootAt]
    exact g.meets s t w₀ h
  · have z : TogetherIn E i (i+1) (localNames i M) N D (domain i M W A) ρ w :=
      h.domain.contains (.refl E) w₀
    refine Tax.sticks a u w₀ _ _ _ z ?_
    have q : Based E i (i+1) (localNames i M) N D
        (0 : Fin (k+1)) (Fin.succ : SetLogic.Ren k (k+1)) (SetLogic.cons (domain i M W A) ρ) w :=
      ⟨a,u,w₀,h.domain.transitive,z⟩
    exact (Tax.asked q P).mpr h.answers

theorem along (s : Interpretation E i M a π c G) (g : Terms U₀) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (w₀ : Here E c.room w)
    (p : Has E (demand i M c G P ρ) w) (q : Fixed E c.room j Q)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v z : Obj Y},
      Arrow L E m → Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      TermAt L z (candidates i (M.to m)) →
      Meant L i (i+1) (localNames i (M.to m)) (c.room.to m) (G ∘ m) (request g P)
        (SetLogic.cons z (change ρ m)) v → Has L (Q ∘ m) v) :
    Has E Q w := by
  refine Folio.extractList s P g.charges g.conditions e w₀ p q ?_
  intro Y L m v W V A C r v₀ d t h
  let u := s.pull r
  let b := (u.positions.actual v₀).origin.source
  let j₀ : Setting L i (i+1) (M.to m) (c.room.to m) (G ∘ m) W V A C :=
    ⟨b,Model.outer b u,u.lit b,h.shape⟩
  rw [Bounded.binaryChange] at h
  exact f₀ r v₀ d h.domain.typed (receives g P j₀ t v₀ (e.pull r) h)

end Column
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 任意外层实际反射前件触发域内带表的全答。在后续语境交换自由参数。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Column
open Coexist Imprint Relativized
open Speech
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {U₀ : SetLogic.Fragment}
open Recite
open Bounded (image)
def answer (i : Nat) (M : Room X) (c : Table X) (G : Grid X) (g : Terms U₀)
    (P : Code (k+2)) (ρ : Fin k → Obj X) : Place.Row X :=
  someAt c.room (candidates i M)
    (Bounded.openAt i (i+1) (localNames i M) c.room G (Column.request g P) ρ)

theorem reflect (s : Interpretation E i M a π c G) (g : Terms U₀) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (w₀ : Here E c.room w)
    (p : Has E (demand i M c G P ρ) w) : Has E (answer i M c G g P ρ) w := by
  let b := ((Bounded.semantics s.names (Column.request g P)).scope e).dataAt
  refine Column.along s g P e w₀ p (b.anyRow s.positions.site) ?_
  intro Y L m v z r v₀ _ z₀ h
  refine (b.pull r).witness (s.positions.site.pull r) v₀ z₀ ?_
  rw [Bounded.shiftOpen,Bounded.entry]
  exact h

def implication (i : Nat) (M : Room X) (c : Table X) (G : Grid X) (g : Terms U₀)
    (P : Code (k+2)) (ρ : Fin k → Obj X) : Place.Row X :=
  arrowTo (i+1) c.room (demand i M c G P ρ) (answer i M c G g P ρ)

theorem give (s : Interpretation E i M a π c G) (g : Terms U₀) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) :
    Fixed E c.room (i+1) (implication i M c G g P ρ) ∧
    ∀ {w}, Here E c.room w → Has E (implication i M c G g P ρ) w := by
  have f : Fixed E c.room (i+1) (demand i M c G P ρ) :=
    (((s.questions P e).typed s.positions).valid s.positions.site).levelAt (by omega)
  have h : Fixed E c.room (i+1) (answer i M c G g P ρ) :=
    (((Bounded.semantics s.names (Column.request g P)).scope e).dataAt.anyRow s.positions.site).levelAt
      (by omega)
  refine ⟨s.positions.site.arrow f h,?_⟩
  intro w w₀
  refine s.positions.site.produce f h w₀ ?_
  intro Y L m v r v₀ _ a₀
  unfold demand at a₀
  change Has L (gather (candidates i (M.to m)) (solutions (c.room.to m) (candidates i (M.to m))
    (Bounded.binary i (i+1) (localNames i M) c.room G P ρ ∘ m))) v at a₀
  rw [Bounded.binaryChange] at a₀
  change Has L (someAt (c.room.to m) (candidates i (M.to m))
    (Bounded.openAt i (i+1) (localNames i M) c.room G (Column.request g P) ρ ∘ m)) v
  rw [Bounded.shiftOpen]
  exact reflect (s.pull r) g P (e.pull r) v₀ a₀

theorem every (s : Interpretation E i M a π c G) (g : Terms U₀) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) :
    Place.Everywhere E c.room (implication i M c G g P ρ) := by
  intro Y L m w r w₀
  have h : (implication i M c G g P ρ ∘ m) =
      implication i (M.to m) (c.to m) (G ∘ m) g P (change ρ m) := by
    have u : (demand i M c G P ρ ∘ m) = demand i (M.to m) (c.to m) (G ∘ m) P (change ρ m) :=
      congrArg (fun R => gather (candidates i (M.to m))
        (solutions (c.room.to m) (candidates i (M.to m)) R)) (Bounded.binaryChange _ _ m)
    have v : (answer i M c G g P ρ ∘ m) =
        answer i (M.to m) (c.to m) (G ∘ m) g P (change ρ m) :=
      congrArg (someAt (c.room.to m) (candidates i (M.to m)))
        (Bounded.shiftOpen (Column.request g P) ρ m)
    change arrowTo (i+1) (c.room.to m) (demand i M c G P ρ ∘ m) (answer i M c G g P ρ ∘ m) = _
    rw [u,v]
    rfl
  rw [h]
  exact (give (s.pull r) g P (e.pull r)).2 w₀

theorem accept (s : Display E i j M a π c G F N D σ A V t) (g : Terms U₀) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (w₀ : Here E N w)
    (h : AllSolved E (i+1) j F N D (Bounded.binary (i+1) j F N D P (Bounded.image V ρ))
      (residence i (localNames i M) F t V) (residence i (localNames i M) F t V) w) :
    Has E (someAt N (candidates i M) (inScope i j F N D V (Column.request g P) ρ)) w := by
  let b := s.path.every (testAt s P e) (Nat.le_refl _)
  let q := s.path.someRow (checkMoves s (Column.request g P) e) (Nat.le_refl _)
  have u := s.path.globalTruth (s.path.imply b q) (every s.seen g P e)
  exact s.shape.target.site.arrive b.after q.after w₀ (u (Arrow.refl E) w₀) (tested s P e w₀ h)

end Column
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 在显示了全体旧名的上层实点，逐母参数实现原二段反射的任意标准有限表实例。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Column
open Coexist Imprint Relativized
open Speech
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {U₀ : SetLogic.Fragment}
open Recite
open Bounded (image)
theorem remit (s : Display E i j M a π c G F N D σ A V t) (g : Terms U₀) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (w₀ : Here E N w)
    (h : AllSolved E (i+1) j F N D (Bounded.binary (i+1) j F N D P (Bounded.image V ρ))
      (residence i (localNames i M) F t V) (residence i (localNames i M) F t V) w) :
    Meant E (i+1) j F N D (Tax.search 0 Fin.succ (Column.request g P))
      (SetLogic.cons (residence i (localNames i M) F t V) (Bounded.image V ρ)) w := by
  let u := s.based e w₀
  let b := (checkMoves s (Column.request g P) e).second
  refine b.obtainSome s.shape.target.site (Meant.valid u.s u.env _) w₀ (accept s g P e w₀ h) ?_
  intro Y L m v y r v₀ d y₀ y₁
  rw [Bounded.shiftVal]
  let h₀ := u.jump r v₀ d
  refine (Tax.answer h₀ (Column.request g P)).mpr ?_
  let p := s.shape.pull r
  refine Meant.item h₀.s h₀.env v₀ (p.map y₀) (p.enter (s.lit.pull r) y₀ v₀) ?_
  rw [Meant,rewire,SetLogic.cons_up]
  rw [moveScope,Speech.checkAt] at y₁
  exact y₁

def clause (g : Terms U₀) (P : Code (k+2)) : Code (k+1) :=
  Recite.into (Tax.ask 0 Fin.succ P) (Tax.search 0 Fin.succ (Column.request g P))

theorem clauseOf (g : Terms U₀) (P : Code (k+2)) :
    Bounded.formula (clause g P) =
      Tower.limit (Tower.Ledger.body U₀ (Bounded.formula P)) := by
  rw [clause,formulaInto,Tax.askOf,Tax.searchOf,Column.requestOf]
  unfold Tower.limit Tower.Ledger.body SetLogic.wk SetLogic.imp
  rw [SetLogic.ren,SetLogic.ren_neg,SetLogic.restrict,restrictNo]
  rfl

theorem given (s : Display E i j M a π c G F N D σ A V t) (g : Terms U₀) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (w₀ : Here E N w) :
    Meant E (i+1) j F N D (clause g P)
      (SetLogic.cons (residence i (localNames i M) F t V) (Bounded.image V ρ)) w := by
  let h := s.based e w₀
  refine Meant.intro h.s h.env w₀ ?_
  intro Y L m v r v₀ d b
  let h₀ := h.jump r v₀ d
  rw [Bounded.consChange,Bounded.imageChange]
  exact remit (s.pull r) g P (e.pull r) v₀ ((Tax.asked h₀ P).mp b)

def principle (g : Terms U₀) (P : Code (k+2)) : Code 1 := foldCode (clause g P)

theorem principleOf (g : Terms U₀) (P : Code (k+2)) :
    Bounded.formula (principle g P) =
      Tower.limit (Tower.Ledger.principle U₀ (Bounded.formula P)) :=
  foldOf (clause g P) (clauseOf g P)

theorem present (s : Display E i j M a π c G F N D σ A V t) (g : Terms U₀) (P : Code (k+2))
    (w₀ : Here E N w) :
    Meant E (i+1) j F N D (principle g P)
      (unitEnv (residence i (localNames i M) F t V)) w := by
  refine fold s (P:=clause g P) ?_ w₀
  intro Y L m v θ r v₀ e
  exact given (s.pull r) g P e v₀

theorem reflects (s : Interpretation E i M a π c G)
    (r : Reserved E (i+1) (i+1) c.room N σ) (w₀ : Here E N w)
    (L : SetLogic.Fragment) {B : SetLogic.F (k+2)} (u : SetLogic.Matrix B) :
    Tower.Real (point r.target w₀) (universeAt s r w₀) Fin.elim0
      (RecursiveMahlo.principle L B) := by
  obtain ⟨P,rfl⟩ := Bounded.reify u
  obtain ⟨g⟩ := chooseTerms L
  exact belong r.target w₀ (universeAt s r w₀) (principleOf g P) (present (display s r) g P w₀)

end Column
end VTree.Guard.Outer

end IIR.Mahlo

end
