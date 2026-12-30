import IIR.Transfer.Part06

set_option autoImplicit false

section
/-! 总名单的拒绝只支付其原始名单，两个合取分量同域读取。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {B : Code (l+2)}

theorem Blocked.pay (s : Interpretation E i M a π c G)
    (P : Code (k+2)) (h : Env E i (localNames i M) ρ) (w₀ : Here E c.room w)
    (z : Blocked E i M c.room G
      (Bounded.binary i (i+1) (localNames i M) c.room G P ρ) ρ B w)
    (b : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ)
    (u₀ : All E i M a π p (candidates i M) (script i M P ρ)) :
    Response E i M p.field (p.route π) p.test p.prior := by
  obtain ⟨W,V,A,C,v,t,d,τ,j,y,d₀,g,y₀,u⟩ := reserve b P h u₀ B
  let a₁ := (inputs b P h).ask
  let k := servesAt b.view v.base.small v.names a₁ y₀.typed
  let r := meetAt b.view k (receiptAt b.view v B)
  apply Response.before g
  exact Refute.reclaim (Blocked.refute s v a₁ y₀ (s.questions P h)
    (Bounded.regular s.names P h) h t w₀ z b e) b r d₀ g.down y₀.typed u

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 在原全答位置排除一切真实子域都不满足附加收集的情形。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem reflect (s : Interpretation E i M a π c G)
    (P : Code (k+2)) (B : Code (l+2))
    (h : Env E i (localNames i M) ρ) (w₀ : Here E c.room w)
    (u₀ : Has E (demand i M c G P ρ) w)
    (z : Blocked E i M c.room G
      (Bounded.binary i (i+1) (localNames i M) c.room G P ρ) ρ B w) :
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
  have z₁ : Blocked L i (M.to m) (c.to m).room (G ∘ m)
      (Bounded.binary i (i+1) (localNames i M) c.room G P ρ ∘ m)
      (change ρ m) B (w ∘ m) := Blocked.pull z j
  rw [Bounded.binaryChange] at z₁
  exact Blocked.pay (s.pull j) P (h.pull j) (w₀.pull j) z₁ v e l₁

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 同域消去。外场实际取得的带参域及其收集证书可用于任意稳定目标。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem extract (s : Interpretation E i M a π c G)
    (P : Code (k+2)) (B : Code (l+2)) (h : Env E i (localNames i M) ρ)
    (w₀ : Here E c.room w) (u₀ : Has E (demand i M c G P ρ) w) (q : Fixed E c.room j Q)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v W V A C : Obj Y},
      Arrow L E m → Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      Actual L i (M.to m) (c.room.to m) (G ∘ m)
        (Bounded.binary i (i+1) (localNames i M) c.room G P ρ ∘ m)
        (change ρ m) B v W V A C → Has L (Q ∘ m) v) : Has E Q w := by
  let t := s.names.site
  refine q.extract w₀ (t.dismiss (t.fitsNo q.typed) w₀ ?_)
  intro Y L m v r v₀ e n₀
  have h₁ : Has L (demand i M c G P ρ ∘ m) v :=
    (((s.questions P h).typed s.positions).valid t).move r (w₀.pull r) v₀ e (u₀.pull r)
  rw [demandMove] at h₁
  refine reflect (s.pull r) P B (h.pull r) v₀ h₁ ?_
  intro Z K n u W V A C b u₁ e₁ g
  let p := r.comp b
  refine (t.pull p).refute (q.typed.pull p) (v₀.pull b) (n₀.pull b) u₁ e₁ ?_
  refine f₀ p u₁ (t.chain p (w₀.pull p) (v₀.pull b) u₁ (e.pull b) e₁)
    (W:=W) (V:=V) (A:=A) (C:=C) ?_
  change Actual K i ((M.to m).to n) ((c.room.to m).to n) ((G ∘ m) ∘ n)
    ((Bounded.binary i (i+1) (localNames i M) c.room G P ρ ∘ m) ∘ n)
    (change (change ρ m) n) B u W V A C
  rw [Bounded.binaryChange]
  exact g

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 固定有限元的实际小运算。仅在所有原像都已有地址时才要结果的地址。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Imprint
open Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

abbrev Act (k : Nat) := ∀ {X : Type}, Nat → Room X → (Fin k → Obj X) → Obj X

structure Method {k : Nat} (u : Act k) : Prop where
  checked : ∀ {X : Type} {i : Nat} {E : Base X} {M : Room X} {ρ : Fin k → Obj X},
    Site E i M → Env E i (localNames i M) ρ → TermAt E (u i M ρ) (sky i M)
  maps : ∀ {X Y : Type} (i : Nat) (M : Room X) (ρ : Fin k → Obj X) (m : Y → X),
    u i M ρ ∘ m = u i (M.to m) (change ρ m)

def Closed (E : Base X) (i : Nat) (M : Room X) (W A : Obj X) (u : Act k) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ : Fin k → Obj Y}, Arrow L E m →
    Env L i (localNames i (M.to m)) ρ →
    AtCode L (sky i (M.to m)) (W ∘ m) (A ∘ m) ρ →
    Hull.Has L (sky i (M.to m)) (W ∘ m) (A ∘ m) (u i (M.to m) ρ)

variable {u : Act k}

def extra (i : Nat) (M : Room X) (u : Act k) : Supplement X :=
  fun L m W _ A _ => Closed L i (M.to m) W A u

def localBatch (i : Nat) (M : Room X) (A : Obj X) (u : Act k) : Batches X k :=
  fun L m W D ρ => Hull.Has L (sky i (M.to m)) W (answers (A ∘ m) D) (u i (M.to m) ρ)

theorem Method.supply (h : Method u) (s : Site E i M) : Supply E i M (extra i M u) := by
  intro O T B A C D r
  obtain ⟨_,a⟩ := r.title
  have q : enterEach E i O (sky i M) (localBatch i M A u) := by
    intro Y L m b ρ t
    let j := h.checked (ρ:=ρ) (s.pull b) t
    refine (Dates.Code.birth (a.pull b) j).deduce ?_
    intro Z K n W d _ _ e
    have c := e (.refl K)
    change Hull.Has K (sky i (M.to (m ∘ n))) W (answers (A ∘ m ∘ n) d)
      (u i ((M.to m).to n) (change ρ n))
    rw [← h.maps]
    exact c
  refine (Dates.Code.multi a q).deduce ?_
  intro Y L m W d _ _ v Z K n ρ p g e
  exact v p g e

end Imprint
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 两个实参的配对、并的上界及全体自然数都由小运算给出。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Imprint
open Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

def formTable (i : Nat) (M : Room X) := values i (family i M.pt) M (words M)

theorem fullTable (s : Site E i M) :
    Sense E i i (localNames i M) M (formTable i M) :=
  decode (localWords s)

theorem litTable (s : Site E i M) :
    Lit E (localNames i M) M (formTable i M) (topGate i M) :=
  ⟨emptyAt (localWords s).syntaxTy,trueEverywhere (localWords s)⟩

def pair : Act 2 :=
  fun i M ρ => pairNames i (localNames i M) (topGate i M) (ρ 1) (ρ 0)
def join : Act 1 :=
  fun i M ρ => unionName i (localNames i M) (topGate i M) (ρ 0)
def omega : Act 0 :=
  fun i M _ => Infinite.forever i (localNames i M) (topGate i M)

theorem pairMethod : Method pair := by
  refine ⟨fun s e => (fullTable s).pairedAt (litTable s) (e 1) (e 0),?_⟩
  intro X Y i M ρ m
  cases i <;> rfl

theorem joinMethod : Method join := by
  refine ⟨fun s e => (fullTable s).unionAt (litTable s) (e 0),?_⟩
  intro X Y i M ρ m
  cases i <;> rfl

theorem omegaMethod : Method omega := by
  refine ⟨fun s _ => (Infinite.full (fullTable s) (litTable s)).code,?_⟩
  intro X Y i M ρ m
  cases i <;> rfl

end Imprint
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 保持原集合的子名，守卫改作原守卫和目标有界公式同时成立。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Imprint
open Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (openAt)

def cookie (i : Nat) (F t y : Obj X) (b : Code (k+1)) (ρ : Fin k → Obj X) :=
  assemble (together i F t (applied (gate i (Name i F) y))
    (Function.curry (matrixAt i b (next F) (next t) (onBranches i F y ρ))))

def select (i : Nat) (F t y : Obj X) (b : Code (k+1)) (ρ : Fin k → Obj X) :=
  node i (Name i F) (Ix i (Name i F) y) (cookie i F t y b ρ) (child i (Name i F) y)

theorem readCookie (s : Model.Laws E i j F t N D) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Model.Range E i j F N D (Ix i (Name i F) y)
      (cookie i F t y b ρ) (screened i j (Name i F) D y (openAt i j (Name i F) N D b ρ)) := by
  let c := s.target.syntaxTy
  exact ((Model.gatesRead s (size c y₀) (gates c y₀)).conjunction s
    (Model.branchTest (Model.matrixSound i j b) s h y₀)).range s

theorem showSelect (s : Model.Laws E i j F t N D) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Shows E i j (Name i F) N D (Ix i (Name i F) y)
      (screened i j (Name i F) D y (openAt i j (Name i F) N D b ρ))
      (child i (Name i F) y) (select i F t y b ρ) := by
  let q := readCookie s b h y₀
  let u := s.target.showNode q.size q.terms (children s.target.syntaxTy y₀)
  refine u.alternative q.batch ?_
  intro Y L m w a r w₀ a₀
  exact (q.atArg r a₀).atPoint w₀

end Imprint
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 任意层的读数若满足联结词和小量词律，就可逐点读出本次分离。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Imprint
open Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem selectLaw (s : Model.Laws E i j F t N D) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F)))
    (x₀ : TermAt E x (Name i (Name i F))) (w₀ : Here E N w) :
    Has E (member i j (Name i F) N D x (select i F t y b ρ)) w ↔
      Has E (member i j (Name i F) N D x y) w ∧
      Has E (Bounded.val i j (Name i F) N D b (SetLogic.cons x ρ)) w := by
  let p := (Bounded.semantics s.target b).scope h
  let q := showSelect s b h y₀
  rw [← Bounded.entry]
  exact ⟨s.target.screenedOnly y₀ p.dataAt p.same q x₀ w₀,
    fun z => s.target.screenedAll y₀ p.dataAt p.same q x₀ w₀ z.1 z.2⟩

theorem cookieMove (i : Nat) (F t y : Obj X) (b : Code (k+1))
    (ρ : Fin k → Obj X) (m : Y → X) :
    cookie i F t y b ρ ∘ m = cookie i (F ∘ m) (t ∘ m) (y ∘ m) b (change ρ m) := by
  let u : Y × Term → X × Term := fun q => (m q.1,q.2)
  have g : change (onBranches i F y ρ) u =
      onBranches i (F ∘ m) (y ∘ m) (change ρ m) :=
    branchChange i F y ρ (m ∘ Prod.fst) Prod.snd
  have z := matrixMove i b (next F) (next t) (onBranches i F y ρ) u
  rw [g] at z
  have e : Function.curry (matrixAt i b (next F) (next t) (onBranches i F y ρ)) ∘ m =
      Function.curry (matrixAt i b (next (F ∘ m)) (next (t ∘ m))
        (onBranches i (F ∘ m) (y ∘ m) (change ρ m))) := congrArg Function.curry z
  change assemble (together i (F ∘ m) (t ∘ m)
    (applied (gate i (Name i F) y) ∘ m)
    (Function.curry (matrixAt i b (next F) (next t) (onBranches i F y ρ)) ∘ m)) = _
  rw [e]
  rfl

end Imprint
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 由一个标准有界式码取得一条分离加入律，传递给所有后续代入。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Imprint
open Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem selectMove (i : Nat) (F t y : Obj X) (b : Code (k+1))
    (ρ : Fin k → Obj X) (m : Y → X) :
    select i F t y b ρ ∘ m = select i (F ∘ m) (t ∘ m) (y ∘ m) b (change ρ m) := by
  unfold select
  rw [← cookieMove]
  rfl

def slice (b : Code (k+1)) : Act (k+1) :=
  fun i M ρ => select i (family i M.pt) (bright i) (ρ 0) b (ρ ∘ Fin.succ)

theorem sliceMethod (b : Code (k+1)) : Method (slice b) := by
  constructor
  · intro X i E M ρ s h
    exact (showSelect (Model.original (localWords s) (alwaysOn s)) b
      (ρ:=ρ ∘ Fin.succ) (fun l => h l.succ) (h 0)).code
  · intro X Y i M ρ m
    exact selectMove i (family i M.pt) (bright i) (ρ 0) b (ρ ∘ Fin.succ) m

theorem sliced (s : Model.Laws E i j (family i M.pt) (bright i) N D)
    (b : Code (k+1)) (h : Env E i (localNames i M) ρ)
    (y₀ : TermAt E y (sky i M)) (x₀ : TermAt E x (sky i M)) (w₀ : Here E N w) :
    Has E (member i j (localNames i M) N D x (slice b i M (SetLogic.cons y ρ))) w ↔
      Has E (member i j (localNames i M) N D x y) w ∧
      Has E (Bounded.val i j (localNames i M) N D b (SetLogic.cons x ρ)) w :=
  selectLaw s b h y₀ x₀ w₀

end Imprint
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 同一原地址载体内，容许外部指定任意有限张标准有界式的分离表。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Imprint
open Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

abbrev Index := Σ k : Nat, Code (k+1)

def Screens (E : Base X) (i : Nat) (M : Room X) (W A : Obj X) (S : List Index) :=
  ∀ z ∈ S, Closed E i M W A (slice z.2)

def screens (i : Nat) (M : Room X) (S : List Index) : Supplement X :=
  fun L m W _ A _ => Screens L i (M.to m) W A S

theorem screensReady (h : Site E i M) (S : List Index) : Supply E i M (screens i M S) := by
  induction S with
  | nil =>
    intro O T V A C D p
    refine ((green h) p).deduce ?_
    intro Y L m W d _ _ _ z b
    exact False.elim (List.not_mem_nil b)
  | cons z S ih =>
    intro O T V A C D p
    refine ((Supply.add ((sliceMethod z.2).supply h) ih) p).deduce ?_
    intro Y L m W d _ _ v t u
    obtain ⟨a,b⟩ := v (.refl L)
    obtain rfl|e := List.mem_cons.mp u
    · exact a
    · exact b _ e

structure Intact (E : Base X) (i : Nat) (M : Room X) (W A : Obj X) (S : List Index) : Prop where
  pairs : Closed E i M W A pair
  unions : Closed E i M W A join
  infinite : Closed E i M W A omega
  filters : Screens E i M W A S

theorem Intact.pull {S : List Index} (p : Intact E i M W A S) (r : Arrow L E m) :
    Intact L i (M.to m) (W ∘ m) (A ∘ m) S :=
  ⟨fun n => p.pairs (r.comp n),fun n => p.unions (r.comp n),
    fun n => p.infinite (r.comp n),fun t u {_ _ _ _} n => p.filters t u (r.comp n)⟩

def intact (i : Nat) (M : Room X) (S : List Index) : Supplement X :=
  fun L m W _ A _ => Intact L i (M.to m) W A S

theorem intactReady (h : Site E i M) (S : List Index) : Supply E i M (intact i M S) := by
  intro O T V A C D p
  refine ((Supply.add (pairMethod.supply h) (Supply.add (joinMethod.supply h)
    (Supply.add (omegaMethod.supply h) (screensReady h S)))) p).deduce ?_
  intro Y L m W d _ _ e
  obtain ⟨a,b,c,z⟩ := e (.refl _)
  exact ⟨a,b,c,z⟩

end Imprint
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 保留各参数的位置映射，并将所有实际量词改在指定集合上解释。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Relativized
open Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

def clip : {k l : Nat} → Fin l → SetLogic.Ren k l → Code k → Code l
  | _, _, _, r, .mem a b => .mem (r a) (r b)
  | _, _, d, r, .deny p => .deny (clip d r p)
  | _, _, d, r, .meet p q => .meet (clip d r p) (clip d r q)
  | _, _, d, r, .seek y p =>
    .seek d (.meet (.mem 0 (r y).succ) (clip d.succ (SetLogic.up r) p))

theorem restrictNo (d : Fin l) (P : SetLogic.F l) :
    SetLogic.restrict d (SetLogic.neg P) = SetLogic.neg (SetLogic.restrict d P) := by
  induction P with
  | and _ _ a b | or _ _ a b => simp only [SetLogic.neg,SetLogic.restrict,a,b]
  | all _ a | ex _ a => simp only [SetLogic.neg,SetLogic.restrict,SetLogic.ball,SetLogic.bex,a]
  | _ => rfl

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

end IIR.Mahlo

end

section
/-! 逐位置的实传递域。只要求原式真正读取的参数在域内，域名自身无须为自身成员。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Relativized
open Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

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
theorem source : Env E i F (η ∘ g₁) := fun t => h.env (g₁ t)

theorem jump {v : Obj Y} (r : Arrow L E m)
    (v₀ : Here L (N.to m) v) (e : Way L (N.to m) (w ∘ m) v) :
    Based L i j (F ∘ m) (N.to m) (D ∘ m) d₁ g₁ (change η m) v :=
  ⟨h.s.pull r,h.env.pull r,v₀,fun u => h.down (r.comp u),
    h.stored.later h.s h.source (h.env d₁) h.here r v₀ e⟩

theorem more (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x (η d₁)) w) :
    Based E i j F N D d₁.succ (SetLogic.up g₁) (SetLogic.cons x η) w := by
  refine ⟨h.s,h.env.more x₀,h.here,h.down,?_⟩
  rw [SetLogic.cons_up]
  exact TogetherIn.more h.stored x₁

end Based
end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 对真实换基和任意参数位移的双向有界读数。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Relativized
open Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

def Exact (p : Code k) :=
  ∀ {X : Type} {E : Base X} {i j l : Nat} {F : Obj X} {N : Room X}
    {D : Grid X} {d : Fin l} {r : SetLogic.Ren k l} {η : Fin l → Obj X} {w : Obj X},
    Based E i j F N D d r η w →
    (Meant E i j F N D (clip d r p) η w ↔
      Meant E i j F N D p (η ∘ r) w)

theorem joined (s : Sense E i j F N D) (e : Env E i F ρ) (w₀ : Here E N w)
    (p q : Code k) :
    Meant E i j F N D (.meet p q) ρ w ↔
      Meant E i j F N D p ρ w ∧ Meant E i j F N D q ρ w :=
  paired (Meant.valid s e p) (Meant.valid s e q) w₀

theorem apart (h : Based E i j F N D d₁ g₁ η w)
    (p : Code (k+1)) (a : Exact p)
    (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x (η d₁)) w) :
    Meant E i j F N D (clip d₁.succ (SetLogic.up g₁) p) (SetLogic.cons x η) w ↔
      Meant E i j F N D p (SetLogic.cons x (η ∘ g₁)) w := by
  have b := a (h.more x₀ x₁)
  rw [SetLogic.cons_up] at b
  exact b

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 存在有界量词的两个方向，只有由原式进入子域时用传递性。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Relativized
open Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

theorem seek (d : Fin k) (p : Code (k+1)) (a : Exact p) :
    Exact (.seek d p) := by
  intro X E i j l F N D u r ρ w h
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

end IIR.Mahlo

end
