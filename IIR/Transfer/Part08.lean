import IIR.Transfer.Part07

set_option autoImplicit false

section
/-! 否定的保真须在任意后继重新应用子式，不把当前真值当成全后续判断。 -/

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

theorem flip (p : Code k) (a : Exact p) : Exact (.deny p) := by
  intro X E i j l F N D u r ρ w h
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
    intro X E i j l F N D u r ρ w h
    rw [clip,joined h.s h.env h.here,joined h.s h.source h.here,a h,b h]
  | seek d q a => exact seek d q a

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 换位编译对原对象公式成立。所有证明均处理带参数的反向 de Bruijn。 -/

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

theorem renRestrict (r : SetLogic.Ren k l) (d : Fin k) (A : SetLogic.F k) :
    SetLogic.ren r (SetLogic.restrict d A) =
      SetLogic.restrict (r d) (SetLogic.ren r A) := by
  induction A generalizing l with
  | and _ _ a b | or _ _ a b => simp only [SetLogic.ren,SetLogic.restrict,a,b]
  | all _ a | ex _ a =>
    simp only [SetLogic.ren,SetLogic.restrict,SetLogic.ball,SetLogic.bex,a]
    rfl
  | _ => rfl

theorem renamed (r : SetLogic.Ren k l) (p : Code k) :
    Bounded.formula (Recite.relabel r p) = SetLogic.ren r (Bounded.formula p) := by
  induction p generalizing l with
  | mem => rfl
  | deny _ a => rw [Recite.relabel,Bounded.formula,Bounded.formula,SetLogic.ren_neg,a]
  | meet _ _ a b => rw [Recite.relabel,Bounded.formula,Bounded.formula,SetLogic.ren,a,b]
  | seek _ _ a =>
    simp only [Recite.relabel,Bounded.formula,SetLogic.ren,SetLogic.bex,a]
    rfl

theorem formulaAll (d : Fin k) (p : Code (k+1)) :
    Bounded.formula (Recite.each d p) = SetLogic.ball d (Bounded.formula p) := by
  simp only [Recite.each,Bounded.formula,SetLogic.bex,SetLogic.neg,SetLogic.ball,SetLogic.neg_neg]

theorem formulaInto (p q : Code k) :
    Bounded.formula (Recite.into p q) = SetLogic.imp (Bounded.formula p) (Bounded.formula q) := by
  simp only [Recite.into,Bounded.formula,SetLogic.neg,SetLogic.imp,SetLogic.neg_neg]

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 给带参标准语句取全称闭包，并保留限制算子的字面句法。 -/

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

theorem swapSuccessor (k : Nat) :
    (Recite.swap k ∘ Fin.succ) = SetLogic.up (Fin.succ : SetLogic.Ren k (k+1)) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem wrapOf (p : Code (k+2)) {A : SetLogic.F (k+1)}
    (h : Bounded.formula p = Tower.limit A) :
    Bounded.formula (Recite.wrap p) = Tower.limit (.all A) := by
  unfold Recite.wrap
  rw [formulaAll,renamed,h]
  unfold Tower.limit SetLogic.wk
  rw [renRestrict,SetLogic.ren_comp,swapSuccessor]
  rfl

theorem foldOf (p : Code (k+1)) {A : SetLogic.F k}
    (h : Bounded.formula p = Tower.limit A) :
    Bounded.formula (foldCode p) = Tower.limit (SetLogic.close A) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Recite.wrap p) (wrapOf p h)

def output (p : Code (k+1)) : Code (k+1) :=
  .seek 0 (clip (Fin.succ 0) (SetLogic.up Fin.succ) p)

theorem formulaOutput (p : Code (k+1)) :
    Bounded.formula (output p) = Tower.limit (.ex (Bounded.formula p)) := by
  rw [output,Bounded.formula,clipOf]
  rfl

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把真实地址表看成实际域。域中每个地址和其解码名字逐处相应。 -/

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

structure Setting (E : Base X) (i j : Nat) (M N : Room X) (D : Grid X)
    (W V A C : Obj X) : Prop where
  base : Site E i M
  laws : Model.Laws E i j (family i M.pt) (bright i) N D
  light : Lit E (localNames i M) N D (topGate i M)
  data : Branches E i W V A C (localNames i M)

namespace Setting
variable (h : Setting E i j M N D W V A C)
include h
theorem pull (r : Arrow L E m) : Setting L i j (M.to m) (N.to m) (D ∘ m)
    (W ∘ m) (V ∘ m) (A ∘ m) (C ∘ m) := by
  refine ⟨h.base.pull r,h.laws.pull r,?_,h.data.pull r⟩
  rw [← topMove]
  exact h.light.pull r

theorem here :
    Shows E i j (localNames i M) N D W (unrestricted j) A (domain i M W A) :=
  House.occupants h.laws.target h.light h.data

theorem admits (x₀ : TermAt E x (sky i M)) (w₀ : Here E N w)
    (p : Hull.Has E (sky i M) W A x) :
    Has E (member i j (localNames i M) N D x (domain i M W A)) w :=
  House.enter h.laws.target h.light h.data x₀ w₀ p

theorem descends :
    Transmits E i j (localNames i M) N D (domain i M W A) := by
  intro Y L m v x y r v₀ x₀ y₀
  rw [domainMove]
  let q := h.pull r
  exact House.transitive q.laws.target q.light q.data x₀ y₀ v₀

end Setting
end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把带矩阵的实际见证改写成原对象语法的相对存在。 -/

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

theorem outputOf (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (p : Code (k+1))
    (e : Env E i F ρ) (w₀ : Here E N w)
    (a : TogetherIn E i j F N D z ρ w)
    (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x z) w)
    (t : Meant E i j F N D p (SetLogic.cons x ρ) w) :
    Meant E i j F N D (output p) (SetLogic.cons z ρ) w := by
  let q : Based E i j F N D (0 : Fin (k+1)) (Fin.succ : Fin k → _) (SetLogic.cons z ρ) w :=
    ⟨s,e.more z₀,w₀,h,a⟩
  exact Meant.item s (e.more z₀) w₀ x₀ x₁ ((apart q p (exactClip p) x₀ x₁).mpr t)

def Reliable (P : Code (k+1)) (u : Imprint.Act k) :=
  ∀ {X : Type} {E : Base X} {i j : Nat} {M N : Room X} {D : Grid X}
      {ρ : Fin k → Obj X} {w W V A C : Obj X},
    Setting E i j M N D W V A C → Env E i (localNames i M) ρ → Here E N w →
    Meant E i j (localNames i M) N D P (SetLogic.cons (u i M ρ) ρ) w

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 输入专有相对成员见证时，按其地址逐次取值，验算后把同名参数换回。 -/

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

variable {P₀ : Code (k+1)} {u : Imprint.Act k}

theorem assigned (h : Setting E i j M N D W V A C)
    (p : Imprint.Method u) (g : Imprint.Closed E i M W A u) (b : Reliable P₀ u)
    (e : Env E i (localNames i M) ρ) (w₀ : Here E N w)
    (a : TogetherIn E i j (localNames i M) N D (domain i M W A) ρ w) :
    Meant E i j (localNames i M) N D (output P₀) (SetLogic.cons (domain i M W A) ρ) w := by
  let s := h.laws.target
  let r := Meant.valid s (e.more h.here.code) (output P₀)
  refine selectAddresses s h.here e w₀ a r ?_
  intro Y L m v θ k₀ v₀ d θ₀ r₀ u₀
  let q := h.pull k₀
  let t := q.laws.target
  let x₀ := p.checked (ρ:=θ) q.base θ₀
  let x₁ := q.admits x₀ v₀ (g k₀ θ₀ r₀)
  let u₁ := a.later s e h.here.code w₀ k₀ v₀ d
  rw [Bounded.shiftVal,Bounded.consChange,domainMove]
  rw [domainMove] at u₁
  refine outputOf t q.here.code q.descends P₀ (e.pull k₀) v₀ u₁ x₀ x₁ ?_
  let z := u₀.symm t (e.pull k₀) θ₀ v₀
  exact (Bounded.semantics t P₀).cohere (.refl L) (θ₀.more x₀)
    ((e.pull k₀).more x₀) v₀ (z.more (t.self x₀ v₀)) (b q θ₀ v₀)

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 域内任意有限参数的存在型闭句，由一次合法的有限元加入得到。 -/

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

variable {P₀ : Code (k+1)} {u : Imprint.Act k}

def envelope (P : Code (k+1)) : Code 1 := foldCode (output P)

theorem formulaEnvelope (P : Code (k+1)) :
    Bounded.formula (envelope P) =
      SetLogic.restrict 0 (SetLogic.embed (SetLogic.close (.ex (Bounded.formula P)))) := by
  rw [envelope,foldOf _ (formulaOutput P)]
  have e : (Fin.succ : SetLogic.Ren 0 1) = Fin.elim0 := by funext x;exact Fin.elim0 x
  unfold Tower.limit SetLogic.wk
  rw [e]
  rfl

theorem grant (h : Setting E i j M N D W V A C)
    (p : Imprint.Method u) (g : Imprint.Closed E i M W A u) (b : Reliable P₀ u)
    (w₀ : Here E N w) :
    Meant E i j (localNames i M) N D (envelope P₀) (unitEnv (domain i M W A)) w := by
  apply Universal.deliver _ h.laws.target h.here.code w₀
  intro Y L m v θ a v₀ d q
  rw [domainMove] at q ⊢
  refine assigned (h.pull a) p ?_ b d v₀ q
  intro Z K n σ c
  exact g (a.comp c)

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 满足配对公理所需的两个真实成员，同一个集合还保有小地址。 -/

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

def adjoin : Code 3 := .meet (.mem 2 0) (.mem 1 0)

theorem pairWorks : Reliable adjoin Imprint.pair := by
  intro X E i j M N D ρ w W V A C s e w₀
  let a := s.laws.target
  let b := e.more (Imprint.pairMethod.checked s.base e)
  refine (joined a b w₀ _ _).mpr ?_
  exact a.pairing s.light (e 1) (e 0) w₀

theorem pairActual {S : List Imprint.Index}
    (h : Setting E i j M N D W V A C) (t : Imprint.Intact E i M W A S) (w₀ : Here E N w) :
    Meant E i j (localNames i M) N D (envelope adjoin) (unitEnv (domain i M W A)) w :=
  grant h Imprint.pairMethod t.pairs pairWorks w₀

theorem literalPair :
    Bounded.formula (envelope adjoin) = SetLogic.restrict 0 (SetLogic.embed SetLogic.pair) := by
  rw [formulaEnvelope]
  rfl

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 并公理以两次实成员访问组成一条命中。 -/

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

def gather : Code 2 := Recite.each 1 (Recite.each 0 (.mem 0 2))

theorem unionWorks : Reliable gather Imprint.join := by
  intro X E i j M N D ρ w W V A C s e w₀
  let a := s.laws.target
  let b := e.more (Imprint.joinMethod.checked s.base e)
  refine Meant.all a b w₀ ?_
  intro Y L m v y r v₀ _ y₀ y₁
  refine Meant.all (a.pull r) ((b.pull r).more y₀) v₀ ?_
  intro Z K n u x t u₀ g x₀ x₁
  let j₀ := r.comp t
  let y₂ := ((a.pull r).memberAt y₀ ((e 0).pull r)).move t (v₀.pull t) u₀ g (y₁.pull t)
  exact (a.pull j₀).unionBound (s.light.pull j₀) ((e 0).pull j₀)
    (y₀.pull t) x₀ u₀ y₂ x₁

theorem gatherActual {S : List Imprint.Index}
    (h : Setting E i j M N D W V A C) (t : Imprint.Intact E i M W A S) (w₀ : Here E N w) :
    Meant E i j (localNames i M) N D (envelope gather) (unitEnv (domain i M W A)) w :=
  grant h Imprint.joinMethod t.unions unionWorks w₀

theorem literalUnion :
    Bounded.formula (envelope gather) = SetLogic.restrict 0 (SetLogic.embed SetLogic.unionAx) := by
  rw [formulaEnvelope,gather,formulaAll,formulaAll]
  rfl

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 任意合法解释上的自然数集合有实成员，且相对每个成员有取后继的相对答复。 -/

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

def inhabit (d : Fin k) : Code k := .seek d (Recite.each 0 (.mem 0 1))
def growth (d : Fin k) : Code k := Recite.each d (.seek d.succ (.mem 1 0))
def infinite (d : Fin k) : Code k := .meet (inhabit d) (growth d)

theorem infiniteOf (d : Fin k) :
    Bounded.formula (infinite d) = SetLogic.infinite d := by
  rw [infinite,inhabit,growth,Bounded.formula,Bounded.formula,formulaAll,formulaAll]
  rfl

theorem starts (s : Sense E i j F N D) (h : Lit E F N D t)
    (e : Env E i F ρ) (d : Fin k) (r : ρ d = Infinite.forever i F t) (w₀ : Here E N w) :
    Meant E i j F N D (inhabit d) ρ w := by
  let u := Infinite.full s h
  let a := Infinite.zeroType E i
  let x := u.actual s a
  refine Meant.item s e w₀ x ?_ (Meant.all s (e.more x) w₀ ?_)
  · rw [r]
    exact u.put s w₀ a (yesAt _ _ _)
  · intro Y L m v y r v₀ d y₀ y₁
    exact y₁

theorem progresses (s : Sense E i j F N D) (h : Lit E F N D t)
    (e : Env E i F ρ) (d : Fin k) (r : ρ d = Infinite.forever i F t) (w₀ : Here E N w) :
    Meant E i j F N D (growth d) ρ w := by
  refine Meant.all s e w₀ ?_
  intro Y L m v y b v₀ _ y₀ y₁
  let a := s.pull b
  let q := Infinite.full a (h.pull b)
  let z := (e.pull b).more y₀
  let p := Meant.valid a z (.seek d.succ (.mem 1 0))
  rw [r] at y₁
  refine q.casesAt a y₀ v₀ p y₁ ?_
  intro Z K n x u g x₀ _ u₀ _ c
  let a' := a.pull g
  let h' := (h.pull b).pull g
  let q' := Infinite.full a' h'
  let t₀ := q'.actual a' u₀
  let t₁ := q'.actual a' (Infinite.succType u₀)
  rw [Bounded.shiftVal]
  refine Meant.item a' (z.pull g) x₀ t₁ ?_ ?_
  · change Has K (member i j _ _ _ _ ((ρ d ∘ m) ∘ n)) x
    rw [r]
    exact q'.put a' x₀ (Infinite.succType u₀) (yesAt _ _ _)
  · exact a'.changeMember t₀ (y₀.pull g) t₁ x₀ (a'.sym (y₀.pull g) t₀ x₀ c)
      (Infinite.successor a' h' u₀ x₀)

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 原空表仍要求传递和包容一个无穷集合。两个要求均由同一册实付。 -/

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

def basic (d : Fin k) : Code k :=
  .meet (Recite.each d (Recite.each 0 (.mem 0 d.succ.succ))) (.seek d (infinite 0))

theorem basicOf (d : Fin k) : Bounded.formula (basic d) = SetLogic.inside d [] := by
  rw [basic,Bounded.formula,formulaAll,formulaAll,Bounded.formula,Bounded.formula,infiniteOf]
  rfl

theorem basicAt {S : List Imprint.Index}
    (s : Setting E i j M N D W V A C) (t : Imprint.Intact E i M W A S)
    (e : Env E i (localNames i M) ρ) (d : Fin k)
    (q : ρ d = domain i M W A) (w₀ : Here E N w) :
    Meant E i j (localNames i M) N D (basic d) ρ w := by
  let a := s.laws.target
  refine (joined a e w₀ _ _).mpr ⟨?_,?_⟩
  · refine Meant.all a e w₀ ?_
    intro Y L m v x r v₀ _ x₀ x₁
    refine Meant.all (a.pull r) ((e.pull r).more x₀) v₀ ?_
    intro Z K n u y h u₀ g y₀ y₁
    let x₂ := ((a.pull r).memberAt x₀ ((e d).pull r)).move h
      (v₀.pull h) u₀ g (x₁.pull h)
    change Has K (member i j _ _ _ y ((ρ d ∘ m) ∘ n)) u
    rw [q] at x₂ ⊢
    exact s.descends (r.comp h) u₀ y₀ (x₀.pull h) x₂ y₁
  · let f := (Infinite.full a s.light).code
    have y : Hull.Has E (sky i M) W A (Infinite.forever i (localNames i M) (topGate i M)) :=
      t.infinite (.refl E) (ρ:=Fin.elim0) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    refine Meant.item a e w₀ f ?_ ?_
    · rw [q]
      exact s.admits f w₀ y
    · let z := e.more f
      exact (joined a z w₀ _ _).mpr
        ⟨starts a s.light z 0 rfl w₀,progresses a s.light z 0 rfl w₀⟩

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 分离取原有界式在新加入的两个变量之后作代入。 -/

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

def test (p : Code (k+1)) := Recite.relabel (SetLogic.up SetLogic.shift₂) p

def subset (p : Code (k+1)) :=
  Code.meet (Recite.each 0 (.meet (.mem 0 2) (test p))) (Recite.each 1 (Recite.into (test p) (.mem 0 1)))

theorem literalSep (p : Code (k+1)) :
    Bounded.formula (envelope (subset p)) =
      SetLogic.restrict 0 (SetLogic.embed (SetLogic.close (SetLogic.separate (Bounded.formula p)))) := by
  rw [formulaEnvelope,subset,Bounded.formula,formulaAll,formulaAll,formulaInto]
  simp only [test,Bounded.formula,renamed]
  rfl

theorem atTest (p : Code (k+1)) (x z y : Obj X) (ρ : Fin k → Obj X) :
    Bounded.val i j F N D (test p) (SetLogic.cons x (SetLogic.cons z (SetLogic.cons y ρ))) =
    Bounded.val i j F N D p (SetLogic.cons x ρ) := by
  rw [test,rewire,SetLogic.cons_up]
  rfl

theorem sliceOf (s : Setting E i j M N D W V A C)
    (p : Code (k+1)) (h : Env E i (localNames i M) ρ)
    (y₀ : TermAt E y (sky i M)) (g : Arrow L E m) {v t : Obj Y}
    (t₀ : TermAt L t (sky i (M.to m))) (v₀ : Here L (N.to m) v) :
    Has L (member i j (localNames i M ∘ m) (N.to m) (D ∘ m)
      t (Imprint.slice p i M (SetLogic.cons y ρ) ∘ m)) v ↔
      Has L (member i j (localNames i M ∘ m) (N.to m) (D ∘ m) t (y ∘ m)) v ∧
      Has L (Bounded.val i j (localNames i M ∘ m) (N.to m) (D ∘ m) p
        (SetLogic.cons t (change ρ m))) v := by
  rw [(Imprint.sliceMethod p).maps,Bounded.consChange]
  exact Imprint.sliced (s.pull g).laws p (h.pull g) (y₀.pull g) t₀ v₀

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 分离语句的两个全称分别在子集和原集合上作语义验算。 -/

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

theorem sliceRow (s : Setting E i j M N D W V A C) (p : Code (k+1))
    (h : Env E i (localNames i M) ρ) (y₀ : TermAt E y (sky i M)) (w₀ : Here E N w) :
    Meant E i j (localNames i M) N D (subset p)
      (SetLogic.cons (Imprint.slice p i M (SetLogic.cons y ρ)) (SetLogic.cons y ρ)) w := by
  let e := h.more y₀
  let t := e.more ((Imprint.sliceMethod p).checked s.base e)
  let a := s.laws.target
  refine (joined a t w₀ _ _).mpr ⟨Meant.all a t w₀ ?_,Meant.all a t w₀ ?_⟩
  · intro Y L m v x r v₀ _ x₀ x₁
    have d := (sliceOf s p h y₀ r x₀ v₀).mp x₁
    refine (joined (a.pull r) ((t.pull r).more x₀) v₀ _ _).mpr ⟨d.1,?_⟩
    rw [Meant,Bounded.consChange,Bounded.consChange,atTest]
    exact d.2
  · intro Y L m v x r v₀ _ x₀ x₁
    refine Meant.intro (a.pull r) ((t.pull r).more x₀) v₀ ?_
    intro Z K n u b u₀ g p₀
    let x₂ := ((a.pull r).memberAt x₀ (y₀.pull r)).move b
      (v₀.pull b) u₀ g (x₁.pull b)
    rw [Meant,Bounded.consChange,Bounded.consChange,Bounded.consChange,
      Bounded.consChange,Bounded.consChange,atTest] at p₀
    exact (sliceOf s p h y₀ (r.comp b) (x₀.pull b) u₀).mpr ⟨x₂,p₀⟩

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end
