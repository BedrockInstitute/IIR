import IIR.Collection.Part02

set_option autoImplicit false

section
/-! 由有界式恢复相对成员打包，允许所有后来位置续问。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Recite
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

theorem fromLedger (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (b : Meant E i j F M D₁ (ledger b₁) (SetLogic.cons z ρ) w) :
    AtMembers E i j F M D₁ (binary i j F M D₁ b₁ ρ) z w := by
  intro x x₀ x₁ q l d h a
  let p := e.more z₀
  have v := b.member s p w₀ x₀ x₁
  have u := v.mp s (p.more x₀) w₀ ((atPrior s e z₀ w₀ x₀ b₁).mpr q)
  refine u.choose s (p.more x₀) w₀ h ?_
  intro Y L m y z r y₀ g z' t j'
  refine a r y₀ g z' t ?_
  rw [Bounded.consChange,Bounded.consChange] at j'
  rw [Bounded.binaryChange]
  exact (atFound (s.pull r) (e.pull r) (z₀.pull r) y₀ (x₀.pull r) z' b₁).mp j'

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐一绑定实参，每步保持所指域在环境第一位。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Recite
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def swap (k : Nat) : SetLogic.Ren (k+2) (k+2) :=
  SetLogic.cons (Fin.succ 0) (SetLogic.cons 0 (fun i => i.succ.succ))

def wrap (P : Bounded.Code (k+2)) := each 0 (relabel (swap k) P)

def foldCode : {k : Nat} → Bounded.Code (k+1) → Bounded.Code 1
  | 0, C => C
  | _+1, C => foldCode (wrap C)

theorem swapAt (ρ : Fin k → Obj X) (x z : Obj X) :
    SetLogic.cons x (SetLogic.cons z ρ) ∘ swap k = SetLogic.cons z (SetLogic.cons x ρ) := by
  funext a
  cases a using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem Meant.first (v : Meant E i j F M D₁ (wrap b₁) (SetLogic.cons z ρ) w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (g : Has E (VTree.member i j F M D₁ x z) w) :
    Meant E i j F M D₁ b₁ (SetLogic.cons z (SetLogic.cons x ρ)) w := by
  have u := v.member s (e.more z₀) w₀ x₀ g
  rw [Meant,rewire,swapAt] at u
  exact u

theorem TogetherIn.more (t : TogetherIn E i j F M D₁ z ρ w)
    (g : Has E (VTree.member i j F M D₁ x z) w) :
    TogetherIn E i j F M D₁ z (SetLogic.cons x ρ) w := by
  intro a
  cases a using Fin.cases with
  | zero => exact g
  | succ b => exact t b

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在一位环境中取全称闭包的实参。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Recite
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def unitEnv (z : Obj X) := SetLogic.cons z (Fin.elim0 : Fin 0 → Obj X)

theorem unitAt (z₀ : TermAt E z (Name i F)) : Env E i F (unitEnv z) :=
  Env.more (ρ:=(Fin.elim0 : Fin 0 → Obj X)) (fun v => Fin.elim0 v) z₀

theorem singleChange (z : Obj X) (m : Y → X) :
    change (unitEnv z) m = unitEnv (z ∘ m) := by
  funext a
  cases a using Fin.cases with
  | zero => rfl
  | succ z => exact Fin.elim0 z

theorem readAll (s : Sense E i j F M D₁)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (e : Env E i F ρ) (p : TogetherIn E i j F M D₁ z ρ w)
    (v : Meant E i j F M D₁ (foldCode C₀) (unitEnv z) w) :
    Meant E i j F M D₁ C₀ (SetLogic.cons z ρ) w := by
  induction k with
  | zero =>
    have q : ρ = Fin.elim0 := by funext a;exact Fin.elim0 a
    rw [q]
    exact v
  | succ k ih =>
    have d : Env E i F (ρ ∘ Fin.succ) := fun t => e t.succ
    have q : SetLogic.cons (ρ 0) (ρ ∘ Fin.succ) = ρ := by
      funext t
      cases t using Fin.cases <;> rfl
    have u := ih (C₀:=wrap C₀) d (fun t => p t.succ) v
    have h := u.first s d z₀ w₀ (e 0) (p 0)
    rw [q] at h
    exact h

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 任一后来位置上对每个现有实参成立，足以引入全称闭包。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Recite
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def Universal (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (P : Bounded.Code (k+1)) (z : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {θ : Fin k → Obj Y},
    Arrow L E m → Here L (M.to m) v → Env L i (F ∘ m) θ →
    TogetherIn L i j (F ∘ m) (M.to m) (D ∘ m) (z ∘ m) θ v →
    Meant L i j (F ∘ m) (M.to m) (D ∘ m) P (SetLogic.cons (z ∘ m) θ) v

theorem Universal.step (h : Universal E i j F M D₁ b₁ z) (s : Sense E i j F M D₁)
    (z₀ : TermAt E z (Name i F)) :
    Universal E i j F M D₁ (wrap b₁) z := by
  intro Y L m v θ r v₀ p d
  refine Meant.all (s.pull r) (p.more (z₀.pull r)) v₀ ?_
  intro Z K n u y a u₀ g y₀ j₀
  rw [Meant,Bounded.consChange,rewire,swapAt]
  let x := d.later (s.pull r) p (z₀.pull r) v₀ a u₀ g
  exact h (r.comp a) u₀ ((p.pull a).more y₀) (TogetherIn.more x j₀)

theorem Universal.deliver (h : Universal E i j F M D₁ C₀ z) (s : Sense E i j F M D₁)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w) :
    Meant E i j F M D₁ (foldCode C₀) (unitEnv z) w := by
  induction k with
  | zero =>
    exact h (.refl E) (θ:=Fin.elim0) w₀ (fun z => Fin.elim0 z) (fun z => Fin.elim0 z)
  | succ k ih =>
    exact ih (Universal.step h s z₀)

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 一条单参数的有界码，精确检验给定有界矩阵的内域收集。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Recite
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def certificate (P : Bounded.Code (k+2)) := foldCode (ledger P)

theorem recite (s : Sense E i j F M D₁) (z₀ : TermAt E z (Name i F))
    (b : EveryInstance E i j F M D₁ b₁ z) (w₀ : Here E M w) :
    Meant E i j F M D₁ (certificate b₁) (unitEnv z) w := by
  have u : Universal E i j F M D₁ (ledger b₁) z := by
    intro Y L m v θ r v₀ p h
    exact atLedger (s.pull r) p (z₀.pull r) v₀ h (EveryInstance.pull b r)
  exact u.deliver s z₀ w₀

theorem readOut (s : Sense E i j F M D₁) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E M w) (e : Env E i F ρ) (h : TogetherIn E i j F M D₁ z ρ w)
    (u : Meant E i j F M D₁ (certificate b₁) (unitEnv z) w) :
    AtMembers E i j F M D₁ (binary i j F M D₁ b₁ ρ) z w :=
  fromLedger s e z₀ w₀ (readAll (C₀:=ledger b₁) s z₀ w₀ e h u)

def Everywhere (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (C : Bounded.Code 1) (z : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (M.to m) v →
    Meant L i j (F ∘ m) (M.to m) (D ∘ m) C (unitEnv (z ∘ m)) v

theorem exactTest (s : Sense E i j F M D₁) (z₀ : TermAt E z (Name i F))
    (P : Bounded.Code (k+2)) :
    Everywhere E i j F M D₁ (certificate P) z ↔ EveryInstance E i j F M D₁ P z := by
  constructor
  · intro u Y L m v θ r v₀ p d
    exact readOut (s.pull r) (z₀.pull r) v₀ p d (u r v₀)
  · intro g Y L m v r v₀
    exact recite (s.pull r) (z₀.pull r) (EveryInstance.pull g r) v₀

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把单参数的收集检验登记为一个真正的旧语法守卫。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Recite
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def insight (i : Nat) (M : Room X) (z : Obj X) (P : Bounded.Code 1) :=
  localCode i M P (unitEnv z)

theorem insightMove (i : Nat) (M : Room X) (z : Obj X) (P : Bounded.Code 1) (m : Y → X) :
    insight i M z P ∘ m = insight i (M.to m) (z ∘ m) P := by
  rw [insight,localMove,singleChange,insight]

theorem insightTyped (m : Site E i M) (z₀ : TermAt E z (sky i M)) (P : Bounded.Code 1) :
    TermAt E (insight i M z P) (localNames i M) :=
  codeTyped m P (unitAt z₀)

def completeAt (E : Base X) (i : Nat) (M N : Room X)
    (π : Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m → Here L (N.to m) v →
    Has L (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m)) v

def localTruth (i : Nat) (M N : Room X) (π : Row X) :=
  values i (family i M.pt) N (forwards N π (words M))

theorem completeAt.equivalent (u : View E i i M N π) (z₀ : TermAt E z (sky i M))
    (P : Bounded.Code 1) :
    completeAt E i M N π (insight i M z P) ↔
    Everywhere E i i (localNames i M) N (localTruth i M N π) P z := by
  constructor
  · intro h Y L m v r v₀
    have q := h r v₀
    rw [insightMove] at q
    rw [Meant,localTruth,Guard.valueMove]
    exact (localMeaning (u.pull r) P (unitAt (z₀.pull r)) v₀).mp q
  · intro h Y L m v r v₀
    have q := h r v₀
    rw [Meant,localTruth,Guard.valueMove] at q
    rw [insightMove]
    exact (localMeaning (u.pull r) P (unitAt (z₀.pull r)) v₀).mpr q

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在任意未来投影下，由一次登记取回同一闭句的真值。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Recite
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

theorem completeAt.pull (h : completeAt E i M N π x) (r : Arrow L E m) :
    completeAt L i (M.to m) (N.to m) (π ∘ m) (x ∘ m) :=
  fun k => h (r.comp k)

theorem completeAt.keep (h : completeAt E i M N π x) (u : View E i i N S σ)
    (p : Kept E N S σ i i (meaning i M N π x) (meaning i M S (raw σ π) x)) :
    completeAt E i M S (raw σ π) x := by
  intro Y L m v r v₀
  let g := p.pull r
  rw [Guard.meaningMove, Guard.meaningMove] at g
  exact g.liftAt (u.pull r) v₀ (h r (u.maps r v₀))

def Secured (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π : Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Field Y} {σ : Row Y},
    Arrow L E m → Ground L i a → Projection L i (d.to m) a σ →
    completeAt L i (M.to m) a.room (raw σ (π ∘ m)) (x ∘ m)

theorem completeAt.keepAll {d : Field X} (h : completeAt E i M d.room π x)
    (p : Understood E i M d e π x) (b : Projection E i d e unitRow) :
    Secured E i M e π x := by
  intro Y L m a σ r z g
  exact completeAt.keep (completeAt.pull h r) ((b.pull r).compose g).view (p r z g)

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 保守扩张位置承载整条任意参数的收集检验。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Recite
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def rosterName (i : Nat) (s : Booklet X) := roster i s (sunrise i s.base)
def message (i : Nat) (s : Booklet X) (P : Bounded.Code (k+2)) :=
  insight i s.base (rosterName i s) (certificate P)

theorem entryTyped (a : Assembled E i s c d₀ σ) (P : Bounded.Code (k+2)) :
    TermAt E (message i s P) (localNames i s.base) :=
  insightTyped a.lamp.ready.reader.source a.lamp.all.code (certificate P)

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 整张地址册容纳任何一份实际给出的登记名单。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Banner

def sheet (i : Nat) (s : Booklet X) := tag i (citizen i s) s.width s.names

def Input (E : Base X) (i : Nat) (s : Booklet X) (f : Obj X) :=
  TermAt E f (question i s.base (citizen i s)) ∧
  Scoped E i s.base s.width s.names s.text (citizen i s) f

theorem Input.pull (h : Input E i s f) (r : Arrow L E m) :
    Input L i (s.to m) (f ∘ m) := ⟨h.1.pull r,Scoped.pull h.2 r⟩

theorem data (a : Built E i s) : Form E (citizen i s) (i+1) :=
  names a.book.names.form

theorem sheetAt (a : Built E i s) : Ready E i (citizen i s) (sheet i s) :=
  tagAt (data a) a.baseOK.small a.book.names.names

theorem covers (a : Built E i s)
    (p : Recorded E i s.width s.kinds s.names (citizen i s) t) :
    Includes E i (citizen i s) t (sheet i s) := by
  intro Y L m x r x₀
  obtain ⟨u,u₀,k⟩ := p.slots r x₀
  let a' := a.pull r
  let d := data a'
  let b := a'.baseOK.small
  let h := a'.book.names.names
  exact ⟨_,u₀.conv (tagBeta d b h).rev,k.rev.thenEq (tagged d b h u₀).rev⟩

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end
