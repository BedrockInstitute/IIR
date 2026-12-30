import IIR.Collection.Part01

set_option autoImplicit false

section
/-! 以任意稳定目标消去成员存在。 -/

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

theorem Meant.choose (h : Meant E i j F M D₁ (.seek d C₀) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (p : Fixed E M l P₀)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (VTree.member i j (F ∘ m) (M.to m) (D₁ ∘ m) y (ρ d ∘ m)) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) C₀ (SetLogic.cons y (change ρ m)) v →
      Has L (P₀ ∘ m) v) : Has E P₀ w := by
  refine ((semantics s C₀).scope e).useAt (e d) w₀ p h ?_
  intro Y L m v y r v₀ z y₀ x₀ j₀
  rw [Bounded.shiftOpen,Bounded.entry] at j₀
  exact f r v₀ z y₀ x₀ j₀

theorem Meant.valid (s : Sense E i j F M D₁) (e : Env E i F ρ) (P : Bounded.Code k) :
    Fixed E M j (Bounded.val i j F M D₁ P ρ) := (semantics s P).valid (.refl E) e

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 有界蕴涵用未来位置的问答刻画。 -/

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

def into (P Q : Bounded.Code k) : Bounded.Code k := .deny (.meet P (.deny Q))

theorem Meant.mp (h : Meant E i j F M D₁ (into P Q) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (b : Meant E i j F M D₁ P ρ w) : Meant E i j F M D₁ Q ρ w :=
  s.site.arrive (Meant.valid s e P) (Meant.valid s e Q) w₀ h b

theorem Meant.intro (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) P (change ρ m) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) Q (change ρ m) v) :
    Meant E i j F M D₁ (into P Q) ρ w := by
  refine s.site.produce (Meant.valid s e P) (Meant.valid s e Q) w₀ ?_
  intro Y L m v r v₀ z d
  rw [Bounded.shiftVal] at d ⊢
  exact f r v₀ z d

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从有界全称逐个恢复指定域中的真实成员。 -/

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

def each (d : Fin k) (P : Bounded.Code (k+1)) : Bounded.Code k :=
  .deny (.seek d (.deny P))

theorem Meant.member (h : Meant E i j F M D₁ (each d C₀) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (p : Has E (VTree.member i j F M D₁ x (ρ d)) w) :
    Meant E i j F M D₁ C₀ (SetLogic.cons x ρ) w := by
  let u := Meant.valid s (e.more x₀) C₀
  refine u.extract w₀ (s.site.dismiss (s.site.fitsNo u.typed) w₀ ?_)
  intro Y L m v r v₀ z n
  let t := s.pull r
  let y := (s.memberAt x₀ (e d)).move r (w₀.pull r) v₀ z (p.pull r)
  let g := h.push s e w₀ r v₀ z
  let b := Meant.valid t (e.pull r) (.seek d (.deny C₀))
  refine t.site.against b.typed v₀ g (Meant.item t (e.pull r) v₀ (x₀.pull r) y ?_)
  change Has L (no (M.to m) (Bounded.val i j F M D₁ C₀ (SetLogic.cons x ρ) ∘ m)) v at n
  rw [Bounded.shiftVal,Bounded.consChange] at n
  exact n

theorem Meant.all (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (VTree.member i j (F ∘ m) (M.to m) (D₁ ∘ m) y (ρ d ∘ m)) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) C₀ (SetLogic.cons y (change ρ m)) v) :
    Meant E i j F M D₁ (each d C₀) ρ w := by
  refine s.site.dismiss (Meant.valid s e (.seek d (.deny C₀))).typed w₀ ?_
  intro Y L m v r v₀ z n
  rw [Bounded.shiftVal] at n
  let b : Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) (.seek d (.deny C₀)) (change ρ m) v := n
  refine b.choose (s.pull r) (e.pull r) v₀ (s.pull r).site.stopped ?_
  intro Z K n u y a u₀ q y₀ y₁ d'
  let l := r.comp a
  let g := s.site.chain l (w₀.pull l) (v₀.pull a) u₀ (z.pull a) q
  exact (s.pull l).site.against (Meant.valid (s.pull l) ((e.pull l).more y₀) C₀).typed
    u₀ d' (f l u₀ g y₀ y₁)

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 改编参数位置的语义，沿 GuardDomainRestrict 的重命名逐层处理量词。 -/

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

def relabel : {k l : Nat} → SetLogic.Ren k l → Bounded.Code k → Bounded.Code l
  | _, _, f, .mem x y => .mem (f x) (f y)
  | _, _, f, .meet p q => .meet (relabel f p) (relabel f q)
  | _, _, f, .deny p => .deny (relabel f p)
  | _, _, f, .seek d p => .seek (f d) (relabel (SetLogic.up f) p)

theorem rewire (P : Bounded.Code k) (f : SetLogic.Ren k l) (θ : Fin l → Obj X) :
    Bounded.val i j F M D₁ (relabel f P) θ = Bounded.val i j F M D₁ P (θ ∘ f) := by
  induction P generalizing l with
  | mem => rfl
  | meet _ _ a b => rw [relabel,Bounded.val,Bounded.val,a,b]
  | deny _ a => rw [relabel,Bounded.val,Bounded.val,a]
  | seek _ _ a =>
    rw [relabel,Bounded.val,Bounded.val]
    congr 1
    funext r v
    rw [a,SetLogic.cons_up]

def slot (P : Bounded.Code (k+2)) (f : SetLogic.Ren k l) :=
  relabel (SetLogic.up (SetLogic.up f)) P

theorem inSlot (P : Bounded.Code (k+2)) (f : SetLogic.Ren k l)
    (θ : Fin l → Obj X) (x y : Obj X) :
    Meant E i j F M D₁ (slot P f) (SetLogic.cons y (SetLogic.cons x θ)) w ↔
    Has E (holds (binary i j F M D₁ P (θ ∘ f)) x y) w := by
  rw [Meant,slot,rewire,SetLogic.cons_up,SetLogic.cons_up,Bounded.binaryAt]

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 给定子项，取指定域中的相对存在答复。 -/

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

variable {θ : Fin l → Obj X}

theorem oneSlot (s : Sense E i j F M D₁) (e : Env E i F θ)
    (w₀ : Here E M w) (x₀ : TermAt E x (Name i F)) (P : Bounded.Code (k+2))
    (f : SetLogic.Ren k l) (d : Fin l) :
    Meant E i j F M D₁ (.seek d.succ (slot P f)) (SetLogic.cons x θ) w ↔
    Has E (solves i j F M D₁ (binary i j F M D₁ P (θ ∘ f)) x (θ d)) w := by
  let v := Bounded.regular s P (ρ:=θ ∘ f) (fun a => e (f a))
  constructor
  · intro h
    refine h.choose s (e.more x₀) w₀ (v.answered x₀ (e d)) ?_
    intro Y L m u z r u₀ _ z₀ z₁ p
    refine (v.pull r).place (x₀.pull r) ((e d).pull r) u₀ z₀ z₁ ?_
    rw [Bounded.consChange,inSlot] at p
    rw [Bounded.binaryChange]
    exact p
  · intro h
    refine v.useChoice x₀ (e d) w₀ h
      (Meant.valid s (e.more x₀) (.seek d.succ (slot P f))) ?_
    intro Y L m u z r u₀ _ z₀ z₁ p
    rw [Bounded.shiftVal,Bounded.consChange]
    refine Meant.item (s.pull r) ((e.pull r).more (x₀.pull r)) u₀ z₀ z₁ ?_
    rw [inSlot]
    rw [Bounded.binaryChange] at p
    exact p

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐成员全答和有界式中两次受限量化互推。 -/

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

def column (P : Bounded.Code (k+2)) (f : SetLogic.Ren k l) (u v : Fin l) :=
  each u (.seek v.succ (slot P f))

theorem readColumn {θ : Fin l → Obj X} (s : Sense E i j F M D₁)
    (e : Env E i F θ) (w₀ : Here E M w) (P : Bounded.Code (k+2))
    (f : SetLogic.Ren k l) (u v : Fin l) :
    Meant E i j F M D₁ (column P f u v) θ w ↔
    AllSolved E i j F M D₁ (binary i j F M D₁ P (θ ∘ f)) (θ u) (θ v) w := by
  constructor
  · intro h Y L m a b r a₀ t b₀ b₁
    have q := h.push s e w₀ r a₀ t
    unfold column at q
    rw [Bounded.binaryChange]
    exact (oneSlot (s.pull r) (e.pull r) a₀ b₀ P f v).mp
      (q.member (s.pull r) (e.pull r) a₀ b₀ b₁)
  · intro h
    refine Meant.all s e w₀ ?_
    intro Y L m a b r a₀ t b₀ b₁
    have q := h r a₀ t b₀ b₁
    rw [Bounded.binaryChange] at q
    exact (oneSlot (s.pull r) (e.pull r) a₀ b₀ P f v).mpr q

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 固定参数和输入，区分旧域答复与新收集集答复。 -/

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

def prior (P : Bounded.Code (k+2)) :=
  column P (fun i => i.succ.succ) 0 (Fin.succ 0)

def found (P : Bounded.Code (k+2)) :=
  column P (fun i => i.succ.succ.succ) (Fin.succ 0) 0

def storeIn (P : Bounded.Code (k+2)) :=
  Bounded.Code.seek (Fin.succ 0) (found P)

def account (P : Bounded.Code (k+2)) := into (prior P) (storeIn P)
def ledger (P : Bounded.Code (k+2)) := each 0 (account P)

theorem atPrior (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (P : Bounded.Code (k+2)) :
    Meant E i j F M D₁ (prior P) (SetLogic.cons x (SetLogic.cons z ρ)) w ↔
    AllSolved E i j F M D₁ (binary i j F M D₁ P ρ) x z w :=
  readColumn s ((e.more z₀).more x₀) w₀ P (fun i => i.succ.succ) 0 (Fin.succ 0)

theorem atFound (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (y₁ : TermAt E y (Name i F)) (P : Bounded.Code (k+2)) :
    Meant E i j F M D₁ (found P) (SetLogic.cons y (SetLogic.cons x (SetLogic.cons z ρ))) w ↔
    AllSolved E i j F M D₁ (binary i j F M D₁ P ρ) x y w :=
  readColumn s (((e.more z₀).more x₀).more y₁) w₀ P (fun i => i.succ.succ.succ) (Fin.succ 0) 0

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 由实到成员前件恢复当前收集量词。 -/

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

theorem recover (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (p : Has E (VTree.member i j F M D₁ x z) w)
    (b : AtMembers E i j F M D₁ (binary i j F M D₁ b₁ ρ) z w)
    (h : Meant E i j F M D₁ (prior b₁) (SetLogic.cons x (SetLogic.cons z ρ)) w) :
    Meant E i j F M D₁ (storeIn b₁) (SetLogic.cons x (SetLogic.cons z ρ)) w := by
  let q := (e.more z₀).more x₀
  refine b x₀ p ((atPrior s e z₀ w₀ x₀ b₁).mp h) (Meant.valid s q (storeIn b₁)) ?_
  intro Y L m v y r v₀ _ y₀ y₁ a
  rw [Bounded.shiftVal,Bounded.consChange,Bounded.consChange]
  rw [Bounded.binaryChange] at a
  let d := s.pull r
  let g := (e.pull r).more (z₀.pull r)
  refine Meant.item d (g.more (x₀.pull r)) v₀ y₀ y₁ ?_
  exact (atFound d (e.pull r) (z₀.pull r) v₀ (x₀.pull r) y₀ b₁).mpr a

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在参数还未闭合时，把域内收集编成一条有界式。 -/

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

theorem atLedger (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : TogetherIn E i j F M D₁ z ρ w)
    (b : EveryInstance E i j F M D₁ b₁ z) :
    Meant E i j F M D₁ (ledger b₁) (SetLogic.cons z ρ) w := by
  refine Meant.all s (e.more z₀) w₀ ?_
  intro Y L m v x r v₀ t x₀ x₁
  rw [Bounded.consChange]
  refine Meant.intro (s.pull r) (((e.pull r).more (z₀.pull r)).more x₀) v₀ ?_
  intro Z K n u a u₀ g q
  rw [Bounded.consChange,Bounded.consChange] at q ⊢
  let j' := r.comp a
  let x₂ := ((s.pull r).memberAt x₀ (z₀.pull r)).move a (v₀.pull a) u₀ g (x₁.pull a)
  let k := s.site.chain j' (w₀.pull j') (v₀.pull a) u₀ (t.pull a) g
  exact recover (s.pull j') (e.pull j') (z₀.pull j') u₀ (x₀.pull a) x₂
    (b j' u₀ (e.pull j') (p.later s e z₀ w₀ j' u₀ k)) q

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end
