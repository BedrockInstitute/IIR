import IIR.Subdomain.Part16

set_option autoImplicit false

section
/-! 任何指定有界关系都能在同一册、同一保守内场给出收集。 -/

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

def clerk (M : Room X) (a : Field X) (π : Row X) (R : Rate X)
    (T : Obj X) (b : Field (X × Term)) (o : Family X) (W B A C D : Obj X) :
    Booklet X := ⟨M,a,π,T,b,o,W,B,A,C,D,R⟩

theorem everyMatrix (h : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (j : Inputs E i M f g u y) (e : SoundChoice E i M u) (P : Bounded.Code (k+2)) :
    ∃ T b o W B A C D c d σ,
      let s := clerk M a π R T b o W B A C D
      Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t ∧
      CanAsk E i M W A C P ∧ Assembled E i s c d σ ∧
      ColInside E i s c.room (tableValues i s c) (sunrise i M) P := by
  obtain ⟨T,b,o,W,B,A,C,D,k,j₀,m,l,d₀,r₀⟩ := makeAtlasCol h v p₀ r j P
  let s := clerk M a π R T b o W B A C D
  have a₀ : Built E i s := k
  obtain ⟨c,d,σ,z⟩ := a₀.mounted j₀ e l d₀
  exact ⟨T,b,o,W,B,A,C,D,c,d,σ,k,j₀,m,r₀,z,z.answers r₀⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同值参数在任一后继仍保留真实解。 -/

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

theorem atEquivalent (d : Sense E i j F M D₁) (p : Env E i F ρ) (q : Env E i F τ₀)
    (w₀ : Here E M w) (h : Align E i j F M D₁ ρ τ₀ w)
    (x₀ : TermAt E x (Name i F)) (y₁ : TermAt E y (Name i F))
    (P : Bounded.Code (k+2))
    (t : Has E (holds (binary i j F M D₁ P ρ) x y) w) :
    Has E (holds (binary i j F M D₁ P τ₀) x y) w := by
  rw [Bounded.binaryAt] at t ⊢
  exact (Bounded.semantics d P).cohere (.refl E)
    ((p.more x₀).more y₁) ((q.more x₀).more y₁)
    w₀ ((h.more (d.self x₀ w₀)).more (d.self y₁ w₀)) t

theorem solveEquivalent (d : Sense E i j F M D₁) (p : Env E i F ρ) (q : Env E i F τ₀)
    (w₀ : Here E M w) (h : Align E i j F M D₁ ρ τ₀ w)
    (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E y (Name i F)) (P : Bounded.Code (k+2))
    (b : Has E (solves i j F M D₁ (binary i j F M D₁ P ρ) x y) w) :
    Has E (solves i j F M D₁ (binary i j F M D₁ P τ₀) x y) w := by
  let v := Bounded.regular d P q
  refine (Bounded.regular d P p).useChoice x₀ b₀ w₀ b (v.answered x₀ b₀) ?_
  intro Y L m u z r u₀ t z₀ j₀ a₀
  refine (v.pull r).place (x₀.pull r) (b₀.pull r) u₀ z₀ j₀ ?_
  rw [Bounded.binaryChange] at a₀ ⊢
  exact atEquivalent (d.pull r) (p.pull r) (q.pull r) u₀ (h.push d p q w₀ r u₀ t)
    (x₀.pull r) z₀ P a₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把相对全答搬到未来的逐点等价参数。 -/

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

theorem answersEquivalent {θ : Fin k → Obj Y} {a' : Obj Y} (d : Sense E i j F M D₁)
    (p : Env E i F ρ) (b₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (r : Arrow L E m) (q : Env L i (F ∘ m) θ) (a₀ : Here L (M.to m) a')
    (t : Way L (M.to m) (w ∘ m) a')
    (h : Align L i j (F ∘ m) (M.to m) (D₁ ∘ m) (change ρ m) θ a')
    (P : Bounded.Code (k+2))
    (v : AllSolved E i j F M D₁ (binary i j F M D₁ P ρ) x y w) :
    AllSolved L i j (F ∘ m) (M.to m) (D₁ ∘ m)
      (binary i j (F ∘ m) (M.to m) (D₁ ∘ m) P θ) (x ∘ m) (y ∘ m) a' := by
  intro Z K n u z s u₀ b z₀ c₀
  let l := d.site.chain (r.comp s) (w₀.pull (r.comp s)) (a₀.pull s) u₀ (t.pull s) b
  have j₀ := v (r.comp s) u₀ l z₀ c₀
  rw [Bounded.binaryChange] at j₀ ⊢
  exact solveEquivalent (d.pull (r.comp s)) (p.pull (r.comp s)) (q.pull s) u₀
    (h.push (d.pull r) (p.pull r) q a₀ s u₀ b) z₀ (b₀.pull (r.comp s)) P j₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 只指定参数在本域中为相对成员。 -/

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

def TogetherIn (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D₁ : Grid X)
    (z : Obj X) (ρ : Fin k → Obj X) (w : Obj X) :=
  ∀ t, Has E (VTree.member i j F M D₁ (ρ t) z) w

theorem TogetherIn.later {w' : Obj Y} (p : TogetherIn E i j F M D₁ z ρ w)
    (d : Sense E i j F M D₁) (e : Env E i F ρ) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E M w) (r : Arrow L E m) (v₀ : Here L (M.to m) w')
    (t : Way L (M.to m) (w ∘ m) w') :
    TogetherIn L i j (F ∘ m) (M.to m) (D₁ ∘ m) (z ∘ m) (change ρ m) w' :=
  fun u => (d.memberAt (e u) z₀).move r (w₀.pull r) v₀ t ((p u).pull r)

theorem AtCode.cons {x : Obj X} (u : Hull.Has E F W A x) (p : AtCode E F W A ρ) :
    AtCode E F W A (SetLogic.cons x ρ) := by
  intro a
  cases a using Fin.cases with
  | zero => exact u
  | succ a => exact p a

theorem Align.consParts {ρ : Fin (k+1) → Obj X} (h : Has E (similar i j F M D₁ (ρ 0) x) w)
    (p : Align E i j F M D₁ (ρ ∘ Fin.succ) τ₀ w) :
    Align E i j F M D₁ ρ (SetLogic.cons x τ₀) w := by
  intro a
  cases a using Fin.cases with
  | zero => exact h
  | succ a => exact p a

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 有限元数个相对成员在局部目标下可同时取得地址。 -/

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

theorem selectAddresses (s : Sense E i j F M D₁) (p : Shows E i j F M D₁ W G A z)
    (e : Env E i F ρ) (w₀ : Here E M w) (h : TogetherIn E i j F M D₁ z ρ w)
    (d : Fixed E M l P₀)
    (ask : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {θ : Fin k → Obj Y},
      Arrow L E m → Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      Env L i (F ∘ m) θ → AtCode L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) θ →
      Align L i j (F ∘ m) (M.to m) (D₁ ∘ m) (change ρ m) θ v → Has L (P₀ ∘ m) v) :
    Has E P₀ w := by
  induction k generalizing X with
  | zero =>
    exact ask (.refl E) w₀ (s.site.stay (.refl E) w₀) e (fun t => Fin.elim0 t) (e.align s w₀)
  | succ k ih =>
    refine p.casesAt s (e 0) w₀ d (h 0) ?_
    intro Y L m v t r v₀ j₀ t₀ _ b
    let s' := s.pull r
    let g := (p.pull r).actual s' t₀
    let q := TogetherIn.later h s e p.code w₀ r v₀ j₀
    have e₀ : Env L i (F ∘ m) (change ρ m ∘ Fin.succ) := fun t => e.pull r t.succ
    refine ih s' (p.pull r) e₀ v₀ (fun t => q t.succ) (d.pull r) ?_
    intro Z K n u θ a u₀ t' h' x' l'
    let c := r.comp a
    let j₁ := s.site.chain c (w₀.pull c) (v₀.pull a) u₀ (j₀.pull a) t'
    refine ask c u₀ j₁ (h'.more (g.pull a)) (AtCode.cons ⟨_,t₀.pull a,?_⟩ x')
      (Align.consParts ?_ l')
    · exact (g.pull a).same
    · exact (s'.similarAt ((e 0).pull r) g).move a (v₀.pull a) u₀ t' (b.pull a)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在实际参数的当前位置表述收集。 -/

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

def AtMembers (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D₁ : Grid X)
    (A : Place.Matrix X) (z w : Obj X) :=
  ∀ {x : Obj X}, TermAt E x (Name i F) → Has E (VTree.member i j F M D₁ x z) w →
  AllSolved E i j F M D₁ A x z w →
  ∀ {l : Nat} {P₀ : Row X}, Fixed E M l P₀ →
    (∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y},
      Arrow L E m → Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      TermAt L b (Name i (F ∘ m)) →
      Has L (VTree.member i j (F ∘ m) (M.to m) (D₁ ∘ m) b (z ∘ m)) v →
      AllSolved L i j (F ∘ m) (M.to m) (D₁ ∘ m) (A ∘ m) (x ∘ m) b v →
      Has L (P₀ ∘ m) v) → Has E P₀ w

def EveryInstance (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D₁ : Grid X)
    (P : Bounded.Code (k+2)) (z : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {θ : Fin k → Obj Y},
    Arrow L E m → Here L (M.to m) v → Env L i (F ∘ m) θ →
    TogetherIn L i j (F ∘ m) (M.to m) (D₁ ∘ m) (z ∘ m) θ v →
    AtMembers L i j (F ∘ m) (M.to m) (D₁ ∘ m)
      (binary i j (F ∘ m) (M.to m) (D₁ ∘ m) P θ) (z ∘ m) v

theorem EveryInstance.pull (p : EveryInstance E i j F M D₁ b₁ z) (r : Arrow L E m) :
    EveryInstance L i j (F ∘ m) (M.to m) (D₁ ∘ m) b₁ (z ∘ m) :=
  fun a h e u => p (r.comp a) h e u

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把逐地址登记的收集转成任意域内参数上的同一个矩阵。 -/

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

def ByAddress (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D₁ : Grid X)
    (P : Bounded.Code (k+2)) (W A z : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {θ : Fin k → Obj Y},
    Arrow L E m → Env L i (F ∘ m) θ →
    AtCode L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) θ →
    LocalCollection L i j (F ∘ m) (M.to m) (D₁ ∘ m)
      (binary i j (F ∘ m) (M.to m) (D₁ ∘ m) P θ) (z ∘ m)

theorem ByAddress.exact (h : ByAddress E i j F M D₁ b₁ W A z)
    (s : Sense E i j F M D₁) (p : Shows E i j F M D₁ W G A z) :
    EveryInstance E i j F M D₁ b₁ z := by
  intro Y L m w ρ r w₀ e t x x₀ x₁ u l P d g
  let a := s.pull r
  let b := p.pull r
  refine selectAddresses a b e w₀ t d ?_
  intro Z K n v θ k v₀ z' e' t' h'
  let c := a.pull k
  let g' := (a.memberAt x₀ b.code).move k (w₀.pull k) v₀ z' (x₁.pull k)
  let q := answersEquivalent a e b.code w₀ k e' v₀ z' h' b₁ u
  refine h (r.comp k) e' t' (.refl K) v₀ (x₀.pull k) g' q (d.pull k) ?_
  intro U H o v' l' k' v'₀ t'' l'₀ y₀ a'
  let z₀ := a.site.chain (k.comp k') (w₀.pull (k.comp k')) (v₀.pull k') v'₀ (z'.pull k') t''
  refine g (k.comp k') v'₀ z₀ l'₀ y₀ ?_
  rw [Bounded.binaryChange]
  let u₀ := (h'.symm c (e.pull k) e' v₀).push c e' (e.pull k) v₀ k' v'₀ t''
  rw [Bounded.binaryChange] at a'
  let c' := c.pull k'
  exact answersEquivalent c' (e'.pull k') l'₀ v'₀ (.refl H) (e.pull (k.comp k')) v'₀
    (c'.site.stay (.refl H) v'₀) u₀ b₁ a'

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 登记给定关系后，实到域内参数均可使用。 -/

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

theorem ColInside.display (h : ColInside E i s c.room D₁ o₀ b₁)
    (d : LitRoom E i s c D₁ o₀) :
    EveryInstance E i i (localNames i s.base) c.room D₁ b₁ (roster i s o₀) := by
  refine ByAddress.exact ?_ d.sense d.all
  intro Y L m θ r t p
  rw [rosterMove]
  exact h r t p

theorem Assembled.everyAt (h : Assembled E i s c d₀ σ)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    EveryInstance E i i (localNames i s.base) c.room (tableValues i s c)
      b₁ (roster i s (sunrise i s.base)) :=
  ColInside.display (h.answers b) h.lamp

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 原始输入、守卫、内域、同一参数化收集的联合实例。 -/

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

theorem everyReal (h : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (j : Inputs E i M f g u y) (e : SoundChoice E i M u) (P : Bounded.Code (k+2)) :
    ∃ T b o W B A C D c d σ,
      let s := clerk M a π R T b o W B A C D
      Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t ∧
      Assembled E i s c d σ ∧
      EveryInstance E i i (localNames i M) c.room (tableValues i s c)
        P (roster i s (sunrise i M)) := by
  obtain ⟨T,b,o,W,B,A,C,D,c,d,σ,k,j₀,m,r₀,z,_⟩ := everyMatrix h v p₀ r j e P
  exact ⟨T,b,o,W,B,A,C,D,c,d,σ,k,j₀,m,z,z.everyAt r₀⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 有界码在任意语境的实证存在入口。 -/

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

def Meant (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (P : Bounded.Code k) (ρ : Fin k → Obj X) (w : Obj X) :=
  Has E (Bounded.val i j F M D P ρ) w

theorem Meant.push {v : Obj Y} (h : Meant E i j F M D₁ P ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (r : Arrow L E m) (v₀ : Here L (M.to m) v) (z : Way L (M.to m) (w ∘ m) v) :
    Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) P (change ρ m) v := by
  unfold Meant at h
  have t := ((semantics s P).valid (Arrow.refl E) e).move r (w₀.pull r) v₀ z
    (h.pull r)
  change Has L (Bounded.val i j F M D₁ P ρ ∘ m) v at t
  rw [Bounded.shiftVal] at t
  exact t

theorem Meant.item (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (p : Has E (VTree.member i j F M D₁ x (ρ d)) w)
    (h : Meant E i j F M D₁ C₀ (SetLogic.cons x ρ) w) :
    Meant E i j F M D₁ (.seek d C₀) ρ w := by
  refine ((semantics s C₀).scope e).give (e d) w₀ x₀ p ?_
  rw [Bounded.entry]
  exact h

end Recite
end Dates
end Survey
end Place

end IIR.Mahlo

end
