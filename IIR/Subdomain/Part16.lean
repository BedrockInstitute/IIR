import IIR.Subdomain.Part15

set_option autoImplicit false

section
/-! 整理为对原位置所有后到登记参数同时有效的断言。 -/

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

def ColInside (E : Base X) (i : Nat) (s : Booklet X) (N : Room X)
    (D : Grid X) (o : Obj X) (P : Bounded.Code (k+2)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ : Fin k → Obj Y}, Arrow L E m →
    Bounded.Env L i (localNames i (s.base.to m)) ρ →
    AtCode L (citizen i (s.to m)) (s.width ∘ m) (s.names ∘ m) ρ →
    LocalCollection L i i (localNames i (s.base.to m)) (N.to m) (D ∘ m)
      (Bounded.binary i i (localNames i (s.base.to m)) (N.to m) (D ∘ m) P ρ)
      (roster i (s.to m) (o ∘ m))

theorem LitRoom.used (a : LitRoom E i s c D₁ o₀)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    ColInside E i s c.room D₁ o₀ b₁ := by
  intro Y L m ρ r p d
  exact (a.pull r).matrixCol p d (CanAsk.pull b r)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一张实际表中加入选定收集矩阵及常真守卫。 -/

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

theorem makeAtlasCol (s : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (j : Inputs E i M f g u y) (P : Bounded.Code (k+2)) :
    ∃ T b o W B A C D, Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t ∧
      Lamps E i M W C ∧ Hull.Has E (localNames i M) W C (sunrise i M) ∧ CanAsk E i M W A C P :=
  makeAtlasWith s v p₀ r j _ (Supply.add (green v.source) (prepare v.source P))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 由同一张表给出保守内场与可用常真守卫。 -/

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

theorem Built.chamber (j : Built E i s) (h : Hull.Has E (localNames i s.base)
    s.width s.text (sunrise i s.base))
    (t : ∃ u, Alternatives E i s u) (l : Lamps E i s.base s.width s.text) :
    ∃ c d σ, LitRoom E i s c (tableValues i s c) (sunrise i s.base) ∧
      Ground E i (Field.mk c.room d) ∧
      Enlarges E i s.origin ⟨c.room,d⟩ c.home σ ∧
      EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := by
  have w : Clause E i s (sunrise i s.base) := ⟨emptyAt (famTy j.book.original.source.points),h⟩
  suffices hz : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {v : Obj Y},
      Arrow L E m → View L i i (s.base.to m) N π → Here L N v →
      Has L (meaning i (s.base.to m) N π (reverseOf i s (sunrise i s.base) ∘ m)) v →
      Halt L N v by
    obtain ⟨c,d,σ,a,r⟩ := j.extension (w.opposite j) hz
    have u : Foyer E i s c := ⟨a,t,l⟩
    exact ⟨_,_,_,u.illuminate h,r⟩
  intro Y L m N π v r b u h'
  unfold reverseOf at h'
  rw [Guard.negateMove] at h'
  have x₀ := ((w.pull r).negated b u).mp h'
  refine b.target.against (Guard.fixed (Guard.along b) (w.typed.pull r)).typed u x₀ ?_
  rw [sunriseMove]
  exact Guard.trueAt (Guard.along b) u

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一实际内场上解释每个参数实例和全部未来输入。 -/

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

def SoundChoice (E : Base X) (i : Nat) (M : Room X) (u : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {x y : Obj Y},
    Arrow L E m → View L i i (M.to m) N π →
    TermAt L x (localNames i (M.to m)) →
    TermAt L y (localNames i (M.to m)) →
    Represents L i (family i (M.to m).pt) N (forwards N π (words (M.to m)))
      (act (act (u ∘ m) x) y)
      (choiceRow i N (meaning i (M.to m) N π x) (meaning i (M.to m) N π y))

structure Assembled (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (d : Cases X) (σ : Row X) : Prop where
  lamp : LitRoom E i s c (tableValues i s c) (sunrise i s.base)
  ground : Ground E i (Field.mk c.room d)
  enlarged : Enlarges E i s.origin ⟨c.room,d⟩ c.home σ
  exactBack : EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow

variable {d₀ : Cases X}

theorem Assembled.answers (h : Assembled E i s c d₀ σ)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    ColInside E i s c.room (tableValues i s c) (sunrise i s.base) b₁ :=
  h.lamp.used b

theorem Built.mounted (b : Built E i s) (h : Loaded E i s.base s.width s.names s.text f g u y)
    (t : SoundChoice E i s.base u) (l : Lamps E i s.base s.width s.text)
    (v : Hull.Has E (localNames i s.base) s.width s.text (sunrise i s.base)) :
    ∃ c d σ, Assembled E i s c d σ := by
  have q : Alternatives E i s u := ⟨h.join,@t⟩
  obtain ⟨c,d,σ,d₁,a₁,a₂,a₃⟩ := b.chamber v ⟨_,q⟩ l
  exact ⟨c,d,σ,d₁,a₁,a₂,a₃⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end
