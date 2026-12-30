import IIR.Subdomain.Part10

set_option autoImplicit false

section
/-! 在所有投影上的读数等价可用于真实位置和登记内场，毋须原语法项相等。 -/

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

def SameReading (E : Base X) (i : Nat) (s : Booklet X) (x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {v : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π → Here L N v →
      (Has L (meaning i (s.base.to m) N π (x ∘ m)) v ↔
        Has L (meaning i (s.base.to m) N π (y ∘ m)) v)

theorem SameReading.pull (a : SameReading E i s x y) (r : Arrow L E m) :
    SameReading L i (s.to m) (x ∘ m) (y ∘ m) := fun j => a (r.comp j)

theorem SameReading.sym (a : SameReading E i s x y) : SameReading E i s y x :=
  fun j b v => (a j b v).symm

theorem SameReading.live (a : SameReading E i s x y) (k : Built E i s)
    (p : Warrant E i s z₀) (h : HereNow E i s z₀ x) :
    HereNow E i s z₀ y := by
  intro Y L m t σ v r t₀ t₁ j v₀ b
  exact (a r (((Warrant.source k p).pull r).compose j.view) v₀).mp
    (h r t₀ t₁ j v₀ b)

theorem SameReading.stable (a : SameReading E i s x y) (k : Built E i s)
    (h : Insists E i s z₀ x) : Insists E i s z₀ y := by
  intro Y L m v r v₀ j d
  refine h r v₀ j ?_
  intro Z K n u t u₀ l b
  intro U D o w f t₁ t₂ t₃ p
  exact d t u₀ l (SameReading.live (SameReading.pull a (r.comp t)) (k.pull (r.comp t)) u₀ b) t₁ t₂ t₃ p

theorem SameReading.read (a : SameReading E i s x y) (p : Counting E i s c)
    (h : Revealed E i s c x) : Revealed E i s c y := by
  intro Y L m v r v₀
  let k := p.table.known
  let q := (k.book.original.compose p.view).pull r
  exact Iff.trans ⟨SameReading.stable (SameReading.pull (SameReading.sym a) r) (k.pull r),
    SameReading.stable (SameReading.pull a r) (k.pull r)⟩ ((h r v₀).trans (a r q v₀))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内场先同时成立的两个真实守卫，可沿任意更强位置读成合取。 -/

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

theorem duelReads (x₀ : TermAt E x (localNames i M))
    (y₀ : TermAt E y (localNames i M)) (d : View E i i M N π)
    (w₀ : Here E N w) :
    Has E (meaning i M N π (duel i M x y)) w ↔
      Has E (meaning i M N π x) w ∧ Has E (meaning i M N π y) w :=
  Guard.joined (Guard.along d) x₀ y₀ (Guard.litAlong d) w₀

theorem rawDuel (k : Built E i s) (p : Warrant E i s z₀)
    (x₀ : Clause E i s x) (y₀ : Clause E i s y) :
    HereNow E i s z₀ (duel i s.base x y) ↔ HereNow E i s z₀ x ∧ HereNow E i s z₀ y := by
  constructor
  · intro g
    constructor
    · intro Y L m t σ v r t₀ t₁ j v₀ b
      have d := g r t₀ t₁ j v₀ b
      rw [duelMove] at d
      exact ((duelReads (M:=s.base.to m) (x₀.typed.pull r) (y₀.typed.pull r)
        (((Warrant.source k p).pull r).compose j.view) v₀).mp d).1
    · intro Y L m t σ v r t₀ t₁ j v₀ b
      have d := g r t₀ t₁ j v₀ b
      rw [duelMove] at d
      exact ((duelReads (M:=s.base.to m) (x₀.typed.pull r) (y₀.typed.pull r)
        (((Warrant.source k p).pull r).compose j.view) v₀).mp d).2

  · rintro ⟨h,g⟩ Y L m t σ v r t₀ t₁ j v₀ b
    rw [duelMove]
    exact (duelReads (M:=s.base.to m) (x₀.typed.pull r) (y₀.typed.pull r)
      (((Warrant.source k p).pull r).compose j.view) v₀).mpr
      ⟨h r t₀ t₁ j v₀ b,g r t₀ t₁ j v₀ b⟩

def Carries (E : Base X) (i : Nat) (s : Booklet X) (x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {z : Slip Y},
    Arrow L E m → Warrant L i (s.to m) z →
      HereNow L i (s.to m) z (x ∘ m) → HereNow L i (s.to m) z (y ∘ m)

theorem Carries.force (t : Carries E i s x y) (h : Insists E i s z₀ x) :
    Insists E i s z₀ y := by
  intro Y L m v r v₀ j d
  refine h r v₀ j ?_
  intro Z K n u e u₀ l b U D o w f t₁ t₂ t₃ p
  exact d e u₀ l (t (r.comp e) u₀ b) t₁ t₂ t₃ p

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 两次相对真值相遇，只沿真实后继逐次迁移。 -/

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

theorem stableDuel (k : Built E i s) (p : Warrant E i s z₀)
    (x₀ : Clause E i s x) (y₀ : Clause E i s y) :
    Insists E i s z₀ (duel i s.base x y) ↔ Insists E i s z₀ x ∧ Insists E i s z₀ y := by
  constructor
  · intro h
    refine ⟨Carries.force ?_ h,Carries.force ?_ h⟩
    · intro Y L m v r v₀ b
      rw [duelMove] at b
      exact ((rawDuel (k.pull r) v₀ (x₀.pull r) (y₀.pull r)).mp b).1
    · intro Y L m v r v₀ b
      rw [duelMove] at b
      exact ((rawDuel (k.pull r) v₀ (x₀.pull r) (y₀.pull r)).mp b).2
  · rintro ⟨h,g⟩ Y L m v r v₀ j d
    refine h r v₀ j ?_
    intro Z K n u t u₀ l a
    let b := Proceed.chain (p.pull (r.comp t)) (v₀.pull t) u₀ (j.pull t) l
    intro U₁ D₁ o₁ w₁ f₁ p₁ p₂ p₃ p₄
    refine g (r.comp t) u₀ b ?_ p₁ p₂ p₃ p₄
    intro U D o w e w₀ v' a'
    let s₀ := (t.comp e)
    let r₀ := r.comp s₀
    have q : HereNow D i (s.to (m ∘ (n ∘ o))) w (x ∘ (m ∘ (n ∘ o))) := Proceed.live (k.pull r₀) v' (x₀.typed.pull r₀) (HereNow.pull a e)
    have z₁ : HereNow D i (s.to (m ∘ (n ∘ o))) w (duel i (s.base.to (m ∘ (n ∘ o))) (x ∘ (m ∘ (n ∘ o))) (y ∘ (m ∘ (n ∘ o)))) := (rawDuel (k.pull r₀) w₀ (x₀.pull r₀) (y₀.pull r₀)).mpr ⟨q,a'⟩

    intro U₂ D₂ o₂ w₂ f₂ r₁ r₂ r₃ r₄
    refine d s₀ w₀ (Proceed.chain (v₀.pull s₀) (u₀.pull e) w₀ (l.pull e) v') ?_ r₁ r₂ r₃ r₄
    change HereNow D i (s.to (m ∘ (n ∘ o))) w (duel i s.base x y ∘ (m ∘ (n ∘ o)))
    rw [duelMove]
    exact z₁

theorem Revealed.dual (p : Counting E i s c)
    (x₀ : Clause E i s x) (y₀ : Clause E i s y)
    (h : Revealed E i s c x) (d : Revealed E i s c y) :
    Revealed E i s c (duel i s.base x y) := by
  intro Y L m w r w₀
  rw [duelMove]
  let v := (p.table.known.book.original.compose p.view).pull r
  exact (stableDuel (p.table.known.pull r) ((p.pull r).actual w₀)
    (x₀.pull r) (y₀.pull r)).trans ((and_congr (h r w₀) (d r w₀)).trans
      (duelReads (M:=s.base.to m) (x₀.typed.pull r) (y₀.typed.pull r) v w₀).symm)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 某个守卫被拒绝，当且仅当读回后的原语义被拒绝。 -/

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

theorem Revealed.refused (p : Counting E i s c) (x₀ : Clause E i s x)
    (h : Revealed E i s c x) (w₀ : Here E c.room w) :
    Declines E i s (c.entry w) x ↔
      Has E (no c.room (meaning i s.base c.room (raw c.home s.route) x)) w := by
  let k := p.table.known
  let b := k.book.original.compose p.view
  let d := (Guard.fixed (Guard.along b) x₀.typed).typed
  constructor
  · intro u
    refine p.site.dismiss d w₀ ?_
    intro Y L m y j y₀ z a
    rw [meaningMove] at a
    let q := p.pull j
    let t := q.actual y₀
    exact (q.finished y₀).mpr (((h j y₀).mpr a) (.refl _) t (.stay t)
      (Proceed.without (q.actual (w₀.pull j)) t ((q.direction (w₀.pull j) y₀).mp z)
        (Declines.pull u j)))
  · intro g Y L m z r z₀ t a
    let q := p.pull r
    let l := w₀.pull r
    obtain ⟨v,v₀,o,_,e,e₁⟩ := q.dial l z₀ t
    let k' := k.pull r
    let j := x₀.typed.pull r
    have d' := (h r v₀).mp (HereNow.entails k' j (Proceed.live k' e j a))
    change Has L (meaning i (s.base.to m) (c.room.to m)
      ((raw c.home s.route) ∘ m) (x ∘ m)) v at d'
    rw [← meaningMove] at d'
    intro Z K n w' f n₀ d₀ h₀ t₀
    exact Proceed.pay k' (q.actual v₀) z₀ e₁ ((q.finished v₀).mp
      (q.site.refute (d.pull r) l (g.pull r) v₀ o d')) n₀ d₀ h₀ t₀

theorem Revealed.negative (p : Counting E i s c) (x₀ : Clause E i s x)
    (h : Revealed E i s c x) : Revealed E i s c (reverseOf i s x) := by
  intro Y L m w r w₀
  let q := p.pull r
  exact (Clause.negative (p.table.known.pull r) (q.actual w₀) (x₀.pull r)).trans
    ((Revealed.refused q (x₀.pull r) (Revealed.pull h r) w₀).trans
      ((x₀.pull r).negated ((p.table.known.book.original.compose p.view).pull r) w₀).symm)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从内场的真实逐行真值合成完整小全称，允许任意开放再代换。 -/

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

theorem Sentences.revealed (p : Counting E i s c) (a : Alternatives E i s u)
    (h : Sentences E i s I f)
    (all : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
      TermAt L t (I ∘ m) → Revealed L i (s.to m) (c.to m) (act (f ∘ m) t)) :
    Revealed E i s c (universalAtHome i s I f) := by
  intro Y L m w r w₀
  let v := (p.table.known.book.original.compose p.view).pull r
  let d := (p.pull r).actual w₀
  rw [universalHereMove]
  refine ((h.pull r).exchange (p.table.known.pull r) (a.pull r) d).trans
    (Iff.trans ?_ ((h.pull r).read v w₀).symm)
  constructor
  · intro l Z K n t j t₀
    exact (all (r.comp j) t₀ (.refl _) (w₀.pull j)).mp (l j t₀)
  · intro l Z K n t j t₀
    exact (all (r.comp j) t₀ (.refl _) (w₀.pull j)).mpr (l j t₀)

theorem bySame (x₀ : TermAt E x (localNames i s.base))
    (y₀ : TermAt E y (localNames i s.base)) (e : EqAt E x y (localNames i s.base)) :
    SameReading E i s x y := by
  intro Y L m N π w r h w₀
  let a := (Guard.read h).guardEq (x₀.pull r) (y₀.pull r) (e.pull r) w₀
  exact ⟨fun p => p.byEq a,fun p => p.byEq a.rev⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把节点的子问收成对象层的一组禁止同时成立的式子。 -/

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

def rays (i : Nat) (s : Booklet X) (x : Obj X) :=
  abs (reverseOf i (s.to Prod.fst) (flare i (s.base.to Prod.fst) (next x) Prod.snd))

def spectrum (i : Nat) (s : Booklet X) (x : Obj X) :=
  universalAtHome i s (horns i s.base x) (rays i s x)

theorem raysMove (i : Nat) (s : Booklet X) (x : Obj X) (m : Y → X) :
    rays i s x ∘ m = rays i (s.to m) (x ∘ m) := by
  exact congrArg (fun v => abs (reverseOf i ((s.to m).to Prod.fst) v))
    (flareMove i (s.base.to Prod.fst) (next x) Prod.snd (changed m))

theorem Clause.pairCode (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (Dates.horns i s.base x)) :
    Clause E i s (flare i s.base x t) := by
  let b := k.book.original.source
  exact ⟨Guard.conjoinAt (localWords b) (h.spark k t₀).typed (h.twigs k t₀).typed
    (alwaysOn b).typed,(v (.refl E) h.typed h.code t₀).2⟩

theorem Clause.beta (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (Dates.horns i s.base x)) :
    EqAt E (act (rays i s x) t) (reverseOf i s (flare i s.base x t)) (localNames i s.base) := by
  let b := (h.horns k).1
  let l := k.pull b.drop
  let a := (h.pull b.drop).pairCode l (Lamps.pull v b.drop) b.var
  have e : fill (reverseOf i (s.to Prod.fst)
      (flare i (s.base.to Prod.fst) (next x) Prod.snd)) t =
      reverseOf i s (flare i s.base x t) :=
    congrArg (reverseOf i s)
      (flareMove i (s.base.to Prod.fst) (next x) Prod.snd (fun r => (r,t r)))
  rw [← e]
  exact Script.beta b (k.book.names.toBranches.form.wk b.drop) (a.opposite l).typed t₀

theorem Clause.light (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) :
    Sentences E i s (Dates.horns i s.base x) (rays i s x) := by
  let b := (h.horns k).1
  let l := k.pull b.drop
  let a := (h.pull b.drop).pairCode l (Lamps.pull v b.drop) b.var
  let d := k.book.names.toBranches.form
  let z := funLam b d (a.opposite l).typed
  refine ⟨b,(h.horns k).2,z,?_⟩
  intro Y L m y r y₀
  have w : Lamps L i (s.base.to m) (s.width ∘ m) (s.text ∘ m) := Lamps.pull v r
  let g := k.pull r
  let p := h.pull r
  have t : TermAt L (rays i s x ∘ m) _ := z.pull r
  rw [raysMove] at t ⊢
  exact ⟨use (b.wk r) (d.wk r) t y₀,
    transfer (((p.pairCode g w y₀).opposite g).code) (p.beta g w y₀).rev⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐项展开真实拒绝条件，保留换基下的全部新分枝和后继。 -/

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

def NoFlares (E : Base X) (i : Nat) (M N : Room X) (π : Row X)
    (x w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y},
    Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      TermAt L t (horns i M x ∘ m) →
      Has L (meaning i (M.to m) (N.to m) (π ∘ m)
        (flare i (M.to m) (x ∘ m) t)) v → Halt L (N.to m) v

theorem Clause.eachLight (h : Clause E i s x) (k : Built E i s)
    (t₀ : TermAt E t (Dates.horns i s.base x))
    (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (flare i s.base x t)) w ↔
    Has E (right (forwards N π (words s.base)) (horn i s.base x t)) w ∧
      Has E (meaning i s.base N π (twig i s.base x t)) w := by
  let z := h.spark k t₀
  let b := (localWords k.book.original.source).syntaxTy
  have u : TermAt E (horn i s.base x t) (family i s.base.pt) :=
    use (h.horns k).1 b (gates b h.typed) t₀
  exact (duelReads z.typed (h.twigs k t₀).typed v w₀).trans
    (and_congr (Guard.atom (Guard.along v) (Guard.litAlong v) u w₀) Iff.rfl)

theorem Clause.sides (h : Clause E i s x) (k : Built E i s)
    (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π x) w ↔ NoFlares E i s.base N π x w := by
  refine (Guard.casesOf (Guard.along v) h.typed w₀).trans ?_
  constructor
  · intro a Y L m t u r t₀ e u₀ d
    obtain ⟨b,l⟩ := ((h.pull r).eachLight (k.pull r) u₀ (v.pull r) t₀).mp d
    refine a r t₀ e u₀ b ?_
    rw [Guard.hiMove,Guard.valueMove]
    exact l
  · intro a Y L m t u r t₀ e u₀ b l
    rw [Guard.hiMove,Guard.valueMove] at l
    exact a r t₀ e u₀ (((h.pull r).eachLight (k.pull r) u₀ (v.pull r) t₀).mpr ⟨b,l⟩)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 按实际分枝重编的否定式族，其逐项真值就是原节点读数。 -/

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

theorem Clause.rayRead (h : Clause E i s x) (k : Built E i s)
    (b : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (Dates.horns i s.base x))
    (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (act (rays i s x) t)) w ↔
      Has E (Place.no N (meaning i s.base N π (flare i s.base x t))) w := by
  let a := h.pairCode k b t₀
  let u := (h.light k b).each (.refl E) t₀
  let d := (Guard.read v).guardEq u.typed (a.opposite k).typed (h.beta k b t₀) w₀
  exact Iff.trans ⟨fun e => e.byEq d,fun e => e.byEq d.rev⟩ (a.negated v w₀)

theorem Clause.fold (h : Clause E i s x) (k : Built E i s)
    (b : Lamps E i s.base s.width s.text)
    (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (spectrum i s x)) w ↔ Has E (meaning i s.base N π x) w := by
  refine ((h.light k b).read v w₀).trans (Iff.trans ?_ (h.sides k v w₀).symm)
  constructor
  · intro a Y L m w' t r w'₀ e t₀ d
    have u := a r t₀
    rw [raysMove] at u
    let p := h.pull r
    let z := k.pull r

    let g := p.pairCode z (Lamps.pull b r) t₀
    let l := v.pull r
    exact l.target.refute (Guard.fixed (Guard.along l) g.typed).typed (w₀.pull r)
      ((p.rayRead z (Lamps.pull b r) t₀ l (w₀.pull r)).mp u) w'₀ e d
  · intro a Y L m t r t₀
    rw [raysMove]
    let p := h.pull r
    let z := k.pull r
    let l := v.pull r
    let g := p.pairCode z (Lamps.pull b r) t₀
    refine (p.rayRead z (Lamps.pull b r) t₀ l (w₀.pull r)).mpr
      (l.target.dismiss (Guard.fixed (Guard.along l) g.typed).typed (w₀.pull r) ?_)
    intro Z K n w' j w'₀ e d
    unfold Guard.formula at d
    change Has K (meaning i (s.base.to m) (N.to m) (π ∘ m)
      (flare i (s.base.to m) (x ∘ m) t) ∘ n) w' at d
    rw [meaningMove,flareMove] at d
    exact a (r.comp j) w'₀ e (t₀.pull j) d

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内场归纳步。只用真实登记节点在每个开放子项上的读回。 -/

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

def Children (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (horns i s.base x ∘ m) →
      Revealed L i (s.to m) (c.to m) (twig i (s.base.to m) (x ∘ m) t)

theorem Clause.ray (h : Clause E i s x) (p : Counting E i s c)
    (b : Lamps E i s.base s.width s.text)
    (t₀ : TermAt E t (Dates.horns i s.base x))
    (r : Revealed E i s c (twig i s.base x t)) :
    Revealed E i s c (act (rays i s x) t) := by
  let k := p.table.known
  let d := h.pairCode k b t₀
  let z := (h.light k b).each (.refl E) t₀
  have e : SameReading E i s (reverseOf i s (flare i s.base x t)) (act (rays i s x) t) :=
    bySame (d.opposite k).typed z.typed (h.beta k b t₀).rev
  have l : Revealed E i s c (flare i s.base x t) :=
    Revealed.dual p (h.lamp k b t₀) (h.twigs k t₀) (h.leafReads p t₀) r
  exact fun {_ _ _ _} j w₀ => SameReading.read e p (Revealed.negative p d l) j w₀

theorem spectrumMove (i : Nat) (s : Booklet X) (x : Obj X) (m : Y → X) :
    spectrum i s x ∘ m = spectrum i (s.to m) (x ∘ m) := by
  unfold spectrum
  rw [universalHereMove,raysMove]
  rfl

theorem Clause.reveal (h : Clause E i s x) (p : Counting E i s c)
    (b : Lamps E i s.base s.width s.text) (a : Alternatives E i s u)
    (r : Children E i s c x) :
    Revealed E i s c x := by
  let k := p.table.known
  have e : SameReading E i s (spectrum i s x) x := by
    intro Y L m N π w j v w₀
    rw [spectrumMove]
    exact (h.pull j).fold (k.pull j) (Lamps.pull b j) v w₀
  intro Z K n w j₀ w₀
  refine SameReading.read e p ?_ j₀ w₀
  intro Z' K' n' w' j₁ w₁
  refine Sentences.revealed p a (h.light k b) ?_ j₁ w₁
  intro Y L m t j t₀
  rw [raysMove]
  exact fun d₀ d₁ => (h.pull j).ray (p.pull j) (Lamps.pull b j) t₀ (r j t₀) d₀ d₁

end Dates
end Survey
end Place

end IIR.Mahlo

end
