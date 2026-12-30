import IIR.Subdomain.Part06

set_option autoImplicit false

section
/-! 内部记录场的稳定真值与原母场守卫否定交换。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

theorem HereNow.conflict (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x)
    (h : HereNow E i s z₀ x) (l : HereNow E i s z₀ (reverseOf i s x)) :
    Ends E i s z₀ := by
  obtain ⟨w,w₀,_⟩ := p.booked
  refine Warrant.hit k p w₀ ?_
  intro Y L m y σ v r y₀ y₁ d v₀ b
  let g := ((Warrant.source k p).pull r).compose d.view
  let e := g.target.against (Guard.fixed (Guard.along g) (x₀.typed.pull r)).typed v₀
    (((x₀.pull r).negated g v₀).mp (l r y₀ y₁ d v₀ b)) (h r y₀ y₁ d v₀ b)
  exact (Guard.fixed (Guard.along g) ((k.book.names.toBranches.code p.note w₀).pull r)).crash
    d.dst.site v₀ e

theorem Clause.negative (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x) :
    Insists E i s z₀ (reverseOf i s x) ↔ Declines E i s z₀ x := by
  constructor
  · intro h Y L m v r v₀ b c
    refine h r v₀ b ?_
    intro T D o z l z' g w
    exact HereNow.conflict (k.pull (r.comp l)) z' (x₀.pull (r.comp l))
      (Proceed.live (k.pull (r.comp l)) g (x₀.typed.pull (r.comp l)) (HereNow.pull c l)) w
  · intro h Y L m v r v₀ b n
    have a : Declines L i (s.to m) v (x ∘ m) := Proceed.without (p.pull r) v₀ b (Declines.pull h r)
    intro R U e u f β u₀ u₁ l
    refine forceBy (k.pull r) v₀ ((x₀.opposite k).pull r) ?_ n β u₀ u₁ l
    intro Z K o t σ j u d
    exact Declines.gain (s := (s.to m).to o) (z₀ := v.to o) (x := (x ∘ m) ∘ o) (y := t) (σ := σ)
      (Declines.pull a j) ((k.pull r).pull j) (v₀.pull j)
      ((x₀.pull r).pull j) u d

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 组合两条同域拒绝，分别在语法上取真实小地址、在解释上取相对析取。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

def choiceRow (i : Nat) (M : Room X) (P Q : Row X) :=
  Place.no M (both i (Place.no M P) (Place.no M Q))

structure Alternatives (E : Base X) (i : Nat) (s : Booklet X) (u : Obj X) : Prop where
  stored : ScopedPair E i s.base s.width s.text s.text s.text
    (localNames i s.base) (localNames i s.base) u
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {x y : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π →
    TermAt L x (localNames i (s.base.to m)) →
    TermAt L y (localNames i (s.base.to m)) →
    Represents L i (family i (s.base.to m).pt) N (forwards N π (words (s.base.to m)))
      (act (act (u ∘ m) x) y)
      (choiceRow i N (meaning i (s.base.to m) N π x) (meaning i (s.base.to m) N π y))

theorem Alternatives.pull (h : Alternatives E i s u) (r : Arrow L E m) :
    Alternatives L i (s.to m) (u ∘ m) := ⟨ScopedPair.pull h.stored r,fun j => h.reads (r.comp j)⟩

def ticketOn (s : Booklet X) (f t : Obj X) := act s.text (act f t)

def reflectsAt (i : Nat) (s : Booklet X) (N : Room X) (π : Row X) (f t : Obj X) :=
  meaning i s.base N π (ticketOn s f t)

structure Together (E : Base X) (i : Nat) (s : Booklet X) (f g v : Obj X) : Prop where
  prior : TermAt E f (line s.width s.width)
  extra : TermAt E g (line s.width s.width)
  result : TermAt E v (line s.width s.width)
  decode : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {t : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π → TermAt L t (s.width ∘ m) →
    Represents L i (family i (s.base.to m).pt) N (forwards N π (words (s.base.to m)))
      (ticketOn (s.to m) (v ∘ m) t)
      (choiceRow i N (reflectsAt i (s.to m) N π (f ∘ m) t)
        (reflectsAt i (s.to m) N π (g ∘ m) t))

theorem Alternatives.collect (j : Alternatives E i s u) (k : Built E i s)
    (a : TermAt E f (line s.width s.width)) (d : TermAt E g (line s.width s.width)) :
    ∃ v, Together E i s f g v := by
  obtain ⟨v,v₀,e⟩ := k.book.names.toBranches.pairAt j.stored a d
  refine ⟨_,a,d,v₀,?_⟩
  intro Y L m N π t r l t₀
  let b := (k.pull r).book.names.toBranches
  exact (j.reads r l (b.code (a.pull r) t₀) (b.code (d.pull r) t₀)).recode
    (Guard.along l) (b.code (v₀.pull r) t₀) (e r t₀)

theorem Together.pull (h : Together E i s f g v) (r : Arrow L E m) :
    Together L i (s.to m) (f ∘ m) (g ∘ m) (v ∘ m) :=
  ⟨h.prior.pull r,h.extra.pull r,h.result.pull r,fun j => h.decode (r.comp j)⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 相对析取以拒绝双否形式引入、拒绝。 -/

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

namespace Together
variable (h : Together E i s f g v) (k : Built E i s) (u₀ : View E i i s.base N π)
  (t₀ : TermAt E t s.width) (w₀ : Here E N w)
include h k u₀ t₀ w₀

theorem choose (d : Has E (reflectsAt i s N π f t) w ∨ Has E (reflectsAt i s N π g t) w) :
    Has E (reflectsAt i s N π v t) w := by
  let a := u₀.target
  let b := k.book.names.toBranches
  let r := Guard.fixed (Guard.along u₀) (b.code h.prior t₀)
  let l := Guard.fixed (Guard.along u₀) (b.code h.extra t₀)
  let y := r.flip a
  let z := l.flip a
  refine ((h.decode (.refl E) u₀ t₀).atPoint w₀).mpr
    (a.dismiss (a.meetAt y z).typed w₀ ?_)
  intro Y L m x j x₀ w₁ c
  obtain ⟨p,q⟩ := (paired (y.pull j) (z.pull j) x₀).mp c
  cases d with
  | inl l' => exact (a.pull j).against (r.typed.pull j) x₀ p (r.move j (w₀.pull j) x₀ w₁ (l'.pull j))
  | inr r' => exact (a.pull j).against (l.typed.pull j) x₀ q (l.move j (w₀.pull j) x₀ w₁ (r'.pull j))

theorem refuse (d : Has E (Place.no N (reflectsAt i s N π f t)) w)
    (e : Has E (Place.no N (reflectsAt i s N π g t)) w) :
    Has E (Place.no N (reflectsAt i s N π v t)) w := by
  let a := u₀.target
  let b := k.book.names.toBranches
  let y := (Guard.fixed (Guard.along u₀) (b.code h.prior t₀)).flip a
  let z := (Guard.fixed (Guard.along u₀) (b.code h.extra t₀)).flip a
  let c := a.meetAt y z
  let l := h.decode (.refl E) u₀ t₀
  refine a.dismiss (Guard.fixed (Guard.along u₀) (b.code h.result t₀)).typed w₀ ?_
  intro Y L m x j x₀ w₁ u
  exact (a.pull j).against (c.typed.pull j) x₀ ((l.reads j x₀).mp u)
    (c.move j (w₀.pull j) x₀ w₁ (((paired y z w₀).mpr ⟨d,e⟩).pull j))

end Together
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 将未决的一项追加到每个可能的名下，保持同一日期、同一锚及同一触发条件。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

def noteAt (z : Slip X) (f : Obj X) : Slip X := { z with note := f }

theorem Warrant.amend (p : Warrant E i s z₀) (a : TermAt E f (line s.width s.width)) :
    Warrant E i s (noteAt z₀ f) :=
  ⟨p.age,p.booked,p.via,p.anchor,p.test,a,p.persist,p.valid⟩

theorem Proceed.amend (p : Warrant E i s z₀)
    (h : Expands E i s.base s.origin s.route s.ground s.width s.text s.date f g) :
    Proceed E i s (noteAt z₀ f) (noteAt z₀ g) :=
  ⟨(Proceed.stay p).rising,h,(Proceed.stay p).see⟩

theorem Together.expanded (h : Together E i s f g v) (k : Built E i s) :
    Expands E i s.base s.origin s.route s.ground s.width s.text s.date f v := by
  intro Y L m z e r _ u Z K n t j t₀ U B l w a w₀ b
  let l₀ := (k.book.original.pull r).compose u.obeys.view
  let o := r.comp (j.comp a)
  rw [meaningMove] at b ⊢
  exact (h.pull o).choose (k.pull o) (l₀.pull (j.comp a)) (t₀.pull a) w₀ (.inl b)

theorem Together.grow (h : Together E i s z₀.note g v) (k : Built E i s)
    (p : Warrant E i s z₀) : Proceed E i s z₀ (noteAt z₀ v) :=
  Proceed.amend p (h.expanded k)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 后来的实候选只需在其真实位置触发。先按改写前的询问付款，再把该张收据转入当前表。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

theorem Together.anyLater (h : Together E i s z₀.note g v) (k : Built E i s)
    (p : Warrant E i s z₁) (l : Proceed E i s (noteAt z₀ v) z₁)
    (t₀ : TermAt E t s.width) (a : HereNow E i s z₁ (ticketOn s g t)) :
    Ends E i s z₁ := by
  let p₀ := p.amend h.result
  intro A L₀ r₀ y₀ g₀ m₀ y₁ y₂ j
  refine Proceed.pay k p₀ p (Proceed.amend p l.expands) ?_ m₀ y₁ y₂ j
  refine Warrant.hit k p₀ t₀ ?_
  intro Y L m y σ w r y₀ y₁ d w₀ b
  let c := ((Warrant.source k p).pull r).compose d.view
  exact (h.pull r).choose (k.pull r) c (t₀.pull r) w₀ (.inr (a r y₀ y₁ d w₀ b))

def Waiting (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (g : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (s.width ∘ m) → Declines L i (s.to m) (z.to m) (ticketOn (s.to m) (g ∘ m) t)

def Gives (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (g : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y}, Arrow L E m →
    Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    Waiting L i (s.to m) v (g ∘ m) → Ends L i (s.to m) v

theorem Together.respond (h : Together E i s z₀.note g v)
    (k : Built E i s) (p : Warrant E i s z₀) (a : Gives E i s z₀ g) :
    Ends E i s (noteAt z₀ v) := by
  refine a (.refl E) (p.amend h.result) (h.grow k p) ?_
  intro Y L m t r t₀ Z K n z j z' c b
  exact Together.anyLater (z₀:=z₀.to (m ∘ n))
    (h.pull (r.comp j)) (k.pull (r.comp j)) z' c (t₀.pull j) b

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把一行待付条件沿任意投影转移，新的现场未必带有到旧位置的字面函数解码。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

theorem ReadyAt.relocate (h : ReadyAt E i s a π H f) (k : Built E i s)
    (u : View E i i s.base a.room π) (e : Projection E i a d σ) :
    ReadyAt E i s d (raw σ π) (raw σ H) f := by
  refine ⟨h.term,?_,?_,?_⟩
  · intro Y L m x r x₀
    exact h.fits r (e.view.maps r x₀)
  · intro Y L m x y r x₀ y₀ v b
    exact h.moves r (e.view.maps r x₀) (e.view.maps r y₀) (e.view.future r x₀ y₀ v) b
  intro Y L m t g r t₀ t₁ p
  let a₁ := (e.pull r).compose p.obeys
  let l := a₁.asLink
  obtain ⟨y,c,b,q,y₀,y₁,v,z,g₁⟩ := h.paid r t₀ t₁ l
  let d' := v.link.obeys
  let h₁ := l.obeys.compose d'
  let h₂ := a₁.compose d'
  have eq : EqualMap L (a.room.to m) (component s.ground m y).room
      (raw (eval c) (eval (graph (raw (eval g) (σ ∘ m))))) (raw (eval c) (raw (eval g) (σ ∘ m))) := by
    intro Z K n w j w₀
    exact expandGraph a₁.src.site a₁.dst.site a₁.view.maps j (d'.view.maps j w₀)
  refine ⟨_,_,_,_,y₀,y₁,v,z,?_⟩
  have d₁ : Refund L i (a.to m) (deck i s.width ∘ m)
      (after (claim i s.base π H s.width s.text f) m) := fun j =>
    h.refund k u (r.comp j)
  intro Z K n x f' j x₀ x₁
  exact Refund.change (R:=after (claim i s.base π H s.width s.text f) m) d₁ (k.baseOK.menuType.data.wk r)
    h₁ h₂ eq z.typed g₁ j x₀ x₁

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 以前缀上实际可答的行作同步询问。无须先给出所有项的一致名单。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

def Questions (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I : Obj X) (F : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m → TermAt L t (I ∘ m) →
    TermAt L (atW (F ∘ m) t) (line (s.width ∘ m) (s.width ∘ m)) ∧
    Gives L i (s.to m) (z.to m) (atW (F ∘ m) t)

def EnlargedNote (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I : Obj X) (F P : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m → TermAt L t (I ∘ m) →
    Together L i (s.to m) (z.note ∘ m) (atW (F ∘ m) t) (atW (P ∘ m) t)

def constant (P : Row X) : Grid X := fun q _ => P q

theorem Alternatives.enlarge (b : Alternatives E i s u) (k : Built E i s)
    (p : Warrant E i s z₀) (t : Form E I i) (l : Questions E i s z₀ I H) :
    ∃ ρ, EnlargedNote E i s z₀ I H ρ ∧
      ReceiptRow E i s (s.atHome z₀) (s.view z₀) I (constant (s.given z₀)) ρ := by
  obtain ⟨v,c⟩ := (b.pull t.drop).collect (k.pull t.drop) (p.note.pull t.drop)
    (l t.drop t.var).1
  have j : EnlargedNote E i s z₀ I H (fun a h => v (a,h)) := by
    intro Y L m x r x₀
    exact c.pull (Mahlo.along r t x₀)
  refine ⟨_,j,?_⟩
  intro Y L m x r x₀
  let z := j r x₀
  exact ⟨z.result,(Warrant.fits k p).pull r,p.persist.pull r,
    z.respond (k.pull r) (p.pull r) (l r x₀).2⟩

theorem ReceiptRow.transfer (p : ReceiptRow E i s a π I (constant H) τ)
    (k : Built E i s) (v : View E i i s.base a.room π) (l : Projection E i a d σ) :
    ReceiptRow E i s d (raw σ π) I (constant (raw σ H)) τ := by
  intro Y L m j r j₀
  exact ReadyAt.relocate (a:=a.to m) (d:=d.to m) (π:=π ∘ m) (H:=H ∘ m) (σ:=σ ∘ m)
    (p r j₀) (k.pull r) (v.pull r) (l.pull r)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 所有实际到达的投影上可同时开具同一张登记收据，任意再到达的请求可在该张收据取用。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

structure Settled (E : Base X) (i : Nat) (s : Booklet X) (a : Field X)
    (π H : Row X) (I : Obj X) (ρ : Row X) (q : Obj X) : Prop where
  row : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
      PaidAbove L i (s.to m) (a.to m) (π ∘ m) (H ∘ m) (atW (ρ ∘ m) j) (q ∘ m)

theorem ReadyAt.settle (k : Built E i s) (l : View E i i s.base a.room π)
    (p : ReadyAt E i s a π H f) (h : Projection E i a d σ)
    (v : Ready E i (deck i s.width) q)
    (c : bought i d (claim i s.base π H s.width s.text f) σ q E id) :
    PaidAbove E i s d (raw σ π) (raw σ H) f q := by
  intro Y L m w o r w₀ j Z K n x b x₀ a₀ b₀
  exact Duplex.allAt (p.refund k l) k.baseOK.menuType.data h v c r w₀ j b x₀ a₀ b₀

theorem ReceiptRow.settle (p : ReceiptRow E i s a π I (constant H) τ)
    (k : Built E i s) (l : View E i i s.base a.room π) 
    (p₀ : Landing E i s y) (r : Projection E i a (component s.ground id y) σ)
    (t : Form E I i) (z : Internal E i s.width s.kinds I) :
    ∃ v θ γ q, Rise E i s (component s.ground id y) v θ γ q ∧
      Settled E i s (component s.ground id v) (raw θ (raw σ π)) (raw θ (raw σ H)) I τ q := by
  let u := l.compose r.view
  have d₁ : ReceiptRow E i s (component s.ground id y) (raw σ π) I (constant (raw σ H)) τ :=
    ReceiptRow.transfer p k l r
  obtain ⟨w,f,g,q,c⟩ := buildBatch k p₀.age p₀.booked u t z d₁
  refine ⟨_,_,_,_,⟨⟨c.typed,c.kept⟩,c.larger.back,c.choices⟩,⟨?_⟩⟩
  intro Y L m j a j₀
  exact ReadyAt.settle (a:=(component s.ground id y).to m) (d:=(component s.ground id w).to m)
    (π:=raw σ π ∘ m) (σ:=eval f ∘ m) (H:=raw σ H ∘ m) (k.pull a) (u.pull a) (d₁ a j₀)
    (c.larger.link.obeys.pull a) (c.choices.typed.pull a) (c.holds a j₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 一张名单拒绝两种回答时也拒绝两者的合并，读回每个真实地址。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

def exclude (i : Nat) (s : Booklet X) (N : Room X) (π : Row X) (f q : Obj X) :=
  reject i s.base N π (deck i s.width) (issue i s.width s.text f) q

def cardAt (i : Nat) (s : Booklet X) (q t : Obj X) :=
  Place.Registry.forget i (i+1) s.width (item i (deck i s.width) q t)

theorem excludeMove (i : Nat) (s : Booklet X) (N : Room X) (π : Row X) (f q : Obj X)
    (m : Y → X) : exclude i s N π f q ∘ m =
      exclude i (s.to m) (N.to m) (π ∘ m) (f ∘ m) (q ∘ m) :=
  moveReject i s.base N π (deck i s.width) (issue i s.width s.text f) q m

theorem denotes (k : Built E i s) (l : View E i i s.base N π)
    (v : TermAt E f (line s.width s.width)) (b : Ready E i (deck i s.width) q)
    (w₀ : Here E N w) (t₀ : TermAt E t (classOf i (deck i s.width) q)) :
    Has E (Place.no N (meaning i s.base N π
      (act (issue i s.width s.text f) (item i (deck i s.width) q t)))) w ↔
    Has E (Place.no N (reflectsAt i s N π f (cardAt i s q t))) w := by
  let a := k.book.names.toBranches
  let p := a.base.menuType.data
  let j := itemAt p b t₀
  let h := project a.base.small (one E (i+1)) j
  exact Registering.change l (use p a.form (a.issueAt v) j) (a.code v h) (a.issueBeta v j) w₀

theorem deniesOne (k : Built E i s) (l : View E i i s.base N π)
    (v : TermAt E f (line s.width s.width)) (b : Ready E i (deck i s.width) q)
    (w₀ : Here E N w) (t₀ : TermAt E t (classOf i (deck i s.width) q))
    (h : Has E (exclude i s N π f q) w) :
    Has E (Place.no N (reflectsAt i s N π f (cardAt i s q t))) w :=
  (denotes k l v b w₀ t₀).mp (Registering.take l k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt v) b w₀ h t₀)

theorem denyAll (k : Built E i s) (l : View E i i s.base N π)
    (v : TermAt E f (line s.width s.width)) (b : Ready E i (deck i s.width) q)
    (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
      Arrow L E m → TermAt L t (classOf i (deck i s.width) q ∘ m) →
        Has L (Place.no (N.to m) (reflectsAt i (s.to m) (N.to m) (π ∘ m) (f ∘ m)
          (cardAt i (s.to m) (q ∘ m) t))) (w ∘ m)) :
    Has E (exclude i s N π f q) w := by
  refine Registering.introduce l k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt v) b w₀ ?_
  intro Y L m t r t₀
  rw [issueMove]
  exact (denotes (k.pull r) (l.pull r) (v.pull r) (b.pull r) (w₀.pull r) t₀).mpr (h r t₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 保留每个候选分量的拒绝，不用判定哪个候选实际有答。 -/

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
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

theorem cardTyped (k : Built E i s) (b : Ready E i (deck i s.width) q)
    (t₀ : TermAt E t (classOf i (deck i s.width) q)) :
    TermAt E (cardAt i s q t) s.width :=
  project k.baseOK.small (one E (i+1)) (itemAt k.baseOK.menuType.data b t₀)

theorem Together.allNo (j : Together E i s f g v) (k : Built E i s)
    (l : View E i i s.base N π) (b : Ready E i (deck i s.width) q)
    (w₀ : Here E N w) (p : Has E (exclude i s N π f q) w)
    (r : Has E (exclude i s N π g q) w) : Has E (exclude i s N π v q) w := by
  refine denyAll k l j.result b w₀ ?_
  intro Y L m t a t₀
  have u : Has L (exclude i s N π f q ∘ m) (w ∘ m) := p.pull a
  have h : Has L (exclude i s N π g q ∘ m) (w ∘ m) := r.pull a
  rw [excludeMove] at h u
  let k₀ := k.pull a
  exact (j.pull a).refuse k₀ (l.pull a) (cardTyped k₀ (b.pull a) t₀) (w₀.pull a)
    (deniesOne k₀ (l.pull a) (j.prior.pull a) (b.pull a) (w₀.pull a) t₀ u)
    (deniesOne k₀ (l.pull a) (j.extra.pull a) (b.pull a) (w₀.pull a) t₀ h)

end Dates
end Survey
end Place

end IIR.Mahlo

end
