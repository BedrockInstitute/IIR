import IIR.Collection.Part03

set_option autoImplicit false

section
/-! 把整册的拒绝下推到任意小名单，并取得该小名单的公式地址。 -/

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

def utter (i : Nat) (s : Booklet X) (f t : Obj X) :=
  refusal i s.base (citizen i s) f t

theorem statement (a : Built E i s) (f₀ : Input E i s f)
    (p : Recorded E i s.width s.kinds s.names (citizen i s) t) :
    Clause E i s (utter i s f t) :=
  ⟨refusalTyped a.book.original.source (data a) f₀.1 p.typed,
    Blocks.receipt a.book.blocks a.book.original.source (data a) f₀.1 f₀.2 p⟩

theorem restricted (a : Foyer E i s c) (f₀ : Input E i s f)
    (p : Recorded E i s.width s.kinds s.names (citizen i s) t)
    (w₀ : Here E c.room w)
    (h : Has E (reject i s.base c.room (anchorPath s c) (citizen i s) f (sheet i s)) w) :
    Insists E i s (c.entry w) (utter i s f t) := by
  let k := a.booklet
  let d := data k
  let u := a.reader
  have e : Parallel E s.base c.room (anchorPath s c) (anchorPath s c) :=
    ⟨fun r v => u.source.stay r (u.maps r v),fun r v => u.source.stay r (u.maps r v)⟩
  apply (a.truth w₀ (statement k f₀ p)).mpr
  apply (refusalTruth u d f₀.1 p.typed w₀).mpr
  obtain ⟨_,q,_⟩ := a.count.projection
  exact restrictMenu u (OpenMap.identity q.toInOrder) a.count.coded u e
    d f₀.1 p.typed (sheetAt k) (covers k p) w₀ h

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在任一后到的实际名单上，原始拒绝使其正答失效。 -/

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

theorem noReceipt (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x)
    (h : Insists E i s z₀ x) : Declines E i s z₀ (reverseOf i s x) := by
  intro Y L m v r v₀ j u
  have e : Insists L i (s.to m) v (x ∘ m) := Proceed.withTruth (p.pull r) v₀ j (Insists.pull h r)
  intro Z K n a b β d h₁ h₂
  exact e (.refl L) v₀ (Proceed.stay v₀)
    ((Clause.negative (k.pull r) v₀ (x₀.pull r)).mp
      (HereNow.entails (k.pull r) ((x₀.opposite k).typed.pull r) u)) β d h₁ h₂

theorem opposed (a : Foyer E i s c) (f₀ : Input E i s f)
    (p : Recorded E i s.width s.kinds s.names (citizen i s) t)
    (w₀ : Here E c.room w)
    (h : Has E (reject i s.base c.room (anchorPath s c) (citizen i s) f (sheet i s)) w) :
    Declines E i s (c.entry w) (reverseOf i s (utter i s f t)) :=
  noReceipt a.booklet (a.count.actual w₀) (statement a.booklet f₀ p) (restricted a f₀ p w₀ h)

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从任意到达的旧年龄开始，只在本次实问上领取一张册内小名单。 -/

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

def Ask (E : Base X) (i : Nat) (s : Booklet X) (H : Row X) (f : Obj X) :=
  Pending E i s.origin s.token s.ground s.width s.kinds s.date s.names
    (citizen i s) (submit i s.base s.route H (citizen i s) f)

theorem Ask.pull (u : Ask E i s H f) (r : Arrow L E m) :
    Ask L i (s.to m) (H ∘ m) (f ∘ m) := by
  intro Z K n x y b h t l
  exact u (r.comp b) h t l

def Granted (E : Base X) (i : Nat) (s : Booklet X) (a : Field X)
    (π H : Row X) (f t : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Row Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d σ →
    submit i s.base s.route H (citizen i s) f L m d (raw σ (π ∘ m)) (t ∘ m)

theorem obtainAt (a : Built E i s) (f₀ : Input E i s f)
    (h₀ : Fits E s.origin.room i H) (l : Travels E s.origin.room H)
    (h : Ask E i s H f) (y₀ : Landing E i s y)
    (v : Projection E i s.origin (component s.ground id y) π) :
    ∃ t θ τ q, Landing E i s t ∧
      Enlarges E i (component s.ground id y) (component s.ground id t) θ τ ∧
      Recorded E i s.width s.kinds s.names (citizen i s) q ∧
      Granted E i s (component s.ground id t) (raw θ π) H f q := by
  let j := v.asLink
  obtain ⟨t,u,g,q,t₀,t₁,e,p,r⟩ := h (.refl E) y₀.age y₀.booked j
  let d := j.obeys.compose e.link.obeys
  let z := v.compose e.link.obeys
  have eq : EqualMap E s.origin.room (component s.ground id t).room
      (raw (eval u) (eval (graph π))) (raw (eval u) π) := by
    intro Y L m w b w₀
    exact expandGraph v.src.site v.dst.site v.view.maps b (e.link.obeys.view.maps b w₀)
  have k : Refund E i s.origin (citizen i s)
      (submit i s.base s.route H (citizen i s) f) :=
    (Registering.basis a.book.original (data a) f₀.1).refund h₀ l
  refine ⟨_,_,_,_,⟨t₀,t₁⟩,e.back,p,?_⟩
  intro Y L m w σ b w₀ w₁ Z K n x c x₀ g₀ n₀
  exact Duplex.allAt k (data a) z p.typed
    (Refund.change k (data a) d z eq p.typed r) b w₀ w₁ c x₀ g₀ n₀

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 原场的实守卫沿迟到的实际回投保留，形成小名单的实答读数。 -/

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

theorem Granted.carried (k : Built E i s) (p : Warrant E i s z₀)
    (f₀ : Input E i s f) (q₀ : Ready E i (citizen i s) q)
    (g : Granted E i s a (raw π (eval z₀.via)) H f q)
    (u : Projection E i (s.atHome z₀) a π)
    (l : Travels E s.origin.room H) (h : Has E H z₀.anchor)
    (b : Ground E i d) (v : Projection E i a d σ) (w₀ : Here E d.room w)
    (z : Has E (s.given z₀) (atW π (atW σ w))) :
    Has E (sent i s z₀ d (raw σ π) (reverseOf i s (utter i s f q))) w := by
  let j := u.compose v
  let y := p.via.obeys.compose j
  let e := k.book.original.compose y.view
  apply (acceptedTruth e (data k) f₀.1 q₀ w₀).mpr
  refine b.site.dismiss (Registering.valid e (data k) f₀.1 q₀).typed w₀ ?_
  intro Y L m x r x₀ t a₀
  let v₀ := j.view.maps r x₀
  let i₀ := p.persist r (j.view.maps r (w₀.pull r)) v₀
    (j.view.future r (w₀.pull r) x₀ t) (z.pull r)
  let h₁ := l r (p.anchor.pull r) (y.view.maps r x₀) (p.valid r v₀ i₀) (h.pull r)
  rw [moveReject] at a₀
  exact g r (b.pull r) (v.pull r) (.refl _) x₀ h₁ a₀

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在任意后继，原活跃口可从拒绝和已付名单一起收回停证。 -/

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

theorem Granted.pull (g : Granted E i s a π H f q) (r : Arrow L E m) :
    Granted L i (s.to m) (a.to m) (π ∘ m) (H ∘ m) (f ∘ m) (q ∘ m) := by
  intro Z K n d σ j h v T N t x u w e y
  exact g (r.comp j) h v u w e y

theorem charge (k : Built E i s) (p : Warrant E i s z₀)
    (f₀ : Input E i s f)
    (q₀ : Recorded E i s.width s.kinds s.names (citizen i s) q)
    (g : Granted E i s (component s.ground id y) (raw π (eval z₀.via)) H f q)
    (y₀ : Landing E i s y) (u : Projection E i (s.atHome z₀) (component s.ground id y) π)
    (l : Travels E s.origin.room H) (h : Has E H z₀.anchor)
    (d : Declines E i s z₀ (reverseOf i s (utter i s f q))) :
    EndBelow E i s z₀ (component s.ground id y) π := by
  let a := (statement k f₀ q₀).opposite k
  obtain ⟨v,θ,τ,t,b,c⟩ := Declines.gain d k p a y₀ u
  refine ⟨_,_,_,_,b.landed,b.toAge,b.list,?_⟩
  intro Y L m x r x₀ z t₀
  let w := (b.landed.ground k).pull r
  let j := b.toAge.down.pull r
  let a₀ := a.pull r
  let e := ((Warrant.source k p).pull r).compose ((u.pull r).compose j).view
  let a₁ := Granted.carried (k.pull r) (p.pull r) (f₀.pull r) (q₀.typed.pull r)
    (Granted.pull g r) (u.pull r) (l.pull r) (h.pull r) w j x₀ z
  change Has L (absent i s z₀ (component s.ground id v) (raw θ π) t ∘ m) x at t₀
  rw [absentMove] at t₀
  let a₂ := c r w (.unit w.toInOrder) x₀ z t₀
  exact w.site.against (Guard.fixed (Guard.along e) a₀.typed).typed x₀
    ((a₀.negated e x₀).mp a₂) a₁

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐项收回停证，不预设整册宽度属于子域。 -/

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

theorem before (k : Built E i s) (p : Warrant E i s z₀)
    (f₀ : Input E i s f) (h₀ : Fits E s.origin.room i H) (l : Travels E s.origin.room H)
    (h : Has E H z₀.anchor) (b : Ask E i s H f)
    (d : ∀ {q}, Recorded E i s.width s.kinds s.names (citizen i s) q →
      Declines E i s z₀ (reverseOf i s (utter i s f q)))
    (y₀ : Landing E i s y) (u : Projection E i (s.atHome z₀) (component s.ground id y) π) :
    EndBelow E i s z₀ (component s.ground id y) π := by
  obtain ⟨_,_,_,_,v₀,j,q₀,r⟩ := obtainAt k f₀ h₀ l b y₀ (p.via.obeys.compose u)
  obtain ⟨_,_,_,_,a,t,m,w⟩ := charge k p f₀ q₀ r v₀ (u.compose j.down) l h (d q₀)
  exact ⟨_,_,_,_,a,Duplex.stack j t,m,w⟩

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在实际 W 的同一原位支付原守卫下的单个问题，可任意换语境。 -/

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

theorem point (a : Foyer E i s c) (f₀ : Input E i s f)
    (h₀ : Fits E s.origin.room i H) (l : Travels E s.origin.room H)
    (b : Ask E i s H f) (w₀ : Here E c.room w)
    (h : Has E H (atW c.home w))
    (d : Has E (reject i s.base c.room (anchorPath s c) (citizen i s) f (sheet i s)) w) :
    Halt E c.room w := by
  refine (a.count.finished w₀).mpr ?_
  intro T N t u v β u₀ n j
  refine (a.count.actual w₀).finish a.booklet ?_ β u₀ n j
  intro Y L m y π r y₀ e
  have d₁ : Has L (reject i s.base c.room (anchorPath s c) (citizen i s) f (sheet i s) ∘ m)
      (w ∘ m) := d.pull r
  rw [moveReject] at d₁
  let z := a.pull r
  refine before z.booklet (z.count.actual (w₀.pull r)) (f₀.pull r)
    (h₀.pull r) (l.pull r) (h.pull r) (Ask.pull b r) ?_ y₀ e
  intro q p U V n z' o k g g₀ K B r₀ y₁ y₂ a₁ a₂ a₃ a₄
  exact opposed z (f₀.pull r) p (w₀.pull r) d₁ o k g g₀ a₁ a₂ a₃ a₄

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 登记输入族与原场守卫共同确定首题，等待许可由实际册本承担。 -/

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

def jobsFor (i : Nat) (M : Room X) (π H : Row X) (f : Obj X) : Rate X :=
  assignments i M π (fun q _ => H q) (Name i (localNames i M)) f

structure Tasks (E : Base X) (i : Nat) (s : Booklet X) (H : Row X) (f : Obj X) : Prop where
  typed : TermAt E f (line (citizen i s) (question i s.base (citizen i s)))
  range : ScopedPair E i s.base s.width s.names s.names s.text
    (citizen i s) (citizen i s) f
  guard : Fits E s.origin.room i H
  rises : Travels E s.origin.room H
  law : Eq (α := Rate X) s.rate (jobsFor i s.base s.route H f)

theorem Tasks.pull (a : Tasks E i s H f) (r : Arrow L E m) :
    Tasks L i (s.to m) (H ∘ m) (f ∘ m) := by
  refine ⟨a.typed.pull r,ScopedPair.pull a.range r,a.guard.pull r,a.rises.pull r,?_⟩
  unfold Booklet.to
  rw [a.law]
  rfl

theorem queryData (a : Built E i s) :
    Form E (question i s.base (citizen i s)) (i+1) :=
  (funSpace (data a) (localWords a.book.original.source).namesTy).level (Nat.max_self _)

theorem Tasks.onResident (b : Tasks E i s H f) (a : Built E i s)
    (x₀ : Resident E i s x) : Input E i s (act f x) :=
  ⟨use (data a) (queryData a) b.typed x₀.typed,b.range (.refl _) x₀.typed x₀.code⟩

theorem Tasks.request (b : Tasks E i s H f) (a : Built E i s)
    (x₀ : Resident E i s x) : Ask E i s H (act f x) := by
  intro Y L m u v r u₀ u₁ v₀
  have t := a.toClock.supply x₀.typed x₀.code r u₀ u₁ v₀
  rw [b.law] at t
  exact t

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把首题的单点支付读为原场正答名单的守卫。 -/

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

def approval (i : Nat) (s : Booklet X) (f x : Obj X) :=
  accepted i s.base (citizen i s) (act f x) (sheet i s)

theorem Tasks.affirm (a : Foyer E i s c) (b : Tasks E i s H f)
    (x₀ : Resident E i s x) (w₀ : Here E c.room w)
    (h : Has E H (atW c.home w)) :
    Has E (signAt i s c (approval i s f x)) w := by
  let k := a.booklet
  let j := b.onResident k x₀
  apply (acceptedTruth a.reader (data k) j.1 (sheetAt k) w₀).mpr
  refine a.reader.target.dismiss (Registering.valid a.reader (data k) j.1 (sheetAt k)).typed w₀ ?_
  intro Y L m y r y₀ l n
  rw [moveReject] at n
  let z := a.pull r
  let s := z.booklet
  let t := b.pull r
  let u := x₀.pull r
  have h' := b.rises r (a.count.view.maps r (w₀.pull r)) (a.count.view.maps r y₀)
    (a.count.view.future r (w₀.pull r) y₀ l) (h.pull r)
  exact point z (t.onResident s u) t.guard t.rises (t.request s u) y₀ h' n

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end
