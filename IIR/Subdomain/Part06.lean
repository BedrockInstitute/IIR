import IIR.Subdomain.Part05

set_option autoImplicit false

section
/-! 有登记的守卫对否定封闭。在任意视图下，否定守卫正好读作相应的相对否定。 -/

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

structure Clause (E : Base X) (i : Nat) (s : Booklet X) (x : Obj X) : Prop where
  typed : TermAt E x (localNames i s.base)
  code : Hull.Has E (localNames i s.base) s.width s.text x

def reverseOf (i : Nat) (s : Booklet X) (x : Obj X) :=
  negate i (family i s.base.pt) (bright i) x

theorem Clause.pull (h : Clause E i s x) (r : Arrow L E m) :
    Clause L i (s.to m) (x ∘ m) := by
  obtain ⟨_,v,k⟩ := h.code
  exact ⟨h.typed.pull r,_,v.pull r,k.pull r⟩

theorem Clause.opposite (h : Clause E i s x) (k : Built E i s) :
    Clause E i s (reverseOf i s x) := by
  let f := k.book.original.source
  let l := famTy f.points
  let p := one E i
  let u := ignoreAt p (localWords f).namesTy h.typed
  refine ⟨negateAt l (alwaysOn f).typed h.typed,?_⟩
  refine k.book.blocks (.refl E) p (Atlas.widths k).one u ?_
  have a := (h.pull p.drop).code
  exact transfer a (Script.beta (one p.bind i)
    ((localWords f).namesTy.wk (p.drop.comp (one p.bind i).drop))
    (h.typed.pull (p.drop.comp (one p.bind i).drop)) p.var).rev

theorem Clause.negated (h : Clause E i s x)
    (d : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (reverseOf i s x)) w ↔
      Has E (no N (meaning i s.base N π x)) w :=
  Guard.negative (Guard.along d) (litAlong d) h.typed w₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在任一已到达的登记年龄为一个有地址的守卫保留读数。可重复到任意更后的投影，无需为新年龄的全部守卫预付。 -/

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

def monitored (i : Nat) (s : Booklet X) (y g x : Obj X) :=
  meaning i s.base (component s.ground id y).room (raw (eval g) s.route) x

structure Monitor (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (y g : Obj X) (σ : Row X) (x v : Obj X) : Prop where
  first : Stay E i s z y g σ
  topic : Clause E i s x
  last : Landing E i s v
  larger : Enlarges E i (component s.ground id y) (component s.ground id v) unitRow unitRow
  remember : Understood E i s.base (component s.ground id y)
    (component s.ground id v) (raw (eval g) s.route) x

theorem Stay.monitor (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t : Clause E i s x) : ∃ v, Monitor E i s z₀ y g σ x v := by
  obtain ⟨_,a,b,l,u⟩ := k.book.alerts (.refl E) t.typed t.code h.age h.has h.track.target
  exact ⟨_,h,t,⟨a,b⟩,l,u⟩

namespace Monitor
variable (p : Monitor E i s z₀ y g σ x v)
include p

theorem pull (r : Arrow L E m) :
    Monitor L i (s.to m) (z₀.to m) (y ∘ m) (g ∘ m) (σ ∘ m) (x ∘ m) (v ∘ m) :=
  ⟨p.first.pull r,p.topic.pull r,p.last.pull r,p.larger.pull r,Understood.pull p.remember r⟩

theorem old (k : Built E i s) :
    Fixed E (component s.ground id y).room i (monitored i s y g x) :=
  Guard.fixed (Guard.along (k.book.original.compose p.first.track.target.obeys.view))
    p.topic.typed

theorem now (k : Built E i s) :
    Usable E i s (component s.ground id v).room (monitored i s y g x) := by
  let b := p.larger.down.view
  let u := p.old k
  refine ⟨?_,?_,?_⟩
  · intro Y L m w r w₀
    exact u.typed r (b.maps r w₀)
  · intro Y L m w w' r w₀ w'₀ e a
    exact u.move r (b.maps r w₀) (b.maps r w'₀) (b.future r w₀ w'₀ e) a
  · intro Y L m w r w₀
    let l := p.pull r
    unfold monitored
    rw [meaningMove]
    exact (Atlas.stages k).reads r l.topic.typed l.topic.code l.first.age
      l.first.has l.first.track.target (b.maps r w₀)

theorem next : Stay E i s z₀ v (relayed z₀ σ) σ :=
  p.first.before.relay p.last.age p.last.booked (p.first.track.projection.compose p.larger.down)

end Monitor
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 沿登记的旧地址投影或沿原始请求路线读回，判断可按逐点双向可达互换。 -/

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

def sent (i : Nat) (s : Booklet X) (z : Slip X) (d : Field X) (π : Row X) (x : Obj X) :=
  meaning i s.base d.room (raw π (s.view z)) x

theorem Stay.compare (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : Projection E i (component s.ground id y) e τ)
    (x₀ : TermAt E x (localNames i s.base)) (w₀ : Here E e.room w) :
    Has E (sent i s z₀ e (raw τ σ) x) w ↔
      Has E (meaning i s.base e.room (raw τ (raw (eval g) s.route)) x) w := by
  let p := h.before.via.obeys.compose (h.track.projection.compose d)
  let q := h.track.target.obeys.compose d
  have l : Parallel E s.origin.room e.room (raw τ (raw σ (eval z₀.via))) (raw τ (eval g)) :=
    ⟨fun r t => h.track.sync.forward r (d.view.maps r t),
     fun r t => h.track.sync.backward r (d.view.maps r t)⟩
  let t := k.book.original
  exact parallelMeaning (t.compose p.view) (t.compose q.view)
    (l.aim t p.view.maps q.view.maps) x₀ (.refl E) w₀

theorem Monitor.keep (p : Monitor E i s z₀ y g σ x v) (k : Built E i s) (u : Ground E i e)
    (d : Projection E i (component s.ground id v) e τ) (w₀ : Here E e.room w) :
    Has E (reading e.room τ (monitored i s y g x)) w ↔
      Has E (sent i s z₀ e (raw τ σ) x) w :=
  ((p.remember (.refl E) u d).here w₀).trans
    (p.first.compare k (p.larger.down.compose d) p.topic.typed w₀).symm

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 将命中守卫写入后继位置的真实前件。每个条件按登记年龄逐点给出原层宽度。 -/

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

def premise (i : Nat) (s : Booklet X) (z : Slip X)
    (y g : Obj X) (σ : Row X) (x : Obj X) :=
  signs i s z σ (monitored i s y g x)

namespace Monitor
variable (p : Monitor E i s z₀ y g σ x v)
include p

theorem bothAt (k : Built E i s) (w₀ : Here E (component s.ground id v).room w) :
    Has E (premise i s z₀ y g σ x) w ↔
      Has E (s.given z₀) (atW σ w) ∧ Has E (monitored i s y g x) w :=
  let u := (p.next.sign k).fits (.refl E) w₀
  let b := (p.now k).typed (.refl E) w₀
  ⟨Able.split u b,fun q => Able.paired u b q.1 q.2⟩

theorem usable (k : Built E i s) :
    Usable E i s (component s.ground id v).room (premise i s z₀ y g σ x) := by
  let a := p.next.sign k
  let b := p.now k
  let t := a.meet ⟨b.typed,b.small⟩ k
  refine ⟨t.fits,?_,fun r w => t.width r w⟩
  intro Y L m w u r w₀ u₀ e h
  let d := p.pull r
  obtain ⟨l,j⟩ := (d.bothAt (k.pull r) w₀).mp h
  let z := p.next.track.projection.view
  exact (d.bothAt (k.pull r) u₀).mpr
    ⟨p.first.before.persist r (z.maps r w₀) (z.maps r u₀) (z.future r w₀ u₀ e) l,
      b.climbs r w₀ u₀ e j⟩

theorem asForm (k : Built E i s) :
    InForm E i s v (relayed z₀ σ) z₀.anchor z₀.note (premise i s z₀ y g σ x) := by
  let a := p.next
  refine ⟨a.age,a.has,a.track.target,a.before.anchor,a.before.note,p.usable k,?_⟩
  intro Y L m u r u₀ b
  exact (a.pull r).raise u₀ (((p.pull r).bothAt (k.pull r) u₀).mp b).1

end Monitor
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 激活后，守卫在所有未来登记的投影上成立。对原位拒绝这一守卫的实证，可收取带激活条件的完整应答。 -/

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

namespace Monitor
variable (p : Monitor E i s z₀ y g σ x v)
include p

theorem activate (k : Built E i s)
    (l : Evaluates E i s (component s.ground id v).room (premise i s z₀ y g σ x) f) :
    Proceed E i s z₀ (placed v (relayed z₀ σ) z₀.anchor f z₀.note) ∧
    HereNow E i s (placed v (relayed z₀ σ) z₀.anchor f z₀.note) x := by
  let a := p.next
  refine ⟨⟨a.track.source.obeys.src.site.stay (.refl E) a.before.anchor,
    Expands.stay,_,a.track,?_⟩,?_⟩
  · intro Y L m w r w₀ h
    exact (((p.pull r).bothAt (k.pull r) w₀).mp (h.byEq (l.gives r w₀))).1
  · intro Y L m z θ w r z₀ z₁ d w₀ u
    let b := p.pull r
    let c := k.pull r
    let w' := d.view.old w₀
    let t := c.book.display.atSite (.refl L) z₀
    let e := (b.bothAt c w').mp (u.byEq (l.gives r w'))
    let v := (b.larger.down.compose d).view
    let j := v.inject (b.old c) w₀ e.2
    exact ((a.pull r).compare c d b.topic.typed w₀).mp
      ((b.keep c t d w₀).mp j)

theorem denied (k : Built E i s) (h : Declines E i s z₀ x) :
    ReadyAt E i s (component s.ground id v) (raw (eval (relayed z₀ σ)) s.route)
      (premise i s z₀ y g σ x) z₀.note := by
  refine (p.asForm k).useAt k ?_
  intro f t b
  obtain ⟨e,v'⟩ := p.activate k t
  intro Y L m z w k₀ z₀ z₁ h₁
  exact h (.refl E) b e v' k₀ z₀ z₁ h₁

end Monitor
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 激活时的付款在任意更后的实场上给出守卫的否定，所用拒绝始终针对同一张实名单。 -/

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

def absent (i : Nat) (s : Booklet X) (z : Slip X) (d : Field X) (π : Row X) (q : Obj X) :=
  denials i s z d (raw π (s.view z)) q

def Pointwise (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (d : Field X) (π : Row X) (q : Obj X) (H : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (d.room.to m) w → Has L (s.given z ∘ m) (atW (π ∘ m) w) →
    Has L (absent i s z d π q ∘ m) w → Has L (H ∘ m) w → Halt L (d.room.to m) w

theorem Pointwise.deny (p : Pointwise E i s z₀ d π q H)
    (k : Built E i s) (t : Warrant E i s z₀)
    (u : Projection E i (s.atHome z₀) d π) (j : Ready E i (deck i s.width) q)
    (b : Fits E d.room i H)
    (w₀ : Here E d.room w) (h : Has E (s.given z₀) (atW π w))
    (l : Has E (absent i s z₀ d π q) w) :
    Has E (no d.room H) w := by
  let a := k.book.original.compose (t.via.obeys.compose u).view
  let v := Registering.valid a k.baseOK.menuType.data (k.book.names.toBranches.issueAt t.note) j
  refine u.dst.site.dismiss b w₀ ?_
  intro Y L m x r x₀ e h₀
  exact p r x₀ (t.persist r (u.view.maps r (w₀.pull r)) (u.view.maps r x₀)
    (u.view.future r (w₀.pull r) x₀ e) (h.pull r))
    (v.move r (w₀.pull r) x₀ e (l.pull r)) h₀

theorem Monitor.upward (p : Monitor E i s z₀ y g σ x v) (k : Built E i s)
    (d : Ground E i e) (u : Projection E i (component s.ground id v) e τ)
    (j : Ready E i (deck i s.width) q)
    (a : Pointwise E i s z₀ e (raw τ σ) q (raw τ (monitored i s y g x)))
    (w₀ : Here E e.room w) (h : Has E (s.given z₀) (atW σ (atW τ w)))
    (l : Has E (absent i s z₀ e (raw τ σ) q) w) :
    Has E (sent i s z₀ e (raw τ σ) (reverseOf i s x)) w := by
  let b := p.next.track.projection.compose u
  let t := p.first.before
  let c := k.book.original.compose (t.via.obeys.compose b).view
  let f := (p.larger.down.compose u).view.form (p.old k).typed
  let z := Pointwise.deny a k t b j f w₀ h l
  let m₀ := (Guard.fixed (Guard.along c) p.topic.typed).typed
  refine (p.topic.negated c w₀).mpr (d.site.dismiss m₀ w₀ ?_)
  intro Y L m w' r w'₀ v' h'
  rw [meaningMove] at h'
  let q' := (p.pull r).keep (k.pull r) (d.pull r) (u.pull r) w'₀
  have v₁ := (q'.mpr h')
  have x₁ := d.site.goNo f r (w₀.pull r) w'₀ v' (z.pull r)
  let f' := ((p.pull r).larger.down.compose (u.pull r)).view.form
    ((p.pull r).old (k.pull r)).typed
  change Has L (no (e.room.to m) (raw (τ ∘ m) (monitored i s y g x ∘ m))) w' at x₁
  unfold monitored at x₁
  rw [meaningMove] at x₁
  exact (d.site.pull r).against ((d.site.pull r).fitsNo f') w'₀ v₁ x₁

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 将统一支付逐点还原。先沿原路线累乘投影，再换回登记时实际给出的链接。 -/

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

namespace Monitor
variable (p : Monitor E i s z₀ y g σ x v)
include p
variable {θ : Row X}

theorem payment (k : Built E i s) (u : Rise E i s (component s.ground id v) t θ τ q)
    (a : PaidAbove E i s (component s.ground id t)
      (raw θ (raw (eval (relayed z₀ σ)) s.route)) (raw θ (premise i s z₀ y g σ x)) z₀.note q)
    (d₀ : Ground E i d) (l : Projection E i (component s.ground id t) d π) :
    Pointwise E i s z₀ d (raw (raw π θ) σ) q (raw (raw π θ) (monitored i s y g x)) := by
  let j := u.toAge.down.compose l
  intro Y L m w r w₀ h b c
  let e := j.pull r
  let y' := p.pull r
  let k' := k.pull r
  let l' := d₀.pull r
  have e₀ := (y'.bothAt k' (e.view.old w₀))
  change Has L (monitored i s y g x ∘ m) (atW ((raw π θ) ∘ m) w) at c
  unfold monitored at c
  rw [meaningMove] at c
  unfold absent denials at b
  rw [moveReject] at b
  let b' := y'.next.adjust k' e l' (u.list.typed.pull r) w₀ b
  exact a r l' (l.pull r) (.refl L) w₀ (e₀.mpr ⟨h,c⟩) b'

end Monitor
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 若所有激活后的支路均终止，每次进入登记年龄便可重选一个保守扩张与一张登记名单。在所有以后投影上，拒绝此名单迫使目标守卫的否定成立。 -/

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

def Through (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (a : Field X) (σ : Row X) (q x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {π : Row Y} {w : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d π → Here L d.room w →
    Has L (s.given z ∘ m) (atW (σ ∘ m) (atW π w)) →
    Has L (absent i (s.to m) (z.to m) d (raw π (σ ∘ m)) (q ∘ m)) w →
      Has L (sent i (s.to m) (z.to m) d (raw π (σ ∘ m)) (x ∘ m)) w

def Gain (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (a : Field X) (σ : Row X) (x : Obj X) :=
  ∃ v θ τ q, Rise E i s a v θ τ q ∧
    Through E i s z (component s.ground id v) (raw θ σ) q x

theorem PaidAbove.pull (p : PaidAbove E i s a π H f q) (r : Arrow L E m) :
    PaidAbove L i (s.to m) (a.to m) (π ∘ m) (H ∘ m) (f ∘ m) (q ∘ m) := by
  intro Z K n d σ j h l U R o w a b c u
  exact p (r.comp j) h l a b c u

theorem Declines.gain (h : Declines E i s z₀ x) (k : Built E i s) (p : Warrant E i s z₀)
    (x₀ : Clause E i s x) (y₀ : Landing E i s y)
    (l : Projection E i (s.atHome z₀) (component s.ground id y) σ) :
    Gain E i s z₀ (component s.ground id y) σ (reverseOf i s x) := by
  obtain ⟨v,b⟩ := (p.relay y₀.age y₀.booked l).monitor k x₀
  let j := k.book.original.compose b.next.track.target.obeys.view
  obtain ⟨t,θ,τ,q,u,c⟩ := (b.denied k h).bill k b.last j
  refine ⟨_,_,_,_,⟨u.landed,Duplex.stack b.larger u.toAge,u.list⟩,?_⟩
  intro Y L m d π w r d₀ a w₀ e j₀
  let f := b.pull r
  let u' := u.pull r
  let z := u'.toAge.down.compose a
  exact f.upward (k.pull r) d₀ z u'.list.typed
    (f.payment (k.pull r) u' (PaidAbove.pull c r) d₀ a) w₀ e j₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 拒绝已合并的名单时，可限制到合并以前的任一子名单。拒绝的表达式沿换基按原作用式重读。 -/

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

theorem Warrant.restrict (p : Warrant E i s z₀) (k : Built E i s)
    (h : Projection E i (s.atHome z₀) d π) (d₀ : Ground E i d)
    (a : Ready E i (deck i s.width) t) (b : Ready E i (deck i s.width) q)
    (g : Includes E i (deck i s.width) t q) (w₀ : Here E d.room w)
    (u : Has E (absent i s z₀ d π q) w) :
    Has E (absent i s z₀ d π t) w := by
  let l := k.book.original.compose (p.via.obeys.compose h).view
  have e : Parallel E s.base d.room (raw π (s.view z₀)) (raw π (s.view z₀)) :=
    ⟨fun r v => l.source.stay r (l.maps r v),fun r v => l.source.stay r (l.maps r v)⟩
  exact restrictMenu l (OpenMap.identity d₀.toInOrder) d₀.name l e k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt p.note) a b g w₀ u

theorem absentMove (i : Nat) (s : Booklet X) (z : Slip X)
    (d : Field X) (π : Row X) (q : Obj X) (m : Y → X) :
    absent i s z d π q ∘ m = absent i (s.to m) (z.to m) (d.to m) (π ∘ m) (q ∘ m) :=
  moveReject i s.base d.room (raw π (s.view z)) (deck i s.width)
    (issue i s.width s.text z.note) q m

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一原位置的一张实际回复和一次拒绝回收，按先后顺序作两个保守扩张。两份名单在最后一级不交合并。 -/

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

theorem Gain.reclaim (a : Gain E i s z₀ d σ x)
    (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x)
    (l : Projection E i (s.atHome z₀) d σ) (h : Declines E i s z₀ x) :
    EndBelow E i s z₀ d σ := by
  obtain ⟨v,θ,η,m,b,g⟩ := a
  let u := l.compose b.toAge.down
  obtain ⟨v',θ',η',n,b',g'⟩ := Declines.gain h k p x₀ b.landed u
  let j := b'.toAge.down
  let e := u.compose j
  let t := b'.landed.ground k
  obtain ⟨q,w,r₀,r₁⟩ := b.list.together b'.list k.baseOK.menuType (Atlas.widths k)
  refine ⟨_,_,_,_,b'.landed,Duplex.stack b.toAge b'.toAge,w,?_⟩
  intro Y L o w' r w₀ a₀ c
  let z := p.pull r
  let k' := k.pull r
  let t' := t.pull r
  let l' := e.pull r
  change Has L (absent i s z₀ (component s.ground id v') (raw θ' (raw θ σ)) q ∘ o) w' at c
  rw [absentMove] at c
  let c₁ := z.restrict k' l' t' (b.list.typed.pull r) (w.typed.pull r) (r₀.pull r) w₀ c
  let c₂ := z.restrict k' l' t' (b'.list.typed.pull r) (w.typed.pull r) (r₁.pull r) w₀ c
  let r₁ := g r t' (j.pull r) w₀ a₀ c₁
  let r₂ := g' r t' (.unit t'.toInOrder) w₀ a₀ c₂
  let c' := k'.book.original.compose (z.via.obeys.compose l').view
  exact t'.site.against (Guard.fixed (Guard.along c') (x₀.typed.pull r)).typed w₀
    (((x₀.pull r).negated c' w₀).mp r₂) r₁

theorem forceBy (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x)
    (a : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y} {σ : Row Y},
      Arrow L E m → Landing L i (s.to m) y →
        Projection L i ((s.atHome z₀).to m) (component s.ground m y) σ →
        Gain L i (s.to m) (z₀.to m) (component s.ground m y) σ (x ∘ m))
    (h : Declines E i s z₀ x) : Ends E i s z₀ := by
  intro Y L m v f j u t b
  exact p.finish k (fun r l z =>
    (a r l z).reclaim (k.pull r) (p.pull r) (x₀.pull r) z (Declines.pull h r)) j u t b

end Dates
end Survey
end Place

end IIR.Mahlo

end
