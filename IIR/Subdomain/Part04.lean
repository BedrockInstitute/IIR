import IIR.Subdomain.Part03

set_option autoImplicit false

section
/-! 用从当前点出发的上锥作新正条件。若每个如此可达的锚点都使旧请求终结，则得到逐点的原式付款。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

def EndsAt (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (t : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y},
    Arrow L E m → Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
      EqAt L (t ∘ m) v.anchor (s.origin.room.pt ∘ m) → Ends L i (s.to m) v

theorem Stay.pays (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t₀ : Here E (component s.ground id y).room t)
    (p : Has E (s.given z₀) (atW σ t)) (u : EndsAt E i s z₀ (act g t)) :
    ReadyAt E i s (component s.ground id y) (raw (eval g) s.route)
      (right (component s.ground id y).room.rel t) z₀.note := by
  let d := h.track.projection.view
  refine (h.focus k t₀).useAt k ?_
  intro f j v
  have z : Binds E (component s.ground id y).room
      (decodeAt s f) (raw σ (s.given z₀)) := by
    intro Y L m w r w₀ a
    let q := a.byEq (j.gives r w₀)
    exact h.before.persist r (d.maps r (t₀.pull r)) (d.maps r w₀)
      (d.future r (t₀.pull r) w₀ q) (p.pull r)
  intro Y L m b l r b₀ e i₀
  exact u (.refl E) v ⟨h.raise t₀ p,Expands.stay,_,h.track,z⟩
    v.anchor.same r b₀ e i₀

theorem Counting.atAnchor (p : Counting E i s c) (x₀ : Here E c.room x)
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (c.room.to m) v → Way L (c.room.to m) (x ∘ m) v →
      EqAt L (t ∘ m) (atW (c.home ∘ m) v) (s.origin.room.pt ∘ m) → Halt L (c.room.to m) v) :
    EndsAt E i s (c.entry x) t := by
  intro Y L m z r z₀ h e
  let k := p.pull r
  obtain ⟨v,v₀,o,l,_,b⟩ := k.dial (x₀.pull r) z₀ h
  intro Z K n y f r₁ y₀ h₀ p₀
  exact Proceed.pay (p.table.known.pull r) (k.actual v₀) z₀ b
    ((k.finished v₀).mp (u r v₀ o (e.thenEq l.anchor))) r₁ y₀ h₀ p₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一登记年龄内，按各点的实际条件和额外原层前件取依赖和。额外前件无需预先向上闭。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

structure SignsAt (E : Base X) (i : Nat) (s : Booklet X) (M : Room X) (H : Row X) : Prop where
  fits : Fits E M i H
  width : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
    Arrow L E m → Here L (M.to m) t →
      Internal L i (s.width ∘ m) (s.kinds ∘ m) (atW (H ∘ m) t)

theorem SignsAt.pull (p : SignsAt E i s M H) (r : Arrow L E m) :
    SignsAt L i (s.to m) (M.to m) (H ∘ m) :=
  ⟨p.fits.pull r,fun k => p.width (r.comp k)⟩

theorem SignsAt.meet (p : SignsAt E i s M H) (q : SignsAt E i s M π)
    (k : Built E i s) : SignsAt E i s M (Place.both i H π) := by
  constructor
  · intro Y L m t r t₀
    exact (timesForm (p.fits r t₀) (q.fits r t₀)).level (Nat.max_self i)
  · intro Y L m t r t₀
    let h := p.fits r t₀
    exact k.baseOK.sum r h (p.width r t₀) ((q.fits r t₀).wk h.drop)
      ((q.width r t₀).pull h.drop)

def indices (i : Nat) (M : Room X) (H : Row X) :=
  Parcel.packed i M.pt (fun v => H v.1 v.2)

def key (i : Nat) (M : Room X) (H : Row X) (x : Obj X) :=
  Grove.fst i M.pt (fun v => H v.1 v.2) x

theorem SignsAt.pair (p : SignsAt E i s M H) (d : Site E i M) :
    Pairing E i (indices i M H) M.pt (fun v => H v.1 v.2) :=
  Parcel.pairing d.points (p.fits d.points.drop d.points.var)

theorem SignsAt.indexed (p : SignsAt E i s M H) (d : Site E i M)
    (k : Built E i s) (u : Internal E i s.width s.kinds M.pt) :
    Internal E i s.width s.kinds (indices i M H) :=
  k.baseOK.sum (.refl E) d.points u (p.pair d).tail (p.width d.points.drop d.points.var)

theorem SignsAt.toKey (p : SignsAt E i s M H) (d : Site E i M)
    (x₀ : TermAt E x (indices i M H)) :
    Here E M (key i M H x) ∧ Has E H (key i M H x) :=
  ⟨(p.pair d).left x₀,_,(p.pair d).right x₀⟩

theorem SignsAt.fromKey (p : SignsAt E i s M H) (d : Site E i M)
    (x₀ : Here E M x) (h : Has E H x) :
    ∃ t, TermAt E t (indices i M H) ∧ EqAt E (key i M H t) x M.pt := by
  obtain ⟨_,z⟩ := h
  exact ⟨_,(p.pair d).join x₀ z,(p.pair d).beta₁ x₀ z⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 取当前实证和额外可登记条件同时成立的全部点，以各自的未来上锥为答复域。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

def raised (i : Nat) (M : Room X) (H : Row X) : Grid X :=
  fun r t => M.rel r (key i M H (hold t) r)

theorem SignsAt.gather (p : SignsAt E i s M H) (d : Site E i M)
    (x₀ : Here E M x) (h : Has E H x) :
    ∃ t, TermAt E t (indices i M H) ∧ Has E (right (raised i M H) t) x := by
  obtain ⟨t,t₀,e⟩ := p.fromKey d x₀ h
  let w := (p.toKey d t₀).1
  exact ⟨_,t₀,(d.stay (.refl E) w).byEq (d.sameAt (d.paths w) w x₀ e)⟩

theorem Stay.sign (h : Stay E i s z₀ y g σ) (k : Built E i s) :
    SignsAt E i s (component s.ground id y).room (raw σ (s.given z₀)) := by
  let v := h.track.projection.view
  let e := h.before.usable k
  exact ⟨fun _ _ _ _ r w => e.typed r (v.maps r w),fun r w => e.small r (v.maps r w)⟩

def AtEnd (E : Base X) (i : Nat) (s : Booklet X)
    (z : Slip X) (y g : Obj X) (σ H : Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
    Arrow L E m → Here L ((component s.ground id y).room.to m) t →
      Has L ((raw σ (s.given z)) ∘ m) t → Has L (H ∘ m) t →
      EndsAt L i (s.to m) (z.to m) (act (g ∘ m) t)

theorem Stay.rows (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : SignsAt E i s (component s.ground id y).room H) (t : AtEnd E i s z₀ y g σ H) :
    ReceiptRow E i s (component s.ground id y) (raw (eval g) s.route)
      (indices i (component s.ground id y).room (Place.both i (raw σ (s.given z₀)) H))
      (raised i (component s.ground id y).room (Place.both i (raw σ (s.given z₀)) H))
      (fun r _ => z₀.note r) := by
  intro Y L m j r j₀
  let v := h.track.projection.dst.site
  let f := h.sign k
  obtain ⟨u,u'⟩ := ((f.meet d k).pull r).toKey (v.pull r) j₀
  obtain ⟨a,b⟩ := Able.split (f.fits r u) (d.fits r u) u'
  exact (h.pull r).pays (k.pull r) u a (t r u a b)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 向上合并各点的付款，在同一保守扩张上发出一张仍有登记码的名单。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

def denials (i : Nat) (s : Booklet X) (z : Slip X) (a : Field X)
    (π : Row X) (q : Obj X) : Row X :=
  reject i s.base a.room π (deck i s.width) (issue i s.width s.text z.note) q

def signs (i : Nat) (s : Booklet X) (z : Slip X) (σ H : Row X) :=
  Place.both i (raw σ (s.given z)) H

def Tickets (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (y g : Obj X) (σ H : Row X) (x u v q : Obj X) :=
  Receipted E i s (component s.ground id y) (raw (eval g) s.route)
    (indices i (component s.ground id y).room (signs i s z σ H))
    (raised i (component s.ground id y).room (signs i s z σ H))
    (fun r _ => z.note r) x u v q

theorem Stay.split (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : SignsAt E i s (component s.ground id y).room H)
    (t : AtEnd E i s z₀ y g σ H) :
    ∃ x u v q, Tickets E i s z₀ y g σ H x u v q := by
  let r := h.track.projection.dst.site
  let a := (h.sign k).meet d k
  let l := ((Atlas.stages k).roads (.refl E) h.age h.has).1
  exact buildBatch k h.age h.has (k.book.original.compose h.track.target.obeys.view)
    (a.pair r).total (a.indexed r k l) (h.rows k d t)

theorem Stay.spend (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : SignsAt E i s (component s.ground id y).room H)
    (t : AtEnd E i s z₀ y g σ H) (a : Tickets E i s z₀ y g σ H x u v q)
    (w₀ : Here E (component s.ground id x).room w)
    (p₀ : Has E (raw σ (s.given z₀)) (act u w)) (p₁ : Has E H (act u w))
    (b₀ : Has E (denials i s z₀ (component s.ground id x)
      (raw (eval u) (raw (eval g) s.route)) q) w) :
    Halt E (component s.ground id x).room w := by
  let z := h.sign k
  let e := Receipted.larger a
  let l := e.link.obeys.view.old w₀
  obtain ⟨j,j₀,l'⟩ := (z.meet d k).gather h.track.projection.dst.site l
    (Able.paired (z.fits (.refl E) l) (d.fits (.refl E) l) p₀ p₁)
  exact Receipted.useAt a k (k.book.original.compose h.track.target.obeys.view)
    (h.rows k d t) j₀ w₀ l' b₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 任一投影下，已登记的一个旧覆盖可以在新场的每个实际位置作局部检验。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

theorem inspect (p : Projection E i a d π) (t₀ : TermAt E t a.cases.ix)
    (w₀ : Here E d.room w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (d.room.to m) v →
      Way L (d.room.to m) (w ∘ m) v →
      Has L (right (a.cases.hits ∘ m) (t ∘ m)) (atW (π ∘ m) v) →
      Halt L (d.room.to m) v) :
    Halt E d.room w := by
  obtain ⟨j,j₀,u⟩ := p.passage (.refl E) t₀
  refine p.dst.dense (.refl E) j₀ w₀ (p.dst.site.dismiss (p.dst.quoted.fits j₀) w₀ ?_)
  intro Y L m v r v₀ g b
  exact h r v₀ g (u r v₀ b)

def follows (s : Booklet X) (t g : Obj X) :=
  raw (eval g) (right s.origin.cases.hits t)

theorem Stay.cost (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t₀ : TermAt E t s.origin.cases.ix) :
    SignsAt E i s (component s.ground id y).room (follows s t g) := by
  let l := h.track.target.obeys
  refine ⟨?_,fun r w => (Atlas.stages k).costs r (t₀.pull r) (l.view.maps r w)⟩
  intro Y L m w r w₀
  exact l.src.quoted.prices r (t₀.pull r) (l.view.maps r w₀)

theorem Stay.permanent (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : Projection E i (component s.ground id y) e π)
    (u : Ready E i (deck i s.width) q) :
    Fixed E e.room i (denials i s z₀ e (raw π (raw (eval g) s.route)) q) := by
  let l := k.book.original.compose h.track.target.obeys.view
  exact Registering.valid (l.compose d.view) k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt h.before.note) u

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 所有当前登记年龄上的检验付款合成后，用旧覆盖消去额外的命中条件。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

theorem AtEnd.pull (p : AtEnd E i s z₀ y g σ H) (r : Arrow L E m) :
    AtEnd L i (s.to m) (z₀.to m) (y ∘ m) (g ∘ m) (σ ∘ m) (H ∘ m) := by
  intro Z K n w l w₀ a b
  exact p (r.comp l) w₀ a b

theorem Stay.dismiss (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t₀ : TermAt E t s.origin.cases.ix) (p₀ : AtEnd E i s z₀ y g σ (follows s t g))
    (a : Tickets E i s z₀ y g σ (follows s t g) x u v q)
    (w₀ : Here E (component s.ground id x).room w)
    (e : Has E (raw σ (s.given z₀)) (act u w))
    (b : Has E (denials i s z₀ (component s.ground id x)
      (raw (eval u) (raw (eval g) s.route)) q) w) :
    Halt E (component s.ground id x).room w := by
  let l := (Receipted.larger a).link.obeys
  let α := h.track.projection.compose l
  let z := h.permanent k l (Receipted.choices a).typed
  refine inspect (h.track.target.obeys.compose l) t₀ w₀ ?_
  intro Y L m w' r w'₀ j u'
  exact (h.pull r).spend (k.pull r) ((h.cost k t₀).pull r) (p₀.pull r)
    (Receipted.pull a r) w'₀
    (h.before.persist r (α.view.maps r (w₀.pull r)) (α.view.maps r w'₀)
      (α.view.future r (w₀.pull r) w'₀ j) (e.pull r)) u'
    (z.move r (w₀.pull r) w'₀ j (b.pull r))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把共同名单在收录扩张上的拒绝换回经两步投影直达原域的拒绝。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

theorem Stay.adjust (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (d : Projection E i (component s.ground id y) e π)
    (e₀ : Ground E i e) (u : Ready E i (deck i s.width) q)
    (w₀ : Here E e.room w)
    (j : Has E (denials i s z₀ e (raw π (raw σ (s.view z₀))) q) w) :
    Has E (denials i s z₀ e (raw π (raw (eval g) s.route)) q) w := by
  let v := h.track.target.obeys.compose d
  let r := h.before.via.obeys.compose (h.track.projection.compose d)
  let l := k.book.original
  have a : Parallel E s.origin.room e.room (raw π (eval g)) (raw π (raw σ (eval z₀.via))) :=
    ⟨fun t z => h.track.sync.backward t (d.view.maps t z),
      fun t z => h.track.sync.forward t (d.view.maps t z)⟩
  let u₀ := k.baseOK.menuType.data
  exact restrictMenu (l.compose r.view) (OpenMap.identity e₀.toInOrder) e₀.name
    (l.compose v.view) (a.aim l v.view.maps r.view.maps) u₀
    (k.book.names.toBranches.issueAt h.before.note) u u (Includes.stay u₀ u) w₀ j

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 对任一旧覆盖，若每个登记现场上具有有效前件且命中覆盖的锚点均终止，则原收件点终止。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

def Closing (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (t : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {y g : Obj Y} {σ : Row Y},
    Arrow L E m → Stay L i (s.to m) (z.to m) y g σ →
      AtEnd L i (s.to m) (z.to m) y g σ (follows (s.to m) (t ∘ m) g)

theorem Warrant.inspect (p : Warrant E i s z₀) (k : Built E i s)
    (t₀ : TermAt E t s.origin.cases.ix) (l : Closing E i s z₀ t) : Ends E i s z₀ := by
  refine k.book.fromHere p.via.obeys p.note (p.fits k) p.persist ?_
  intro Y L m y f r y₀ y₁ z
  let h := (p.pull r).relay y₀ y₁ z.obeys
  let b := k.pull r
  have d : AtEnd L i (s.to m) (z₀.to m) y (relayed (z₀.to m) (eval f)) (eval f)
      (follows (s.to m) (t ∘ m) (relayed (z₀.to m) (eval f))) := l r h
  obtain ⟨x,u,v,q,a⟩ := h.split b (h.cost b (t₀.pull r)) d
  let e := Receipted.larger a
  let j := Receipted.choices a
  let f₀ := b.book.display.atSite (.refl L) (Receipted.typed a)
  refine ⟨_,_,_,_,Receipted.typed a,Receipted.kept a,e,j,?_⟩
  intro Z K n w o w₀ j₀ n₀
  exact (h.pull o).dismiss (b.pull o) (t₀.pull (r.comp o)) (AtEnd.pull d o)
    (Receipted.pull a o) w₀ j₀
    ((h.pull o).adjust (b.pull o) (e.link.obeys.pull o) (f₀.pull o)
      (j.typed.pull o) w₀ n₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 用实锚点的判断等式转移覆盖命中，不要求命中谓词对前进封闭。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

def ReachVia (E : Base X) (s : Booklet X) (c : Counter X) (x t : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (c.room.to m) v → Way L (c.room.to m) (x ∘ m) v →
      Has L (right (s.origin.cases.hits ∘ m) (t ∘ m)) (atW (c.home ∘ m) v) →
      Halt L (c.room.to m) v

theorem Counting.over (p : Counting E i s c) (x₀ : Here E c.room x)
    (t₀ : TermAt E t s.origin.cases.ix) (h : ReachVia E s c x t) :
    Halt E c.room x := by
  let k := p.table.known
  refine (p.finished x₀).mpr ((p.actual x₀).inspect k t₀ ?_)
  intro Y L m y g σ r l Z K n w b w₀ _ a
  let j := r.comp b
  let u := (l.pull b).track.target.obeys.view
  intro Y' L' n' z r₁ z₀ p₀ x₁
  exact (p.pull j).atAnchor (x₀.pull j) (t:=act (g ∘ n) w) (by
    intro Z' K' m' v r' v₀ q e
    let d := (p.pull j).pull r'
    let h₀ := d.table.known.book.home.quoted.fits (t₀.pull (j.comp r'))
    let eq := d.view.source.sameAt h₀ ((u.old w₀).pull r') (d.view.old v₀) e
    exact h (j.comp r') v₀ q ((a.pull r').byEq eq)) r₁ z₀ p₀ x₁

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 旧覆盖按锚点回拉成起始银行。统一签名后内场具有真实小位投影。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

def Counter.demands (c : Counter X) (s : Booklet X) : Cases X :=
  ⟨s.origin.cases.ix,fun r j w => s.origin.cases.hits r j (c.home r w)⟩

theorem Counting.bank (p : Counting E i s c) :
    Bank E i c.room (c.demands s) := by
  let d := p.table.known.book.home
  have a : Registry E i c.room (c.demands s) :=
    ⟨d.quoted.bearing,fun r t₀ z => d.quoted.prices r t₀ (p.view.maps r z)⟩
  refine ⟨p.site,a,?_⟩
  intro Y L m t x r t₀ x₀ h
  refine (p.pull r).over x₀ t₀ ?_
  intro Z K n v k v₀ l e
  exact (p.site.pull (r.comp k)).refute ((a.pull (r.comp k)).fits (t₀.pull k))
    (x₀.pull k) (h.pull k) v₀ l e

theorem Counting.projection (p : Counting E i s c) :
    ∃ b, Ground E i ⟨c.room,b⟩ ∧ Projection E i s.origin ⟨c.room,b⟩ c.home := by
  obtain ⟨b,d,v,a⟩ := p.bank.signed
  refine ⟨_,⟨d.order,p.coded,v⟩,p.table.known.book.home.toInOrder,d.order,p.view,?_⟩
  intro Y L m x r x₀
  obtain ⟨y,y₀,h⟩ := a r x₀
  exact ⟨_,y₀,fun k v₀ g => h k v₀ g⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end
