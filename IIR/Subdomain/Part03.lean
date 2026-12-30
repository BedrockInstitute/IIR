import IIR.Subdomain.Part02

set_option autoImplicit false

section
/-! 遍历所有已登记的小链接恰好捕捉开放投影上的实回答。 -/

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

theorem toReport (d₀ : Display E i d T b₀ l₀)
    (k : Form E W i) (l : TermAt E D (line W T))
    (p : ActiveHere E i M a π H T b₀ W D x) :
    everyAge i a b₀ D W (reportAt i M π H x) E id := by
  intro Y L m z g r z₀ u Z K n y v y₀ t
  let b := use (k.wk r) (d₀.form.wk r) (l.pull r) z₀
  rw [meaningMove]
  exact p (r.comp v) (b.pull v) ⟨_,z₀.pull v,(b.pull v).same⟩ (u.obeys.pull v) y₀ t

theorem Warrant.smallHere (u : Built E i s) (p : Warrant E i s z₀)
    (x₀ : TermAt E x (localNames i s.base)) :
    Say E i (fun L m => HereNow L i (s.to m) (z₀.to m) (x ∘ m)) := by
  let b := u.book
  let q := p.via.obeys.dst
  let h := localReport b.display q u.baseOK.small b.ages (Warrant.fits u p)
    (Warrant.source u p) x₀
  refine h.congr ?_
  intro Y L m r
  let a := u.pull r
  let v := a.book
  constructor
  · intro l Z K n t f y e t₀ t₁ z y₀ g
    exact fromReport v.display a.baseOK.small v.ages (p.persist.pull r)
      (Warrant.source a (p.pull r)) (x₀.pull r) l e t₀ t₁ z y₀ g
  · intro l Z K n t f e t₀ f₀
    exact toReport v.display a.baseOK.small v.ages l e t₀ f₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐实际候选定义相对否定、双否定。不要求所有候选有同一个生效年龄。 -/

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

def Declines (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (b : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y},
    Arrow L E m → Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    HereNow L i (s.to m) v (b ∘ m) → Ends L i (s.to m) v

def Insists (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (b : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y},
    Arrow L E m → Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    Declines L i (s.to m) v (b ∘ m) → Ends L i (s.to m) v

theorem Declines.pull (h : Declines E i s z₀ x) (r : Arrow L E m) :
    Declines L i (s.to m) (z₀.to m) (x ∘ m) := fun k => h (r.comp k)

theorem Insists.pull (h : Insists E i s z₀ x) (r : Arrow L E m) :
    Insists L i (s.to m) (z₀.to m) (x ∘ m) := fun k => h (r.comp k)

theorem Proceed.without (p : Warrant E i s z₀)
    (q : Warrant E i s z₁) (r : Proceed E i s z₀ z₁)
    (h : Declines E i s z₀ x) : Declines E i s z₁ x :=
  fun k a t => h k a (Proceed.chain (p.pull k) (q.pull k) a (r.pull k) t)

theorem Proceed.withTruth (p : Warrant E i s z₀)
    (q : Warrant E i s z₁) (r : Proceed E i s z₀ z₁)
    (h : Insists E i s z₀ x) : Insists E i s z₁ x :=
  fun k a t => h k a (Proceed.chain (p.pull k) (q.pull k) a (r.pull k) t)

theorem HereNow.entails (c₀ : Built E i s)
    (u : TermAt E x (localNames i s.base)) (v : HereNow E i s z₀ x) :
    Insists E i s z₀ x :=
  fun k a t h => h (.refl _) a (Proceed.stay a)
    (Proceed.live (c₀.pull k) t (u.pull k) (HereNow.pull v k))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 任意给定守卫的实读数在原层能统一写为一个小谓词。 -/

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

structure OnSite (E : Base X) (i : Nat) (s : Booklet X)
    (c : Counter X) (x : Obj X) (P : Row X) : Prop where
  fit : Fits E c.room i P
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (c.room.to m) v →
    (Has L (P ∘ m) v ↔ HereNow L i (s.to m) ((c.to m).entry v) (x ∘ m))

theorem OnSite.pull (h : OnSite E i s c x H) (r : Arrow L E m) :
    OnSite L i (s.to m) (c.to m) (x ∘ m) (H ∘ m) :=
  ⟨h.fit.pull r,fun k => h.read (r.comp k)⟩

def seenAt (i : Nat) (s : Booklet X) (c : Counter X) (x : Obj X) : TestAt X :=
  fun K m t => HereNow K i (s.to m) ((c.to m).entry t) (x ∘ m)

theorem Counting.express (p : Counting E i s c) (x₀ : TermAt E x (localNames i s.base)) :
    ∃ P, OnSite E i s c x P := by
  obtain ⟨f,k⟩ := describe (D:=seenAt i s c x) p.table.head (by
    intro Y L m y r y₀
    let hp := Warrant.smallHere (x:=x ∘ m) (p.table.known.pull r)
      ((p.pull r).actual y₀) (x₀.pull r)
    exact hp.congr (fun _ => .rfl))
  refine ⟨eval f,?_,fun r => k.read r⟩
  intro Y L m y r y₀
  exact use (p.site.points.wk r) (univ L i) (k.formed.pull r) y₀

theorem OnSite.notSeen (h : OnSite E i s c x H) (p : Counting E i s c)
    (x₀ : TermAt E x (localNames i s.base)) (u₀ : Here E c.room u) :
    Has E (no c.room H) u ↔ Declines E i s (c.entry u) x := by
  constructor
  · intro n₀ Y L m z r z₀ t a₀
    let d := p.pull r
    let l := u₀.pull r
    obtain ⟨v,v₀,o,_,e,e₁⟩ := d.dial l z₀ t
    let h₀ := p.table.known.pull r
    have a : HereNow L i (s.to m) ((c.to m).entry v) (x ∘ m) := Proceed.live h₀ e (x₀.pull r) a₀
    intro Z K o' w f k w₀ b t₀
    exact Proceed.pay h₀ (d.actual v₀) z₀ e₁ ((d.finished v₀).mp
      (d.site.refute (h.fit.pull r) l (n₀.pull r) v₀ o ((h.read r v₀).mpr a))) k w₀ b t₀
  · intro g
    refine p.site.dismiss h.fit u₀ ?_
    intro Y L m v k v₀ t a₀
    exact (p.stop.read k v₀).mpr
      (g k ((p.pull k).actual v₀) ((p.moving.read k (u₀.pull k) v₀).mp t)
        ((h.read k v₀).mp a₀))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 原场的一条实际守卫在内域的双否定读数，恰等于逐次开放续问的双否定。 -/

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

theorem OnSite.truth (h : OnSite E i s c x H) (p : Counting E i s c)
    (x₀ : TermAt E x (localNames i s.base)) (u₀ : Here E c.room u) :
    Has E (closedAt c.room H) u ↔ Insists E i s (c.entry u) x := by
  constructor
  · intro n₀ Y L m z r z₀ t a₀
    let d := p.pull r
    let l := u₀.pull r
    obtain ⟨v,v₀,o,_,e,e₁⟩ := d.dial l z₀ t
    let h₀ := p.table.known.pull r
    let k := (h.pull r).notSeen d (x₀.pull r) v₀
    have a : Declines L i (s.to m) ((c.to m).entry v) (x ∘ m) :=
      Proceed.without z₀ (d.actual v₀) e a₀
    intro Z K o' w f k' w₀ b t₀
    exact Proceed.pay h₀ (d.actual v₀) z₀ e₁ ((d.finished v₀).mp
      (d.site.refute ((p.site.fitsNo h.fit).pull r) l (n₀.pull r) v₀ o
        (k.mpr a))) k' w₀ b t₀
  · intro g
    refine p.site.dismiss (p.site.fitsNo h.fit) u₀ ?_
    intro Y L m v k v₀ t a₀
    exact (p.stop.read k v₀).mpr
      (g k ((p.pull k).actual v₀) ((p.moving.read k (u₀.pull k) v₀).mp t)
        (((h.pull k).notSeen (p.pull k) (x₀.pull k) v₀).mp a₀))

structure Forced (E : Base X) (i : Nat) (s : Booklet X)
    (c : Counter X) (x : Obj X) (P : Row X) : Prop where
  stable : Fixed E c.room i P
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (c.room.to m) v →
    (Has L (P ∘ m) v ↔ Insists L i (s.to m) ((c.to m).entry v) (x ∘ m))

theorem Counting.force (p : Counting E i s c) (x₀ : TermAt E x (localNames i s.base)) :
    ∃ P, Forced E i s c x P := by
  obtain ⟨H,t⟩ := p.express x₀
  refine ⟨closedAt c.room H,(p.site.stable t.fit).levelAt (Nat.max_self i),?_⟩
  intro Y L m v r v₀
  exact (t.pull r).truth (p.pull r) (x₀.pull r) v₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一驻地上各条件各领答复时，按登记宽度统一取得一次扩张和一份名单。 -/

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

def series (i : Nat) (s : Booklet X) (π : Row X) (H : Grid X) (f : Row X) : Rate X :=
  fun L m j => claim i (s.base.to m) (π ∘ m) (right (H ∘ m) j) (s.width ∘ m)
    (s.text ∘ m) (atW (f ∘ m) j) L id

structure ReadyAt (E : Base X) (i : Nat) (s : Booklet X)
    (a : Field X) (π H : Row X) (f : Obj X) : Prop where
  term : TermAt E f (line s.width s.width)
  fits : Fits E a.room i H
  moves : Travels E a.room H
  paid : last i s.base a π H s.token s.ground s.width s.kinds s.text s.date f E id

theorem readyAt (h₀ : Built E i s) (p : Warrant E i s z₀) (h : Ends E i s z₀) :
    ReadyAt E i s (s.atHome z₀) (s.view z₀) (s.given z₀) z₀.note :=
  ⟨p.note,Warrant.fits h₀ p,p.persist,h⟩

def ReceiptRow (E : Base X) (i : Nat) (s : Booklet X) (a : Field X) (π : Row X)
    (I : Obj X) (H : Grid X) (f : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
    ReadyAt L i (s.to m) (a.to m) (π ∘ m) (right (H ∘ m) j) (atW (f ∘ m) j)

theorem ReceiptRow.debts (h : ReceiptRow E i s a π I G σ) :
    DueEach E i a s.token s.ground s.width s.kinds s.date (printCard i s.width)
      (deck i s.width) I (series i s π G σ) := by
  intro Y L m j r j₀ Z K n y v u y₀ t p
  exact (h r j₀).paid u y₀ t p

theorem ReadyAt.refund (u : Built E i s) (v : View E i i s.base a.room π)
    (h : ReadyAt E i s a π H f) :
    Refund E i a (deck i s.width) (claim i s.base π H s.width s.text f) := by
  let l := (Registering.basis v u.baseOK.menuType.data
    (u.book.names.toBranches.issueAt h.term))
  intro Y L m b η x r b₀ p x₀ e
  exact l.refund h.fits h.moves r b₀ p x₀ e

theorem ReceiptRow.refundable (u : Built E i s) (v : View E i i s.base a.room π)
    (h : ReceiptRow E i s a π I G σ) :
    Reusable E i a (deck i s.width) I (series i s π G σ) := by
  intro Y L m j r j₀ Z K n b η x k b₀ z x₀ e
  exact ReadyAt.refund (a:=a.to m) (π:=π ∘ m) (u.pull r) (v.pull r) (h r j₀) k b₀ z x₀ e

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把名单在扩张后的任意位置逐项使用。合并时真实反射域也取得登记位。 -/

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

structure Receipted (E : Base X) (i : Nat) (s : Booklet X)
    (a : Field X) (π : Row X) (I : Obj X) (H : Grid X) (f : Row X)
    (y u v q : Obj X) : Prop where
  typed : TermAt E y s.token
  kept : Hull.Has E s.token s.width s.date y
  larger : Extend E i a (component s.ground id y) u v
  choices : Recorded E i s.width s.kinds (printCard i s.width) (deck i s.width) q
  holds : Wages E i (component s.ground id y) I (series i s π H f) (eval u) q

theorem buildBatch (c₀ : Built E i s) (w : TermAt E x s.token)
    (k : Hull.Has E s.token s.width s.date x)
    (v : View E i i s.base (component s.ground id x).room π)
    (t : Form E I i) (l : Internal E i s.width s.kinds I)
    (p : ReceiptRow E i s (component s.ground id x) π I G σ) :
    ∃ y f g q, Receipted E i s (component s.ground id x) π I G σ y f g q := by
  let j := c₀.book
  obtain ⟨y,f,g,q,y₀,y₁,v',u',e'⟩ := gathering j.display j.ages c₀.baseOK w k t l
    c₀.baseOK.menuType.data (DueEach.declare (ReceiptRow.debts p))
    (ReceiptRow.refundable c₀ v p) j.joint
  exact ⟨y,f,g,q,y₀,y₁,v',u',e'⟩

namespace Receipted
variable (j₀ : Receipted E i s a π I G σ y u v q)
include j₀

theorem pull (r : Arrow L E m) :
    Receipted L i (s.to m) (a.to m) (π ∘ m) (I ∘ m) (G ∘ m) (σ ∘ m)
      (y ∘ m) (u ∘ m) (v ∘ m) (q ∘ m) := by
  obtain ⟨_,t,p⟩ := j₀.kept
  exact ⟨j₀.typed.pull r,⟨_,t.pull r,p.pull r⟩,j₀.larger.pull r,j₀.choices.pull r,
    fun h => j₀.holds (r.comp h)⟩

theorem useAt (c₀ : Built E i s) (l : View E i i s.base a.room π)
    (p : ReceiptRow E i s a π I G σ) (t₀ : TermAt E t I)
    (w₀ : Here E (component s.ground id y).room w) (h : Has E (right G t) (act u w))
    (k : Has E (reject i s.base (component s.ground id y).room
        (raw (eval u) π) (deck i s.width) (issue i s.width s.text (atW σ t)) q) w) :
    Halt E (component s.ground id y).room w := by
  let d := c₀.book.display.atSite (.refl E) j₀.typed
  exact localAnswer (ReadyAt.refund c₀ l (p (.refl E) t₀)) c₀.baseOK.menuType.data
    d j₀.larger.link.obeys j₀.choices.typed (j₀.holds (.refl E) t₀) (.refl E) w₀ h k

end Receipted
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在同一驻地上，把实际满足逐点登记的条件编译为原层程序。反向取值给逐位置的判断相等。 -/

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

structure Usable (E : Base X) (i : Nat) (s : Booklet X) (N : Room X)
    (H : Row X) : Prop where
  typed : Fits E N i H
  climbs : Travels E N H
  small : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
    Arrow L E m → Here L (N.to m) t →
      Internal L i (s.width ∘ m) (s.kinds ∘ m) (atW (H ∘ m) t)

theorem Warrant.usable (k : Built E i s) (u : Warrant E i s z₀) :
    Usable E i s (s.atHome z₀).room (s.given z₀) := by
  refine ⟨Warrant.fits k u,u.persist,?_⟩
  intro Y L m t r t₀
  let z := use (u.via.obeys.dst.site.points.wk r) (k.baseOK.small.wk r) (u.test.pull r) t₀
  exact ⟨_,z,((Warrant.fits k u) r t₀).same⟩

def decodeAt (s : Booklet X) (f : Obj X) := raw (eval f) (eval s.kinds)

structure Evaluates (E : Base X) (i : Nat) (s : Booklet X) (N : Room X)
    (H : Row X) (f : Obj X) : Prop where
  program : TermAt E f (line N.pt s.width)
  gives : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
    Arrow L E m → Here L (N.to m) t →
      Same L (atW (decodeAt s f ∘ m) t) (atW (H ∘ m) t) i

theorem Usable.compile (u : Usable E i s N H) (k : Built E i s) (d : Site E i N) :
    ∃ f, Evaluates E i s N H f := by
  let h := d.points
  obtain ⟨g,g₀,c₀⟩ := u.small h.drop h.var
  let a := k.baseOK
  let v := funLam h a.small g₀
  refine ⟨_,v,?_⟩
  intro Y L m t r t₀
  let w := a.pull r
  let q := Script.beta (h.wk r) ((a.small.wk h.drop).wk (r.pair h))
    (g₀.pull (r.pair h)) t₀
  exact (arrowEq w.small (univ L i) w.read.same
    (use (h.wk r) w.small (v.pull r) t₀) q).thenEq (c₀.pull (Mahlo.along r h t₀))

theorem Evaluates.adapt (u : Evaluates E i s N H f) (h : Travels E N H) :
    Travels E N (decodeAt s f) := by
  intro Y L m v w r v₀ w₀ l p
  exact (h r v₀ w₀ l (p.byEq (u.gives r v₀))).byEq (u.gives r w₀).rev

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 小位置可以在指定后继驻地补上更强条件。正条件与程序的读数只需逐处等价。 -/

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

def placed (y g v f u : Obj X) : Slip X := ⟨y,g,v,f,u⟩

structure InForm (E : Base X) (i : Nat) (s : Booklet X) (y g v u : Obj X)
    (H : Row X) : Prop where
  date : TermAt E y s.token
  seen : Hull.Has E s.token s.width s.date y
  site : Link E i s.origin (component s.ground id y) g
  anchor : Here E s.origin.room v
  note : TermAt E u (line s.width s.width)
  active : Usable E i s (component s.ground id y).room H
  arises : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
    Arrow L E m → Here L ((component s.ground id y).room.to m) w →
    Has L (H ∘ m) w → Way L (s.origin.room.to m) (v ∘ m) (act (g ∘ m) w)

theorem InForm.compile (p : InForm E i s y g v u H)
    (l : Evaluates E i s (component s.ground id y).room H f) :
    Warrant E i s (placed y g v f u) := by
  refine ⟨p.date,p.seen,p.site,p.anchor,l.program,p.note,l.adapt p.active.climbs,?_⟩
  intro Y L m t r t₀ h
  exact p.arises r t₀ (h.byEq (l.gives r t₀))

theorem InForm.shorten (p : InForm E i s y g v u H)
    (k : Built E i s)
    (l : Evaluates E i s (component s.ground id y).room H f)
    (h : Ends E i s (placed y g v f u)) :
    ReadyAt E i s (component s.ground id y) (raw (eval g) s.route) H u := by
  let t := p.compile l
  refine ⟨p.note,p.active.typed,p.active.climbs,?_⟩
  intro Y L m x q a b e w
  exact k.book.follows (.unit p.site) p.note p.note (Warrant.fits k t) t.persist
    p.active.typed p.active.climbs (fun r x₀ j => j.byEq (l.gives r x₀).rev)
    Expands.stay h a b e w

theorem InForm.useAt (p : InForm E i s y g v u H) (k : Built E i s)
    (h : ∀ {f}, Evaluates E i s (component s.ground id y).room H f →
      Warrant E i s (placed y g v f u) → Ends E i s (placed y g v f u)) :
    ReadyAt E i s (component s.ground id y) (raw (eval g) s.route) H u := by
  obtain ⟨_,v⟩ := p.active.compile k p.site.obeys.dst.site
  exact p.shorten k v (h v (p.compile v))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 任意已登记后继年龄均可以原场实在投影定位。新锚点采用该后继投影中的实际值。 -/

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

structure Stay (E : Base X) (i : Nat) (s : Booklet X)
    (z : Slip X) (y g : Obj X) (σ : Row X) : Prop where
  before : Warrant E i s z
  age : TermAt E y s.token
  has : Hull.Has E s.token s.width s.date y
  track : Ride E i s.origin (s.atHome z) (component s.ground id y) z.via g σ

theorem Stay.pull (h : Stay E i s z₀ y g σ) (r : Arrow L E m) :
    Stay L i (s.to m) (z₀.to m) (y ∘ m) (g ∘ m) (σ ∘ m) := by
  obtain ⟨_,k,j⟩ := h.has
  exact ⟨h.before.pull r,h.age.pull r,⟨_,k.pull r,j.pull r⟩,h.track.pull r⟩

def relayed (z : Slip X) (σ : Row X) := graph (raw σ (eval z.via))

theorem Warrant.relay (p : Warrant E i s z₀)
    (y₀ : TermAt E y s.token) (y₁ : Hull.Has E s.token s.width s.date y)
    (k : Projection E i (s.atHome z₀) (component s.ground id y) σ) :
    Stay E i s z₀ y (relayed z₀ σ) σ := by
  let j := p.via.obeys.compose k
  refine ⟨p,y₀,y₁,p.via,j.asLink,k,?_⟩
  exact eqPass j.src.site j.view.maps j.asLink.obeys.view.maps
    (EqualMap.rev (expandGraph j.src.site j.dst.site j.view.maps))

theorem Stay.raise (h : Stay E i s z₀ y g σ) (t₀ : Here E (component s.ground id y).room t)
    (p : Has E (s.given z₀) (atW σ t)) :
    Way E s.origin.room z₀.anchor (act g t) := by
  let v := h.track.target.obeys.view
  let r := h.track.projection.view
  let u := h.before.via.obeys.view
  exact v.source.chain (.refl E) h.before.anchor (u.old (r.old t₀)) (v.old t₀)
    (h.before.valid (.refl E) (r.old t₀) p) (h.track.sync.forward (.refl E) t₀)

theorem Stay.focus (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (t₀ : Here E (component s.ground id y).room t) :
    InForm E i s y g (act g t) z₀.note (right (component s.ground id y).room.rel t) := by
  let v := h.track.target.obeys.view
  refine ⟨h.age,h.has,h.track.target,v.old t₀,h.before.note,
    ⟨v.target.paths t₀,?_,?_⟩,?_⟩
  · intro Y L m u w r u₀ w₀ p q
    exact v.target.chain r (t₀.pull r) u₀ w₀ q p
  · intro Y L m u r u₀
    exact ((Atlas.stages k).roads r (h.age.pull r) (h.pull r).has).2 (t₀.pull r) u₀
  · intro Y L m w r w₀
    exact v.future r (t₀.pull r) w₀

end Dates
end Survey
end Place

end IIR.Mahlo

end
