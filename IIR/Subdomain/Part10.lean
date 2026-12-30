import IIR.Subdomain.Part09

set_option autoImplicit false

section
/-! 登记的守卫若在所有回投上实际读取旧域某个小真值，称它显露该真值。 -/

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

structure Spark (E : Base X) (i : Nat) (s : Booklet X) (P : Row X) : Prop where
  held : Fixed E s.base i P
  cost : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (s.base.to m) u → Internal L i (s.width ∘ m) (s.kinds ∘ m) (atW (P ∘ m) u)

theorem Spark.pull (a : Spark E i s P₀) (r : Arrow L E m) :
    Spark L i (s.to m) (P₀ ∘ m) :=
  ⟨a.held.pull r,fun t => a.cost (r.comp t)⟩

structure Exposes (E : Base X) (i : Nat) (s : Booklet X)
    (P : Row X) (x : Obj X) : Prop extends Spark E i s P where
  typed : TermAt E x (localNames i s.base)
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {w : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π → Here L N w →
      (Has L (meaning i (s.base.to m) N π (x ∘ m)) w ↔
        Has L (reading N π (P ∘ m)) w)

theorem Exposes.pull (a : Exposes E i s P₀ x) (r : Arrow L E m) :
    Exposes L i (s.to m) (P₀ ∘ m) (x ∘ m) :=
  ⟨a.toSpark.pull r,a.typed.pull r,fun t => a.reads (r.comp t)⟩

def Revealed (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
    Arrow L E m → Here L (c.room.to m) w →
    (Insists L i (s.to m) ((c.to m).entry w) (x ∘ m) ↔
      Has L (meaning i (s.base.to m) (c.room.to m)
        (raw (c.home ∘ m) (s.route ∘ m)) (x ∘ m)) w)

theorem Revealed.pull (h : Revealed E i s c x) (r : Arrow L E m) :
    Revealed L i (s.to m) (c.to m) (x ∘ m) := fun t => h (r.comp t)

def flame (s : Booklet X) (g : Obj X) (P : Row X) :=
  raw (eval g) (raw s.route P)

theorem Stay.ignite (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (l : Spark E i s P₀) : SignsAt E i s (component s.ground id y).room (flame s g P₀) := by
  let a := k.book.original.compose h.track.target.obeys.view
  exact ⟨a.form l.held.typed,fun r t => l.cost r (a.maps r t)⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 旧点的真值沿锚点前进给出内场的每项真实应答。 -/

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

theorem Exposes.trigger (a : Exposes E i s P₀ x) (k : Built E i s)
    (p : Warrant E i s z₀) (u : Has E (raw s.route P₀) z₀.anchor) :
    HereNow E i s z₀ x := by
  let h := k.book.original
  intro Y L m y π w r _ _ d w₀ j
  let g := (Warrant.source k p).pull r
  let l := d.view.old w₀
  let v := g.compose d.view
  let t := p.valid r l j
  exact (a.reads r v w₀).mpr (v.inject (a.held.pull r) w₀
    (a.held.move r (h.maps r (p.anchor.pull r)) (v.old w₀)
      (h.future r (p.anchor.pull r) (p.via.obeys.view.maps r l) t) (u.pull r)))

theorem Exposes.rise (a : Exposes E i s P₀ x) (p : Counting E i s c)
    (w₀ : Here E c.room w)
    (h : Has E (meaning i s.base c.room (raw c.home s.route) x) w) :
    Insists E i s (c.entry w) x := by
  let k := p.table.known
  let v := k.book.original.compose p.view
  obtain ⟨_,d⟩ := p.force a.typed
  intro Z K n z t z₀ e f
  refine (d.read (.refl E) w₀).mp
    (v.access a.held.typed w₀ ((a.reads (.refl E) v w₀).mp h) d.stable ?_) t z₀ e f
  intro Y L m y r y₀ _ b
  exact (d.read r y₀).mpr (HereNow.entails (k.pull r) (a.typed.pull r)
    ((a.pull r).trigger (k.pull r) ((p.pull r).actual y₀) b))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把内场所有后继对旧真值的拒绝，移到实位置上的每一个新锚点。 -/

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

def Excludes (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (P : Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y}, Arrow L E m →
    Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    Has L ((raw s.route P) ∘ m) v.anchor → Ends L i (s.to m) v

theorem Excludes.pull (p : Excludes E i s z₀ P₀) (r : Arrow L E m) :
    Excludes L i (s.to m) (z₀.to m) (P₀ ∘ m) := fun t => p (r.comp t)

theorem Excludes.future (h : Excludes E i s z₀ P₀)
    (p : Warrant E i s z₀) (q : Warrant E i s z₁) (e : Proceed E i s z₀ z₁) :
    Excludes E i s z₁ P₀ :=
  fun r t b => h r t (Proceed.chain (p.pull r) (q.pull r) t (e.pull r) b)

theorem Excludes.onStay (h : Excludes E i s z₀ P₀)
    (k : Built E i s) (p : Spark E i s P₀) (b : Stay E i s z₀ y g σ) :
    AtEnd E i s z₀ y g σ (flame s g P₀) := by
  intro Y L m t r t₀ _ d Z K n z r' v u e
  let j := r.comp r'
  let q := k.book.original.pull j
  let w := b.track.target.obeys.view.maps r t₀
  let a := q.target.sameAt (q.form (p.held.typed.pull j))
    (w.pull r') v.anchor e
  intro Z' K' n' z' f r₁ s₁ k₁ t₁
  exact h j v u ((d.pull r').byEq a) r₁ s₁ k₁ t₁

theorem Counting.excludes (p : Counting E i s c) (x₀ : Here E c.room x)
    (u : Spark E i s P₀)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (c.room.to m) v → Way L (c.room.to m) (x ∘ m) v →
      Has L ((raw s.route P₀) ∘ m) (atW (c.home ∘ m) v) → Halt L (c.room.to m) v) :
    Excludes E i s (c.entry x) P₀ := by
  let d := p.table.known.book.original.form u.held.typed
  intro Y L m z r v a b
  exact (p.pull r).atAnchor (x₀.pull r) (t:=z.anchor) (by
    intro Z K n w r₁ w₀ j e
    let s₀ := (p.view.source.pull (r.comp r₁)).sameAt (d.pull (r.comp r₁))
      (v.anchor.pull r₁) (p.view.maps (r.comp r₁) w₀) e
    exact h (r.comp r₁) w₀ j ((b.pull r₁).byEq s₀)) (.refl L) v a v.anchor.same

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 实登记日期处的所有排除，先把真值的可用点收成一张名单，继而读回原基点。 -/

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

theorem Stay.quench (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (a₀ : Exposes E i s P₀ t) (b₀ : HereNow E i s z₀ t)
    (p₀ : AtEnd E i s z₀ y g σ (flame s g P₀))
    (a : Tickets E i s z₀ y g σ (flame s g P₀) x u v q)
    (w₀ : Here E (component s.ground id x).room w)
    (e : Has E (raw σ (s.given z₀)) (act u w))
    (b : Has E (denials i s z₀ (component s.ground id x)
      (raw (eval u) (raw (eval g) s.route)) q) w) :
    Halt E (component s.ground id x).room w := by
  let l := (Receipted.larger a).link.obeys
  let α := h.track.projection.compose l
  let z := h.permanent k l (Receipted.choices a).typed
  let r := (k.book.original.compose h.track.target.obeys.view).compose l.view
  have d := (h.compare k l a₀.typed w₀).mp
    (b₀ (.refl E) (Receipted.typed a) (Receipted.kept a) α w₀ e)
  refine r.run a₀.held.typed w₀ ((a₀.reads (.refl E) r w₀).mp d) ?_
  intro Y L m w' r' w'₀ j u'

  exact (h.pull r').spend (k.pull r') ((h.ignite k a₀.toSpark).pull r') (AtEnd.pull p₀ r')
    (Receipted.pull a r') w'₀
    (h.before.persist r' (α.view.maps r' (w₀.pull r')) (α.view.maps r' w'₀)
      (α.view.future r' (w₀.pull r') w'₀ j) (e.pull r')) u'
    (z.move r' (w₀.pull r') w'₀ j (b.pull r'))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 实到的单支撑就足以取名单，无须先决定哪些位置可用。 -/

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

theorem Excludes.consume (l : Excludes E i s z₀ P₀) (k : Built E i s)
    (p : Warrant E i s z₀) (t₀ : Exposes E i s P₀ t)
    (j₁ : HereNow E i s z₀ t) : Ends E i s z₀ := by
  refine k.book.fromHere p.via.obeys p.note (p.fits k) p.persist ?_
  intro Y L m y f r y₀ y₁ z
  let h := (p.pull r).relay y₀ y₁ z.obeys
  let b := k.pull r
  let u₀ := t₀.pull r
  have d : AtEnd L i (s.to m) (z₀.to m) y (relayed (z₀.to m) (eval f)) (eval f)
      (flame (s.to m) (relayed (z₀.to m) (eval f)) (P₀ ∘ m)) :=
    Excludes.onStay (l.pull r) b u₀.toSpark h
  obtain ⟨x,u,v,q,a⟩ := h.split b (h.ignite b u₀.toSpark) d

  let e := Receipted.larger a
  let j := Receipted.choices a
  let f₀ := b.book.display.atSite (.refl L) (Receipted.typed a)
  refine ⟨_,_,_,_,Receipted.typed a,Receipted.kept a,e,j,?_⟩
  intro Z K n w o w₀ j₀ n₀
  exact (h.pull o).quench (b.pull o) (t₀.pull (r.comp o)) (HereNow.pull j₁ (r.comp o))
    (AtEnd.pull d o) (Receipted.pull a o) w₀ j₀
    ((h.pull o).adjust (b.pull o) (e.link.obeys.pull o) (f₀.pull o)
      (j.typed.pull o) w₀ n₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 一个已注册的小原子在内场的真值恰为沿锚点复投后的读数。 -/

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

theorem Exposes.lower (a : Exposes E i s P₀ x) (p : Counting E i s c)
    (w₀ : Here E c.room w)
    (h : Insists E i s (c.entry w) x) :
    Has E (meaning i s.base c.room (raw c.home s.route) x) w := by
  let k := p.table.known
  let v := k.book.original.compose p.view
  refine (a.reads (.refl E) v w₀).mpr ?_
  refine p.site.dismiss (p.site.fitsNo (v.form a.held.typed)) w₀ ?_
  intro Y L m y r y₀ j d
  let b := p.pull r
  have ne : Excludes L i (s.to m) ((c.to m).entry y) (P₀ ∘ m) := by
    refine b.excludes y₀ (a.toSpark.pull r) ?_

    intro Z K n v' r' u₀ t e
    exact (b.site.pull r').refute ((v.form a.held.typed).pull (r.comp r'))
      (y₀.pull r') (d.pull r') u₀ t e
  refine (b.finished y₀).mpr (h r (b.actual y₀)
    ((p.moving.read r (w₀.pull r) y₀).mp j) ?_)
  intro Z K n z r' z₁ j' t
  intro Z' K' n' z' f r₁ s₁ k₁ t₁
  exact Excludes.consume (Excludes.future (ne.pull r') ((b.actual y₀).pull r') z₁ j')
    (k.pull (r.comp r')) z₁ (a.pull (r.comp r')) t r₁ s₁ k₁ t₁

theorem Exposes.result (a : Exposes E i s P₀ x) (p : Counting E i s c) :
    Revealed E i s c x :=
  fun r w => ⟨(a.pull r).lower (p.pull r) w,(a.pull r).rise (p.pull r) w⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在内场原子位置上落实具体的对象语法与读取式。 -/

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

def leaf (i : Nat) (M : Room X) (u : Obj X) :=
  Guard.atomic i (family i M.pt) (bright i) u

theorem leafMove (i : Nat) (M : Room X) (u : Obj X) (m : Y → X) :
    leaf i M u ∘ m = leaf i (M.to m) (u ∘ m) := by
  unfold leaf Guard.atomic
  rw [Guard.negateMove,Guard.counterMove]
  rfl

theorem leafTyped (p : Site E i M) (u₀ : TermAt E u (family i M.pt)) :
    TermAt E (leaf i M u) (localNames i M) :=
  Guard.atomAt (localWords p).syntaxTy (alwaysOn p).typed u₀

theorem leafFrom (k : Built E i s) (u₀ : TermAt E u (family i s.base.pt))
    (h : Spark E i s (right (words s.base) u)) :
    Exposes E i s (right (words s.base) u) (leaf i s.base u) := by
  refine ⟨h,leafTyped k.book.original.source u₀,?_⟩
  intro Y L m N π w r v w₀
  rw [leafMove]
  exact Guard.atom (Guard.along v) (Guard.litAlong v) (u₀.pull r) w₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 每个已登记的实际守卫节点，在合法分枝上都提供可搬运的原子。 -/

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

def horn (i : Nat) (M : Room X) (x j : Obj X) :=
  act (gate i (family i M.pt) x) j

def horns (i : Nat) (M : Room X) (x : Obj X) :=
  Ix i (family i M.pt) x

def twig (i : Nat) (M : Room X) (x j : Obj X) :=
  act (child i (family i M.pt) x) j

theorem Clause.horns (h : Clause E i s x) (k : Built E i s) :
    Form E (Dates.horns i s.base x) i ∧ Internal E i s.width s.kinds (Dates.horns i s.base x) :=
  ⟨VTree.size (localWords k.book.original.source).syntaxTy h.typed,
    ((Atlas.parts k) (.refl E) h.typed h.code).1⟩

theorem Clause.twigs (h : Clause E i s x) (k : Built E i s)
    (t₀ : TermAt E t (Dates.horns i s.base x)) : Clause E i s (twig i s.base x t) := by
  let b := (localWords k.book.original.source).syntaxTy
  exact ⟨use (h.horns k).1 (names b) (children b h.typed) t₀,
    (((Atlas.parts k) (.refl E) h.typed h.code).2 t₀).1⟩

theorem Clause.spark (h : Clause E i s x) (k : Built E i s)
    (t₀ : TermAt E t (Dates.horns i s.base x)) :
    Exposes E i s (right (words s.base) (horn i s.base x t))
      (leaf i s.base (horn i s.base x t)) := by
  let b := (localWords k.book.original.source).syntaxTy
  let d := use (h.horns k).1 b (gates b h.typed) t₀
  refine leafFrom k d ⟨(localWords k.book.original.source).light (.refl E) d,?_⟩
  intro Y L m v r v₀
  exact (((Atlas.parts k) r (h.typed.pull r) (h.pull r).code).2 (t₀.pull r)).2 v₀

theorem Clause.leafReads (h : Clause E i s x) (p : Counting E i s c)
    (t₀ : TermAt E t (Dates.horns i s.base x)) :
    Revealed E i s c (leaf i s.base (horn i s.base x t)) :=
  (h.spark p.table.known t₀).result p

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 额外登记每个已收守卫的逐分枝原子，参数仍限于已收节点的真实宽度。 -/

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

def duel (i : Nat) (M : Room X) (u v : Obj X) :=
  Guard.conjoin i (family i M.pt) (bright i) u v

def flare (i : Nat) (M : Room X) (x t : Obj X) :=
  duel i M (leaf i M (horn i M x t)) (twig i M x t)

theorem duelMove (i : Nat) (M : Room X) (u v : Obj X) (m : Y → X) :
    duel i M u v ∘ m = duel i (M.to m) (u ∘ m) (v ∘ m) :=
  Guard.conjoinMove i (family i M.pt) (bright i) u v m

theorem flareMove (i : Nat) (M : Room X) (x t : Obj X) (m : Y → X) :
    flare i M x t ∘ m = flare i (M.to m) (x ∘ m) (t ∘ m) := by
  unfold flare
  rw [duelMove,leafMove]
  rfl

def Lamps (E : Base X) (i : Nat) (M : Room X) (W C : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (localNames i (M.to m)) →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) x →
    ∀ {u}, TermAt L u (horns i (M.to m) x) →
      Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m)
        (leaf i (M.to m) (horn i (M.to m) x u)) ∧
      Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m)
        (flare i (M.to m) x u)

theorem Lamps.pull (h : Lamps E i M W C) (r : Arrow L E m) :
    Lamps L i (M.to m) (W ∘ m) (C ∘ m) := fun t => h (r.comp t)

theorem Clause.lamp (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (Dates.horns i s.base x)) :
    Clause E i s (leaf i s.base (horn i s.base x t)) :=
  ⟨(h.spark k t₀).typed,(v (.refl E) h.typed h.code t₀).1⟩

theorem Slots.lamps (p : Slots E i O (localNames i M) T B A C D)
    (s : Site E i M) :
    Code E i O (fun L m W y => Lamps L i (M.to m) W (answers (C ∘ m) y)) := by
  obtain ⟨_,h⟩ := p.entry
  let a := famTy s.points
  let r := h.target.drop
  let b := VTree.size (a.wk r) h.target.var
  let d := r.comp b.drop
  let z := use (b.wk b.drop) (a.wk d)
    ((VTree.gates (a.wk r) h.target.var).pull b.drop) b.var
  let u := leafTyped (s.pull d) z
  let z' := use (b.wk b.drop) (h.target.wk d)
    ((VTree.children (a.wk r) h.target.var).pull b.drop) b.var
  let k := Guard.conjoinAt (localWords (s.pull d)) u z' (alwaysOn (s.pull d)).typed
  let t := Code.prev h (Code.input (h.big.wk r) b
    (Code.both (h.big.wk d) (Code.birth (h.pull d) u) (Code.birth (h.pull d) k)))
  refine t.deduce ?_
  intro Y L m W y _ _ e Z K n x f x₀ x₁ u₀ j
  have w := e f x₀ x₁ j
  rw [leafMove,Guard.conjoinMove,leafMove] at w
  exact w

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在与候选名、既有问题同一个小域上登记逐分枝原子，保留追加规则的接口。 -/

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

abbrev Supplement (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Obj Y → Obj Y → Prop

def Supply (E : Base X) (i : Nat) (M : Room X) (p : Supplement X) : Prop :=
  ∀ {O T B A C D : Obj X}, Slots E i O (localNames i M) T B A C D →
    Code E i O (fun L m W y =>
      p L m W (answers (B ∘ m) y) (answers (A ∘ m) y) (answers (C ∘ m) y))

theorem makeAtlasWith (s : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (k : Inputs E i M f g u y)
    (j : Supplement X) (l₁ : Supply E i M j) :
    ∃ T b o W B A C D, Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t ∧
      Lamps E i M W C ∧ j E id W B A C := by
  obtain ⟨T,b,o,h⟩ := display s.toInOrder
  obtain ⟨_,l,_⟩ := h.embed (.refl _) s (.unit s.toInOrder)
  let d := (localWords v.source).syntaxTy
  obtain ⟨O,B,A,C,D,p⟩ := Slots.allocate (names d) h.form (emptyAt d) l

  obtain ⟨_,a₀⟩ := p.branch
  obtain ⟨_,j⟩ := p.title
  let z := Code.both p.output (p.atlas h s v r)
    (Code.both p.output (p.load k) (Code.both p.output (Code.record a₀ j p₀)
      (Code.both p.output (p.lamps v.source) (l₁ p))))
  obtain ⟨_,_,_,e⟩ := z.derive p.output
  exact ⟨_,_,_,_,_,_,_,_,e (.refl _)⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end
