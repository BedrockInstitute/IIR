import IIR.Subdomain.Part08

set_option autoImplicit false

section
/-! 把共同名单的全部回答同时读回为一条登记守卫。后来的任意实投影可用该答案。 -/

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

theorem Fulfilled.all (b : Fulfilled E i s z₀ a σ I H q)
    (k : Built E i s) (p : Warrant E i s z₀) (h : TypedRows E s I H)
    (t : Form E I i) (m₀ : Internal E i s.width s.kinds I)
    (l : Projection E i (s.atHome z₀) a σ) (r : Listed E i s q) :
    Through E i s z₀ a σ q (tallied i s I H q) := by
  intro Y L m d π w e d₀ j w₀ u c
  let v := ((Warrant.source k p).pull e).compose ((l.pull e).compose j).view
  unfold sent
  rw [tallyMove]
  refine ((r.pull e).bound (k.pull e) (t.wk e) (m₀.pull e) (TypedRows.pull h e) |>.read v w₀).mpr ?_
  intro Z K n x y x₀
  let f₀ := e.comp y
  have c' : Has K (absent i (s.to m) (z₀.to m) d (raw π (σ ∘ m)) (q ∘ m) ∘ n)
      (w ∘ n) := c.pull y
  rw [absentMove] at c'
  exact ((r.pull f₀).readBack (k.pull f₀) (t.wk f₀) (m₀.pull f₀) (TypedRows.pull h f₀)
    x₀ (v.pull y) (w₀.pull y)).mpr
      (b f₀ (d₀.pull y) (j.pull y) (w₀.pull y) (u.pull y) c' x₀)

theorem Questions.bill (h : Questions E i s z₀ I H) (k : Built E i s)
    (c : Alternatives E i s u) (p : Warrant E i s z₀)
    (t : Form E I i) (z : Internal E i s.width s.kinds I)
    (a₀ : Landing E i s y)
    (l : Projection E i (s.atHome z₀) (component s.ground id y) σ) :
    ∃ q, Listed E i s q ∧ Gain E i s z₀ (component s.ground id y) σ (tallied i s I H q) := by
  obtain ⟨v,θ,β,q,b,x⟩ := Questions.resolve h k c p t z a₀ l
  exact ⟨_,b.list,_,_,_,_,b,Fulfilled.all x k p (Questions.typed h) t z
    (l.compose b.toAge.down) b.list⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内场上的相对收集。只在实际到达后、给出全部挑战成功的前提下选择共同答案。 -/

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

def NoList (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I : Obj X) (H : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : Obj Y},
    Arrow L E m → Listed L i (s.to m) q →
    Declines L i (s.to m) (z.to m) (tallied i (s.to m) (I ∘ m) (H ∘ m) q)

theorem Questions.under (h : Questions E i s z₀ I H) (p : Warrant E i s z₀)
    (q : Warrant E i s z₁) (j : Proceed E i s z₀ z₁) :
    Questions E i s z₁ I H := by
  intro Y L m x r x₀
  obtain ⟨l,g⟩ := h r x₀
  refine ⟨l,?_⟩
  intro Z K n v b v₀ d w
  exact g b v₀ (Proceed.chain (p.pull (r.comp b)) (q.pull (r.comp b)) v₀ (j.pull (r.comp b)) d) w

theorem Questions.blocked (h : Questions E i s z₀ I H) (k : Built E i s)
    (c : Alternatives E i s u) (p : Warrant E i s z₀)
    (t : Form E I i) (z : Internal E i s.width s.kinds I) (d : NoList E i s z₀ I H) :
    Ends E i s z₀ := by
  intro Y L m x f j x₀ x₁ l
  refine p.finish k ?_ j x₀ x₁ l
  intro Z K n y σ r y₀ b
  obtain ⟨q,q₀,w⟩ := Questions.bill (Questions.pull h r) (k.pull r) (c.pull r)
    (p.pull r) (t.wk r) (z.pull r) y₀ b
  let a := q₀.bound (k.pull r) (t.wk r) (z.pull r) (TypedRows.pull (Questions.typed h) r)
  exact w.reclaim (k.pull r) (p.pull r) (a.aggregate (k.pull r)) b (d r q₀)

def Collected (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I : Obj X) (H : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y}, Arrow L E m →
    Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    NoList L i (s.to m) v (I ∘ m) (H ∘ m) → Ends L i (s.to m) v

theorem Questions.collect (h : Questions E i s z₀ I H) (k : Built E i s)
    (c : Alternatives E i s u) (p : Warrant E i s z₀)
    (t : Form E I i) (z : Internal E i s.width s.kinds I) :
    Collected E i s z₀ I H :=
  fun r v b => Questions.blocked (Questions.under (Questions.pull h r) (p.pull r) v b)
    (k.pull r) (c.pull r) v (t.wk r) (z.pull r)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 以登记的原基座本身作首个实际日期，再取向下链路。 -/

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

structure Initial (E : Base X) (i : Nat) (s : Booklet X) (y g : Obj X) : Prop where
  landed : Landing E i s y
  site : Link E i s.origin (component s.ground id y) g
  keep : View E i i (component s.ground id y).room s.origin.room unitRow
  back : EqualMap E s.origin.room s.origin.room (eval g) unitRow

theorem Initial.pull (a : Initial E i s y g) (r : Arrow L E m) :
    Initial L i (s.to m) (y ∘ m) (g ∘ m) :=
  ⟨a.landed.pull r,a.site.pull r,a.keep.pull r,EqualMap.pull a.back r⟩

theorem Built.firstAge (k : Built E i s) : ∃ y g, Initial E i s y g := by
  obtain ⟨y,t,l,h⟩ := k.book.start
  let d := (h (.refl E) t t.same).promote
  refine ⟨_,_,⟨t,l⟩,d.down.asLink,d.start,?_⟩
  intro Y L m x r x₀
  exact expandGraph d.down.src.site d.down.dst.site d.down.view.maps r (d.start.maps r x₀)

def initialCone (s : Booklet X) (y x : Obj X) : Row X :=
  right (component s.ground id y).room.rel x

theorem Initial.form (a : Initial E i s y g) (k : Built E i s)
    (t : TermAt E f (line s.width s.width)) (x₀ : Here E s.origin.room x) :
    InForm E i s y g (act g x) f (initialCone s y x) := by
  let d := a.site.obeys.view
  let p := a.keep.old x₀
  refine ⟨a.landed.age,a.landed.booked,a.site,d.old p,t,⟨d.target.paths p,?_,?_⟩,?_⟩
  · intro Y L m z w r z₀ w₀ j h
    exact d.target.chain r (p.pull r) z₀ w₀ h j
  · intro Y L m z r z₀
    let b := a.landed.pull r
    exact ((Atlas.stages k).roads r b.age b.booked).2 (p.pull r) z₀
  · intro Y L m z r z₀
    exact d.future r (p.pull r) z₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 初态使用一条始终空的未决守卫。只须守卫的真实地址和解释。 -/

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

structure Vacant (E : Base X) (i : Nat) (s : Booklet X) (f : Obj X) : Prop where
  typed : TermAt E f (line s.width s.width)
  none : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {w t : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π → Here L N w → TermAt L t (s.width ∘ m) →
      Has L (reflectsAt i (s.to m) N π (f ∘ m) t) w → Halt L N w

theorem Vacant.pull (h : Vacant E i s f) (r : Arrow L E m) :
    Vacant L i (s.to m) (f ∘ m) := ⟨h.typed.pull r,fun j => h.none (r.comp j)⟩

theorem Clause.vacant (x₀ : Clause E i s x) (k : Built E i s)
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {w : Obj Y},
      Arrow L E m → View L i i (s.base.to m) N π → Here L N w →
      Has L (meaning i (s.base.to m) N π (x ∘ m)) w → Halt L N w) :
    ∃ f, Vacant E i s f := by
  obtain ⟨f,t⟩ := x₀.asConstant k
  refine ⟨_,t.fixed,?_⟩
  intro Y L m N π w u r v w₀ u₀ h
  have d := (k.pull r).book.names.toBranches.code (t.fixed.pull r) u₀
  exact b r v w₀ (h.byEq ((Guard.read v).guardEq d (x₀.typed.pull r) (t.same r u₀) w₀))

theorem Vacant.rejects (h : Vacant E i s f) (k : Built E i s)
    (v : View E i i s.base N π) (l : Listed E i s q)
    (w₀ : Here E N w) : Has E (exclude i s N π f q) w := by
  have t : Ready E i (deck i s.width) q := (show Recorded _ _ _ _ _ _ _ from l).typed
  refine denyAll k v h.typed t w₀ ?_
  intro Y L m y r y₀
  let b := cardTyped (k.pull r) (t.pull r) y₀
  let u := (k.pull r).book.names.toBranches.code (h.typed.pull r) b
  let a := v.pull r
  refine a.target.dismiss (Guard.fixed (Guard.along a) u).typed (w₀.pull r) ?_
  intro Z K n z j z₀ _ p
  unfold reflectsAt meaning at p
  rw [Guard.move] at p
  exact h.none (r.comp j) (a.pull j) z₀ (b.pull j) p

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 空守卫有答时，沿保守扩张的实际截面取得原位置的停证。 -/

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

theorem ReadyAt.backTo (p : ReadyAt E i s (component s.ground id y) π H f)
    (k : Built E i s) (l : Landing E i s y)
    (v : View E i i s.base (component s.ground id y).room π)
    (h : Vacant E i s f) (w₀ : Here E (component s.ground id y).room w)
    (r : Has E H w) : Halt E (component s.ground id y).room w := by
  obtain ⟨z,θ,τ,q,u,j⟩ := p.bill k l v
  let b := u.toAge
  let t := u.landed.ground k
  let a := b.start.old w₀
  have e := p.moves (.refl _) w₀ (b.down.view.old a) (b.back.backward (.refl _) w₀) r
  exact b.start.finish (.refl E) w₀
    (j (.refl E) t (.unit t.toInOrder) (.refl E) a e
      (h.rejects k (v.compose b.down.view) u.list a))

theorem Warrant.unpaid (p : Warrant E i s z₀) (k : Built E i s)
    (v : Vacant E i s z₀.note) (w₀ : Here E (s.atHome z₀).room w)
    (r : Has E (s.given z₀) w) (e : Ends E i s z₀) :
    Halt E (s.atHome z₀).room w :=
  ReadyAt.backTo (y:=z₀.age) (readyAt k p e) k
    ⟨p.age,p.booked⟩ (Warrant.source k p) v w₀ r

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 由旧点的上锥与空拒绝生成首个合法状态，并保留两方向的前进证。 -/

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

theorem Evaluates.pull (u : Evaluates E i s N H f) (r : Arrow L E m) :
    Evaluates L i (s.to m) (N.to m) (H ∘ m) (f ∘ m) :=
  ⟨u.program.pull r,fun j => u.gives (r.comp j)⟩

def onset (y g f x t : Obj X) := placed y g (act g x) t f

def Opening (E : Base X) (i : Nat) (s : Booklet X) (y g f x : Obj X) (z : Slip X) :=
  ∃ t, Evaluates E i s (component s.ground id y).room (initialCone s y x) t ∧
    EqAt E (act g x) z.anchor s.origin.room.pt ∧
    Proceed E i s (onset y g f x t) z ∧ Proceed E i s z (onset y g f x t)

theorem Opening.pull (h : Opening E i s y g f x z₀) (r : Arrow L E m) :
    Opening L i (s.to m) (y ∘ m) (g ∘ m) (f ∘ m) (x ∘ m) (z₀.to m) := by
  obtain ⟨t,u,e,j,l⟩ := h
  exact ⟨_,u.pull r,e.pull r,j.pull r,l.pull r⟩

theorem Initial.launch (a : Initial E i s y g) (b : Counting E i s c)
    (v : Vacant E i s f) (x₀ : Here E s.origin.room x) :
    ∃ u, Here E c.room u ∧ Opening E i s y g f x (c.entry u) := by
  let k := b.table.known
  let p := a.form k v.typed x₀
  obtain ⟨t,h⟩ := p.active.compile k a.site.obeys.dst.site
  obtain ⟨u,u₀,e,j,l⟩ := b.registerAt (p.compile h)
  exact ⟨_,u₀,_,h,e.anchor,j,l⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 代表位置的停证一定传回根点，开局没有把所有未来的成功询问预装进表。 -/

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

theorem Opening.close (h : Opening E i s y g f x z₀)
    (k : Built E i s) (a : Initial E i s y g) (v : Vacant E i s f)
    (x₀ : Here E s.origin.room x)
    (p : Warrant E i s z₀) (e : Ends E i s z₀) : Halt E s.origin.room x := by
  obtain ⟨t,j,_,_,l⟩ := h
  let r := (a.form k v.typed x₀).compile j
  let u := a.keep.old x₀
  have q := (a.keep.source.stay (.refl E) u).byEq (j.gives (.refl E) u).rev
  exact a.keep.finish (.refl E) x₀
    (r.unpaid k v u q (Proceed.pay k p r l e))

theorem Opening.home (h : Opening E i s y g f x z₀)
    (a : Initial E i s y g) (x₀ : Here E s.origin.room x) :
    EqAt E z₀.anchor x s.origin.room.pt := by
  obtain ⟨_,_,e,_⟩ := h
  exact e.rev.thenEq (a.back (.refl E) x₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 任意两个代表位置按原序比较，内部求得的条件不必字面相同。 -/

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

theorem Initial.advance (a : Initial E i s y g)
    (x₀ : Here E s.origin.room x) (w₀ : Here E s.origin.room w)
    (e : Way E s.origin.room x w)
    (j : Evaluates E i s (component s.ground id y).room (initialCone s y x) t)
    (l : Evaluates E i s (component s.ground id y).room (initialCone s y w) u) :
    Proceed E i s (onset y g f x t) (onset y g f w u) := by
  let b := a.keep.source
  let d := a.keep.future (.refl E) x₀ w₀ e
  let h := a.keep.old x₀
  let k := a.keep.old w₀
  refine ⟨a.site.obeys.view.future (.refl E) h k d,Expands.stay,_,Ride.unit a.site,?_⟩
  intro Y L m z r z' p
  exact (b.chain r (h.pull r) (k.pull r) z' (d.pull r) (p.byEq (l.gives r z'))).byEq
    (j.gives r z').rev

theorem Opening.rise (h : Opening E i s y g f x z₀) (d : Opening E i s y g f w z₁)
    (k : Built E i s) (a : Initial E i s y g) (v : Vacant E i s f)
    (x₀ : Here E s.origin.room x) (w₀ : Here E s.origin.room w)
    (p : Warrant E i s z₀) (q : Warrant E i s z₁)
    (e : Way E s.origin.room x w) : Proceed E i s z₀ z₁ := by
  obtain ⟨t,j,_,_,l⟩ := h
  obtain ⟨b,r,_,o,_⟩ := d
  let m := (a.form k v.typed x₀).compile j
  let n := (a.form k v.typed w₀).compile r
  exact Proceed.chain p m q l (Proceed.chain m n q (a.advance x₀ w₀ e j r) o)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 只在泛位置上求一次实际代表，沿所有开放代换形成真截面。 -/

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

def Starts (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (y g f : Obj X) (σ : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    Here L (s.origin.room.to m) x →
    Here L (c.room.to m) (atW (σ ∘ m) x) ∧
    Opening L i (s.to m) (y ∘ m) (g ∘ m) (f ∘ m) x
      ((c.to m).entry (atW (σ ∘ m) x))

theorem Initial.sectionAt (a : Initial E i s y g) (b : Counting E i s c) (v : Vacant E i s f) :
    ∃ σ, Starts E i s c y g f σ := by
  let h := b.table.known.book.home.site.points
  obtain ⟨u,u₀,j⟩ := (a.pull h.drop).launch (b.pull h.drop) (v.pull h.drop) h.var
  refine ⟨fun q t => u (q,t),?_⟩
  intro Y L m x r x₀
  let k := Mahlo.along r h x₀
  exact ⟨u₀.pull k,j.pull k⟩

theorem Starts.view (h : Starts E i s c y g f σ)
    (a : Initial E i s y g) (b : Counting E i s c) (v : Vacant E i s f) :
    View E i i c.room s.origin.room σ := by
  let k := b.table.known
  refine ⟨b.site,k.book.home.site,fun r x₀ => (h r x₀).1,?_,?_⟩
  · intro Y L m x t r x₀ t₀ e
    obtain ⟨z,j⟩ := h r x₀
    obtain ⟨w,q⟩ := h r t₀
    let p := b.pull r
    exact (p.direction z w).mpr
      (j.rise q (k.pull r) (a.pull r) (v.pull r) x₀ t₀ (p.actual z) (p.actual w) e)
  · intro Y L m x r x₀ j
    obtain ⟨z,e⟩ := h r x₀
    let p := b.pull r
    exact e.close (k.pull r) (a.pull r) (v.pull r) x₀ (p.actual z) ((p.finished z).mp j)

theorem Starts.equation (h : Starts E i s c y g f σ)
    (a : Initial E i s y g) :
    EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := by
  intro Y L m x r x₀
  exact (h r x₀).2.home (a.pull r) x₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内场是原登记基座的保守扩张。截面的保证只用空拒绝，不选择任何未来询问的成功菜单。 -/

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

theorem Counting.extension (b : Counting E i s c) (v : Vacant E i s f) :
    ∃ d σ, Ground E i (Field.mk c.room d) ∧ Enlarges E i s.origin ⟨c.room,d⟩ c.home σ ∧
      EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := by
  let k := b.table.known
  obtain ⟨y,g,h⟩ := k.firstAge
  obtain ⟨σ,w⟩ := h.sectionAt b v
  obtain ⟨d,j,p⟩ := b.projection
  let l := Starts.view w h b v
  have e : EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := Starts.equation w h
  refine ⟨_,_,j,⟨p,l,?_⟩,e⟩
  exact eqPass k.book.home.site (p.view.compose l).maps
    (Projection.unit k.book.home.toInOrder).view.maps e

theorem Built.extension (k : Built E i s) (h : Clause E i s x)
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Row Y} {w : Obj Y},
      Arrow L E m → View L i i (s.base.to m) N π → Here L N w →
      Has L (meaning i (s.base.to m) N π (x ∘ m)) w → Halt L N w) :
    ∃ c d σ, Counting E i s c ∧ Ground E i (Field.mk c.room d) ∧
      Enlarges E i s.origin ⟨c.room,d⟩ c.home σ ∧
      EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := by
  obtain ⟨f,j⟩ := h.vacant k b
  obtain ⟨p,u⟩ := k.counter
  obtain ⟨d,σ,v⟩ := u.extension j
  exact ⟨_,_,_,u,v⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end
