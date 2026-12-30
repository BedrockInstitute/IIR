import IIR.Subdomain.Part12

set_option autoImplicit false

section
/-! 把按内场位置索取的相对存在转为允许任意实到收据的回答。 -/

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

def NoAnswer (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (g w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
    Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
    TermAt L t (s.width ∘ m) →
    Has L (heardAt i (s.to m) (c.to m) (g ∘ m) t) v → Halt L (c.room.to m) v

def DemandAt (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (g w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
    NoAnswer L i (s.to m) (c.to m) (g ∘ m) v → Halt L (c.room.to m) v

theorem Waiting.silent (h : Waiting E i s z₀ g) (a : Foyer E i s c)
    (g₀ : TermAt E g (line s.width s.width)) (w₀ : Here E c.room w)
    (l : Warrant E i s z₀) (r : Proceed E i s z₀ (c.entry w)) : NoAnswer E i s c g w := by
  intro Y L m v t k v₀ u t₀ y
  let a' := a.pull k
  let b := a'.count.actual v₀
  let j := Proceed.chain (l.pull k) (a'.count.actual (w₀.pull k)) b
    (r.pull k) ((a'.count.direction (w₀.pull k) v₀).mp u)
  have d : Declines L i (s.to m) ((c.to m).entry v) (ticketOn (s.to m) (g ∘ m) t) :=
    Proceed.without (l.pull k) b j (h k t₀)
  exact (a'.count.finished v₀).mpr (((a'.truth v₀ (a'.clause (g₀.pull k) t₀)).mpr y)
    (.refl _) b (.stay b) d)

theorem DemandAt.gives (h : DemandAt E i s c g w) (a : Foyer E i s c)
    (g₀ : TermAt E g (line s.width s.width)) (w₀ : Here E c.room w) :
    Gives E i s (c.entry w) g := by
  intro Y L m v k v₀ u q
  let f := a.pull k
  obtain ⟨y,y₀,t,_,b,e⟩ := f.count.dial (w₀.pull k) v₀ u
  let d := h k y₀ t (Waiting.silent q f (g₀.pull k) y₀ v₀ b)
  intro Z K n z l r z' b' v'
  exact Proceed.pay f.booklet (f.count.actual y₀) v₀ e
    ((f.count.finished y₀).mp d) r z' b' v'

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 一批开放输入有相对答复时，同时向内场索取一张新名单。 -/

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

structure EveryAnswer (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (I : Obj X) (H : Row X) (w : Obj X) : Prop where
  arity : Form E I i
  bound : Internal E i s.width s.kinds I
  typed : TypedRows E s I H
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (I ∘ m) →
      DemandAt L i (s.to m) (c.to m) (atW (H ∘ m) t) (w ∘ m)

theorem EveryAnswer.pull (h : EveryAnswer E i s c I H w) (r : Arrow L E m) :
    EveryAnswer L i (s.to m) (c.to m) (I ∘ m) (H ∘ m) (w ∘ m) :=
  ⟨h.arity.wk r,h.bound.pull r,TypedRows.pull h.typed r,fun j => h.each (r.comp j)⟩

theorem EveryAnswer.supply (h : EveryAnswer E i s c I H w) (a : Foyer E i s c)
    (w₀ : Here E c.room w) : Questions E i s (c.entry w) I H :=
  fun r t₀ => ⟨h.typed r t₀,
    DemandAt.gives (h.each r t₀) (a.pull r) (h.typed r t₀) (w₀.pull r)⟩

theorem EveryAnswer.choices (h : EveryAnswer E i s c I H w) (a : Foyer E i s c)
    (w₀ : Here E c.room w) : Collected E i s (c.entry w) I H := by
  obtain ⟨_,b⟩ := a.branch
  exact Questions.collect (h.supply a w₀) a.booklet b (a.count.actual w₀) h.arity h.bound

def AgainstList (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (I : Obj X) (H : Row X) (w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v q : Obj Y}, Arrow L E m →
    Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
    Listed L i (s.to m) q →
    Has L (signAt i (s.to m) (c.to m) (tallied i (s.to m) (I ∘ m) (H ∘ m) q)) v →
      Halt L (c.room.to m) v

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 以任意见证的支出位置作量词基底，取得共同名单的相对存在。 -/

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

theorem AgainstList.refused (h : AgainstList E i s c I H w) (a : Foyer E i s c)
    (w₀ : Here E c.room w) (b : Form E I i) (t : Internal E i s.width s.kinds I)
    (d : TypedRows E s I H) : NoList E i s (c.entry w) I H := by
  intro Y L m q r q₀ Z K n z l z' y u
  let k := r.comp l
  let p := a.pull k
  obtain ⟨v,v₀,o,_,e,g⟩ := p.count.dial (w₀.pull k) z' y
  let q₁ := Listed.pull q₀ l
  let s₀ := (Listed.bound q₁ p.booklet (b.wk k) (t.pull k)
    (TypedRows.pull d k)).aggregate p.booklet
  have x : HereNow K i (s.to (m ∘ n)) ((c.to (m ∘ n)).entry v)
      (tallied i (s.to (m ∘ n)) (I ∘ m ∘ n) (H ∘ m ∘ n) (q ∘ n)) :=
    Proceed.live p.booklet e s₀.typed u
  let f := h k v₀ o q₁ ((p.truth v₀ s₀).mp (HereNow.entails p.booklet s₀.typed x))
  intro U B j x' y' β x₀ c₀ w'
  exact Proceed.pay p.booklet (p.count.actual v₀) z' g
    ((p.count.finished v₀).mp f) β x₀ c₀ w'

theorem EveryAnswer.still (h : EveryAnswer E i s c I H w)
    (a : Foyer E i s c) (w₀ : Here E c.room w) (v₀ : Here E c.room v)
    (j : Way E c.room w v) (r : AgainstList E i s c I H v) :
    Halt E c.room v :=
  (a.count.finished v₀).mpr
    (h.choices a w₀ (.refl _) (a.count.actual v₀) ((a.count.direction w₀ v₀).mp j)
      (AgainstList.refused r a v₀ h.arity h.bound h.typed))

theorem EveryAnswer.withList (h : EveryAnswer E i s c I H w)
    (a : Foyer E i s c) (w₀ : Here E c.room w) (p : Fixed E c.room j P₀)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v q : Obj Y}, Arrow L E m →
      Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      Listed L i (s.to m) q →
      Has L (signAt i (s.to m) (c.to m) (tallied i (s.to m) (I ∘ m) (H ∘ m) q)) v →
        Has L (P₀ ∘ m) v) : Has E P₀ w := by
  let t := a.count.site
  refine p.extract w₀ (t.dismiss (t.fitsNo p.typed) w₀ ?_)
  intro Y L m v r v₀ o e
  refine (h.pull r).still (a.pull r) (w₀.pull r) v₀ o ?_
  intro Z K n z q l z₀ d q₀ g
  let k := r.comp l
  exact (t.pull k).refute (p.typed.pull k) (v₀.pull l) (e.pull l) z₀ d
    (f k z₀ (t.chain k (w₀.pull k) (v₀.pull l) z₀ (o.pull l) d) q₀ g)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 按实际单据解码，重新得到每条被名单覆盖的输入。 -/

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

def itemsIn (i : Nat) (s : Booklet X) (q : Obj X) := classOf i (deck i s.width) q

def allRead (i : Nat) (s : Booklet X) (c : Counter X) (I : Obj X) (H : Row X) (q : Obj X) :=
  signAt i s c (tallied i s I H q)

theorem Listed.card (h : Listed E i s q) (a : Built E i s)
    (t₀ : TermAt E t (itemsIn i s q)) : TermAt E (cardAt i s q t) s.width :=
  project a.baseOK.small (one E (i+1)) (itemAt a.baseOK.menuType.data
    (show Recorded _ _ _ _ _ _ _ from h).typed t₀)

theorem allReadMove (i : Nat) (s : Booklet X) (c : Counter X) (I : Obj X)
    (H : Row X) (q : Obj X) (m : Y → X) :
    allRead i s c I H q ∘ m = allRead i (s.to m) (c.to m) (I ∘ m) (H ∘ m) (q ∘ m) :=
  Guard.meaningMove _ _ _ _ _ _

theorem heardMove (i : Nat) (s : Booklet X) (c : Counter X) (g t : Obj X) (m : Y → X) :
    heardAt i s c g t ∘ m = heardAt i (s.to m) (c.to m) (g ∘ m) (t ∘ m) :=
  Guard.meaningMove _ _ _ _ _ _

theorem Listed.settled (h : Listed E i s q) (a : Foyer E i s c)
    (b : Form E I i) (l : Internal E i s.width s.kinds I) (g : TypedRows E s I H) :
    Fixed E c.room i (allRead i s c I H q) :=
  Guard.fixed (Guard.along a.reader)
    ((h.bound a.booklet b l g).aggregate a.booklet).typed

theorem Listed.onePaid (h : Listed E i s q) (a : Foyer E i s c)
    (b : Form E I i) (l : Internal E i s.width s.kinds I) (g : TypedRows E s I H)
    (t₀ : TermAt E t I) (w₀ : Here E c.room w) (z : Has E (allRead i s c I H q) w) :
    Has E (Place.no c.room (exclude i s c.room (anchorPath s c) (atW H t) q)) w := by
  let d := h.bound a.booklet b l g
  exact (h.readBack a.booklet b l g t₀ a.reader w₀).mp
    ((d.read a.reader w₀).mp z (.refl E) t₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 拒绝整张名单就终止。因此可按单个在后续位置实际命中的条目证明稳定结论。 -/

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

theorem Listed.useAt (h : Listed E i s q) (a : Foyer E i s c)
    (u₀ : TermAt E g (line s.width s.width)) (w₀ : Here E c.room w)
    (z : Has E (Place.no c.room (exclude i s c.room (anchorPath s c) g q)) w)
    (p : Fixed E c.room j P₀)
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      TermAt L t (itemsIn i s q ∘ m) →
      Has L (heardAt i (s.to m) (c.to m) (g ∘ m) (cardAt i (s.to m) (q ∘ m) t)) v →
        Has L (P₀ ∘ m) v) : Has E P₀ w := by
  let d := a.count.site
  let k := a.booklet
  let q₀ := (show Recorded _ _ _ _ _ _ _ from h).typed
  let u := Registering.valid a.reader k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt u₀) q₀
  refine p.extract w₀ (d.dismiss (d.fitsNo p.typed) w₀ ?_)
  intro Y L m v r v₀ l f
  refine (d.pull r).refute (u.typed.pull r) (w₀.pull r) (z.pull r) v₀ l ?_
  change Has L (exclude i s c.room (anchorPath s c) g q ∘ m) v
  rw [excludeMove]
  refine denyAll (k.pull r) (a.reader.pull r) (u₀.pull r) (q₀.pull r) v₀ ?_
  intro Z K n x j x₀
  let y := r.comp j
  let t₀ := Listed.card (Listed.pull h y) (k.pull y) x₀
  let e := (a.pull y).decision (u₀.pull y) t₀
  refine (d.pull y).dismiss e.typed (v₀.pull j) ?_
  intro U G o w' r' w'₀ t v'
  let z' := y.comp r'
  change Has G (heardAt i (s.to (m ∘ n)) (c.to (m ∘ n))
    (g ∘ m ∘ n) (cardAt i (s.to (m ∘ n)) (q ∘ m ∘ n) x) ∘ o) w' at v'
  rw [heardMove] at v'
  let e₀ := j.comp r'
  exact (d.pull z').refute (p.typed.pull z') (v₀.pull e₀) (f.pull e₀) w'₀ t
    (b z' w'₀ (d.chain z' (w₀.pull z') (v₀.pull e₀) w'₀ (l.pull e₀) t)
      (x₀.pull r') v')

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在同一场，合并后的每个后继实际输入都能使用同一名单。 -/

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

def OnList (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (q g w : Obj X) :=
  ∀ {j : Nat} {P : Row X}, Fixed E c.room j P →
    (∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      TermAt L t (itemsIn i s q ∘ m) →
      Has L (heardAt i (s.to m) (c.to m) (g ∘ m) (cardAt i (s.to m) (q ∘ m) t)) v →
        Has L (P ∘ m) v) → Has E P w

def GroupAt (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (I : Obj X) (H : Row X) (q w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
    Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
    TermAt L t (I ∘ m) → OnList L i (s.to m) (c.to m) (q ∘ m) (atW (H ∘ m) t) v

theorem Listed.answers (h : Listed E i s q) (a : Foyer E i s c)
    (b : Form E I i) (l : Internal E i s.width s.kinds I) (g : TypedRows E s I H)
    (w₀ : Here E c.room w) (z : Has E (allRead i s c I H q) w) :
    GroupAt E i s c I H q w := by
  intro Y L m v t r v₀ j t₀
  have e := (h.settled a b l g).move r (w₀.pull r) v₀ j (z.pull r)
  rw [allReadMove] at e
  let y := Listed.pull h r
  let k := a.pull r
  intro j₀ P' p
  exact y.useAt k (g r t₀) v₀
    (y.onePaid k (b.wk r) (l.pull r) (TypedRows.pull g r) t₀ v₀ e) p

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在实际内场中，从每一项的相对存在收取同时适用的登记名单。 -/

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

theorem Foyer.settle (a : Foyer E i s c) (w₀ : Here E c.room w)
    (h : EveryAnswer E i s c I H w) (p : Fixed E c.room j P₀)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v q : Obj Y}, Arrow L E m →
      Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      Listed L i (s.to m) q →
      GroupAt L i (s.to m) (c.to m) (I ∘ m) (H ∘ m) q v →
      Has L (P₀ ∘ m) v) :
    Has E P₀ w := by
  refine h.withList a w₀ p ?_
  intro Y L m v q r v₀ t q₀ d
  exact f r v₀ t q₀ (Listed.answers q₀ (a.pull r) (h.arity.wk r) (h.bound.pull r)
    (TypedRows.pull h.typed r) v₀ d)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在小内场用同一份旧守卫解释读取名字、成员和相等。 -/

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

def tableValues (i : Nat) (s : Booklet X) (c : Counter X) :=
  Guard.values i (family i s.base.pt) c.room (forwards c.room (anchorPath s c) (words s.base))

def citizen (i : Nat) (s : Booklet X) := Name i (localNames i s.base)

def roster (i : Nat) (s : Booklet X) (o : Obj X) :=
  plainFamily i (localNames i s.base) o s.width s.names

structure LitRoom (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (D : Grid X) (o : Obj X) : Prop where
  ready : Foyer E i s c
  owner : D = tableValues i s c
  stored : Clause E i s o
  lit : Lit E (localNames i s.base) c.room D o

theorem tableValuesMove (i : Nat) (s : Booklet X) (c : Counter X) (m : Y → X) :
    tableValues i s c ∘ m = tableValues i (s.to m) (c.to m) :=
  Guard.valueMove _ _ _ _ _

theorem LitRoom.pull (h : LitRoom E i s c D₁ o₀) (r : Arrow L E m) :
    LitRoom L i (s.to m) (c.to m) (D₁ ∘ m) (o₀ ∘ m) :=
  ⟨h.ready.pull r,by rw [h.owner,tableValuesMove],h.stored.pull r,h.lit.pull r⟩

theorem LitRoom.sense (h : LitRoom E i s c D₁ o₀) :
    Sense E i i (localNames i s.base) c.room D₁ := by
  rw [h.owner]
  exact Guard.read h.ready.reader

theorem LitRoom.all (h : LitRoom E i s c D₁ o₀) :
    Shows E i i (localNames i s.base) c.room D₁ s.width (unrestricted i)
      s.names (roster i s o₀) :=
  h.sense.entire h.lit h.ready.booklet.baseOK.small h.ready.booklet.book.names.names

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内域名字的每个真实孩子与守卫都有小地址。 -/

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

structure Resident (E : Base X) (i : Nat) (s : Booklet X) (x : Obj X) : Prop where
  typed : TermAt E x (citizen i s)
  code : Hull.Has E (citizen i s) s.width s.names x

def folio (i : Nat) (s : Booklet X) (x : Obj X) :=
  Ix i (localNames i s.base) x

def offspring (i : Nat) (s : Booklet X) (x t : Obj X) :=
  below i (localNames i s.base) x t

def condition (i : Nat) (s : Booklet X) (x t : Obj X) :=
  act (gate i (localNames i s.base) x) t

theorem Resident.pull (u : Resident E i s x) (r : Arrow L E m) :
    Resident L i (s.to m) (x ∘ m) := by
  obtain ⟨_,b,h⟩ := u.code
  exact ⟨u.typed.pull r,_,b.pull r,h.pull r⟩

theorem Built.resident (a : Built E i s) (t₀ : TermAt E t s.width) :
    Resident E i s (act s.names t) := by
  let b := a.book.names.toBranches
  let x₀ := use b.base.small (names b.form) b.names t₀
  exact ⟨x₀,_,t₀,x₀.same⟩

theorem Resident.folio (u : Resident E i s x) (a : Built E i s) :
    Form E (Dates.folio i s x) i ∧ Internal E i s.width s.kinds (Dates.folio i s x) :=
  ⟨VTree.size a.book.names.form u.typed,a.book.names.arities (.refl E) u.typed u.code⟩

theorem Resident.unpack (u : Resident E i s x) (a : Built E i s)
    (t₀ : TermAt E t (Dates.folio i s x)) :
    Resident E i s (offspring i s x t) ∧ Clause E i s (condition i s x t) := by
  let b := a.book.names.form
  let k := a.book.names.parts (.refl E) u.typed u.code t₀
  let f := (u.folio a).1
  exact ⟨⟨use f (names b) (children b u.typed) t₀,k.1⟩,
    ⟨use f b (gates b u.typed) t₀,k.2⟩⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end
