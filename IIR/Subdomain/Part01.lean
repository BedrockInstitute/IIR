import IIR.Closure.Part11

set_option autoImplicit false

section
/-! 在同一已登记年龄保留先前候选的拒绝，先用逐点蕴涵，再按路线互达换回原来的读法。 -/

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

namespace Paths
variable {P₀ Q₀ : Row X}

theorem prior (u : View E i i M a.room π)
    (z : Paths E i a b c (age b₀ D id t) x y P₀ Q₀ σ τ)
    (k : Branches E i W B A C (localNames i M))
    (l : Expands E i M a π b₀ W C D f g)
    (d₀ : Ground E i (age b₀ D id t))
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
    (t₀ : TermAt E t W)
    (q₀ : Ready E i (deck i W) q) (w₀ : Here E (age b₀ D id t).room w)
    (v : Has E (reject i M (age b₀ D id t).room (raw τ (raw (eval y) π))
      (deck i W) (issue i W C g) q) w) :
    Has E (reject i M (age b₀ D id t).room (raw σ (raw (eval x) π))
      (deck i W) (issue i W C f) q) w := by
  let h := z.target.obeys.compose z.later
  let j := u.compose h.view
  let p := u.compose (z.source.obeys.compose z.old).view
  let k₀ := k.base.menuType.data
  let a₀ := Forwards.backward k f₀ g₀ (Expands.atProjection l u k f₀ g₀ t₀ h) j w₀ q₀ v
  exact restrictMenu j (OpenMap.identity d₀.toInOrder) d₀.name p (z.routes u)
    k₀ (k.issueAt f₀) q₀ q₀ (Includes.stay k₀ q₀) w₀ a₀

end Paths

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 相对终结对位置前进单调。只需每个实际登记回投处表题变强，未问到的外场不加此条件。 -/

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

variable {P₀ Q₀ : Row X}

theorem Logbook.follows (s : Logbook E i M a π T b₀ l₀ W B A C D R)
    (k : Ride E i a b c x y H)
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
    (u : Fits E b.room i P₀) (v : Travels E b.room P₀)
    (u₁ : Fits E c.room i Q₀) (v₁ : Travels E c.room Q₀)
    (l : Binds E c.room Q₀ (raw H P₀)) (j : Expands E i M a π b₀ W C D f g)
    (z : last i M b (raw (eval x) π) P₀ T b₀ W B C D f E id) :
    last i M c (raw (eval y) π) Q₀ T b₀ W B C D g E id := by
  let s₀ := s.names.toBranches
  let d₀ := s₀.base.menuType
  let a₁ := s.original.compose k.source.obeys.view
  intro Z' L' m' x' f' r' l' p' q'
  refine s.fromHere k.target.obeys g₀ u₁ v₁ ?_ r' l' p' q'
  clear r' l' p' q'
  intro Z'₁ L'₁ m'₁ x'₁ f'₁ r'₁ l'₁ p'₁ q'₁
  refine presentOfScreen s.display s₀.base.small s.ages ?_ r'₁ l'₁ p'₁ q'₁
  intro Y L m w e r w₀ e₀
  let p := Paths.byRide (k.pull r) e₀.obeys (Binds.pull l r)
  obtain ⟨t,t₀,a₀,b₁,e₁,q,q₀,v₂⟩ := screenOfPending s.display s₀.base.small s.ages d₀.data
    ((Registering.basis a₁ d₀.data (s₀.issueAt f₀)).refund u v) z r w₀ p.old.asLink
  refine ⟨t,t₀,a₀,b₁,e₁,q,q₀,?_⟩
  let h := (p.compiled (v.pull r)).deeper e₁.link.obeys
  let d := s.display.atSite r (use (s₀.base.small.wk r) (s.display.form.wk r)
    (s.ages.pull r) t₀)
  intro Z K n v' o v₀ u' z'
  unfold Registering.checks at z'
  rw [moveReject] at z'
  refine v₂ o v₀ (h.retain o v₀ u') ?_
  unfold Registering.checks
  rw [moveReject]
  let t₁ : Arrow K E (m ∘ n) := r.comp o
  rw [issueMove,issueMove] at z' ⊢
  exact Paths.prior (E:=K) (i:=i) (M:=M.to (m ∘ n)) (π:=π ∘ m ∘ n)
    (a:=a.to (m ∘ n)) (b:=b.to (m ∘ n)) (c:=c.to (m ∘ n))
    (b₀:=b₀.to (changed (m ∘ n))) (W:=W ∘ m ∘ n) (D:=D ∘ m ∘ n)
    (t:=t ∘ n) (q:=q ∘ n) (w:=v') (x:=x ∘ m ∘ n) (y:=y ∘ m ∘ n)
    (f:=f ∘ m ∘ n) (g:=g ∘ m ∘ n)
    (s.original.pull t₁) (h.pull o) (s₀.pull t₁) (Expands.pull j t₁)
    (d.pull o) (f₀.pull t₁) (g₀.pull t₁) (t₀.pull o) (q₀.typed.pull o) v₀ z'

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 登记域与内位置的五个字段。年龄项可以是登记解码在判断等式下的任一代表。 -/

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

structure Booklet (X : Type) where
  base : Room X
  origin : Field X
  route : Row X
  token : Obj X
  ground : Field (X × Term)
  pointer : Family X
  width : Obj X
  kinds : Obj X
  names : Obj X
  text : Obj X
  date : Obj X
  rate : Rate X

structure Slip (X : Type) where
  age : Obj X
  via : Obj X
  anchor : Obj X
  test : Obj X
  note : Obj X

variable {s : Booklet X} {z₀ z₁ : Slip X}
def Booklet.to (s : Booklet X) (m : Y → X) : Booklet Y :=
  ⟨s.base.to m,s.origin.to m,s.route ∘ m,s.token ∘ m,s.ground.to (changed m),
   s.pointer ∘ changed m,s.width ∘ m,s.kinds ∘ m,s.names ∘ m,s.text ∘ m,
   s.date ∘ m,rateAt s.rate m⟩

def Slip.to (z : Slip X) (m : Y → X) : Slip Y :=
  ⟨z.age ∘ m,z.via ∘ m,z.anchor ∘ m,z.test ∘ m,z.note ∘ m⟩

def Booklet.atHome (s : Booklet X) (z : Slip X) := component s.ground id z.age
def Booklet.given (s : Booklet X) (z : Slip X) := raw (eval z.test) (eval s.kinds)
def Booklet.view (s : Booklet X) (z : Slip X) := raw (eval z.via) s.route

def Built (E : Base X) (i : Nat) (s : Booklet X) : Prop :=
  Atlas E i s.base s.origin s.route s.token s.ground s.pointer s.width s.kinds
    s.names s.text s.date s.rate

theorem Built.pull (c : Built E i s) (r : Arrow L E m) : Built L i (s.to m) :=
  Atlas.pull c r

def Ends (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) :=
  last i s.base (s.atHome z) (s.view z) (s.given z)
    s.token s.ground s.width s.kinds s.text s.date z.note E id

def HereNow (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (x : Obj X) :=
  ActiveHere E i s.base (s.atHome z) (s.view z) (s.given z)
    s.token s.ground s.width s.date x

def Based (E : Base X) (s : Booklet X) (z : Slip X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
    Arrow L E m → Here L ((s.atHome z).room.to m) w →
    Has L (s.given z ∘ m) w →
      Way L (s.origin.room.to m) (z.anchor ∘ m) (act (z.via ∘ m) w)

structure Warrant (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) : Prop where
  age : TermAt E z.age s.token
  booked : Hull.Has E s.token s.width s.date z.age
  via : Link E i s.origin (s.atHome z) z.via
  anchor : Here E s.origin.room z.anchor
  test : TermAt E z.test (line (s.atHome z).room.pt s.width)
  note : TermAt E z.note (line s.width s.width)
  persist : Travels E (s.atHome z).room (s.given z)
  valid : Based E s z

theorem Warrant.pull (c : Warrant E i s z₀) (r : Arrow L E m) :
    Warrant L i (s.to m) (z₀.to m) := by
  obtain ⟨_,j,k⟩ := c.booked
  exact ⟨c.age.pull r,⟨_,j.pull r,k.pull r⟩,c.via.pull r,c.anchor.pull r,c.test.pull r,
    c.note.pull r,Travels.pull c.persist r,fun u => c.valid (r.comp u)⟩
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 实位置的归档条件在每个后继都是小类型。单点实答，任意后继位置终结。 -/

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

theorem Built.baseOK (h : Built E i s) : Basis E i s.width s.kinds := (Atlas.toLogbook h).names.base
theorem Built.book (h : Built E i s) :
    Logbook E i s.base s.origin s.route s.token s.ground s.pointer
      s.width s.kinds s.names s.text s.date s.rate := Atlas.toLogbook h

variable (h₀ : Built E i s) (c₀ : Warrant E i s z₀)
include h₀ c₀

theorem Warrant.fits : Fits E (s.atHome z₀).room i (s.given z₀) := by
  intro Y L m v r v₀
  let u := h₀.baseOK.pull r
  exact use u.small (univ L i) u.read (use ((c₀.via.obeys.dst.site.points).wk r)
    u.small (c₀.test.pull r) v₀)

theorem Warrant.source : View E i i s.base (s.atHome z₀).room (s.view z₀) :=
  h₀.book.original.compose c₀.via.obeys.view

theorem Warrant.hit (x₀ : TermAt E x s.width)
    (t : HereNow E i s z₀ (act s.text (act z₀.note x))) : Ends E i s z₀ := by
  intro Y L m u v r a b k
  exact Atlas.hit h₀ c₀.via.obeys c₀.note (Warrant.fits h₀ c₀) c₀.persist x₀ t r a b k

theorem Warrant.smallStop : Say E i (fun L m => Ends L i (s.to m) (z₀.to m)) :=
  (h₀.book.terminal c₀.via.obeys c₀.note (Warrant.fits h₀ c₀) c₀.persist).congr
    (fun _ => .rfl)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内域中的前进关系包含更换小空间、加强条件、增长原位和扩充拒绝问题。 -/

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

structure Proceed (E : Base X) (i : Nat) (s : Booklet X) (u v : Slip X) : Prop where
  rising : Way E s.origin.room u.anchor v.anchor
  expands : Expands E i s.base s.origin s.route s.ground s.width s.text s.date u.note v.note
  see : ∃ σ, Ride E i s.origin (s.atHome u) (s.atHome v) u.via v.via σ ∧
    Binds E (s.atHome v).room (s.given v) (raw σ (s.given u))

theorem Proceed.pull (h : Proceed E i s z₀ z₁) (r : Arrow L E m) :
    Proceed L i (s.to m) (z₀.to m) (z₁.to m) := by
  obtain ⟨_,k,u⟩ := h.see
  exact ⟨h.rising.pull r,Expands.pull h.expands r,_,k.pull r,Binds.pull u r⟩

theorem Proceed.stay (p₀ : Warrant E i s z₀) : Proceed E i s z₀ z₀ :=
  ⟨p₀.via.obeys.src.site.stay (.refl E) p₀.anchor,Expands.stay,_,
    Ride.unit p₀.via,Binds.stay⟩

theorem Proceed.chain (p₀ : Warrant E i s z₀) (p₁ : Warrant E i s z₁)
    (p₂ : Warrant E i s z₂) (u : Proceed E i s z₀ z₁) (v : Proceed E i s z₁ z₂) :
    Proceed E i s z₀ z₂ := by
  obtain ⟨_,r,b⟩ := u.see
  obtain ⟨_,h,c⟩ := v.see
  refine ⟨p₀.via.obeys.src.site.chain (.refl E) p₀.anchor p₁.anchor p₂.anchor
    u.rising v.rising,Expands.compose u.expands v.expands,_,r.compose h,?_⟩
  exact fun y z k => b y (h.projection.view.maps y z) (c y z k)

theorem Proceed.pay (c : Built E i s) (u : Warrant E i s z₀)
    (v : Warrant E i s z₁) (q : Proceed E i s z₀ z₁)
    (h₀ : Ends E i s z₀) : Ends E i s z₁ := by
  obtain ⟨_,r,t⟩ := q.see
  intro Y L m x f k x₀ h p
  exact c.book.follows r u.note v.note (Warrant.fits c u) u.persist
    (Warrant.fits c v) v.persist t q.expands h₀ k x₀ h p

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 拒绝问题可以改变。原地活跃的实际守卫仍在任何后继处活跃。 -/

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

theorem HereNow.pull (u : HereNow E i s z₀ x) (r : Arrow L E m) :
    HereNow L i (s.to m) (z₀.to m) (x ∘ m) :=
  fun k => u (r.comp k)

theorem Proceed.live (c : Built E i s) (q : Proceed E i s z₀ z₁)
    (x₀ : TermAt E x (localNames i s.base)) (h₀ : HereNow E i s z₀ x) :
    HereNow E i s z₁ x := by
  obtain ⟨_,r,t⟩ := q.see
  intro Y L m y σ v k a u p v₀ h
  let h₁ := Paths.byRide (r.pull k) p (Binds.pull t k)
  let m₀ := c.book.original.pull k
  let l := m₀.compose (h₁.source.obeys.compose h₁.old).view
  let l' := m₀.compose (h₁.target.obeys.compose h₁.later).view
  exact (parallelMeaning l l' (h₁.routes m₀) (x₀.pull k) (.refl L) v₀).mp
    (h₀ k a u h₁.old v₀ (h₁.retain (.refl L) v₀ h))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 只问新驻地至旧驻地的小函数，原演算的 β 足够恢复依赖的条件搬运。 -/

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

def goAlong (i : Nat) (a b c : Field X) (x y : Obj X) (P Q : Row X) : Question X :=
  fun L m => ∃ σ, Ride L i (a.to m) (b.to m) (c.to m) (x ∘ m) (y ∘ m) σ ∧
    Binds L (c.room.to m) (Q ∘ m) (raw σ (P ∘ m))

variable {P₀ Q₀ : Row X}

theorem smallRide (u : Link E i a b x) (v : Link E i a c y)
    (w : Fits E b.room i P₀) (k : Travels E b.room P₀)
    (t : Fits E c.room i Q₀) : Say E i (goAlong i a b c x y P₀ Q₀) := by
  let j := u.obeys.dst.site
  let l := v.obeys.dst.site
  let h := (funSpace l.points j.points).level (Nat.max_self _)
  let r := h.drop
  have f : MapTo h.bind (b.room.to Prod.fst) (c.room.to Prod.fst) (eval Prod.snd) :=
    byLine (j.pull r) (l.pull r) h.var
  have z := Ride.ask (u.pull r) (v.pull r) f
  have p : Fits h.bind (c.room.to Prod.fst) i
      (raw (eval Prod.snd) (P₀ ∘ Prod.fst)) := fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ e a₀ => w (r.comp e) (f e a₀)
  have m := z.pair (sayBinds (l.pull r) (t.pull r) p)
  refine (Say.reply h m (Nat.le_refl _)).congr ?_
  intro Y L n e
  constructor
  · rintro ⟨x,_,q,w₀⟩
    exact ⟨eval x,q,w₀⟩
  · rintro ⟨σ,q,b₁⟩
    let j' := j.pull e
    let v := q.actual
    let g := eqPass j' v.projection.view.maps q.projection.view.maps
      (expandGraph j' (l.pull e) q.projection.view.maps)
    refine ⟨graph σ,q.projection.asLink.term,v,?_⟩
    intro Z K m a f y₀ z₀
    exact k (e.comp f) (q.projection.view.maps f y₀) (v.projection.view.maps f y₀)
      (g.backward f y₀) (b₁ f y₀ z₀)

theorem Warrant.smallStep (c : Built E i s) (u : Warrant E i s z₀)
    (v : Warrant E i s z₁) :
    Say E i (fun L m => Proceed L i (s.to m) (z₀.to m) (z₁.to m)) := by
  let h := smallRide u.via v.via (Warrant.fits c u) u.persist (Warrant.fits c v)
  let a := Say.embody (c.book.home.site.passage (.refl E) u.anchor v.anchor)
  refine (a.pair ((c.book.sayExpansion u.note v.note).pair h)).congr ?_
  intro Y L m _
  exact ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,fun p => ⟨p.rising,p.expands,p.see⟩⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一回函的不同原判断代表给相同的扩展关系。取守卫本身的判断相等，不取函数外延。 -/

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

theorem Branches.codeEqual
    (u : Branches E i W B A C (localNames i M))
    (f₀ : TermAt E f (line W W)) (j : EqAt E f g (line W W)) (z : TermAt E x W) :
    EqAt E (act C (act f x)) (act C (act g x)) (localNames i M) := by
  let h := u.base.small
  exact arrowEq h u.form u.expr.same (use h h f₀ z)
    (arrowEq h h j z z.same)

theorem Forwards.equal (l : View E i i M N π)
    (b : Branches E i W B A C (localNames i M))
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
    (p : EqAt E f g (line W W)) : Forwards E i M N π C f g W := by
  intro Y L m t r t₀ Z K n v a v₀ h
  let k := b.pull r
  let d := (Guard.read (l.pull r)).pull a
  rw [Guard.meaningMove] at h ⊢
  exact h.byEq (d.guardEq ((k.code (f₀.pull r) t₀).pull a)
    ((k.code (g₀.pull r) t₀).pull a) ((k.codeEqual (f₀.pull r) (p.pull r) t₀).pull a) v₀)

theorem Built.expansion (c : Built E i s) (u : Warrant E i s z₀)
    (v : Warrant E i s z₁) (p : EqAt E z₀.note z₁.note (line s.width s.width)) :
    Expands E i s.base s.origin s.route s.ground s.width s.text s.date z₀.note z₁.note := by
  intro Y L m t w r _ l Z K n y k y₀
  exact Forwards.equal ((c.book.original.pull r).compose l.obeys.view)
    (c.book.names.toBranches.pull r) (u.note.pull r) (v.note.pull r) (p.pull r) k y₀

structure SameSlip (E : Base X) (s : Booklet X) (x y : Slip X) : Prop where
  age : EqAt E x.age y.age s.token
  via : EqAt E x.via y.via (line (s.atHome x).room.pt s.origin.room.pt)
  anchor : EqAt E x.anchor y.anchor s.origin.room.pt
  test : EqAt E x.test y.test (line (s.atHome x).room.pt s.width)
  note : EqAt E x.note y.note (line s.width s.width)

theorem SameSlip.pull (t : SameSlip E s z₀ z₁) (r : Arrow L E m) :
    SameSlip L (s.to m) (z₀.to m) (z₁.to m) :=
  ⟨t.age.pull r,t.via.pull r,t.anchor.pull r,t.test.pull r,t.note.pull r⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 各分量的原判断相等，包括年龄的高层码，只用于验算解码后两项可互达。 -/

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

theorem sameDomain (p : Same E x y i) (k : Form E x i) (l : Form E y i)
    (v : Form E A i) : Same E (line x A) (line y A) (max i i) := by
  let u := univ E i
  have t := (reflChange (.refl E)).more u k l p
  exact t.atType (funSpace u.var (v.wk u.drop))

theorem Warrant.nextBase (h : Warrant E i s z₀) (k : Warrant E i s z₁)
    (p : SameSlip E s z₀ z₁) (c : Built E i s) :
    Enlarges E i (s.atHome z₀) (s.atHome z₁) unitRow unitRow ∧
    Same E (s.atHome z₀).room.pt (s.atHome z₁).room.pt i :=
  c.book.display.changeAge (.refl E) h.age k.age p.age

theorem SameSlip.rev (p : SameSlip E s z₀ z₁) (c : Built E i s)
    (h : Warrant E i s z₀) (k : Warrant E i s z₁) :
    SameSlip E s z₁ z₀ := by
  let u := (h.nextBase k p c).2
  let j {a : Obj X} (v : Form E a i) :=
    sameDomain u h.via.obeys.dst.site.points k.via.obeys.dst.site.points v
  exact ⟨p.age.rev,p.via.rev.conv (j c.book.home.site.points),p.anchor.rev,
    p.test.rev.conv (j c.baseOK.small),p.note.rev⟩

theorem SameSlip.proceed (p : SameSlip E s z₀ z₁) (c : Built E i s)
    (h : Warrant E i s z₀) (k : Warrant E i s z₁) :
    Proceed E i s z₀ z₁ := by
  let u := c.book.home.site
  let d := (h.nextBase k p c).1.down
  let a := (u.stay (.refl E) h.anchor).byEq (u.sameAt (u.paths h.anchor)
    h.anchor k.anchor p.anchor)
  refine ⟨a,c.expansion h k p.note,unitRow,⟨h.via,k.via,d,?_⟩,?_⟩
  · refine eqPass u (h.via.obeys.compose d).view.maps k.via.obeys.view.maps ?_
    intro Y L m x r x₀
    let v := d.view.maps r x₀
    exact arrowEq (d.src.site.points.wk r) (u.points.wk r) (p.via.pull r) v v.same
  · intro Y L m x r x₀ t
    let v := d.view.maps r x₀
    let b := c.baseOK.pull r
    let z := use (d.src.site.points.wk r) b.small (h.test.pull r) v
    let q := arrowEq (d.src.site.points.wk r) b.small (p.test.pull r) v v.same
    exact t.byEq (arrowEq b.small (univ L i) b.read.same z q).rev

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 旧年龄由任一登记位命名时，直接把同项改读成该登记位的地址。 -/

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

def Slip.atAge (z : Slip X) (t : Obj X) : Slip X := { z with age := t }

theorem Warrant.saved (u : Warrant E i s z₀) (p : EqAt E z₀.age t s.token) :
    SameSlip E s z₀ (z₀.atAge t) :=
  ⟨p,u.via.term.same,u.anchor.same,u.test.same,u.note.same⟩

theorem Warrant.retime (h : Warrant E i s z₀) (c : Built E i s)
    (t₀ : TermAt E t s.token) (p : EqAt E z₀.age t s.token) :
    Warrant E i s (z₀.atAge t) := by
  obtain ⟨l,u⟩ := c.book.display.changeAge (.refl E) h.age t₀ p
  refine ⟨t₀,?_,Copy.relink l u h.via,h.anchor,
    h.test.conv (sameDomain u l.down.src.site.points l.down.dst.site.points c.baseOK.small),
    ?_,?_,?_⟩
  · obtain ⟨x,x₀,e⟩ := h.booked
    exact ⟨x,x₀,e.thenEq p⟩
  · exact h.note
  · intro Y L m v w r v₀ w₀ b
    exact h.persist r (l.down.view.maps r v₀) (l.down.view.maps r w₀)
      (l.down.view.future r v₀ w₀ b)
  · exact fun r v₀ => h.valid r (l.down.view.maps r v₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end
