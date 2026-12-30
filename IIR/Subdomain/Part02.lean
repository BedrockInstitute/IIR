import IIR.Subdomain.Part01

set_option autoImplicit false

section
/-! 小位置的最后两项判据都在原层表述。 -/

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

def travelsIn (M : Room X) (H : Row X) : Question X :=
  Question.eachPair M.pt M.pt fun z u v => M.rel z u v ⟶ H z u ⟶ H z v

theorem sayTravels (u : Site E i M) (l : Fits E M i H) :
    Say E i (fun L m => Travels L (M.to m) (H ∘ m)) := by
  have v : Say E i (travelsIn M H) := by
    apply Say.pairAt u.points u.points
    intro Y L m x y e h k
    exact (funSpace (u.passage e h k) (funSpace (l e h) (l e k))).level (by simp)
  refine v.congr ?_
  intro Y L m r
  constructor
  · intro s Z K n x y t x₀ y₀
    let p := r.comp t
    exact (Question.sayTwo (u.passage p x₀ y₀) (l p x₀) (l p y₀)).mp (s t x₀ y₀) (.refl K)
  · intro s Z K n x y t x₀ y₀
    let p := r.comp t
    refine (Question.sayTwo (u.passage p x₀ y₀) (l p x₀) (l p y₀)).mpr ?_
    intro W J h a
    exact s (t.comp a) (x₀.pull a) (y₀.pull a)

structure Confirm (E : Base X) (s : Booklet X) (z : Slip X) : Prop where
  moves : Travels E (s.atHome z).room (s.given z)
  based : Based E s z

theorem sayConfirm (c : Built E i s) (u : Link E i s.origin (s.atHome z₀) z₀.via)
    (x₀ : Here E s.origin.room z₀.anchor)
    (t : TermAt E z₀.test (line (s.atHome z₀).room.pt s.width)) :
    Say E i (fun L m => Confirm L (s.to m) (z₀.to m)) := by
  let p := u.obeys.dst.site
  have l : Fits E (s.atHome z₀).room i (s.given z₀) := by
    intro Y L m v r v₀
    let a := c.baseOK.pull r
    exact use a.small (univ L i) a.read (use (p.points.wk r) a.small (t.pull r) v₀)
  have h : Fits E (s.atHome z₀).room i
      (raw (eval z₀.via) (right s.origin.room.rel z₀.anchor)) := by
    intro Y L m v r v₀
    exact u.obeys.src.site.passage r (x₀.pull r) (u.obeys.view.maps r v₀)
  refine ((sayTravels p l).pair (sayBinds p l h)).congr ?_
  intro Y L m r
  exact ⟨fun q => ⟨q.1,q.2⟩,fun q => ⟨q.moves,q.based⟩⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 两份同项登记顺次合成到另一份时，在第一份小位置上比较所有依赖字段。 -/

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

theorem SameSlip.chain (p : SameSlip E s z₀ z₁) (q : SameSlip E s z₁ z₂) (c : Built E i s)
    (a : Warrant E i s z₀) (b : Warrant E i s z₁) :
    SameSlip E s z₀ z₂ := by
  let u := (a.nextBase b p c).2.rev
  let j {d : Obj X} (w : Form E d i) :=
    sameDomain u b.via.obeys.dst.site.points a.via.obeys.dst.site.points w
  exact ⟨p.age.thenEq q.age,p.via.thenEq (q.via.conv (j c.book.home.site.points)),
    p.anchor.thenEq q.anchor,p.test.thenEq (q.test.conv (j c.baseOK.small)),
    p.note.thenEq q.note⟩

structure OpenSeat (E : Base X) (i : Nat) (s : Booklet X) (L : Base Y)
    (m : Y → X) (z : Slip Y) : Prop where
  known : Built E i s
  path : Arrow L E m
  lives : Warrant L i (s.to m) z
  code : Parcel.Code E i L m
  enter : ∀ {Y' : Type} {K : Base Y'} {n : Y' → X} {w : Slip Y'},
    Arrow K E n → Warrant K i (s.to n) w →
    ∃ ξ, Arrow K L ξ ∧ m ∘ ξ = n ∧ SameSlip K (s.to n) w (z.to ξ)

theorem OpenSeat.recode {w : Slip Y} (u : OpenSeat E i s L m w)
    {k v : Z → Y} (p : Change K L k v) :
    SameSlip K (s.to (m ∘ k)) (w.to k) (w.to v) := by
  let c := u.known.pull u.path
  let h := u.lives.via.obeys.dst.site
  let j := c.book.home.site.points
  exact ⟨p.onValue c.book.display.form u.lives.age,
    p.onValue (funSpace h.points j) u.lives.via.term,p.onValue j u.lives.anchor,
    p.onValue (funSpace h.points c.baseOK.small) u.lives.test,
    p.onValue (funSpace c.baseOK.small c.baseOK.small) u.lives.note⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 将开放分量列封装成原层的一份实际位置码。用原判断相等比较位置，不对见证作唯一性假设。 -/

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

def showSlip (z : Slip (X × Term)) (m : Y → X) (v : Obj Y) :=
  z.to (fun y => (m y,v y))

structure Serial (E : Base X) (i : Nat) (s : Booklet X) (V : Obj X) (z : Slip (X × Term))
    : Prop where
  known : Built E i s
  head : Form E V i
  lives : Warrant head.bind i (s.to Prod.fst) z
  emit : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Slip Y},
    Arrow L E m → Warrant L i (s.to m) u →
    ∃ v, TermAt L v (V ∘ m) ∧ ∀ {Z : Type} {K : Base Z} {n : Z → Y} {w : Obj Z},
      Arrow K L n → TermAt K w (V ∘ m ∘ n) → EqAt K (v ∘ n) w (V ∘ m ∘ n) →
        SameSlip K (s.to (m ∘ n)) (u.to n) (showSlip z (m ∘ n) w)

theorem Serial.sits {z : Slip (X × Term)}
    (c : Serial E i s V z) (r : Arrow L E m) (u : Obj Y) (p : TermAt L u (V ∘ m)) :
    Warrant L i (s.to m) (showSlip z m u) :=
  c.lives.pull (along r c.head p)

theorem OpenSeat.serial {w : Slip Y} (u : OpenSeat E i s L m w) :
    ∃ V z, Serial E i s V z := by
  obtain ⟨V,z,η,j⟩ := u.code
  have e : m ∘ η = Prod.fst := funext j.tail
  have c : Warrant j.head.bind i (s.to (m ∘ η)) (w.to η) := u.lives.pull j.inspect
  rw [e] at c
  refine ⟨V,_,u.known,j.head,c,?_⟩
  intro Z K n w₁ r t
  obtain ⟨ξ,k,rfl,h₀⟩ := u.enter r t
  refine ⟨_,j.join.pull k,?_⟩
  intro Y' L' n' y' p y₀ f
  let δ := j.taken (k.comp p) y₀ f
  exact (h₀.pull p).chain (u.recode δ) (u.known.pull (r.comp p)) (t.pull p)
    (u.lives.pull (k.comp p))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在原位置层，按指定的登记年龄、投影、锚点、正前提程序和拒绝条款程序依赖取积。 -/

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

set_option maxHeartbeats 1000000 in
theorem Built.openSeat (c : Built E i s) :
    ∃ (Y : Type) (L : Base Y) (m : Y → X) (z : Slip Y), OpenSeat E i s L m z := by
  let w := c.baseOK.small
  let h := c.book.display
  let x := use (w.wk w.drop) (h.form.wk w.drop) (c.book.ages.pull w.drop) w.var
  let d := h.atSite w.drop x
  let a₀ := c.book.home
  let j := (funSpace d.site.points (a₀.site.points.wk w.drop)).level (Nat.max_self i)
  let l := w.drop.comp j.drop
  let u := d.pull j.drop
  obtain ⟨_,t⟩ := inspectLink (a₀.toInOrder.pull l) ⟨u.name,u.legends⟩ j.var
  have k := (t.read t.form.drop).mp ⟨_,t.form.var⟩
  let r := l.comp t.form.drop
  let a := a₀.site.points.wk r
  let e := r.comp a.drop
  let b := (funSpace (d.site.points.wk (j.drop.comp (t.form.drop.comp a.drop)))
    (w.wk e)).level (Nat.max_self i)
  let v := e.comp b.drop
  let g := (funSpace (w.wk v) (w.wk v)).level (Nat.max_self i)
  let m := v.comp g.drop
  let p := a.drop.comp (b.drop.comp g.drop)
  let f := t.form.drop.comp p
  let n := j.drop.comp f
  let z : Slip ((((((X × Term) × Term) × Term) × Term) × Term) × Term) := Slip.mk (act (s.date ∘ Prod.fst) Prod.snd ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst)
    (Prod.snd ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst)
    (Prod.snd ∘ Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) Prod.snd
  obtain ⟨_,t'⟩ := sayConfirm (z₀:=z) (c.pull m) (k.2.pull p)
    (a.var.pull (b.drop.comp g.drop)) (b.var.pull g.drop)
  have a' := (t'.read t'.form.drop).mp ⟨_,t'.form.var⟩
  let d' := t'.form.drop
  let g' := n.comp d'
  have q := Parcel.Code.join w (Parcel.Code.join j (Parcel.Code.join t.form
    (Parcel.Code.join a (Parcel.Code.join b (Parcel.Code.join g (Parcel.sealedAt t'.form))))))
  refine ⟨_,t'.form.bind,_,z.to Prod.fst,c,m.comp d',⟨x.pull g',
    ⟨_,w.var.pull g',(x.pull g').same⟩,k.2.pull (p.comp d'),
    a.var.pull (b.drop.comp (g.drop.comp d')),b.var.pull (g.drop.comp d'),g.var.pull d',
    a'.moves,a'.based⟩,q,?_⟩
  intro Y L o y j' y₀
  obtain ⟨v,v₀,k'⟩ := y₀.booked
  let r₁ := along j' w v₀
  let l₁ := y₀.retime (c.pull j') (x.pull r₁) k'.rev
  let r₂ := along r₁ j l₁.via.term
  obtain ⟨_,s₀⟩ := (t.read r₂).mpr ⟨d.pull r₁,l₁.via⟩
  let r₃ := along r₂ t.form s₀
  let r₄ := along r₃ a l₁.anchor
  let r₅ := along r₄ b l₁.test
  let r₆ := along r₅ g l₁.note
  obtain ⟨_,s₁⟩ := (t'.read r₆).mpr ⟨l₁.persist,l₁.valid⟩
  exact ⟨_,along r₆ t'.form s₁,rfl,y₀.saved k'.rev⟩

theorem Built.serial (c : Built E i s) : ∃ V z, Serial E i s V z := by
  obtain ⟨_,_,_,_,l⟩ := c.openSeat
  exact l.serial

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从原层登记册构造内域的原层位置空间。每个位置、每次迁移与每处停止都有原判断解释。 -/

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

def reckoned (i : Nat) (s : Booklet X) (z : Slip (X × Term)) : TestAt X :=
  fun L m x => Ends L i (s.to m) (showSlip z m x)
def allowed (i : Nat) (s : Booklet X) (z : Slip (X × Term)) : CheckAt X :=
  fun L m x y => Proceed L i (s.to m) (showSlip z m x) (showSlip z m y)

structure Counter (X : Type) where
  width : Obj X
  log : Slip (X × Term)
  path : Obj X
  paid : Obj X

def Counter.to (c : Counter X) (m : Y → X) : Counter Y :=
  ⟨c.width ∘ m,c.log.to (changed m),c.path ∘ m,c.paid ∘ m⟩
def Counter.entry (c : Counter X) (t : Obj X) := showSlip c.log id t
def Counter.room (c : Counter X) := Terrain.build c.width c.path c.paid

structure Counting (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) : Prop where
  table : Serial E i s c.width c.log
  moving : Binary E i c.width c.width c.path (allowed i s c.log)
  stop : Unary E i c.width c.paid (reckoned i s c.log)

theorem Built.counter (p : Built E i s) : ∃ c, Counting E i s c := by
  obtain ⟨V,z,t⟩ := p.serial
  obtain ⟨a,h⟩ := describeTwo (D:=allowed i s z) t.head t.head fun r x₀ y₀ =>
    Warrant.smallStep (p.pull r) (t.sits r _ x₀) (t.sits r _ y₀)
  obtain ⟨q,k⟩ := describe (D:=reckoned i s z) t.head fun r x₀ =>
    Warrant.smallStop (p.pull r) (t.sits r _ x₀)
  exact ⟨⟨V,z,a,q⟩,t,h,k⟩

variable {u₀ : Counter X}

theorem Counting.fields (c : Counting E i s u₀) :
    Terrain.Fields E i u₀.width u₀.path u₀.paid :=
  ⟨c.table.head,c.moving.formed,c.stop.formed⟩

theorem Counting.coded (c : Counting E i s u₀) : MarkedRoom E i u₀.room :=
  ⟨_,_,_,c.fields,rfl⟩

theorem Counting.site (c : Counting E i s u₀) : Site E i u₀.room := by
  refine ⟨c.fields.unpack,?_,?_,?_⟩
  · intro Y L m x e h
    exact (c.moving.read e h h).mpr (.stay (c.table.sits e x h))
  · intro Y L m x y z e h k l u v
    exact (c.moving.read e h l).mpr
      (Proceed.chain (c.table.sits e x h) (c.table.sits e y k) (c.table.sits e z l)
        ((c.moving.read e h k).mp u) ((c.moving.read e k l).mp v))
  · intro Y L m x y e h k l u
    exact (c.stop.read e k).mpr (Proceed.pay (c.table.known.pull e)
      (c.table.sits e x h) (c.table.sits e y k) ((c.moving.read e h k).mp l)
      ((c.stop.read e h).mp u))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 任意换基及按实到登记位置回写。双向关系只取实位置互达，允许多份定义相等的表示。 -/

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

theorem Serial.pull {z : Slip (X × Term)} (t : Serial E i s V z) (r : Arrow L E m) :
    Serial L i (s.to m) (V ∘ m) (z.to (changed m)) :=
  ⟨t.known.pull r,t.head.wk r,t.lives.pull (r.pair t.head),fun k => t.emit (r.comp k)⟩

namespace Counting

variable (p₀ : Counting E i s c)
include p₀

theorem pull (r : Arrow L E m) : Counting L i (s.to m) (c.to m) :=
  ⟨p₀.table.pull r,⟨p₀.moving.formed.pull r,fun k => p₀.moving.read (r.comp k)⟩,
    ⟨p₀.stop.formed.pull r,fun k => p₀.stop.read (r.comp k)⟩⟩

theorem actual (x₀ : Here E c.room x) : Warrant E i s (c.entry x) :=
  p₀.table.sits (.refl E) x x₀

theorem direction (x₀ : Here E c.room x) (y₀ : Here E c.room y) :
    Way E c.room x y ↔ Proceed E i s (c.entry x) (c.entry y) :=
  p₀.moving.read (.refl E) x₀ y₀

theorem finished (x₀ : Here E c.room x) :
    Halt E c.room x ↔ Ends E i s (c.entry x) :=
  p₀.stop.read (.refl E) x₀

theorem registerAt (p : Warrant E i s z₀) : ∃ x, Here E c.room x ∧
    SameSlip E s z₀ (c.entry x) ∧
    Proceed E i s z₀ (c.entry x) ∧ Proceed E i s (c.entry x) z₀ := by
  obtain ⟨x,h,e⟩ := p₀.table.emit (.refl E) p
  have t : SameSlip E s z₀ (c.entry x) := e (.refl E) h h.same
  let v := p₀.actual h
  let k := p₀.table.known
  exact ⟨x,h,t,t.proceed k p v,(t.rev k p v).proceed k v p⟩

theorem dial (x₀ : Here E c.room x) (p : Warrant E i s z₀)
    (h : Proceed E i s (c.entry x) z₀) :
    ∃ y, Here E c.room y ∧ Way E c.room x y ∧ SameSlip E s z₀ (c.entry y) ∧
      Proceed E i s z₀ (c.entry y) ∧ Proceed E i s (c.entry y) z₀ := by
  obtain ⟨y,y₀,j,f,g⟩ := p₀.registerAt p
  exact ⟨y,y₀,(p₀.direction x₀ y₀).mpr
    (Proceed.chain (p₀.actual x₀) p (p₀.actual y₀) h f),j,f,g⟩

end Counting
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 给定锚点在原场已终结时，登记位置也终结。这里只取该位置已有的登记码作为单点询问输入。 -/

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

def Counter.home (c : Counter X) : Row X := fun r t => c.log.anchor (r,t)

theorem Warrant.fromEmpty (c₀ : Built E i s) (p : Warrant E i s z₀)
    (h₀ : Binds E (s.atHome z₀).room (s.given z₀) (s.atHome z₀).room.stop) :
    Ends E i s z₀ := by
  obtain ⟨x,x₀,_⟩ := p.booked
  refine Warrant.hit c₀ p x₀ ?_
  intro Y L m y σ v r _ _ k v₀ h
  let u := ((Warrant.source c₀ p).pull r).compose k.view
  let q := (c₀.book.names.toBranches.code p.note x₀).pull r
  exact (Guard.fixed (Guard.along u) q).crash k.dst.site v₀
    (k.view.finish (.refl L) v₀ (h₀ r (k.view.maps (.refl L) v₀) h))

theorem Warrant.anchorPaid (c₀ : Built E i s) (p : Warrant E i s z₀)
    (h₀ : Halt E s.origin.room z₀.anchor) :
    Ends E i s z₀ := by
  refine Warrant.fromEmpty c₀ p ?_
  intro Y L m v r v₀ l
  let k := p.via.obeys.view
  exact k.finish r v₀ (k.source.pass r (p.anchor.pull r) (k.maps r v₀) (p.valid r v₀ l)
    (h₀.pull r))

theorem Counting.view (p : Counting E i s c) :
    View E i i s.origin.room c.room c.home := by
  refine ⟨p.table.known.book.home.site,p.site,?_,?_,?_⟩
  · exact fun r x₀ => (p.table.sits r _ x₀).anchor
  · exact fun r x₀ y₀ h => ((p.moving.read r x₀ y₀).mp h).rising
  · exact fun r x₀ h => (p.stop.read r x₀).mpr
      (Warrant.anchorPaid (p.table.known.pull r) (p.table.sits r _ x₀) h)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 条件满足时的守卫实读数只须遍历已登记年龄和实际小链接，给出原层命题。 -/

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

def reportAt (i : Nat) (M : Room X) (π H : Row X) (x : Obj X) : Report X :=
  fun L m d f => Binds L d.room (raw (eval f) (H ∘ m))
    (meaning i (M.to m) d.room (raw (eval f) (π ∘ m)) (x ∘ m))

theorem localReport (d₀ : Display E i d T b₀ l₀) (p : InOrder E i a)
    (k : Form E W i) (l : TermAt E D (line W T))
    (h₀ : Fits E a.room i H) (q₀ : View E i i M a.room π)
    (x₀ : TermAt E x (localNames i M)) :
    Say E i (everyAge i a b₀ D W (reportAt i M π H x)) := by
  refine smallLinks d₀ p k l ?_
  intro Y L m w f r _ g
  let u := g.obeys.view
  let v := (q₀.pull r).compose u
  have j : Fits L (age b₀ D m w).room i (meaning i (M.to m) (age b₀ D m w).room (raw (eval f) (π ∘ m)) (x ∘ m)) := (Guard.fixed (Guard.along v) (x₀.pull r)).typed
  refine (sayBinds u.target (u.form (h₀.pull r)) j).congr ?_
  intro Z K n e
  unfold bindsAt atLink reportAt
  rw [meaningMove]
  rfl

theorem alongId (h : Enlarges E i d e unitRow unitRow) :
    OpenMap E i d.room e.room unitRow := by
  refine ⟨h.down.view,?_,?_⟩
  · exact fun r v₀ => h.start.finish r (h.down.view.maps r v₀)
  · intro Y L m v w r v₀ w₀ z
    exact ⟨_,h.start.maps r w₀,h.start.future r (h.down.view.maps r v₀) w₀ z,w₀.same⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一激活条件在实际投影和投影程序之间的转移。解码守卫时，年龄替换用双向恒等投影。 -/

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

theorem readProjection (u : View E i i M a.room π) (x₀ : TermAt E x (localNames i M))
    (v : Travels E a.room H) (l : Projection E i a d σ)
    (h : Binds E d.room (raw (eval (graph σ)) H)
      (meaning i M d.room (raw (eval (graph σ)) π) x))
    (y₀ : Here E d.room y) (z : Has E H (atW σ y)) :
    Has E (meaning i M d.room (raw σ π) x) y := by
  let p := l.asLink.obeys.view
  let b := eqPass l.src.site p.maps l.view.maps
    (expandGraph l.src.site l.dst.site l.view.maps)
  let k := v (.refl E) (l.view.old y₀) (p.old y₀) (b.backward (.refl E) y₀) z
  exact (parallelMeaning (u.compose p) (u.compose l.view) (b.aim u p.maps l.view.maps)
    x₀ (.refl _) y₀).mp (h (.refl E) y₀ k)

theorem fromReport (d₀ : Display E i d T b₀ l₀)
    (k : Form E W i) (l : TermAt E D (line W T))
    (v : Travels E a.room H) (q₀ : View E i i M a.room π)
    (x₀ : TermAt E x (localNames i M))
    (p : everyAge i a b₀ D W (reportAt i M π H x) E id) :
    ActiveHere E i M a π H T b₀ W D x := by
  intro Y L m z σ y r z₀ z₁ u y₀ t
  obtain ⟨w,w₀,e⟩ := z₁
  let b := use (k.wk r) (d₀.form.wk r) (l.pull r) w₀
  let h := (d₀.changeAge r z₀ b e.rev).1
  let o := (d₀.changeAge r b z₀ e).1
  let j := u.compose h.down
  let d := (q₀.pull r).compose j.view
  let g := alongId o
  let f := g.maps (.refl L) y₀
  let d₁ := d₀.atSite r z₀
  let t₁ := readProjection (E:=L) (H:=H ∘ m) (σ:=σ) (y:=y)
    (a:=a.to m) (d:=age b₀ D m w) (q₀.pull r) (x₀.pull r) (v.pull r) j
    (p r w₀ j.asLink) f t
  exact (g.keeps d₁.name d (x₀.pull r)).liftAt g.toView y₀ t₁

end Dates
end Survey
end Place

end IIR.Mahlo

end
