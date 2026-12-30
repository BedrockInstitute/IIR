import IIR.Transfer.Part01

set_option autoImplicit false

section
/-! 外场的前进关系在原演算内可写。量化投影的实际图，借原场的双向可达处理图与函数的差别。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

open Survey.Dates

def Later (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p q : World X) :=
  ∃ σ, Step E i M a π p q σ

theorem Step.quote (h : Step E i M a π p q σ) (s : Valid E i M a π p) :
    Step E i M a π p q (eval (graph σ)) := by
  let k := h.ride.projection
  refine ⟨h.ride.actual,h.advance,?_,h.admits⟩
  intro Y L m w r w₀ z
  exact s.rising r (k.view.maps r w₀) (k.asLink.obeys.view.maps r w₀)
    ((matchGraph k).backward r w₀) (h.keeps r w₀ z)

theorem stepAt (s : Valid E i M a π p) (v : Valid E i M a π q)
    (h : MapTo E p.field.room q.field.room σ) :
    Say E (i+1) (fun L m => Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) (q.to m) (σ ∘ m)) := by
  let u := s.origin.target.passage (.refl _) s.root v.root
  have l : Fits E q.field.room i (Place.raw σ p.test) :=
    fun ⦃_ _ _ _⦄ r w => s.small r (h r w)
  let j := ((Ride.ask s.connect v.connect h).pair
    ((Say.embody u).pair (sayBinds v.localSite.site v.small l))).ascend
  refine (j.pair (admitsAt s.origin s.connect.obeys.src s.prompt v.prompt)).congr ?_
  intro Y L m r
  exact ⟨fun z => ⟨z.1.1,z.1.2.1,z.1.2.2,z.2⟩,fun z =>
    ⟨⟨z.ride,z.advance,z.keeps⟩,z.admits⟩⟩

theorem laterAt (s : Valid E i M a π p) (v : Valid E i M a π q) :
    Say E (i+1) (fun L m => Later L i (M.to m) (a.to m) (π ∘ m) (p.to m) (q.to m)) := by
  let a₀ := s.localSite.site.points
  let b := v.localSite.site.points
  let l := (funSpace b a₀).level (Nat.max_self i)
  have h : MapTo l.bind (p.field.room.to Prod.fst) (q.field.room.to Prod.fst)
      (eval Prod.snd) := by
    intro Y L m w r w₀
    exact use (b.wk (l.drop.comp r)) (a₀.wk (l.drop.comp r)) (l.var.pull r) w₀
  refine (Say.reply l (stepAt (s.pull l.drop) (v.pull l.drop) h) (Nat.le_succ i)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨x,_,k⟩
    exact ⟨_,k⟩
  · rintro ⟨σ,k⟩
    exact ⟨_,k.ride.projection.asLink.term,k.quote (s.pull r)⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 每条局部事实都可以在原演算内询问。条件在后继投影上判断，逐点验证其图的读法。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

open Survey.Dates

def visible (i : Nat) (M : Room X) (π H : Place.Row X) (x : Obj X) : Demand X :=
  fun L m d σ => Binds L d.room (Place.raw σ (H ∘ m))
    (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (x ∘ m))

theorem inspectVisible (M : Room X) (π H : Place.Row X) (x : Obj X) (m : Y → X)
    (d : Field Y) (σ : Place.Row Y) (i : Nat) :
    Eq (α:=Question Y) (inspectAt (visible i M π H x) m d σ)
    (fun L n => Binds L (d.room.to n) (Place.raw σ (H ∘ m) ∘ n)
      (meaning i ((M.to m).to n) (d.room.to n) (Place.raw σ (π ∘ m) ∘ n) ((x ∘ m) ∘ n))) :=
  rfl

theorem look (s : View E i i M a.room π) (a₀ : InOrder E i a)
    (t : Fits E a.room i H) (l : Travels E a.room H)
    (x₀ : TermAt E x (localNames i M)) :
    Say E (i+1) (channels i a (visible i M π H x)) := by
  apply scan a₀
  · intro Y L m d σ r _ h
    rw [inspectVisible]
    let v := (s.pull r).compose h.view
    have z : Fits L d.room i (Place.raw σ (H ∘ m)) :=
      fun ⦃_ _ _ _⦄ j w => t (r.comp j) (h.view.maps j w)
    let b := sayBinds h.dst.site z (original v (x₀.pull r)).row.typed
    refine b.ascend.congr ?_
    intro Z K n _
    unfold bindsAt
    rw [meaningMove]
  · intro Y L m d σ r _ h b Z K n w j w₀ z
    let v := s.pull r
    let g := matchGraph h
    let k := h.asLink.obeys.view
    have e := parallelMeaning (v.compose k) (v.compose h.view)
      (g.aim v k.maps h.view.maps) (x₀.pull r) j w₀
    exact e.mp (b j w₀ (l (r.comp j) (h.view.maps j w₀) (k.maps j w₀) (g.backward j w₀) z))

theorem liveAt (s : Valid E i M a π p) (x₀ : TermAt E x (localNames i M)) :
    Say E (i+1) (fun L m => Live L i (M.to m) (π ∘ m) (p.to m) (x ∘ m)) := by
  refine (look s.view s.localSite.toInOrder s.small s.rising x₀).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n d σ w j d₀ b w₀ z
    exact h j d₀ b (.refl _) w₀ z
  · intro h Z K n d σ j d₀ b V B o w c w₀
    rw [meaningMove]
    exact h (j.comp c) (d₀.pull c) (b.pull c) w₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在开放语境中替换整份位置，保留投影、锚点、条件及旧请求。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

open Grove

theorem admitsEq (s : View E i i M a.room π) (h : TermAt E f (queries i M))
    (k : TermAt E g (queries i M)) (c : EqAt E f g (queries i M)) :
    Admits E i M a π f g := by
  intro Y L m d σ x w r _ z x₀ w₀ p
  let v := (s.pull r).compose z.view
  have e : EqAt L (act (f ∘ m) x) (act (g ∘ m) x) (localNames i (M.to m)) :=
    arrowEq (read v).namesTy (read v).syntaxTy (c.pull r) x₀ x₀.same
  exact p.byEq ((read v).guardEq (appliedAt v (h.pull r) x₀)
    (appliedAt v (k.pull r) x₀) e w₀)

theorem testChange {r l : Y → X} (h : Change L E r l)
    (s : Site E i M) (b : Fits E M i H) {w : Obj Y} (w₀ : Here L (M.to r) w) :
    Same L (atW (H ∘ r) w) (atW (H ∘ l) w) i :=
  (h.more s.points w₀ (w₀.conv (h.atType s.points)) w₀.same).atType
    (b s.points.drop s.points.var)

theorem byChange {r l : Y → X} (h : Change L E r l) (s : Valid E i M a π p)
    (t : Valid L i (M.to r) (a.to r) (π ∘ r) (p.to l)) :
    Step L i (M.to r) (a.to r) (π ∘ r) (p.to r) (p.to l) unitRow := by
  let c := s.pull h.fst
  let u := c.origin.target
  let z := (replacer s.localSite.toInOrder h).down
  let j := h.onValue s.origin.target.points s.root
  let b := (u.stay (.refl L) c.root).byEq (u.sameAt (u.paths c.root) c.root t.root j)
  refine ⟨⟨c.connect,t.connect,z,
    eqPass u (c.connect.obeys.compose z).view.maps t.connect.obeys.view.maps
      (located s.localSite.toInOrder h s.origin.target s.connect.term)⟩,b,?_,
    admitsEq c.origin c.prompt t.prompt (h.onValue (queryType s.origin.source) s.prompt)⟩
  intro Z K n w e w₀ q
  exact q.byEq (testChange (Survey.through h e) s.localSite.site s.small
    (z.view.maps e w₀)).rev

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 将任意小条件写作程序的赋值。原位置与编译后的位置可以相互前进。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

def rewriteTest (p : World X) := {p with test := eval (graph p.test)}

theorem sameTest {w : Obj Y} (s : Valid E i M a π p) (r : Arrow L E m) (w₀ : Here L (p.field.room.to m) w) :
    Same L (atW ((rewriteTest p).test ∘ m) w) (atW (p.test ∘ m) w) i := by
  let b := s.localSite.site.points.wk r
  exact Script.beta b (univ b.bind i) (s.small (r.comp b.drop) b.var) w₀

theorem Valid.quote (s : Valid E i M a π p) :
    Valid E i M a π (rewriteTest p) ∧ Quoted E i (rewriteTest p) ∧
      Step E i M a π p (rewriteTest p) unitRow ∧ Step E i M a π (rewriteTest p) p unitRow := by
  let b := s.localSite.site.points
  have l : TermAt E (graph p.test) (line p.field.room.pt (hold (U i))) :=
    funLam b (univ E i) (s.small b.drop b.var)
  refine ⟨⟨s.origin,s.localSite,s.connect,s.root,asFits s.localSite.site l,?_,?_,s.prompt⟩,
    ⟨_,l,rfl⟩,⟨s.self.ride,s.self.advance,?_,s.self.admits⟩,
    ⟨s.self.ride,s.self.advance,?_,s.self.admits⟩⟩
  · intro Y L m v w r v₀ w₀ t z
    exact (s.rising r v₀ w₀ t (z.byEq (sameTest s r v₀))).byEq (sameTest s r w₀).rev
  · intro Y L m w r w₀ z
    exact s.above r w₀ (z.byEq (sameTest s r w₀))
  · intro Y L m w r w₀ z
    exact z.byEq (sameTest s r w₀)
  · intro Y L m w r w₀ z
    exact z.byEq (sameTest s r w₀).rev

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 把任意实位置送入一个实代码。代表位置可继承前提，终结又可由代表退回原位置。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

def atCode (r : World (X × Term)) (m : Y → X) (x : Obj Y) :=
  r.to (fun y => (m y,x y))

structure Desk (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (I : Obj X) (r : World (X × Term)) : Prop where
  form : Form E I (i+1)
  point : Valid form.bind i (M.to Prod.fst) (a.to Prod.fst) (π ∘ Prod.fst) r
  place : ∀ {Y : Type} {L : Base Y} {m : Y → X} {p : World Y}, Arrow L E m →
    Valid L i (M.to m) (a.to m) (π ∘ m) p →
    ∃ x, TermAt L x (I ∘ m) ∧
      Step L i (M.to m) (a.to m) (π ∘ m) p (atCode r m x) unitRow ∧
      (Stop L i (M.to m) (π ∘ m) (atCode r m x) → Stop L i (M.to m) (π ∘ m) p)

variable {r : World (X × Term)}
theorem Desk.valid (h : Desk E i M a π I r) (g : Arrow L E m) {x : Obj Y}
    (u : TermAt L x (I ∘ m)) :
    Valid L i (M.to m) (a.to m) (π ∘ m) (atCode r m x) :=
  h.point.pull (Mahlo.along g h.form u)

theorem originalStop {r l : Y → X} (h : Grove.Change L E r l) (s : Valid E i M a π p)
    (z : Stop L i (M.to l) (π ∘ l) (p.to l)) :
    Stop L i (M.to r) (π ∘ r) (p.to r) := by
  obtain ⟨_,t⟩ := s.terminal
  exact (t.read h.fst).mp (((t.read h.snd).mpr z).byEq (h.atType t.form).rev)

theorem desk (s : View E i i M a.room π) (a₀ : InOrder E i a) :
    ∃ I r, Desk E i M a π I r := by
  obtain ⟨Y,L,m,p,h⟩ := positions s a₀
  obtain ⟨I,z,d,b⟩ := h.code
  have e : m ∘ d = Prod.fst := funext b.tail
  have l : Valid b.head.bind i (M.to (m ∘ d)) (a.to (m ∘ d)) (π ∘ m ∘ d) (p.to d) :=
    h.point.pull b.inspect
  rw [e] at l
  refine ⟨I,_,b.head,l,?_⟩
  intro Z K n q j v
  obtain ⟨u,u₀,h₀,h₁⟩ := v.quote
  obtain ⟨w,y,rfl,k⟩ := h.full j u u₀
  let g := b.join.pull y
  let c := b.taken y g g.same
  let f := Mahlo.along j b.head g
  have v' := l.pull f
  refine ⟨_,g,?_,?_⟩
  · have l₀ := byChange c h.point v'
    rw [k] at l₀
    exact h₀.compose l₀ v u v'
  · intro t
    apply h₁.pay u v
    rw [← k]
    let o := fun q => d (m (w q),z (w q))
    have y' : m ∘ o = m ∘ w := funext fun q => b.tail (m (w q),z (w q))
    apply originalStop (l:=o) c h.point
    change Stop K i (M.to (m ∘ o)) (π ∘ (m ∘ o)) (p.to o)
    rw [y']
    exact t

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 完整外场的位置、前进和终结都在大一级。外层关系可按原位置逐项读回。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

structure Table (X : Type) where
  width : Obj X
  log : World (X × Term)
  path : Obj X
  paid : Obj X

def Table.to (c : Table X) (m : Y → X) : Table Y :=
  ⟨c.width ∘ m,c.log.to (changed m),c.path ∘ m,c.paid ∘ m⟩
def Table.entry (c : Table X) (x : Obj X) := atCode c.log id x
def Table.room (c : Table X) := Terrain.build c.width c.path c.paid

def payable (i : Nat) (M : Room X) (π : Place.Row X) (r : World (X × Term)) : TestAt X :=
  fun L m x => Stop L i (M.to m) (π ∘ m) (atCode r m x)
def forward (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (r : World (X × Term)) : CheckAt X :=
  fun L m x y => Later L i (M.to m) (a.to m) (π ∘ m) (atCode r m x) (atCode r m y)

structure Ledger (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) : Prop where
  table : Desk E i M a π c.width c.log
  moving : Binary E (i+1) c.width c.width c.path (forward i M a π c.log)
  stop : Unary E (i+1) c.width c.paid (payable i M π c.log)

theorem ledger (s : View E i i M a.room π) (a₀ : InOrder E i a) :
    ∃ c, Ledger E i M a π c := by
  obtain ⟨I,r,h⟩ := desk s a₀
  obtain ⟨z,t⟩ := describeTwo (D:=forward i M a π r) h.form h.form
    fun g x₀ y₀ => laterAt (h.valid g x₀) (h.valid g y₀)
  obtain ⟨x,v⟩ := describe (D:=payable i M π r) h.form
    fun g x₀ => (h.valid g x₀).terminal
  exact ⟨⟨I,r,z,x⟩,h,t,v⟩

variable {c : Table X}
theorem Ledger.fields (b : Ledger E i M a π c) :
    Terrain.Fields E (i+1) c.width c.path c.paid :=
  ⟨b.table.form,b.moving.formed,b.stop.formed⟩

theorem Ledger.site (b : Ledger E i M a π c) : Site E (i+1) c.room := by
  refine ⟨b.fields.unpack,?_,?_,?_⟩
  · intro Y L m x h x₀
    exact (b.moving.read h x₀ x₀).mpr ⟨_,(b.table.valid h x₀).self⟩
  · intro Y L m x y z h x₀ y₀ z₀ s t
    obtain ⟨_,u⟩ := (b.moving.read h x₀ y₀).mp s
    obtain ⟨_,v⟩ := (b.moving.read h y₀ z₀).mp t
    exact (b.moving.read h x₀ z₀).mpr ⟨_,u.compose v (b.table.valid h x₀)
      (b.table.valid h y₀) (b.table.valid h z₀)⟩
  · intro Y L m x y h x₀ y₀ s t
    obtain ⟨_,u⟩ := (b.moving.read h x₀ y₀).mp s
    exact (b.stop.read h y₀).mpr (u.pay (b.table.valid h x₀) (b.table.valid h y₀)
      ((b.stop.read h x₀).mp t))

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 实际的后继位置总可在外场用一个代码表示。退回只需传回终结。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

theorem Desk.pull (s : Desk E i M a π I r) (h : Arrow L E m) :
    Desk L i (M.to m) (a.to m) (π ∘ m) (I ∘ m) (r.to (changed m)) :=
  ⟨s.form.wk h,s.point.pull (h.pair s.form),fun j => s.place (h.comp j)⟩

namespace Ledger
variable (book : Ledger E i M a π c)
include book

theorem pull (h : Arrow L E m) : Ledger L i (M.to m) (a.to m) (π ∘ m) (c.to m) :=
  ⟨book.table.pull h,⟨book.moving.formed.pull h,fun j => book.moving.read (h.comp j)⟩,
    ⟨book.stop.formed.pull h,fun j => book.stop.read (h.comp j)⟩⟩

theorem actual (x₀ : Here E c.room x) : Valid E i M a π (c.entry x) :=
  book.table.valid (.refl E) x₀

theorem later (x₀ : Here E c.room x) (y₀ : Here E c.room y) :
    Way E c.room x y ↔ Later E i M a π (c.entry x) (c.entry y) :=
  book.moving.read (.refl E) x₀ y₀

theorem stopAt (x₀ : Here E c.room x) : Halt E c.room x ↔ Stop E i M π (c.entry x) :=
  book.stop.read (.refl E) x₀

theorem advance (x₀ : Here E c.room x) (v : Valid E i M a π p)
    (b : Step E i M a π (c.entry x) p σ) :
    ∃ y, Here E c.room y ∧ Way E c.room x y ∧ Step E i M a π p (c.entry y) unitRow ∧
      (Halt E c.room y → Stop E i M π p) := by
  obtain ⟨y,y₀,k,g⟩ := book.table.place (.refl E) v
  exact ⟨y,y₀,(book.later x₀ y₀).mpr ⟨_,b.compose k (book.actual x₀) v (book.actual y₀)⟩,k,
    fun h => g ((book.stopAt y₀).mp h)⟩

end Ledger

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在同一张大一级的表中表示全部守卫。未取双重否定前先逐点读出当前条件下的实际真值。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

def seen (i : Nat) (M : Room X) (π : Place.Row X) (c : Table X) : CheckAt X :=
  fun L m x y => Live L i (M.to m) (π ∘ m) ((c.to m).entry y) x

structure Visible (E : Base X) (i : Nat) (M : Room X) (π : Place.Row X)
    (c : Table X) (x : Obj X) (H : Place.Row X) : Prop where
  fit : Fits E c.room (i+1) H
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (c.room.to m) v →
    (Has L (H ∘ m) v ↔ Live L i (M.to m) (π ∘ m) ((c.to m).entry v) (x ∘ m))

theorem Visible.pull (h : Visible E i M π c x H) (b : Arrow L E m) :
    Visible L i (M.to m) (π ∘ m) (c.to m) (x ∘ m) (H ∘ m) :=
  ⟨h.fit.pull b,fun r => h.read (b.comp r)⟩

theorem Ledger.display (b : Ledger E i M a π c) (s : Site E i M) :
    ∃ f, Binary E (i+1) (localNames i M) c.width f (seen i M π c) := by
  apply describeTwo (localWords s).namesTy b.table.form
  intro Y L m x y g x₀ y₀
  exact (liveAt (x:=x) (b.table.valid g y₀) x₀).congr fun _ => .rfl

theorem Ledger.showAt (b : Ledger E i M a π c) (s : Site E i M)
    (h : Binary E (i+1) (localNames i M) c.width f (seen i M π c))
    (g : Arrow L E m) {x : Obj Y} (x₀ : TermAt L x (localNames i M ∘ m)) :
    Visible L i (M.to m) (π ∘ m) (c.to m) x (eval (act (f ∘ m) x)) := by
  refine ⟨asFits (b.site.pull g) ?_,fun k => h.read (g.comp k) (x₀.pull k)⟩
  exact use ((localWords s).namesTy.wk g) (famTy (b.site.points.wk g)) (h.formed.pull g) x₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 原动作与代表位置之间只传回终结，足以反映否定与双重否定。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

theorem Visible.refused (h : Visible E i M π c x H) (b : Ledger E i M a π c)
    (x₀ : TermAt E x (localNames i M)) (w₀ : Here E c.room w) :
    Has E (Place.no c.room H) w ↔ Refute E i M a π (c.entry w) x := by
  constructor
  · intro z Y L m q σ g q₀ t k
    let d := b.pull g
    let u := w₀.pull g
    obtain ⟨v,v₀,j,e,r₀⟩ := d.advance u q₀ t
    apply r₀
    apply d.site.refute (h.fit.pull g) u (z.pull g) v₀ j
    exact (h.read g v₀).mpr (e.preserve q₀ (d.actual v₀) (x₀.pull g) k)
  · intro z
    refine b.site.dismiss h.fit w₀ ?_
    intro Y L m v g v₀ j k
    let d := b.pull g
    obtain ⟨_,e⟩ := (d.later (w₀.pull g) v₀).mp j
    exact (d.stopAt v₀).mpr (z g (d.actual v₀) e ((h.read g v₀).mp k))

theorem Visible.forced (h : Visible E i M π c x H) (b : Ledger E i M a π c)
    (x₀ : TermAt E x (localNames i M)) (w₀ : Here E c.room w) :
    Has E (closedAt c.room H) w ↔ Force E i M a π (c.entry w) x := by
  constructor
  · intro z Y L m q σ g q₀ t k
    let d := b.pull g
    let u := w₀.pull g
    obtain ⟨v,v₀,j,e,r₀⟩ := d.advance u q₀ t
    apply r₀
    apply d.site.refute ((b.site.fitsNo h.fit).pull g) u (z.pull g) v₀ j
    exact ((h.pull g).refused d (x₀.pull g) v₀).mpr (e.refute q₀ (d.actual v₀) k)
  · intro z
    refine b.site.dismiss (b.site.fitsNo h.fit) w₀ ?_
    intro Y L m v g v₀ j k
    let d := b.pull g
    obtain ⟨_,e⟩ := (d.later (w₀.pull g) v₀).mp j
    exact (d.stopAt v₀).mpr (z g (d.actual v₀) e
      (((h.pull g).refused d (x₀.pull g) v₀).mp k))

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 所有实际投影数据编入一个原演算位置空间。上层对旧类型名的每一守卫读取稳定真值。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

def lanterns (c : Table X) (f : Obj X) : Grid X :=
  fun z x => closedAt c.room (eval (act f (hold x))) z

theorem ray (c : Table X) (f : Obj X) (m : Y → X) (x : Obj Y) :
    Place.right (lanterns c f ∘ m) x =
      closedAt (c.to m).room (eval (act (f ∘ m) x)) := rfl

structure Interpretation (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (c : Table X) (G : Grid X) : Prop where
  positions : Ledger E i M a π c
  names : Sense E i (i+1) (localNames i M) c.room G
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x w : Obj Y},
    Arrow L E m → TermAt L x (localNames i M ∘ m) → Here L (c.room.to m) w →
    (Has L (Place.right (G ∘ m) x) w ↔
      Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry w) x)

theorem interpret (s : View E i i M a.room π) (a₀ : InOrder E i a) :
    ∃ c G, Interpretation E i M a π c G := by
  obtain ⟨c,b⟩ := ledger s a₀
  obtain ⟨f,t⟩ := b.display s.source
  refine ⟨c,lanterns c f,b,⟨(localWords s.source).namesTy,b.site,Nat.le_succ _,?_⟩,?_⟩
  · intro Y L m x j x₀
    rw [ray]
    exact ((b.pull j).site.stable (b.showAt s.source t j x₀).fit).levelAt (Nat.max_self _)
  · intro Y L m x w j x₀ w₀
    rw [ray]
    exact (b.showAt s.source t j x₀).forced (b.pull j) x₀ w₀

theorem Interpretation.pull (d : Interpretation E i M a π c G) (h : Arrow L E m) :
    Interpretation L i (M.to m) (a.to m) (π ∘ m) (c.to m) (G ∘ m) :=
  ⟨d.positions.pull h,d.names.pull h,fun j => d.reads (h.comp j)⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 稳定守卫的读数同时保持原否定、合取和任意小域上的全称。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

namespace Interpretation
variable (model : Interpretation E i M a π c G)
include model

theorem here (x₀ : TermAt E x (localNames i M)) (w₀ : Here E c.room w) :
    Has E (Place.right G x) w ↔ Force E i M a π (c.entry w) x := model.reads (.refl _) x₀ w₀

theorem invert (x₀ : TermAt E x (localNames i M)) (w₀ : Here E c.room w) :
    Has E (Place.right G (opposite i M x)) w ↔ Has E (Place.no c.room (Place.right G x)) w := by
  let v := model.positions.actual w₀
  let f := (model.names.light (.refl _) x₀).typed
  refine (model.here (oppositeOn v.view x₀).code w₀).trans ((negative v x₀).trans ?_)
  constructor
  · intro n₀
    refine model.names.site.dismiss f w₀ ?_
    intro Y L m y j y₀ z t
    let d := model.positions.pull j
    obtain ⟨_,e⟩ := (d.later (w₀.pull j) y₀).mp z
    let q := d.actual y₀
    exact (d.stopAt y₀).mpr (((model.pull j).here (x₀.pull j) y₀).mp t (.refl L) q q.self
      (e.refute (v.pull j) q (Refute.pull n₀ j)))
  · intro n₀ Y L m q σ j q₀ h k
    let d := model.positions.pull j
    let u := w₀.pull j
    obtain ⟨y,y₀,z,e,k₀⟩ := d.advance u q₀ h
    let l := d.actual y₀
    apply k₀
    apply d.site.refute (f.pull j) u (n₀.pull j) y₀ z
    exact ((model.pull j).here (x₀.pull j) y₀).mpr
      (liveForce l (x₀.pull j) (e.preserve q₀ l (x₀.pull j) k))

theorem combine (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (w₀ : Here E c.room w) :
    Has E (Place.right G (meetName i M x y)) w ↔
    Has E (Place.right G x) w ∧ Has E (Place.right G y) w := by
  let u := model.positions.actual w₀
  exact (model.here (meetAt u.view x₀ y₀) w₀).trans ((conjunction u x₀ y₀).trans
    (and_congr (model.here x₀ w₀).symm (model.here y₀ w₀).symm))

theorem gatherAt (k : Form E I i) (g₀ : TermAt E g (line I (localNames i M)))
    (w₀ : Here E c.room w) :
    Has E (Place.right G (everyName i M I g)) w ↔ Has E (gather I (hi G g)) w := by
  let u := model.positions.actual w₀
  let j := model.names.guards k g₀
  refine (model.here (everyTyped u.view k g₀) w₀).trans ((allSmall u k g₀).trans ?_)
  constructor
  · intro h
    apply j.bring w₀
    intro Y L m x r x₀
    exact (model.reads r (use (k.wk r) (model.names.syntaxTy.wk r) (g₀.pull r) x₀)
      (w₀.pull r)).mpr (h r x₀)
  · intro h Y L m x r x₀
    exact (model.reads r (use (k.wk r) (model.names.syntaxTy.wk r) (g₀.pull r) x₀)
      (w₀.pull r)).mp ((j.pull r).apply (w₀.pull r) (h.pull r) x₀)

end Interpretation

end Outer
end Mahlo.VTree.Guard

end IIR

end
