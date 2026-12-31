module

public import IIR.MahloStep.CommonDomain
public import IIR.MahloStep.Coverage

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

section
/-! The recoding operation preserves every labelled component of a registered answer. -/
omit [WithTrees] in
theorem SameSlip.chain [Deep i] (p : SameSlip E s z₀ z₁) (q : SameSlip E s z₁ z₂) (c : Built E i s)
    (a : Warrant E i s z₀) (b : Warrant E i s z₁) :
    SameSlip E s z₀ z₂ := by
  let u := (a.nextBase b p c).2.rev
  let j {d : Obj X} (w : Form E d i) :=
    sameDomain u b.via.obeys.dst.site.points a.via.obeys.dst.site.points w
  exact ⟨p.age.thenEq q.age,p.via.thenEq (q.via.conv (j c.book.home.site.points)),
    p.anchor.thenEq q.anchor,p.test.thenEq (q.test.conv (j c.baseOK.small)),
    p.note.thenEq q.note⟩

structure OpenSeat (E : Base X) (i : Nat) [Deep i] (s : Booklet X) (L : Base Y)
    (m : Y → X) (z : Slip Y) : Prop where
  known : Built E i s
  path : Arrow L E m
  lives : Warrant L i (s.to m) z
  code : Parcel.Code E i L m
  enter : ∀ {Y' : Type} {K : Base Y'} {n : Y' → X} {w : Slip Y'},
    Arrow K E n → Warrant K i (s.to n) w →
    ∃ ξ, Arrow K L ξ ∧ m ∘ ξ = n ∧ SameSlip K (s.to n) w (z.to ξ)

omit [WithTrees] in
theorem OpenSeat.recode [Deep i] {w : Slip Y} (u : OpenSeat E i s L m w)
    {k v : Z → Y} (p : Change K L k v) :
    SameSlip K (s.to (m ∘ k)) (w.to k) (w.to v) := by
  let c := u.known.pull u.path
  let h := u.lives.via.obeys.dst.site
  let j := c.book.home.site.points
  exact ⟨p.onValue c.book.display.form u.lives.age,
    p.onValue (funSpace h.points j) u.lives.via.term,p.onValue j u.lives.anchor,
    p.onValue (funSpace h.points c.baseOK.small) u.lives.test,
    p.onValue (funSpace c.baseOK.small c.baseOK.small) u.lives.note⟩

end

section
/-! Read a typed answer and its judgemental equalities from a small code. -/
def showSlip (z : Slip (X × Term)) (m : Y → X) (v : Obj Y) :=
  z.to (fun y => (m y,v y))

structure Serial (E : Base X) (i : Nat) [Deep i] (s : Booklet X) (V : Obj X) (z : Slip (X × Term))
    : Prop where
  known : Built E i s
  head : Form E V i
  lives : Warrant head.bind i (s.to Prod.fst) z
  emit : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Slip Y},
    Arrow L E m → Warrant L i (s.to m) u →
    ∃ v, TermAt L v (V ∘ m) ∧ ∀ {Z : Type} {K : Base Z} {n : Z → Y} {w : Obj Z},
      Arrow K L n → TermAt K w (V ∘ m ∘ n) → EqAt K (v ∘ n) w (V ∘ m ∘ n) →
        SameSlip K (s.to (m ∘ n)) (u.to n) (showSlip z (m ∘ n) w)

omit [WithTrees] in
theorem Serial.sits [Deep i] {z : Slip (X × Term)}
    (c : Serial E i s V z) (r : Arrow L E m) (u : Obj Y) (p : TermAt L u (V ∘ m)) :
    Warrant L i (s.to m) (showSlip z m u) :=
  c.lives.pull (along r c.head p)

omit [WithTrees] in
theorem OpenSeat.serial [Deep i] {w : Slip Y} (u : OpenSeat E i s L m w) :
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

end

section
/-! Construct the finite telescope of a well-formed registration and its small code. -/
set_option maxHeartbeats 1000000 in
omit [WithTrees] in
theorem Built.openSeat [Deep i] (c : Built E i s) :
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
  let z : Slip ((((((X × Term) × Term) × Term) × Term) × Term) × Term) := Slip.mk (call (next s.width) (next s.token) (next s.date) Prod.snd ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst)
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

omit [WithTrees] in
theorem Built.serial [Deep i] (c : Built E i s) : ∃ V z, Serial E i s V z := by
  obtain ⟨_,_,_,_,l⟩ := c.openSeat
  exact l.serial

end

section
/-! Each registration determines a small room with its own transitions and stops. -/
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
def Counter.room (c : Counter X) (i : Nat) := Terrain.build i c.width c.path c.paid

structure Counting (E : Base X) (i : Nat) [Deep i] (s : Booklet X) (c : Counter X) : Prop where
  table : Serial E i s c.width c.log
  moving : Binary E i c.width c.width c.path (allowed i s c.log)
  stop : Unary E i c.width c.paid (reckoned i s c.log)

theorem Built.counter [Deep i] (p : Built E i s) : ∃ c, Counting E i s c := by
  obtain ⟨V,z,t⟩ := p.serial
  obtain ⟨a,h⟩ := describeTwo (D:=allowed i s z) t.head t.head fun r x₀ y₀ =>
    Warrant.smallStep (p.pull r) (t.sits r _ x₀) (t.sits r _ y₀)
  obtain ⟨q,k⟩ := describe (D:=reckoned i s z) t.head fun r x₀ =>
    Warrant.smallStop (p.pull r) (t.sits r _ x₀)
  exact ⟨⟨V,z,a,q⟩,t,h,k⟩

variable {u₀ : Counter X}

omit [WithTrees] in
theorem Counting.fields [Deep i] (c : Counting E i s u₀) :
    Terrain.Fields E i u₀.width u₀.path u₀.paid :=
  ⟨c.table.head,c.moving.formed,c.stop.formed⟩

omit [WithTrees] in
theorem Counting.coded [Deep i] (c : Counting E i s u₀) : MarkedRoom E i (u₀.room i) :=
  ⟨_,_,_,c.fields,rfl⟩

theorem Counting.site [Deep i] (c : Counting E i s u₀) : Site E i (u₀.room i) := by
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

end

end LocalFields
end AddressClosure
end Place
end Annotated.Layered.Mahlo

section
/-! Register the collection test with one parameter as a guard in the original syntax. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def insight (i : Nat) (M : Room X) (z : Obj X) (P : Bounded.Code 1) :=
  localCode i M P (unitEnv z)

omit [Book] [WithTrees] in
theorem insightMove (i : Nat) (M : Room X) (z : Obj X) (P : Bounded.Code 1) (m : Y → X) :
    insight i M z P ∘ m = insight i (M.to m) (z ∘ m) P := by
  rw [insight,localMove,singleChange,insight]

theorem insightTyped [Deep i] (m : Site E i M) (z₀ : TermAt E z (sky i M)) (P : Bounded.Code 1) :
    TermAt E (insight i M z P) (localNames i M) :=
  codeTyped m P (unitAt z₀)

def completeAt (E : Base X) (i : Nat) (M N : Room X)
    (π : Place.Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m → Here L (N.to m) v →
    Has L (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m)) v

def localTruth (i : Nat) (M N : Room X) (π : Place.Row X) :=
  values i (family i M.pt) N (forwards N π (words i M))

theorem completeAt.equivalent [Deep i] (u : View E i i M N π) (z₀ : TermAt E z (sky i M))
    (P : Bounded.Code 1) :
    completeAt E i M N π (insight i M z P) ↔
    Everywhere E i i (localNames i M) N (localTruth i M N π) P z := by
  constructor
  · intro h Y L m v r v₀
    have q := h r v₀
    rw [insightMove] at q
    rw [Meant,localTruth,Guard.valueMove]
    exact (localMeaning (u.pull r) P (unitAt (z₀.pull r)) v₀).mp q
  · intro h Y L m v r v₀
    have q := h r v₀
    rw [Meant,localTruth,Guard.valueMove] at q
    rw [insightMove]
    exact (localMeaning (u.pull r) P (unitAt (z₀.pull r)) v₀).mpr q

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! One registration recovers the truth of the same closed sentence under every future
projection. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

omit [WithTrees] in
theorem completeAt.pull (h : completeAt E i M N π x) (r : Arrow L E m) :
    completeAt L i (M.to m) (N.to m) (π ∘ m) (x ∘ m) :=
  fun k => h (r.comp k)

omit [WithTrees] in
theorem completeAt.keep (h : completeAt E i M N π x) (u : View E i i N S σ)
    (p : Kept E N S σ i i (meaning i M N π x) (meaning i M S (raw σ π) x)) :
    completeAt E i M S (raw σ π) x := by
  intro Y L m v r v₀
  let g := p.pull r
  rw [Guard.meaningMove, Guard.meaningMove] at g
  exact g.liftAt (u.pull r) v₀ (h r (u.maps r v₀))

def Secured (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π : Place.Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Field Y} {σ : Place.Row Y},
    Arrow L E m → Ground L i a → Projection L i (d.to m) a σ →
    completeAt L i (M.to m) a.room (raw σ (π ∘ m)) (x ∘ m)

omit [WithTrees] in
theorem completeAt.keepAll {d : Field X} (h : completeAt E i M d.room π x)
    (p : Understood E i M d e π x) (b : Projection E i d e unitRow) :
    Secured E i M e π x := by
  intro Y L m a σ r z g
  exact completeAt.keep (completeAt.pull h r) ((b.pull r).compose g).view (p r z g)

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

end

/-! Conjoin the supplementary evidence and the collection certificate in one guard. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Coexist
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

def receipt (i : Nat) (M : Room X) (W A : Obj X) (B : Code (l+2)) :=
  LocalTruth.insight i M (Outer.domain i M W A) (LocalTruth.certificate B)

def bound (i : Nat) (M : Room X) (W A f y : Obj X) (B : Code (l+2)) :=
  meetName i M (serves i M W A f y) (receipt i M W A B)

theorem receiptAt [Charged 0] [Deep i] (s : View E i i M N π)
    (b : Branches E i W V A C (localNames i M)) (B : Code (l+2)) :
    TermAt E (receipt i M W A B) (localNames i M) :=
  LocalTruth.insightTyped s.source
    (make (localWords s.source).namesTy b.base.small
      (ignoreAt b.base.small (localWords s.source).namesTy (Annotated.Layered.Mahlo.VTree.Guard.vacantAt (localWords s.source).syntaxTy))
      b.names)
    (LocalTruth.certificate B)

theorem together [Deep i] (s : View E i i M d.room π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (b : Condition E i M d π H g t x)
    (r : LocalTruth.Secured E i M d π y) :
    Condition E i M d π H g t (meetName i M x y) := by
  intro Y L m a σ w z a₀ u w₀ h n
  rw [meetMove]
  apply (readMeet ((s.pull z).compose u.view) (x₀.pull z) (y₀.pull z) w₀).mpr
  constructor
  · exact b z a₀ u w₀ h n
  · exact r z a₀ u (.refl _) w₀

end Coexist
end VTree.Guard.Outer
end Annotated.Layered.Mahlo

/-! The domain, totality and collection certificate occur together at one position in
the outer field. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

omit [WithTrees] [WithComputation] in
theorem boundMove (i : Nat) (M : Room X) (W A f y : Obj X) (B : Code (l+2)) (m : Y → X) :
    bound i M W A f y B ∘ m =
      bound i (M.to m) (W ∘ m) (A ∘ m) (f ∘ m) (y ∘ m) B := by
  unfold bound receipt
  rw [meetMove,servesMove,LocalTruth.insightMove,domainMove]

omit [WithComputation] in
theorem splitMeet [Deep i] (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (c : Live E i M a π p (meetName i M x y)) :
    Live E i M a π p x ∧ Live E i M a π p y := by
  constructor
  · intro Y L m d σ w r d₀ h w₀ z
    have t := c r d₀ h w₀ z
    rw [meetMove] at t
    exact ((readMeet ((s.view.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mp t).1
  · intro Y L m d σ w r d₀ h w₀ z
    have t := c r d₀ h w₀ z
    rw [meetMove] at t
    exact ((readMeet ((s.view.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mp t).2

structure Actual (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Grid X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Code (l+2)) (w W V A C : Obj X) : Prop where
  shape : Branches E i W V A C (localNames i M)
  args : Inscribed E i M W A ρ
  domain : TransitiveDomain E i (i+1) (localNames i M) N G (Outer.domain i M W A) ρ
  answers : AllSolved E i (i+1) (localNames i M) N G R
    (Outer.domain i M W A) (Outer.domain i M W A) w
  collected : LocalTruth.Meant E i (i+1) (localNames i M) N G
    (LocalTruth.certificate B) (LocalTruth.unitEnv (Outer.domain i M W A)) w

end Coexist
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! At a representative position, recover the two original sentences from their
respective readings. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {B : Code (l+2)}
theorem actualAt [Charged 0] [Charged i] [Deep (i + 1)] [Deep i] (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E (c.room i) w)
    (b : Valid E i M a π p) (e : Step E i M a π p (c.entry w) σ)
    (z : Live E i M a π p (bound i M W A f y B)) :
    Actual E i M (c.room i) G R ρ B w W V A C := by
  let m := s.positions.actual w₀
  let x₀ := servesAt b.view v.base.small v.names h y₀.typed
  let t₀ := receiptAt b.view v B
  obtain ⟨hx,ht⟩ := splitMeet b x₀ t₀ z
  have d : TransitiveDomain E i (i+1) (localNames i M) (c.room i) G (Outer.domain i M W A) ρ :=
    House.bundle s.names (s.lit b.origin.source) v h₀ g
  refine ⟨v,g,d,s.closed v h y₀ q₀ p₀ w₀ (e.force b m (liveForce b x₀ hx)),?_⟩
  exact (s.matrix (LocalTruth.certificate B) (LocalTruth.unitAt d.typed) w₀).mp
    (e.force b m (liveForce b t₀ ht))

end Coexist
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Apply the denial of all common solutions to any solution reached in the outer
field. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

def Blocked (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Grid X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Code (l+2)) (w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v W V A C : Obj Y},
    Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      Actual L i (M.to m) (N.to m) (G ∘ m) (R ∘ m) (change ρ m) B v W V A C →
      Halt L (N.to m) v

variable {B : Code (l+2)}
omit [WithTrees] [WithComputation] in
theorem Blocked.pull (b : Blocked E i M N G R ρ B w) (r : Arrow L E m) :
    Blocked L i (M.to m) (N.to m) (G ∘ m) (R ∘ m) (change ρ m) B (w ∘ m) :=
  fun u => b (r.comp u)

theorem Blocked.impossible [Deep i] [Deep (i + 1)] [Charged i] [Charged 0] (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E (c.room i) w)
    (z : Blocked E i M (c.room i) G R ρ B w)
    (b : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ)
    (u : Live E i M a π p (bound i M W A f y B)) : Stop E i M a π p := by
  obtain ⟨t,t₀,r,j,l⟩ := s.positions.advance w₀ b e
  apply l
  exact z (.refl _) t₀ r (actualAt s v h y₀ q₀ p₀ h₀ g t₀ b j u)

end Coexist
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! Invoke the denial with its collection condition only at a position reached by the
construction. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

variable {B : Code (l+2)}
theorem Blocked.refute [Deep i] [Deep (i + 1)] [Charged i] [Charged 0] (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E (c.room i) w) (z : Blocked E i M (c.room i) G R ρ B w)
    (b : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ) :
    Refute E i M a π p (bound i M W A f y B) := by
  intro Y L m t τ r d k u
  rw [boundMove] at u
  exact Blocked.impossible (s.pull r) (v.pull r) (h.pull r) (y₀.pull r) (q₀.pull r)
    (p₀.pull r) (h₀.pull r) (pullInscribed g r) (w₀.pull r) (Blocked.pull z r)
    d ((e.pull r).compose k ((s.positions.actual w₀).pull r) (b.pull r) d) u

end Coexist
end VTree.Guard.Outer

end Annotated.Layered.Mahlo
