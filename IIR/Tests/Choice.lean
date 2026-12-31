module

public import IIR.Tests.Responses

@[expose] public section

set_option autoImplicit false

/-! Register all covers of a small family together. For each old index the combined
cover has an entry that implies the old condition pointwise. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {c d e : Cases X}

open ObjectTrees
variable {u : Cases (X × Word)}
def blocks (i : Nat) (A : Obj X) (u : Cases (X × Word)) : Cases X :=
  ⟨Parcel.packed i A u.ix,
    fun q k x => u.hits (q,(sum i i A (funOf A (hold (U i)) u.ix) q).fst k)
      ((sum i i A (funOf A (hold (U i)) u.ix) q).snd k) x⟩

theorem Bank.byIndex [Layered.Fits i] (h : Form E A i) (s : Site E i M)
    (p : Bank h.bind i (M.to Prod.fst) u) :
    Bank E i M (blocks i A u) := by
  let k := Parcel.pairing h p.recorded.bearing
  refine ⟨s,⟨k.total,?_⟩,?_⟩
  · intro Y L m z x r z₀ x₀
    let a := k.pull r
    exact p.recorded.prices (along r h (a.left z₀)) (a.right z₀) x₀
  · intro Y L m z x r z₀ x₀
    let a := k.pull r
    exact p.solve (along r h (a.left z₀)) (a.right z₀) x₀

theorem Bank.oneIndex [Layered.Fits i] (h : Form E A i) (p : Bank h.bind i (M.to Prod.fst) u)
    (x₀ : TermAt E x A) :
    Refines E M (u.to fun y => (y,x y)) (blocks i A u) := by
  let k := Parcel.pairing h p.recorded.bearing
  intro Y L m j r j₀
  let z := k.pull r
  let t := x₀.pull r
  let v := z.join t j₀
  let q := (reflChange r).more h t (z.left v) (z.beta₁ t j₀).rev
  refine ⟨_,v,?_⟩
  intro Z K n w e a b
  let p₀ := p.recorded.bearing
  let a₁ := p.site.points.wk p₀.drop
  let h₀ := (q.more p₀ j₀ (z.right v) (z.beta₂ t j₀).rev)
  let k₀ := (through h₀ e).more a₁ a a a.same
  let same := k₀.atType
    (p.recorded.prices (p₀.drop.comp a₁.drop) (p₀.var.pull a₁.drop) a₁.var)
  exact b.byEq same.rev

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Encode the fields of one cover and its validity proof as a type one level higher.
This gives a uniform representation for selecting covers without branching over the
type of all covers. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {c d e : Cases X}

open Parcel ObjectTrees
variable {u : Cases Y} {D : Cases (X × Word)} {T : Obj X}

structure LedgerOf (E : Base X) (i : Nat) (M : Room X) (T : Obj X)
    (D : Cases (X × Word)) : Prop where
  form : Form E T (i+1)
  batch : Bank form.bind i (M.to Prod.fst) D
  receive : ∀ {c : Cases X}, Bank E i M c →
    ∃ x, TermAt E x T ∧
      ∀ {z : Obj X}, TermAt E z T → EqAt E x z T →
        Refines E M c (D.to fun q => (q,z q))

theorem makeBook [Layered.Fits i] {z : Obj Y} {l : X × Word → Y}
    (h : Bank L i (M.to m) u) (p : Block E (i+1) L m T z l)
    (load : ∀ {c : Cases X}, Bank E i M c → MarkedCases E i M c →
      ∃ n, Arrow E L n ∧ m ∘ n = id ∧ u.to n = c) :
    LedgerOf E i M T (u.to l) := by
  have v : m ∘ l = Prod.fst := funext p.tail
  have b := h.pull p.inspect
  have e : (M.to m).to l = M.to Prod.fst := congrArg M.to v
  rw [e] at b
  refine ⟨p.head,b,?_⟩
  intro c t
  obtain ⟨k,t₀,r,f⟩ := t.signed
  obtain ⟨n,y,q,rfl⟩ := load t₀ r
  have z₀ : TermAt E (z ∘ n) T := by
    have z₁ : TermAt E (z ∘ n) (T ∘ m ∘ n) := p.join.pull y
    rw [q] at z₁
    exact z₁
  refine ⟨_,z₀,?_⟩
  intro w w₀ g
  have b₀ : Change E E (m ∘ n) id := by rw [q];exact reflChange (.refl _)
  have g₀ : EqAt E (z ∘ n) w (T ∘ m ∘ n) := by rw [q];exact g
  let j₀ := p.beta y b₀ w₀ g₀
  have k₀ : Refines E ((M.to m).to (fun a => l (a,w a))) (u.to n)
      (u.to (fun a => l (a,w a))) := (renamed h.order j₀).passage
  have g₁ : (M.to m).to (fun a => l (a,w a)) = M :=
    congrArg M.to (funext (fun a => p.tail (a,w a)))
  rw [g₁] at k₀
  intro Z K o j h₀
  exact Refines.chain f k₀ h₀

theorem getBook [Deep i] (s : Site E i M) :
    ∃ T D, LedgerOf E i M T D := by
  let a := univ E i
  let b := (funSpace a.var (famTy (s.points.wk a.drop))).level (Nat.max_eq_right (Nat.le_succ _))
  let r := a.drop.comp b.drop
  let p := recorded (s.pull r) (a.var.pull b.drop) b.var
  obtain ⟨h,k⟩ := askCover (s.pull r) p
  let e := k.form.drop
  let q := Bank.mk (s.pull (r.comp e)) (p.pull e) ((k.read e).mp ⟨_,k.form.var⟩)
  obtain ⟨_,_,_,w⟩ := Code.join a (Code.join b (sealedAt k.form).ascend)
  refine ⟨_,_,makeBook q w ?_⟩
  intro c z l
  obtain ⟨_,_,t,u,rfl⟩ := l
  let j := along (along (.refl _) a t) b u
  obtain ⟨_,w₀⟩ := (k.read j).mpr z.solve
  exact ⟨_,along j k.form w₀,rfl,rfl⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Select between two covers with a level-zero Boolean paired with a unit at the
small level. This requires no cumulative inclusion of Bool. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {c d e : Cases X}

open Place.Registry (pad up down retract plus)
def toggle (i : Nat) : Obj X := pad 0 i (hold Write.bool)
def optionAt (i : Nat) (b : Bool) : Obj X := up 0 i (hold Write.bool) (side b)
theorem toggles (E : Base X) (i : Nat) [Layered.Fits i] : Form E (toggle i) i :=
  (timesForm (bit E) (one E i)).level (Nat.zero_max i)

theorem selectCase [Layered.Fits j] (h : Form E A j) (x₀ : TermAt E x A) (y₀ : TermAt E y A) (i : Nat) [Layered.Fits i] :
    ∃ f : Family X, TermAt (toggles E i).bind f (next A) ∧
      ∀ b : Bool, EqAt E (if b then x else y) (fill f (optionAt i b)) A := by
  let p := bit E
  let q := constant p h
  let t := x₀.conv (constBeta p (trueBit _) h).rev
  let u := y₀.conv (constBeta p (falseBit _) h).rev
  let z := (byBit (q.pull p.drop) (t.pull p.drop) (u.pull p.drop) p.var).conv
    (constBeta (bit _) p.var (h.wk p.drop))
  let a := toggles E i
  let v := project (bit a.bind) (one a.bind i) a.var
  let e := along a.drop p v
  let z₀ := z.pull e
  refine ⟨_,z₀,?_⟩
  intro b
  let d := (Place.Registry.plus (j := i) p (sideAt E b))
  let n := project p (one E i) d
  let k := sameBody p (h.wk p.drop) z n (sideAt E b) (retract (j:=i) p (sideAt E b))
  apply EqAt.rev
  apply k.thenEq
  cases b
  · exact (bitBeta q t u false).conv (constBeta p (falseBit _) h)
  · exact (bitBeta q t u true).conv (constBeta p (trueBit _) h)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Combine two families of covers, preserving the guarantee for each family at every
new position. An object term for the resulting hit function makes the combination
usable as a registry on a new small field. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {c d e : Cases X}

theorem Bank.splice [Deep i] (p : Bank E i M c) (q : Bank E i M d) :
    ∃ k, Bank E i M k ∧ Refines E M c k ∧ Refines E M d k := by
  obtain ⟨T,D,o⟩ := getBook p.site
  obtain ⟨x,x₀,l⟩ := o.receive p
  obtain ⟨y,y₀,t⟩ := o.receive q
  obtain ⟨u,v,w⟩ := selectCase o.form x₀ y₀ i
  let a := toggles E i
  let e := along a.drop o.form v
  let k := o.batch.pull e
  let h := Bank.byIndex a p.site k
  refine ⟨_,h,?_,?_⟩
  · let b := Place.Registry.plus (j:=i) (bit E) (sideAt E true)
    let n := v.pull (along (.refl E) a b)
    intro Y L m j r j₀
    exact Refines.chain (l n (w true)) (Bank.oneIndex a k b) r j₀
  · let b := Place.Registry.plus (j:=i) (bit E) (sideAt E false)
    let n := v.pull (along (.refl E) a b)
    intro Y L m j r j₀
    exact Refines.chain (t n (w false)) (Bank.oneIndex a k b) r j₀

theorem Bank.three [Deep i] (p : Bank E i M c) (q : Bank E i M d) (u : Bank E i M e) :
    ∃ k, Bank E i M k ∧ MarkedCases E i M k ∧
      Refines E M c k ∧ Refines E M d k ∧ Refines E M e k := by
  obtain ⟨_,b,l,t⟩ := p.splice q
  obtain ⟨_,h,n,w⟩ := b.splice u
  obtain ⟨_,c₀,m,f⟩ := h.signed
  have v : Refines E M _ _ := Refines.chain n f
  exact ⟨_,c₀,m,Refines.chain l v,Refines.chain t v,Refines.chain w f⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Given an old point and cover at a stage already reached, ask for evidence of
reaching that point and hitting that particular cover. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a b c d e : Field X} {k : Obj X}

variable {p q t : Address X}

def Present (E : Base X) (i : Nat) (a : Field X) (p : Address X) (k : Obj X)
    (q : Address X) :=
  ∃ π, Ride E i a p.site q.site p.map q.map π ∧
    Way E p.site.room p.loc (atW π q.loc) ∧
    Has E (right p.site.cases.hits k) (atW π q.loc)

def present (i : Nat) (a : Field X) (p : Address X) (k : Obj X)
    (q : Address X) : Question X := fun L m =>
  Present L i (a.to m) (p.to m) (k ∘ m) (q.to m)

theorem Chosen.present [Layered.Fits i] (s : Chosen E i a p) (u : TermAt E k p.site.cases.ix)
    (v : Chosen E i a q) :
    Say E i (AddressClosure.present i a p k q) := by
  have b : Place.Fits E p.site.room i (Place.both i p.paths (right p.site.cases.hits k)) := by
    intro Y L m x r x₀
    exact (timesForm (s.localSite.passage r (s.localPt.pull r) x₀)
      (s.given.obeys.dst.quoted.prices r (u.pull r) x₀)).level (Nat.max_self _)
  refine (askHit s.given v.given b v.localPt).congr ?_
  intro Y L m e
  constructor
  · rintro ⟨π,t₀,v₀⟩
    let x := t₀.projection.view.maps (.refl _) (v.localPt.pull e)
    exact ⟨π,t₀,Able.split (s.localSite.passage e (s.localPt.pull e) x)
      (s.given.obeys.dst.quoted.prices e (u.pull e) x) v₀⟩
  · rintro ⟨π,t₀,u₀,v₀⟩
    let x := t₀.projection.view.maps (.refl _) (v.localPt.pull e)
    exact ⟨π,t₀,Able.paired (s.localSite.passage e (s.localPt.pull e) x)
      (s.given.obeys.dst.quoted.prices e (u.pull e) x) u₀ v₀⟩

theorem Present.after (s : Chosen E i a p) (u : TermAt E k p.site.cases.ix)
    (h : Present E i a p k q) (b : Birth E i a q t) : Present E i a p k t := by
  obtain ⟨π,v₀,z,g⟩ := h
  let f := v₀.projection.view
  let k₀ := b.turn.projection.view.maps (.refl _) b.arrived.localPt
  let x := s.localSite.points
  let y := b.before.localSite.points
  let e := sameBody y (x.wk y.drop) (f.maps y.drop y.var) b.before.localPt k₀ b.same.rev
  let t₀ := f.maps (.refl _) b.before.localPt
  let w := f.maps (.refl _) k₀
  exact ⟨_,v₀.compose b.turn,
    z.byEq (s.localSite.sameAt (s.localSite.paths s.localPt) t₀ w e),
    g.byEq (s.localSite.sameAt (s.given.obeys.dst.quoted.fits u) t₀ w e)⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Once an old point is reached, any old cover is available locally. Pass the
specified request to the stage of the current position before taking the local reply
there. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

def mapStage (u : Field (X × Word)) (m : Y → X) : Field (Y × Word) :=
  u.to fun p => (m p.1,p.2)

theorem Office.pull (b : Office E i a W d o) (k : Arrow L E m) :
    Office L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) := by
  obtain ⟨w,w₀,v⟩ := b.initial
  let t := k.pair b.small
  exact ⟨b.home.pull k,b.small.wk k,⟨_,w₀.pull k,v.pull k⟩,b.read.pull t,b.over.pull t⟩

theorem Hall.pull (b : Hall E i a W d o r s) (k : Arrow L E m) :
    Hall L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) (r ∘ m) (s ∘ m) :=
  ⟨b.toOffice.pull k,⟨b.moving.formed.pull k,fun j => b.moving.read (k.comp j)⟩,
    ⟨b.stops.formed.pull k,fun j => b.stops.read (k.comp j)⟩⟩

variable {p : Address X} {k : Obj X}
theorem Hall.localize [Layered.Fits i] (z : Hall E i a W d o r s) (h : Chosen E i a p)
    (j : TermAt E k p.site.cases.ix) (u : Here E (hall i W d r s) v)
    (g : Reaches E i a p (address i W d o id v))
    (take : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
      Here L ((hall i W d r s).to m) w → Way L ((hall i W d r s).to m) (v ∘ m) w →
      Present L i (a.to m) (p.to m) (k ∘ m) (address i W d o m w) →
      Halt L ((hall i W d r s).to m) w) :
    Halt E (hall i W d r s) v := by
  obtain ⟨π,b,t⟩ := g
  obtain ⟨k',k'₀,f⟩ := b.projection.passage (.refl _) j
  refine z.tryCurrent (.refl _) u k'₀ ?_
  intro Y L m x e x₀ l w _ n n₀
  let b₀ := b.pull e
  let y := (z.seats (.refl _) u).localPt.pull e
  let q := b₀.projection.view
  let z₀ := q.maps (.refl _) x₀
  let path := h.localSite.chain e (h.localPt.pull e)
    (q.maps (.refl _) y) z₀ (t.pull e) (q.future (.refl _) y x₀ l)
  let r₀ := z.received e (((z.pairing.left u).pull e)) x₀
  exact take e n n₀
    (Present.after (q:=locate d o m (number i W d id v ∘ m) x) (h.pull e) (j.pull e) ⟨π ∘ m,b₀,path,f e x₀ w⟩ r₀.2)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Both reachability of an old point and a hit of an old cover can be tested at the
original small level. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

variable {p : Address X} {k : Obj X}

def closedTo (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) (p : Address X) : TestAt X := fun L m x =>
  Reaches L i (a.to m) (p.to m) (address i W d o m x)
def issue (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) (p : Address X) : CheckAt X := fun L m k x =>
  Present L i (a.to m) (p.to m) k (address i W d o m x)

structure Locate (E : Base X) (i : Nat) (a : Field X)
    (W : Obj X) (d : Field (X × Word)) (o : Obj (X × Word)) (r s : Obj X)
    (p : Address X) (f g : Obj X) : Prop extends Hall E i a W d o r s where
  held : Chosen E i a p
  condition : Unary E i (Office.all i W d) f (closedTo i a W d o p)
  hit : Binary E i p.site.cases.ix (Office.all i W d) g (issue i a W d o p)

theorem Hall.find [Layered.Fits i] (u : Hall E i a W d o r s) (h : Chosen E i a p) :
    ∃ f g, Locate E i a W d o r s p f g := by
  let t := u.pairing.total
  obtain ⟨_,v⟩ := describe (D:=closedTo i a W d o p) t
    (fun r y => (h.pull r).ask (u.seats r y))
  obtain ⟨_,w⟩ := describeTwo (D:=issue i a W d o p)
    h.given.obeys.dst.quoted.bearing t (fun r x y => (h.pull r).present x (u.seats r y))
  exact ⟨_,_,u,h,v,w⟩

def unary (i : Nat) (M : Room X) (f : Obj X) : Place.Row X := fun q x => fibre (M.pt q) i (f q) x
def spot (i : Nat) (M : Room X) (p : Address X) (f g : Obj X) : Cases X :=
  ⟨p.site.cases.ix,fun q j => mix i (right (cases i M p.site.cases.ix g).hits (hold j))
    (no M (unary i M f)) q⟩

namespace Locate
variable (t : Locate E i a W d o r s p f g)
include t
theorem accepting [Layered.Fits i] : Place.Fits E (hall i W d r s) i (unary i (hall i W d r s) f) := by
  intro Y L m x b l
  exact mapType (t.site.points.wk b) (t.condition.formed.pull b) l
theorem registry [Layered.Fits i] : Registry E i (hall i W d r s) (cases i (hall i W d r s) p.site.cases.ix g) :=
  recorded t.site t.held.given.obeys.dst.quoted.bearing t.hit.formed

theorem marked [Deep i] : Registry E i (hall i W d r s) (spot i (hall i W d r s) p f g) := by
  refine ⟨t.registry.bearing,?_⟩
  intro Y L m j x e k v
  exact coprodWell (t.registry.prices e k v) (((t.site.fitsNo t.accepting) e v).level (Nat.max_self _))

theorem bank [Deep i] : Bank E i (hall i W d r s) (spot i (hall i W d r s) p f g) := by
  refine ⟨t.site,t.marked,?_⟩
  intro Y L m k x u j v h
  let b := t.site.pull u
  have c : Place.Fits L ((hall i W d r s).to m) i (unary i (hall i W d r s) f ∘ m) := t.accepting.pull u
  have q₀ : Place.Fits L ((hall i W d r s).to m) i (no ((hall i W d r s).to m) (unary i (hall i W d r s) f ∘ m)) :=
    fun _ _ _ _ j k => (b.fitsNo c j k).level (Nat.max_self _)
  obtain ⟨l,w⟩ := (parse b ((t.registry.pull u).fits j) q₀ v).mp h
  refine b.against (b.fitsNo c) v w (b.dismiss c v ?_)
  intro Z K n y e q delta reached
  let a₀ := u.comp e
  let r₀ := t.condition.read a₀ q
  refine (t.toHall.pull a₀).localize (t.held.pull a₀) (j.pull e) q
    (r₀.mp reached) ?_
  intro H D z a₁ r₁ w₁ l₁ t₁
  let h₁ := a₀.comp r₁
  let m₁ := e.comp r₁
  let s₁ := t.site.pull h₁
  let g₀ := (t.hit.read h₁ (j.pull m₁) w₁).mpr t₁
  exact s₁.refute ((t.registry.pull h₁).fits (j.pull m₁)) (v.pull m₁)
    (l.pull m₁) w₁ (t.site.chain h₁ (v.pull m₁) (q.pull r₁) w₁ (delta.pull r₁) l₁) g₀

end Locate
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Upon reaching the specified old point, eliminate the registered hit into a later
goal. The negative branch need only give stopping at the current point in the original
field. The positive branch gives a projection and both required conditions. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

variable {p : Address X} {k : Obj X} {c c' : Cases X}
def Answers (E : Base X) (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) (r s : Obj X) (p : Address X) (k : Obj X)
    (c : Cases X) (j : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x B : Obj Y}, Arrow L E m →
    Here L ((hall i W d r s).to m) x → Able L (cell (c.hits ∘ m) (j ∘ m) x) →
    Reaches L i (a.to m) (p.to m) (address i W d o m x) →
    Form L B i →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y}, Arrow K L n →
      Present K i (a.to (m ∘ n)) (p.to (m ∘ n)) (k ∘ m ∘ n) (address i W d o (m ∘ n) (x ∘ n)) →
      Able K (B ∘ n)) →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y}, Arrow K L n →
      Halt K ((hall i W d r s).to (m ∘ n)) (x ∘ n) → Able K (B ∘ n)) →
    Able L B

def AtPoint (E : Base X) (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) (r s : Obj X) (p : Address X) (c : Cases X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {k : Obj Y}, Arrow L E m →
    TermAt L k (p.site.cases.ix ∘ m) →
    ∃ j, TermAt L j (c.ix ∘ m) ∧ Answers L i (a.to m) (W ∘ m) (mapStage d m)
      (relabel o m) (r ∘ m) (s ∘ m) (p.to m) k (c.to m) j

theorem AtPoint.refine (h : AtPoint E i a W d o r s p c)
    (v : Refines E (hall i W d r s) c c') : AtPoint E i a W d o r s p c' := by
  intro Y L m k t u
  obtain ⟨j,f,g⟩ := h t u
  obtain ⟨l,b,q⟩ := v t f
  refine ⟨l,b,?_⟩
  intro Z K n x B z x₀ r₀
  exact g z x₀ (q z x₀ r₀)

theorem Locate.useAt [Deep i] (t : Locate E i a W d o r s p f g) :
    AtPoint E i a W d o r s p (spot i (hall i W d r s) p f g) := by
  intro Y L m j u j₀
  refine ⟨_,j₀,?_⟩
  intro Z K n v B e v₀ claim reach b pos neg
  let w := u.comp e
  let k := t.registry.prices w (j₀.pull e) v₀
  let l := (t.site.fitsNo t.accepting w v₀).level (Nat.max_self _)
  refine eitherBack k l b (assumeAt k b ?_) (assumeAt l b ?_) claim
  · intro H D z a x
    exact pos a ((t.hit.read (w.comp a) (j₀.pull (e.comp a)) (v₀.pull a)).mp x)
  · intro H D z a x
    exact neg a ((t.site.pull (w.comp a)).against
      (t.accepting.pull (w.comp a)) (v₀.pull a) x (((t.condition.read w v₀).mpr reach).pull a))

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Choose an address and then a point in its field. Combining small families twice
preserves the use of the original cover at every such position in the common field. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

variable {c c' : Cases X} {p : Address X}
theorem AtPoint.pull (q : AtPoint E i a W d o r s p c) (h : Arrow L E m) :
    AtPoint L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) (r ∘ m) (s ∘ m)
      (p.to m) (c.to m) := fun e => q (h.comp e)

def Focused (E : Base X) (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) (r s : Obj X) (c : Cases X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x v : Obj Y}, Arrow L E m →
    TermAt L x (W ∘ m) → Here L (component d m x).room v →
    AtPoint L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) (r ∘ m) (s ∘ m)
      (locate d o m x v) (c.to m)

theorem Focused.refine (p : Focused E i a W d o r s c)
    (h : Refines E (hall i W d r s) c c') :
    Focused E i a W d o r s c' := by
  intro Y L m x v e t u
  exact AtPoint.refine (p e t u) (Refines.under h e)

theorem Bank.pick [Layered.Fits i] {c : Cases (X × Word)} {x : Obj Y}
    (h : Form E A i) (p : Bank h.bind i (M.to Prod.fst) c)
    (r₀ : Arrow L E m) (x₀ : TermAt L x (A ∘ m)) :
    Refines L (M.to m) (c.to fun v => (m v,x v)) ((blocks i A c).to m) := by
  have w := p.pull (r₀.pair h)
  intro Z K n y k
  exact Bank.oneIndex (M:=M.to m) (h.wk r₀) w x₀ k

theorem Hall.focused [Deep i] (p : Hall E i a W d o r s) :
    ∃ c, Bank E i (hall i W d r s) c ∧ Focused E i a W d o r s c := by
  let j := p.small
  let k := p.read.site.points
  let l := j.drop.comp k.drop
  let b := p.chosen l (j.var.pull k.drop) k.var
  obtain ⟨_,_,h⟩ := (p.pull l).find b
  let v := Bank.byIndex k (p.site.pull j.drop) h.bank
  refine ⟨_,Bank.byIndex j p.site v,?_⟩
  intro Y L m w x e w₀ x₀
  let e₁ := along e j w₀
  let e₂ := along e₁ k x₀
  intro Z K n t b₀ l₀
  exact AtPoint.refine (AtPoint.pull h.useAt e₂)
    (Refines.chain (Bank.pick (M:=(hall i W d r s).to Prod.fst) k h.bank e₁ x₀)
      (Bank.pick j v e w₀)) b₀ l₀

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Repeatedly schedule a small family of tasks to obtain one small field. It
conservatively extends the base field and registers its covers, each task and the
covers at every stage reached. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

variable {R : Rate X} {y : Twin X} {q J : Obj X} {c : Cases X}

def endOf (i : Nat) (W : Obj X) (d : Field (X × Word)) (r s : Obj X) (c : Cases X) :
    Field X := ⟨hall i W d r s,c⟩

structure Schedule (E : Base X) (i : Nat) (a : Field X)
    (A I : Obj X) (R : Rate X) (W : Obj X) (d : Field (X × Word)) (o : Obj (X × Word))
    (y : Twin X) (q r s : Obj X) (c : Cases X) (J w : Obj X) : Prop where
  work : Running E i a A I R W d o y q
  hallOf : Hall E i a W d o r s
  complete : Ground E i (endOf i W d r s c)
  start : Enlarges E i a (endOf i W d r s c) (exit i a W d o) (enter i W d w)
  asks : Challenges E i a W I d o y J
  recur : Refines E (hall i W d r s) (cases i (hall i W d r s) I J) c
  recover : Focused E i a W d o r s c

theorem arrange [Deep i] (p : Running E i a A I R W d o y q) :
    ∃ r s c J w, Schedule E i a A I R W d o y q r s c J w := by
  obtain ⟨r,s,t⟩ := p.setUp
  let b := Bank.mk t.site t.oldCases t.oldDense
  obtain ⟨J,h⟩ := p.challenges
  let u := Bank.mk t.site (recorded t.site p.indexTy h.formed) (p.dense t h)
  obtain ⟨_,v,g⟩ := t.focused
  obtain ⟨c,k,l,o₀,z,f⟩ := b.three u v
  let m := hall i W d r s
  have m₀ : MapTo E m m unitRow := fun _ x => x
  have d₀ : Projection E i a (endOf i W d r s c) (exit i a W d o) :=
    ⟨p.home.toInOrder,k.order,t.exitView,Carry.seq t.repeats o₀ m₀⟩
  obtain ⟨w,w₀,h₀⟩ := p.initial
  exact ⟨_,_,_,_,_,p,t,⟨k.order,t.coded,l⟩,
    ⟨d₀,t.enroll w₀ h₀,t.returns w₀ h₀⟩,h,z,Focused.refine g f⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo
