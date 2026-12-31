module

public import IIR.Tests.Choice
public import IIR.Tests.Indices

@[expose] public section

set_option autoImplicit false

/-! Interpret a single request and a binary request with its first argument fixed in a
uniform way. Choose the input in the extended context and the projection afterwards. -/
namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Bounded (Code Env change)
variable {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
open Menu AddressClosure
variable {p : Obj X}

def candidates (i : Nat) (M : Room X) := Name i (localNames i M)

structure Answers (E : Base X) (i : Nat) (M : Room X) (f : Obj X) (c : Code (k+1))
    (ρ : Fin k → Obj X) : Prop where
  code : TermAt E f (queries i M)
  matchesAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {x w : Obj Y},
    Arrow L E m → View L i i (M.to m) N π → TermAt L x (candidates i (M.to m)) →
    Here L N w →
    (Has L (meaning i (M.to m) N π (call (candidates i M ∘ m) (localNames i M ∘ m) (f ∘ m) x)) w ↔
      Has L (evaluated i (M.to m) N π c (SetLogic.cons x (change ρ m))) w)

theorem askTwo [Deep i] (s : Site E i M) (c : Code (k+2))
    (d : Env E i (localNames i M) ρ) (b : Form E I j)
    (v : TermAt b.bind u (next (candidates i M))) (x₀ : TermAt E x I) :
    Answers E i M (call I (queries i M) (relation i M I c ρ u) x) c (SetLogic.cons (fill u x) ρ) := by
  refine ⟨use b (queryType s) (relationAt s c d b v) x₀,?_⟩
  intro Y L m N π y w r h y₀ w₀
  rw [Bounded.consChange]
  exact respond c d b v r h (x₀.pull r) y₀ w₀

end Mahlo.VTree.Guard
end Annotated.Layered

/-! Use a small relation between two visible coordinates. Each admissible pair carries
the original position terms, and both projections satisfy their judgemental
computation laws. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open ObjectTrees
variable {R : CheckAt X} {D U L₀ : Obj X}

structure Matrix (E : Base X) (i : Nat) (A B : Obj X) (R : CheckAt X)
    (U : Obj X) (π σ : Place.Row X) : Prop where
  shape : Form E U i
  left : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (U ∘ m) → TermAt L (atW (π ∘ m) t) (A ∘ m)
  right : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (U ∘ m) → TermAt L (atW (σ ∘ m) t) (B ∘ m)
  ok : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (U ∘ m) → R L m (atW (π ∘ m) t) (atW (σ ∘ m) t)
  lift : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → TermAt L y (B ∘ m) → R L m x y →
    ∃ t, TermAt L t (U ∘ m) ∧ EqAt L (atW (π ∘ m) t) x (A ∘ m) ∧
      EqAt L (atW (σ ∘ m) t) y (B ∘ m)

def checkRow (i : Nat) (A B f : Obj X) : Twin X :=
  see i (again B) (call (again A) (family i (again B)) (again f) (next Prod.snd)) Prod.snd
def checkData (i : Nat) (A B f : Obj X) : Family X :=
  Parcel.packed i (next B) (checkRow i A B f)
def firstOf (i : Nat) (A B f : Obj X) : Place.Row X :=
  fun q x => (sum i i A (funOf A (hold (Write.U i)) (checkData i A B f)) q).fst x
def nextOf (i : Nat) (A B f : Obj X) : Place.Row X :=
  fun q x => (sum i i A (funOf A (hold (Write.U i)) (checkData i A B f)) q).snd x
def secondOf (i : Nat) (A B f : Obj X) : Place.Row X :=
  fun q x =>
    (sum i i (next B) (funOf (next B) (hold (Write.U i)) (checkRow i A B f)) (q,firstOf i A B f q x)).fst (nextOf i A B f q x)

theorem rowType [Layered.Fits i] (h : Form E B i) (p : TermAt E f (family i B)) :
    Form h.bind (see i (next B) (next f) Prod.snd) i := mapType (h.wk h.drop) (p.pull h.drop) h.var

theorem buildRow [Layered.Fits i] (k : Form E B i) (q : TermAt E f (family i B)) :
    Pairing E i (Parcel.packed i B (see i (next B) (next f) Prod.snd)) B
      (see i (next B) (next f) Prod.snd) :=
  Parcel.pairing k (rowType k q)

theorem stems [Layered.Fits i] (h : Form E A i) (k : Form E B i) (p : TermAt E f (line A (family i B))) :
    Pairing E i (Parcel.packed i A (checkData i A B f)) A (checkData i A B f) :=
  let y := k.wk h.drop
  let t := use (h.wk h.drop) (famTy y) (p.pull h.drop) h.var
  Parcel.pairing h (buildRow y t).total

theorem matrixOf [Layered.Fits i] (h : Form E A i) (k : Form E B i) (p : Binary E i A B f R) :
    Matrix E i A B R (Parcel.packed i A (checkData i A B f)) (firstOf i A B f)
      (secondOf i A B f) := by
  let b := stems h k p.formed
  refine ⟨b.total,fun r z => (b.pull r).left z,?_,?_,?_⟩
  · intro Y L m t r z
    let a := b.pull r
    let q := use (h.wk r) (famTy (k.wk r)) (p.formed.pull r) (a.left z)
    exact (buildRow (k.wk r) q).left (a.right z)
  · intro Y L m t r z
    let a := b.pull r
    let q := use (h.wk r) (famTy (k.wk r)) (p.formed.pull r) (a.left z)
    let c := buildRow (k.wk r) q
    exact (p.read r (a.left z) (c.left (a.right z))).mp ⟨_,c.right (a.right z)⟩
  · intro Y L m x y r x₀ y₀ v
    let a := b.pull r
    let q := use (h.wk r) (famTy (k.wk r)) (p.formed.pull r) x₀
    let c := buildRow (k.wk r) q
    obtain ⟨u,u₀⟩ := (p.read r x₀ y₀).mpr v
    let j := c.join y₀ u₀
    let w := a.join x₀ j
    refine ⟨_,w,a.beta₁ x₀ j,?_⟩
    let d₀ := buildRow (k.wk h.drop) (use (h.wk h.drop) (famTy (k.wk h.drop))
      (p.formed.pull h.drop) h.var)
    let z := (reflChange r).more h x₀ (a.left w) (a.beta₁ x₀ j).rev
    let z₀ := z.more b.tail j (a.right w) (a.beta₂ x₀ j).rev
    let e := z₀.onValue (k.wk (h.drop.comp b.tail.drop))
      ((d₀.pull b.tail.drop).left b.tail.var)
    exact e.rev.thenEq (c.beta₁ y₀ u₀)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! An open projection also reflects stopping and lifts each step from the projected
point. Returning to the target position uses one pointwise judgemental β equation. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open ObjectTrees
variable {R : CheckAt X} {D U L₀ : Obj X}

structure OpenMap (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X) : Prop
    extends View E i i M N π where
  reflect : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (N.to m) v → Halt L (N.to m) v → Halt L (M.to m) (atW (π ∘ m) v)
  advance : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v w : Obj Y}, Arrow L E m →
    Here L (N.to m) v → Here L (M.to m) w →
    Way L (M.to m) (atW (π ∘ m) v) w →
    ∃ u, Here L (N.to m) u ∧ Way L (N.to m) v u ∧ EqAt L (atW (π ∘ m) u) w (M.pt ∘ m)

namespace OpenMap
variable (p : OpenMap E i M N π)
include p

theorem pull (r : Arrow L E m) : OpenMap L i (M.to m) (N.to m) (π ∘ m) :=
  ⟨p.toView.pull r,fun e => p.reflect (r.comp e),fun e => p.advance (r.comp e)⟩

theorem deny (h : Fits E M i σ) (x₀ : Here E N x)
    (denial : Has E (no N (raw π σ)) x) :
    Has E (no M σ) (atW π x) := by
  have d : Fits E N i (raw π σ) :=
    fun _ _ _ _ s z => h s (p.maps s z)
  refine p.source.dismiss h (p.maps (.refl _) x₀) ?_
  intro Y L n w k w₀ t₀ z
  let p₂ := p.pull k
  obtain ⟨a,a₀,g,b⟩ := p.advance k (x₀.pull k) w₀ t₀
  let p₀ := p₂.maps (.refl _) a₀
  let z₀ := z.byEq (p₂.source.sameAt (h.pull k) w₀ p₀ b.rev)
  let l₀ := p₂.target.refute (d.pull k) (x₀.pull k)
    (denial.pull k) a₀ g z₀
  exact (p₂.reflect (.refl _) a₀ l₀).byEq
    (p₂.source.sameAt p₂.source.stops p₀ w₀ b)

end OpenMap
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Advance both coordinates together in the small field of the relation. Stopping
depends only on the left coordinate. The right projection is available when stopping
on the right implies stopping on the left. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open ObjectTrees
variable {R : CheckAt X} {D U L₀ : Obj X}

def pairSteps (M N : Room X) (π σ : Place.Row X) : CheckAt X :=
  fun L m x y => Way L (M.to m) (atW (π ∘ m) x) (atW (π ∘ m) y) ∧
    Way L (N.to m) (atW (σ ∘ m) x) (atW (σ ∘ m) y)
def leftEnds (M : Room X) (π : Place.Row X) : TestAt X :=
  fun L m x => Halt L (M.to m) (atW (π ∘ m) x)

structure Amid (E : Base X) (i : Nat) (M N : Room X) (R : CheckAt X)
    (U : Obj X) (π σ : Place.Row X) (f g : Obj X) : Prop where
  lsite : Site E i M
  rsite : Site E i N
  indices : Matrix E i M.pt N.pt R U π σ
  step : Binary E i U U f (pairSteps M N π σ)
  endAt : Unary E i U g (leftEnds M π)

theorem middle [Layered.Fits i] (s : Site E i M) (t : Site E i N)
    (k : Matrix E i M.pt N.pt R U π σ) : ∃ f g, Amid E i M N R U π σ f g := by
  have z : ∃ f, Binary E i U U f (pairSteps M N π σ) := by
    apply describeTwo k.shape k.shape
    intro Y L m x y r a b
    exact (Say.embody (s.passage r (k.left r a) (k.left r b))).pair
      (Say.embody (t.passage r (k.right r a) (k.right r b)))
  obtain ⟨_,h⟩ := z
  obtain ⟨_,q⟩ := describe (D:=leftEnds M π) k.shape
    (fun r a => Say.embody (s.bottom r (k.left r a)))
  exact ⟨_,_,s,t,k,h,q⟩

namespace Amid
variable (p : Amid E i M N R U π σ f g)
include p
theorem fields : Terrain.Fields E i U f g := ⟨p.indices.shape,p.step.formed,p.endAt.formed⟩
theorem marked : MarkedRoom E i (Terrain.build i U f g) := ⟨_,_,_,p.fields,rfl⟩

theorem site [Layered.Fits i] : Site E i (Terrain.build i U f g) := by
  refine ⟨p.fields.unpack,?_,?_,?_⟩
  · intro Y L m x r a
    exact (p.step.read r a a).mpr ⟨p.lsite.stay r (p.indices.left r a),
      p.rsite.stay r (p.indices.right r a)⟩
  · intro Y L m x y z r a b c l t
    obtain ⟨l₀,l₁⟩ := (p.step.read r a b).mp l
    obtain ⟨t₀,t₁⟩ := (p.step.read r b c).mp t
    exact (p.step.read r a c).mpr
      ⟨p.lsite.chain r (p.indices.left r a) (p.indices.left r b) (p.indices.left r c) l₀ t₀,
       p.rsite.chain r (p.indices.right r a) (p.indices.right r b) (p.indices.right r c) l₁ t₁⟩
  · intro Y L m x y r a b l end₀
    exact (p.endAt.read r b).mpr (p.lsite.pass r (p.indices.left r a)
      (p.indices.left r b) ((p.step.read r a b).mp l).1 ((p.endAt.read r a).mp end₀))

theorem omitPoint [Layered.Fits i] : View E i i M (Terrain.build i U f g) π :=
  ⟨p.lsite,p.site,p.indices.left,fun r a b c => ((p.step.read r a b).mp c).1,
    fun r a => (p.endAt.read r a).mpr⟩

end Amid
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! A valid coordinate pair gives a point of the intermediate field. Matching advances
in the two coordinates gives an open projection. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open ObjectTrees
variable {R : CheckAt X} {D U L₀ : Obj X}

theorem stepTo (s : Site E i M) (a : Here E M x) (b : Here E M y) (c : Here E M z)
    (l : Way E M x y) (e : EqAt E z y M.pt) : Way E M x z :=
  l.byEq (s.sameAt (s.paths a) b c e.rev)

def CanLift (E : Base X) (M N : Room X) (R : CheckAt X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y z : Obj Y}, Arrow L E m →
    Here L (M.to m) x → Here L (N.to m) y → R L m x y →
    Here L (M.to m) z → Way L (M.to m) x z →
    ∃ w, Here L (N.to m) w ∧ Way L (N.to m) y w ∧ R L m z w

def AtEnd (E : Base X) (M N : Room X) (R : CheckAt X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    Here L (M.to m) x → Here L (N.to m) y → R L m x y →
    Halt L (N.to m) y → Halt L (M.to m) x

namespace Amid
variable (p : Amid E i M N R U π σ f g)
include p
theorem openAt [Layered.Fits i] (h : CanLift E M N R) : OpenMap E i M (Terrain.build i U f g) π := by
  refine ⟨p.omitPoint,fun r x₀ => (p.endAt.read r x₀).mp,?_⟩
  intro Y L m x y e x₀ y₀ l
  let v := p.indices.left e x₀
  let t := p.indices.right e x₀
  obtain ⟨z,z₀,k,b⟩ := h e v t (p.indices.ok e x₀) y₀ l
  obtain ⟨w,w₀,r,s⟩ := p.indices.lift e y₀ z₀ b
  exact ⟨w,w₀,(p.step.read e x₀ w₀).mpr
    ⟨stepTo (p.lsite.pull e) v y₀ (p.indices.left e w₀) l r,
     stepTo (p.rsite.pull e) t z₀ (p.indices.right e w₀) k s⟩,r⟩
theorem second [Layered.Fits i] (h : AtEnd E M N R) : View E i i N (Terrain.build i U f g) σ :=
  ⟨p.rsite,p.site,p.indices.right,fun r a b c => ((p.step.read r a b).mp c).2,
    fun r a t => (p.endAt.read r a).mpr
      (h r (p.indices.left r a) (p.indices.right r a) (p.indices.ok r a) t)⟩

end Amid
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Relate a visit in the common field to a position in the old field. Mutual
reachability suffices, without internalising judgemental equality. -/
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

def matchAt (i : Nat) (p : Address X) : Place.Row X :=
  Place.both i p.paths (fun z x => p.site.room.rel z x (p.loc z))

def Linked (E : Base X) (i : Nat) (a : Field X) (p q : Address X) :=
  ∃ π, Ride E i a p.site q.site p.map q.map π ∧
    Way E p.site.room p.loc (atW π q.loc) ∧ Way E p.site.room (atW π q.loc) p.loc

def linked (i : Nat) (a : Field X) (p q : Address X) : Question X := fun L m =>
  Linked L i (a.to m) (p.to m) (q.to m)

theorem askLinked [Layered.Fits i] (h : Chosen E i a p) (l : Chosen E i a q) :
    Say E i (linked i a p q) := by
  let s := h.localSite
  have b : Fits E p.site.room i (matchAt i p) := by
    intro Y L m z r z₀
    exact (timesForm (s.passage r (h.localPt.pull r) z₀)
      (s.passage r z₀ (h.localPt.pull r))).level (Nat.max_self _)
  refine (askHit h.given l.given b l.localPt).congr ?_
  intro Y L m r
  let y := h.localPt.pull r
  constructor
  · rintro ⟨π,t₀,v₀⟩
    let x := t₀.projection.view.maps (.refl _) (l.localPt.pull r)
    exact ⟨π,t₀,Able.split (s.passage r y x) (s.passage r x y) v₀⟩
  · rintro ⟨π,t₀,u₀,v₀⟩
    let x := t₀.projection.view.maps (.refl _) (l.localPt.pull r)
    exact ⟨π,t₀,Able.paired (s.passage r y x) (s.passage r x y) u₀ v₀⟩

def Address.moveTo (p : Address X) (x : Obj X) : Address X := {p with loc := x}

theorem Ride.read (h : Ride E i a p.site q.site p.map q.map π) (b : Chosen E i a q) :
    Linked E i a (p.moveTo (atW π q.loc)) q :=
  let l := h.projection.src.site.stay (.refl _) (h.projection.view.maps (.refl _) b.localPt)
  ⟨_,h,l,l⟩

namespace Linked
theorem reaches (h : Linked E i a p q) : Reaches E i a p q := by
  obtain ⟨_,u,v,_⟩ := h
  exact ⟨_,u,v⟩

theorem over (s : Chosen E i a q) (o : Seen E i a b q.site f q.map) :
    ∃ y, Here E b.room y ∧ Linked E i a ⟨b,f,y⟩ q := by
  obtain ⟨π,u⟩ := o
  let t := u.projection.view.maps (.refl _) s.localPt
  let z := u.projection.src.site.stay (.refl _) t
  exact ⟨_,t,_,u,z,z⟩

theorem back (s : Chosen E i a p) (u : Chosen E i a q) (h : Linked E i a p q) :
    Way E a.room (q.out a) (p.out a) := by
  obtain ⟨π,k,_,b⟩ := h
  let e := s.given.obeys.view
  let z := k.projection.view.maps (.refl _) u.localPt
  exact e.source.chain (.refl _) u.out (e.maps (.refl _) z) s.out
    (k.sync.backward (.refl _) u.localPt) (e.future (.refl _) z s.localPt b)

theorem forward (s : Chosen E i a p) (u : Chosen E i a q)
    (v : Chosen E i a t) (h : Linked E i a p q) (l : Reaches E i a q t) :
    ∃ y, Here E p.site.room y ∧ Way E p.site.room p.loc y ∧
      Linked E i a (p.moveTo y) t := by
  obtain ⟨π,k,b⟩ := Reaches.next s u v h.reaches l
  exact ⟨_,k.projection.view.maps (.refl _) v.localPt,b,k.read (p:=p) v⟩

end Linked
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! A successor of the common field may refer to any old field. Supply paired
coordinates only where the projections match, and match them again after advancing. -/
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
variable {c : Cases X} {e : Field X} {τ : Place.Row X} {t U : Obj X}

structure Visit (E : Base X) (i : Nat) (a : Field X) (W : Obj X)
    (d : Field (X × Word)) (o : Obj (X × Word)) (r s : Obj X) (c : Cases X)
    (e : Field X) (τ : Place.Row X) (t : Obj X) : Prop where
  hallOf : Hall E i a W d o r s
  held : TermAt E t W
  ground : Ground E i e
  dest : Projection E i (endOf i W d r s c) e τ
  focus : Focused E i a W d o r s c

def witnessAt (i : Nat) (a : Field X) (W : Obj X) (d : Field (X × Word))
    (o : Obj (X × Word)) (τ : Place.Row X) (t : Obj X) : CheckAt X :=
  fun L m x y => Linked L i (a.to m) (locate d o m (t ∘ m) y)
    (address i W d o m (atW (τ ∘ m) x))

namespace Visit
variable (v₀ : Visit E i a W d o r s c e τ t)
include v₀

theorem pull (h : Arrow L E m) :
    Visit L i (a.to m) (W ∘ m) (mapStage d m) (relabel o m) (r ∘ m) (s ∘ m)
      (c.to m) (e.to m) (τ ∘ m) (t ∘ m) :=
  ⟨v₀.hallOf.pull h,v₀.held.pull h,v₀.ground.pull h,
    v₀.dest.pull h,fun z => v₀.focus (h.comp z)⟩

theorem spot [Layered.Fits i] {x : Obj Y} (h : Arrow L E m) (x₀ : Here L (e.room.to m) x) :
    Chosen L i (a.to m) (address i W d o m (atW (τ ∘ m) x)) :=
  v₀.hallOf.seats h (v₀.dest.view.maps h x₀)

theorem rows [Layered.Fits i] : CanLift E e.room (component d id t).room (witnessAt i a W d o τ t) := by
  intro Y L m x y z h x₀ y₀ g z₀ k
  let b := v₀.dest.view
  let q := (v₀.hallOf.moving.read h (b.maps h x₀) (b.maps h z₀)).mp (b.future h x₀ z₀ k)
  exact Linked.forward (v₀.hallOf.chosen h (v₀.held.pull h) y₀)
    (v₀.spot h x₀) (v₀.spot h z₀) g q

theorem back [Layered.Fits i] : AtEnd E e.room (component d id t).room (witnessAt i a W d o τ t) := by
  intro Y L m x y h x₀ y₀ g z
  exact v₀.dest.view.finish h x₀
    ((v₀.hallOf.stops.read h (v₀.dest.view.maps h x₀)).mpr
      (Reaches.final (v₀.hallOf.chosen h (v₀.held.pull h) y₀) (v₀.spot h x₀)
        (Linked.reaches g) z))

theorem setup [Layered.Fits i] : ∃ U π σ f g,
    Amid E i e.room (component d id t).room (witnessAt i a W d o τ t) U π σ f g := by
  let b := v₀.ground.site
  let k := (v₀.hallOf.view (.refl _) v₀.held).obeys.dst.site
  obtain ⟨u,z⟩ := describeTwo (D:=witnessAt i a W d o τ t) b.points k.points
    (fun h x₀ y₀ => askLinked (v₀.hallOf.chosen h (v₀.held.pull h) y₀) (v₀.spot h x₀))
  exact ⟨_,_,_,middle b k (matrixOf b.points k.points z)⟩

theorem aligned [Layered.Fits i] (z : Amid E i e.room (component d id t).room (witnessAt i a W d o τ t)
    U π σ f g) : Parallel E a.room (Terrain.build i U f g)
      (raw σ (via a (component d id t) (index o id t))) (raw π (raw τ (exit i a W d o))) := by
  constructor
  · intro Y L m x h x₀
    exact Reaches.lower (v₀.hallOf.chosen h (v₀.held.pull h) (z.indices.right h x₀))
      (v₀.spot h (z.indices.left h x₀)) (Linked.reaches (z.indices.ok h x₀))
  · intro Y L m x h x₀
    exact Linked.back (v₀.hallOf.chosen h (v₀.held.pull h) (z.indices.right h x₀))
      (v₀.spot h (z.indices.left h x₀)) (z.indices.ok h x₀)

end Visit
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Request the registered cover of the old field using the second coordinate. A hit
gives a paired successor position whose first coordinate is the chosen successor. -/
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
variable {c : Cases X} {e : Field X} {τ : Place.Row X} {t U : Obj X}

def liftCases (c : Cases X) (σ : Place.Row X) : Cases X :=
  ⟨c.ix,fun q k w => c.hits q k (σ q w)⟩

theorem Amid.pull {R : CheckAt X}
    (p : Amid E i M N R U π σ f g) (h : Arrow L E m) :
    Amid L i (M.to m) (N.to m) (fun K n => R K (m ∘ n)) (U ∘ m) (π ∘ m) (σ ∘ m)
      (f ∘ m) (g ∘ m) :=
  ⟨p.lsite.pull h,p.rsite.pull h,
   ⟨p.indices.shape.wk h,fun j => p.indices.left (h.comp j),
    fun j => p.indices.right (h.comp j),fun j => p.indices.ok (h.comp j),
    fun j => p.indices.lift (h.comp j)⟩,
   ⟨p.step.formed.pull h,fun j => p.step.read (h.comp j)⟩,
   ⟨p.endAt.formed.pull h,fun j => p.endAt.read (h.comp j)⟩⟩

namespace Visit
variable {k : Obj X}
variable (v₀ : Visit E i a W d o r s c e τ t)
variable (z₀ : Amid E i e.room (component d id t).room (witnessAt i a W d o τ t)
    U π σ f g)
include v₀ z₀

theorem register :
    Registry E i (Terrain.build i U f g) (liftCases (component d id t).cases σ) := by
  let b := (v₀.hallOf.view (.refl _) v₀.held).obeys.dst.quoted
  exact ⟨b.bearing,fun h u v => b.prices h u (z₀.indices.right h v)⟩

theorem response [Layered.Fits i] (j₀ : TermAt E k (component d id t).cases.ix)
    (u₀ : Here E (Terrain.build i U f g) u) (x₀ : Here E e.room x)
    (l : Way E e.room (atW π u) x)
    (h : Present E i a (locate d o id t (atW σ u)) k (address i W d o id (atW τ x))) :
    ∃ v, Here E (Terrain.build i U f g) v ∧
      Way E (Terrain.build i U f g) u v ∧ EqAt E (atW π v) x e.room.pt ∧
      Has E (right (component d id t).cases.hits k) (atW σ v) := by
  let a₀ := v₀.spot (.refl _) x₀
  obtain ⟨φ,h₀,w,p⟩ := h
  let b₀ := h₀.projection.view.maps (.refl _) a₀.localPt
  let linked₀ := h₀.read (p:=locate d o id t (atW σ u)) a₀
  obtain ⟨v,v₁,r₁,s₁⟩ := z₀.indices.lift (.refl _) x₀ b₀ linked₀
  let c₀ := h₀.projection.src.quoted
  let b₁ := z₀.indices.right (.refl _) v₁
  exact ⟨v,v₁,(z₀.step.read (.refl _) u₀ v₁).mpr
    ⟨stepTo z₀.lsite (z₀.indices.left (.refl _) u₀) x₀ (z₀.indices.left (.refl _) v₁) l r₁,
     stepTo z₀.rsite (z₀.indices.right (.refl _) u₀) b₀ b₁ w s₁⟩,r₁,
    p.byEq (z₀.rsite.sameAt (c₀.fits j₀) b₀ b₁ s₁.rev)⟩

theorem rejected [Layered.Fits i] (j₀ : TermAt E k (component d id t).cases.ix)
    (u₀ : Here E (Terrain.build i U f g) u)
    (d₀ : Has E (no (Terrain.build i U f g) (right (liftCases (component d id t).cases σ).hits k)) u)
    (x₀ : Here E e.room x)
    (l : Way E e.room (atW π u) x)
    (h : Present E i a (locate d o id t (atW σ u)) k (address i W d o id (atW τ x))) :
    Halt E e.room x := by
  obtain ⟨v,v₁,b,q,p⟩ := v₀.response z₀ j₀ u₀ x₀ l h
  let t₀ := z₀.site.refute ((v₀.register z₀).fits j₀) u₀ d₀ v₁ b p
  let h₀ := (z₀.endAt.read (.refl _) v₁).mp t₀
  exact h₀.byEq (z₀.lsite.sameAt z₀.lsite.stops (z₀.indices.left (.refl _) v₁) x₀ q)

end Visit
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! The marked successor field can reuse the original cover of any visited stage.
Eliminate the local reply in the common field using the current field's cover, then
read the projection through both coordinates. -/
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
variable {c : Cases X} {e : Field X} {τ : Place.Row X} {t U : Obj X}

namespace Visit
variable {k : Obj X}
variable (v₀ : Visit E i a W d o r s c e τ t)
variable (z₀ : Amid E i e.room (component d id t).room (witnessAt i a W d o τ t)
    U π σ f g)
include v₀ z₀

theorem agreed [Layered.Fits i] (u₀ : Here E (Terrain.build i U f g) u)
    (x₀ : Here E e.room x) (l : Way E e.room (atW π u) x) :
    Reaches E i a (locate d o id t (atW σ u)) (address i W d o id (atW τ x)) := by
  let b₀ := z₀.indices.left (.refl _) u₀
  let h := v₀.dest.view
  let y := v₀.hallOf.moving.read (.refl _) (h.maps (.refl _) b₀) (h.maps (.refl _) x₀)
  exact Reaches.next (v₀.hallOf.chosen (.refl _) v₀.held (z₀.indices.right (.refl _) u₀))
    (v₀.spot (.refl _) b₀) (v₀.spot (.refl _) x₀)
    (Linked.reaches (z₀.indices.ok (.refl _) u₀)) (y.mp (h.future (.refl _) b₀ x₀ l))

theorem localStop [Layered.Fits i] (j₀ : TermAt E k (component d id t).cases.ix)
    (u₀ : Here E (Terrain.build i U f g) u)
    (d₀ : Has E (no (Terrain.build i U f g) (right (liftCases (component d id t).cases σ).hits k)) u) :
    Halt E (Terrain.build i U f g) u := by
  let y := z₀.indices.left (.refl _) u₀
  let w := z₀.indices.right (.refl _) u₀
  obtain ⟨J,J₀,b⟩ := v₀.focus (.refl _) v₀.held w (.refl _) j₀
  obtain ⟨t',k₀,p⟩ := v₀.dest.passage (.refl _) J₀
  let n₀ := v₀.ground.site
  apply (z₀.endAt.read (.refl _) u₀).mpr
  apply v₀.ground.dense (.refl _) k₀ y
  refine n₀.dismiss (v₀.ground.quoted.fits k₀) y ?_
  intro Y L m x a₀ x₀ l r₀
  let v := v₀.pull a₀
  let z := z₀.pull a₀
  let io := v.agreed z (u₀.pull a₀) x₀ l
  refine b a₀ (v₀.dest.view.maps a₀ x₀) (p a₀ x₀ r₀) io (n₀.bottom a₀ x₀) ?_ ?_
  · intro Z K n h q
    exact (v.pull h).rejected (z.pull h) (j₀.pull (a₀.comp h)) (u₀.pull (a₀.comp h))
      (d₀.pull (a₀.comp h)) (x₀.pull h) (l.pull h) q
  · intro Z K n h q
    exact v.dest.view.finish h (x₀.pull h) q

theorem bank [Layered.Fits i] : Bank E i (Terrain.build i U f g) (liftCases (component d id t).cases σ) :=
  ⟨z₀.site,v₀.register z₀,fun h => (v₀.pull h).localStop (z₀.pull h)⟩

theorem sign [Layered.Fits i] : ∃ c', Ground E i ⟨Terrain.build i U f g,c'⟩ ∧
    Projection E i (component d id t) ⟨Terrain.build i U f g,c'⟩ σ := by
  obtain ⟨l,k,w,h⟩ := (v₀.bank z₀).signed
  have a₀ : Carry E (Terrain.build i U f g) (component d id t).cases
      (liftCases (component d id t).cases σ) σ :=
    fun _ u => ⟨_,u,fun _ _ y => y⟩
  exact ⟨_,⟨k.order,z₀.marked,w⟩,
    ⟨(v₀.hallOf.view (.refl _) v₀.held).obeys.dst,k.order,z₀.second v₀.back,
      Carry.seq a₀ h (fun _ y => y)⟩⟩

end Visit
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! A registered visit recovers the list of replies from that very step, separately
from the combined list. The two paths back to the original field remain pointwise
mutually reachable. -/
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
variable {c : Cases X} {e : Field X} {τ : Place.Row X} {t U : Obj X}

open VTree Menu

def Cashed (E : Base X) (i : Nat) (a e : Field X) (H : Place.Row X)
    (A : Obj X) (R : Review X) (q x : Obj X) :=
  ∃ k π u η p, Ground E i k ∧ OpenMap E i e.room k.room π ∧
    Here E k.room u ∧ EqAt E (atW π u) x e.room.pt ∧
    Projection E i a k η ∧ Parallel E a.room k.room η (raw π H) ∧
    Ready E i A p ∧ Includes E i A p q ∧ R E id k η p

theorem Visit.spend [Layered.Fits i] {R : Review X} {p q w' : Obj X}
    (v₀ : Visit E i a W d o r s c e τ t)
    (_w₀ : TermAt E w W)
    (j₀ : Act E i a (component d id w) (component d id t) A R
      (index o id w) (index o id t) u w' p)
    (l : Includes E i A p q)
    (x₀ : Here E e.room x)
    (seen : Seen E i a (component d id t) (address i W d o id (atW τ x)).site
      (index o id t) (address i W d o id (atW τ x)).map) :
    Cashed E i a e (raw τ (exit i a W d o)) A R q x := by
  obtain ⟨z,z₁,k⟩ := Linked.over (v₀.spot (.refl _) x₀) seen
  obtain ⟨U,α,β,f₁,f₂,p₀⟩ := v₀.setup
  obtain ⟨v,v₁,k₀,_⟩ := p₀.indices.lift (.refl _) x₀ z₁ k
  obtain ⟨C,bank,proj⟩ := v₀.sign p₀
  let h := v₀.hallOf
  let x₂ := (h.view (.refl _) v₀.held).obeys
  obtain ⟨φ,x₃,z₀,answer⟩ := j₀.answer (.refl _) bank proj
  let y := eqPass h.home.site x₃.view.maps (x₂.compose proj).view.maps z₀
  have x₄ : MapTo E a.room (Terrain.build i U f₁ f₂) (raw α (raw τ (exit i a W d o))) :=
    fun e' b' => h.exitView.maps e' (v₀.dest.view.maps e' (p₀.indices.left e' b'))
  exact ⟨_,_,_,_,_,bank,p₀.openAt v₀.rows,v₁,k₀,x₃,
    y.follow (v₀.aligned p₀) h.home.site x₃.view.maps (x₂.compose proj).view.maps x₄,
    j₀.menu,l,answer⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Select any task after combining the fields. Once a successor reaches that task,
obtain its reply and local witness using only covers registered by the projection. -/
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
variable {c : Cases X} {e : Field X} {τ : Place.Row X} {t U : Obj X}

open VTree Menu
variable {R : Rate X} {y : Twin X} {q J : Obj X}
variable {D : Field Y} {θ : Place.Row Y} {b₀ x₀ : Obj Y}

theorem Schedule.visit [Layered.Fits i] (p : Schedule E i a A I R W d o y q r s c J w)
    (h : Arrow L E m) (b : TermAt L b₀ (I ∘ m))
    (g : Ground L i D) (k : Projection L i ((endOf i W d r s c).to m) D θ)
    (v : Here L D.room x₀)
    (hit : challengeAt i a W d o y L m b₀ (atW θ x₀)) :
    Cashed L i (a.to m) D (raw θ (exit i a W d o ∘ m))
      (A ∘ m) (task R m b₀) (q ∘ m) x₀ := by
  obtain ⟨t,t₀,e₀⟩ := hit
  obtain ⟨z,u₀,v₀,j,paid,ch⟩ := p.work.nextStep h t₀ b
  let u := Visit.mk (p.hallOf.pull h) z g k (fun v' => p.recover (h.comp v'))
  exact u.spend t₀ paid ch v e₀

def Split (E : Base X) (i : Nat) (a e : Field X) (H : Place.Row X)
    (A : Obj X) (R : Review X) (q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
     Arrow L E m → Here L (e.room.to m) x →
     (∀ {Z : Type} {K : Base Z} {n : Z → Y} {z : Obj Z},
       Arrow K L n → Here K (e.room.to (m ∘ n)) z →
       Way K (e.room.to (m ∘ n)) (x ∘ n) z →
       Cashed K i (a.to (m ∘ n)) (e.to (m ∘ n)) (H ∘ m ∘ n)
         (A ∘ m ∘ n) (after R (m ∘ n)) (q ∘ m ∘ n) z →
       Halt K (e.room.to (m ∘ n)) z) → Halt L (e.room.to m) x

theorem Schedule.split [Layered.Fits i] (p : Schedule E i a A I R W d o y q r s c J w)
    (h : Arrow L E m) (b : TermAt L b₀ (I ∘ m))
    (g : Ground L i D) (k : Projection L i ((endOf i W d r s c).to m) D θ) :
    Split L i (a.to m) D (raw θ (exit i a W d o ∘ m))
      (A ∘ m) (task R m b₀) (q ∘ m) := by
  obtain ⟨u,l,u₀⟩ := p.recur h b
  obtain ⟨j,v,j₀⟩ := k.passage (.refl _) l
  intro Z K n x e₀ t₀ z
  let g₀ := g.pull e₀
  let j₁ := v.pull e₀
  refine g.dense e₀ j₁ t₀ (g₀.site.dismiss (g₀.quoted.fits j₁) t₀ ?_)
  intro T F o' y₀ r₀ y₁ y₂ hit
  let m₀ := e₀.comp r₀
  let m₁ := h.comp m₀
  let y₃ := k.view.maps m₀ y₁
  let t := (p.asks.read m₁ (b.pull m₀) y₃).mp (u₀ m₀ y₃ (j₀ m₀ y₁ hit))
  exact z r₀ y₁ y₂ (p.visit m₁ (b.pull m₀) (g.pull m₀) (k.pull m₀) y₁ t)

end AddressClosure
end Place

end Annotated.Layered.Mahlo
