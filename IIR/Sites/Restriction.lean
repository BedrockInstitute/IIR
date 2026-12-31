module

public import IIR.Sites.Forcing

@[expose] public section

set_option autoImplicit false

/-! Treat the small field itself as an input or output. Supply its three coordinates
in order, then supply evidence that they decode to a small field. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace Terrain

def build (i : Nat) (A f g : Obj X) : Room X :=
  ⟨A,fun q x y => fibre (A q) i (val (A q) (family i A q) (f q) x) y,fun q x => fibre (A q) i (g q) x⟩

structure Fields (E : Base X) (i : Nat) (A f g : Obj X) : Prop where
  domain : Form E A i
  steps : TermAt E f (line A (family i A))
  stops : TermAt E g (family i A)

namespace Fields

theorem pull (q : Fields E i A f g) (r : Arrow L E m) :
    Fields L i (A ∘ m) (f ∘ m) (g ∘ m) :=
  ⟨q.domain.wk r,q.steps.pull r,q.stops.pull r⟩

theorem unpack [Layered.Fits i] (q : Fields E i A f g) : Chart E i (build i A f g) := by
  refine ⟨q.domain,?_,?_⟩
  · intro Y L m x y r a b
    let p := q.pull r
    exact mapType p.domain (use p.domain (famTy p.domain) p.steps a) b
  · intro Y L m x r a
    let p := q.pull r
    exact mapType p.domain p.stops a
end Fields

def route (i : Nat) (A : Obj X) := line A (family i A)
theorem routed [Layered.Fits i] (a : Form E A i) : Form E (route i A) (i+1) :=
  (funSpace a (famTy a)).level (Nat.max_eq_right (Nat.le_succ _))

abbrev Test (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Obj Y → Prop

def closeAt (R : Test X) (m : Y → X) (A f g : Obj Y) : Question Y :=
  fun K n => R K (m ∘ n) (A ∘ n) (f ∘ n) (g ∘ n)

def lastSlot (R : Test X) : Question (((X × Word) × Word) × Word) :=
  fun L m => R L (fun t => (m t).1.1.1) (fun t => (m t).1.1.2)
    (fun t => (m t).1.2) (fun t => (m t).2)

def perField (i : Nat) (R : Test X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {A f g : Obj Z},
    Arrow K L n → Fields K i A f g → R K (m ∘ n) A f g

def withField (i : Nat) (R : Test X) : Question X := fun L m =>
  ∃ A f g, Fields L i A f g ∧ R L m A f g

variable {R : Test X}

def Check (E : Base X) (i j : Nat) (R : Test X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {A f g : Obj Y},
    Arrow L E m → Fields L i A f g → Say L j (closeAt R m A f g)

theorem perFieldAt [Layered.Fits i] (k : Check E i (i+1) R) :
    Say E (i+1) (perField i R) := by
  let c := univ E i
  let d := routed c.var
  let e := famTy (c.var.pull d.drop)
  have q : Say e.bind (i+1) (lastSlot R) := k ((c.drop.comp d.drop).comp e.drop)
    ⟨(c.var.pull d.drop).pull e.drop,d.var.pull e.drop,e.var⟩
  have u := Say.each c (Say.each d (Say.each e q (.refl)) (.refl)) (.refl)
  refine u.congr ?_
  intro Y L m r
  constructor
  · intro h Z K n A f g s a
    exact h s a.domain (.refl _) a.steps (.refl _) a.stops
  · intro h Z K n A s a T D l f t b V U j g o c₀
    exact h ((s.comp t).comp o) ⟨a.pull (t.comp o),b.pull o,c₀⟩

theorem withFieldAt [Deep i] (k : Check E i (i+1) R) :
    Say E (i+1) (withField i R) := by
  let c := univ E i
  let d := routed c.var
  let e := famTy (c.var.pull d.drop)
  have q : Say e.bind (i+1) (lastSlot R) := k ((c.drop.comp d.drop).comp e.drop)
    ⟨(c.var.pull d.drop).pull e.drop,d.var.pull e.drop,e.var⟩
  have u := Say.reply c (Say.reply d (Say.reply e q (.refl)) (.refl)) (.refl)
  refine u.congr ?_
  intro Y L m r
  constructor
  · rintro ⟨A,a,f,b,g,c₀,k₀⟩
    exact ⟨A,f,g,⟨a,b,c₀⟩,k₀⟩
  · rintro ⟨A,f,g,a,k₀⟩
    exact ⟨A,a.domain,f,a.steps,g,a.stops,k₀⟩
end Terrain
end Place

end Annotated.Layered.Mahlo

/-! Quantify over fields in the object language using their three coordinates. The
universal covers all later changes of base. The existential supplies the coordinates
and evidence for the required conditions here. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace Terrain

abbrev Probe (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Room Y → Prop

def ready (F : Probe X) (m : Y → X) (S : Room Y) : Question Y :=
  fun K n => F K (m ∘ n) (S.to n)

def every (i : Nat) (F : Probe X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {A f g : Obj Z},
    Arrow K L n → Fields K i A f g → Site K i (build i A f g) →
      F K (m ∘ n) (build i A f g)

def pick (i : Nat) (F : Probe X) : Question X := fun L m =>
  ∃ A f g, Fields L i A f g ∧ Site L i (build i A f g) ∧ F L m (build i A f g)

def guarded (i : Nat) (F : Probe X) : Test X := fun L m A f g =>
  (Question.send (Chart.valid i (build i A f g)) (ready F m (build i A f g))) L id

def certified (i : Nat) (F : Probe X) : Test X :=
  fun L m A f g => Site L i (build i A f g) ∧ F L m (build i A f g)

variable {F : Probe X}
def Tests (E : Base X) (i : Nat) (F : Probe X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {A f g : Obj Y}, Arrow L E m →
    Fields L i A f g → Site L i (build i A f g) → Say L (i+1) (ready F m (build i A f g))

theorem everyAt [Layered.Fits i] (t : Tests E i F) : Say E (i+1) (every i F) := by
  have p : Check E i (i+1) (guarded i F) := by
    intro Y L m A f g r h
    apply Say.assuming (Q:=ready F m (build i A f g)) h.unpack.askValid (Nat.le_succ i)
    intro Z K n s c
    exact t (r.comp s) (h.pull s) c
  refine (perFieldAt p).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n A f g s a c
    exact h s a (.refl _) c
  · intro h Z K n A f g s a T D l e c
    exact h (s.comp e) (a.pull e) c

theorem pickAt [Deep i] (t : Tests E i F) : Say E (i+1) (pick i F) := by
  have p : Check E i (i+1) (certified i F) := by
    intro Y L m A f g r h
    apply Say.together (Q:=ready F m (build i A f g)) h.unpack.askValid (Nat.le_succ i)
    intro Z K n s c
    exact t (r.comp s) (h.pull s) c
  exact withFieldAt p

end Terrain
end Place

end Annotated.Layered.Mahlo

/-! Express a projection between two small fields as an object judgement. The object
row accompanying the semantic map gives a term for the old point at each new position. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Question

def eval (M N : Room X) (u : Obj X) : Place.Row X := fun q x => val (N.pt q) (M.pt q) (u q) x

def tracks (M N : Room X) (π : Place.Row X) : Question X :=
  eachPair N.pt N.pt fun q x y => N.rel q x y ⟶ M.rel q (π q x) (π q y)
def ends (M N : Room X) (π : Place.Row X) : Question X :=
  nextOne N.pt fun q x => M.stop q (π q x) ⟶ N.stop q x
def validView (i : Nat) (M N : Room X) (π : Place.Row X) : Question X :=
  fun L m => View L i i (M.to m) (N.to m) (π ∘ m)
def MapTo (E : Base X) (M N : Room X) (π : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y},
    Arrow L E m → Here L (N.to m) u → Here L (M.to m) (atW (π ∘ m) u)

theorem MapTo.pull (p : MapTo E M N π) (r : Arrow L E m) :
    MapTo L (M.to m) (N.to m) (π ∘ m) := fun e h => p (r.comp e) h

variable (s : Site E i M) (t : Site E i N)
include s t

theorem byLine (h : TermAt E f (line N.pt M.pt)) : MapTo E M N (eval M N f) :=
  fun e a => use (t.points.wk e) (s.points.wk e) (h.pull e) a

variable (p : MapTo E M N π)
include p

theorem askTracks : Say E i (tracks M N π) := by
  apply Say.pairAt t.points t.points
  intro Y L m x y e h k
  exact (funSpace (t.passage e h k) (s.passage e (p e h) (p e k))).level (Nat.max_self _)

theorem askEnds : Say E i (ends M N π) := by
  let a := t.points
  let b := (funSpace (s.bottom a.drop (p a.drop a.var)) (t.bottom a.drop a.var)).level
    (Nat.max_self _)
  exact Say.each a (Say.embody b) (.refl)

theorem askView [Layered.Fits i] : Say E i (validView i M N π) := by
  refine ((askTracks s t p).pair (askEnds s t p)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨a,b⟩
    refine ⟨s.pull r,t.pull r,p.pull r,?_,?_⟩
    · intro Z K n x y d x₀ y₀ k
      let e := r.comp d
      exact (a d x₀ y₀).arg (t.passage e x₀ y₀) (s.passage e (p e x₀) (p e y₀)) k
    · intro Z K n x d x₀ k
      let e := r.comp d
      exact (b d x₀).arg (s.bottom e (p e x₀)) (t.bottom e x₀) k
  · intro h
    constructor
    · intro Z K n x y d x₀ y₀
      let e := r.comp d
      apply (sayArrow (t.passage e x₀ y₀) (s.passage e (p e x₀) (p e y₀))).mpr
      intro T D a j
      exact h.future (d.comp j) (x₀.pull j) (y₀.pull j)
    · intro Z K n x d x₀
      let e := r.comp d
      apply (sayArrow (s.bottom e (p e x₀)) (t.bottom e x₀)).mpr
      intro T D a j
      exact h.finish (d.comp j) (x₀.pull j)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Add an indexed family of covers. For each cover, it suffices that stopping at
every future hit entails stopping at the current point. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Question

structure Cases (X : Type) where
  ix : Obj X
  hits : Grid X

def Cases.to (C : Cases X) (m : Y → X) : Cases Y := ⟨C.ix ∘ m,C.hits ∘ m⟩
def cases (i : Nat) (M : Room X) (A f : Obj X) : Cases X := ⟨A,fun q a x => fibre (M.pt q) i (val (A q) (family i M.pt q) (f q) a) x⟩
variable {c d : Cases X}

structure Registry (E : Base X) (i : Nat) (M : Room X) (c : Cases X) : Prop where
  bearing : Form E c.ix i
  prices : ∀ {Y : Type} {L : Base Y} {m : Y → X} {k x : Obj Y},
    Arrow L E m → TermAt L k (c.ix ∘ m) → Here L (M.to m) x →
    Form L (cell (c.hits ∘ m) k x) i

def Founded (E : Base X) (M : Room X) (c : Cases X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {k x : Obj Y},
    Arrow L E m → TermAt L k (c.ix ∘ m) → Here L (M.to m) x →
    Has L (no (M.to m) (right (c.hits ∘ m) k)) x → Halt L (M.to m) x

theorem Registry.pull (e : Registry E i M c) (r : Arrow L E m) :
    Registry L i (M.to m) (c.to m) :=
  ⟨e.bearing.wk r,fun f => e.prices (r.comp f)⟩

theorem Registry.fits (e : Registry E i M c) (u₀ : TermAt E u c.ix) :
    Fits E M i (right c.hits u) := by
  intro Y L m x r x₀
  exact e.prices r (u₀.pull r) x₀

theorem Founded.pull (e : Founded E M c) (r : Arrow L E m) :
    Founded L (M.to m) (c.to m) := fun f => e (r.comp f)

theorem recorded [Layered.Fits i] (s : Site E i M) (h : Form E A i)
    (u₀ : TermAt E f (line A (family i M.pt))) : Registry E i M (cases i M A f) := by
  refine ⟨h,?_⟩
  intro Y L m k x r a b
  exact mapType (s.points.wk r) (use (h.wk r) (famTy (s.points.wk r)) (u₀.pull r) a) b

def demand (M : Room X) (c : Cases X) : Grid X :=
  fun q k x => no M (fun v => c.hits v k) q x ⟶ M.stop q x

def law (M : Room X) (c : Cases X) : Question X := fun L m => Founded L (M.to m) (c.to m)

theorem askCover (s : Site E i M) (e : Registry E i M c) : Say E i (law M c) := by
  have p : Say E i (eachPair c.ix M.pt (demand M c)) := by
    apply Say.pairAt e.bearing s.points
    intro Y L m k x r k₀ x₀
    let t := (s.pull r).fitsNo ((e.pull r).fits k₀)
    exact (funSpace (t.use x₀) (s.bottom r x₀)).level (by simp)
  refine p.congr ?_
  intro Y L m r
  constructor
  · intro h Z K n k x a k₀ x₀
    let b := r.comp a
    let t := (s.pull b).fitsNo ((e.pull b).fits k₀)
    exact (h a k₀ x₀).arg (t.use x₀) (s.bottom b x₀)
  · intro h Z K n k x a k₀ x₀
    let b := r.comp a
    let t := (s.pull b).fitsNo ((e.pull b).fits k₀)
    apply (sayArrow (t.use x₀) (s.bottom b x₀)).mpr
    intro T D u j
    exact h (a.comp j) (k₀.pull j) (x₀.pull j)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Choose a new cover for each old one. Only after choosing its index, verify at all
later points that a hit of the new cover yields a hit of the old one. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Question

variable {c d : Cases X}

def Hand (E : Base X) (N : Room X) (c d : Cases X) (π : Place.Row X) (x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (N.to m) v → Able L (cell (d.hits ∘ m) (y ∘ m) v) →
      Able L (cell (c.hits ∘ m) (x ∘ m) (atW (π ∘ m) v))

def Carry (E : Base X) (N : Room X) (c d : Cases X) (π : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (c.ix ∘ m) →
    ∃ y, TermAt L y (d.ix ∘ m) ∧ Hand L (N.to m) (c.to m) (d.to m) (π ∘ m) x y

def handover (N : Room X) (c d : Cases X) (π : Place.Row X) (x y : Obj X) : Question X :=
  fun L m => Hand L (N.to m) (c.to m) (d.to m) (π ∘ m) (x ∘ m) (y ∘ m)

def carried (N : Room X) (c d : Cases X) (π : Place.Row X) : Question X :=
  fun L m => Carry L (N.to m) (c.to m) (d.to m) (π ∘ m)

theorem Carry.pull (q : Carry E N c d π) (r : Arrow L E m) :
    Carry L (N.to m) (c.to m) (d.to m) (π ∘ m) := fun e => q (r.comp e)

theorem Carry.identity : Carry E N c c (fun _ a => a) :=
  fun _ h => ⟨_,h,fun _ _ k => k⟩

theorem Carry.seq {b : Cases X} (p : Carry E N c d π) (q : Carry E S d b σ)
    (f : MapTo E N S σ) : Carry E S c b (raw σ π) := by
  intro Y L m x r h
  obtain ⟨y,k,v⟩ := p r h
  obtain ⟨z,j,w⟩ := q r k
  refine ⟨z,j,?_⟩
  intro Z K n u e e₀ a
  exact v e (f (r.comp e) e₀) (w e e₀ a)

theorem askHand (t : Site E i N) (c₀ : Registry E i M c)
    (d₀ : Registry E i N d) (p : MapTo E M N π)
    (x₀ : TermAt E x c.ix) (y₀ : TermAt E y d.ix) :
    Say E i (handover N c d π x y) := by
  let k := t.points
  let u := d₀.prices k.drop (y₀.pull k.drop) k.var
  let v := c₀.prices k.drop (x₀.pull k.drop) (p k.drop k.var)
  let h := Say.each k (Say.embody ((funSpace u v).level (Nat.max_self _))) (.refl)
  refine h.congr ?_
  intro Y L m r
  constructor
  · intro g Z K n w e w₀
    let a := r.comp e
    exact (g e w₀).arg (d₀.prices a (y₀.pull a) w₀)
      (c₀.prices a (x₀.pull a) (p a w₀))
  · intro g Z K n w e w₀
    let a := r.comp e
    apply (sayArrow (d₀.prices a (y₀.pull a) w₀)
      (c₀.prices a (x₀.pull a) (p a w₀))).mpr
    intro T D o j
    exact g (e.comp j) (w₀.pull j)

theorem askCarry [Layered.Fits i] (t : Site E i N) (c₀ : Registry E i M c)
    (d₀ : Registry E i N d) (p : MapTo E M N π) :
    Say E i (carried N c d π) := by
  let u := c₀.bearing
  let v := d₀.bearing.wk u.drop
  let e := u.drop.comp v.drop
  let h := askHand (t.pull e) (c₀.pull e) (d₀.pull e) (p.pull e)
    (u.var.pull v.drop) v.var
  exact Say.each u (Say.reply v h (.refl)) (.refl)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! A field carries a small space and its verified covers. The projection accounts for
every old cover. The section need only preserve points and stopping. The original
point and its image under the section followed by projection need only be mutually
reachable. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure

structure Field (X : Type) where
  room : Room X
  cases : Cases X

def Field.to (a : Field X) (m : Y → X) : Field Y :=
  ⟨a.room.to m,a.cases.to m⟩

variable {a d e : Field X}

structure InOrder (E : Base X) (i : Nat) (a : Field X) : Prop where
  site : Site E i a.room
  quoted : Registry E i a.room a.cases
  dense : Founded E a.room a.cases

theorem InOrder.pull (s : InOrder E i a) (r : Arrow L E m) : InOrder L i (a.to m) :=
  ⟨s.site.pull r,s.quoted.pull r,Founded.pull s.dense r⟩

structure Projection (E : Base X) (i : Nat) (a d : Field X) (π : Place.Row X) : Prop where
  src : InOrder E i a
  dst : InOrder E i d
  view : View E i i a.room d.room π
  passage : Carry E d.room a.cases d.cases π

namespace Projection
theorem pull (p : Projection E i a d π) (r : Arrow L E m) :
    Projection L i (a.to m) (d.to m) (π ∘ m) :=
  ⟨p.src.pull r,p.dst.pull r,p.view.pull r,Carry.pull p.passage r⟩

theorem unit (s : InOrder E i a) : Projection E i a a (fun _ x => x) :=
  ⟨s,s,⟨s.site,s.site,fun _ h => h,fun _ _ _ h => h,fun _ _ h => h⟩,Carry.identity⟩

theorem compose (p : Projection E i a d π) (q : Projection E i d e σ) :
    Projection E i a e (raw σ π) :=
  ⟨p.src,q.dst,⟨p.src.site,q.dst.site,fun r a => p.view.maps r (q.view.maps r a),
    fun r a b h => p.view.future r (q.view.maps r a) (q.view.maps r b)
      (q.view.future r a b h),
    fun r a h => q.view.finish r a (p.view.finish r (q.view.maps r a) h)⟩,
    Carry.seq p.passage q.passage q.view.maps⟩

def valid (i : Nat) (a d : Field X) (π : Place.Row X) : Question X :=
  fun L m => Projection L i (a.to m) (d.to m) (π ∘ m)

theorem ask [Layered.Fits i] (s : InOrder E i a) (t : InOrder E i d) (p : MapTo E a.room d.room π) :
    Say E i (valid i a d π) := by
  refine ((askView s.site t.site p).pair (askCarry t.site s.quoted t.quoted p)).congr ?_
  intro Y L m r
  exact ⟨fun q => ⟨s.pull r,t.pull r,q.1,q.2⟩,fun q => ⟨q.view,q.passage⟩⟩
end Projection

def Subsequent (E : Base X) (M N : Room X) (π σ : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
   Here L (N.to m) x → Way L (M.to m) (atW (π ∘ m) x) (atW (σ ∘ m) x)

structure Parallel (E : Base X) (M N : Room X) (π σ : Place.Row X) : Prop where
  forward : Subsequent E M N π σ
  backward : Subsequent E M N σ π

theorem Parallel.pull (p : Parallel E M N π σ) (r : Arrow L E m) :
    Parallel L (M.to m) (N.to m) (π ∘ m) (σ ∘ m) :=
  ⟨fun t => p.forward (r.comp t),fun t => p.backward (r.comp t)⟩

theorem saySubsequent (s : Site E i M) (t : Site E i N)
    (p : MapTo E M N π) (q : MapTo E M N σ) :
    Say E i (fun L m => Subsequent L (M.to m) (N.to m) (π ∘ m) (σ ∘ m)) := by
  let b := t.points
  let l := s.passage b.drop (p b.drop b.var) (q b.drop b.var)
  exact Say.each b (Say.embody l) (Nat.le_refl _)

theorem sayParallel [Layered.Fits i] (s : Site E i M) (t : Site E i N)
    (p : MapTo E M N π) (q : MapTo E M N σ) :
    Say E i (fun L m => Parallel L (M.to m) (N.to m) (π ∘ m) (σ ∘ m)) := by
  refine ((saySubsequent s t p q).pair (saySubsequent s t q p)).congr ?_
  intro Y L m r
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.forward,h.backward⟩⟩

structure Enlarges (E : Base X) (i : Nat) (a d : Field X) (π σ : Place.Row X) : Prop where
  down : Projection E i a d π
  start : View E i i d.room a.room σ
  back : Parallel E a.room a.room (raw σ π) (fun _ x => x)

namespace Enlarges
theorem pull (p : Enlarges E i a d π σ) (r : Arrow L E m) :
    Enlarges L i (a.to m) (d.to m) (π ∘ m) (σ ∘ m) :=
  ⟨p.down.pull r,p.start.pull r,p.back.pull r⟩

theorem refl (s : InOrder E i a) : Enlarges E i a a (fun _ x => x) (fun _ x => x) :=
  ⟨.unit s,(Projection.unit s).view,⟨s.site.stay,s.site.stay⟩⟩

theorem ask [Layered.Fits i] (s : InOrder E i a) (t : InOrder E i d)
    (p : MapTo E a.room d.room π) (q : MapTo E d.room a.room σ) :
    Say E i (fun L m => Enlarges L i (a.to m) (d.to m) (π ∘ m) (σ ∘ m)) := by
  have c : MapTo E a.room a.room (raw σ π) := fun r h => p r (q r h)
  have r₀ : MapTo E a.room a.room (fun _ x => x) := fun _ h => h
  have g := sayParallel s.site s.site c r₀
  refine ((Projection.ask s t p).pair ((askView t.site s.site q).pair g)).congr ?_
  intro Y L m r
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.down,h.start,h.back⟩⟩
end Enlarges
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Specify the field by coordinates, with cover indices and individual hits in the
syntax as well. Subsequent substitutions reuse the chosen coordinates. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {c d : Cases X} {a e : Field X}

def MarkedRoom (E : Base X) (i : Nat) (M : Room X) :=
  ∃ A f g, Terrain.Fields E i A f g ∧ M = Terrain.build i A f g
def MarkedCases (E : Base X) (i : Nat) (M : Room X) (c : Cases X) :=
  ∃ A f, Form E A i ∧ TermAt E f (line A (family i M.pt)) ∧ c = cases i M A f

structure Ground (E : Base X) (i : Nat) (a : Field X) : Prop extends InOrder E i a where
  name : MarkedRoom E i a.room
  legends : MarkedCases E i a.room a.cases

theorem MarkedRoom.pull (s : MarkedRoom E i M) (r : Arrow L E m) :
    MarkedRoom L i (M.to m) := by
  obtain ⟨A,f,g,h,rfl⟩ := s
  exact ⟨_,_,_,h.pull r,rfl⟩
theorem MarkedCases.pull (s : MarkedCases E i M c) (r : Arrow L E m) :
    MarkedCases L i (M.to m) (c.to m) := by
  obtain ⟨A,f,h,k,rfl⟩ := s
  exact ⟨_,_,h.wk r,k.pull r,rfl⟩
theorem Ground.pull (s : Ground E i a) (r : Arrow L E m) : Ground L i (a.to m) :=
  ⟨s.toInOrder.pull r,s.name.pull r,s.legends.pull r⟩

abbrev Topic (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Field Y → Prop
def readAt (P : Topic X) (m : Y → X) (a : Field Y) : Question Y :=
  fun L n => P L (m ∘ n) (a.to n)
def universal (i : Nat) (P : Topic X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {a : Field Z}, Arrow K L n → Ground K i a →
    P K (m ∘ n) a
def particular (i : Nat) (P : Topic X) : Question X := fun L m =>
  ∃ a, Ground L i a ∧ P L m a

def Tests (E : Base X) (i : Nat) (P : Topic X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Field Y},
    Arrow L E m → Ground L i a → Say L (i+1) (readAt P m a)

variable {R : Topic X}

def atCases (i : Nat) (R : Topic X) : Terrain.Probe X := fun L m M =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {c : Cases Z}, Arrow K L n →
    Ground K i ⟨M.to n,c⟩ → R K (m ∘ n) ⟨M.to n,c⟩
def someCases (i : Nat) (R : Topic X) : Terrain.Probe X := fun L m M =>
  ∃ c, Ground L i ⟨M,c⟩ ∧ R L m ⟨M,c⟩

theorem askAllCases [Layered.Fits i] (k : Tests E i R) : Terrain.Tests E i (atCases i R) := by
  intro Y L m A f g r h s
  let M := Terrain.build i A f g
  let u := univ L i
  let v := (funSpace u.var (famTy (s.points.wk u.drop))).level
    (Nat.max_eq_right (Nat.le_succ i))
  let n := u.drop.comp v.drop
  let c := cases i (M.to (Prod.fst ∘ Prod.fst)) (Prod.snd ∘ Prod.fst (α:=Y × Word) (β:=Word)) Prod.snd
  let a := Field.mk (M.to (Prod.fst ∘ Prod.fst)) c
  let d := recorded (s.pull n) (u.var.pull v.drop) v.var
  have q : Say v.bind (i+1) (Question.send (law a.room c) (readAt R (m ∘ (Prod.fst ∘ Prod.fst)) a)) := by
    apply Say.assuming (askCover (s.pull n) d) (Nat.le_succ i)
    intro Z K b j q₀
    let g₀ : Ground K i (a.to b) :=
      ⟨⟨s.pull (n.comp j),d.pull j,q₀⟩,⟨_,_,_,h.pull (n.comp j),rfl⟩,
        ⟨_,_,(u.var.pull v.drop).pull j,v.var.pull j,rfl⟩⟩
    exact k (r.comp (n.comp j)) g₀
  refine (Say.each u (Say.each v q (.refl)) (.refl)).congr ?_
  intro Z K b j
  constructor
  · intro p T D o c e t
    obtain ⟨w,y,b₀,y₀,e₀⟩ := t.legends
    dsimp only at e₀
    subst c
    exact p e b₀ (.refl _) y₀ (.refl _) t.dense
  · intro p T D o B e b₀ V U t y e₁ y₀ W J q₀ l z
    let z₁ := (e.comp e₁).comp l
    exact p z₁ ⟨⟨s.pull (j.comp z₁),recorded (s.pull (j.comp z₁))
      (b₀.pull (e₁.comp l)) (y₀.pull l),z⟩,⟨_,_,_,h.pull (j.comp z₁),rfl⟩,
      ⟨_,_,b₀.pull (e₁.comp l),y₀.pull l,rfl⟩⟩

theorem askSomeCases [Deep i] (k : Tests E i R) : Terrain.Tests E i (someCases i R) := by
  intro Y L m A f g r h s
  let M := Terrain.build i A f g
  let u := univ L i
  let v := (funSpace u.var (famTy (s.points.wk u.drop))).level
    (Nat.max_eq_right (Nat.le_succ i))
  let n := u.drop.comp v.drop
  let c := cases i (M.to (Prod.fst ∘ Prod.fst)) (Prod.snd ∘ Prod.fst (α:=Y × Word) (β:=Word)) Prod.snd
  let a := Field.mk (M.to (Prod.fst ∘ Prod.fst)) c
  let d := recorded (s.pull n) (u.var.pull v.drop) v.var
  have q : Say v.bind (i+1) (Question.join (law a.room c) (readAt R (m ∘ (Prod.fst ∘ Prod.fst)) a)) := by
    apply Say.together (askCover (s.pull n) d) (Nat.le_succ i)
    intro Z K b j q₀
    let g₀ : Ground K i (a.to b) :=
      ⟨⟨s.pull (n.comp j),d.pull j,q₀⟩,⟨_,_,_,h.pull (n.comp j),rfl⟩,
        ⟨_,_,(u.var.pull v.drop).pull j,v.var.pull j,rfl⟩⟩
    exact k (r.comp (n.comp j)) g₀
  refine (Say.reply u (Say.reply v q (.refl)) (.refl)).congr ?_
  intro Z K b j
  constructor
  · rintro ⟨B,b₀,y,y₀,z,k₀⟩
    exact ⟨cases i (M.to b) B y,⟨⟨s.pull j,recorded (s.pull j) b₀ y₀,z⟩,⟨_,_,_,h.pull j,rfl⟩,
      ⟨_,_,b₀,y₀,rfl⟩⟩,k₀⟩
  · rintro ⟨c,t,p⟩
    obtain ⟨w,y,b₀,y₀,e₀⟩ := t.legends
    dsimp only at e₀
    subst c
    exact ⟨w,b₀,y,y₀,t.dense,p⟩

theorem allFields [Layered.Fits i] (k : Tests E i R) :
    Say E (i+1) (universal i R) := by
  refine (Terrain.everyAt (askAllCases k)).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n a e g
    obtain ⟨M,c⟩ := a
    obtain ⟨A,f,u,b,h₀⟩ := g.name
    dsimp only at h₀
    subst M
    exact h e b g.site (.refl _) g
  · intro h Z K n A f u e b t T D o c s g
    exact h (e.comp s) g

theorem oneField [Deep i] (k : Tests E i R) :
    Say E (i+1) (particular i R) := by
  refine (Terrain.pickAt (askSomeCases k)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨A,f,u,b,t,c,g,q⟩
    exact ⟨_,g,q⟩
  · rintro ⟨⟨M,c⟩,g,h⟩
    obtain ⟨A,f,u,b,h₀⟩ := g.name
    dsimp only at h₀
    subst M
    exact ⟨A,f,u,b,g.site,c,g,h⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo
