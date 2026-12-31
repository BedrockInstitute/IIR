module

public import IIR.Height.Sharpness
public import IIR.Ordinary.Domains

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3600

section
set_option maxHeartbeats 620000
namespace Annotated.Layered.Mahlo.Place.AddressClosure
open Annotated.Write hiding U
open Annotated.Layered.Script VTree Menu
variable [Book]

/-- One initial state and one transition at each letter. -/
def Run (i : Nat) : Prop :=
  ∀ {X : Type} {E : Base X} {a : Field X} {A I : Obj X} {R : Rate X},
    Ground E i a → Form E I i → Team E i a A I R →
      ∃ W d l, Office E i a W d l ∧ Prescribes E i a A I R W d l

namespace Uncharged
variable {X : Type} {E : Base X} {i : Nat}
    {a : Field X} {R : Rate X} {A I : Obj X}

theorem gather [Deep i] (run : Run i) (s : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (t : Team E i a A I R) :
    ∃ W d l y q, Running E i a A I R W d l y q := by
  obtain ⟨W,d,l,c,u⟩ := run s h t
  let j := h.wk c.small.drop
  let r := c.small.drop.comp j.drop
  obtain ⟨y,f,g,v,y₀,p⟩ := u r (c.small.var.pull j.drop) j.var
  let m₁ := merged (k.wk c.small.drop) j p.menu
  let m₂ := merged k c.small m₁
  refine ⟨W,d,l,y,_,⟨c,h,k,m₂,y₀,?_⟩⟩
  intro Y L m x j₀ b x₀ j₁
  let b₁ := along b c.small x₀
  let b₂ := along b₁ j j₁
  let e₁ := partOf (k.wk c.small.drop) j p.menu b₁ j₁
  let e₂ := partOf k c.small m₁ b x₀
  exact ⟨y₀.pull b₂,_,_,_,p.pull b₂,e₁.chain e₂⟩

theorem schedule [Deep i] (run : Run i) (p : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (t : Team E i a A I R) :
    ∃ W d l y q r s c J w, Schedule E i a A I R W d l y q r s c J w := by
  obtain ⟨W,d,l,y,q,r⟩ := gather run p h k t
  exact ⟨_,_,_,_,_,arrange r⟩

theorem batch [Deep i] (run : Run i) (b : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (u : Team E i a A I R) (v : Reusable E i a A I R) :
    ∃ e π σ q, Ground E i e ∧ Enlarges E i a e π σ ∧
      Ready E i A q ∧ Wages E i e I R π q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := schedule run b h k u
  exact ⟨_,_,_,_,p.complete,p.start,p.work.whole,p.wages v⟩

end Uncharged

end Annotated.Layered.Mahlo.Place.AddressClosure

end

section
/-! A single walk along words suffices for simultaneous small replies. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure
variable [Book] {X : Type} {E : Base X} {i : Nat}
  {a : Field X} {S : Room X} {π : Place.Row X}
  {A I f : Obj X} {G : Grid X}
open VTree Menu Guard
class Walk (i : Nat) : Prop where
  run : Run i

namespace Registering
variable [Canopy.Recipes] [Canopy.WithTrees]
theorem mergeOnWords [Walk i] [Deep i] (z : Ground E i a) (u : View E i i S a.room π)
    (k : Form E A (i+1)) (t₀ : Form E I i) (h : TermAt E f (line I (question i S A)))
    (c : Questions E i a I G) (p : Covered E i a S π I G A f) :
    ∃ d σ τ q, Ground E i d ∧ Enlarges E i a d σ τ ∧
      Ready E i A q ∧ Settled E i d S π σ I G A f q := by
  have s : Team E i a A I (assignments i S π G I A f) := fun j y₀ => p j y₀
  obtain ⟨d,ρ,α,w,d₀,k₀,g,q⟩ := Uncharged.batch Walk.run z t₀ k s (payable u k t₀ h c).reusable
  exact ⟨d,ρ,α,w,d₀,k₀,g,fun j y₀ => q j y₀⟩

end Registering
end Place.AddressClosure
end Annotated.Layered.Mahlo

namespace Annotated.Layered

namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

theorem Each.byWalk [Walk i] [BottomRoom] [Deep i] (c : Each E i M a π p I f)
    (s : Valid E i M a π p) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M)))
    (r : Refute E i M a π p (everyName i M I f)) :
    Response E i M p.field (p.route a π) p.test p.prior := by
  have t : Covered E i p.field M (p.route a π) I (constantGrid p.test)
      (candidates i M) (marked i M I f p.prior) :=
    fun j x₀ => All.team (Each.answers c s b v) s b (againAt s.view b v) j x₀
  have q₀ : Questions E i p.field I (constantGrid p.test) :=
    fun j _ => ⟨s.small.pull j,s.rising.pull j⟩
  obtain ⟨d,σ,τ,x,d₀,l,x₀,g⟩ := Registering.mergeOnWords s.localSite s.view
    (read s.view).namesTy b (markAt s.view b v s.prompt) q₀ t
  have z := l.down
  apply Response.before l
  exact r.reclaim s (everyTyped s.view b v) d₀ z x₀
    (Series.all (s.view.compose z.view) b v s.prompt x₀ (rawGrows z.view s.rising)
      (series s.view b v s.prompt x₀ s.rising z g))

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered

end

end

section
set_option maxRecDepth 3500
namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)

namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

theorem Each.applyWalk [BottomRoom] [Walk i] [Deep i] (c : Each E i M a π p I f) (s : Valid E i M a π p)
    (b : Form E I i) (v : TermAt E f (line I (localNames i M)))
    (r : Refute E i M a π p (everyName i M I f)) :
    Stop E i M a π p := by
  apply s.stops
  intro Y L m d σ j d₀ h
  let t := s.pull j
  obtain ⟨w,z⟩ := focusStep t d₀ h (h.view.form t.small) (rawGrows h.view t.rising)
    (fun _ _ y => y)
  apply unfocus t h w
  apply Each.byWalk (z.each t w (Each.pull c j)) w (b.wk j) (v.pull j)
  rw [← everyMove]
  exact z.refute t w (Refute.pull r j)

theorem allByWalk [BottomRoom] [Walk i] [Deep i] (s : Valid E i M a π p) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) :
    Force E i M a π p (everyName i M I f) ↔ Each E i M a π p I f := by
  refine ⟨fun h => Force.each s b v h,?_⟩
  intro c Y L m q σ j t z k
  rw [everyMove] at k
  exact Each.applyWalk (z.each (s.pull j) t (Each.pull c j)) t (b.wk j) (v.pull j) k

variable {c : Table X} {r : World (X × Word)}

namespace Interpretation
variable (model : Interpretation E i M a π c G)
include model

theorem gatherByWalk [Walk i] [BottomRoom] [Deep i] (k : Form E I i) (g₀ : TermAt E g (line I (localNames i M)))
    (w₀ : Here E (c.room i) w) :
    Has E (Place.right G (everyName i M I g)) w ↔ Has E (gather I (hi G I (localNames i M) g)) w := by
  let u := model.positions.actual w₀
  let j := model.names.guards k g₀
  refine (model.here (everyTyped u.view k g₀) w₀).trans ((allByWalk u k g₀).trans ?_)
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
namespace Model
open AddressClosure (Walk)
variable {G : Grid X}
theorem fromWords [Walk i] [BottomRoom] [Deep i] {a : AddressClosure.Field X} {c : Outer.Table X}
    (s : Site E i M) (b : Outer.Interpretation E i M a π c G) :
    Laws E i (i+1) (family i M.pt) (bright i M) (c.room i) G :=
  ⟨⟨_,_,localWords s,alwaysOn s⟩,b.names,fun r => (b.pull r).invert,
    fun r => (b.pull r).combine,fun r => (b.pull r).gatherByWalk⟩
end Model

end Mahlo.VTree.Guard
end Annotated.Layered

end

section
/-! Uncharged realization of each bounded test in the larger room. -/
set_option maxRecDepth 3000
set_option maxHeartbeats 540000

namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D G H : Grid X} {P Q π : Place.Row X}

open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
variable {a₀ : Field X} {c : Guard.Outer.Table X} {k : Nat} {ρ : Fin k → Obj X}

variable [BottomRoom] [AddressClosure.Walk i] [Deep i]
theorem wordSense (u : Site E i M) (s : Guard.Outer.Interpretation E i M a₀ π c G) :
    Sense E i (i+1) (localNames i M) (c.room i) (localDeck i M G) :=
  read (Model.fromWords u s)

theorem wordMatrix (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code k) (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w) :
    Guard.Outer.Force E i M a₀ π (c.entry w) (localCode i M B ρ) ↔
      Has E (Bounded.val i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ) w := by
  have v := s.positions.actual w₀
  have d := matrixSound i (i+1) B (Model.fromWords v.origin.source s) h
  exact (s.here d.code w₀).symm.trans (d.atPoint w₀)

theorem Interpretation.walkTop (s : Guard.Outer.Interpretation E i M a₀ π c G) :
    Sense E i (i+1) (localNames i M) (c.room i) (localDeck i M G) := by
  refine ⟨s.names,?_,?_⟩
  · intro Y L m x y r x₀ y₀
    apply atActual
    intro Z K n w u w₀
    let t := s.pull (r.comp u)
    exact (wordSense (t.positions.actual w₀).origin.source t).similarAt (x₀.pull u) (y₀.pull u)
  · intro Y L m x y w r x₀ y₀ w₀
    let t := s.pull r
    exact (wordSense (t.positions.actual w₀).origin.source t).unfoldPair x₀ y₀ w₀

end Annotated.Layered.Mahlo.VTree.DomainTests

namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [BottomRoom] [AddressClosure.Walk i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X}

def freePoint (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w) : Point :=
  ⟨X,E,i,inferInstance,localNames i M,c.room i,DomainTests.packet i (family i M.pt) (bright i M) G,
    DomainTests.read (Guard.Model.fromWords s d),w,w₀,⟨_,vacantAt d.names.syntaxTy⟩⟩

variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)

set_option maxRecDepth 4096 in
theorem freeMove (r : Arrow L E m) {v : Obj Y} (v₀ : Here L ((c.room i).to m) v) :
    (freePoint s d w₀).after r v₀ = freePoint (s.pull r) (d.pull r) v₀ := by
  cases i <;> rfl

theorem freeLit : Lit (freePoint s d w₀).base (freePoint s d w₀).F (freePoint s d w₀).room
    (DomainTests.marks (freePoint s d w₀).deck) (topGate i M) :=
  d.lit s

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

namespace Annotated.Layered.Mahlo
variable [Book] [WithW]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Trails.Free
variable [Canopy.Recipes] [Canopy.WithTrees]
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

section
def route (i j : Nat) (I T z y : Obj X) :=
  Annotated.Layered.Zero.iterate i j (slot i I) (arity i I) T (mode i j I T z y)

variable (h : Form E I i) (c : Form E T j) (z₀ : TermAt E z T)
  (y₀ : TermAt E y (line T (line I T)))
include h c z₀ y₀
variable [Annotated.Layered.Zero.Slot i j]
theorem routeAt [Layered.Fits j] [Deep i] : TermAt E (route i j I T z y) (line (list i I) T) :=
  Annotated.Layered.Zero.iterates (plan h) c (accept h c z₀ y₀)

theorem launch [Layered.Fits j] [Deep i] : EqAt E (call (list i I) T (route i j I T z y) (nil i I)) z T := by
  let n := blankAt h
  let b := (plan h).field n
  let r := routeAt h c z₀ y₀
  let k := Annotated.Layered.Zero.iteratesBeta (plan h) c (accept h c z₀ y₀) n (abortAt h)
  let p := visitBeta h c (processAt h c y₀) (beginAt h c z₀) false (noEntry h)
  let q := (compose b (listAt h) c r (abortAt h)).conv
    (funEq b (release h (falseBit E) (noEntry h)) c.same)
  let d := mapType (bit E) (widthAt E i) (falseBit E)
  let e := imageSame (bit E) (widthAt E i) (markAt h n)
    (firstBeta (bit E) (labelsAt h) (falseBit E) (noEntry h))
  let w := arrowAlong (funEq d e.rev c.same) c.same p.rev q.same
  exact k.thenEq (w.rev.thenEq (beginBeta h c z₀ q))

theorem push [Layered.Fits j] [Deep i] (a₀ : TermAt E a (list i I)) (x₀ : TermAt E x I) :
    EqAt E (call (list i I) T (route i j I T z y) (cons i I a x))
      (run I T y (call (list i I) T (route i j I T z y) a) x) T := by
  let n := indexAt h x₀
  let b := (plan h).field n
  let a₁ := priorAt h x₀ a₀
  let r := routeAt h c z₀ y₀
  let k := Annotated.Layered.Zero.iteratesBeta (plan h) c (accept h c z₀ y₀) n a₁
  let p := visitBeta h c (processAt h c y₀) (beginAt h c z₀) true (addEntry h x₀)
  let src := compose b (listAt h) c r a₁
  let q := src.conv (funEq b (release h (trueBit E) (addEntry h x₀)) c.same)
  let d := mapType (bit E) (widthAt E i) (trueBit E)
  let e := imageSame (bit E) (widthAt E i) (markAt h n)
    (firstBeta (bit E) (labelsAt h) (trueBit E) (addEntry h x₀))
  let w := arrowAlong (funEq d e.rev c.same) c.same p.rev q.same
  have e₀ : EqAt E (call (list i I) T (route i j I T z y) (cons i I a x))
      (invoke i I T y x (ObjectTrees.chain (see i (slot i I) (arity i I) (index i I x))
        (list i I) T (route i j I T z y)
        (funOf (see i (slot i I) (arity i I) (index i I x)) (list i I) (next a)))) T :=
    k.thenEq (w.rev.thenEq
      (processBeta h c y₀ x₀ (src.conv (funEq b (atWidth h x₀) c.same))))
  let point := (Script.sole E i).conv (atWidth h x₀).rev
  let s := composeBeta b (listAt h) c r a₁ point
  let s₁ := use b (listAt h) a₁ point
  let e₁ := beta b ((listAt h).wk b.drop) (a₀.pull b.drop) point
  let e₂ := s.thenEq (arrowEq (listAt h) c r.same s₁ e₁)
  let e₃ := arrowAlong (atWidth h x₀) c.same src.same point.same
  exact e₀.thenEq (arrowEq h c (arrowEq c (funSpace h c) y₀.same e₃.second
    (e₃.rev.thenEq e₂)) x₀ x₀.same)

end

section
open AddressClosure
variable {s : Twin X}

def path (i j : Nat) (I T z : Obj X) (s : Twin X) :=
  route i j I T z (funOf T (line I T) (funOf (next I) (next T) s))

variable (h : Form E I i) (c : Form E T j)
  (d : TermAt (h.wk c.drop).bind s (again T))
include h c d

variable (z₀ : TermAt E z T)
include z₀

variable [Annotated.Layered.Zero.Slot i j]
theorem pathAt [Deep i] [Layered.Fits j] : TermAt E (path i j I T z s) (line (list i I) T) :=
  routeAt h c z₀ (binary h c d)

theorem startAt [Deep i] [Layered.Fits j] : EqAt E (call (list i I) T (path i j I T z s) (nil i I)) z T :=
  launch h c z₀ (binary h c d)
theorem continueAt [Deep i] [Layered.Fits j] (a₀ : TermAt E a (list i I)) (x₀ : TermAt E x I) :
    EqAt E (call (list i I) T (path i j I T z s) (cons i I a x))
      (onTwo s id (call (list i I) T (path i j I T z s) a) x) T :=
  (push h c z₀ (binary h c d) a₀ x₀).thenEq
    (atPair h c d (use (listAt h) c (pathAt h c d z₀) a₀) x₀)

omit [Book] [WithW] [Canopy.WithTrees] [Annotated.Layered.Zero.Slot i j] h c d z₀ in
theorem recode {s : Twin X} (m : Y → X) :
    path i j I T z s ∘ m = path i j (I ∘ m) (T ∘ m) (z ∘ m)
      (s ∘ fun y => ((m y.1.1,y.1.2),y.2)) := rfl
theorem continueAfter [Deep i] [Layered.Fits j] {a x : Obj Y} (r : Arrow L E m)
    (a₀ : TermAt L a (list i (I ∘ m))) (x₀ : TermAt L x (I ∘ m)) :
    EqAt L (call (list i (I ∘ m)) (T ∘ m) (path i j I T z s ∘ m) (cons i (I ∘ m) a x))
      (onTwo s m (call (list i (I ∘ m)) (T ∘ m) (path i j I T z s ∘ m) a) x) (T ∘ m) := by
  let p := c.wk r
  let q := along (r.comp p.drop) c p.var
  let f := (h.wk c.drop).wk q
  let k := along (q.comp f.drop) (h.wk c.drop) f.var
  rw [recode]
  exact continueAt (h.wk r) p (d.pull k) (z₀.pull r) a₀ x₀

end

end Trails.Free
end Annotated.Layered.Mahlo

/-! The recording of a succession of replies requires one small tree of finite words.
The transition below is the constructor itself, also in a changed context. -/
namespace Annotated.Layered.Mahlo.Place.AddressClosure.Free
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)
variable [Book] [WithW]
variable {X : Type} {E : Base X} {i : Nat} {a : Field X} {A I : Obj X} {R : Rate X}

def OnCons (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (d : Field (X × Word)) (l : Obj (X × Word)) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y}, Arrow L E m →
    TermAt L x (Trails.list i I ∘ m) → TermAt L j (I ∘ m) →
    let y := Trails.cons i (I ∘ m) x j
    ∃ u v t, TermAt L y (Trails.list i I ∘ m) ∧
      Act L i (a.to m) (component d m x) (component d m y) (A ∘ m) (task R m j)
        (index l m x) (index l m y) u v t

variable [Recipes] [WithTrees] [Deep i] [Annotated.Layered.Zero.Up i]

theorem landOnCons (s : Ground E i a) (h : Form E I i) (q : Team E i a A I R) :
    ∃ d l, Office E i a (Trails.list i I) d l ∧ OnCons E i a A I R d l := by
  obtain ⟨T,b,o,p⟩ := display s.toInOrder
  obtain ⟨w,w₀,o₀⟩ := p.embed (.refl _) s (.unit s.toInOrder)
  obtain ⟨t,u,v,y,z,e⟩ := serve p h q
  let W := Trails.list i I
  let D := Trails.Free.path i (i+1) I T w t
  let c := Trails.listAt h
  let d := Trails.Free.pathAt h p.form z w₀
  let a₀ := along c.drop p.form (use (c.wk c.drop) (p.form.wk c.drop) (d.pull c.drop) c.var)
  let ν := interpretation W T D
  refine ⟨b.to ν, o ∘ ν, ⟨s,c,?_,p.read.pull a₀,p.over.pull a₀⟩,?_⟩
  · let k := Trails.emptyAt h
    exact ⟨_,k,o₀ (.refl _) (use c p.form d k) (Trails.Free.startAt h p.form z w₀).rev⟩
  · intro Y L m x j r x₀ j₀ y'
    let typed := fun {k} (g : TermAt L k (W ∘ m)) => use (c.wk r) (p.form.wk r) (d.pull r) g
    let f := Trails.consAt (h.wk r) x₀ j₀
    exact ⟨_,_,_,f,e r (typed x₀) j₀ (typed f) (Trails.Free.continueAfter h p.form z w₀ r x₀ j₀).rev⟩

theorem land (s : Ground E i a) (h : Form E I i) (q : Team E i a A I R) :
    ∃ W d l, Office E i a W d l ∧ Prescribes E i a A I R W d l := by
  obtain ⟨d,l,c,t⟩ := landOnCons s h q
  refine ⟨_,d,l,c,?_⟩
  intro Y L m x j r x₀ j₀
  obtain ⟨u,v,w,f,g⟩ := t r x₀ j₀
  exact ⟨_,u,v,w,f,g⟩

end Annotated.Layered.Mahlo.Place.AddressClosure.Free

section
/-! An actual list of ordinary nodes advances a whole family of replies. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 520000

namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer StableTest StableTest.Rise
open Bounded (Code Env formula)
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [BottomRoom] [AddressClosure.Walk i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)

theorem wordSegments (A : Code (k+1)) : Segmented (freePoint s d w₀) A := by
  intro ρ x
  have b := Guard.Model.fromWords s d
  let h := valuesAt _ ρ
  let q := DomainTests.showSelect b A h x.property
  refine ⟨⟨_,q.code⟩,?_⟩
  intro t f
  let v := freePoint s d w₀
  refine single f (fun t g => ∀ y, inside t y (g ⟨_,q.code⟩) ↔ inside t y (g x) ∧
    At t (SetLogic.cons y (g ∘ ρ)) (formula A)) ?_
  intro Y L m u r a₀ _ y
  unfold At
  rw [matrixAt blank _ _ A]
  unfold reads test
  rw [valuesCons]
  change Has L (DomainTests.member i (i+1) (localNames i M ∘ m) ((c.room i).to m)
    (DomainTests.localDeck i M G ∘ m) y.val
    (Imprint.select i (family i M.pt) (bright i M) x.val A (values v ρ) ∘ m)) u ↔ _
  rw [Imprint.selectMove i (family i M.pt) (bright i M) x.val A (values v ρ) m]
  exact DomainTests.selectLaw (b.pull r) A (h.pull r) (x.property.pull r) y.property a₀

theorem wordFilters {B : SetLogic.F (k+1)} (b : SetLogic.Matrix B) :
    Filter localDiagram (freePoint s d w₀) B := by
  obtain ⟨A,rfl⟩ := Bounded.reify b
  intro v a
  change Segmented v A
  refine single a (fun t _ => Segmented t A) ?_
  intro Y L m u r a₀ _
  rw [freeMove s d w₀ r a₀]
  exact wordSegments (s.pull r) (d.pull r) a₀ A

end Annotated.Layered.Mahlo.VTree.ReflectionStep

namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]

open Guard Guard.Outer Guard.Outer.Speech
open Bounded (Code Env)
variable {k : Nat} {X : Type} {E : Base X} {i : Nat}
    {M : Room X} {w : Obj X} {ρ : Fin k → Obj X}

variable [BottomRoom]

theorem carryFree [Deep i] [AddressClosure.Walk i] (s : Site E i M) (z : Here E M w)
    (B : Code k) (e : Env E i (family i M.pt) ρ)
    (h : Has E (Bounded.val i i (family i M.pt) M (words i M) B ρ) w) :
    ∃ d c G, ∃ a : Interpretation E i M ⟨M,d⟩ (Place.direct X) c G,
      ∃ v, ∃ t : Here E (c.room i) v, (Halt E (c.room i) v → Halt E M w) ∧
        ∃ f : (freePoint s a t).args k, At (freePoint s a t) f (Bounded.formula B) := by
  let r := seated s
  let b := Guard.Outer.Horizontal.step r.toView
  let j := VTree.Horizontal.portable _ _ _ B b r e
  let e₁ := VTree.Horizontal.atImageEnv e b
  have h₁ := (localMeaning r.toView B e₁ z).mpr (j.liftAt r.toView z h)
  obtain ⟨d,c,G,a,v,t,l,o⟩ := Trail.echo s z (codeTyped s B e₁) h₁
  refine ⟨d,c,G,a,v,t,l,(fun n => ⟨_,e₁ n⟩),?_⟩
  exact (matrixAt blank _ _ B).mpr ((DomainTests.wordMatrix a B e₁ t).mp o)

theorem enterFree (u : Tower.World) [AddressClosure.Walk u.height] {B : SetLogic.F k}
    (b : SetLogic.Matrix B) (e : u.args k) (h : Tower.At u e B) :
    ∃ d c G, ∃ a : Interpretation u.base u.height u.room ⟨u.room,d⟩ (Place.direct u.X) c G,
      ∃ v, ∃ t : Here u.base (c.room u.height) v, (Halt u.base (c.room u.height) v → u.endAt) ∧
        ∃ f : (freePoint u.site a t).args k, At (freePoint u.site a t) f B := by
  obtain ⟨P,rfl⟩ := Bounded.reify b
  exact carryFree u.site u.here P (Tower.valuesAt u e)
    ((Tower.matrixAt (Tower.blank Tower.flat) u e P).mp h)

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

section
/-! The finite basis left at an uncharged successor level. -/
set_option maxRecDepth 3900
set_option maxHeartbeats 620000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer StableTest StableTest.Rise
open Bounded (Code Env formula)
open SetLogic.Seven (sPair sUnion sRow sPack)
variable {X : Type} {E : Base X} {i : Nat} [Deep i] [BottomRoom] [AddressClosure.Walk i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)

theorem wordSeparate {B : SetLogic.F (k+1)} (b : SetLogic.Matrix B) :
    Present localDiagram (freePoint s d w₀) (SetLogic.close (SetLogic.separate B)) :=
  Rise.Filter.fulfills (wordFilters s d w₀ b)

def fixedCollection (u : Point) :=
  Present localDiagram u (SetLogic.close (SetLogic.collect SetLogic.Seven.C))

def coversMembers (u : Point) :=
  Present localDiagram u (IIR.Thin.ax 1)

theorem wordCurrent (j : coversMembers (freePoint s d w₀))
    (l : fixedCollection (freePoint s d w₀)) :
    Current (scene (freePoint s d w₀)) (IIR.Thin.ax 1 :: rates) := by
  let b := freeLit s d w₀
  have t : Light (freePoint s d w₀) := ⟨_,b⟩
  intro C g
  change Present localDiagram (freePoint s d w₀) C
  change C ∈ [SetLogic.infAx, IIR.Thin.ax 1, SetLogic.pair,SetLogic.unionAx,
    SetLogic.close (SetLogic.separate sPair.form),SetLogic.close (SetLogic.separate sUnion.form),
    SetLogic.close (SetLogic.separate sRow.form),SetLogic.close (SetLogic.separate sPack.form),
    SetLogic.close (SetLogic.collect SetLogic.Seven.C)] at g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Chain.infinity b
  · exact j
  · exact Pairs.fulfills (pairs t)
  · exact Unions.fulfills (unions t)
  · exact wordSeparate (B:=sPair.form) s d w₀ sPair.cert
  · exact wordSeparate (B:=sUnion.form) s d w₀ sUnion.cert
  · exact wordSeparate (B:=sRow.form) s d w₀ sRow.cert
  · exact wordSeparate (B:=sPack.form) s d w₀ sPack.cert
  · exact l

omit [BottomRoom] [AddressClosure.Walk i] in
theorem freeSteps [WithComputation] [Annotated.Layered.Zero.Up i] : AddressClosure.Walk i :=
  ⟨fun s h t => AddressClosure.Free.land s h t⟩

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

/-! For the uncharged positive indices the work still needed is one
fixed collection sentence and one instance of admissible coverage. -/
set_option maxRecDepth 4000
set_option maxHeartbeats 650000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open Guard Guard.Outer StableTest StableTest.Rise StableTest.HeightTransfer
variable [Book] [Recipes] [WithTrees] [BottomRoom]

def AtWordRooms (i : Nat) [Deep i] [AddressClosure.Walk i] (P : Point → Prop) : Prop :=
  ∀ (X : Type) (E : Base X) (M : Room X) (s : Site E i M)
    {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X} {c : Table X} {w : Obj X}
    (d : Interpretation E i M a π c G) (w₀ : Here E (c.room i) w),
    P (freePoint s d w₀)

theorem supply {i : Nat} [Deep i] [AddressClosure.Walk i]
    (cover : AtWordRooms i coversMembers) (collect : AtWordRooms i fixedCollection) : Host i := by
  intro u e k B b ρ h
  subst i
  obtain ⟨f,c,G,a,v,t,l,η,j⟩ := enterFree u b ρ h
  exact ⟨freePoint u.site a t,rfl,⟨_,u.seed.property⟩,l,
    wordCurrent u.site a t (cover _ _ _ u.site a t) (collect _ _ _ u.site a t),η,j⟩

section
variable {i : Nat} [Deep i] [Annotated.Layered.Zero.Up i] [WithComputation]

def remaining (P : Point → Prop) : Prop :=
  letI : AddressClosure.Walk i := freeSteps
  AtWordRooms i P

theorem place (a : remaining (i:=i) coversMembers) (b : remaining (i:=i) fixedCollection) :
    Host i := by
  letI : AddressClosure.Walk i := freeSteps
  exact supply a b
end

end Annotated.Layered.Mahlo.VTree.ReflectionStep
