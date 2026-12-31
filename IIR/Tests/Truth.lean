module

public import IIR.Tests.Enlargement

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered

namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
/-! If a fixed candidate answers under the current condition, that name alone gives a
list of replies of width one. -/
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}
variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

def Reflects (E : Base X) (N : Room X) (H P : Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (N.to m) v → Has L (H ∘ m) v → Has L (P ∘ m) v

theorem singlePaid [Deep i] (s : View E i i M N π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (x₀ : TermAt E x A)
    (u : Reflects E N H (meaning i M N π (call A (localNames i M) f x))) :
    Backed E i M N π H A f (unary i A x) := by
  let g := offeredAt s b h
  let o := singleAt b x₀
  let k := singleHit b x₀
  intro Y L m v r v₀ z
  rw [← moveReject]
  let w := s.target.pull r
  let e := respect (g.pull r) v₀ ((itemAt b o k.1).pull r) (x₀.pull r) (k.2.pull r)
  exact ((bitsAt g o).pull r).witness w v₀ (k.1.pull r) ((u r v₀ z).byEq e.rev)

def Qualified (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (A f x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {e : Field Y} {g : Obj Y},
    Arrow L E m → Ground L i e → Link L i (d.to m) e g →
    Reflects L e.room (Place.raw (via (d.to m) e g) (H ∘ m))
      (meaning i (M.to m) e.room (Place.raw (via (d.to m) e g) (π ∘ m)) (call (A ∘ m) (localNames i M ∘ m) (f ∘ m) (x ∘ m)))

theorem singleDue [Deep i] (s : View E i i M d.room π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (x₀ : TermAt E x A)
    (q : Qualified E i M d π H A f x) :
    due i d A (submit i M π H A f) E id := by
  refine dueAt s b h ?_
  intro Y L m e g r z t
  exact ⟨_,singleAt (b.wk r) (x₀.pull r),singlePaid ((s.pull r).compose t.obeys.view)
    (b.wk r) (h.pull r) (x₀.pull r) (q r z t)⟩

end

section
/-! Refusing the disjunction of a challenge and an old question is equivalent to
refusing both at any point of a given projection. -/
variable [Book] [Recipes] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}
variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

omit [Recipes] in
theorem notOptions [Layered.Fits i] (s : Site E i M) (p : Fixed E M i P) (q : Fixed E M i Q)
    (w₀ : Here E M w) :
    Has E (Place.no M (optionRow i M P Q)) w ↔
      Has E (Place.no M P) w ∧ Has E (Place.no M Q) w := by
  let x := p.flip s
  let y := q.flip s
  let k := s.meetAt x y
  exact Iff.trans ⟨fun t => k.extract w₀ t,fun t => s.positive k.typed k.move w₀ t⟩
    (paired x y w₀)

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}
variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

section
/-! For an open parameter x and a candidate y form B(y,x) ∨ Γ(y), where Γ is the old
question. Both function abstractions are terms of the object calculus. -/
def extended (i : Nat) (M : Room X) (I f g : Obj X) :=
  funOf I (queries i M) (mixLine i (M.to Prod.fst) (next (candidates i M)) (call (next I) (next (queries i M)) (next f) Prod.snd) (next g))

omit [Book] [WithTrees] in
theorem extendMove (i : Nat) (M : Room X) (I f g : Obj X) (m : Y → X) :
    extended i M I f g ∘ m = extended i (M.to m) (I ∘ m) (f ∘ m) (g ∘ m) := rfl

theorem extendedAt [Deep i] (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (v : TermAt E g (queries i M)) :
    TermAt E (extended i M I f g) (line I (queries i M)) := by
  let c := queryType s.source
  let k := use (b.wk b.drop) (c.wk b.drop) (h.pull b.drop) b.var
  exact funLam b c (mixAt (s.pull b.drop) ((read s).namesTy.wk b.drop) k (v.pull b.drop))

theorem extendedBeta [Deep i] (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (v : TermAt E g (queries i M))
    (x₀ : TermAt E x I) :
    EqAt E (call I (queries i M) (extended i M I f g) x) (mixLine i M (candidates i M) (call I (queries i M) f x) g) (queries i M) := by
  let c := queryType s.source
  let k := use (b.wk b.drop) (c.wk b.drop) (h.pull b.drop) b.var
  let t := mixAt (s.pull b.drop) ((read s).namesTy.wk b.drop) k (v.pull b.drop)
  exact Script.beta b (c.wk b.drop) t x₀

theorem extendedReads [Deep i] (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (v : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : TermAt E y (candidates i M)) :
    Represents E i (family i M.pt) N (forwards N π (words i M))
      (call (candidates i M) (localNames i M) (call I (queries i M) (extended i M I f g) x) y)
      (optionRow i N (meaning i M N π (call (candidates i M) (localNames i M) (call I (queries i M) f x) y)) (meaning i M N π (call (candidates i M) (localNames i M) g y))) := by
  let a := (read s).namesTy
  let c := (localWords s.source).namesTy
  let e := extendedBeta s b h v x₀
  exact (mixedAt s a (use b (queryType s.source) h x₀) v y₀).recode (along s)
    (use a c (use b (queryType s.source) (extendedAt s b h v) x₀) y₀)
    (applyEq a (c.wk a.drop) e y₀ y₀.same)

end

section
/-! At any given position, refusing the extended task is equivalent to refusing both
the old question and the original bounded matrix. -/
theorem extendedRefusal [Deep i] (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (v : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : TermAt E y (candidates i M)) (w₀ : Here E N w) :
    Has E (Place.no N (meaning i M N π (call (candidates i M) (localNames i M) (call I (queries i M) (extended i M I f g) x) y))) w ↔
      Has E (Place.no N (meaning i M N π (call (candidates i M) (localNames i M) (call I (queries i M) f x) y))) w ∧
      Has E (Place.no N (meaning i M N π (call (candidates i M) (localNames i M) g y))) w := by
  let d := (read s).namesTy
  let z := (localWords s.source).namesTy
  let a := extendedReads s b h v x₀ y₀
  refine Iff.trans (s.target.exchange (fixed (along s) a.code).typed a.row.typed w₀
    fun j z => a.reads j z) ?_
  exact notOptions s.target (original s (use d z (use b (queryType s.source) h x₀) y₀)).row
    (original s (use d z v y₀)).row w₀

end

end

end Mahlo.VTree.Guard

namespace Mahlo.Place.Parcel
open Annotated.Write hiding U
open Annotated.Layered.Script ObjectTrees
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i : Nat}
variable {A : Obj X} {B u : Obj Y} {v : Obj Z} {m : Y → X} {n : Z → Y}
variable {d : X × Word → Y} {e : Y × Word → Z}

section
/-! Concatenate two contexts that admit packaging. The second may depend on all fields
of the first. -/
theorem Block.glueNext [Layered.Fits i] (p : Block E i L m A u d) (q : Block L i K n B v e) :
    Code E i K (m ∘ n) := by
  let b := q.head.wk p.inspect
  let a := along (p.back.comp q.back) p.head (p.join.pull q.back)
  let z := q.join.conv ((p.run.atType q.head).pull q.back)
  let s := pairing p.head b
  let t := along (p.inspect.comp b.drop) q.head b.var
  refine ⟨_,_,(e ∘ fun r : (X × Word) × Word => (d r.1,r.2)) ∘ unpacked i A (B ∘ d),
    s.total,p.back.comp q.back,pairingHere p.head a b z,
    q.inspect.comp (t.comp s.unpacking),?_,?_⟩
  · intro r
    let w := unpacked i A (B ∘ d) r
    exact (congrArg m (q.tail (d w.1,w.2))).trans (p.tail w.1)
  · intro U J l o w r c y f
    let h := compared p.head (a.comp r) b (z.pull r) c y f
    let l₀ := b.drop.comp h.snd
    have k := p.beta (q.back.comp r) c (p.head.var.pull l₀)
      (h.onValue (p.head.wk (p.head.drop.comp b.drop)) (p.head.var.pull b.drop))
    exact q.beta r k (b.var.pull h.snd)
      ((h.onValue (b.wk b.drop) b.var).conv
        ((p.run.atType q.head).pull (q.back.comp r)).rev)

theorem Code.comp [Layered.Fits i] (p : Code E i L m) (q : Code L i K n) : Code E i K (m ∘ n) := by
  obtain ⟨_,_,_,h⟩ := p
  obtain ⟨_,_,_,j⟩ := q
  exact h.glueNext j

end

section
/-! Quantify over a packaged dependent context. Judgemental computation of the package
recovers every substitution in the unpacked context. -/
def everywhere (L : Base Y) (m : Y → X) (P : Question Y) : Question X :=
  fun K n => ∀ {U : Type} {J : Base U} {o : U → _} {r : U → Y},
    Arrow J K o → Arrow J L r → m ∘ r = n ∘ o → P J r

variable {P : Question Y} {Q : Question X}

theorem Block.ask {A₀ : Obj Y} (p : Block E i L m A u d)
    (h : States L i A₀ P) : Say E i (everywhere L m P) := by
  have g : Say p.head.bind i (P.alongMap d) := ⟨_,h.pull p.inspect⟩
  refine (Say.each p.head g (.refl)).congr ?_
  intro Z K n r
  constructor
  · intro k U J o l b t e
    have a : TermAt J (u ∘ l) (A ∘ n ∘ o) := by
      rw [← e]
      exact p.join.pull t
    have c := k b a
    change P J (fun q => d ((n ∘ o) q,(u ∘ l) q)) at c
    rw [← e] at c
    let j := p.taken t (p.join.pull t) (p.join.pull t).same
    obtain ⟨_,z⟩ := (h.read j.snd).mpr c
    exact (h.read t).mp ⟨_,z.conv (j.atType h.form).rev⟩
  · intro k U J o x b f
    exact k b (p.take (r.comp b) f) (funext fun q => p.tail (n (o q),x q))

theorem Code.ask (c : Code E i L m) (h : Say L i P) : Say E i (everywhere L m P) := by
  obtain ⟨_,_,_,p⟩ := c
  obtain ⟨_,t⟩ := h
  exact p.ask t

end

end Mahlo.Place.Parcel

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

section
/-! The outer field retains the projection, anchor, small condition and an old
question evaluated at each candidate. Stopping uses a list in the original syntax. -/
structure World (X : Type) where
  field : Field X
  path : Obj X
  anchor : Obj X
  test : Place.Row X
  prior : Obj X

variable {p q r : World X}
def World.to (p : World X) (m : Y → X) : World Y :=
  ⟨p.field.to m,p.path ∘ m,p.anchor ∘ m,p.test ∘ m,p.prior ∘ m⟩

def World.route (p : World X) (a : Field X) (π : Place.Row X) := Place.raw (via a p.field p.path) π

structure Valid (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (p : World X) : Prop where
  origin : View E i i M a.room π
  localSite : Ground E i p.field
  connect : Link E i a p.field p.path
  root : Here E a.room p.anchor
  small : Place.Fits E p.field.room i p.test
  rising : Travels E p.field.room p.test
  above : Reflects E p.field.room p.test
    (Place.raw (via a p.field p.path) (Place.right a.room.rel p.anchor))
  prompt : TermAt E p.prior (queries i M)

omit [WithTrees] in
theorem Valid.pull (s : Valid E i M a π p) (t : Arrow L E m) :
    Valid L i (M.to m) (a.to m) (π ∘ m) (p.to m) :=
  ⟨s.origin.pull t,s.localSite.pull t,s.connect.pull t,s.root.pull t,s.small.pull t,
    s.rising.pull t,fun j => s.above (t.comp j),s.prompt.pull t⟩

omit [WithTrees] in
theorem Valid.view (s : Valid E i M a π p) :
    View E i i M p.field.room (p.route a π) := s.origin.compose s.connect.obeys.view

def Stop (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X) (p : World X) :=
  due i p.field (candidates i M)
    (submit i M (p.route a π) p.test (candidates i M) p.prior) E id

theorem Valid.terminal [Deep i] (s : Valid E i M a π p) :
    Say E (i+1) (fun L m => Stop L i (M.to m) (a.to m) (π ∘ m) (p.to m)) := by
  refine (askAt s.view (read s.view).namesTy s.localSite.toInOrder s.prompt s.small).congr ?_
  intro Y L m h
  exact Iff.rfl

end

section
variable {p q t : World X}

section
/-! Advance preserves the force of the old condition under projection back. The old
question may be extended, subject only to pointwise implication in each later field. -/
def Admits (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (f g : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {σ : Place.Row Y} {x w : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (a.to m) b σ →
    TermAt L x (candidates i M ∘ m) → Here L b.room w →
    Has L (meaning i (M.to m) b.room (Place.raw σ (π ∘ m)) (call (candidates i M ∘ m) (localNames i M ∘ m) (f ∘ m) x)) w →
    Has L (meaning i (M.to m) b.room (Place.raw σ (π ∘ m)) (call (candidates i M ∘ m) (localNames i M ∘ m) (g ∘ m) x)) w

omit [WithTrees] in
theorem Admits.pull (h : Admits E i M a π f g) (z : Arrow L E m) :
    Admits L i (M.to m) (a.to m) (π ∘ m) (f ∘ m) (g ∘ m) :=
  fun y => h (z.comp y)

structure Step (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (p q : World X) (σ : Place.Row X) : Prop where
  ride : Ride E i a p.field q.field p.path q.path σ
  advance : Way E a.room p.anchor q.anchor
  keeps : Reflects E q.field.room q.test (Place.raw σ p.test)
  admits : Admits E i M a π p.prior q.prior

omit [WithTrees] in
theorem Step.pull (h : Step E i M a π p q σ) (z : Arrow L E m) :
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) (q.to m) (σ ∘ m) :=
  ⟨h.ride.pull z,h.advance.pull z,fun j => h.keeps (z.comp j),Admits.pull h.admits z⟩

omit [WithTrees] in
theorem Valid.self (h : Valid E i M a π p) : Step E i M a π p p unitRow :=
  ⟨.unit h.connect,h.origin.target.stay (.refl _) h.root,fun _ _ t => t,fun _ _ _ _ _ z => z⟩

omit [WithTrees] in
theorem Step.compose (h : Step E i M a π p q σ) (z : Step E i M a π q t τ)
    (b : Valid E i M a π p) (c : Valid E i M a π q) (d : Valid E i M a π t) :
    Step E i M a π p t (Place.raw τ σ) :=
  ⟨h.ride.compose z.ride,b.origin.target.chain (.refl _) b.root c.root d.root h.advance z.advance,
   fun r x y => h.keeps r (z.ride.projection.view.maps r x) (z.keeps r x y),
   fun r w j x l y => z.admits r w j x l (h.admits r w j x l y)⟩

end

section
/-! The two projections back need only give mutually reachable points in the common
starting field. Preservation of the premise remains available after all further
projections. -/
structure Paths (E : Base X) (i : Nat) (a : Field X) (p q : World X)
    (d : Field X) (σ τ : Place.Row X) : Prop where
  old : Projection E i p.field d σ
  now : Projection E i q.field d τ
  sync : Parallel E a.room d.room (Place.raw σ (via a p.field p.path)) (Place.raw τ (via a q.field q.path))
  keep : Reflects E d.room (Place.raw τ q.test) (Place.raw σ p.test)

variable {δ : Place.Row X}

omit [Recipes] [WithTrees] in
theorem Paths.pull (s : Paths E i a p q d σ τ) (r : Arrow L E m) :
    Paths L i (a.to m) (p.to m) (q.to m) (d.to m) (σ ∘ m) (τ ∘ m) :=
  ⟨s.old.pull r,s.now.pull r,s.sync.pull r,fun k => s.keep (r.comp k)⟩

omit [Recipes] [WithTrees] in
theorem Paths.after (s : Paths E i a p q d σ τ) (z : Projection E i d e δ) :
    Paths E i a p q e (Place.raw δ σ) (Place.raw δ τ) :=
  ⟨s.old.compose z,s.now.compose z,
   ⟨fun k y => s.sync.forward k (z.view.maps k y),fun k y => s.sync.backward k (z.view.maps k y)⟩,
   fun k y => s.keep k (z.view.maps k y)⟩

omit [WithTrees] in
theorem Step.at (s : Step E i M a π p q σ) (z : Projection E i q.field d τ) :
    Paths E i a p q d (Place.raw τ σ) τ :=
  ⟨s.ride.projection.compose z,z,
   ⟨fun k y => s.ride.sync.forward k (z.view.maps k y),
    fun k y => s.ride.sync.backward k (z.view.maps k y)⟩,
   fun k y => s.keeps k (z.view.maps k y)⟩

omit [WithTrees] in
theorem Paths.coded (s : Paths E i a p q d σ τ) (v : Valid E i M a π p)
    (t₀ : Valid E i M a π q) :
    Paths E i a p q d (via p.field d (graph p.field.room d.room σ)) τ := by
  let k := s.old
  let h := k.asLink.obeys
  let z := eqPass k.src.site h.view.maps k.view.maps
    (expandGraph k.src.site k.dst.site k.view.maps)
  let b := v.connect.obeys.view
  refine ⟨h,s.now,(z.aim b h.view.maps k.view.maps).follow s.sync v.origin.target
    (b.compose h.view).maps (b.compose k.view).maps (t₀.connect.obeys.view.compose s.now.view).maps,?_⟩
  intro Y L m y r y₀ e
  exact v.rising r (k.view.maps r y₀) (h.view.maps r y₀) (z.backward r y₀) (s.keep r y₀ e)

end

end

end Outer
end Mahlo.VTree.Guard

end Annotated.Layered
