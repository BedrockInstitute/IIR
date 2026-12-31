module

public import IIR.Ordinary.Persistence

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}

section
open Canopy (Recipes WithTrees)
open Annotated.Layered.Tableau
variable [Recipes] {V A W T R B S F : Obj X} {M N : Room X} {π : Place.Row X}
  {j : Cases X} {o : Press.Ops X} {c : Table X}
variable {U₀ : Obj X} {δ : Press.Settings X}

section
variable (e : Company E i M N π W U₀ V A J B δ c)
include e

theorem Company.pull (r : Arrow L E m) :
    Company L i (M.to m) (N.to m) (π ∘ m)
      (W ∘ m) (U₀ ∘ m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) (δ.to m) (c.to m) := by
  refine ⟨e.library.pull r,e.view.pull r,?_,?_⟩
  · rw [← courtMove]
    exact e.built.pull r
  · intro Z K n x t x₀
    rw [← courtMove,← Press.seriesMove]
    have g : Agrees K i _ _ _ _ := e.sound (x:=x) (r.comp t) x₀
    have z := Press.seriesMove i M (c.room i (court i M N π W V A J B))
      (Place.raw ((court i M N π W V A J B).anchor i) π) J B m
    have η (u : Grid X) : u ∘ m ∘ n = (u ∘ m) ∘ n := rfl
    simp only [η, z] at g
    exact @g

theorem Company.letters (x₀ : TermAt E x J) :
    let a := court i M N π W V A J B
    Agrees E i a c (Press.den i M N π J B x)
      (Press.den i M (c.room i a) (Place.raw (a.anchor i) π) J B x) :=
  e.sound (.refl E) x₀

theorem Company.composite [Deep i] :
    let a := court i M N π W V A J B
    View E i i M (c.room i a) (Place.raw (a.anchor i) π) :=
  e.view.compose e.built.view

end

section
variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]

section
theorem link (l : Press.Library E i M U₀ V A J B δ) (v₀ : View E i i M N π)
    (y : Width.Inventory E i V A M N π j J B S F)
    (z : Orchard.ReservedAt E i M π J B ⟨N,j⟩)
    (b : Built E i (court i M N π W V A J B) c)
    {k : Cases X}
    (g : Ground E i ⟨c.room i (court i M N π W V A J B),k⟩)
    (e : Projection E i ⟨N,j⟩ ⟨c.room i (court i M N π W V A J B),k⟩
      ((court i M N π W V A J B).anchor i)) :
    Company E i M N π W U₀ V A J B δ c := by
  refine ⟨l,v₀,b,?_⟩
  intro Y L m x r x₀
  rw [courtMove, Press.seriesMove, Press.seriesMove]
  let h := l.pull r
  let d := v₀.pull r
  let w := b.pull r
  have f := z r (g.pull r) (e.view.pull r) (Carry.pull e.passage r) x₀
  change Kept L _ _ (((court i M N π W V A J B).to m).anchor i) _ _ _ _ at f
  rw [courtMove] at w f
  let o := (h.active d).logic
  have a : Agrees L i _ _ _ _ := atom w (registered (y.pull r) _ _ _ x₀) f
    (testable h.program d _ (o.flipAt (h.image x₀)) (o.deny (h.image x₀) (h.holds d x₀)))
  rw [← courtMove] at a
  exact @a

end

section
theorem arrange (l : Press.Library E i M U₀ V A J B δ) (v₀ : View E i i M N π)
    (y : Width.Inventory E i V A M N π j J B S F)
    (z : Orchard.ReservedAt E i M π J B ⟨N,j⟩)
    (e : InOrder E i ⟨N,j⟩) (w₀ : Form E W i) :
    let d := court i M N π W V A J B
    ∃ c k r, Company E i M N π W U₀ V A J B δ c ∧ Ground E i ⟨c.room i d,k⟩ ∧
      Enlarges E i ⟨N,j⟩ ⟨c.room i d,k⟩ (d.anchor i) r := by
  let d := court i M N π W V A J B
  let s := siteData y w₀ (l.active v₀).logic
  obtain ⟨c,b⟩ := s.build
  obtain ⟨k,g,r⟩ := b.extension e (prices y _ _ _) (initial l.program v₀ s)
  exact ⟨c,k,_,link l v₀ y z b g r.down,g,r⟩

end

end

section
variable {G H : Grid X}

def equivalent (i : Nat) (d : Data X) (c : Table X) (G H : Grid X) : Guard.Property X :=
  fun L m x => Agrees L i (d.to m) (c.to m)
    (Place.right (G ∘ m) x) (Place.right (H ∘ m) x)

omit [Recipes] in
theorem represent [Deep i] (h : Built E i d c) (a : Batch E d.room i i T G)
    (b : Batch E (c.room i d) i i T H) (k : Form E T i) :
    Say k.bind i (Guard.asks (equivalent i d c G H)) :=
  sayAgrees (h.pull k.drop) (a.item k.drop k.var).typed (b.item k.drop k.var).typed

omit [Recipes] in
theorem allChildren [Deep i] (h : Built E i d c) (a : Batch E d.room i i T G)
    (b : Batch E (c.room i d) i i T H) (l : Form E J i)
    (w : Width.Shows E i d.V d.A J) (f₀ : TermAt E f (line J T))
    (ih : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
      TermAt L u (J ∘ m) →
      equivalent i d c G H L m (Script.call (J ∘ m) (T ∘ m) (f ∘ m) u)) :
    Agrees E i d c (gather J (hi G J T f)) (gather J (hi H J T f)) :=
  Agrees.every h (Press.over a l f₀) (Press.over b l f₀) w ih

end

section
open Press (small tracks lit issue)

abbrev companyTrack (i : Nat) (M N : Room X) (π : Place.Row X) (W V A J B : Obj X) (c : Table X) :=
  let d := court i M N π W V A J B
  tracks i M (c.room i d) (Place.raw (d.anchor i) π) V A J B
abbrev relay (i : Nat) (M N : Room X) (π : Place.Row X) (W V A J B : Obj X) (c : Table X) : Guard.Property X :=
  equivalent i (court i M N π W V A J B) c (tracks i M N π V A J B) (companyTrack i M N π W V A J B c)
variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]
variable (e : Company E i M N π W U₀ V A J B δ c)
include e
theorem Company.step (v₀ : TermAt E v V) (a₀ : TermAt E a J)
    (f₀ : TermAt E f (line (see i V A v) (Press.small i V A J)))
    (ih : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
      TermAt L u (see i V A v ∘ m) →
      relay i M N π W V A J B c L m
        (Script.call (see i V A v ∘ m) (Press.small i V A J ∘ m) (f ∘ m) u)) :
    relay i M N π W V A J B c E id (issue i V A J v a f) := by
  let l := e.library
  let p := l.active e.view
  let q := l.active e.composite
  let u := p.logic
  let h := e.built
  let r := u.complete v₀ f₀
  let s := q.logic.complete v₀ f₀
  have b : Agrees E i _ _ _ _ := allChildren h p.list q.list (p.widths.field v₀)
    (Width.Shows.atIndex p.widths v₀) f₀ ih
  let y := u.combine (l.image a₀) (u.everyAt v₀ f₀) (l.holds e.view a₀) r
  have j : Agrees E i _ _ _ _ := Agrees.and h (p.orig a₀) (q.orig a₀) r.row s.row (e.letters a₀) b
  let z := q.view.target.meetAt (q.orig a₀) s.row
  let m := Press.clause p.widths p.alphabet p.view p.old v₀ a₀ f₀
  let n := Press.clause q.widths q.alphabet q.view q.old v₀ a₀ f₀
  have g : Agrees E i _ _ _ _ := Agrees.not h y.row z j
    (testable l.program e.view W (u.pairAt (l.image a₀) (u.everyAt v₀ f₀)) y)
  have result : Agrees E i _ _ _ _ := Agrees.congr g (fun f a => m.reads f a) (fun f a => n.reads f a)
  exact @result

end

section
omit [Book] in
theorem trackMove (i : Nat) (M N : Room X) (π : Place.Row X) (V A J B : Obj X) (m : Y → X) :
    Press.tracks i M N π V A J B ∘ m =
      Press.tracks i (M.to m) (N.to m) (π ∘ m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) := by
  unfold Press.tracks
  rw [Press.seriesMove,Press.expandMove]
  rfl

omit [Book] in
theorem companyMove (i : Nat) (M N : Room X) (π : Place.Row X) (W V A J B : Obj X)
    (c : Table X) (m : Y → X) :
    companyTrack i M N π W V A J B c ∘ m =
      companyTrack i (M.to m) (N.to m) (π ∘ m) (W ∘ m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) (c.to m) := by
  unfold companyTrack
  rw [trackMove,← courtMove]
  rfl

theorem relayMove (i : Nat) (M N : Room X) (π : Place.Row X) (W V A J B : Obj X)
    (c : Table X) (m : Y → X) (K : Base Z) (n : Z → Y) (x : Obj Z) :
    relay i M N π W V A J B c K (m ∘ n) x =
      relay i (M.to m) (N.to m) (π ∘ m) (W ∘ m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) (c.to m) K n x := by
  unfold relay equivalent
  rw [← courtMove,← trackMove,← companyMove]
  rfl

end

section
variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]
variable (e : Company E i M N π W U₀ V A J B δ c)
include e

theorem Company.agrees (x₀ : TermAt E x (Press.small i V A J)) :
    let d := court i M N π W V A J B
    Agrees E i d c (Press.lit i M N π V A J B x)
      (Press.lit i M (c.room i d) (Place.raw (d.anchor i) π) V A J B x) := by
  let l := e.library
  let p := l.active e.view
  let q := l.active e.composite
  suffices r : relay i M N π W V A J B c E id x from @r
  refine Press.infer (P:=relay i M N π W V A J B c) p.widths p.alphabet
    (represent e.built p.list q.list _) x₀ ?_
  intro Y L m v a f t v₀ a₀ f₀ ih
  rw [show m = m ∘ id from rfl, relayMove]
  refine (e.pull t).step v₀ a₀ f₀ ?_
  intro Z K n u r u₀
  rw [← relayMove]
  exact ih r u₀

end

end

section
variable {c : Table X} [Deep i] (s : SiteData E i d) (k : Valid E d p)
include s k

theorem Grant.rejectSelf (x₀ : TermAt E x d.W) :
    Grant E i d p (Place.no d.room (d.truth (d.query p.ask x))) := by
  obtain ⟨l,l₀,z,z₀,e⟩ := ObjectTrees.Free.Menu.singleton s.widths s.options s.one x₀
  refine ⟨l,l₀,coverBy s k l₀ ?_⟩
  intro Y L m v r v₀ _ _ u
  let h := s.pull r
  let j := h.askAt (k.pull r) (x₀.pull r)
  let g := arrowAlong s.options.same s.rows.size.same k.ask.same e
  let t := blockedItem h (k.pull r) (l₀.pull r) v₀ u (z₀.pull r)
  refine h.site.dismiss j.typed v₀ ?_
  intro Z K n y b y₀ w a
  exact (h.site.pull b).refute ((s.rows.part g.first).typed.pull (r.comp b)) (v₀.pull b)
    (t.pull b) y₀ w (a.byEq ((s.pull (r.comp b)).truthEq y₀ (g.rev.pull (r.comp b))))

end

section
def Point.change (p : Point X) (f : Obj X) : Point X := ⟨p.base,p.test,f⟩

theorem Valid.change (k : Valid E d p) (v : TermAt E f d.args) : Valid E d (p.change f) :=
  ⟨k.here,k.test,v⟩

def Data.refusal (d : Data X) (f x : Obj X) :=
  Place.no d.room (d.truth (d.query f x))

structure Insertion (E : Base X) (d : Data X) (p : Point X) (f g : Obj X) : Prop where
  given : TermAt E f d.args
  result : TermAt E g d.args
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x v : Obj Y}, Arrow L E m →
    Here L (d.room.to m) v → TermAt L x (d.W ∘ m) →
    (Has L ((d.to m).refusal (g ∘ m) x) v ↔
      Has L ((d.to m).refusal (p.ask ∘ m) x) v ∧ Has L ((d.to m).refusal (f ∘ m) x) v)

theorem Insertion.pull (j : Insertion E d p f g) (r : Arrow L E m) :
    Insertion L (d.to m) (p.to m) (f ∘ m) (g ∘ m) :=
  ⟨j.given.pull r,j.result.pull r,fun w => j.read (r.comp w)⟩

end

section
variable {c : Table X} [Deep i] (s : SiteData E i d) (k : Valid E d p)
variable (b : Insertion E d p f g)
include s k b

omit [Deep i] in
theorem Insertion.advance : Advance E d p (p.change g) := by
  refine ⟨s.site.stay (.refl _) k.here,fun _ _ _ t => t,?_⟩
  intro Y L m x r x₀ Z K n y t y₀ w a
  let j := r.comp t
  let h := s.pull j
  let z := k.pull j
  let u := x₀.pull t
  let l := h.askAt (z.change (b.result.pull j)) u
  refine l.extract y₀ (h.site.dismiss (h.site.fitsNo l.typed) y₀ ?_)
  intro U B e v c v₀ δ u₀
  let no₀ := ((b.pull j).read c v₀ (u.pull c)).mp u₀ |>.1
  let z₀ := h.askAt z u
  exact (h.site.pull c).against (z₀.typed.pull c) v₀ no₀ (z₀.move c (y₀.pull c) v₀ δ (a.pull c))

theorem Insertion.denies (x₀ : TermAt E x d.W) :
    Grant E i d (p.change g) (d.refusal f x) := by
  let z := k.change b.result
  obtain ⟨l,l₀,h⟩ := Grant.rejectSelf s z x₀
  refine ⟨l,l₀,?_⟩
  intro Y L m y r v e u
  exact ((b.read r v (x₀.pull r)).mp (h r v e u)).2

end

end Annotated.Layered.Mahlo.VTree.Inner
