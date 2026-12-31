module

public import IIR.Search.Cut

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}
open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.StableTest.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Deep i]
variable [Recipes] [WithTrees]

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

section
theorem cutNode (t₀ : U₀.active i E t)
    (ih : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (U₀.interval i t ∘ m) → (U₀.cut i H).run L m ((U₀.to m).kid i (t ∘ m) x)) :
    (U₀.cut i H).here E t := by
  have c : Pivot E i U₀ H t true (U₀.increment i (U₀.closes i H) false t) := by
    refine ⟨t₀,h.grows.increment h.lang false t₀,?_,?_,(by intro e; cases e)⟩
    · intro Y L m r f r₀ v w
      let d := h.pull f
      exact d.settle (d.onLeaf (t₀.pull f)) r₀ v w
    · intro _ Y L m r f r₀ v w
      let d := h.pull f
      exact d.settle (d.onPrincipal (t₀.pull f) (fun g y => ih (f.comp g) y)) r₀ v w
  intro Y L m r f r₀ v w
  exact (h.pull f).settle (c.pull f) r₀ v w

end

section
/-- Structural outer induction on the formula. Neither of the two inner
    inductions needs a chosen derivation, even for an open family of sequents. -/
theorem eliminate (t₀ : U₀.active i E t) : (U₀.cut i H).here E t := by
  refine Plant.induction h.lang.content h.lang.payload
    (Test.Real.display h.cutReal h.lang.formulas) t₀ ?_
  intro Y L m x f x₀ ih
  exact (h.pull f).cutNode x₀ (fun g z => ih g z)

theorem cut (r₀ : U₀.live i E r) (t₀ : U₀.active i E t)
    (v : U₀.done i E H (U₀.add i r true t)) (w : U₀.done i E H (U₀.add i r false t)) :
    U₀.done i E H r :=
  h.eliminate t₀ (.refl E) r₀ v w

end

end Certified

section
namespace Alphabet
variable (U₀ : Alphabet X)
def dual (i : Nat) (H : Test X) (t : Obj X) : Claim X :=
  U₀.increment i (U₀.increment i (U₀.closes i H) true t) false t
def same (i : Nat) (H : Test X) : Test X :=
  ⟨fun L m t => ForAll L (U₀.pt.to m) (U₀.Formulas i ∘ m) ((U₀.to m).dual i (H.to m) t)⟩
end Alphabet
namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
theorem sameReal : Test.Real E (i+1) (U₀.Formulas i) (U₀.same i H) := by
  intro Y L m t f t₀
  let a := h.pull f
  exact total a.lang.board (((a.grows.increment a.lang true t₀).increment a.lang false t₀).real)

theorem atomClash (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (a : U₀.mem i E p true t) (b : U₀.mem i E p false t) (s : U₀.tag i t true E) :
    U₀.done i E H p := by
  refine h.leaf p₀ ?_
  intro Y L m w f w₀ y v
  let t₁ := t₀.pull f
  let u := Coin.pull s f
  let x := (h.lang.atoms.part (h.lang.letter t₀)).typed
  exact h.lang.site.pull f |>.against (x.pull f) w₀
    (v.2 (.refl _) t₁ (Occurs.pull b f) u) (v.1 (.refl _) t₁ (Occurs.pull a f) u)
end Certified

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

section
theorem dualNode (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (a : U₀.mem i E p true t) (b : U₀.mem i E p false t)
    (ih : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (U₀.interval i t ∘ m) → (U₀.same i H).run L m ((U₀.to m).kid i (t ∘ m) x)) :
    U₀.done i E H p := by
  refine byFlag (h.lang.flag t₀) (h.atDesk p₀) ?_ ?_
  · intro Y L m f u
    exact (h.pull f).atomClash (p₀.pull f) (t₀.pull f) (Occurs.pull a f) (Occurs.pull b f) u
  · intro Y L m f u
    refine (h.pull f).positive (p₀.pull f) (t₀.pull f) (Occurs.pull a f) u ?_
    intro Z J n x g x₀
    let e := f.comp g
    let d := h.pull e
    let z := p₀.pull e
    let q := t₀.pull e
    let c := d.lang.child q x₀
    let v := d.lang.board
    let w := (v.follows z false c).right (.refl _) q (Occurs.pull b e)
    exact d.negative (v.extend z false c) q w (Coin.pull u g) x₀
      (ih e x₀ (.refl _) z)

end

section
theorem reflexive (t₀ : U₀.active i E t) : (U₀.same i H).here E t := by
  refine Plant.induction h.lang.content h.lang.payload
    (Test.Real.display h.sameReal h.lang.formulas) t₀ ?_
  intro Y L m x f x₀ ih Z J n r g r₀
  let e := f.comp g
  let d := h.pull e
  let b := d.lang.board
  let q := x₀.pull g
  let a := b.extend r₀ false q
  let u := (b.follows a true q).right (.refl _) q (b.includes r₀ false q)
  exact d.dualNode (b.extend a true q) q (b.includes a true q) u
    (fun v w => ih (g.comp v) w)

theorem clash (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (u : U₀.mem i E p true t) (v : U₀.mem i E p false t) : U₀.done i E H p := by
  let b := h.lang.board
  let z := b.extend p₀ false t₀
  let e := b.keepInside p₀ p₀ (b.stay p₀) false t₀ v
  exact h.monotone (b.extend z true t₀) p₀ (b.keepInside z p₀ e true t₀ u)
    (h.reflexive t₀ (.refl E) p₀)

end

end Certified

section
open Annotated.Layered.Mahlo.Place (cell right View)

namespace Alphabet
variable (U₀ : Alphabet X)

abbrev tables (i : Nat) := Desk.Space (i+1) U₀.pt (U₀.Formulas i)
abbrev table (i : Nat) (w : Obj X) := Desk.read (i+1) U₀.pt (U₀.Formulas i) w
abbrev pack (i : Nat) (p : Desk X) := p.code (i+1) U₀.pt (U₀.Formulas i)
abbrev valid (i : Nat) (E : Base X) (w : Obj X) := TermAt E w (U₀.tables i)
def project (i : Nat) : Mahlo.Place.Row X := fun q x => (U₀.table i (K x)).pt q
abbrev forces (i : Nat) (E : Base X) (H : Test X) (t : Obj X) (p : Desk X) :=
  U₀.done i E H (U₀.add i p false t)
end Alphabet

structure Evaluation (X : Type) [Book] where
  rel : Grid X
  endAt : Mahlo.Place.Row X
  deck : Grid X

def Evaluation.to (R : Evaluation X) (m : Y → X) : Evaluation Y :=
  ⟨R.rel ∘ m,R.endAt ∘ m,R.deck ∘ m⟩

def Evaluation.place (R : Evaluation X) (i : Nat) (U₀ : Alphabet X) : Room X :=
  ⟨U₀.tables i,R.rel,R.endAt⟩

structure Shows (E : Base X) (i : Nat) (U₀ : Alphabet X) (H : Test X) (R : Evaluation X) [Deep i] : Prop where
  proof : Certified E i U₀ H
  progress : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y}, Arrow L E m →
    (U₀.to m).valid i L u → (U₀.to m).valid i L v →
    States L (i+1) (cell (R.rel ∘ m) u v) (fun J n =>
      (U₀.to (m ∘ n)).extendsTo i J (((U₀.to m).table i u).to n) (((U₀.to m).table i v).to n))
  closes : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    (U₀.to m).valid i L w →
    States L (i+1) (atW (R.endAt ∘ m) w)
      (((U₀.to m).closes i (H.to m)).onDesk ((U₀.to m).table i w))
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t w : Obj Y}, Arrow L E m →
    (U₀.to m).active i L t → (U₀.to m).valid i L w →
    States L (i+1) (cell (R.deck ∘ m) t w) (fun J n =>
      (U₀.to (m ∘ n)).forces i J (H.to (m ∘ n)) (t ∘ n) (((U₀.to m).table i w).to n))

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

omit [BottomRoom] in
theorem evaluate : ∃ R, Shows E i U₀ H R := by
  let b := h.lang.board
  let z := b.space
  let a := h.lang.formulas
  let p := (b.pull z.drop).read z.var
  let z' := z.wk z.drop
  let k := z.drop.comp z'.drop
  let c := b.pull k
  obtain ⟨P,hP⟩ := c.passage (p.pull z'.drop) (c.read z'.var)
  obtain ⟨Q,hQ⟩ := h.real z.drop p
  let d := z.wk a.drop
  let f := a.drop.comp d.drop
  let g := b.pull f
  obtain ⟨D,hD⟩ := h.real f (g.extend (g.read d.var) false (a.var.pull d.drop))
  let R : Evaluation X := ⟨fun q x y => P ((q,x),y),fun q x => Q (q,x),fun q x y => D ((q,x),y)⟩
  refine ⟨R,h,?_,?_,?_⟩
  · intro Y L m u v e u₀ v₀
    exact hP.pull (insertOver (insertOver e z u₀) z' v₀)
  · intro Y L m w e w₀
    exact hQ.pull (insertOver e z w₀)
  · intro Y L m t w e t₀ w₀
    exact hD.pull (insertOver (insertOver e a t₀) d w₀)

end Certified

section
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}

namespace Shows
variable (s : Shows E i U₀ H R)
include s

section
omit [WithTrees] in
theorem pull (f : Arrow L E m) : Shows L i (U₀.to m) (H.to m) (R.to m) :=
  ⟨s.proof.pull f,fun g => s.progress (f.comp g),
    fun g => s.closes (f.comp g),fun g => s.reads (f.comp g)⟩

theorem allowed (w₀ : U₀.valid i E w) : U₀.live i E (U₀.table i w) :=
  s.proof.lang.board.read w₀

omit [WithTrees] in
theorem links (u₀ : U₀.valid i E u) (v₀ : U₀.valid i E v) :
    Way E (R.place i U₀) u v ↔ U₀.extendsTo i E (U₀.table i u) (U₀.table i v) :=
  (s.progress (.refl _) u₀ v₀).now

omit [WithTrees] in
theorem halts (w₀ : U₀.valid i E w) :
    Halt E (R.place i U₀) w ↔ U₀.done i E H (U₀.table i w) :=
  (s.closes (.refl _) w₀).now

omit [WithTrees] in
theorem truth (t₀ : U₀.active i E t) (w₀ : U₀.valid i E w) :
    Has E (right R.deck t) w ↔ U₀.forces i E H t (U₀.table i w) :=
  (s.reads (.refl _) t₀ w₀).now

end

section
variable [BottomRoom]

theorem site : Site E (i+1) (R.place i U₀) := by
  let b := s.proof.lang.board
  refine ⟨⟨b.space,fun f u₀ v₀ => (s.progress f u₀ v₀).form,
    fun f w₀ => (s.closes f w₀).form⟩,?_,?_,?_⟩
  · intro Y L m u f u₀
    let d := s.pull f
    exact (d.links u₀ u₀).mpr ((b.pull f).stay (d.allowed u₀))
  · intro Y L m u v w f u₀ v₀ w₀ e g
    let d := s.pull f
    exact (d.links u₀ w₀).mpr (((d.links u₀ v₀).mp e).comp ((d.links v₀ w₀).mp g)
      (b.pull f) (d.allowed u₀) (d.allowed v₀) (d.allowed w₀))
  · intro Y L m u v f u₀ v₀ e v'
    let d := s.pull f
    exact (d.halts v₀).mpr (d.proof.monotone (d.allowed u₀) (d.allowed v₀)
      ((d.links u₀ v₀).mp e) ((d.halts u₀).mp v'))

theorem view : View E (i+1) (i+1) U₀.pt (R.place i U₀) (U₀.project i) := by
  let a := s.proof.lang.site
  refine ⟨a,s.site,fun f u₀ => ((s.pull f).allowed u₀).base,
    fun f u₀ v₀ e => (((s.pull f).links u₀ v₀).mp e).point,?_⟩
  intro Y L m u f u₀ z
  let d := s.pull f
  refine (d.halts u₀).mpr (d.proof.leaf (d.allowed u₀) ?_)
  intro Z J n x g x₀ y _
  exact a.pass (f.comp g) ((d.allowed u₀).base.pull g) x₀ y (Able.pull z g)

end

end Shows

section
namespace Alphabet
variable (U₀ : Alphabet X)
def afterTable (i : Nat) (p : Desk X) : Claim X :=
  ⟨fun L m r => (U₀.to m).extendsTo i L (p.to m) r⟩
end Alphabet
namespace Shows
variable (s : Shows E i U₀ H R)
include s
theorem point (p₀ : U₀.live i E p) : U₀.valid i E (U₀.pack i p) :=
  s.proof.lang.board.write p₀

theorem arrive (u₀ : U₀.valid i E u) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E (U₀.table i u) r) : Way E (R.place i U₀) u (U₀.pack i r) := by
  let b := s.proof.lang.board
  have a : U₀.represent i E (U₀.afterTable i (U₀.table i u)) :=
    fun f z => (b.pull f).passage ((s.allowed u₀).pull f) z
  exact (s.links u₀ (s.point r₀)).mpr ((b.agree a r₀).mpr e)

theorem halted (p₀ : U₀.live i E p) :
    Halt E (R.place i U₀) (U₀.pack i p) ↔ U₀.done i E H p :=
  (s.halts (s.point p₀)).trans (s.proof.lang.board.agree s.proof.real p₀)

variable [BottomRoom]
theorem signs (p₀ : U₀.live i E p) (t₀ : U₀.active i E t) (k : Bool) :
    U₀.done i E H (U₀.add i (U₀.table i (U₀.pack i p)) k t) ↔ U₀.done i E H (U₀.add i p k t) :=
  s.proof.lang.board.agree (s.proof.grows.increment s.proof.lang k t₀).real p₀
end Shows

end

end

end Annotated.Layered.Tableau
