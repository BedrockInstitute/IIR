module

public import IIR.LeastHeight.Cut

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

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
theorem sameReal : Test.Real E i (U₀.Formulas i) (U₀.same i H) := by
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

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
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
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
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

end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem projectOne (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (s : U₀.tag i t false E) (v : U₀.done i E H (U₀.add i p true t))
    (x₀ : TermAt E x (U₀.interval i t)) : U₀.forces i E H (U₀.kid i t x) p := by
  let b := h.lang.board
  let z := h.lang.child t₀ x₀
  let y := b.extend p₀ false z
  let a := b.extend y false t₀
  let d := (b.follows y false t₀).right (.refl _) z (b.includes p₀ false z)
  let e := b.extend a true z
  let u := (b.follows a true z).right (.refl _) z d
  refine h.cut y t₀ (h.monotone (b.extend p₀ true t₀) (b.extend y true t₀)
    (b.keep p₀ y (b.follows p₀ false z) true t₀) v) ?_
  exact h.negative a t₀ (b.includes y false t₀) s x₀
    (h.clash e z (b.includes a true z) u)

theorem gatherAll (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (s : (U₀.requireAll i H p).here E t) :
    U₀.done i E H (U₀.add i p true t) :=
  let b := h.lang.board
  let y := b.extend p₀ true t₀
  let v := h.preserved t₀
  h.fromAbove y t₀ (b.includes p₀ true t₀) (v.step (.refl _) p₀ y (b.follows p₀ true t₀) s)
end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem nodeLaw (p₀ : U₀.live i E p) (a₀ : TermAt E a U₀.A)
    (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i))) :
    U₀.done i E H (U₀.add i p true (U₀.composite i a I f)) ↔
    U₀.followsAll i E H p I f := by
  let t₀ := h.lang.comp a₀ v₀ f₀
  let c := h.lang.compFlag a₀ v₀ f₀
  let n := Coin.ofEq (bit E) c.first c
  constructor
  · intro s Y L m x g x₀
    let d := h.pull g
    let u := d.lang.compWidth (a₀.pull g) (v₀.pull g) (f₀.pull g)
    let e := d.lang.compChild (a₀.pull g) (v₀.pull g) (f₀.pull g) x₀
    have z := h.further (h.lang.board.extend p₀ true t₀) s g
    exact d.replaceResult (p₀.pull g) e
      (d.projectOne (p₀.pull g) (t₀.pull g) (Coin.pull n g) z (x₀.conv u.rev))
  · intro s
    refine h.gatherAll p₀ t₀ ⟨n,?_⟩
    intro Y L m x g x₀
    let d := h.pull g
    let u := d.lang.compWidth (a₀.pull g) (v₀.pull g) (f₀.pull g)
    let e := d.lang.compChild (a₀.pull g) (v₀.pull g) (f₀.pull g) (x₀.conv u)
    exact d.replaceResult (p₀.pull g) e.rev (s g (x₀.conv u))

end Certified

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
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
end Shows

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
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

theorem signs (p₀ : U₀.live i E p) (t₀ : U₀.active i E t) (k : Bool) :
    U₀.done i E H (U₀.add i (U₀.table i (U₀.pack i p)) k t) ↔ U₀.done i E H (U₀.add i p k t) :=
  s.proof.lang.board.agree (s.proof.grows.increment s.proof.lang k t₀).real p₀
end Shows

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
theorem site : Site E i (R.place i U₀) := by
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

theorem view : View E i i U₀.pt (R.place i U₀) (U₀.project i) := by
  let a := s.proof.lang.site
  refine ⟨a,s.site,fun f u₀ => ((s.pull f).allowed u₀).base,
    fun f u₀ v₀ e => (((s.pull f).links u₀ v₀).mp e).point,?_⟩
  intro Y L m u f u₀ z
  let d := s.pull f
  refine (d.halts u₀).mpr (d.proof.leaf (d.allowed u₀) ?_)
  intro Z J n x g x₀ y _
  exact a.pass (f.comp g) ((d.allowed u₀).base.pull g) x₀ y (Able.pull z g)
end Shows

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
omit [WithTrees] in
theorem fits (t₀ : U₀.active i E t) :
    Mahlo.Place.Fits E (R.place i U₀) i (right R.deck t) := by
  intro Y L m v f v₀
  exact (s.reads f (t₀.pull f) v₀).form

theorem atTable (t₀ : U₀.active i E t) (p₀ : U₀.live i E p) :
    Has E (right R.deck t) (U₀.pack i p) ↔ U₀.forces i E H t p :=
  (s.truth t₀ (s.point p₀)).trans (s.signs p₀ t₀ false)

theorem goes (t₀ : U₀.active i E t) :
    Mahlo.Place.Travels E (R.place i U₀) (right R.deck t) := by
  intro Y L m u v f u₀ v₀ e a
  let d := s.pull f
  let x := t₀.pull f
  have w := (d.truth x u₀).mp a
  exact (d.truth x v₀).mpr
    ((d.proof.grows.increment d.proof.lang false x).step (.refl L) (d.allowed u₀)
      (d.allowed v₀) ((d.links u₀ v₀).mp e) w)
end Shows

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
theorem denial (t₀ : U₀.active i E t) (w₀ : U₀.valid i E w) :
    Has E (Mahlo.Place.no (R.place i U₀) (right R.deck t)) w ↔
    U₀.done i E H (U₀.add i (U₀.table i w) true t) := by
  let b := s.proof.lang.board
  let p₀ := s.allowed w₀
  constructor
  · intro a
    let e := b.extend p₀ true t₀
    let v := s.arrive w₀ e (b.follows p₀ true t₀)
    let q := b.extend e false t₀
    let u := (b.follows e false t₀).left (.refl _) t₀ (b.includes p₀ true t₀)
    let g := s.proof.clash q t₀ u (b.includes e false t₀)
    exact (s.halted e).mp (s.site.refute (s.fits t₀) w₀ a (s.point e) v ((s.atTable t₀ e).mpr g))
  · intro a
    refine s.site.dismiss (s.fits t₀) w₀ ?_
    intro Y L m v f v₀ e z
    let d := s.pull f
    let x := t₀.pull f
    let y := d.allowed v₀
    let k := s.proof.grows.increment s.proof.lang true t₀
    have g := k.step f (p₀.pull f) y ((d.links (w₀.pull f) v₀).mp e)
      (Claim.Real.further k.real p₀ a f)
    exact (d.halts v₀).mpr (d.proof.cut y x g ((d.truth x v₀).mp z))

theorem denialAt (t₀ : U₀.active i E t) (p₀ : U₀.live i E p) :
    Has E (Mahlo.Place.no (R.place i U₀) (right R.deck t)) (U₀.pack i p) ↔
      U₀.done i E H (U₀.add i p true t) :=
  (s.denial t₀ (s.point p₀)).trans (s.signs p₀ t₀ true)
end Shows

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
theorem fixed (t₀ : U₀.active i E t) :
    Fixed E (R.place i U₀) i (right R.deck t) := by
  refine ⟨s.fits t₀,s.goes t₀,?_⟩
  intro Y L m w f w₀ h
  let d := s.pull f
  let b := d.proof.lang.board
  let p₀ := d.allowed w₀
  let x := t₀.pull f
  let e := b.extend p₀ false x
  let v := d.arrive w₀ e (b.follows p₀ false x)
  have a := (d.denialAt x e).mpr (d.proof.reflexive x (.refl _) p₀)
  exact (d.truth x w₀).mpr ((d.halted e).mp
    (d.site.refute (d.site.fitsNo (d.fits x)) w₀ h (d.point e) v a))

theorem batch : Batch E (R.place i U₀) i i (U₀.Formulas i) R.deck :=
  ⟨s.proof.lang.formulas,fun f t₀ => (s.pull f).fixed t₀⟩

end Shows

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}
variable (c : Defined E i U₀ d)
include c
theorem noNot (x₀ : U₀.active i E x) (w₀ : U₀.valid i E w) :
    Has E (Mahlo.Place.no (R.place i U₀) (right R.deck (d.negative i U₀ x))) w ↔
    Has E (right R.deck x) w := by
  let a := s.allowed w₀
  let k := s.proof
  exact (s.denial (c.negative x₀) w₀).trans ((k.nodeLaw a c.letter c.size (c.pair x₀ x₀)).trans
    ((k.paired c a x₀ x₀).trans (and_self_iff.trans (s.truth x₀ w₀).symm)))

theorem negation (x₀ : U₀.active i E x) (w₀ : U₀.valid i E w) :
    Has E (right R.deck (d.negative i U₀ x)) w ↔
      Has E (Mahlo.Place.no (R.place i U₀) (right R.deck x)) w := by
  let u := s.fits x₀
  let y := c.negative x₀
  constructor
  · intro v
    refine s.site.dismiss u w₀ ?_
    intro Y L m t f t₀ e z
    let g := s.pull f
    exact g.site.against (g.fits (y.pull f)) t₀
      ((g.noNot (c.pull f) (x₀.pull f) t₀).mpr z)
      (s.goes y f (w₀.pull f) t₀ e (Able.pull v f))
  · intro v
    refine (s.fixed y).extract w₀ (s.site.dismiss (s.site.fitsNo (s.fits y)) w₀ ?_)
    intro Y L m t f t₀ e z
    let g := s.pull f
    exact g.site.refute (g.fits (x₀.pull f)) (w₀.pull f) (Able.pull v f) t₀ e
      ((g.noNot (c.pull f) (x₀.pull f) t₀).mp z)
end Shows

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}
variable (c : Defined E i U₀ d)
include c
theorem allRead (w₀ : U₀.valid i E w) (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i))) :
    Has E (right R.deck (d.allOf i U₀ I f)) w ↔
      U₀.followsAll i E H (U₀.table i w) I f :=
  let t₀ := c.lang.comp c.letter v₀ f₀
  (s.negation c t₀ w₀).trans ((s.denial t₀ w₀).trans
    (s.proof.nodeLaw (s.allowed w₀) c.letter v₀ f₀))

theorem readMeet (x₀ : U₀.active i E x) (y₀ : U₀.active i E y) (w₀ : U₀.valid i E w) :
    Has E (right R.deck ((d.ops i U₀).meet x y)) w ↔
      Has E (right R.deck x) w ∧ Has E (right R.deck y) w :=
  (s.allRead c w₀ c.size (c.pair x₀ y₀)).trans ((s.proof.paired c (s.allowed w₀) x₀ y₀).trans
    (and_congr (s.truth x₀ w₀).symm (s.truth y₀ w₀).symm))

omit [WithTrees] [WithComputation] [Low i] [Recipes] c s in
theorem alongFamily {j l : Nat} (v : Batch E M j l T D)
    (I₀ : Form E I i) (f₀ : TermAt E f (line I T)) :
    Batch E M i l I (hi D I T f) :=
  ⟨I₀,fun e x₀ => v.item e (use (I₀.wk e) (v.size.wk e) (f₀.pull e) x₀)⟩
end Shows

end Annotated.Layered.Ground.Tableau
