module

public import IIR.LeastHeight.Action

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
variable {U₀ : Alphabet X} [Recipes]
theorem parts [Low j] (s : (U₀.action i F).here E p) (h : Say E j P)
    (leaf : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ((U₀.to m).terminal i).here L (p.to m) → P L m)
    (top : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ((U₀.to m).up i (F.to m)).here L (p.to m) → P L m)
    (bot : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ((U₀.to m).down i (F.to m)).here L (p.to m) → P L m)
    (old : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ((U₀.to m).cover i (F.to m)).here L (p.to m) → P L m) :
    P E id := by
  refine Claim.casesOf s h ?_ ?_
  · intro Y L m r v
    refine Claim.casesOf (F := (U₀.to m).terminal i) (G := (U₀.to m).up i (F.to m))
      (p := p.to m) v (repPull h r) ?_ ?_
    · exact fun f => leaf (r.comp f)
    · exact fun f => top (r.comp f)
  · intro Y L m r v
    refine Claim.casesOf (F := (U₀.to m).down i (F.to m)) (G := (U₀.to m).cover i (F.to m))
      (p := p.to m) v (repPull h r) ?_ ?_
    · exact fun f => bot (r.comp f)
    · exact fun f => old (r.comp f)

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
theorem widen (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (z : ((U₀.action i ((U₀.closes i H).meet (U₀.weakening i H)))).here E p)
    (e : U₀.extendsTo i E p r) : U₀.done i E H r := by
  refine parts z (h.atDesk r₀) ?_ ?_ ?_ ?_
  · intro Y L m f w
    exact (h.pull f).lead w (p₀.pull f) (r₀.pull f) (e.pull f)
  · intro Y L m f w
    obtain ⟨t,t₀,u,d,v⟩ := w
    let k := h.pull f
    refine k.positive (r₀.pull f) t₀ (e.left f t₀ u) d ?_
    intro Z J n x g x₀
    let d₀ := k.lang.pull g
    let x₁ := d₀.child (t₀.pull g) x₀
    let s := f.comp g
    let r₁ := r₀.pull s
    exact (v g x₀).2 (.refl J) (d₀.board.extend r₁ false x₁)
      (d₀.board.keep (p₀.pull s) r₁ (e.pull s) false x₁)
  · intro Y L m f w
    obtain ⟨t,t₀,u,d,x,x₀,v⟩ := w
    let k := h.pull f
    let b₁ := k.lang.board
    let r₁ := r₀.pull f
    let y := k.lang.child t₀ x₀
    exact k.negative r₁ t₀ (e.right f t₀ u) d x₀
      (v.2 (.refl L) (b₁.extend r₁ true y) (b₁.keep (p₀.pull f) r₁ (e.pull f) true y))
  · intro Y L m f w
    obtain ⟨a,a₀,I,v,q,q₀,l,u,z'⟩ := w
    let k := h.pull f
    let b₁ := k.lang.board
    let p₁ := p₀.pull f
    let r₁ := r₀.pull f
    let y := k.lang.atom a₀
    refine k.archived r₁ a₀ v q₀ (k.lang.earlier p₁.base r₁.base (e.point.pull f) l)
      (u.2 (.refl L) (b₁.extend r₁ true y) (b₁.keep p₁ r₁ (e.pull f) true y)) ?_
    intro Z J n x g x₀
    let d := k.lang.pull g
    let t := d.atom (d.cite (v.pull g) (q₀.pull g) x₀)
    let r₂ := r₁.pull g
    exact (z' g x₀).2 (.refl J) (d.board.extend r₂ false t)
      (d.board.keep (p₁.pull g) r₂ (e.pull (f.comp g)) false t)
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
theorem actReal (d : U₀.represent i E G) :
    U₀.represent i E (U₀.action i G) :=
  fun f a => h.lang.regular.real (.refl E) d f a

theorem monotone (p₀ : U₀.live i E p) (r₀ : U₀.live i E r) (e : U₀.extendsTo i E p r)
    (t : U₀.done i E H p) : U₀.done i E H r := by
  refine h.induction h.weakenAt ?_ p₀ t (.refl E) r₀ e
  intro Y L m x f x₀ _ z Z K n y g y₀ v
  let a := h.pull f
  have w := Claim.Real.further (a.actReal (Claim.Real.meet a.real a.weakenAt)) x₀ z g
  exact (a.pull g).widen (x₀.pull g) y₀ w v

theorem extra (p₀ : U₀.live i E p) (t₀ : U₀.active i E t)
    (k : Bool) (z : U₀.done i E H p) : U₀.done i E H (U₀.add i p k t) :=
  h.monotone p₀ (h.lang.board.extend p₀ k t₀) (h.lang.board.follows p₀ k t₀) z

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

namespace Board
variable [Fits j] (b : Board E j M T)
include b
omit [WithComputation] [Recipes] [WithTrees] in
theorem swapLast (h : Opened E M T p) (z : Opened E M T r)
    (k : Bool) (t₀ : TermAt E t T) (e : Ext E j M T p (r.added j T k t))
    (d : Bool) (x₀ : TermAt E x T) :
    Ext E j M T (p.added j T d x) ((r.added j T d x).added j T k t) := by
  let a := b.extend z d x₀
  let c := b.extend z k t₀
  let g := b.extend a k t₀
  let v := b.keep z a (b.follows z d x₀) k t₀
  refine b.keepInside h g (e.comp v b h c g) d x₀ ?_
  let y := b.follows a k t₀
  have w := b.includes z d x₀
  cases d
  · exact y.right (.refl E) x₀ w
  · exact y.left (.refl E) x₀ w
end Board

namespace Language
variable (h : Language E i U₀)
include h
omit [WithTrees] in
theorem terminalLift (a : (U₀.terminal i).here E p)
    (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (v : U₀.extendsTo i E p r) : (U₀.terminal i).here E r := by
  intro Y J m w s w₀ d b
  let j₀ := h.site.chain s (p₀.base.pull s) (r₀.base.pull s) w₀ (v.point.pull s) d
  exact a s w₀ j₀ (Language.weakenPair (U₀ := U₀.to m) (v.pull s) b)
end Language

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

namespace Alphabet
variable (U₀ : Alphabet X)
def increment (i : Nat) (F : Claim X) (k : Bool) (t : Obj X) : Claim X :=
  ⟨fun L m r => F.run L m ((U₀.to m).add i r k (t ∘ m))⟩
def demandAt (i : Nat) (H : Test X) (t : Obj X) : Claim X :=
  ⟨fun L m r => ((U₀.to m).requireAll i (H.to m) r).here L (t ∘ m)⟩
end Alphabet

theorem Persistent.increment (s : Persistent E i U₀ F) (a : Language E i U₀)
    (k : Bool) (t₀ : U₀.active i E t) : Persistent E i U₀ (U₀.increment i F k t) := by
  constructor
  · intro Y L m x f x₀
    have q := s.real f ((a.pull f).board.extend x₀ k (t₀.pull f))
    cases k <;> exact q
  · intro Y L m p r f p₀ r₀ e v
    let b := (a.pull f).board
    let u := t₀.pull f
    exact s.step f (b.extend p₀ k u) (b.extend r₀ k u) (b.keep p₀ r₀ e k u) v
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem grows : Persistent E i U₀ (U₀.closes i H) :=
  ⟨h.real,fun f => (h.pull f).monotone⟩
theorem stops : Persistent E i U₀ (U₀.terminal i) :=
  ⟨h.lang.terminal,fun f p₀ r₀ e v => (h.lang.pull f).terminalLift v p₀ r₀ e⟩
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
theorem preserved (t₀ : U₀.active i E t) : Persistent E i U₀ (U₀.demandAt i H t) := by
  constructor
  · intro Y L m r f r₀
    exact Test.Real.atTerm ((h.pull f).requireAll r₀) (t₀.pull f)
  · intro Y L m p r f p₀ r₀ e v
    refine ⟨v.1,?_⟩
    intro Z K n x g x₀
    let d := f.comp g
    let b := (h.pull d).lang
    let y := b.child (t₀.pull d) x₀
    let a := p₀.pull g
    let c := r₀.pull g
    exact (h.pull d).monotone (b.board.extend a false y) (b.board.extend c false y)
      (b.board.keep a c (e.pull g) false y) (v.2 g x₀)

theorem discard (r₀ : U₀.live i E r) (t₀ : U₀.active i E t) (k : Bool)
    (a : U₀.tag i t false E) (w : (U₀.terminal i).here E (U₀.add i r k t)) :
    U₀.done i E H r := by
  refine h.leaf r₀ ?_
  intro Y L m u f u₀ y e
  have z := (h.lang.pull f).addComposite (r₀.pull f) u₀ (t₀.pull f) k e (Coin.pull a f)
  cases k <;> exact w f u₀ y z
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

/-- A cut only has to be settled at leaves and at a principal occurrence.
    The opponent is a predicate on the common, unaugmented context. -/
structure Pivot (E : Base X) (i : Nat) (U₀ : Alphabet X) (H : Test X)
    (t : Obj X) (k : Bool) (F : Claim X) : Prop where
  active : U₀.active i E t
  stable : Persistent E i U₀ F
  stop : ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
    (U₀.to m).live i L r → F.run L m r →
    ((U₀.to m).terminal i).here L ((U₀.to m).add i r k (t ∘ m)) →
    (U₀.to m).done i L (H.to m) r
  above : k = true → ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
    (U₀.to m).live i L r → F.run L m r →
    ((U₀.to m).requireAll i (H.to m) r).here L (t ∘ m) →
    (U₀.to m).done i L (H.to m) r
  below : k = false → ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
    (U₀.to m).live i L r → F.run L m r →
    ((U₀.to m).offerAt i (H.to m) r).here L (t ∘ m) →
    (U₀.to m).done i L (H.to m) r
variable {k : Bool}
omit [WithTrees] [WithComputation] [Low i] in
theorem Pivot.pull (u : Pivot E i U₀ H t k F) (a : Arrow L E m) :
    Pivot L i (U₀.to m) (H.to m) (t ∘ m) k (F.to m) :=
  ⟨u.active.pull a,u.stable.pull a,fun d => u.stop (a.comp d),
    fun v => fun d => u.above v (a.comp d),fun v => fun d => u.below v (a.comp d)⟩
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem fromAbove (r₀ : U₀.live i E r) (x₀ : U₀.active i E x)
    (a : U₀.mem i E r true x) (v : (U₀.requireAll i H r).here E x) :
    U₀.done i E H r :=
  h.positive r₀ x₀ a v.1 (fun g z => v.2 g z)
theorem fromBelow (r₀ : U₀.live i E r) (x₀ : U₀.active i E x)
    (a : U₀.mem i E r false x) (v : (U₀.offerAt i H r).here E x) :
    U₀.done i E H r := by
  obtain ⟨e,_,w,z⟩ := v
  exact h.negative r₀ x₀ a e w z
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
theorem twoLeaves (r₀ : U₀.live i E r) (t₀ : U₀.active i E t)
    (u : (U₀.terminal i).here E (U₀.add i r true t))
    (v : (U₀.terminal i).here E (U₀.add i r false t)) :
    U₀.done i E H r := by
  refine h.leaf r₀ ?_
  intro Y L m w f w₀ y s
  let a := h.lang.pull f
  let d := a.atoms.part (a.letter (t₀.pull f))
  refine v f w₀ y (a.addTruth (r₀.pull f) w₀ (t₀.pull f) false s (a.site.dismiss d.typed w₀ ?_))
  intro Z K n x g x₀ e b
  let c := f.comp g
  let j := a.pull g
  have q := persist (a.pair (r₀.pull f) w₀) g s
  have z := j.forwardPair (p := r.to (m ∘ n)) (w₀.pull g) x₀ e q
  let l := h.lang.site.chain c (r₀.base.pull c) (w₀.pull g) x₀ (y.pull g) e
  exact u c x₀ l (j.addTruth (r₀.pull c) x₀ (t₀.pull c) true z b)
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
theorem onLeaf (t₀ : U₀.active i E t) :
    Pivot E i U₀ H t false (U₀.increment i (U₀.terminal i) true t) := by
  refine ⟨t₀,h.stops.increment h.lang true t₀,?_,(by intro e; cases e),?_⟩
  · intro Y L m r f r₀ v u
    exact (h.pull f).twoLeaves r₀ (t₀.pull f) v u
  · intro _ Y L m r f r₀ v u
    exact (h.pull f).discard r₀ (t₀.pull f) true u.1 v

theorem onPrincipal (t₀ : U₀.active i E t)
    (ih : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (U₀.interval i t ∘ m) → (U₀.cut i H).run L m ((U₀.to m).kid i (t ∘ m) x)) :
    Pivot E i U₀ H t false (U₀.demandAt i H t) := by
  refine ⟨t₀,h.preserved t₀,?_,(by intro e; cases e),?_⟩
  · intro Y L m r f r₀ v u
    exact (h.pull f).discard r₀ (t₀.pull f) false v.1 u
  · intro _ Y L m r f r₀ v u
    obtain ⟨_,x,x₀,w⟩ := u
    exact ih f x₀ (.refl L) r₀ w (v.2 (.refl L) x₀)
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
variable {k : Bool}

omit [WithTrees] [Low i] [WithComputation] h in
theorem mapTarget (e : U₀.extendsTo i E p (U₀.add i r k t)) (d : Arrow L E m) :
    (U₀.to m).extendsTo i L (p.to m) ((U₀.to m).add i (r.to m) k (t ∘ m)) := by
  cases k <;> exact e.pull d

omit [WithTrees] [Low i] [WithComputation] h in
theorem targetPoint (e : U₀.extendsTo i E p (U₀.add i r k t)) :
    Way E U₀.pt p.pt r.pt := by
  cases k <;> exact e.point

variable (c : Pivot E i U₀ H t k F)
include c

theorem commute (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (d : Bool) (x₀ : U₀.active i E x)
    (u : (U₀.aim i H t k F).here E (U₀.add i p d x)) :
    U₀.done i E H (U₀.add i r d x) := by
  let b := h.lang.board
  let y := b.extend r₀ d x₀
  exact u (.refl _) y (b.swapLast p₀ r₀ k c.active e d x₀)
    (c.stable.step (.refl _) r₀ y (b.follows r₀ d x₀) s)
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
variable {k : Bool} (c : Pivot E i U₀ H t k F)
include c
theorem enterAbove (r₀ : U₀.live i E r)
    (s : F.here E r) (x₀ : U₀.active i E x)
    (o : U₀.mem i E (U₀.add i r k t) true x) (v : (U₀.requireAll i H r).here E x) :
    U₀.done i E H r := by
  cases k
  · exact h.fromAbove r₀ x₀ o v
  · refine Occurs.split h.lang.formulas r₀.yes c.active x₀ o (h.atDesk r₀) ?_ ?_
    · intro Y L m f e
      let d := h.pull f
      let b := d.lang.formulas
      have u := Test.Real.further (h.requireAll r₀) x₀ v f
      refine c.above rfl f (r₀.pull f) (Claim.Real.further c.stable.real r₀ s f) ?_
      exact Test.Real.transport (d.requireAll (r₀.pull f)) b (x₀.pull f) (c.active.pull f)
        (Coin.rev e b (c.active.pull f) (x₀.pull f)) u
    · intro Y L m f a
      exact (h.pull f).fromAbove (r₀.pull f) (x₀.pull f) a
        (Test.Real.further (h.requireAll r₀) x₀ v f)

theorem enterBelow (r₀ : U₀.live i E r)
    (s : F.here E r) (x₀ : U₀.active i E x)
    (o : U₀.mem i E (U₀.add i r k t) false x) (v : (U₀.offerAt i H r).here E x) :
    U₀.done i E H r := by
  cases k
  · refine Occurs.split h.lang.formulas r₀.no c.active x₀ o (h.atDesk r₀) ?_ ?_
    · intro Y L m f e
      let d := h.pull f
      let b := d.lang.formulas
      have u := Test.Real.further (h.offerAt r₀) x₀ v f
      refine c.below rfl f (r₀.pull f) (Claim.Real.further c.stable.real r₀ s f) ?_
      exact Test.Real.transport (d.offerAt (r₀.pull f)) b (x₀.pull f) (c.active.pull f)
        (Coin.rev e b (c.active.pull f) (x₀.pull f)) u
    · intro Y L m f a
      exact (h.pull f).fromBelow (r₀.pull f) (x₀.pull f) a
        (Test.Real.further (h.offerAt r₀) x₀ v f)
  · exact h.fromBelow r₀ x₀ o v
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
variable {k : Bool} (c : Pivot E i U₀ H t k F)
include c
theorem passUp (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (u : (U₀.up i ((U₀.closes i H).meet (U₀.aim i H t k F))).here E p) :
    U₀.done i E H r := by
  obtain ⟨x,x₀,o,a,v⟩ := u
  refine h.enterAbove c r₀ s x₀ (e.left (.refl E) x₀ o) ⟨a,?_⟩
  intro Y L m z f z₀
  let b := h.pull f
  let y := b.lang.child (x₀.pull f) z₀
  exact b.commute (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
    (Claim.Real.further c.stable.real r₀ s f) false y (v f z₀).2

theorem passDown (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (u : (U₀.down i ((U₀.closes i H).meet (U₀.aim i H t k F))).here E p) :
    U₀.done i E H r := by
  obtain ⟨x,x₀,o,a,z,z₀,v⟩ := u
  exact h.enterBelow c r₀ s x₀ (e.right (.refl E) x₀ o)
    ⟨a,_,z₀,h.commute c p₀ r₀ e s true (h.lang.child x₀ z₀) v.2⟩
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
variable {k : Bool} (c : Pivot E i U₀ H t k F)
include c
theorem passOld (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (u : (U₀.cover i ((U₀.closes i H).meet (U₀.aim i H t k F))).here E p) :
    U₀.done i E H r := by
  obtain ⟨a,a₀,I,v,q,q₀,l,w,z⟩ := u
  let y := h.lang.atom a₀
  refine h.archived r₀ a₀ v q₀ (h.lang.earlier p₀.base r₀.base (targetPoint e) l)
    (h.commute c p₀ r₀ e s true y w.2) ?_
  intro Y L m x f x₀
  let b := h.pull f
  let a₁ := b.lang.atom (b.lang.cite (v.pull f) (q₀.pull f) x₀)
  exact b.commute (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
    (Claim.Real.further c.stable.real r₀ s f) false a₁ (z f x₀).2

theorem traverse (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (e : U₀.extendsTo i E p (U₀.add i r k t)) (s : F.here E r)
    (u : (U₀.action i ((U₀.closes i H).meet (U₀.aim i H t k F))).here E p) :
    U₀.done i E H r := by
  refine parts u (h.atDesk r₀) ?_ ?_ ?_ ?_
  · intro Y L m f z
    let g := (h.pull f).lang
    exact c.stop f (r₀.pull f) (Claim.Real.further c.stable.real r₀ s f)
      (g.terminalLift z (p₀.pull f) (g.board.extend (r₀.pull f) k (c.active.pull f)) (mapTarget e f))
  · intro Y L m f z
    exact (h.pull f).passUp (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
      (Claim.Real.further c.stable.real r₀ s f) z
  · intro Y L m f z
    exact (h.pull f).passDown (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
      (Claim.Real.further c.stable.real r₀ s f) z
  · intro Y L m f z
    exact (h.pull f).passOld (c.pull f) (p₀.pull f) (r₀.pull f) (mapTarget e f)
      (Claim.Real.further c.stable.real r₀ s f) z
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
variable {k : Bool} (c : Pivot E i U₀ H t k F)
include c
theorem settle (r₀ : U₀.live i E r)
    (v : U₀.done i E H (U₀.add i r k t)) (w : F.here E r) : U₀.done i E H r := by
  let q := h.lang.board.extend r₀ k c.active
  have b : U₀.represent i E (U₀.aim i H t k F) := h.aiming c.stable.real c.active k
  refine h.induction b ?_ q v (.refl E) r₀ (h.lang.board.stay q) w
  intro Y L m x f x₀ _ z Z J n y g y₀ e s
  let a := h.pull f
  have u := Claim.Real.further (a.actReal (Claim.Real.meet a.real (Claim.Real.pull b f))) x₀ z g
  exact (a.pull g).traverse (c.pull (f.comp g)) (x₀.pull g) y₀ e s u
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

end Certified

end Annotated.Layered.Ground.Tableau
