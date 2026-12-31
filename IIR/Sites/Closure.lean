module

public import IIR.Sites.Queries
public import IIR.Sites.Reflection

@[expose] public section

set_option autoImplicit false

section
/-! Every old small cover remains a cover at the new position. For any given list, if
its old condition entails P, one can also lift P to its projected reading. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem coverAt [Deep i] [Deep (i + 1)] (p : Place.Fits E M i R₀) (t : Cover E M R₀) (u₀ : Desk E i M A u)
    (k : Has E (Place.no (room i M A) (Place.raw (prior i M A) R₀)) u) :
    Halt E (room i M A) u := by
  obtain ⟨q,q₀,b⟩ := s.uniform p u₀ k
  let g := s.stamp u₀
  refine (s.stop u₀).mpr ⟨q,q₀,s.site.dismiss (s.question g q₀).typed (s.first u₀) ?_⟩
  intro Y L m v r v₀ d h
  let c := s.pull r
  exact c.site.against (c.site.fitsNo (p.pull r)) v₀ (t r v₀)
    (c.block (p.pull r) (u₀.pull r) (g.pull r) (q₀.pull r)
      (fun ⦃_ _ _ _⦄ j => b (r.comp j)) v₀ d h)

theorem preserves [Deep (i + 1)] [Deep i] (p : Place.Fits E M i R₀) (t : Cover E M R₀) :
    Cover E (room i M A) (Place.raw (prior i M A) R₀) := by
  intro Y L m u r u₀
  let v := s.pull r
  refine v.enlarged.dismiss (v.enlarged.fitsNo (v.view.form (p.pull r))) u₀ ?_
  intro Z K n x g x₀ _ k
  exact (v.pull g).coverAt (p.pull (r.comp g)) (fun ⦃_ _ _ _⦄ j => t ((r.comp g).comp j)) x₀ k

theorem reserved [Deep (i + 1)] [Deep i] : Reserved E i (i+1) M (room i M A) (prior i M A) := by
  refine ⟨s.view,Nat.le_succ i,?_⟩
  intro Y L m k r k₀
  let z := s.pull r
  exact z.preserves (Registry.typed z.site k₀) (Registry.usable z.site k₀)

end Shelf
end Menu
end VTree

end Annotated.Layered.Mahlo

/-! Strengthen the condition by the test of each candidate while retaining the old
condition. The code needs only the small truth value at the old position and no
decision procedure for the test. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem encode [Layered.Fits i] (p : Batch E M (i+1) i A G) :
    Stamp E i M A (quoted i M A G) := Registry.byIndex s.site p

theorem encodeAt [Layered.Fits i] (p : Batch E M (i+1) i A G) (a₀ : TermAt E a A)
    (w₀ : Here E M w) :
    Has E (Place.right (entries i M A (quoted i M A G)) a) w ↔ Has E (Place.right G a) w := by
  constructor
  · intro k
    let c := s.current (s.encode p) a₀
    refine s.site.obtainAt (p.part a₀) w₀ c k ?_
    intro Y L m v r v₀ _ h
    exact h.byEq (Registry.byIndexBeta (s.site.pull r) (p.pull r) (a₀.pull r) v₀)
  · intro k
    let t := (s.page (s.encode p)).part a₀
    refine t.extract w₀ (s.site.dismiss (s.site.fitsNo t.typed) w₀ ?_)
    intro Y L m v r v₀ d n
    let u := s.pull r
    let a' := a₀.pull r
    let p' := p.pull r
    let h := (p.part a₀).move r (w₀.pull r) v₀ d (k.pull r)
    let c := u.current (u.encode p') a'
    refine u.site.against (t.typed.pull r) v₀ n (u.site.dismiss (u.site.fitsNo c) v₀ ?_)
    intro Z K l z e z₀ f q
    let b := (p'.part a').move e (v₀.pull e) z₀ f (h.pull e)
    exact (u.site.pull e).against (c.pull e) z₀ q
      (b.byEq (Registry.byIndexBeta (u.site.pull e) (p'.pull e) (a'.pull e) z₀).rev)

end Shelf
end Menu
end VTree

end Annotated.Layered.Mahlo

/-! Refuse all candidates at once. If any candidate later succeeds, a singleton list
suffices to stop the new position. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Place.Row X} {Γ Δ Θ : Obj X}

def unary (i : Nat) (A a : Obj X) :=
  tag i A (hold (unit i)) (funOf (hold (unit i)) A (next a))

theorem singleAt [Deep i] (h : Form E A (i+1)) (a₀ : TermAt E a A) :
    Ready E i A (unary i A a) :=
  tagAt h (one E i) (funLam (one E i) h (a₀.pull (one E i).drop))

theorem singleHit [Deep i] (h : Form E A (i+1)) (a₀ : TermAt E a A) :
    TermAt E (hold (star i)) (classOf i A (unary i A a)) ∧
    EqAt E (item i A (unary i A a) (hold (star i))) a A := by
  let z := one E i
  let f := funLam z h (a₀.pull z.drop)
  let k := Script.sole E i
  exact ⟨k.conv (tagBeta h z f).rev,
    (tagged h z f k).thenEq (Script.beta z (h.wk z.drop) (a₀.pull z.drop) k)⟩

end Menu
end VTree

end Annotated.Layered.Mahlo

end

/-! Express the premise and conclusion of collection in a small domain for any stable
binary test respecting name equality. Existential elimination into an arbitrary stable
goal avoids choosing a witness in advance. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}
variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree
variable {I : Obj X}
open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}
variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}
variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

def holds (C : Matrix X) (x y : Obj X) := Place.right (slice C x) y

structure Regular (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (C : Matrix X) : Prop where
  interpret : Sense E i j F M D
  fixed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Fixed L (M.to m) j (holds (C ∘ m) x y)
  respect : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y u v w : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    TermAt L u (Name i (F ∘ m)) → TermAt L v (Name i (F ∘ m)) → Here L (M.to m) w →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) x u) w →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) y v) w →
    Has L (holds (C ∘ m) x y) w → Has L (holds (C ∘ m) u v) w

def belongs (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (a : Obj X) : Grid X :=
  fun r y => member i j F M D (hold y) a r

def accepted (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (C : Matrix X) (x b : Obj X) :=
  guardPair j (belongs i j F M D b) (slice C x)
def solves (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (C : Matrix X) (x b : Obj X) :=
  someAt M (Name i F) (accepted i j F M D C x b)

def AllSolved (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (C : Matrix X) (a b w : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v x : Obj Y⦄, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L x (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (M.to m) (D ∘ m) x (a ∘ m)) v →
    Has L (solves i j (F ∘ m) (M.to m) (D ∘ m) (C ∘ m) x (b ∘ m)) v

namespace Regular
variable (p : Regular E i j F M D₀ C)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) : Regular L i j (F ∘ m) (M.to m) (D₀ ∘ m) (C ∘ m) :=
  ⟨p.interpret.pull r,fun v => p.fixed (r.comp v),fun v => p.respect (r.comp v)⟩

omit [WithTrees] in
theorem atPoint (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (holds C x y) := p.fixed (GeneralIIR.Tight.Section.Arrow.refl E) x₀ y₀

theorem choices [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) :
    Batch E M (i+1) j (Name i F) (accepted i j F M D₀ C x b) := by
  refine ⟨p.interpret.namesTy,?_⟩
  intro Y L m y r y₀
  let s := p.interpret.pull r
  exact s.site.meetAt (s.memberAt y₀ (b₀.pull r)) (p.fixed r (x₀.pull r) y₀)

theorem answered [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) :
    Fixed E M (max j (max (i+1) j)) (solves i j F M D₀ C x b) :=
  (p.choices x₀ b₀).anyRow p.interpret.site

theorem place [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) (w₀ : Here E M w)
    (y₀ : TermAt E y (Name i F)) (e : Has E (member i j F M D₀ y b) w)
    (f : Has E (holds C x y) w) : Has E (solves i j F M D₀ C x b) w :=
  (p.choices x₀ b₀).witness p.interpret.site w₀ y₀
    ((paired (p.interpret.memberAt y₀ b₀) (p.atPoint x₀ y₀) w₀).mpr ⟨e,f⟩)

theorem useChoice [Deep i] [Deep j] (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) (w₀ : Here E M w)
    (h : Has E (solves i j F M D₀ C x b) w) (k : Fixed E M d T)
    (t : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) y (b ∘ m)) v →
      Has L (holds (C ∘ m) (x ∘ m) y) v → Has L (T ∘ m) v) : Has E T w := by
  refine (p.choices x₀ b₀).obtainSome p.interpret.site k w₀ h ?_
  intro Y L m v y r v₀ z y₀ g
  let a := (p.interpret.pull r).memberAt y₀ (b₀.pull r)
  let w := (paired a (p.fixed r (x₀.pull r) y₀) v₀).mp g
  exact t r v₀ z y₀ w.1 w.2

end Regular

end VTree
end Annotated.Layered.Mahlo

section
/-! Preserve the binary interpretation pair by pair. To derive the premise of
collection, locally replace a relative witness among the new names by the image of an
old name. The conclusion ranges over all old names. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

structure Reflects (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Place.Row X) (φ e : Obj X) (C C' : Matrix X) : Prop where
  shift : Shift E i l j F O M N D₀ D₁ π φ e
  valid : Regular E (i+1) j O N D₁ C'
  pairwise : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Kept L (M.to m) (N.to m) (π ∘ m) l j (holds (C ∘ m) x y)
      (holds (C' ∘ m) (call (Name i (F ∘ m)) (Name (i+1) (O ∘ m)) (e ∘ m) x) (call (Name i (F ∘ m)) (Name (i+1) (O ∘ m)) (e ∘ m) y))

def crossing (i : Nat) (F O : Obj X) (B : Matrix X) (e x : Obj X) : Grid X :=
  fun r y => B r (val (Name i F r) (Name (i+1) O r) (e r) (x r)) (val (Name i F r) (Name (i+1) O r) (e r) y)

namespace Reflects
variable (h : Reflects E i l j F O M N D₀ D₁ π φ e C C')
include h

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Reflects L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m)
      (D₀ ∘ m) (D₁ ∘ m) (π ∘ m) (φ ∘ m) (e ∘ m) (C ∘ m) (C' ∘ m) :=
  ⟨h.shift.pull r,h.valid.pull r,fun d => h.pairwise (r.comp d)⟩

theorem moves [Deep i] (x₀ : TermAt E x (Name i F)) :
    Moves E M N π (i+1) l j (Name i F) (slice C x) (crossing i F O C' e x) :=
  ⟨h.shift.source.namesTy,fun r y₀ => h.pairwise r (x₀.pull r) y₀⟩

theorem exchange [Deep i] [Deep (i + 1)] [Deep j] (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name (i+1) O)) (w₀ : Here E N w)
    (z₀ : TermAt E z (Name i F))
    (k : Has E (similar (i+1) j O N D₁ y (call (Name i F) (Name (i+1) O) e z)) w)
    (b : Has E (holds C' (call (Name i F) (Name (i+1) O) e x) y) w) :
    Has E (someAt N (Name i F) (crossing i F O C' e x)) w := by
  let q := h.shift
  let t := q.map x₀
  let r := h.valid.respect (GeneralIIR.Tight.Section.Arrow.refl _) t y₀ t (q.map z₀) w₀ (q.target.self t w₀) k b
  exact (h.moves x₀).second.witness q.target.site w₀ z₀ r

theorem candidates [Deep j] [Deep i] [Deep (i + 1)] (x₀ : TermAt E x (Name i F))
    (p : Lit E O N D₁ t) (w₀ : Here E N w)
    (k : Has E (solves (i+1) j O N D₁ C' (call (Name i F) (Name (i+1) O) e x) (residence i F O t e)) w) :
    Has E (someAt N (Name i F) (crossing i F O C' e x)) w := by
  let q := h.shift
  let c := (h.moves x₀).second.anyRow q.target.site
  refine h.valid.useChoice (q.map x₀) (q.occupants p).code w₀ k c ?_
  intro Y L m v y r v₀ _ y₀ d f
  let s := h.pull r
  refine s.shift.caseAt (p.pull r) y₀ v₀ (c.pull r) d ?_
  intro Z K n u z a u₀ l z₀ t'
  let g := (s.valid.atPoint (s.shift.map (x₀.pull r)) y₀).move a
    (v₀.pull a) u₀ l (f.pull a)
  exact (s.pull a).exchange (x₀.pull (r.comp a)) (y₀.pull a) u₀ z₀ t' g

end Reflects
end VTree

end Annotated.Layered.Mahlo

/-! At a given input index, use the guard to obtain a relative reply from the
collection premise. At a successor admitting all old names as candidates, restrict the
reply to a single small list. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

omit [WithTrees] in
theorem AllSolved.pull (u : AllSolved E i j F M D₀ C a b w) (r : Arrow L E m) :
    AllSolved L i j (F ∘ m) (M.to m) (D₀ ∘ m) (C ∘ m) (a ∘ m) (b ∘ m) (w ∘ m) := by
  intro Z K n v x e
  exact u (r.comp e)

namespace Inner
def later (i : Nat) (M : Room X) (F : Obj X) := Menu.room i M (Name i F)
def back (i : Nat) (M : Room X) (F : Obj X) := Menu.prior i M (Name i F)

end Inner
end VTree

end Annotated.Layered.Mahlo

/-! The input may be any name belonging to the domain, without a specified preimage.
Stable elimination supplies the witness locally in the domain and requires no global
choice of preimages. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

theorem AllSolved.change [Deep i] [Deep j] (r : Regular E i j F M D₀ C)
    (h : AllSolved E i j F M D₀ C x b w)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E M w) (v₀ : Here E M v)
    (e : Way E M w v)
    (k : Has E (similar i j F M D₀ x y) v) :
    AllSolved E i j F M D₀ C y b v := by
  intro Y L m u z d u₀ l z₀ g
  let s := r.interpret
  let c := s.site.chain d (w₀.pull d) (v₀.pull d) u₀ (e.pull d) l
  let p := (s.similarAt x₀ y₀).move d (v₀.pull d) u₀ l (k.pull d)
  let t := s.pull d
  exact h d u₀ c z₀ (t.changeSet z₀ (y₀.pull d) (x₀.pull d)
    u₀ (t.sym (x₀.pull d) (y₀.pull d) u₀ p) g)

def LocalCollection (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D₀ : Grid X)
    (C : Matrix X) (u : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w x : Obj Y}, Arrow L E m →
  Here L (M.to m) w → TermAt L x (Name i (F ∘ m)) →
  Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) x (u ∘ m)) w →
  AllSolved L i j (F ∘ m) (M.to m) (D₀ ∘ m) (C ∘ m) x (u ∘ m) w →
  ∀ {d : Nat} {P : Place.Row Y}, Fixed L (M.to m) d P →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y} {v b : Obj Z}, Arrow K L n →
      Here K (M.to (m ∘ n)) v → Way K (M.to (m ∘ n)) (w ∘ n) v →
      TermAt K b (Name i (F ∘ (m ∘ n))) →
      Has K (member i j (F ∘ m ∘ n) (M.to (m ∘ n)) (D₀ ∘ m ∘ n) b (u ∘ m ∘ n)) v →
      AllSolved K i j (F ∘ m ∘ n) (M.to (m ∘ n)) (D₀ ∘ m ∘ n)
        (C ∘ m ∘ n) (x ∘ n) b v → Has K (P ∘ n) v) → Has L P w

end VTree

end Annotated.Layered.Mahlo

/-! Every small position has a successor with a transitive object consisting of all
old names. Pairwise preservation of a binary formula gives its collection instance
inside that object. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

namespace Inner

def stage (i : Nat) (M : Room X) := later i M (family i M.pt)
def projectAt (i : Nat) (M : Room X) := back i M (family i M.pt)
def code (i : Nat) (M : Room X) := quoted (i+1) (stage i M) (family i M.pt) (forwards (stage i M) (projectAt i M) (words i M))
def carry (i : Nat) (M : Room X) :=
  translate i (stage i M) (projectAt i M) (words i M) (family i M.pt)
def image (i : Nat) (M : Room X) (x : Obj X) := call (localNames i M) (localNames (i+1) (stage i M)) (carry i M) x

variable (s : Site E i M)
include s
theorem store [Deep i] : Menu.Shelf E i M (localNames i M) :=
  ⟨s,(localWords s).namesTy⟩

theorem large [Deep i] : Site E (i+1) (stage i M) := (store s).enlarged
theorem reserved [Deep i] [Deep (i + 1)] : Reserved E i (i+1) M (stage i M) (projectAt i M) := (store s).reserved
theorem shift [Deep i] [Deep (i + 1)] [Layered.Fits i] : Shift E i i (i+1) (family i M.pt) (family (i+1) (stage i M).pt)
    M (stage i M) (words i M) (words (i+1) (stage i M)) (projectAt i M) (code i M) (carry i M) :=
  shiftAt (localWords s) (reserved s).toView (Nat.le_succ _)

theorem lift [Deep i] [Deep (i + 1)] (x₀ : TermAt E x (localNames i M)) :
    TermAt E (image i M x) (localNames (i+1) (stage i M)) := (shift s).map x₀

end Inner
end VTree

end Annotated.Layered.Mahlo

end

/-! Interpret bounded existence over the small type of branches of the given name.
Elimination still admits a witness name after any change of base at any future
position. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

structure Statement (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D G : Grid X) :
    Prop where
  sense : Sense E i j F M D
  dataAt : Batch E M (i+1) j (Name i F) G
  same : Respects E i j F M D G

def find (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) (G : Grid X) :=
  someAt M (Ix i F x) (screened i j F D x G)

namespace Statement
variable (p : Statement E i j F M D₀ G)
include p

omit [WithTrees] in
theorem pull (r : Arrow L E m) :
    Statement L i j (F ∘ m) (M.to m) (D₀ ∘ m) (G ∘ m) :=
  ⟨p.sense.pull r,p.dataAt.pull r,p.same.pull r⟩

theorem belowAt [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) :
    Fixed E M j (find i j F M D₀ x G) :=
  ((p.sense.chooseChild x₀ p.dataAt).anyRow p.sense.site).levelAt
    (by have := p.sense.width; omega)

theorem actual [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F))
    (w₀ : Here E M w) (a₀ : TermAt E a (Ix i F x))
    (g : Has E (visible i F D₀ x a) w) (d : Has E (Place.right G (below i F x a)) w) :
    Has E (find i j F M D₀ x G) w :=
  (p.sense.chooseChild x₀ p.dataAt).witness p.sense.site w₀ a₀
    ((p.sense.refineAt x₀ p.dataAt a₀ w₀).mpr ⟨g,d⟩)

theorem give [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (y₀ : TermAt E y (Name i F))
    (h : Has E (member i j F M D₀ y x) w) (d : Has E (Place.right G y) w) :
    Has E (find i j F M D₀ x G) w := by
  refine p.sense.byMember y₀ x₀ w₀ (p.belowAt x₀) h ?_
  intro Y L m v a r v₀ e a₀ g k
  let s := p.pull r
  let x' := x₀.pull r
  let z := (p.dataAt.part y₀).move r (w₀.pull r) v₀ e (d.pull r)
  exact s.actual x' v₀ a₀ g (p.same r (y₀.pull r) (s.sense.sub x' a₀) v₀ k z)

theorem useAt [Deep j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w)
    (t : Fixed E M d T) (h : Has E (find i j F M D₀ x G) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) y (x ∘ m)) v →
      Has L (Place.right (G ∘ m) y) v → Has L (T ∘ m) v) : Has E T w := by
  let s := p.sense
  refine (s.chooseChild x₀ p.dataAt).obtainSome s.site t w₀ h ?_
  intro Y L m v a r v₀ e a₀ g
  let u := s.pull r
  let x' := x₀.pull r
  let z := (u.refineAt x' (p.dataAt.pull r) a₀ v₀).mp g
  exact k r v₀ e (u.sub x' a₀) (u.given x' v₀ a₀ z.1) z.2

theorem exchange [Deep i] [Deep j] (q : Statement E i j F M D₀ H)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (c : Has E (similar i j F M D₀ x y) w)
    (r : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L t (Name i (F ∘ m)) →
      Has L (Place.right (G ∘ m) t) v → Has L (Place.right (H ∘ m) t) v)
    (h : Has E (find i j F M D₀ x G) w) : Has E (find i j F M D₀ y H) w := by
  refine p.useAt x₀ w₀ (q.belowAt y₀) h ?_
  intro Y L m v z d v₀ e z₀ f k
  let g := (p.sense.similarAt x₀ y₀).move d (w₀.pull d) v₀ e (c.pull d)
  let u := q.pull d
  exact u.give (y₀.pull d) v₀ z₀
    (u.sense.changeSet z₀ (x₀.pull d) (y₀.pull d) v₀ g f) (r d v₀ e z₀ k)

end Statement
end VTree

end Annotated.Layered.Mahlo

/-! A bounded existential in the image expresses relative existence over the old
branches. A member of the new tree need have no specified preimage. Recover the old
index only during elimination. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

def oldTrial (i j : Nat) (F O : Obj X) (D₁ : Grid X) (φ e x : Obj X) (H : Grid X) :=
  guardPair j (exposed i F O D₁ φ x) (fun r a => H r (val (Name i F r) (Name (i+1) O r) (e r) (val (Ix i F x r) (Name i F r) (child i F x r) a)))

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
variable (p : Statement E (i+1) j O N D₁ H)
include q p

theorem oldFields [Deep (i + 1)] [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) :
    Batch E N i j (Ix i F x) (oldTrial i j F O D₁ φ e x H) := by
  refine (q.tracks x₀).second.guarded q.target.site ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a r a₀
  let z := q.pull r
  exact p.dataAt.item r (z.map (z.source.sub (x₀.pull r) a₀))

theorem byField [Deep j] [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (g : Has E (someAt N (Ix i F x) (oldTrial i j F O D₁ φ e x H)) w) :
    Has E (find (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) H) w := by
  refine (q.oldFields p x₀).obtainSome q.target.site (p.belowAt (q.map x₀)) w₀ g ?_
  intro Y L m v a r v₀ _ a₀ h
  let z := q.pull r
  let u := p.pull r
  let x' := x₀.pull r
  let y := z.map (z.source.sub x' a₀)
  let c := (paired (z.visibleMap x' a₀).after (u.dataAt.part y) v₀).mp h
  exact u.give (z.map x') v₀ y (z.send x' v₀ a₀ c.1) c.2

theorem toField [Deep j] [Deep (i + 1)] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (g : Has E (find (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) H) w) :
    Has E (someAt N (Ix i F x) (oldTrial i j F O D₁ φ e x H)) w := by
  let r := q.oldFields p x₀
  let t := r.anyRow q.target.site
  refine p.useAt (q.map x₀) w₀ t g ?_
  intro Y L m v y f v₀ _ y₀ d h
  let s := q.pull f
  refine s.viaOld (x₀.pull f) y₀ v₀ (t.pull f) d ?_
  intro Z K n u a k u₀ δ a₀ b z
  let φ := f.comp k
  let p' := p.pull φ
  let s' := q.pull φ
  let y' := s'.map (s'.source.sub (x₀.pull φ) a₀)
  let g' := (p.dataAt.item f y₀).move k (v₀.pull k) u₀ δ (h.pull k)
  let c := p.same φ (y₀.pull k) y' u₀ z g'
  exact (r.pull φ).witness s'.target.site u₀ a₀
    ((paired (s'.visibleMap (x₀.pull φ) a₀).after (p'.dataAt.part y') u₀).mpr ⟨b,c⟩)

end Shift
end VTree

end Annotated.Layered.Mahlo

/-! A preserving projection also preserves bounded existence. Universal coverage of
the original indices suffices, without prior representatives for all new members. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script
open Canopy (Recipes WithTrees)

variable [Book] [Recipes] [WithTrees] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Place.Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Place.Row X}

variable {R₁ : Place.Row X}

namespace Shift
variable (q : Shift E i l j F O M N D₀ D₁ π φ e)
variable (p : Statement E (i+1) j O N D₁ H)
variable (z : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
  TermAt L y (Name i (F ∘ m)) → Kept L (M.to m) (N.to m) (π ∘ m) l j
    (Place.right (G ∘ m) y) (Place.right (H ∘ m) (call (Name i (F ∘ m)) (Name (i+1) (O ∘ m)) (e ∘ m) y)))
include q z

theorem moving [Layered.Fits j] [Deep i] [Layered.Fits l] (r : Reserved E l j M N π) (x₀ : TermAt E x (Name i F)) :
    Moves E M N π i l j (Ix i F x) (screened i l F D₀ x G)
      (oldTrial i j F O D₁ φ e x H) := by
  refine ⟨size q.source.syntaxTy x₀,?_⟩
  intro Y L m a f a₀
  let t := q.pull f
  let y := x₀.pull f
  exact (r.pull f).combine (t.visibleMap y a₀) (z f (t.source.sub y a₀))

include p
theorem existsKept [Deep j] [Deep l] [Deep (i + 1)] [Deep i] (r : Reserved E l j M N π) (x₀ : TermAt E x (Name i F)) :
    Kept E M N π l j (find i l F M D₀ x G)
      (find (i+1) j O N D₁ (call (Name i F) (Name (i+1) O) e x) H) := by
  let k := r.someRow (q.moving z r x₀) q.source.width
  refine ⟨k.before,p.belowAt (q.map x₀),?_⟩
  intro Y L m w f w₀
  let t := q.pull f
  let y := x₀.pull f
  let p' := p.pull f
  exact (k.agrees f w₀).trans ⟨t.byField p' y w₀,t.toField p' y w₀⟩

end Shift
end VTree

end Annotated.Layered.Mahlo
