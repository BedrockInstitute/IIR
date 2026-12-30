import IIR.Closure.Part10

set_option autoImplicit false

section
/-! 原位置与后继位置同时回投到一个已登记实际驻地。两条回原基座的路线只逐点互达。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

structure Paths (E : Base X) (i : Nat) (a b c d : Field X) (x y : Obj X)
    (P Q σ τ : Row X) : Prop where
  source : Link E i a b x
  target : Link E i a c y
  old : Projection E i b d σ
  later : Projection E i c d τ
  compare : Parallel E a.room d.room (raw σ (eval x)) (raw τ (eval y))
  retain : Binds E d.room (raw τ Q) (raw σ P)

namespace Paths
variable {P₀ Q₀ : Row X}
variable (s : Paths E i a b c d x y P₀ Q₀ σ τ)
include s

theorem pull (r : Arrow L E m) :
    Paths L i (a.to m) (b.to m) (c.to m) (d.to m) (x ∘ m) (y ∘ m)
      (P₀ ∘ m) (Q₀ ∘ m) (σ ∘ m) (τ ∘ m) :=
  ⟨s.source.pull r,s.target.pull r,s.old.pull r,s.later.pull r,
    s.compare.pull r,Binds.pull s.retain r⟩

theorem deeper (t : Projection E i d e H) :
    Paths E i a b c e x y P₀ Q₀ (raw H σ) (raw H τ) :=
  ⟨s.source,s.target,s.old.compose t,s.later.compose t,
    ⟨fun r h => s.compare.forward r (t.view.maps r h),
     fun r h => s.compare.backward r (t.view.maps r h)⟩,
    fun r h => s.retain r (t.view.maps r h)⟩

theorem compiled (l : Travels E b.room P₀) :
    Paths E i a b c d x y P₀ Q₀ (eval (graph σ)) τ := by
  let k := s.old
  let v := k.asLink.obeys
  let h := eqPass k.src.site v.view.maps k.view.maps
    (expandGraph k.src.site k.dst.site k.view.maps)
  let u := s.source.obeys
  let t := h.aim u.view v.view.maps k.view.maps
  refine ⟨s.source,s.target,v,s.later,?_,?_⟩
  · exact t.follow s.compare u.src.site (u.compose v).view.maps (u.compose k).view.maps
      (s.target.obeys.compose s.later).view.maps
  · intro Y L m w r w₀ z
    exact l r (k.view.maps r w₀) (v.view.maps r w₀) (h.backward r w₀) (s.retain r w₀ z)

theorem routes (u : View E i i M a.room π) :
    Parallel E M d.room (raw σ (raw (eval x) π)) (raw τ (raw (eval y) π)) :=
  s.compare.aim u (s.source.obeys.compose s.old).view.maps
    (s.target.obeys.compose s.later).view.maps

omit s in
theorem byRide (r : Ride E i a b c x y H) (t : Projection E i c d τ)
    (l : Binds E c.room Q₀ (raw H P₀)) :
    Paths E i a b c d x y P₀ Q₀ (raw τ H) τ :=
  ⟨r.source,r.target,r.projection.compose t,t,
    ⟨fun v h => r.sync.forward v (t.view.maps v h),
     fun v h => r.sync.backward v (t.view.maps v h)⟩,
    fun v h => l v (t.view.maps v h)⟩

end Paths

end Dates
end Survey
end Place

end IIR.Mahlo

end
