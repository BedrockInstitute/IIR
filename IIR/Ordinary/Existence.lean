module

public import IIR.Ordinary.Admissibility

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4200
set_option maxHeartbeats 550000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
open Guard Guard.Outer
open AddressClosure AddressClosure.Registering
open Bounded (Code Env)
variable [Book] [Recipes]
variable [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {m : Y → X} {n : Z → Y} {i : Nat} [Deep i]
variable {M N : Room X} {π σ θ τ : Place.Row X} {a d e : Field X}
variable {x y z w : Obj X} {p : Guard.Outer.World X} {c : Code 2}
namespace Admit

section
theorem everywhere (v : View E i i M N π) (c : Code 2)
    {ρ : Fin 2 → Obj X} (h : Env E i (localNames i M) ρ)
    (g : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
      Arrow L E m → Here L (N.to m) w →
      Has L (Bounded.val i i (localNames i M) N
        (SmallNames.priorGrid i M N π) c ρ ∘ m) w) :
    Everywhere E i M N π (localCode i M c ρ) := by
  intro Y L m w u w₀
  have t := g u w₀
  rw [Bounded.shiftVal,SmallNames.priorMove] at t
  rw [localMove]
  exact (localMeaning (v.pull u) c (h.pull u) w₀).mpr t

def Denied (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : Guard.Outer.World X) (c : Code 2) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {z : Obj Y},
    Arrow L E m → TermAt L z (Name i (localNames i (M.to m))) →
    Guard.Outer.Refute L i (M.to m) (a.to m) (π ∘ m) (p.to m)
      (localCode i (M.to m) c (SetLogic.cons z (SetLogic.cons (x ∘ m) Fin.elim0)))

omit [WithTrees] [Deep i] in
theorem params (x₀ : TermAt E x (Name i (localNames i M)))
    (z₀ : TermAt E z (Name i (localNames i M))) :
    Env E i (localNames i M) (SetLogic.cons z (SetLogic.cons x Fin.elim0)) := by
  have v : Env E i (localNames i M) Fin.elim0 := fun j => Fin.elim0 j
  exact (v.more x₀).more z₀

theorem satisfied (f : Admit i c) (s : Guard.Outer.Valid E i M a π p)
    (x₀ : TermAt E x (Name i (localNames i M))) (r : Denied E i M a π p c x) :
    Guard.Outer.Stop E i M a π p := by
  apply s.stops
  intro Y L m d σ u d₀ h
  let v := (s.pull u).view.compose h.view
  obtain ⟨e,θ,τ,z,e₀,j,z₀,q⟩ := f d₀ v (x₀.pull u)
  let b := h.compose j.down
  apply Response.before j
  have b₀ := params (M := M.to m) (x₀.pull u) z₀
  exact pay (s.pull u) e₀ b (codeTyped v.source c b₀) (r u z₀)
    (everywhere (v.compose j.down.view) c b₀ q)

end

section
variable {b : Guard.Outer.Table X}

def Rejection (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (b : Guard.Outer.Table X) (w : Obj X) (c : Code 2) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {z t : Obj Y},
    Arrow L E m → Here L ((b.room i).to m) t → Way L ((b.room i).to m) (w ∘ m) t →
    TermAt L z (Name i (localNames i (M.to m))) →
    Guard.Outer.Force L i (M.to m) (a.to m) (π ∘ m) ((b.to m).entry t)
      (localCode i (M.to m) c (SetLogic.cons z (SetLogic.cons (x ∘ m) Fin.elim0))) →
    Halt L ((b.room i).to m) t

theorem answer (f : Admit i c) (d : Ledger E i M a π b) (w₀ : Here E (b.room i) w)
    (x₀ : TermAt E x (Name i (localNames i M))) (r : Rejection E i M a π b w c x) :
    Halt E (b.room i) w := by
  apply (d.stopAt w₀).mpr
  apply satisfied f (d.actual w₀) x₀
  intro Y L m z u z₀ Z K n q σ g q₀ e live
  let k := u.comp g
  let l := d.pull k
  obtain ⟨t,t₀,j,b₀,back⟩ := l.advance (w₀.pull k) q₀ e
  apply back
  apply r k t₀ j (z₀.pull g)
  have y₀ := codeTyped (((d.actual w₀).pull u).view.source) c
    (params (M:=M.to m) (x₀.pull u) z₀)
  have fo : Guard.Outer.Force K i (M.to (m ∘ n)) (a.to (m ∘ n)) (π ∘ m ∘ n)
      ((b.to (m ∘ n)).entry t)
      (localCode i (M.to m) c (SetLogic.cons z (SetLogic.cons (x ∘ m) Fin.elim0)) ∘ n) :=
    liveForce (l.actual t₀) (y₀.pull g) (b₀.preserve q₀ (l.actual t₀) (y₀.pull g) live)
  have a₀ : Bounded.change (Fin.elim0 : Fin 0 → Obj Y) n = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [localMove,Bounded.consChange,Bounded.consChange,a₀] at fo
  exact @fo

end

section
variable [BottomRoom] [AddressClosure.Walk i] {b : Guard.Outer.Table X} {G : Grid X}
variable (s : Site E i M) (d : Interpretation E i M a π b G)
    (w₀ : Here E (b.room i) w)
open SetLogic (cons)

section
theorem cellAt {v z : Obj Y} (r : Arrow L E m) (v₀ : Here L ((b.room i).to m) v)
    (j : Way L ((b.room i).to m) (w ∘ m) v)
    (x : (freePoint s d w₀).D) (z₀ : TermAt L z (Name i (localNames i (M.to m))))
    (g : Guard.Outer.Force L i (M.to m) (a.to m) (π ∘ m) ((b.to m).entry v)
      (localCode i (M.to m) c (cons z (cons (x.val ∘ m) Fin.elim0)))) :
    At ((freePoint s d w₀).after r v₀)
      (cons ⟨z,z₀⟩ (cons (send (ReflectionStep.Step.along (freePoint s d w₀) r v₀ j) x) Fin.elim0))
      (Bounded.formula c) := by
  have t := (DomainTests.wordMatrix (d.pull r) c (params (M := M.to m) (x.property.pull r) z₀) v₀).mp g
  apply (matrixAt blank _ _ c).mpr
  unfold reads test
  rw [valuesCons,valuesCons]
  have e : values ((freePoint s d w₀).after r v₀) Fin.elim0 =
      (Fin.elim0 : Fin 0 → Obj Y) := funext fun k => Fin.elim0 k
  rw [e]
  exact t

end

section
def Attempt (c : Code 2) (u : Point) : Prop :=
  ∀ x : u.D, (∀ {t : Point} (r : ReflectionStep.Step u t) (z : t.D),
    At t (cons z (cons (send r x) Fin.elim0)) (Bounded.formula c) → t.endAt) → u.endAt

theorem atWord (f : Admit i c) : Attempt c (freePoint s d w₀) := by
  intro x n
  refine answer f d.positions w₀ x.property ?_
  intro Y L m z t r t₀ j z₀ h
  exact n (.along _ r t₀ j) ⟨z,z₀⟩ (cellAt s d w₀ r t₀ j x z₀ h)

theorem allWords (f : Admit i c) {v : Point} (r : ReflectionStep.Step (freePoint s d w₀) v) :
    Attempt c v := by
  refine single r (fun t _ => Attempt c t) ?_
  intro Y L m t u t₀ _
  rw [freeMove s d w₀ u t₀]
  exact atWord (s.pull u) (d.pull u) t₀ f

end

end

section
open IIR.Beth

theorem onPoint {p : Point} (e : ∀ {v}, ReflectionStep.Step p v → Attempt c v) :
    At p Fin.elim0 (.all (.ex (Bounded.formula c))) := by
  intro u r x v k h
  refine e (.comp r k) (send k x) ?_
  intro t g z q
  refine Frame.Truth.clash (P := localDiagram.val (Bounded.formula c)) (h g z) ?_
  erw [Frame.insert,Frame.insert]
  have emp (ρ : frame.Env 0 t) : ρ = Fin.elim0 := funext fun j => Fin.elim0 j
  erw [emp (frame.move g (frame.move k (frame.move r Fin.elim0)))]
  exact q

theorem finish {p : Point} (hc : Bounded.formula c = SetLogic.Increment.cell SetLogic.ext)
    (e : ∀ {v}, ReflectionStep.Step p v → Attempt c v) : coversMembers p := by
  have g : IIR.Thin.ax 1 = .all (.ex (Bounded.formula c)) := by rw [hc]; rfl
  unfold coversMembers
  rw [g]
  apply onPoint
  exact @e

theorem words [BottomRoom] [AddressClosure.Walk i]
    (hc : Bounded.formula c = SetLogic.Increment.cell SetLogic.ext) (f : Admit i c) :
    AtWordRooms i coversMembers := by
  intro X E M s a π G b w d w₀
  exact finish hc (fun r => allWords s d w₀ f r)

theorem deliver [BottomRoom] [Annotated.Layered.Zero.Up i] [WithComputation]
    (hc : Bounded.formula c = SetLogic.Increment.cell SetLogic.ext) (f : Admit i c) :
    remaining (i:=i) coversMembers := by
  letI : AddressClosure.Walk i := freeSteps
  exact words hc f

end

end Admit
end Annotated.Layered.Mahlo.VTree.ReflectionStep
