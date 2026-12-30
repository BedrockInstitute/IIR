import IIR.Collection.Part08

set_option autoImplicit false

section
/-! 有界全称的一项回答不依赖第二个名字。保留统一问答中使用的类型与计算律。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

def again (f : Obj X) := abs (simple (act (next f) Prod.snd))

theorem againAt (s : View E i i M N π) (b : Form E I j)
    (g : TermAt E f (line I (localNames i M))) :
    TermAt E (again f) (line I (queries i M)) :=
  let A := (localWords s.source).namesTy
  funLam b (queryType s.source) (ignoreAt ((read s).namesTy.wk b.drop) (A.wk b.drop)
    (use (b.wk b.drop) (A.wk b.drop) (g.pull b.drop) b.var))

theorem againBeta (s : View E i i M N π) (b : Form E I j)
    (g : TermAt E f (line I (localNames i M))) (x₀ : TermAt E x I)
    (y₀ : TermAt E y (candidates i M)) :
    EqAt E (act (act (again f) x) y) (act f x) (localNames i M) := by
  let A := (localWords s.source).namesTy
  let B := (read s).namesTy
  let u := ignoreAt (B.wk b.drop) (A.wk b.drop)
    (use (b.wk b.drop) (A.wk b.drop) (g.pull b.drop) b.var)
  let k := Script.beta b ((queryType s.source).wk b.drop) u x₀
  let l := applyEq B (A.wk B.drop) k y₀ y₀.same
  exact l.thenEq (Script.beta B (A.wk B.drop) ((use b A g x₀).pull B.drop) y₀)

def Each (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (p : World X) (I f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (I ∘ m) →
    Force L i (M.to m) (a.to m) (π ∘ m) (p.to m) (act (f ∘ m) x)

theorem Each.answers (z : Each E i M a π p I f)
    (s : Valid E i M a π p) (b : Form E I j) (g : TermAt E f (line I (localNames i M))) :
    All E i M a π p I (again f) := by
  intro Y L m q σ x r v h x₀ n₀
  let V := s.view.pull r
  let A := (localWords V.source).namesTy
  let B := (read V).namesTy
  let y₀ := emptyAt A
  let t := againAt V (b.wk r) (g.pull r)
  apply n₀ (.refl _) v v.self y₀
  apply rewriteForce v (use (b.wk r) A (g.pull r) x₀)
    (use B A (use (b.wk r) (queryType V.source) t x₀) y₀)
    (againBeta V (b.wk r) (g.pull r) x₀ y₀).rev
  exact h.force (s.pull r) v (z r x₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 拒绝一项且拒绝原名单，就拒绝把该项加到原名单的每个答复上的合题。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

def marked (i : Nat) (M : Room X) (f g : Obj X) := extended i M (again f) g

theorem markMove (i : Nat) (M : Room X) (f g : Obj X) (m : Y → X) :
    marked i M f g ∘ m = marked i (M.to m) (f ∘ m) (g ∘ m) := rfl

theorem markAt (s : View E i i M N π) (b : Form E I j)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M)) :
    TermAt E (marked i M f g) (line I (queries i M)) :=
  extendedAt s b (againAt s b v) h

theorem lost (s : View E i i M N π) (b : Form E I j)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : Ready E i (candidates i M) y) (w₀ : Here E N w)
    (z : Has E (Place.no N (meaning i M N π (act f x))) w)
    (r : Has E (reject i M N π (candidates i M) g y) w) :
    Has E (reject i M N π (candidates i M) (act (marked i M f g) x) y) w := by
  let a₀ := (read s).namesTy
  let t := use b (queryType s.source) (markAt s b v h) x₀
  refine Registering.introduce s a₀ t y₀ w₀ ?_
  intro Y L m l q l₀
  let U := s.pull q
  let c := (localWords U.source).namesTy
  let d := (read U).namesTy
  let j₀ := itemAt d (y₀.pull q) l₀
  let k := againAt U (b.wk q) (v.pull q)
  let a₁ := use (b.wk q) (queryType U.source) k (x₀.pull q)
  rw [actMove,markMove]
  apply (extendedRefusal U (b.wk q) k (h.pull q) (x₀.pull q) j₀ (w₀.pull q)).mpr
  have o : Has L (Place.no N (meaning i M N π (act f x)) ∘ m) (w ∘ m) := z.pull q
  rw [noMove,meaningMove,actMove] at o
  have t₁ : Has L (reject i M N π (candidates i M) g y ∘ m) (w ∘ m) := r.pull q
  rw [moveReject] at t₁
  exact ⟨(Registering.change U (use d c a₁ j₀) (use (b.wk q) c (v.pull q) (x₀.pull q))
    (againBeta U (b.wk q) (v.pull q) (x₀.pull q) j₀) (w₀.pull q)).mpr o,
    Registering.take U d (h.pull q) (y₀.pull q) (w₀.pull q) t₁ l₀⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end
