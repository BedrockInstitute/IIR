import IIR.Reflection.Part10

set_option autoImplicit false

section
/-! 同一名字的两条解释共用本层覆盖。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
variable {σ : Place.Row X}

theorem twinsAt (u : View E i i M N π) (v : View E i i M N σ)
    (p : Survey.Parallel E M N π σ) (x₀ : TermAt E x (localNames i M))
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
      TermAt L a (Ix i (family i M.pt) x ∘ m) →
      comparing i M N π σ L m (below i (family i (M.to m).pt) (x ∘ m) a)) :
    comparing i M N π σ E id x := by
  constructor
  refine connect (along u) (along v) (View.idAt u.target) x₀
    (twinLights u v p x₀) ⟨size (famTy u.source.points) x₀,?_⟩
    (u.target.coverList (issued (along u) x₀))
  intro Y L m a r h
  rw [hiMove,hiMove,valueMove,valueMove]
  exact (b r h).holds

end Mahlo.VTree.Guard

end IIR

end

section
/-! 逐点互达的两条投影使任意局部守卫公式的读数等价。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
variable {σ : Place.Row X}

theorem parallelMeaning (u : View E i i M N π) (v : View E i i M N σ)
    (p : Survey.Parallel E M N π σ) (x₀ : TermAt E x (localNames i M)) :
    Equivalent E N (meaning i M N π x) (meaning i M N σ x) := by
  let l := famTy u.source.points
  have c : Say (names l).bind (i+1) (asks (comparing i M N π σ)) :=
    comparison (u.pull (names l).drop) (v.pull (names l).drop) (names l).var
  have e : comparing i M N π σ E id x := by
    refine infer (T := comparing i M N π σ) l c x₀ ?_
    intro Y L m y r y₀ b
    exact twinsAt (u.pull r) (v.pull r) (p.pull r) y₀ b
  exact directEq u.target e.holds

end Mahlo.VTree.Guard

end IIR

end

section
/-! 先把投影写成原对象函数，再沿逐点互达复原任意旧投影。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
variable {σ τ : Place.Row X} {R : Room X}

theorem onParallel (u : View E i i M N π) (v : View E i i N R σ)
    (t : View E i i N R τ) (h : Survey.Parallel E N R σ τ)
    (x₀ : TermAt E x (localNames i M))
    (e : Kept E N R σ i i (meaning i M N π x) (meaning i M R (Place.raw σ π) x)) :
    Kept E N R τ i i (meaning i M N π x) (meaning i M R (Place.raw τ π) x) := by
  let y := u.compose t
  have b := parallelMeaning (u.compose v) y (h.aim u v.maps t.maps) x₀
  have a := parallelRow v t h e.before
  refine ⟨e.before,fixed (along y) x₀,?_⟩
  intro Y L m w r w₀
  exact (a r w₀).symm.trans ((e.agrees r w₀).trans (b r w₀))

open Survey
theorem uncode {a d : Field X} (u : View E i i M a.room π)
    (v : Projection E i a d σ) (x₀ : TermAt E x (localNames i M))
    (e : Kept E a.room d.room (eval (graph σ)) i i (meaning i M a.room π x)
      (meaning i M d.room (Place.raw (eval (graph σ)) π) x)) :
    Kept E a.room d.room σ i i (meaning i M a.room π x)
      (meaning i M d.room (Place.raw σ π) x) := by
  let w := v.asLink.obeys.view
  let p := eqPass v.src.site w.maps v.view.maps (expandGraph v.src.site v.dst.site v.view.maps)
  exact onParallel u w v.view p x₀ e

end Mahlo.VTree.Guard

end IIR

end

section
/-! 在登记之前固定守卫。对任何传递这张小表的后续投影，原公式与新读法相符。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Survey

theorem register (u : View E i i M N π) (x₀ : TermAt E x (localNames i M)) :
    ∃ c : Cases X, Registry E i N c ∧ Founded E N c ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y},
      Arrow L E m → Ground L i d → View L i i (N.to m) d.room σ →
      Carry L d.room (c.to m) d.cases σ →
      Kept L (N.to m) d.room σ i i
        (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m))
        (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (x ∘ m)) := by
  obtain ⟨z,t,h⟩ := support u x₀
  let j := order u.target t
  refine ⟨tests i N z,j.quoted,j.dense,?_⟩
  intro Y L m d σ r g v k
  let p : Projection L i ((stage i N z).to m) d σ := ⟨j.pull r,g.toInOrder,v,k⟩
  exact uncode (u.pull r) p (x₀.pull r) (h r g p.asLink)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 开映射允许把任意一张已知稠密的小表复写到后继，
    因而每个实际守卫在对应点的正答都可沿开映射重读。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Guard
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

theorem OpenMap.adopt {c : Cases X} (p₀ : OpenMap E i M N π)
    (d₀ : MarkedRoom E i N) (k : Registry E i M c) (l : Founded E M c) :
    ∃ r, Ground E i ⟨N,r⟩ ∧ Carry E N c r π := by
  have b₀ : Bank E i N (liftCases c π) := by
    refine ⟨p₀.target,⟨k.bearing,fun u v w => k.prices u v (p₀.maps u w)⟩,?_⟩
    intro Y L m j x u j₀ x₀ h
    exact p₀.finish u x₀ (l u j₀ (p₀.maps u x₀)
      ((p₀.pull u).deny ((k.pull u).fits j₀) x₀ h))
  obtain ⟨r,h,t₀,s⟩ := b₀.signed
  refine ⟨_,⟨h.order,d₀,t₀⟩,?_⟩
  intro Y L m j u j₀
  obtain ⟨g,v,z⟩ := s u j₀
  exact ⟨_,v,fun j w => z j w⟩

theorem OpenMap.keeps (p₀ : OpenMap E i M N π) (d₀ : MarkedRoom E i N)
    (u₀ : View E i i S M σ) (t₀ : TermAt E t (localNames i S)) :
    Kept E M N π i i (Guard.meaning i S M σ t) (Guard.meaning i S N (Place.raw π σ) t) := by
  obtain ⟨c,k,l,d⟩ := Guard.register u₀ t₀
  obtain ⟨r,v,w⟩ := p₀.adopt d₀ k l
  exact d (Arrow.refl _) v p₀.toView w

theorem OpenMap.lifts (p₀ : OpenMap E i M N π) (d₀ : MarkedRoom E i N)
    (u₀ : View E i i S M σ) (v₀ : View E i i S N τ)
    (k : Parallel E S N τ (Place.raw π σ)) (t₀ : TermAt E t (localNames i S))
    (w₀ : Here E N w) (h : Has E (Guard.meaning i S M σ t) (atW π w)) :
    Has E (Guard.meaning i S N τ t) w := by
  let z := (p₀.keeps d₀ u₀ t₀).liftAt p₀.toView w₀ h
  exact (Guard.parallelMeaning v₀ (u₀.compose p₀.toView) k t₀ (Arrow.refl _) w₀).mpr z

end Survey
end Place

end IIR.Mahlo

end

section
/-! 向任意小场投影重读一张菜单的拒绝。每一项可以换成
    判断相等的旧项，不对菜单中的候选作离散性假设。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Guard
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Registering
open Menu

def tests (i : Nat) (M N : Room X) (π : Row X) :=
  Guard.values i (family i M.pt) N (forwards N π (words M))

def question (i : Nat) (M : Room X) (A : Obj X) :=
  line A (localNames i M)

def survey (i : Nat) (M N : Room X) (π : Row X) (A f p : Obj X) :=
  hi (hi (tests i M N π) f) (guardAt i A p)

def reject (i : Nat) (M N : Room X) (π : Row X) (A f p : Obj X) :=
  Place.gather (classOf i A p) (denied N (survey i M N π A f p))

theorem moveTests (i : Nat) (M N : Room X) (π : Row X) (m : Y → X) :
    tests i M N π ∘ m = tests i (M.to m) (N.to m) (π ∘ m) := by
  unfold tests
  rw [Guard.valueMove]
  rfl

theorem moveSurvey (i : Nat) (M N : Room X) (π : Row X) (A f p : Obj X) (m : Y → X) :
    survey i M N π A f p ∘ m =
      survey i (M.to m) (N.to m) (π ∘ m) (A ∘ m) (f ∘ m) (p ∘ m) := by
  unfold survey
  rw [Guard.hiMove,Guard.hiMove,moveTests]
  rfl

theorem moveReject (i : Nat) (M N : Room X) (π : Row X) (A f p : Obj X) (m : Y → X) :
    reject i M N π A f p ∘ m =
      reject i (M.to m) (N.to m) (π ∘ m) (A ∘ m) (f ∘ m) (p ∘ m) := by
  unfold reject
  rw [← moveSurvey]
  rfl

variable (b₀ : View E i i M N π) (k : Form E A (i+1)) (r : TermAt E f (question i M A))
  (s : Ready E i A p)
include b₀ k r s

theorem whole : Batch E N i i (classOf i A p) (survey i M N π A f p) :=
  ⟨arity k s,fun j v₀ => (Guard.read b₀).light j
    (use (k.wk j) ((Guard.read b₀).syntaxTy.wk j) (r.pull j)
      (itemAt (k.wk j) (s.pull j) v₀))⟩

theorem negativeRows : Batch E N i i (classOf i A p) (denied N (survey i M N π A f p)) := by
  have l := (whole b₀ k r s).stops b₀.target
  rw [Nat.max_self] at l
  exact l

theorem valid : Fixed E N i (reject i M N π A f p) := by
  have l := (negativeRows b₀ k r s).valid b₀.target
  rw [Nat.max_self] at l
  exact l

theorem take (w₀ : Here E N w) (v : Has E (reject i M N π A f p) w)
    (x₀ : TermAt E x (classOf i A p)) :
    Has E (Place.no N (Guard.meaning i M N π (act f (item i A p x)))) w :=
  (negativeRows b₀ k r s).apply w₀ v x₀

theorem introduce (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
      Arrow L E m → TermAt L x (classOf i A p ∘ m) →
      Has L (Place.no (N.to m) (Guard.meaning i (M.to m) (N.to m) (π ∘ m)
        (act (f ∘ m) (item i (A ∘ m) (p ∘ m) x)))) (w ∘ m)) :
    Has E (reject i M N π A f p) w := by
  refine (negativeRows b₀ k r s).bring w₀ ?_
  intro Y L m x j x₀
  change Has L (Place.no (N.to m) (Place.right (survey i M N π A f p ∘ m) x)) _
  rw [moveSurvey]
  exact h j x₀

end Registering
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐项沿候选的判断等式转移拒绝，再沿开放投影与互达的
    原场位置重读。整个较大菜单的拒绝足以支付实际选择过的每一项。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Guard
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Registering
open Menu

theorem change (k : View E i i M N σ)
    (h : TermAt E x (localNames i M)) (q₀ : TermAt E y (localNames i M))
    (u : EqAt E x y (localNames i M)) (v₀ : Here E N w) :
    Has E (Place.no N (Guard.meaning i M N σ x)) w ↔
    Has E (Place.no N (Guard.meaning i M N σ y)) w := by
  let z := Guard.read k
  refine k.target.exchange (z.light (Arrow.refl _) h).typed
    (z.light (Arrow.refl _) q₀).typed v₀ ?_
  intro Y L m v r v₁
  let e₀ := (z.pull r).guardEq (h.pull r) (q₀.pull r) (u.pull r) v₁
  exact ⟨fun l => l.byEq e₀,fun l => l.byEq e₀.rev⟩

theorem lift (q₀ : View E i i S M σ) (p₀ : OpenMap E i M N π)
    (d₀ : MarkedRoom E i N)
    (t₀ : View E i i S N τ) (h : Parallel E S N τ (Place.raw π σ))
    (r : TermAt E x (localNames i S)) (w₀ : Here E N w)
    (v : Has E (Place.no M (Guard.meaning i S M σ x)) (atW π w)) :
    Has E (Place.no N (Guard.meaning i S N τ x)) w := by
  let a₀ := Guard.litAlong q₀
  let g := Guard.negateAt (Guard.along q₀).syntaxTy a₀.typed r
  let t := (Guard.negative (Guard.along q₀) a₀ r (p₀.maps (Arrow.refl _) w₀)).mpr v
  exact (Guard.negative (Guard.along t₀) (Guard.litAlong t₀) r w₀).mp
    (p₀.lifts d₀ q₀ t₀ h g w₀ t)

theorem prior (b₀ : View E i i S M σ)
    (k : Form E A (i+1)) (r : TermAt E f (question i S A))
    (s : Ready E i A p) (u : Ready E i A q) (incl : Includes E i A p q)
    (w₀ : Here E M w) (v : Has E (reject i S M σ A f q) w)
    (x₀ : TermAt E x (classOf i A p)) :
    Has E (Place.no M (Guard.meaning i S M σ (act f (item i A p x)))) w := by
  obtain ⟨y,y₀,h⟩ := incl (Arrow.refl _) x₀
  let l := (Guard.read b₀).syntaxTy
  exact (change b₀ (use k l r (itemAt k s x₀)) (use k l r (itemAt k u y₀))
    (arrowEq k l r.same (itemAt k s x₀) h) w₀).mpr (take b₀ k r u w₀ v y₀)

theorem restrictMenu (s₀ : View E i i S M σ)
    (p₀ : OpenMap E i M N π) (d₀ : MarkedRoom E i N)
    (t₀ : View E i i S N τ) (h : Parallel E S N τ (Place.raw π σ))
    (k : Form E A (i+1)) (r : TermAt E f (question i S A))
    (s : Ready E i A p) (u : Ready E i A q) (incl : Includes E i A p q)
    (w₀ : Here E N w) (v : Has E (reject i S M σ A f q) (atW π w)) :
    Has E (reject i S N τ A f p) w := by
  refine introduce t₀ k r s w₀ ?_
  intro Z K n z e₀ z₀
  have c := v.pull e₀
  change Has K (reject i S M σ A f q ∘ n) _ at c
  rw [moveReject] at c
  let vx := prior (s₀.pull e₀) (k.wk e₀) (r.pull e₀) (s.pull e₀) (u.pull e₀)
    (incl.pull e₀) (p₀.maps e₀ (w₀.pull e₀)) c z₀
  let b := use (k.wk e₀) ((Guard.read t₀).syntaxTy.wk e₀) (r.pull e₀)
    (itemAt (k.wk e₀) (s.pull e₀) z₀)
  exact lift (s₀.pull e₀) (p₀.pull e₀) (d₀.pull e₀)
    (t₀.pull e₀) (h.pull e₀) b (w₀.pull e₀) vx

end Registering
end Survey
end Place

end IIR.Mahlo

end

section
/-! 使 MHZ 的开放回读条件成为原对象判断中的定理。
    每个任务可问不同的实际公式，母场还可保留到另一基座的投影。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Guard
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Registering
open Menu

def checks (i : Nat) (S : Room X) (π : Row X) (A f : Obj X) : Refusals X :=
  fun m d σ p => reject i (S.to m) d.room (Place.raw σ (π ∘ m)) (A ∘ m) (f ∘ m) p

def submit (i : Nat) (S : Room X) (π : Row X) (H : Row X) (A f : Obj X) : Review X :=
  resolve H (checks i S π A f)

theorem basis (s : View E i i S a.room π) (k : Form E A (i+1))
    (h : TermAt E f (question i S A)) :
    Recoverable E i a A (checks i S π A f) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro Y L m b l q r _ p q₀
    exact (valid ((s.pull r).compose p.view) (k.wk r) (h.pull r) q₀).typed
  · intro Y Z m b l q n
    exact (moveReject i (S.to m) b.room (Place.raw l (π ∘ m)) (A ∘ m) (f ∘ m) q n).symm
  · intro Y L m b l q r _ p q₀
    exact (valid ((s.pull r).compose p.view) (k.wk r) (h.pull r) q₀).move
  · intro Y L m b d θ ρ η q p u r _ v q₀ d₀ o j v₁ p₀ inc u₀
    let b₀ := s.pull r
    have cp : MapTo L (a.room.to m) d.room (Place.raw ρ θ) :=
      fun t z => v.view.maps t (o.maps t z)
    exact restrictMenu (b₀.compose v.view) o d₀.name (b₀.compose j.view)
      (v₁.aim b₀ j.view.maps cp) (k.wk r) (h.pull r) p₀ q₀ inc u₀

def jobs (i : Nat) (S : Room X) (π : Row X) (A f : Obj X) : Lists X :=
  fun m u d σ q => reject i (S.to m) d.room (Place.raw σ (π ∘ m))
    (A ∘ m) (act (f ∘ m) u) q

def assignments (i : Nat) (S : Room X) (π : Row X) (G : Grid X) (A f : Obj X) : Rate X :=
  posting G (jobs i S π A f)

theorem askAt (s : View E i i S a.room π) (k : Form E A (i+1)) (z : InOrder E i a)
    (h : TermAt E f (question i S A)) (u : Fits E a.room i H) :
    Say E (i+1) (due i a A (submit i S π H A f)) :=
  canResolve z k u (basis s k h).toHandles

theorem payable (s : View E i i S a.room π) (k : Form E A (i+1)) (t₀ : Form E I i)
    (h : TermAt E f (line I (question i S A)))
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
      Arrow L E m → TermAt L j (I ∘ m) → Fits L (a.room.to m) i (right (G ∘ m) j) ∧
        Travels L (a.room.to m) (right (G ∘ m) j)) :
    Payable E i a A I G (jobs i S π A f) := by
  constructor
  intro Y L m j r j₀
  let b := (funSpace k (names (famTy s.source.points))).level (Nat.max_self _)
  have g : TermAt L (act (f ∘ m) j) (question i (S.to m) (A ∘ m)) :=
    use (t₀.wk r) (b.wk r) (h.pull r) j₀
  refine ⟨(u r j₀).1,(u r j₀).2,?_⟩
  change Recoverable L i (a.to m) (A ∘ m)
    (checks i (S.to m) (π ∘ m) (A ∘ m) (act (f ∘ m) j))
  exact basis (a:=a.to m) (s.pull r) (k.wk r) g

end Registering
end Survey
end Place

end IIR.Mahlo

end

section
/-! 原语法允许逐个开放地询问公式。付出的共同小菜单在同一扩张中
    回应所有指标，且以新投影和该指标上的原公式重读。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Guard
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Registering
open Menu

def Questions (E : Base X) (i : Nat) (a : Field X) (I : Obj X) (G : Grid X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) → Fits L (a.room.to m) i (right (G ∘ m) j) ∧
      Travels L (a.room.to m) (right (G ∘ m) j)

def Covered (E : Base X) (i : Nat) (a : Field X) (S : Room X) (π : Row X)
    (I : Obj X) (G : Grid X) (A f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
    due i (a.to m) (A ∘ m) (submit i (S.to m) (π ∘ m) (right (G ∘ m) j)
      (A ∘ m) (act (f ∘ m) j)) L id

def Settled (E : Base X) (i : Nat) (d : Field X) (S : Room X) (π σ : Row X)
    (I : Obj X) (G : Grid X) (A f q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
    bought i (d.to m) (submit i (S.to m) (π ∘ m) (right (G ∘ m) j)
      (A ∘ m) (act (f ∘ m) j)) (σ ∘ m) (q ∘ m) L id

theorem combine (z : Ground E i a) (u : View E i i S a.room π)
    (k : Form E A (i+1)) (t₀ : Form E I i) (h : TermAt E f (line I (question i S A)))
    (c : Questions E i a I G) (p : Covered E i a S π I G A f) :
    ∃ d σ τ q, Ground E i d ∧ Enlarges E i a d σ τ ∧
      Ready E i A q ∧ Settled E i d S π σ I G A f q := by
  have s : Team E i a A I (assignments i S π G A f) := fun j y₀ => p j y₀
  obtain ⟨d,ρ,α,w,d₀,k₀,g,q⟩ := batch z t₀ k s (payable u k t₀ h c).reusable
  exact ⟨d,ρ,α,w,d₀,k₀,g,fun j y₀ => q j y₀⟩

end Registering
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内部有限前缀取标号 W。空头不取指标，追加时同时有一个实指标和一个旧前缀。 -/
namespace IIR.Mahlo
open Write Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

def labels (i : Nat) (I : Obj X) : Obj X := either i I (hold (unit i))
def width (i : Nat) : Obj X := either i (hold (unit i)) (void i)
def slot (i : Nat) (I : Obj X) := coproduct i I (hold (unit i))
def make (i : Nat) (I a b : Obj X) : Obj X := fun r =>
  (sum 0 i (hold Write.bool) (labels i I) r).pair (a r) (b r)
def mark (i : Nat) (I x : Obj X) : Obj X := fun r =>
  (sum 0 i (hold Write.bool) (labels i I) r).fst (x r)
def entry (i : Nat) (I x : Obj X) : Obj X := fun r =>
  (sum 0 i (hold Write.bool) (labels i I) r).snd (x r)
def arity (i : Nat) (I : Obj X) :=
  abs (act (width i) (mark i (next I) Prod.snd))
def list (i : Nat) (I : Obj X) := treeOf i (slot i I) (arity i I)

theorem widthAt (E : Base X) (i : Nat) : TermAt E (width i) (family i (hold Write.bool)) :=
  IIR.Mahlo.branchType (one E i) (voidType E i)

variable (h : Form E I i)
include h
theorem labelsAt : TermAt E (labels i I) (family i (hold Write.bool)) :=
  IIR.Mahlo.branchType h (one E i)
theorem slotAt : Form E (slot i I) i := coprodWell h (one E i)
theorem makeAt (p : TermAt E a (hold Write.bool)) (q : TermAt E b (act (labels i I) a)) :
    TermAt E (make i I a b) (slot i I) :=
  pack (bit E) (labelsAt h) p q
theorem markAt (p : TermAt E x (slot i I)) : TermAt E (mark i I x) (hold Write.bool) :=
  proj₁ (bit E) (labelsAt h) p
theorem entryAt (p : TermAt E x (slot i I)) : TermAt E (entry i I x) (act (labels i I) (mark i I x)) :=
  proj₂ (bit E) (labelsAt h) p
theorem edgeAt (p : TermAt E x (slot i I)) : Form E (act (width i) (mark i I x)) i :=
  mapType (bit E) (widthAt E i) (markAt h p)

theorem plan : Grove.FamilyOf E i (slot i I) (arity i I) :=
  ⟨slotAt h,chooseType (slotAt h) (edgeAt (h.wk (slotAt h).drop) (slotAt h).var)⟩
theorem listAt : Form E (list i I) i := (plan h).tree

theorem lower (p : TermAt E x (slot i I)) :
    Same E (act (arity i I) x) (act (width i) (mark i I x)) i :=
  letType (slotAt h) (edgeAt (h.wk (slotAt h).drop) (slotAt h).var) p

theorem release (p : TermAt E a (hold Write.bool)) (q : TermAt E b (act (labels i I) a)) :
    Same E (act (arity i I) (make i I a b)) (act (width i) a) i :=
  (lower h (makeAt h p q)).thenEq (imageSame (bit E) (widthAt E i)
    (markAt h (makeAt h p q)) (firstBeta (bit E) (labelsAt h) p q))

end Trails

end IIR.Mahlo

end

section
/-! 每个列表的两条真实输入。空头不要求 I 有元素，允许任意开放代换。 -/
namespace IIR.Mahlo
open Write Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

def blank (i : Nat) (I : Obj X) := make i I (Place.side false) (hold (star i))
def index (i : Nat) (I x : Obj X) := make i I (Place.side true) x
def nil (i : Nat) (I : Obj X) :=
  Grove.sup i (slot i I) (arity i I) (blank i I) (trivialize i i (list i I))
def cons (i : Nat) (I p x : Obj X) :=
  Grove.sup i (slot i I) (arity i I) (index i I x) (simple p)

variable (h : Form E I i)
include h
theorem noEntry : TermAt E (hold (star i)) (act (labels i I) (Place.side false)) :=
  (Script.sole E i).conv (chooseSide h (one E i) false).rev
theorem addEntry (x₀ : TermAt E x I) : TermAt E x (act (labels i I) (Place.side true)) :=
  x₀.conv (chooseSide h (one E i) true).rev
theorem blankAt : TermAt E (blank i I) (slot i I) :=
  makeAt h (falseBit E) (noEntry h)
theorem indexAt (x₀ : TermAt E x I) : TermAt E (index i I x) (slot i I) :=
  makeAt h (trueBit E) (addEntry h x₀)
theorem noWidth : Same E (act (arity i I) (blank i I)) (void i) i :=
  (release h (falseBit E) (noEntry h)).thenEq (chooseSide (one E i) (voidType E i) false)
theorem atWidth (x₀ : TermAt E x I) : Same E (act (arity i I) (index i I x)) (hold (unit i)) i :=
  (release h (trueBit E) (addEntry h x₀)).thenEq (chooseSide (one E i) (voidType E i) true)
theorem abortAt : TermAt E (trivialize i i (list i I))
    (Grove.branch i (slot i I) (arity i I) (blank i I)) :=
  (trivializeAt i (listAt h)).conv (funEq (voidType E i) (noWidth h).rev (listAt h).same)

theorem emptyAt : TermAt E (nil i I) (list i I) := (plan h).cons (blankAt h) (abortAt h)

theorem priorAt (x₀ : TermAt E x I) (a₀ : TermAt E a (list i I)) :
    TermAt E (simple a) (Grove.branch i (slot i I) (arity i I) (index i I x)) := by
  let p := (plan h).field (indexAt h x₀)
  exact funLam p (listAt h) (a₀.pull p.drop)

theorem consAt (a₀ : TermAt E a (list i I)) (x₀ : TermAt E x I) :
    TermAt E (cons i I a x) (list i I) :=
  (plan h).cons (indexAt h x₀) (priorAt h x₀ a₀)

end Trails

end IIR.Mahlo

end

section
/-! 在两种标号的变域中判读节点。逐项证明依赖布尔消去与两项投影的判断计算。 -/
namespace IIR.Mahlo
open Write Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

def rest (i : Nat) (T b : Obj X) := line (line (act (width i) b) T) T
def clause (i : Nat) (I T b : Obj X) := line (act (labels i I) b) (rest i T b)
def policy (i : Nat) (I T : Obj X) := clause i (next I) (next T) Prod.snd
def ceiling (i j : Nat) := max i (max (max i j) j)
def chooseRule (i j : Nat) (I T f g b : Obj X) : Obj X := fun q =>
  Script.choose (ceiling i j) (abs (policy i I T) q) (f q) (g q) (b q)
def visit (i j : Nat) (I T f g x : Obj X) :=
  act (chooseRule i j I T f g (mark i I x)) (entry i I x)

variable (h : Form E I i) (c : Form E T j)
include c
theorem tailType (p : TermAt E b (hold Write.bool)) :
    Form E (rest i T b) (max (max i j) j) :=
  funSpace (funSpace (mapType (bit E) (widthAt E i) p) c) c

include h
theorem clauseType (p : TermAt E b (hold Write.bool)) :
    Form E (clause i I T b) (ceiling i j) :=
  funSpace (mapType (bit E) (labelsAt h) p) (tailType c p)

theorem policyType : Form (bit E).bind (policy i I T) (ceiling i j) :=
  clauseType (h.wk (bit E).drop) (c.wk (bit E).drop) (bit E).var

variable (p : TermAt E f (clause i I T (Place.side true)))
  (q : TermAt E g (clause i I T (Place.side false)))
include p q

theorem chooseAt (b₀ : TermAt E b (hold Write.bool)) :
    TermAt E (chooseRule i j I T f g b) (clause i I T b) := by
  let o := bit E
  let d := policyType h c
  exact (byBit (chooseType o d) (p.conv (letType o d (trueBit E)).rev)
    (q.conv (letType o d (falseBit E)).rev) b₀).conv (letType o d b₀)

theorem chooseBeta (r : Bool) :
    EqAt E (chooseRule i j I T f g (Place.side r)) (if r then f else g)
      (clause i I T (Place.side r)) := by
  let o := bit E
  let d := policyType h c
  let v := chooseType o d
  let n := p.conv (letType o d (trueBit E)).rev
  let l := q.conv (letType o d (falseBit E)).rev
  cases r
  · exact ((((bitLaw E (ceiling i j) false).arg v).arg n).arg l).eq.conv (letType o d (falseBit E))
  · exact ((((bitLaw E (ceiling i j) true).arg v).arg n).arg l).eq.conv (letType o d (trueBit E))

theorem visitAt (x₀ : TermAt E x (slot i I)) :
    TermAt E (visit i j I T f g x) (rest i T (mark i I x)) := by
  let b₀ := markAt h x₀
  exact use (mapType (bit E) (labelsAt h) b₀) (tailType c b₀) (chooseAt h c p q b₀) (entryAt h x₀)

theorem visitBeta (r : Bool) (a₀ : TermAt E a (act (labels i I) (Place.side r))) :
    EqAt E (visit i j I T f g (make i I (Place.side r) a)) (act (if r then f else g) a)
      (rest i T (Place.side r)) := by
  let o := bit E
  let h₀ := labelsAt h
  let b₀ := sideAt E r
  let x₀ := makeAt h b₀ a₀
  let d₀ := markAt h x₀
  let y₀ := firstBeta o h₀ b₀ a₀
  let e := sameBody o (policyType h c)
    (chooseAt (h.wk o.drop) (c.wk o.drop) (p.pull o.drop) (q.pull o.drop) o.var)
    b₀ d₀ y₀.rev
  let u₀ := (entryAt h x₀).conv (imageSame o h₀ d₀ y₀)
  exact arrowEq (mapType o h₀ b₀) (tailType c b₀) (e.rev.thenEq (chooseBeta h c p q r))
    u₀ (secondBeta o h₀ b₀ a₀)

end Trails

end IIR.Mahlo

end

section
/-! 解释前缀的初始值和真实转移，两条都允许任意返回层。 -/
namespace IIR.Mahlo
open Write Script
namespace Trails
open VTree Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A I F T f g z u v w x y a b t : Obj X} {m : Y → X}

def beginWith (z : Obj X) := simple (simple z)
def invoke (i : Nat) (y x k : Obj X) := app₂ y (act k (hold (star i))) x
def feed (i : Nat) (y x : Obj X) := abs (invoke i (next y) (next x) Prod.snd)
def process (i : Nat) (y : Obj X) := abs (feed i (next y) Prod.snd)

variable (h : Form E I i) (c : Form E T j)
include h c
theorem beginAt (z₀ : TermAt E z T) :
    TermAt E (beginWith z) (clause i I T (Place.side false)) := by
  let a := mapType (bit E) (labelsAt h) (falseBit E)
  let b := funSpace (mapType (bit E) (widthAt E i) (falseBit E)) c
  exact funLam a (funSpace b c) (funLam (b.wk a.drop) (c.wk a.drop)
    (z₀.pull (a.drop.comp (b.wk a.drop).drop)))

theorem beginBeta (z₀ : TermAt E z T) (t₀ : TermAt E t (line (act (width i) (Place.side false)) T)) :
    EqAt E (app₂ (beginWith z) (hold (star i)) t) z T := by
  let a := mapType (bit E) (labelsAt h) (falseBit E)
  let b := funSpace (mapType (bit E) (widthAt E i) (falseBit E)) c
  let j₀ := funLam b c (z₀.pull b.drop)
  let u := beta a ((funSpace b c).wk a.drop) (j₀.pull a.drop) (noEntry h)
  exact (arrowEq b c u t₀ t₀.same).thenEq (beta b (c.wk b.drop) (z₀.pull b.drop) t₀)

variable (y₀ : TermAt E y (line T (line I T)))
include y₀
theorem invokeAt (x₀ : TermAt E x I) (t₀ : TermAt E t (line (hold (unit i)) T)) :
    TermAt E (invoke i y x t) T :=
  use h c (use c (funSpace h c) y₀ (use (one E i) c t₀ (Script.sole _ _))) x₀

theorem feedAt (x₀ : TermAt E x I) :
    TermAt E (feed i y x) (line (line (hold (unit i)) T) T) := by
  let a := funSpace (one E i) c
  exact funLam a c (invokeAt (h.wk a.drop) (c.wk a.drop) (y₀.pull a.drop) (x₀.pull a.drop) a.var)

theorem processAt : TermAt E (process i y) (clause i I T (Place.side true)) := by
  let a := funSpace (one E i) c
  let h₀ := funLam h (funSpace a c) (feedAt (h.wk h.drop) (c.wk h.drop) (y₀.pull h.drop) h.var)
  let e : Same E (act (width i) (Place.side true)) (hold (unit i)) i :=
    chooseSide (one E i) (voidType E i) true
  have t : Same E (act (labels i I) (Place.side true)) I i := chooseSide h (one E i) true
  exact h₀.conv (funEq h t.rev (funEq a (funEq (one E i) e.rev c.same) c.same))

theorem processBeta (x₀ : TermAt E x I) (t₀ : TermAt E t (line (hold (unit i)) T)) :
    EqAt E (app₂ (process i y) x t) (invoke i y x t) T := by
  let a := funSpace (one E i) c
  let k := beta h ((funSpace a c).wk h.drop)
    (feedAt (h.wk h.drop) (c.wk h.drop) (y₀.pull h.drop) h.var) x₀
  let u := beta a (c.wk a.drop)
    (invokeAt (h.wk a.drop) (c.wk a.drop) (y₀.pull a.drop) (x₀.pull a.drop) a.var) t₀
  exact (arrowEq a c k t₀ t₀.same).thenEq u

end Trails

end IIR.Mahlo

end
