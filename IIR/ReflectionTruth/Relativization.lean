module

public import IIR.ReflectionTruth.Domains

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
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
variable {p q t : World X}
variable {c : Table X} {r : World (X × Word)}
open AddressClosure.LocalFields
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

section
/-! In the outer field, answer each registered input by a registered name from the
original list. The bounded assertion conjoins membership and the original matrix at
the same position. -/
variable [WithComputation]

theorem Interpretation.solved [Charged i] [BottomRoom] [Deep (i + 1)] [Deep i] (s : Interpretation E i M a π c G)
    (u : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) G R)
    (w₀ : Here E (c.room i) w) (x₀ : TermAt E x (candidates i M))
    (t : Force E i M a π (c.entry w) (takeSome i M (call (candidates i M) (queries i M) f x) y)) :
    Has E (solves i (i+1) (localNames i M) (c.room i) G R x (domain i M W A)) w := by
  let b := (s.positions.actual w₀).origin.source
  let l := s.lit b
  let k := House.occupants s.names l u
  let d := use s.names.namesTy (queryType b) h x₀
  refine s.useSome d y₀ w₀ t (p₀.answered x₀ k.code) ?_
  intro Y L m v z r v₀ _ z₀ o g
  let p₁ := p₀.pull r
  apply p₁.place (x₀.pull r) (k.code.pull r) v₀ z₀
  · rw [familyAlong]
    exact House.enter p₁.interpret (l.pull r) (u.pull r) z₀ v₀ o
  · exact ((q₀.replies r (x₀.pull r)).correct (.refl _) v₀ z₀).mp g

omit [WithComputation] in
theorem acceptedAtRow [Deep i] (s : Valid E i M a π p)
    (b : Form E W i) (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Ready E i (candidates i M) y) (x₀ : TermAt E x W)
    (t : Force E i M a π p (serves i M W A f y)) :
    Force E i M a π p (takeSome i M (call (candidates i M) (queries i M) f (call W (candidates i M) A x)) y) := by
  let z := rosterAt s.view b v h y₀
  let d := (read s.view).namesTy
  let e := use d (queryType s.origin.source) h (use b d v x₀)
  intro Y L m u σ r
  exact rewriteForce s (use b (localWords s.origin.source).namesTy z x₀)
    (takeAt s.view e y₀) (rosterBeta s.view b v h y₀ x₀)
    (Force.each s b z t (.refl E) x₀) r

end

section
/-! By extensional equality, extend the replies at registered addresses to all members
of the subdomain at the same position. -/
theorem sameAnswers [Deep i] [Deep j] (u : Regular E i j F N D R)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E N w) (b : Has E (similar i j F N D x y) w)
    (h : Has E (solves i j F N D R y z) w) :
    Has E (solves i j F N D R x z) w := by
  let d := u.interpret
  apply u.useChoice y₀ z₀ w₀ h (u.answered x₀ z₀)
  intro Y L m v t r v₀ k t₀ e f
  let a₁ := (d.similarAt x₀ y₀).move r (w₀.pull r) v₀ k (b.pull r)
  let d₁ := d.pull r
  exact (u.pull r).place (x₀.pull r) (z₀.pull r) v₀ t₀ e
    (u.respect r (y₀.pull r) t₀ (x₀.pull r) t₀ v₀
      (d₁.sym (x₀.pull r) (y₀.pull r) v₀ a₁) (d₁.self t₀ v₀) f)

theorem fromAddresses [Deep i] [Deep j] (u : Regular E i j F N D R)
    (v : Shows E i j F N D W (unrestricted j) A z) (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v' l : Obj Y}, Arrow L E m →
      Here L (N.to m) v' → Way L (N.to m) (w ∘ m) v' → TermAt L l (W ∘ m) →
      Has L (solves i j (F ∘ m) (N.to m) (D ∘ m) (R ∘ m) (call (W ∘ m) (Name i F ∘ m) (A ∘ m) l) (z ∘ m)) v') :
    AllSolved E i j F N D R z z w := by
  intro Y L m v' y r v₀ k y₀ e
  let d := u.interpret
  let v₁ := v.pull r
  refine v₁.casesAt (d.pull r) y₀ v₀ ((u.pull r).answered y₀ v₁.code) e ?_
  intro Z K n u' l g u₀ q l₀ _ b
  let p := r.comp g
  have o := (v.pull p).actual (d.pull p) l₀
  exact sameAnswers (u.pull p) (y₀.pull g) o (v.code.pull p) u₀ b
    (h p u₀ (d.site.chain p (w₀.pull p) (v₀.pull g) u₀ (k.pull g) q) l₀)

end

section
/-! For the original binary relation, a universal guard on the full list gives the
two-block assertion in the transitive subdomain. -/
omit [WithTrees] in
theorem Inquiry.pull (h : Inquiry E i j M a π c I f R) (r : Arrow L E m) :
    Inquiry L i j (M.to m) (a.to m) (π ∘ m) (c.to m) (I ∘ m) (f ∘ m) (R ∘ m) :=
  ⟨h.inputs.wk r,fun u => h.replies (r.comp u)⟩

omit [WithTrees] in
theorem domainMove (i : Nat) (M : Room X) (W A : Obj X) (m : Y → X) :
    domain i M W A ∘ m = domain i (M.to m) (W ∘ m) (A ∘ m) := by
  unfold domain
  rw [familyAlong,topMove]
  rfl

variable [WithComputation]

theorem Interpretation.closed [Charged i] [Deep (i + 1)] [BottomRoom] [Deep i] (s : Interpretation E i M a π c G)
    (u : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) G R)
    (w₀ : Here E (c.room i) w)
    (t : Force E i M a π (c.entry w) (serves i M W A f y)) :
    AllSolved E i (i+1) (localNames i M) (c.room i) G R (domain i M W A) (domain i M W A) w := by
  let d := s.positions.actual w₀
  let l := s.lit d.origin.source
  refine fromAddresses p₀ (House.occupants s.names l u) w₀ ?_
  intro Y L m v x r v₀ e x₀
  let k := s.pull r
  let g := k.positions.actual v₀
  let b := u.pull r
  obtain ⟨_,a₁⟩ := (k.positions.later (w₀.pull r) v₀).mp e
  have h₁ : Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry v)
      (serves i M W A f y ∘ m) :=
    fun j => a₁.force (d.pull r) g (Force.pull t r) j
  rw [servesMove] at h₁
  have z := use b.base.small k.names.namesTy b.names x₀
  rw [domainMove]
  exact k.solved b (h.pull r) (y₀.pull r) (q₀.pull r) (p₀.pull r) v₀ z
    (acceptedAtRow g b.base.small b.names (h.pull r) (y₀.typed.pull r) x₀ h₁)

end

section
/-! Registration of the parameters persists under substitution. Thus a denial covering
every transitive subdomain at every successor applies also to each table containing
those parameters. -/
omit [WithTrees] in
theorem pullInscribed (h : Inscribed E i M W A ρ) (r : Arrow L E m) :
    Inscribed L i (M.to m) (W ∘ m) (A ∘ m) (change ρ m) := by
  intro v
  obtain ⟨_,j,k⟩ := h v
  exact ⟨_,j.pull r,k.pull r⟩

end

section
/-! The assertion about the entire family persists under advance. This allows failure
of reflection at every successor to be applied to the registered replies. -/
omit [WithTrees] in
theorem Step.all (z : Step E i M a π p q σ)
    (s : Valid E i M a π p) (v : Valid E i M a π q) (h : All E i M a π p I f) :
    All E i M a π q I f := by
  intro Y L m t τ y r t₀ b
  exact h r t₀ ((z.pull r).compose b (s.pull r) (v.pull r) t₀)

end

section
/-! The demand for a transitive domain containing the parameters and giving all
internal replies to the same bounded matrix commutes with substitution. This permits
its use at any later position with a stable conclusion. -/
omit [Book] [WithTrees] in
theorem demandMove (i : Nat) (M : Room X) (c : Table X) (G : Grid X)
    (B : Code (k+2)) (ρ : Fin k → Obj X) (m : Y → X) :
    demand i M c G B ρ ∘ m =
      demand i (M.to m) (c.to m) (G ∘ m) B (change ρ m) := by
  change gather (candidates i (M.to m)) (solutions ((c.room i).to m) (candidates i (M.to m))
    (Bounded.binary i (i+1) (localNames i M) (c.room i) G B ρ ∘ m)) = _
  rw [Bounded.binaryChange]
  rfl

end

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered
