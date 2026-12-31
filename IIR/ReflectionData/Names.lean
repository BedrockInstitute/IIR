module

public import IIR.ReflectionData.Products

@[expose] public section

set_option autoImplicit false

/-! The object syntax permits individual open questions about formulas. A common small
list answers all indices in one extension. Evaluate the original formula again using
the new projection and the given index. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}
namespace AddressClosure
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
      (A ∘ m) (call (I ∘ m) (question i S A ∘ m) (f ∘ m) j)) L id

def Settled (E : Base X) (i : Nat) (d : Field X) (S : Room X) (π σ : Row X)
    (I : Obj X) (G : Grid X) (A f q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
    bought i (d.to m) (submit i (S.to m) (π ∘ m) (right (G ∘ m) j)
      (A ∘ m) (call (I ∘ m) (question i S A ∘ m) (f ∘ m) j)) (σ ∘ m) (q ∘ m) L id

variable [WithComputation]

theorem combine [Charged i] [Deep i] (z : Ground E i a) (u : View E i i S a.room π)
    (k : Form E A (i+1)) (t₀ : Form E I i) (h : TermAt E f (line I (question i S A)))
    (c : Questions E i a I G) (p : Covered E i a S π I G A f) :
    ∃ d σ τ q, Ground E i d ∧ Enlarges E i a d σ τ ∧
      Ready E i A q ∧ Settled E i d S π σ I G A f q := by
  have s : Team E i a A I (assignments i S π G I A f) := fun j y₀ => p j y₀
  obtain ⟨d,ρ,α,w,d₀,k₀,g,q⟩ := batch z t₀ k s (payable u k t₀ h c).reusable
  exact ⟨d,ρ,α,w,d₀,k₀,g,fun j y₀ => q j y₀⟩

end Registering
end AddressClosure
end Place
end Annotated.Layered.Mahlo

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

section
/-! After any open substitution of parameters, totality supplies all initial tasks of
the IIR reflection signature, retaining the entire old refusal. -/
def constantGrid (H : Place.Row X) : Grid X := fun x _ => H x

def asked (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X) (p : World X) (I f : Obj X) : Rate X :=
  assignments i M (p.route a π) (constantGrid p.test) I (candidates i M)
    (extended i M I f p.prior)

omit [WithTrees] in
theorem All.later (c : All E i M a π p I f) (r : Arrow L E m) :
    All L i (M.to m) (a.to m) (π ∘ m) (p.to m) (I ∘ m) (f ∘ m) := by
  intro Z K n t τ y j
  exact c (r.comp j)

theorem All.team [Deep i] (c : All E i M a π p I f) (s : Valid E i M a π p)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) :
    Team E i p.field (candidates i M) I (asked i M a π p I f) := by
  intro Y L m x r x₀
  let t := s.pull r
  have g : Stop L i (M.to m) (a.to m) (π ∘ m)
      (askMore i (M.to m) (p.to m) (I ∘ m) (f ∘ m) x) :=
    All.test (All.later c r) t (b.wk r) (h.pull r) x₀
  change due i (p.field.to m) (candidates i M ∘ m)
    (submit i (M.to m) (p.route a π ∘ m) (p.test ∘ m)
      (candidates i M ∘ m) (call (I ∘ m) (queries i M ∘ m) (extended i M I f p.prior ∘ m) x)) L id
  rw [extendMove]
  exact g

end

section
/-! Stable totality at the current position directly gives a small registered domain.
Apply this also to an arbitrary bounded binary matrix. -/
def script (i : Nat) (M : Room X) (c : Bounded.Code (k+2)) (ρ : Fin k → Obj X) :=
  relation i M (candidates i M) c ρ Prod.snd

end

section
/-! Express binary disjunction and the constantly false guard by individual terms of
the object calculus. -/
def join (i : Nat) (M : Room X) : Obj X :=
  funOf (localNames i M) (line (localNames i M) (localNames i M))
    (funOf (next (localNames i M)) (next (localNames i M)) (eitherGuard i (M.to (Prod.fst ∘ Prod.fst)) (next Prod.snd) Prod.snd))

def blank (i : Nat) (M : Room X) :=
  negate i (family i M.pt) (bright i M) (vacant i (family i M.pt))

theorem joinAt [Deep i] (s : View E i i M N π) :
    TermAt E (join i M) (line (localNames i M) (line (localNames i M) (localNames i M))) := by
  let b := (localWords s.source).namesTy
  let r := b.wk b.drop
  exact funLam b ((funSpace b b).level (Nat.max_self _)) (funLam r r
    (eitherAt (s.pull (b.drop.comp r.drop)) (b.var.pull r.drop) r.var).code)

theorem blankAt [BottomRoom] [Deep i] (s : View E i i M N π) : TermAt E (blank i M) (localNames i M) :=
  ((original s (vacantAt (localWords s.source).syntaxTy)).not (along s) (litAlong s)).code

end

section
/-! Read the registered disjunction and false guard pointwise at every successor in
the original field. -/
theorem joinReads [Deep i] (s : View E i i M N π) (x₀ : TermAt E x (localNames i M))
    (y₀ : TermAt E y (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words i M))
      (call (localNames i M) (localNames i M)
        (call (localNames i M) (line (localNames i M) (localNames i M)) (join i M) x) y)
      (optionRow i N (meaning i M N π x) (meaning i M N π y)) := by
  let b := (localWords s.source).namesTy
  let c := (funSpace b b).level (Nat.max_self _)
  let r := b.wk b.drop
  let k := (eitherAt (s.pull (b.drop.comp r.drop)) (b.var.pull r.drop) r.var).code
  have h := Script.beta b (c.wk b.drop) (funLam r r k) x₀
  have h₁ := (eitherAt (s.pull b.drop) (x₀.pull b.drop) b.var).code
  refine (eitherAt s x₀ y₀).recode (along s)
    (use b b (use b c (joinAt s) x₀) y₀) ?_
  exact (applyEq b r h y₀ y₀.same).thenEq (Script.beta b r h₁ y₀)

theorem blankNo [BottomRoom] [Deep i] (s : View E i i M N π) (w₀ : Here E N w)
    (h : Has E (meaning i M N π (blank i M)) w) : Halt E N w := by
  let b := original s (vacantAt (localWords s.source).syntaxTy)
  let r := b.not (along s) (litAlong s)
  exact (along s).site.against b.row.typed w₀ ((r.atPoint w₀).mp h) (trueAt (along s) w₀)

end

section
/-! Positive evidence and refusal persist along advances in the outer field. -/
def opposite (i : Nat) (M : Room X) (x : Obj X) :=
  negate i (family i M.pt) (bright i M) x

theorem oppositeOn [Deep i] (s : View E i i M N π) (x₀ : TermAt E x (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words i M))
      (opposite i M x) (Place.no N (meaning i M N π x)) :=
  (original s x₀).not (along s) (litAlong s)

omit [WithTrees] in
theorem Refute.pull (h : Refute E i M a π p x) (r : Arrow L E m) :
    Refute L i (M.to m) (a.to m) (π ∘ m) (p.to m) (x ∘ m) :=
  fun j => h (r.comp j)

omit [WithTrees] in
theorem Force.pull (h : Force E i M a π p x) (r : Arrow L E m) :
    Force L i (M.to m) (a.to m) (π ∘ m) (p.to m) (x ∘ m) :=
  fun j => h (r.comp j)

omit [WithTrees] in
theorem Step.refute (z : Step E i M a π p q σ)
    (s : Valid E i M a π p) (v : Valid E i M a π q) (h : Refute E i M a π p x) :
    Refute E i M a π q x := by
  intro Y L m t τ r t₀ b
  exact h r t₀ ((z.pull r).compose b (s.pull r) (v.pull r) t₀)

omit [WithTrees] in
theorem Step.force (z : Step E i M a π p q σ)
    (s : Valid E i M a π p) (v : Valid E i M a π q) (h : Force E i M a π p x) :
    Force E i M a π q x := by
  intro Y L m t τ r t₀ b
  exact h r t₀ ((z.pull r).compose b (s.pull r) (v.pull r) t₀)

end

section
/-! Positive and negative evidence together defeat every old refusal and force
stopping. Consequently forcing the negation entails refusal of the original guard. -/
theorem clash [BottomRoom] [Deep i] (s : Valid E i M a π p) (x₀ : TermAt E x (localNames i M))
    (pos : Live E i M a π p x) (neg : Live E i M a π p (opposite i M x)) :
    Stop E i M a π p := by
  let b := (localWords s.origin.source).namesTy
  let h := vacantAt b
  let g := use (read s.view).namesTy b s.prompt h
  apply s.collectOne h
  intro Y L m d σ w r d₀ z w₀ y
  let u := (s.view.pull r).compose z.view
  let j := oppositeOn u (x₀.pull r)
  let t := (j.atPoint w₀).mp (neg r d₀ z w₀ y)
  let v := u.target.against (original u (x₀.pull r)).row.typed w₀ t (pos r d₀ z w₀ y)
  exact (original u (g.pull r)).row.crash u.target w₀ v

theorem contrary [BottomRoom] [Deep i] (s : Valid E i M a π p) (x₀ : TermAt E x (localNames i M))
    (pos : Live E i M a π p x) : Refute E i M a π p (opposite i M x) := by
  intro Y L m q σ r v z b
  exact clash v (x₀.pull r) (z.preserve (s.pull r) v (x₀.pull r) (Live.pull pos r)) b

theorem denies [BottomRoom] [Deep i] (x₀ : TermAt E x (localNames i M))
    (f : Force E i M a π p (opposite i M x)) : Refute E i M a π p x := by
  intro Y L m q σ r v z b
  exact f r v z (contrary v (x₀.pull r) b)

end

section
/-! Compose conservative extensions. On judgements in the old field, the projection
represented by a program agrees with the original projection. -/
variable {δ η : Place.Row X}

omit [Recipes] [WithTrees] in
theorem stack (j : Enlarges E i a d σ τ) (l : Enlarges E i d e δ η) :
    Enlarges E i a e (Place.raw δ σ) (Place.raw τ η) := by
  let f := j.down.view
  let g := l.start.compose j.start
  let h := j.down.compose l.down
  have z : Parallel E d.room a.room (Place.raw (Place.raw τ η) δ) τ :=
    ⟨fun r w => l.back.forward r (j.start.maps r w),fun r w => l.back.backward r
      (j.start.maps r w)⟩
  exact ⟨h,g,(z.aim f (fun r w => l.down.view.maps r (g.maps r w))
    j.start.maps).follow j.back f.source (fun r w => h.view.maps r (g.maps r w))
    (fun r w => f.maps r (j.start.maps r w)) (fun _ w => w)⟩

omit [Recipes] [WithTrees] in
theorem matchGraph (k : Projection E i d e σ) :
    Parallel E d.room e.room (via d e (graph d.room e.room σ)) σ :=
  eqPass k.src.site k.asLink.obeys.view.maps k.view.maps
    (expandGraph k.src.site k.dst.site k.view.maps)

theorem sameReject [Deep i] (s : View E i i M N σ) (t : View E i i M N τ)
    (j : Parallel E M N σ τ) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x) (w₀ : Here E N w) :
    Has E (reject i M N σ (candidates i M) f x) w ↔
      Has E (reject i M N τ (candidates i M) f x) w :=
  let c := (read s).namesTy
  let g := refusalTyped s.source c h b
  (refusalTruth s c h b w₀).symm.trans
    ((parallelMeaning s t j g (.refl _) w₀).trans (refusalTruth t c h b w₀))

end

section
/-! Test a given reply along arbitrary projections, checking refusal and stopping at
the position in question. -/
def Ticket (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (f x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {l : Field Y} {σ : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i l → Projection L i (d.to m) l σ →
    Here L l.room w → Has L (H ∘ m) (atW σ w) →
    Has L (reject i (M.to m) l.room (Place.raw σ (π ∘ m))
      (candidates i M ∘ m) (f ∘ m) (x ∘ m)) w → Halt L l.room w

theorem Ticket.read [Deep i] (s : View E i i M d.room π) (b : Projection E i d e θ)
    (c : Travels E d.room H) (h : TermAt E f (queries i M))
    (j : Ready E i (candidates i M) x)
    (k : bought i e (submit i M π H (candidates i M) f) θ x E id) :
    Ticket E i M e (Place.raw θ π) (Place.raw θ H) f x := by
  intro Y L m l σ w r l₀ z w₀ t o
  let d₁ := (b.pull r).view
  let a₁ := (s.pull r).compose d₁
  let v := z.asLink.obeys
  let u := matchGraph z
  have g := d₁.future (.refl _) (z.view.old w₀) (v.view.old w₀) (u.backward (.refl _) w₀)
  have z₀ := c r (d₁.old (z.view.old w₀)) (d₁.old (v.view.old w₀)) g t
  have y := sameReject (a₁.compose v.view) (a₁.compose z.view)
    (u.aim a₁ v.view.maps z.view.maps) (h.pull r) (j.pull r) w₀
  exact k r l₀ z.asLink (.refl _) w₀ z₀ (y.mpr o)

end

section
/-! Transfer the registered reply between mutually reachable projections back to the
original field. Their paths need not be judgementally equal. -/
theorem Ticket.transport [Deep i] (s : View E i i M d.room π)
    (b : Projection E i d e σ) (t : Projection E i d e τ)
    (u : Parallel E d.room e.room σ τ)
    (c : Travels E d.room H) (h : TermAt E f (queries i M))
    (j : Ready E i (candidates i M) x)
    (k : Ticket E i M e (Place.raw σ π) (Place.raw σ H) f x) :
    Ticket E i M e (Place.raw τ π) (Place.raw τ H) f x := by
  intro Y L m l δ w r l₀ z w₀ g o
  let a₁ := (b.pull r).compose z
  let a₂ := (t.pull r).compose z
  have p₀ : Parallel L (d.room.to m) l.room
      (Place.raw δ (σ ∘ m)) (Place.raw δ (τ ∘ m)) :=
    ⟨fun v y => u.forward (r.comp v) (z.view.maps v y),
     fun v y => u.backward (r.comp v) (z.view.maps v y)⟩
  have y := sameReject ((s.pull r).compose a₁.view) ((s.pull r).compose a₂.view)
    (p₀.aim (s.pull r) a₁.view.maps a₂.view.maps) (h.pull r) (j.pull r) w₀
  exact k r l₀ z w₀ (c r (a₂.view.old w₀) (a₁.view.old w₀)
    (u.backward r (z.view.old w₀)) g) (y.mpr o)

def Response (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (f : Obj X) :=
  ∃ e σ τ x, Ground E i e ∧ Enlarges E i d e σ τ ∧ Ready E i (candidates i M) x ∧
    Ticket E i M e (Place.raw σ π) (Place.raw σ H) f x

omit [WithTrees] in
theorem Response.before (z : Enlarges E i d e σ τ)
    (h : Response E i M e (Place.raw σ π) (Place.raw σ H) f) :
    Response E i M d π H f := by
  obtain ⟨_,_,_,_,a₀,u,v,q⟩ := h
  exact ⟨_,_,_,_,a₀,stack z u,v,q⟩

end

section
/-! Obtain a conservative extension at any given projection. Conversely, a reply
obtained this way gives the original judgement. -/
theorem Valid.recovers [Deep i] (s : Valid E i M a π p) (z : Stop E i M a π p)
    (d₀ : Ground E i d) (h : Projection E i p.field d σ) :
    Response E i M d (Place.raw σ (p.route a π)) (Place.raw σ p.test) p.prior := by
  obtain ⟨e,e₀,t,b,j,x,x₀,g⟩ := z (.refl _) d₀ h.asLink
  let v := h.asLink.obeys
  let w := j.link.obeys
  have q : Ticket E i M e (Place.raw (Place.raw (via d e t) (via p.field d (graph p.field.room d.room σ))) (p.route a π))
      (Place.raw (Place.raw (via d e t) (via p.field d (graph p.field.room d.room σ))) p.test) p.prior x := Ticket.read s.view (v.compose w) s.rising s.prompt x₀ g
  have u : Parallel E p.field.room e.room
      (Place.raw (via d e t) (via p.field d (graph p.field.room d.room σ))) (Place.raw (via d e t) σ) :=
    ⟨fun r y => (matchGraph h).forward r (w.view.maps r y),
      fun r y => (matchGraph h).backward r (w.view.maps r y)⟩
  exact ⟨e,_,_,_,e₀,j.back,x₀,
    Ticket.transport s.view (v.compose w) (h.compose w) u s.rising s.prompt x₀ q⟩

theorem Valid.stops [Deep i] (s : Valid E i M a π p)
    (r : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {σ : Place.Row Y},
      Arrow L E m → Ground L i b → Projection L i (p.field.to m) b σ →
      Response L i (M.to m) b (Place.raw σ (p.route a π ∘ m))
        (Place.raw σ (p.test ∘ m)) (p.prior ∘ m)) : Stop E i M a π p := by
  intro Y L m b h j b₀ v
  obtain ⟨e,σ,τ,x,e₀,l,x₀,t⟩ := r j b₀ v.obeys
  let c := l.asExtend
  let b₁ := v.obeys.view
  have q : Ticket L i (M.to m) e (Place.raw (via b e (graph b.room e.room σ)) (Place.raw (via (p.field.to m) b h) (p.route a π ∘ m)))
      (Place.raw (via b e (graph b.room e.room σ)) (Place.raw (via (p.field.to m) b h) (p.test ∘ m))) (p.prior ∘ m) x :=
    Ticket.transport ((s.view.pull j).compose b₁)
    l.down c.link.obeys ⟨(matchGraph l.down).backward,(matchGraph l.down).forward⟩
    (H := Place.raw (via (p.field.to m) b h) (p.test ∘ m))
    (fun ⦃_ _ _ _ _⦄ y i k z => s.rising (j.comp y) (b₁.maps y i) (b₁.maps y k) (b₁.future y i k z))
    (s.prompt.pull j) x₀ t
  refine ⟨e,e₀,_,_,c,x,x₀,?_⟩
  intro Z K n d g o d₀ u T B α w y w₀ h₀ a₀
  let path := Place.raw (via (e.to n) d g) (Place.raw (via b e (graph b.room e.room σ)) (via (p.field.to m) b h) ∘ n)
  change Has B (reject i (M.to (m ∘ n)) d.room (Place.raw path (p.route a π ∘ m ∘ n))
    (candidates i M ∘ m ∘ n) (p.prior ∘ m ∘ n) (x ∘ n) ∘ α) w at a₀
  rw [moveReject] at a₀
  exact q (o.comp y) (d₀.pull y) (u.obeys.pull y) w₀ h₀ a₀

end

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered
