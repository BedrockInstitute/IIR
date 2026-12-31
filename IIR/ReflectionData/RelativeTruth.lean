module

public import IIR.ReflectionData.NegativeTests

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

section
/-! An implication supported at every future position preserves stable truth in the
outer field. -/
def Entails (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d σ →
    Here L d.room w → Has L (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (x ∘ m)) w →
    Has L (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (y ∘ m)) w

omit [WithTrees] in
theorem Force.implies (v : Force E i M a π p x)
    (h : Entails E i M a π x y) : Force E i M a π p y := by
  intro Y L m q σ r t g k
  apply v r t g
  intro Z K n q₀ τ j z l u
  apply k j z l
  intro W B b d η w o d₀ e w₀ h₀
  exact h ((r.comp j).comp o) d₀ ((z.connect.obeys.pull o).compose e)
    w₀ (u o d₀ e w₀ h₀)

theorem rewriteForce [Deep i] (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (h : EqAt E x y (localNames i M)) (t : Force E i M a π p x) :
    Force E i M a π p y := by
  apply Force.implies t
  intro Y L m d σ w r _ z w₀ q₀
  let V := (s.origin.pull r).compose z.view
  exact (((original V (y₀.pull r)).recode (along V) (x₀.pull r) (h.pull r)).atPoint w₀).mp q₀

end

section
/-! The reply for a bounded universal instance ignores the second name. Keep the
typing and computation laws of the uniform question. -/
def again (i : Nat) (M : Room X) (I f : Obj X) :=
  funOf I (queries i M) (funOf (next (candidates i M)) (next (localNames i M))
    (next (call (next I) (next (localNames i M)) (next f) Prod.snd)))

theorem againAt [Deep i] (s : View E i i M N π) (b : Form E I j)
    (g : TermAt E f (line I (localNames i M))) :
    TermAt E (again i M I f) (line I (queries i M)) :=
  let A := (localWords s.source).namesTy
  funLam b (queryType s.source) (ignoreAt ((read s).namesTy.wk b.drop) (A.wk b.drop)
    (use (b.wk b.drop) (A.wk b.drop) (g.pull b.drop) b.var))

theorem againBeta [Deep i] (s : View E i i M N π) (b : Form E I j)
    (g : TermAt E f (line I (localNames i M))) (x₀ : TermAt E x I)
    (y₀ : TermAt E y (candidates i M)) :
    EqAt E (call (candidates i M) (localNames i M) (call I (queries i M) (again i M I f) x) y) (call I (localNames i M) f x) (localNames i M) := by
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
    Force L i (M.to m) (a.to m) (π ∘ m) (p.to m) (call (I ∘ m) (localNames i M ∘ m) (f ∘ m) x)

theorem Each.answers [BottomRoom] [Deep i] (z : Each E i M a π p I f)
    (s : Valid E i M a π p) (b : Form E I j) (g : TermAt E f (line I (localNames i M))) :
    All E i M a π p I (again i M I f) := by
  intro Y L m q σ x r v h x₀ n₀
  let V := s.view.pull r
  let A := (localWords V.source).namesTy
  let B := (read V).namesTy
  let y₀ := vacantAt A
  let t := againAt V (b.wk r) (g.pull r)
  apply n₀ (.refl _) v v.self y₀
  apply rewriteForce v (use (b.wk r) A (g.pull r) x₀)
    (use B A (use (b.wk r) (queryType V.source) t x₀) y₀)
    (againBeta V (b.wk r) (g.pull r) x₀ y₀).rev
  exact h.force (s.pull r) v (z r x₀)

end

section
/-! Refusal of an entry and of the old list entails refusal of the question obtained
by adding that entry as an alternative to each old reply. -/
def marked (i : Nat) (M : Room X) (I f g : Obj X) := extended i M I (again i M I f) g

omit [Book] [WithTrees] in
theorem markMove (i : Nat) (M : Room X) (I f g : Obj X) (m : Y → X) :
    marked i M I f g ∘ m = marked i (M.to m) (I ∘ m) (f ∘ m) (g ∘ m) := rfl

theorem markAt [Deep i] (s : View E i i M N π) (b : Form E I j)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M)) :
    TermAt E (marked i M I f g) (line I (queries i M)) :=
  extendedAt s b (againAt s b v) h

theorem lost [Deep i] (s : View E i i M N π) (b : Form E I j)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : Ready E i (candidates i M) y) (w₀ : Here E N w)
    (z : Has E (Place.no N (meaning i M N π (call I (localNames i M) f x))) w)
    (r : Has E (reject i M N π (candidates i M) g y) w) :
    Has E (reject i M N π (candidates i M) (call I (queries i M) (marked i M I f g) x) y) w := by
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
  have o : Has L (Place.no N (meaning i M N π (call I (localNames i M) f x)) ∘ m) (w ∘ m) := z.pull q
  rw [noMove,meaningMove,actMove] at o
  have t₁ : Has L (reject i M N π (candidates i M) g y ∘ m) (w ∘ m) := r.pull q
  rw [moveReject] at t₁
  exact ⟨(Registering.change U (use d c a₁ j₀) (use (b.wk q) c (v.pull q) (x₀.pull q))
    (againBeta U (b.wk q) (v.pull q) (x₀.pull q) j₀) (w₀.pull q)).mpr o,
    Registering.take U d (h.pull q) (y₀.pull q) (w₀.pull q) t₁ l₀⟩

end

section
/-! Under refusal of the old list, a reply to the combined question supplies positive
evidence for the added entry at the current position. -/
theorem gain [Deep i] (s : View E i i M d.room π) (b : Form E I j)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : Ready E i (candidates i M) y)
    (l : Travels E d.room H) (t : Ticket E i M d π H (call I (queries i M) (marked i M I f g) x) y) :
    Condition E i M d π H g y (call I (localNames i M) f x) := by
  intro Y L m u σ w r u₀ p w₀ c e₀
  let U := (s.pull r).compose p.view
  let a₀ := use (b.wk r) (localWords U.source).namesTy (v.pull r) (x₀.pull r)
  let q := (original U a₀).row
  let k := Registering.valid U (read U).namesTy (h.pull r) (y₀.pull r)
  apply q.extract w₀
  apply u₀.site.dismiss (u₀.site.fitsNo q.typed) w₀
  intro Z K n z r₀ z₀ w₁ t₀
  let j₀ := r.comp r₀
  let W := U.pull r₀
  have b₀ := k.move r₀ (w₀.pull r₀) z₀ w₁ (e₀.pull r₀)
  rw [moveReject] at b₀
  have c₀ := l j₀ (p.view.maps r₀ (w₀.pull r₀)) (p.view.maps r₀ z₀)
    (p.view.future r₀ (w₀.pull r₀) z₀ w₁) (c.pull r₀)
  rw [noMove,meaningMove,actMove] at t₀
  apply t j₀ (u₀.pull r₀) (p.pull r₀) z₀ c₀
  rw [actMove,markMove]
  exact lost W (b.wk j₀) (v.pull j₀) (h.pull j₀) (x₀.pull j₀) (y₀.pull j₀) z₀ t₀ b₀

end

section
/-! Read a bounded universal at each open instance. Stable truth of the universal
supplies the instance for any given argument. -/
def everyName (i : Nat) (M : Room X) (I f : Obj X) :=
  universal i (family i M.pt) (bright i M) I f

omit [Book] [WithTrees] in
theorem everyMove (i : Nat) (M : Room X) (I f : Obj X) (m : Y → X) :
    everyName i M I f ∘ m = everyName i (M.to m) (I ∘ m) (f ∘ m) := rfl

theorem everyTyped [Deep i] (s : View E i i M N π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) :
    TermAt E (everyName i M I f) (localNames i M) :=
  universalAt (along s).syntaxTy (litAlong s).typed b v

theorem part [Deep i] (s : View E i i M N π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (x₀ : TermAt E x I) (w₀ : Here E N w)
    (h : Has E (meaning i M N π (everyName i M I f)) w) :
    Has E (meaning i M N π (call I (localNames i M) f x)) w :=
  ((read s).guards b v).apply w₀ ((every (along s) (litAlong s) b v w₀).mp h) x₀

theorem assembly [Deep i] (s : View E i i M N π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
      Arrow L E m → TermAt L x (I ∘ m) →
      Has L (meaning i (M.to m) (N.to m) (π ∘ m) (call (I ∘ m) (localNames i M ∘ m) (f ∘ m) x)) (w ∘ m)) :
    Has E (meaning i M N π (everyName i M I f)) w := by
  apply (every (along s) (litAlong s) b v w₀).mpr
  apply ((read s).guards b v).bring w₀
  intro Y L m x r x₀
  exact h r x₀

theorem Force.each [Deep i] (s : Valid E i M a π p) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (h : Force E i M a π p (everyName i M I f)) :
    Each E i M a π p I f := by
  intro Y L m x r x₀
  apply Force.implies (Force.pull h r)
  intro Z K n d σ w j _ t w₀ q₀
  let u := r.comp j
  rw [actMove]
  rw [everyMove,everyMove] at q₀
  exact part ((s.origin.pull u).compose t.view) (b.wk u) (v.pull u) (x₀.pull j) w₀ q₀

end

section
/-! Combine the conditions obtained for each entry of the same list into one condition
for the original universal. -/
def Series (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (I f g y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (I ∘ m) →
    Ticket L i (M.to m) (d.to m) (π ∘ m) (H ∘ m)
      (call (I ∘ m) (queries i M ∘ m) (marked i (M.to m) (I ∘ m) (f ∘ m) (g ∘ m)) x) (y ∘ m)

theorem Series.all [Deep i] (s : View E i i M d.room π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M))
    (y₀ : Ready E i (candidates i M) y) (l : Travels E d.room H)
    (t : Series E i M d π H I f g y) :
    Condition E i M d π H g y (everyName i M I f) := by
  intro Y L m u σ w r u₀ j w₀ q₀ z
  let k := (s.pull r).compose j.view
  rw [everyMove]
  apply assembly k (b.wk r) (v.pull r) w₀
  intro Z K n x a₀ x₀
  let a₁ := r.comp a₀
  have g₀ : Has K (reject i (M.to m) u.room (Place.raw σ (π ∘ m))
      (candidates i M ∘ m) (g ∘ m) (y ∘ m) ∘ n) (w ∘ n) := z.pull a₀
  rw [moveReject] at g₀
  have h₁ : Condition K i (M.to (m ∘ n)) (d.to (m ∘ n)) (π ∘ (m ∘ n)) (H ∘ (m ∘ n))
      (g ∘ (m ∘ n)) (y ∘ (m ∘ n)) (call (I ∘ (m ∘ n)) (localNames i M ∘ (m ∘ n)) (f ∘ (m ∘ n)) x) :=
    gain (E := K) (M := M.to (m ∘ n)) (I := I ∘ (m ∘ n)) (f := f ∘ (m ∘ n)) (g := g ∘ (m ∘ n))
      (x := x) (y := y ∘ (m ∘ n)) (s.pull a₁) (b.wk a₁) (v.pull a₁) (h.pull a₁) x₀ (y₀.pull a₁)
    (l.pull a₁) (t a₁ x₀)
  exact h₁ (.refl K) (u₀.pull a₀) (j.pull a₀) (w₀.pull a₀) (q₀.pull a₀) g₀

theorem series [Deep i] (s : View E i i M d.room π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M))
    (y₀ : Ready E i (candidates i M) y) (l : Travels E d.room H)
    (c : Projection E i d e σ)
    (q : Settled E i e M π σ I (constantGrid H) (candidates i M) (marked i M I f g) y) :
    Series E i M e (Place.raw σ π) (Place.raw σ H) I f g y := by
  intro Y L m x r x₀
  rw [← markMove]
  exact Ticket.read (E := L) (M := M.to m) (d := d.to m) (e := e.to m)
    (H := H ∘ m) (π := π ∘ m) (θ := σ ∘ m) (x := y ∘ m)
    (f := call (I ∘ m) (queries i M ∘ m) (marked i M I f g ∘ m) x) (s.pull r) (c.pull r) (l.pull r)
    (use (b.wk r) ((queryType s.source).wk r) ((markAt s b v h).pull r) x₀)
    (y₀.pull r) (q r x₀)

end

section
/-! From pointwise forcing over any small type obtain one common list. Denial of the
universal then yields a single reply on the current field. -/
omit [WithTrees] in
theorem Each.pull (h : Each E i M a π p I f) (r : Arrow L E m) :
    Each L i (M.to m) (a.to m) (π ∘ m) (p.to m) (I ∘ m) (f ∘ m) :=
  fun j => h (r.comp j)

omit [WithTrees] in
theorem Step.each (z : Step E i M a π p q σ) (s : Valid E i M a π p)
    (t : Valid E i M a π q) (h : Each E i M a π p I f) : Each E i M a π q I f := by
  intro Y L m x r v
  exact (z.pull r).force (s.pull r) (t.pull r) (h r v)

variable [WithComputation]

theorem Each.one [Charged i] [BottomRoom] [Deep i] (c : Each E i M a π p I f)
    (s : Valid E i M a π p) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M)))
    (r : Refute E i M a π p (everyName i M I f)) :
    Response E i M p.field (p.route a π) p.test p.prior := by
  have t : Covered E i p.field M (p.route a π) I (constantGrid p.test)
      (candidates i M) (marked i M I f p.prior) :=
    fun j x₀ => All.team (Each.answers c s b v) s b (againAt s.view b v) j x₀
  have q₀ : Questions E i p.field I (constantGrid p.test) :=
    fun j _ => ⟨s.small.pull j,s.rising.pull j⟩
  obtain ⟨d,σ,τ,x,d₀,l,x₀,g⟩ := Registering.combine s.localSite s.view
    (read s.view).namesTy b (markAt s.view b v s.prompt) q₀ t
  have z := l.down
  apply Response.before l
  exact r.reclaim s (everyTyped s.view b v) d₀ z x₀
    (Series.all (s.view.compose z.view) b v s.prompt x₀ (rawGrows z.view s.rising)
      (series s.view b v s.prompt x₀ s.rising z g))

end

section
/-! Bounded universal quantification over every small domain agrees in both directions
with stable truth in the outer field. There is no need to collect the choices in
advance. -/
theorem unfocus [Deep i] (s : Valid E i M a π p) (h : Projection E i p.field d σ)
    (v : Valid E i M a π (focus a p d σ H)) (z : Response E i M d
      ((focus a p d σ H).route a π) H p.prior) :
    Response E i M d (Place.raw σ (p.route a π)) H p.prior := by
  let q := s.connect.obeys.compose h
  let r := (matchGraph q).aim s.origin q.asLink.obeys.view.maps q.view.maps
  obtain ⟨e,η,δ,x,e₀,b,x₀,k⟩ := z
  let g := b.down.view
  have u : Parallel E M e.room (Place.raw η ((focus a p d σ H).route a π))
      (Place.raw η (Place.raw σ (p.route a π))) :=
    ⟨fun l y => r.forward l (g.maps l y),fun l y => r.backward l (g.maps l y)⟩
  exact ⟨e,η,δ,x,e₀,b,x₀,Ticket.route (v.view.compose g)
    ((s.view.compose h.view).compose g) u s.prompt x₀ k⟩

variable [WithComputation]

theorem Each.respond [BottomRoom] [Charged i] [Deep i] (c : Each E i M a π p I f) (s : Valid E i M a π p)
    (b : Form E I i) (v : TermAt E f (line I (localNames i M)))
    (r : Refute E i M a π p (everyName i M I f)) :
    Stop E i M a π p := by
  apply s.stops
  intro Y L m d σ j d₀ h
  let t := s.pull j
  obtain ⟨w,z⟩ := focusStep t d₀ h (h.view.form t.small) (rawGrows h.view t.rising)
    (fun _ _ y => y)
  apply unfocus t h w
  apply Each.one (z.each t w (Each.pull c j)) w (b.wk j) (v.pull j)
  rw [← everyMove]
  exact z.refute t w (Refute.pull r j)

theorem allSmall [BottomRoom] [Charged i] [Deep i] (s : Valid E i M a π p) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) :
    Force E i M a π p (everyName i M I f) ↔ Each E i M a π p I f := by
  refine ⟨fun h => Force.each s b v h,?_⟩
  intro c Y L m q σ j t z k
  rw [everyMove] at k
  exact Each.respond (z.each (s.pull j) t (Each.pull c j)) t (b.wk j) (v.pull j) k

end

section
/-! Preserve two local facts together at the same successor. -/
def meetName (i : Nat) (M : Room X) (x y : Obj X) :=
  conjoin i (family i M.pt) (bright i M) x y

omit [Book] [WithTrees] in
theorem meetMove (i : Nat) (M : Room X) (x y : Obj X) (m : Y → X) :
    meetName i M x y ∘ m = meetName i (M.to m) (x ∘ m) (y ∘ m) := rfl

theorem meetAt [Deep i] (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    TermAt E (meetName i M x y) (localNames i M) :=
  conjoinAt (along s) x₀ y₀ (litAlong s).typed

theorem readMeet [Deep i] (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (z : Here E N w) :
    Has E (meaning i M N π (meetName i M x y)) w ↔
    Has E (meaning i M N π x) w ∧ Has E (meaning i M N π y) w :=
  joined (along s) x₀ y₀ (litAlong s) z

theorem Live.meet [Deep i] (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (c : Live E i M a π p x) (b : Live E i M a π p y) :
    Live E i M a π p (meetName i M x y) := by
  intro Y L m d σ w r d₀ h w₀ z
  rw [meetMove]
  exact (readMeet ((s.view.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mpr
    ⟨c r d₀ h w₀ z,b r d₀ h w₀ z⟩

end

section
/-! In each field, the stable reading of a conjunction is equivalent to the
conjunction of the two readings. -/
theorem conjunction [Deep i] (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    Force E i M a π p (meetName i M x y) ↔
    Force E i M a π p x ∧ Force E i M a π p y := by
  constructor
  · intro b
    refine ⟨Force.implies b ?_, Force.implies b ?_⟩
    · intro Y L m d σ w r _ h w₀ t
      rw [meetMove] at t
      exact ((readMeet ((s.origin.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mp t).1
    · intro Y L m d σ w r _ h w₀ t
      rw [meetMove] at t
      exact ((readMeet ((s.origin.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mp t).2
  · rintro ⟨c,b⟩ Y L m q σ r t h k
    apply c r t h
    intro Z K n u τ j v l a₀
    apply b (r.comp j) v ((h.pull j).compose l (s.pull (r.comp j)) (t.pull j) v)
    intro W B o w δ g e f y₁
    let d := (r.comp j).comp g
    have z : Live B i (M.to ((m ∘ n) ∘ o)) (a.to ((m ∘ n) ∘ o)) (π ∘ ((m ∘ n) ∘ o)) w (x ∘ ((m ∘ n) ∘ o)) :=
      f.preserve (v.pull g) e (x₀.pull d) (Live.pull a₀ g)
    apply k (j.comp g) e ((l.pull g).compose f (t.pull (j.comp g)) (v.pull g) e)
    rw [meetMove,meetMove]
    exact Live.meet (x:=x ∘ (m ∘ n) ∘ o) (y:=y ∘ (m ∘ n) ∘ o) e
      (x₀.pull d) (y₀.pull d) z y₁

end

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered
