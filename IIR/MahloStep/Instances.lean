module

public import IIR.MahloStep.Recursion

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

section
/-! Factor the projection through its actual graph using parallelism. -/
omit [WithTrees] in
theorem Forwards.pull (p : Forwards E i M N π C f g W) (r : Arrow L E m) :
    Forwards L i (M.to m) (N.to m) (π ∘ m) (C ∘ m) (f ∘ m) (g ∘ m) (W ∘ m) :=
  fun j => p (r.comp j)

theorem Forwards.swap [Deep i] (p : Forwards E i M N π C f g W)
    (s : View E i i M N π) (v : View E i i M N σ)
    (l : Parallel E M N π σ)
    (b : Branches E i W B A C (localNames i M))
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W)) :
    Forwards E i M N σ C f g W := by
  intro Y L m x r x₀ Z K n y k y₀
  let j := b.pull r
  let a := parallelMeaning (s.pull r) (v.pull r) (l.pull r) (j.code (f₀.pull r) x₀)
  let c := parallelMeaning (s.pull r) (v.pull r) (l.pull r) (j.code (g₀.pull r) x₀)
  exact fun h => (c k y₀).mp (p r x₀ k y₀ ((a k y₀).mpr h))

theorem Expands.atProjection [Deep i] (p : Expands E i M a π b₀ T W C D f g)
    (s : View E i i M a.room π)
    (b : Branches E i W B A C (localNames i M))
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
    (x₀ : TermAt E x W) (k : Projection E i a (age b₀ T W D id x) σ) :
    Forwards E i M (age b₀ T W D id x).room (raw σ π) C f g W := by
  let h := k.asLink
  let v := eqPass k.src.site h.obeys.view.maps k.view.maps
    (expandGraph k.src.site k.dst.site k.view.maps)
  intro Y L m t r t₀ Z K n y z y₀ k₀
  exact Forwards.swap (p (.refl E) x₀ h) (s.compose h.obeys.view) (s.compose k.view)
    (v.aim s h.obeys.view.maps k.view.maps) b f₀ g₀ r t₀ z y₀ k₀

omit [Recipes] [WithTrees] in
theorem Binds.refusal {P₀ P₁ : Place.Row X}
    (p : Binds E M P₀ P₁) (s : Site E i M)
    (l : Fits E M i P₀) (k : Fits E M i P₁)
    (t : Here E M x) (u : Has E (Place.no M P₁) x) :
    Has E (Place.no M P₀) x := by
  refine s.dismiss l t ?_
  intro Y L m y r y₀ v h
  exact (s.pull r).refute (k.pull r) (t.pull r) (u.pull r) y₀ v (p r y₀ h)

end

section
/-! Transfer the refusal of an entire true menu by the pointwise implication. -/
theorem refuseMenu [Deep i]
    (l : View E i i M N π) (k : Form E A (i+1))
    (f₀ : TermAt E f (question i M A)) (g₀ : TermAt E g (question i M A))
    (t₀ : Here E N t) (q₀ : Ready E i A q)
    (d : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → TermAt L v (A ∘ m) →
      Has L (Place.no (N.to m) (meaning i (M.to m) (N.to m) (π ∘ m) (call (A ∘ m) (localNames i (M.to m)) (g ∘ m) v))) (t ∘ m) →
      Has L (Place.no (N.to m) (meaning i (M.to m) (N.to m) (π ∘ m) (call (A ∘ m) (localNames i (M.to m)) (f ∘ m) v))) (t ∘ m))
    (h : Has E (reject i M N π A g q) t) : Has E (reject i M N π A f q) t := by
  refine Registering.introduce l k f₀ q₀ t₀ ?_
  intro Y L m x r x₀
  have e := h.pull r
  change Has L (reject i M N π A g q ∘ m) _ at e
  rw [moveReject] at e
  exact d r (itemAt (k.wk r) (q₀.pull r) x₀)
    (Registering.take (l.pull r) (k.wk r) (g₀.pull r) (q₀.pull r) (t₀.pull r) e x₀)

variable (s : Branches E i W B A C (localNames i M))
  (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
  (j₀ : Forwards E i M N π C f g W)
  (k : View E i i M N π) (t₀ : Here E N t)
include s f₀ g₀ j₀ k t₀

theorem Forwards.oneNo [Deep i] (v₀ : TermAt E v (deck i W))
    (h : Has E (Place.no N (meaning i M N π (call (deck i W) (localNames i M) (issue i M W C g) v))) t) :
    Has E (Place.no N (meaning i M N π (call (deck i W) (localNames i M) (issue i M W C f) v))) t := by
  let b := s.base.menuType
  let a := project s.base.small (one E (i+1)) v₀
  let u := use b.data s.form (s.issueAt f₀) v₀
  let w := use b.data s.form (s.issueAt g₀) v₀
  let q := (Registering.change k w (s.code g₀ a) (s.issueBeta g₀ v₀) t₀).mp h
  refine (Registering.change k u (s.code f₀ a) (s.issueBeta f₀ v₀) t₀).mpr ?_
  exact Binds.refusal (j₀ (.refl E) a) k.target (fixed (Guard.along k) (s.code f₀ a)).typed
    (fixed (Guard.along k) (s.code g₀ a)).typed t₀ q

omit [Book] [WithTrees] s f₀ g₀ j₀ k t₀ in
theorem issueMove (i : Nat) (M : Room X) (W C f : Obj X) (m : Y → X) :
    issue i M W C f ∘ m = issue i (M.to m) (W ∘ m) (C ∘ m) (f ∘ m) := rfl

theorem Forwards.backward [Deep i] (q₀ : Ready E i (deck i W) q)
    (h : Has E (reject i M N π (deck i W) (issue i M W C g) q) t) :
    Has E (reject i M N π (deck i W) (issue i M W C f) q) t := by
  let b := s.base.menuType
  refine refuseMenu k b.data (s.issueAt f₀) (s.issueAt g₀) t₀ q₀ ?_ h
  intro Y L m v r v₀ e
  rw [issueMove] at e ⊢
  exact Forwards.oneNo (M:=M.to m) (N:=N.to m) (π:=π ∘ m) (v:=v) (s.pull r) (f₀.pull r) (g₀.pull r) (Forwards.pull j₀ r) (k.pull r)
    (t₀.pull r) v₀ e

end

/-! Place both refusals in the same projected field. -/
namespace Paths
variable {P₀ Q₀ : Place.Row X}

theorem prior [Deep i] (u : View E i i M a.room π)
    (z : Paths E i a b c (age b₀ T W D id t) x y P₀ Q₀ σ τ)
    (k : Branches E i W B A C (localNames i M))
    (l : Expands E i M a π b₀ T W C D f g)
    (d₀ : Ground E i (age b₀ T W D id t))
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
    (t₀ : TermAt E t W)
    (q₀ : Ready E i (deck i W) q) (w₀ : Here E (age b₀ T W D id t).room w)
    (v : Has E (reject i M (age b₀ T W D id t).room (raw τ (raw (via a c y) π))
      (deck i W) (issue i M W C g) q) w) :
    Has E (reject i M (age b₀ T W D id t).room (raw σ (raw (via a b x) π))
      (deck i W) (issue i M W C f) q) w := by
  let h := z.target.obeys.compose z.later
  let j := u.compose h.view
  let p := u.compose (z.source.obeys.compose z.old).view
  let k₀ := k.base.menuType.data
  let a₀ := Forwards.backward k f₀ g₀ (Expands.atProjection l u k f₀ g₀ t₀ h) j w₀ q₀ v
  exact restrictMenu j (OpenMap.identity d₀.toInOrder) d₀.name p (z.routes u)
    k₀ (k.issueAt f₀) q₀ q₀ (Includes.stay k₀ q₀) w₀ a₀

end Paths

section
/-! Preserve terminal answers under expansion by reading both sides at the same point. -/
variable {P₀ Q₀ : Place.Row X}

theorem Logbook.follows [Deep i] (s : Logbook E i M a π T b₀ l₀ W B A C D R)
    (k : Ride E i a b c x y H)
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
    (u : Fits E b.room i P₀) (v : Travels E b.room P₀)
    (u₁ : Fits E c.room i Q₀) (v₁ : Travels E c.room Q₀)
    (l : Binds E c.room Q₀ (raw H P₀)) (j : Expands E i M a π b₀ T W C D f g)
    (z : last i M b (raw (via a b x) π) P₀ T b₀ W B C D f E id) :
    last i M c (raw (via a c y) π) Q₀ T b₀ W B C D g E id := by
  let s₀ := s.names.toBranches
  let d₀ := s₀.base.menuType
  let a₁ := s.original.compose k.source.obeys.view
  intro Z' L' m' x' f' r' l' p' q'
  refine s.fromHere k.target.obeys g₀ u₁ v₁ ?_ r' l' p' q'
  clear r' l' p' q'
  intro Z'₁ L'₁ m'₁ x'₁ f'₁ r'₁ l'₁ p'₁ q'₁
  refine presentOfScreen s.display s₀.base.small s.ages ?_ r'₁ l'₁ p'₁ q'₁
  intro Y L m w e r w₀ e₀
  let p := Paths.byRide (k.pull r) e₀.obeys (Binds.pull l r)
  obtain ⟨t,t₀,a₀,b₁,e₁,q,q₀,v₂⟩ := screenOfPending s.display s₀.base.small s.ages d₀.data
    ((Registering.basis a₁ d₀.data (s₀.issueAt f₀)).refund u v) z r w₀ p.old.asLink
  refine ⟨t,t₀,a₀,b₁,e₁,q,q₀,?_⟩
  let h := (p.compiled (v.pull r)).deeper e₁.link.obeys
  let d := s.display.atSite r (use (s₀.base.small.wk r) (s.display.form.wk r)
    (s.ages.pull r) t₀)
  intro Z K n v' o v₀ u' z'
  unfold Registering.checks at z'
  rw [moveReject] at z'
  refine v₂ o v₀ (h.retain o v₀ u') ?_
  unfold Registering.checks
  rw [moveReject]
  let t₁ : Arrow K E (m ∘ n) := r.comp o
  rw [issueMove,issueMove] at z' ⊢
  exact Paths.prior (E:=K) (i:=i) (M:=M.to (m ∘ n)) (π:=π ∘ m ∘ n)
    (a:=a.to (m ∘ n)) (b:=b.to (m ∘ n)) (c:=c.to (m ∘ n))
    (b₀:=b₀.to (changed (m ∘ n))) (T:=T ∘ m ∘ n) (W:=W ∘ m ∘ n) (D:=D ∘ m ∘ n)
    (t:=t ∘ n) (q:=q ∘ n) (w:=v') (x:=x ∘ m ∘ n) (y:=y ∘ m ∘ n)
    (f:=f ∘ m ∘ n) (g:=g ∘ m ∘ n)
    (s.original.pull t₁) (h.pull o) (s₀.pull t₁) (Expands.pull j t₁)
    (d.pull o) (f₀.pull t₁) (g₀.pull t₁) (t₀.pull o) (q₀.typed.pull o) v₀ z'

end

section
/-! Encode the activation test with its exact source and result type. -/
structure Booklet (X : Type) where
  base : Room X
  origin : Field X
  route : Place.Row X
  token : Obj X
  ground : Field (X × Term)
  pointer : Family X
  width : Obj X
  kinds : Obj X
  names : Obj X
  text : Obj X
  date : Obj X
  rate : Rate X

structure Slip (X : Type) where
  age : Obj X
  via : Obj X
  anchor : Obj X
  test : Obj X
  note : Obj X

variable {s : Booklet X} {z₀ z₁ : Slip X}
def Booklet.to (s : Booklet X) (m : Y → X) : Booklet Y :=
  ⟨s.base.to m,s.origin.to m,s.route ∘ m,s.token ∘ m,s.ground.to (changed m),
   s.pointer ∘ changed m,s.width ∘ m,s.kinds ∘ m,s.names ∘ m,s.text ∘ m,
   s.date ∘ m,rateAt s.rate m⟩

def Slip.to (z : Slip X) (m : Y → X) : Slip Y :=
  ⟨z.age ∘ m,z.via ∘ m,z.anchor ∘ m,z.test ∘ m,z.note ∘ m⟩

def Booklet.atHome (s : Booklet X) (z : Slip X) := component s.ground id z.age
def Booklet.given (s : Booklet X) (i : Nat) (z : Slip X) : Place.Row X :=
  fun q w => fibre (s.width q) i (s.kinds q) (val ((s.atHome z).room.pt q) (s.width q) (z.test q) w)
def Booklet.view (s : Booklet X) (z : Slip X) := raw (via s.origin (s.atHome z) z.via) s.route

def Built (E : Base X) (i : Nat) [Deep i] (s : Booklet X) : Prop :=
  Atlas E i s.base s.origin s.route s.token s.ground s.pointer s.width s.kinds
    s.names s.text s.date s.rate

omit [WithTrees] in
theorem Built.pull [Deep i] (c : Built E i s) (r : Arrow L E m) : Built L i (s.to m) :=
  Atlas.pull c r

def Ends (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) :=
  last i s.base (s.atHome z) (s.view z) (s.given i z)
    s.token s.ground s.width s.kinds s.text s.date z.note E id

def HereNow (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (x : Obj X) :=
  ActiveHere E i s.base (s.atHome z) (s.view z) (s.given i z)
    s.token s.ground s.width s.date x

def Based (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
    Arrow L E m → Here L ((s.atHome z).room.to m) w →
    Has L (s.given i z ∘ m) w →
      Way L (s.origin.room.to m) (z.anchor ∘ m) (atW (via s.origin (s.atHome z) z.via ∘ m) w)

structure Warrant (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) : Prop where
  age : TermAt E z.age s.token
  booked : Hull.Has E s.token s.width s.date z.age
  via : Link E i s.origin (s.atHome z) z.via
  anchor : Here E s.origin.room z.anchor
  test : TermAt E z.test (line (s.atHome z).room.pt s.width)
  note : TermAt E z.note (line s.width s.width)
  persist : Travels E (s.atHome z).room (s.given i z)
  valid : Based E i s z

omit [Recipes] [WithTrees] in
theorem Warrant.pull (c : Warrant E i s z₀) (r : Arrow L E m) :
    Warrant L i (s.to m) (z₀.to m) := by
  obtain ⟨_,j,k⟩ := c.booked
  exact ⟨c.age.pull r,⟨_,j.pull r,k.pull r⟩,c.via.pull r,c.anchor.pull r,c.test.pull r,
    c.note.pull r,Travels.pull c.persist r,fun u => c.valid (r.comp u)⟩

end

section
/-! The active sheet is well typed and has a small terminal test. -/
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

omit [WithTrees] in
theorem Built.baseOK [Deep i] (h : Built E i s) : Basis E i s.width s.kinds := (Atlas.toLogbook h).names.base
omit [WithTrees] in
theorem Built.book [Deep i] (h : Built E i s) :
    Logbook E i s.base s.origin s.route s.token s.ground s.pointer
      s.width s.kinds s.names s.text s.date s.rate := Atlas.toLogbook h

variable [Deep i] (h₀ : Built E i s) (c₀ : Warrant E i s z₀)
include h₀ c₀

omit [WithTrees] in
theorem Warrant.fits : Fits E (s.atHome z₀).room i (s.given i z₀) := by
  intro Y L m v r v₀
  let u := h₀.baseOK.pull r
  exact use u.small (univ L i) u.read (use ((c₀.via.obeys.dst.site.points).wk r)
    u.small (c₀.test.pull r) v₀)

omit [WithTrees] in
theorem Warrant.source : View E i i s.base (s.atHome z₀).room (s.view z₀) :=
  h₀.book.original.compose c₀.via.obeys.view

theorem Warrant.hit [Deep i] (x₀ : TermAt E x s.width)
    (t : HereNow E i s z₀ (call s.width (localNames i s.base) s.text (call s.width s.width z₀.note x))) : Ends E i s z₀ := by
  intro Y L m u v r a b k
  exact Atlas.hit h₀ c₀.via.obeys c₀.note (Warrant.fits h₀ c₀) c₀.persist x₀ t r a b k

theorem Warrant.smallStop : Say E i (fun L m => Ends L i (s.to m) (z₀.to m)) :=
  (h₀.book.terminal c₀.via.obeys c₀.note (Warrant.fits h₀ c₀) c₀.persist).congr
    (fun _ => .rfl)

end

end LocalFields
end AddressClosure
end Place

end

section
/-! A registered guard exposes a small truth value from the old domain if its reading
agrees with that value along every projection back to the domain. -/
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}

structure Spark (E : Base X) (i : Nat) (s : Booklet X) (P : Place.Row X) : Prop where
  held : Fixed E s.base i P
  cost : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (s.base.to m) u → Internal L i (s.width ∘ m) (s.kinds ∘ m) (atW (P ∘ m) u)

omit [Recipes] [WithTrees] in
theorem Spark.pull (a : Spark E i s P₀) (r : Arrow L E m) :
    Spark L i (s.to m) (P₀ ∘ m) :=
  ⟨a.held.pull r,fun t => a.cost (r.comp t)⟩

structure Exposes (E : Base X) (i : Nat) (s : Booklet X)
    (P : Place.Row X) (x : Obj X) : Prop extends Spark E i s P where
  typed : TermAt E x (localNames i s.base)
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {w : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π → Here L N w →
      (Has L (meaning i (s.base.to m) N π (x ∘ m)) w ↔
        Has L (reading N π (P ∘ m)) w)

omit [WithTrees] in
theorem Exposes.pull (a : Exposes E i s P₀ x) (r : Arrow L E m) :
    Exposes L i (s.to m) (P₀ ∘ m) (x ∘ m) :=
  ⟨a.toSpark.pull r,a.typed.pull r,fun t => a.reads (r.comp t)⟩

end Place.AddressClosure.LocalFields

end

section
/-! Implement the object terms and their interpretation at the atomic positions of the
inner field. -/
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}

def leaf (i : Nat) (M : Room X) (u : Obj X) :=
  Guard.atomic i (family i M.pt) (bright i M) u

omit [WithTrees] in
theorem leafMove (i : Nat) (M : Room X) (u : Obj X) (m : Y → X) :
    leaf i M u ∘ m = leaf i (M.to m) (u ∘ m) := by
  unfold leaf Guard.atomic
  rw [Guard.negateMove,Guard.counterMove]
  rfl

theorem leafTyped [Deep i] [Charged 0] (p : Site E i M) (u₀ : TermAt E u (family i M.pt)) :
    TermAt E (leaf i M u) (localNames i M) :=
  Guard.atomAt (localWords p).syntaxTy (alwaysOn p).typed u₀

theorem leafFrom [Charged 0] [Deep i] (k : Built E i s) (u₀ : TermAt E u (family i s.base.pt))
    (h : Spark E i s (right (words i s.base) u)) :
    Exposes E i s (right (words i s.base) u) (leaf i s.base u) := by
  refine ⟨h,leafTyped k.book.original.source u₀,?_⟩
  intro Y L m N π w r v w₀
  rw [leafMove]
  exact Guard.atom (Guard.along v) (Guard.litAlong v) (u₀.pull r) w₀

end Place.AddressClosure.LocalFields

end

section
/-! At every registered guard node, each legal branch supplies an atom that can be
transported. -/
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}

def horn (i : Nat) (M : Room X) (x j : Obj X) :=
  call (Ix i (family i M.pt) x) (family i M.pt) (gate i (family i M.pt) x) j

def horns (i : Nat) (M : Room X) (x : Obj X) :=
  Ix i (family i M.pt) x

def twig (i : Nat) (M : Room X) (x j : Obj X) :=
  call (Ix i (family i M.pt) x) (localNames i M) (child i (family i M.pt) x) j

end Place.AddressClosure.LocalFields

end

section
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}

section
/-! Register the branch atoms of each guard already in the table. Their parameters
range only over the width of the registered node. -/
variable {T D : Obj X}

def duel (i : Nat) (M : Room X) (u v : Obj X) :=
  Guard.conjoin i (family i M.pt) (bright i M) u v

def flare (i : Nat) (M : Room X) (x t : Obj X) :=
  duel i M (leaf i M (horn i M x t)) (twig i M x t)

omit [Book] [WithTrees] [WithComputation] in
theorem duelMove (i : Nat) (M : Room X) (u v : Obj X) (m : Y → X) :
    duel i M u v ∘ m = duel i (M.to m) (u ∘ m) (v ∘ m) :=
  Guard.conjoinMove i (family i M.pt) (bright i M) u v m

omit [WithTrees] [WithComputation] in
theorem flareMove (i : Nat) (M : Room X) (x t : Obj X) (m : Y → X) :
    flare i M x t ∘ m = flare i (M.to m) (x ∘ m) (t ∘ m) := by
  unfold flare
  rw [duelMove,leafMove]
  rfl

def Lamps (E : Base X) (i : Nat) (M : Room X) (W C : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (localNames i (M.to m)) →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) x →
    ∀ {u}, TermAt L u (horns i (M.to m) x) →
      Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m)
        (leaf i (M.to m) (horn i (M.to m) x u)) ∧
      Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m)
        (flare i (M.to m) x u)

omit [WithTrees] [WithComputation] in
theorem Lamps.pull (h : Lamps E i M W C) (r : Arrow L E m) :
    Lamps L i (M.to m) (W ∘ m) (C ∘ m) := fun t => h (r.comp t)

set_option maxHeartbeats 1200000 in
theorem Slots.lamps [Charged 0] [Deep i] (p : Slots E i O (localNames i M) T B A C D)
    (s : Site E i M) :
    Code E i O (fun L m W y => Lamps L i (M.to m) W (chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y)) := by
  obtain ⟨_,h⟩ := p.entry
  let a := famTy s.points
  let r := h.target.drop
  let b := VTree.size (a.wk r) h.target.var
  let d := r.comp b.drop
  let z := use (b.wk b.drop) (a.wk d)
    ((VTree.gates (a.wk r) h.target.var).pull b.drop) b.var
  let u := leafTyped (s.pull d) z
  let z' := use (b.wk b.drop) (h.target.wk d)
    ((VTree.children (a.wk r) h.target.var).pull b.drop) b.var
  let k := Guard.conjoinAt (localWords (s.pull d)) u z' (alwaysOn (s.pull d)).typed
  let t := Code.prev h (Code.input (h.big.wk r) b
    (Code.both (h.big.wk d) (Code.birth (h.pull d) u) (Code.birth (h.pull d) k)))
  refine t.deduce ?_
  intro Y L m W y _ _ e Z K n x f x₀ x₁ u₀ j
  have w := e f x₀ x₁ j
  rw [leafMove,Guard.conjoinMove,leafMove] at w
  exact w

end

section
/-! Register branch atoms in the same small domain as the candidate names and existing
questions, leaving room for further rules. -/
variable {a : Field X} {R : Rate X}

abbrev Supplement (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Obj Y → Obj Y → Prop

def Supply (E : Base X) (i : Nat) (M : Room X) (p : Supplement X) : Prop :=
  ∀ {O T B A C D : Obj X}, Slots E i O (localNames i M) T B A C D →
    Code E i O (fun L m W y =>
      p L m W (chain W (O ∘ m) (hold (U i)) (B ∘ m) y) (chain W (O ∘ m) (Name i (localNames i (M.to m))) (A ∘ m) y) (chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y))

theorem makeAtlasWith [Charged i] [Charged 0] [Deep i] (s : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (k : Inputs E i M f g u y)
    (j : Supplement X) (l₁ : Supply E i M j) :
    ∃ T b o W B A C D, Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t ∧
      Lamps E i M W C ∧ j E id W B A C := by
  obtain ⟨T,b,o,h⟩ := display s.toInOrder
  obtain ⟨_,l,_⟩ := h.embed (.refl _) s (.unit s.toInOrder)
  let d := (localWords v.source).syntaxTy
  obtain ⟨O,B,A,C,D,p⟩ := Slots.allocate (names d) h.form (Annotated.Layered.Mahlo.VTree.Guard.vacantAt d) l

  obtain ⟨_,a₀⟩ := p.branch
  obtain ⟨_,j⟩ := p.title
  let z := Code.both p.output (p.atlas h s v r)
    (Code.both p.output (p.load k) (Code.both p.output (Code.record a₀ j p₀)
      (Code.both p.output (p.lamps v.source) (l₁ p))))
  obtain ⟨_,_,_,e⟩ := z.derive p.output
  exact ⟨_,_,_,_,_,_,_,_,e (.refl _)⟩

end

section
/-! The same W-type of addresses accommodates a bounded binary relation whose
parameters are supplied later. -/
variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

def CanAsk (E : Base X) (i : Nat) (M : Room X) (W A C : Obj X)
    (P : Bounded.Code (k+2)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ : Fin k → Obj Y}, Arrow L E m →
    Bounded.Env L i (localNames i (M.to m)) ρ →
    AtCode L (sky i (M.to m)) (W ∘ m) (A ∘ m) ρ →
    ScopedPair L i (M.to m) (W ∘ m) (A ∘ m) (A ∘ m) (C ∘ m)
      (sky i (M.to m)) (sky i (M.to m)) (pred2 i (M.to m) P ρ)

omit [WithTrees] [WithComputation] in
theorem CanAsk.pull (p : CanAsk E i M W A C b₁) (r : Arrow L E m) :
    CanAsk L i (M.to m) (W ∘ m) (A ∘ m) (C ∘ m) b₁ := by
  intro Z K n θ v e u
  exact p (r.comp v) e u

def dossier (i : Nat) (M : Room X) (P : Bounded.Code (k+2)) : Supplement X :=
  fun L m W _ A C => CanAsk L i (M.to m) W A C P

theorem prepare [Deep i] (s : Site E i M) (P : Bounded.Code (k+2)) :
    Supply E i M (dossier i M P) := by
  intro O T B A C D t
  obtain ⟨_,a⟩ := t.title
  obtain ⟨_,b⟩ := t.entry
  refine (stockOf s P a b).deduce ?_
  intro Y L m W d _ _ v Z K n ρ r g e
  exact v r g e

end

end Place.AddressClosure.LocalFields

end

end Annotated.Layered.Mahlo
