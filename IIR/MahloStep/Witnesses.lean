module

public import IIR.MahloStep.Relativization

@[expose] public section

set_option autoImplicit false

section
/-! The disjunction operation has the interpretation required by the original table
under arbitrary changes of field and satisfies both object-level β equations. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

omit [WithComputation] in
theorem sound (i : Nat) [Deep i] (M : Room X) : SoundChoice E i M (Outer.join i M) := by
  intro Y L m N π x y r v x₀ y₀
  exact joinReads v x₀ y₀

omit [WithComputation] in
theorem joinBeta [Deep i] (s : View E i i M N π) (x₀ : TermAt E x (localNames i M))
    (y₀ : TermAt E y (localNames i M)) :
    EqAt E (call (localNames i M) (localNames i M) (call (localNames i M) (line (localNames i M) (localNames i M)) (Outer.join i M) x) y) (eitherGuard i M x y) (localNames i M) := by
  let a := (localWords s.source).namesTy
  let l := (funSpace a a).level (Nat.max_self _)
  let r := a.wk a.drop
  let k := (eitherAt (s.pull (a.drop.comp r.drop)) (a.var.pull r.drop) r.var).code
  have h := Script.beta a (l.wk a.drop) (funLam r r k) x₀
  have h₁ := (eitherAt (s.pull a.drop) (x₀.pull a.drop) a.var).code
  exact (applyEq a r h y₀ y₀.same).thenEq (Script.beta a r h₁ y₀)

end Coexist
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

/-! In a given question, combine the registered matrix with the old refusal using the
original judgements. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

omit [WithComputation] in
theorem extension [Deep i] (s : View E i i M N π)
    (h : TermAt E f (line (candidates i M) (queries i M))) (v : TermAt E g (queries i M))
    (x₀ : TermAt E x (candidates i M)) (y₀ : TermAt E y (candidates i M)) :
    EqAt E (call (candidates i M) (localNames i M) (call (candidates i M) (queries i M) (extended i M (candidates i M) f g) x) y)
      (eitherGuard i M (call (candidates i M) (localNames i M) (call (candidates i M) (queries i M) f x) y) (call (candidates i M) (localNames i M) g y)) (localNames i M) := by
  let a := (Guard.read s).namesTy
  let c := (localWords s.source).namesTy
  let u := use a (queryType s.source) h x₀
  let p := use (a.wk a.drop) (c.wk a.drop) (u.pull a.drop) a.var
  let q := use (a.wk a.drop) (c.wk a.drop) (v.pull a.drop) a.var
  let j := extendedBeta s a h v x₀
  exact (applyEq a (c.wk a.drop) j y₀ y₀.same).thenEq
    (Script.beta a (c.wk a.drop) (eitherAt (s.pull a.drop) p q).code y₀)

omit [WithComputation] in
theorem scopedAt [Deep i] (s : View E i i M N π)
    (h : AddressClosure.LocalFields.Inputs E i M g f (Outer.join i M) t)
    (r : Loaded E i M W A C g f (Outer.join i M) t)
    (x₀ : TermAt E x (candidates i M)) (x₁ : Hull.Has E (candidates i M) W A x)
    (y₀ : TermAt E y (candidates i M)) (y₁ : Hull.Has E (candidates i M) W A y) :
    Hull.Has E (localNames i M) W C (call (candidates i M) (localNames i M) (call (candidates i M) (queries i M) (extended i M (candidates i M) f g) x) y) := by
  let a := (Guard.read s).namesTy
  let c := (localWords s.source).namesTy
  let u := use a c (use a (queryType s.source) h.ask x₀) y₀
  let v := use a c h.old y₀
  have p := r.ask (.refl _) x₀ x₁ (.refl _) y₀ y₁
  have q := r.old (.refl _) y₀ y₁
  have d := r.join (.refl _) u p (.refl _) v q
  exact AddressClosure.LocalFields.transfer d
    ((joinBeta s u v).thenEq (extension s h.ask h.old x₀ y₀).rev)

end Coexist
end VTree.Guard.Outer

end Annotated.Layered.Mahlo

end

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}
variable {I q : Obj X} {o₀ y₀ : Obj X}

/-! The full table of addresses accommodates every registered list presented to it. -/
namespace Banner

def sheet (i : Nat) (s : Booklet X) := tag i (citizen i s) s.width s.names

def Input (E : Base X) (i : Nat) (s : Booklet X) (f : Obj X) :=
  TermAt E f (question i s.base (citizen i s)) ∧
  Scoped E i s.base s.width s.names s.text (citizen i s) f

omit [WithTrees] in
theorem Input.pull (h : Input E i s f) (r : Arrow L E m) :
    Input L i (s.to m) (f ∘ m) := ⟨h.1.pull r,Scoped.pull h.2 r⟩

theorem data [Deep i] (a : Built E i s) : Form E (citizen i s) (i+1) :=
  names a.book.names.form

theorem sheetAt [Deep i] (a : Built E i s) : Ready E i (citizen i s) (sheet i s) :=
  tagAt (data a) a.baseOK.small a.book.names.names

theorem covers [Deep i] (a : Built E i s)
    (p : Recorded E i s.width s.kinds s.names (citizen i s) t) :
    Includes E i (citizen i s) t (sheet i s) := by
  intro Y L m x r x₀
  obtain ⟨u,u₀,k⟩ := p.slots r x₀
  let a' := a.pull r
  let d := data a'
  let b := a'.baseOK.small
  let h := a'.book.names.names
  exact ⟨_,u₀.conv (tagBeta d b h).rev,k.rev.thenEq (tagged d b h u₀).rev⟩

end Banner

section
variable {a d e : Field X} {τ : Place.Row X} {d₀ : Cases X}
namespace Banner

section
/-! Restrict denial of the full table to any small list and obtain an address for the
formula of that list. -/
def utter (i : Nat) (s : Booklet X) (f t : Obj X) :=
  refusal i s.base (citizen i s) f t

theorem statement [Deep i] (a : Built E i s) (f₀ : Input E i s f)
    (p : Recorded E i s.width s.kinds s.names (citizen i s) t) :
    Clause E i s (utter i s f t) :=
  ⟨refusalTyped a.book.original.source (data a) f₀.1 p.typed,
    Blocks.receipt a.book.blocks a.book.original.source (data a) f₀.1 f₀.2 p⟩

theorem restricted [Charged 0] [Deep i] (a : Foyer E i s c) (f₀ : Input E i s f)
    (p : Recorded E i s.width s.kinds s.names (citizen i s) t)
    (w₀ : Here E (c.room i) w)
    (h : Has E (reject i s.base (c.room i) (anchorPath s c) (citizen i s) f (sheet i s)) w) :
    Insists E i s (c.entry w) (utter i s f t) := by
  let k := a.booklet
  let d := data k
  let u := a.reader
  have e : Parallel E s.base (c.room i) (anchorPath s c) (anchorPath s c) :=
    ⟨fun r v => u.source.stay r (u.maps r v),fun r v => u.source.stay r (u.maps r v)⟩
  obtain ⟨_,q,_⟩ := a.count.projection
  have v := restrictMenu u (OpenMap.identity q.toInOrder) a.count.coded u e
    d f₀.1 p.typed (sheetAt k) (covers k p) w₀ h
  have l := (refusalTruth u d f₀.1 p.typed w₀).mpr v
  intro Y L m z j z₀ e₀ d₀ Z K n b v r b₀ v₀ p₀
  exact (a.truth w₀ (statement k f₀ p)).mpr l j z₀ e₀ d₀ r b₀ v₀ p₀

end

section
/-! Starting at any previously reached stage, obtain a small registered list only for
the question now being asked. -/
def Ask (E : Base X) (i : Nat) (s : Booklet X) (H : Place.Row X) (f : Obj X) :=
  Pending E i s.origin s.token s.ground s.width s.kinds s.date s.names
    (citizen i s) (submit i s.base s.route H (citizen i s) f)

omit [WithTrees] in
theorem Ask.pull (u : Ask E i s H f) (r : Arrow L E m) :
    Ask L i (s.to m) (H ∘ m) (f ∘ m) := by
  intro Z K n x y b h t l
  exact u (r.comp b) h t l

def Granted (E : Base X) (i : Nat) (s : Booklet X) (a : Field X)
    (π H : Place.Row X) (f t : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d σ →
    submit i s.base s.route H (citizen i s) f L m d (raw σ (π ∘ m)) (t ∘ m)

theorem obtainAt [Deep i] (a : Built E i s) (f₀ : Input E i s f)
    (h₀ : Fits E s.origin.room i H) (l : Travels E s.origin.room H)
    (h : Ask E i s H f) (y₀ : Landing E i s y)
    (v : Projection E i s.origin (component s.ground id y) π) :
    ∃ t θ τ q, Landing E i s t ∧
      Enlarges E i (component s.ground id y) (component s.ground id t) θ τ ∧
      Recorded E i s.width s.kinds s.names (citizen i s) q ∧
      Granted E i s (component s.ground id t) (raw θ π) H f q := by
  let j := v.asLink
  obtain ⟨t,_,u,_,q,t₀,t₁,_,act₀,p⟩ := h (.refl E) y₀.age y₀.booked j
  let e := act₀.enlarge
  let d := j.obeys.compose e.link.obeys
  let z := v.compose e.link.obeys
  have eq : EqualMap E s.origin.room (component s.ground id t).room
      (raw (via (component s.ground id y) (component s.ground id t) u)
        (via s.origin (component s.ground id y)
          (graph s.origin.room (component s.ground id y).room π)))
      (raw (via (component s.ground id y) (component s.ground id t) u) π) := by
    intro Y L m w b w₀
    exact expandGraph v.src.site v.dst.site v.view.maps b (e.link.obeys.view.maps b w₀)
  have k : Refund E i s.origin (citizen i s)
      (submit i s.base s.route H (citizen i s) f) :=
    (Registering.basis a.book.original (data a) f₀.1).refund h₀ l
  refine ⟨_,_,_,_,⟨t₀,t₁⟩,e.back,p,?_⟩
  intro Y L m w σ b w₀ w₁ Z K n x c x₀ g₀ n₀
  exact Duplex.allAt k (data a) z p.typed
    (Refund.change k (data a) d z eq p.typed (Duplex.fromAction k (data a) j act₀)) b w₀ w₁ c x₀ g₀ n₀

end

section
/-! A guard from the original field persists along the later projection back to it.
This supplies the reading of a reply on the small list. -/
theorem Granted.carried [Deep i] (k : Built E i s) (p : Warrant E i s z₀)
    (f₀ : Input E i s f) (q₀ : Ready E i (citizen i s) q)
    (g : Granted E i s a (raw π (via s.origin (s.atHome z₀) z₀.via)) H f q)
    (u : Projection E i (s.atHome z₀) a π)
    (l : Travels E s.origin.room H) (h : Has E H z₀.anchor)
    (b : Ground E i d) (v : Projection E i a d σ) (w₀ : Here E d.room w)
    (z : Has E (s.given i z₀) (atW π (atW σ w))) :
    Has E (sent i s z₀ d (raw σ π) (reverseOf i s (utter i s f q))) w := by
  let j := u.compose v
  let y := p.via.obeys.compose j
  let e := k.book.original.compose y.view
  apply (acceptedTruth e (data k) f₀.1 q₀ w₀).mpr
  refine b.site.dismiss (Registering.valid e (data k) f₀.1 q₀).typed w₀ ?_
  intro Y L m x r x₀ t a₀
  let v₀ := j.view.maps r x₀
  let i₀ := p.persist r (j.view.maps r (w₀.pull r)) v₀
    (j.view.future r (w₀.pull r) x₀ t) (z.pull r)
  let h₁ := l r (p.anchor.pull r) (y.view.maps r x₀) (p.valid r v₀ i₀) (h.pull r)
  rw [moveReject] at a₀
  exact g r (b.pull r) (v.pull r) (.refl _) x₀ h₁ a₀

end

section
/-! At each successor, the original active question yields stopping from a refusal
together with the list of replies. -/
omit [WithTrees] in
theorem Granted.pull (g : Granted E i s a π H f q) (r : Arrow L E m) :
    Granted L i (s.to m) (a.to m) (π ∘ m) (H ∘ m) (f ∘ m) (q ∘ m) := by
  intro Z K n d σ j h v T N t x u w e y
  exact g (r.comp j) h v u w e y

theorem charge [Deep i] (k : Built E i s) (p : Warrant E i s z₀)
    (f₀ : Input E i s f)
    (q₀ : Recorded E i s.width s.kinds s.names (citizen i s) q)
    (g : Granted E i s (component s.ground id y) (raw π (via s.origin (s.atHome z₀) z₀.via)) H f q)
    (y₀ : Landing E i s y) (u : Projection E i (s.atHome z₀) (component s.ground id y) π)
    (l : Travels E s.origin.room H) (h : Has E H z₀.anchor)
    (d : Declines E i s z₀ (reverseOf i s (utter i s f q))) :
    EndBelow E i s z₀ (component s.ground id y) π := by
  let a := (statement k f₀ q₀).opposite k
  obtain ⟨v,θ,τ,t,b,c⟩ := Declines.gain d k p a y₀ u
  refine ⟨_,_,_,_,b.landed,b.toAge,b.list,?_⟩
  intro Y L m x r x₀ z t₀
  let w := (b.landed.ground k).pull r
  let j := b.toAge.down.pull r
  let a₀ := a.pull r
  let e := ((Warrant.source k p).pull r).compose ((u.pull r).compose j).view
  let a₁ := Granted.carried (k.pull r) (p.pull r) (f₀.pull r) (q₀.typed.pull r)
    (Granted.pull g r) (u.pull r) (l.pull r) (h.pull r) w j x₀ z
  change Has L (absent i s z₀ (component s.ground id v) (raw θ π) t ∘ m) x at t₀
  rw [absentMove] at t₀
  let a₂ := c r w (.unit w.toInOrder) x₀ z t₀
  exact w.site.against (Guard.fixed (Guard.along e) a₀.typed).typed x₀
    ((a₀.negated e x₀).mp a₂) a₁

end

section
/-! Recover stopping entry by entry, without assuming that the width of the entire
table belongs to the subdomain. -/
theorem before [Deep i] (k : Built E i s) (p : Warrant E i s z₀)
    (f₀ : Input E i s f) (h₀ : Fits E s.origin.room i H) (l : Travels E s.origin.room H)
    (h : Has E H z₀.anchor) (b : Ask E i s H f)
    (d : ∀ {q}, Recorded E i s.width s.kinds s.names (citizen i s) q →
      Declines E i s z₀ (reverseOf i s (utter i s f q)))
    (y₀ : Landing E i s y) (u : Projection E i (s.atHome z₀) (component s.ground id y) π) :
    EndBelow E i s z₀ (component s.ground id y) π := by
  obtain ⟨_,_,_,_,v₀,j,q₀,r⟩ := obtainAt k f₀ h₀ l b y₀ (p.via.obeys.compose u)
  obtain ⟨_,_,_,_,a,t,m,w⟩ := charge k p f₀ q₀ r v₀ (u.compose j.down) l h (d q₀)
  exact ⟨_,_,_,_,a,Duplex.stack j t,m,w⟩

end

section
/-! The original refusal rules out a positive reply on any list presented later. -/
theorem noReceipt [Deep i] (k : Built E i s) (p : Warrant E i s z₀) (x₀ : Clause E i s x)
    (h : Insists E i s z₀ x) : Declines E i s z₀ (reverseOf i s x) := by
  intro Y L m v r v₀ j u
  have e : Insists L i (s.to m) v (x ∘ m) := Proceed.withTruth (p.pull r) v₀ j (Insists.pull h r)
  intro Z K n a b β d h₁ h₂
  exact e (.refl L) v₀ (Proceed.stay v₀)
    ((Clause.negative (k.pull r) v₀ (x₀.pull r)).mp
      (HereNow.entails (k.pull r) ((x₀.opposite k).typed.pull r) u)) β d h₁ h₂

theorem opposed [Charged 0] [Deep i] (a : Foyer E i s c) (f₀ : Input E i s f)
    (p : Recorded E i s.width s.kinds s.names (citizen i s) t)
    (w₀ : Here E (c.room i) w)
    (h : Has E (reject i s.base (c.room i) (anchorPath s c) (citizen i s) f (sheet i s)) w) :
    Declines E i s (c.entry w) (reverseOf i s (utter i s f t)) :=
  noReceipt a.booklet (a.count.actual w₀) (statement a.booklet f₀ p) (restricted a f₀ p w₀ h)

end

section
/-! Answer one question under the original guard at the given W-address, allowing
arbitrary changes of context. -/
theorem point [Charged 0] [Deep i] (a : Foyer E i s c) (f₀ : Input E i s f)
    (h₀ : Fits E s.origin.room i H) (l : Travels E s.origin.room H)
    (b : Ask E i s H f) (w₀ : Here E (c.room i) w)
    (h : Has E H (atW c.home w))
    (d : Has E (reject i s.base (c.room i) (anchorPath s c) (citizen i s) f (sheet i s)) w) :
    Halt E (c.room i) w := by
  refine (a.count.finished w₀).mpr ?_
  intro T N t u v β u₀ n j
  refine (a.count.actual w₀).finish a.booklet ?_ β u₀ n j
  intro Y L m y π r y₀ e
  have d₁ : Has L (reject i s.base (c.room i) (anchorPath s c) (citizen i s) f (sheet i s) ∘ m)
      (w ∘ m) := d.pull r
  rw [moveReject] at d₁
  let z := a.pull r
  refine before z.booklet (z.count.actual (w₀.pull r)) (f₀.pull r)
    (h₀.pull r) (l.pull r) (h.pull r) (Ask.pull b r) ?_ y₀ e
  intro q p U V n z' o k g g₀ K B r₀ y₁ y₂ a₁ a₂ a₃ a₄
  exact opposed z (f₀.pull r) p (w₀.pull r) d₁ o k g g₀ a₁ a₂ a₃ a₄

end

section
/-! The registered input family and the original field guard determine the initial
question. The table supplies the evidence needed to wait for a reply. -/
def jobsFor (i : Nat) (M : Room X) (π H : Place.Row X) (f : Obj X) : Rate X :=
  assignments i M π (fun q _ => H q) (Name i (localNames i M)) (Name i (localNames i M)) f

structure Tasks (E : Base X) (i : Nat) (s : Booklet X) (H : Place.Row X) (f : Obj X) : Prop where
  typed : TermAt E f (line (citizen i s) (question i s.base (citizen i s)))
  range : ScopedPair E i s.base s.width s.names s.names s.text
    (citizen i s) (citizen i s) f
  guard : Fits E s.origin.room i H
  rises : Travels E s.origin.room H
  law : Eq (α := Rate X) s.rate (jobsFor i s.base s.route H f)

omit [WithTrees] in
theorem Tasks.pull (a : Tasks E i s H f) (r : Arrow L E m) :
    Tasks L i (s.to m) (H ∘ m) (f ∘ m) := by
  refine ⟨a.typed.pull r,ScopedPair.pull a.range r,a.guard.pull r,a.rises.pull r,?_⟩
  unfold Booklet.to
  rw [a.law]
  rfl

theorem queryData [Deep i] (a : Built E i s) :
    Form E (question i s.base (citizen i s)) (i+1) :=
  (funSpace (data a) (localWords a.book.original.source).namesTy).level (Nat.max_self _)

theorem Tasks.onResident [Deep i] (b : Tasks E i s H f) (a : Built E i s)
    (x₀ : Resident E i s x) : Input E i s (call (citizen i s) (question i s.base (citizen i s)) f x) :=
  ⟨use (data a) (queryData a) b.typed x₀.typed,b.range (.refl _) x₀.typed x₀.code⟩

omit [WithTrees] in
theorem Tasks.request [Deep i] (b : Tasks E i s H f) (a : Built E i s)
    (x₀ : Resident E i s x) : Ask E i s H (call (citizen i s) (question i s.base (citizen i s)) f x) := by
  intro Y L m u v r u₀ u₁ v₀
  have t := a.toClock.supply x₀.typed x₀.code r u₀ u₁ v₀
  rw [b.law] at t
  exact t

end

end Banner

end

end Place.AddressClosure.LocalFields
end Annotated.Layered.Mahlo
