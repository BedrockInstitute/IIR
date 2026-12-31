module

public import IIR.MahloStep.Parameters

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)

section
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
variable {a₀ a₁ : Obj X}

section
/-! Each recorded menu gives an accepted clause with a labelled input type. -/
def issued (i : Nat) (s : Booklet X) (f q : Obj X) :=
  Guard.accepted i s.base (deck i s.width) (issue i s.base s.width s.text f) q

def relativeRow (i : Nat) (s : Booklet X) (I : Obj X) (H : Place.Row X) (q : Obj X) :=
  funOf I (localNames i s.base) (issued i (s.to Prod.fst) (fun t => H t.1 t.2) (next q))

def tallied (i : Nat) (s : Booklet X) (I : Obj X) (H : Place.Row X) (q : Obj X) :=
  universalAtHome i s I (relativeRow i s I H q)

omit [WithTrees] in
theorem tallyMove (i : Nat) (s : Booklet X) (I : Obj X) (H : Place.Row X)
    (q : Obj X) (m : Y → X) :
    tallied i s I H q ∘ m = tallied i (s.to m) (I ∘ m) (H ∘ m) (q ∘ m) := rfl

def Listed (E : Base X) (i : Nat) (s : Booklet X) (q : Obj X) :=
  Recorded E i s.width s.kinds (printCard i s.width) (deck i s.width) q

omit [Recipes] [WithTrees] in
theorem Listed.pull (h : Listed E i s q) (r : Arrow L E m) :
    Listed L i (s.to m) (q ∘ m) := Recorded.pull h r

theorem Listed.issue [Deep i] (h : Listed E i s q) (k : Built E i s) (l : TermAt E f (line s.width s.width)) :
    Clause E i s (issued i s f q) := by
  let u := k.book.original.source
  let b := k.book.names.toBranches
  let v := b.base.menuType.data
  let t := b.issueAt l
  have z : Clause E i s (refusal i s.base (deck i s.width) (LocalFields.issue i s.base s.width s.text f) q) :=
    ⟨refusalTyped u v t (show Recorded _ _ _ _ _ _ _ from h).typed,
      Blocks.receipt k.book.blocks u v t (b.isScoped l) h⟩
  exact z.opposite k

theorem Listed.seen [Deep i] (h : Listed E i s q) (k : Built E i s)
    (l : TermAt E f (line s.width s.width)) (v : View E i i s.base N π)
    (w₀ : Here E N w) :
    Has E (meaning i s.base N π (issued i s f q)) w ↔
      Has E (Place.no N (exclude i s N π f q)) w :=
  Guard.acceptedTruth v k.baseOK.menuType.data (k.book.names.toBranches.issueAt l)
    (show Recorded _ _ _ _ _ _ _ from h).typed w₀

end

section
/-! Decode a bounded answer family as the corresponding statements in the original room. -/
def TypedRows (E : Base X) (s : Booklet X) (I : Obj X) (H : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (I ∘ m) →
      TermAt L (atW (H ∘ m) x) (line (s.width ∘ m) (s.width ∘ m))

omit [Recipes] [WithTrees] in
theorem TypedRows.pull (v : TypedRows E s I H) (r : Arrow L E m) :
    TypedRows L (s.to m) (I ∘ m) (H ∘ m) := fun a => v (r.comp a)

omit [WithTrees] in
theorem Questions.typed (v : Questions E i s z₀ I H) : TypedRows E s I H :=
  fun a x => (v a x).1

theorem Listed.onRow [Deep i] (h : Listed E i s q) (k : Built E i s)
    (b : Form E I i) (g : TypedRows E s I H) (x₀ : TermAt E x I) :
    EqAt E (call I (localNames i s.base) (relativeRow i s I H q) x) (issued i s (atW H x) q) (localNames i s.base) := by
  let u := (h.pull b.drop).issue (k.pull b.drop) (g b.drop b.var)
  exact Script.beta b (k.book.names.toBranches.form.wk b.drop) u.typed x₀

theorem Listed.bound [Deep i] (h : Listed E i s q) (k : Built E i s)
    (b : Form E I i) (l : Internal E i s.width s.kinds I) (g : TypedRows E s I H) :
    Sentences E i s I (relativeRow i s I H q) := by
  let d := k.book.names.toBranches.form
  let u := (h.pull b.drop).issue (k.pull b.drop) (g b.drop b.var)
  let v := funLam b d u.typed
  refine ⟨b,l,v,?_⟩
  intro Y L m t r t₀
  let h' := h.pull r
  let k' := k.pull r
  let y := h'.issue k' (g r t₀)
  exact ⟨use (b.wk r) (d.wk r) (v.pull r) t₀,
    transfer y.code (h'.onRow k' (b.wk r) (TypedRows.pull g r) t₀).rev⟩

theorem Listed.readBack [Deep i] (h : Listed E i s q) (k : Built E i s)
    (b : Form E I i) (l : Internal E i s.width s.kinds I) (g : TypedRows E s I H)
    (x₀ : TermAt E x I) (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (call I (localNames i s.base) (relativeRow i s I H q) x)) w ↔
      Has E (Place.no N (exclude i s N π (atW H x) q)) w := by
  let z := ((h.bound k b l g).each (.refl E) x₀).typed
  let y := (h.issue k (g (.refl E) x₀)).typed
  let e := (Guard.read v).guardEq z y (h.onRow k b g x₀) w₀
  exact Iff.trans ⟨fun a => a.byEq e,fun a => a.byEq e.rev⟩ (h.seen k (g (.refl E) x₀) v w₀)

end

end LocalFields
end AddressClosure
end Place

end

section
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}

section
/-! Interpret the small field along the given projection. Codes registered in the
original field express the guards in the small domain. -/
structure Foyer (E : Base X) (i : Nat) [Deep i] (s : Booklet X) (c : Counter X) : Prop where
  count : Counting E i s c
  branch : ∃ u, Alternatives E i s u
  lamps : Lamps E i s.base s.width s.text

def anchorPath (s : Booklet X) (c : Counter X) : Place.Row X := raw c.home s.route

def signAt (i : Nat) (s : Booklet X) (c : Counter X) (x : Obj X) :=
  meaning i s.base (c.room i) (anchorPath s c) x

def heardAt (i : Nat) (s : Booklet X) (c : Counter X) (g t : Obj X) :=
  signAt i s c (ticketOn i s g t)

omit [WithTrees] in
theorem Foyer.pull [Deep i] (h : Foyer E i s c) (r : Arrow L E m) :
    Foyer L i (s.to m) (c.to m) :=
  ⟨h.count.pull r,h.branch.elim (fun _ a => ⟨_,a.pull r⟩),Lamps.pull h.lamps r⟩

omit [WithTrees] in
theorem Foyer.booklet [Deep i] (h : Foyer E i s c) : Built E i s := h.count.table.known

theorem Foyer.reader [Deep i] (h : Foyer E i s c) :
    View E i i s.base (c.room i) (anchorPath s c) :=
  h.booklet.book.original.compose h.count.view

omit [WithTrees] in
theorem Foyer.clause [Deep i] (h : Foyer E i s c) (g₀ : TermAt E g (line s.width s.width))
    (t₀ : TermAt E t s.width) : Clause E i s (ticketOn i s g t) := by
  let z := h.booklet.book.names.toBranches
  let u := z.code g₀ t₀
  exact ⟨u,_,use z.base.small z.base.small g₀ t₀,u.same⟩

theorem Foyer.decision [Deep i] (h : Foyer E i s c)
    (g₀ : TermAt E g (line s.width s.width)) (t₀ : TermAt E t s.width) :
    Fixed E (c.room i) i (heardAt i s c g t) :=
  Guard.fixed (Guard.along h.reader) (h.clause g₀ t₀).typed

end

section
/-! Use the same old guards to interpret names, membership and equality in the small
inner field. -/
variable {I q : Obj X} {o₀ y₀ : Obj X}

def tableValues (i : Nat) (s : Booklet X) (c : Counter X) :=
  Guard.values i (family i s.base.pt) (c.room i) (forwards (c.room i) (anchorPath s c) (words i s.base))

def citizen (i : Nat) (s : Booklet X) := Name i (localNames i s.base)

def roster (i : Nat) (s : Booklet X) (o : Obj X) :=
  plainFamily i (localNames i s.base) o s.width s.names

structure LitRoom (E : Base X) (i : Nat) [Deep i] (s : Booklet X) (c : Counter X)
    (D : Grid X) (o : Obj X) : Prop where
  ready : Foyer E i s c
  owner : D = tableValues i s c
  stored : Clause E i s o
  lit : Lit E (localNames i s.base) (c.room i) D o

omit [WithTrees] in
theorem tableValuesMove (i : Nat) (s : Booklet X) (c : Counter X) (m : Y → X) :
    tableValues i s c ∘ m = tableValues i (s.to m) (c.to m) :=
  Guard.valueMove _ _ _ _ _

omit [WithTrees] in
theorem LitRoom.pull [Deep i] (h : LitRoom E i s c D₁ o₀) (r : Arrow L E m) :
    LitRoom L i (s.to m) (c.to m) (D₁ ∘ m) (o₀ ∘ m) :=
  ⟨h.ready.pull r,by rw [h.owner,tableValuesMove],h.stored.pull r,h.lit.pull r⟩

theorem LitRoom.sense [Deep i] (h : LitRoom E i s c D₁ o₀) :
    Sense E i i (localNames i s.base) (c.room i) D₁ := by
  rw [h.owner]
  exact Guard.read h.ready.reader

theorem LitRoom.all [Deep i] (h : LitRoom E i s c D₁ o₀) :
    Shows E i i (localNames i s.base) (c.room i) D₁ s.width (unrestricted i)
      s.names (roster i s o₀) :=
  h.sense.entire h.lit h.ready.booklet.baseOK.small h.ready.booklet.book.names.names

end

section
/-! Register a name with an always true guard in the same table and use it to package
the given parameters and lists. -/
theorem brightInside [Charged 0] [Deep i] (a : Foyer E i s c) :
    Lit E (localNames i s.base) (c.room i) (tableValues i s c) (sunrise i s.base) := by
  refine ⟨Annotated.Layered.Mahlo.VTree.Guard.vacantAt (famTy a.reader.source.points),?_⟩
  intro Y L m w r w₀
  change Has L (meaning i s.base (c.room i) (anchorPath s c) (sunrise i s.base) ∘ m) w
  rw [Guard.meaningMove,sunriseMove]
  exact Guard.trueAt (Guard.along (a.reader.pull r)) w₀

theorem Foyer.illuminate [Charged 0] [Deep i] (a : Foyer E i s c)
    (h : Hull.Has E (localNames i s.base) s.width s.text (sunrise i s.base)) :
    LitRoom E i s c (tableValues i s c) (sunrise i s.base) :=
  ⟨a,rfl,⟨(brightInside a).typed,h⟩,brightInside a⟩

end

end Place.AddressClosure.LocalFields

end

section
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}
namespace LocalFields
open ObjectTrees

section
variable {h : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
variable {a₀ a₁ : Obj X}

section
/-! Return a single registered answer to the projected family. -/
theorem Fulfilled.all [Deep i] (b : Fulfilled E i s z₀ a σ I H q)
    (k : Built E i s) (p : Warrant E i s z₀) (h : TypedRows E s I H)
    (t : Form E I i) (m₀ : Internal E i s.width s.kinds I)
    (l : Projection E i (s.atHome z₀) a σ) (r : Listed E i s q) :
    Through E i s z₀ a σ q (tallied i s I H q) := by
  intro Y L m d π w e d₀ j w₀ u c
  let v := ((Warrant.source k p).pull e).compose ((l.pull e).compose j).view
  unfold sent
  rw [tallyMove]
  refine ((r.pull e).bound (k.pull e) (t.wk e) (m₀.pull e) (TypedRows.pull h e) |>.read v w₀).mpr ?_
  intro Z K n x y x₀
  let f₀ := e.comp y
  have c' : Has K (absent i (s.to m) (z₀.to m) d (raw π (σ ∘ m)) (q ∘ m) ∘ n)
      (w ∘ n) := c.pull y
  rw [absentMove] at c'
  exact ((r.pull f₀).readBack (k.pull f₀) (t.wk f₀) (m₀.pull f₀) (TypedRows.pull h f₀)
    x₀ (v.pull y) (w₀.pull y)).mpr
      (b f₀ (d₀.pull y) (j.pull y) (w₀.pull y) (u.pull y) c' x₀)

theorem Questions.bill [Deep i] (h : Questions E i s z₀ I H) (k : Built E i s)
    (c : Alternatives E i s u) (p : Warrant E i s z₀)
    (t : Form E I i) (z : Internal E i s.width s.kinds I)
    (a₀ : Landing E i s y)
    (l : Projection E i (s.atHome z₀) (component s.ground id y) σ) :
    ∃ q, Listed E i s q ∧ Gain E i s z₀ (component s.ground id y) σ (tallied i s I H q) := by
  obtain ⟨v,θ,β,q,b,x⟩ := Questions.resolve h k c p t z a₀ l
  exact ⟨_,b.list,_,_,_,_,b,Fulfilled.all x k p (Questions.typed h) t z
    (l.compose b.toAge.down) b.list⟩

end

section
/-! At every permitted future, ruling out each possible menu produces a terminal response. -/
def NoList (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I : Obj X) (H : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : Obj Y},
    Arrow L E m → Listed L i (s.to m) q →
    Declines L i (s.to m) (z.to m) (tallied i (s.to m) (I ∘ m) (H ∘ m) q)

omit [WithTrees] in
theorem Questions.under (h : Questions E i s z₀ I H) (p : Warrant E i s z₀)
    (q : Warrant E i s z₁) (j : Proceed E i s z₀ z₁) :
    Questions E i s z₁ I H := by
  intro Y L m x r x₀
  obtain ⟨l,g⟩ := h r x₀
  refine ⟨l,?_⟩
  intro Z K n v b v₀ d w
  exact g b v₀ (Proceed.chain (p.pull (r.comp b)) (q.pull (r.comp b)) v₀ (j.pull (r.comp b)) d) w

theorem Questions.blocked [Deep i] (h : Questions E i s z₀ I H) (k : Built E i s)
    (c : Alternatives E i s u) (p : Warrant E i s z₀)
    (t : Form E I i) (z : Internal E i s.width s.kinds I) (d : NoList E i s z₀ I H) :
    Ends E i s z₀ := by
  intro Y L m x f j x₀ x₁ l
  refine p.finish k ?_ j x₀ x₁ l
  intro Z K n y σ r y₀ b
  obtain ⟨q,q₀,w⟩ := Questions.bill (Questions.pull h r) (k.pull r) (c.pull r)
    (p.pull r) (t.wk r) (z.pull r) y₀ b
  let a := q₀.bound (k.pull r) (t.wk r) (z.pull r) (TypedRows.pull (Questions.typed h) r)
  exact w.reclaim (k.pull r) (p.pull r) (a.aggregate (k.pull r)) b (d r q₀)

def Collected (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I : Obj X) (H : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y}, Arrow L E m →
    Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    NoList L i (s.to m) v (I ∘ m) (H ∘ m) → Ends L i (s.to m) v

theorem Questions.collect [Deep i] (h : Questions E i s z₀ I H) (k : Built E i s)
    (c : Alternatives E i s u) (p : Warrant E i s z₀)
    (t : Form E I i) (z : Internal E i s.width s.kinds I) :
    Collected E i s z₀ I H :=
  fun r v b => Questions.blocked (Questions.under (Questions.pull h r) (p.pull r) v b)
    (k.pull r) (c.pull r) v (t.wk r) (z.pull r)

end

end

section
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
variable {a₀ a₁ : Obj X}

section
/-! Seed the initial cone from an actual registered age over an old point. -/
structure Initial (E : Base X) (i : Nat) (s : Booklet X) (y g : Obj X) : Prop where
  landed : Landing E i s y
  site : Link E i s.origin (component s.ground id y) g
  keep : View E i i (component s.ground id y).room s.origin.room unitRow
  back : EqualMap E s.origin.room s.origin.room (via s.origin (component s.ground id y) g) unitRow

omit [Recipes] [WithTrees] in
theorem Initial.pull (a : Initial E i s y g) (r : Arrow L E m) :
    Initial L i (s.to m) (y ∘ m) (g ∘ m) :=
  ⟨a.landed.pull r,a.site.pull r,a.keep.pull r,EqualMap.pull a.back r⟩

omit [WithTrees] in
theorem Built.firstAge [Deep i] (k : Built E i s) : ∃ y g, Initial E i s y g := by
  obtain ⟨y,t,l,h⟩ := k.book.start
  let d := (h (.refl E) t t.same).promote
  refine ⟨_,_,⟨t,l⟩,d.down.asLink,d.start,?_⟩
  intro Y L m x r x₀
  exact expandGraph d.down.src.site d.down.dst.site d.down.view.maps r (d.start.maps r x₀)

def initialCone (s : Booklet X) (y x : Obj X) : Place.Row X :=
  right (component s.ground id y).room.rel x

omit [WithTrees] in
theorem Initial.form [Deep i] (a : Initial E i s y g) (k : Built E i s)
    (t : TermAt E f (line s.width s.width)) (x₀ : Here E s.origin.room x) :
    InForm E i s y g (atW (via s.origin (component s.ground id y) g) x) f (initialCone s y x) := by
  let d := a.site.obeys.view
  let p := a.keep.old x₀
  refine ⟨a.landed.age,a.landed.booked,a.site,d.old p,t,⟨d.target.paths p,?_,?_⟩,?_⟩
  · intro Y L m z w r z₀ w₀ j h
    exact d.target.chain r (p.pull r) z₀ w₀ h j
  · intro Y L m z r z₀
    let b := a.landed.pull r
    exact ((Atlas.stages k).roads r b.age b.booked).2 (p.pull r) z₀
  · intro Y L m z r z₀
    exact d.future r (p.pull r) z₀

end

section
/-! A vacuous note is rejected by every recorded menu. -/
structure Vacant (E : Base X) (i : Nat) (s : Booklet X) (f : Obj X) : Prop where
  typed : TermAt E f (line s.width s.width)
  none : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {w t : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π → Here L N w → TermAt L t (s.width ∘ m) →
      Has L (reflectsAt i (s.to m) N π (f ∘ m) t) w → Halt L N w

omit [WithTrees] in
theorem Vacant.pull (h : Vacant E i s f) (r : Arrow L E m) :
    Vacant L i (s.to m) (f ∘ m) := ⟨h.typed.pull r,fun j => h.none (r.comp j)⟩

theorem Clause.vacant [Deep i] (x₀ : Clause E i s x) (k : Built E i s)
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {w : Obj Y},
      Arrow L E m → View L i i (s.base.to m) N π → Here L N w →
      Has L (meaning i (s.base.to m) N π (x ∘ m)) w → Halt L N w) :
    ∃ f, Vacant E i s f := by
  obtain ⟨f,t⟩ := x₀.asConstant k
  refine ⟨_,t.fixed,?_⟩
  intro Y L m N π w u r v w₀ u₀ h
  have d := (k.pull r).book.names.toBranches.code (t.fixed.pull r) u₀
  exact b r v w₀ (h.byEq ((Guard.read v).guardEq d (x₀.typed.pull r) (t.same r u₀) w₀))

theorem Vacant.rejects [Deep i] (h : Vacant E i s f) (k : Built E i s)
    (v : View E i i s.base N π) (l : Listed E i s q)
    (w₀ : Here E N w) : Has E (exclude i s N π f q) w := by
  have t : Ready E i (deck i s.width) q := (show Recorded _ _ _ _ _ _ _ from l).typed
  refine denyAll k v h.typed t w₀ ?_
  intro Y L m y r y₀
  let b := cardTyped (k.pull r) (t.pull r) y₀
  let u := (k.pull r).book.names.toBranches.code (h.typed.pull r) b
  let a := v.pull r
  refine a.target.dismiss (Guard.fixed (Guard.along a) u).typed (w₀.pull r) ?_
  intro Z K n z j z₀ _ p
  unfold reflectsAt meaning at p
  rw [Guard.move] at p
  exact h.none (r.comp j) (a.pull j) z₀ (b.pull j) p

end

section
/-! A stop under a vacuous note transfers back to the original point. -/
theorem ReadyAt.backTo [Deep i] (p : ReadyAt E i s (component s.ground id y) π H f)
    (k : Built E i s) (l : Landing E i s y)
    (v : View E i i s.base (component s.ground id y).room π)
    (h : Vacant E i s f) (w₀ : Here E (component s.ground id y).room w)
    (r : Has E H w) : Halt E (component s.ground id y).room w := by
  obtain ⟨z,θ,τ,q,u,j⟩ := p.bill k l v
  let b := u.toAge
  let t := u.landed.ground k
  let a := b.start.old w₀
  have e := p.moves (.refl _) w₀ (b.down.view.old a) (b.back.backward (.refl _) w₀) r
  exact b.start.finish (.refl E) w₀
    (j (.refl E) t (.unit t.toInOrder) (.refl E) a e
      (h.rejects k (v.compose b.down.view) u.list a))

theorem Warrant.unpaid [Deep i] (p : Warrant E i s z₀) (k : Built E i s)
    (v : Vacant E i s z₀.note) (w₀ : Here E (s.atHome z₀).room w)
    (r : Has E (s.given i z₀) w) (e : Ends E i s z₀) :
    Halt E (s.atHome z₀).room w :=
  ReadyAt.backTo (y:=z₀.age) (readyAt k p e) k
    ⟨p.age,p.booked⟩ (Warrant.source k p) v w₀ r

end

end

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo
