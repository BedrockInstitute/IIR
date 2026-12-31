module

public import IIR.MahloStep.Tracking

@[expose] public section

set_option autoImplicit false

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

section
variable {I q : Obj X} {o₀ y₀ : Obj X}

section
/-! Each registered name belongs to the full table. A name assembled using the family
of list widths also has an address in the table. -/
theorem Resident.member [Deep i] (h : Resident E i s x) (b : LitRoom E i s c D₁ o₀)
    (w₀ : Here E (c.room i) w) :
    Has E (VTree.member i i (localNames i s.base) (c.room i) D₁ x (roster i s o₀)) w := by
  obtain ⟨_,l,e⟩ := h.code
  exact b.sense.each b.lit b.ready.booklet.baseOK.small b.ready.booklet.book.names.names
    w₀ l h.typed e

theorem LitRoom.bundle [Deep i] (h : LitRoom E i s c D₁ o₀) (b : Form E I i)
    (d : Internal E i s.width s.kinds I) (g₀ : TermAt E g (line I (citizen i s)))
    (v : Hull.Each b (citizen i s) s.width s.names g) :
    Resident E i s (plainFamily i (localNames i s.base) o₀ I g) := by
  let a := h.ready.booklet.book.names
  let t := h.stored.typed
  let l := funLam b a.form (t.pull b.drop)
  refine ⟨(h.sense.entire h.lit b g₀).code,a.bundle (.refl _) b d l ?_ g₀ v⟩
  let j := b.wk b.drop
  let e := Script.beta j (a.form.wk (b.drop.comp j.drop)) (t.pull (b.drop.comp j.drop)) b.var
  exact transfer (h.stored.pull b.drop).code e.rev

def selections (i : Nat) (s : Booklet X) (q : Obj X) :=
  funOf (itemsIn i s q) (citizen i s) (call (next s.width) (next (citizen i s)) (next s.names) (cardAt i (s.to Prod.fst) (next q) Prod.snd))

def pouch (i : Nat) (s : Booklet X) (t q : Obj X) :=
  plainFamily i (localNames i s.base) t (itemsIn i s q) (selections i s q)

end

section
/-! Decode a given list as a set of registered names, retaining the original name at
each entry. -/
omit [WithTrees] in
theorem Listed.positions [Deep i] (h : Listed E i s q) (b : Built E i s) :
    Form E (itemsIn i s q) i ∧ Internal E i s.width s.kinds (itemsIn i s q) := by
  let l := (show Recorded _ _ _ _ _ _ _ from h)
  exact ⟨arity b.baseOK.menuType.data l.typed,l.width⟩

theorem Listed.selections [Deep i] (h : Listed E i s q) (b : Built E i s) :
    TermAt E (LocalFields.selections i s q) (line (itemsIn i s q) (citizen i s)) := by
  let v := (h.positions b).1
  let u := b.pull v.drop
  exact funLam v (names b.book.names.form)
    (Built.resident u (Listed.card (Listed.pull h v.drop) u v.var)).typed

theorem Listed.convert [Deep i] (h : Listed E i s q) (b : Built E i s)
    (t₀ : TermAt E t (itemsIn i s q)) :
    EqAt E (call (itemsIn i s q) (citizen i s) (LocalFields.selections i s q) t) (call s.width (citizen i s) s.names (cardAt i s q t)) (citizen i s) := by
  let v := (h.positions b).1
  let u := b.pull v.drop
  let k := (Built.resident u (Listed.card (Listed.pull h v.drop) u v.var)).typed
  exact Script.beta v ((names b.book.names.form).wk v.drop) k t₀

theorem Listed.packed [Deep i] (h : Listed E i s q) (a : LitRoom E i s c D₁ o₀) :
    Resident E i s (pouch i s o₀ q) := by
  let b := a.ready.booklet
  obtain ⟨v,d⟩ := h.positions b
  let g := b.pull v.drop
  let k := Listed.pull h v.drop
  exact a.bundle v d (h.selections b)
    (transfer (g.resident (Listed.card k g v.var)).code (Listed.convert k g v.var).rev)

theorem Listed.enclosed [Deep i] (h : Listed E i s q) (a : LitRoom E i s c D₁ o₀)
    (w₀ : Here E (c.room i) w) (t₀ : TermAt E t (itemsIn i s q)) :
    Has E (VTree.member i i (localNames i s.base) (c.room i) D₁
      (call s.width (citizen i s) s.names (cardAt i s q t)) (pouch i s o₀ q)) w := by
  let b := a.ready.booklet
  let u := b.resident (h.card b t₀)
  exact a.sense.each a.lit (h.positions b).1 (h.selections b) w₀ t₀ u.typed (h.convert b t₀)

end

section
/-! Fix a registered binary question. Its semantic condition applies to pairs of
parameters that are both registered. -/
structure LocalAsk (E : Base X) (i : Nat) [Deep i] (s : Booklet X) (c : Counter X)
    (D : Grid X) (o : Obj X) (A : Place.Matrix X) (f : Obj X) : Prop where
  room : LitRoom E i s c D o
  verdict : Regular E i i (localNames i s.base) (c.room i) D A
  typed : TermAt E f (line (citizen i s) (line (citizen i s) (localNames i s.base)))
  installed : ScopedPair E i s.base s.width s.names s.names s.text (citizen i s) (citizen i s) f
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    Resident L i (s.to m) x → Resident L i (s.to m) y → Here L ((c.room i).to m) w →
    (Has L (signAt i (s.to m) (c.to m) (call (citizen i (s.to m)) (localNames i (s.base.to m)) (call (citizen i (s.to m)) (question i (s.base.to m) (citizen i (s.to m))) (f ∘ m) x) y)) w ↔
      Has L (holds (A ∘ m) x y) w)

omit [WithTrees] in
theorem LocalAsk.pull [Deep i] (h : LocalAsk E i s c D₁ o₀ A₁ f) (r : Arrow L E m) :
    LocalAsk L i (s.to m) (c.to m) (D₁ ∘ m) (o₀ ∘ m) (A₁ ∘ m) (f ∘ m) :=
  ⟨h.room.pull r,h.verdict.pull r,h.typed.pull r,ScopedPair.pull h.installed r,fun k => h.read (r.comp k)⟩

def SmallAnswer (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (A : Place.Matrix X) (x g : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t w : Obj Y}, Arrow L E m →
    TermAt L t (s.width ∘ m) → Here L ((c.room i).to m) w →
    (Has L (heardAt i (s.to m) (c.to m) (g ∘ m) t) w ↔
      Has L (holds (A ∘ m) (x ∘ m) (call (s.width ∘ m) (citizen i (s.to m)) (s.names ∘ m) t)) w)

theorem LocalAsk.one [Deep i] (a : LocalAsk E i s c D₁ o₀ A₁ f)
    (x₀ : Resident E i s x) :
    ∃ g, TermAt E g (line s.width s.width) ∧ SmallAnswer E i s c A₁ x g := by
  let b := a.room.ready.booklet.book.names.toBranches
  obtain ⟨g,v⟩ := b.obtainUnary (a.installed (.refl E) x₀.typed x₀.code)
  refine ⟨_,v.small,?_⟩
  intro Y L m t w r t₀ w₀
  let z := a.pull r
  let p := z.room.ready.booklet.resident t₀
  let l := z.room.sense
  let y := l.namesTy
  let u := l.syntaxTy
  let j := use y (funSpace y u) z.typed (x₀.typed.pull r)
  let e := l.guardEq ((b.pull r).code (v.small.pull r) t₀) (use y u j p.typed)
    (v.agrees r t₀) w₀
  have q := a.read r (x₀.pull r) p w₀
  have k := z.room.owner
  rw [k] at e
  exact Iff.trans ⟨fun t => t.byEq e,fun t => t.byEq e.rev⟩ q

end

section
/-! On the inner field these questions agree pointwise with the readings of the
formula at its two arguments. -/
variable {d₀ : Cases X} {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

def collectionTest (i : Nat) (s : Booklet X) (c : Counter X) (D : Grid X)
    (P : Bounded.Code (k+2)) (ρ : Fin k → Obj X) :=
  Bounded.binary i i (localNames i s.base) (c.room i) D P ρ

theorem LitRoom.fixedMatrix [Deep i] (h : LitRoom E i s c D₁ o₀)
    (u : Bounded.Env E i (localNames i s.base) ρ)
    (a : AtCode E (citizen i s) s.width s.names ρ)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    LocalAsk E i s c D₁ o₀ (collectionTest i s c D₁ b₁ ρ) (pred2 i s.base b₁ ρ) := by
  let z := h.ready.reader.source
  refine ⟨h,Bounded.regular h.sense b₁ u,pred2Typed z b₁ u,b (.refl E) u a,?_⟩
  intro Y L m x y w r x₀ y' w₀
  let k := names (localWords z).namesTy
  have v := Guard.respond b₁ u k k.var r (h.ready.reader.pull r) x₀.typed y'.typed w₀
  unfold collectionTest
  rw [Bounded.binaryChange,Bounded.binaryAt,h.owner,tableValuesMove]
  exact v

end

section
/-! Make the question conditional on visibility of the input. If the input is
invisible, any registered position can serve for that row. -/
theorem Together.rightIf [Deep i] (h : Together E i s f g v) (a : Foyer E i s c)
    (t₀ : TermAt E t s.width) (w₀ : Here E (c.room i) w)
    (p : Has E (Place.no (c.room i) (heardAt i s c f t)) w)
    (q : Has E (heardAt i s c v t) w) :
    Has E (heardAt i s c g t) w := by
  let z := a.count.site
  let l := a.decision h.extra t₀
  let d := a.decision h.result t₀
  refine l.extract w₀ (z.dismiss (z.fitsNo l.typed) w₀ ?_)
  intro Y L m y r y₀ b e
  let k := a.pull r
  let u := z.goNo (a.decision h.prior t₀).typed r (w₀.pull r) y₀ b (p.pull r)
  let v₁ := d.move r (w₀.pull r) y₀ b (q.pull r)
  change Has L (Place.no ((c.room i).to m) (heardAt i s c f t ∘ m)) y at u
  change Has L (Place.no ((c.room i).to m) (heardAt i s c g t ∘ m)) y at e
  rw [heardMove] at u e v₁
  exact k.count.site.against (k.decision (h.result.pull r) (t₀.pull r)).typed y₀
    ((h.pull r).refuse k.booklet k.reader (t₀.pull r) y₀ u e) v₁

def Masked (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (A : Place.Matrix X) (x t g : Obj X) :=
  ∃ f u, Together E i s f u g ∧
    Copies E i s (reverseOf i s (condition i s x t)) f ∧
    SmallAnswer E i s c A (offspring i s x t) u

omit [WithTrees] in
theorem Masked.pull (p : Masked E i s c A₁ x t g) (r : Arrow L E m) :
    Masked L i (s.to m) (c.to m) (A₁ ∘ m) (x ∘ m) (t ∘ m) (g ∘ m) := by
  obtain ⟨_,_,k,v,b⟩ := p
  exact ⟨_,_,k.pull r,v.pull r,fun j => b (r.comp j)⟩

omit [WithTrees] in
theorem Masked.typed (p : Masked E i s c A₁ x t g) :
    TermAt E g (line s.width s.width) :=
  p.elim fun _ h => h.elim fun _ e => e.1.result

theorem LocalAsk.masked [Deep i] (h : LocalAsk E i s c D₁ o₀ A₁ f)
    (p : Resident E i s x) (t₀ : TermAt E t (folio i s x)) :
    ∃ g, Masked E i s c A₁ x t g := by
  let a := h.room.ready
  obtain ⟨l,u⟩ := p.unpack a.booklet t₀
  obtain ⟨_,k⟩ := (u.opposite a.booklet).asConstant a.booklet
  obtain ⟨_,y,z⟩ := h.one l
  obtain ⟨_,v⟩ := a.branch
  obtain ⟨_,j⟩ := v.collect a.booklet k.fixed y
  exact ⟨_,_,_,j,k,z⟩

end

section
/-! Denial of visibility has the same reading for each candidate. When the input is
visible, a reply to the conditional question gives a reply to the original one. -/
theorem Copies.suppose [Deep i] (u : Copies E i s (reverseOf i s (condition i s x t)) g)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (y' : TermAt E y s.width) (w₀ : Here E (c.room i) w) :
    Has E (heardAt i s c g y) w ↔
    Has E (Place.no (c.room i) (visible i (localNames i s.base) D₁ x t)) w := by
  let r := h.ready
  let a := h.ready.clause u.fixed y'
  let l := (k.unpack r.booklet t₀).2
  let e := (Guard.read r.reader).guardEq a.typed u.form (u.same (.refl E) y') w₀
  rw [h.owner]
  exact Iff.trans ⟨fun j => j.byEq e,fun j => j.byEq e.rev⟩ (l.negated r.reader w₀)

omit [Recipes] [WithTrees] in
theorem inverseAt (s : Site E i M) (p : Fixed E M i P₀) (q : Fixed E M i Q₀)
    (w₀ : Here E M w) (h : Has E P₀ w)
    (e : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (M.to m) v →
      Has L (Q₀ ∘ m) v → Has L (Place.no (M.to m) (P₀ ∘ m)) v) :
    Has E (Place.no M Q₀) w := by
  refine s.dismiss q.typed w₀ ?_
  intro Y L m v r v₀ j t
  exact (s.pull r).against (p.typed.pull r) v₀ (e r v₀ t)
    (p.move r (w₀.pull r) v₀ j (h.pull r))

omit [WithTrees] in
theorem maskMove (i : Nat) (s : Booklet X) (x t : Obj X) (m : Y → X) :
    reverseOf i s (condition i s x t) ∘ m =
      reverseOf i (s.to m) (condition i (s.to m) (x ∘ m) (t ∘ m)) := by
  exact Guard.negateMove i (family i s.base.pt) (bright i s.base) (condition i s x t) m

omit [Book] [WithTrees] in
theorem visibleMove (i : Nat) (F : Obj X) (G : Grid X) (x t : Obj X) (m : Y → X) :
    visible i F G x t ∘ m = visible i (F ∘ m) (G ∘ m) (x ∘ m) (t ∘ m) := rfl

theorem Copies.conflict [Deep i] (u : Copies E i s (reverseOf i s (condition i s x t)) g)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (y' : TermAt E y s.width) (w₀ : Here E (c.room i) w)
    (m₀ : Has E (visible i (localNames i s.base) D₁ x t) w) :
    Has E (Place.no (c.room i) (heardAt i s c g y)) w := by
  refine inverseAt h.ready.count.site (h.sense.visibleAt k.typed t₀)
    (h.ready.decision u.fixed y') w₀ m₀ ?_
  intro Y L m z r z' q
  rw [heardMove] at q
  rw [visibleMove]
  have l := u.pull r
  rw [maskMove] at l
  exact (l.suppose (h.pull r) (k.pull r) (t₀.pull r) (y'.pull r) z').mp q

theorem Masked.reflect [Deep i] (u : Masked E i s c A₁ x t g)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (y' : TermAt E y s.width) (w₀ : Here E (c.room i) w)
    (m₀ : Has E (visible i (localNames i s.base) D₁ x t) w)
    (v : Has E (heardAt i s c g y) w) :
    Has E (holds A₁ (offspring i s x t) (call s.width (citizen i s) s.names y)) w := by
  obtain ⟨_,_,a,b,k'⟩ := u
  exact (k' (.refl E) y' w₀).mp (a.rightIf h.ready y' w₀ (b.conflict h k t₀ y' w₀ m₀) v)

theorem Masked.issue [Deep i] (u : Masked E i s c A₁ x t g)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (y' : TermAt E y s.width) (w₀ : Here E (c.room i) w)
    (m₀ : Has E (Place.no (c.room i) (visible i (localNames i s.base) D₁ x t)) w ∨
      Has E (holds A₁ (offspring i s x t) (call s.width (citizen i s) s.names y)) w) :
    Has E (heardAt i s c g y) w := by
  obtain ⟨_,_,a,b,k'⟩ := u
  exact a.choose h.ready.booklet h.ready.reader y' w₀
    (m₀.imp (b.suppose h k t₀ y' w₀).mpr (k' (.refl E) y' w₀).mpr)

end

end

section
/-! A registered guard exposes a small truth value from the old domain if its reading
agrees with that value along every projection back to the domain. -/
def flame (s : Booklet X) (y g : Obj X) (P : Place.Row X) :=
  raw (via s.origin (component s.ground id y) g) (raw s.route P)

omit [WithTrees] in
theorem Stay.ignite [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (l : Spark E i s P₀) : SignsAt E i s (component s.ground id y).room (flame s y g P₀) := by
  let a := k.book.original.compose h.track.target.obeys.view
  exact ⟨a.form l.held.typed,fun r t => l.cost r (a.maps r t)⟩

end

section
/-! Transport denial of an old truth value at all successors in the inner field to
each new anchor at a reachable position. -/
def Excludes (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (P : Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y}, Arrow L E m →
    Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    Has L ((raw s.route P) ∘ m) v.anchor → Ends L i (s.to m) v

omit [WithTrees] in
theorem Excludes.pull (p : Excludes E i s z₀ P₀) (r : Arrow L E m) :
    Excludes L i (s.to m) (z₀.to m) (P₀ ∘ m) := fun t => p (r.comp t)

omit [WithTrees] in
theorem Excludes.future (h : Excludes E i s z₀ P₀)
    (p : Warrant E i s z₀) (q : Warrant E i s z₁) (e : Proceed E i s z₀ z₁) :
    Excludes E i s z₁ P₀ :=
  fun r t b => h r t (Proceed.chain (p.pull r) (q.pull r) t (e.pull r) b)

omit [WithTrees] in
theorem Excludes.onStay [Deep i] (h : Excludes E i s z₀ P₀)
    (k : Built E i s) (p : Spark E i s P₀) (b : Stay E i s z₀ y g σ) :
    AtEnd E i s z₀ y g σ (flame s y g P₀) := by
  intro Y L m t r t₀ _ d Z K n z r' v u e
  let j := r.comp r'
  let q := k.book.original.pull j
  let w := b.track.target.obeys.view.maps r t₀
  let a := q.target.sameAt (q.form (p.held.typed.pull j))
    (w.pull r') v.anchor e
  intro Z' K' n' z' f r₁ s₁ k₁ t₁
  exact h j v u ((d.pull r').byEq a) r₁ s₁ k₁ t₁

theorem Counting.excludes [Deep i] (p : Counting E i s c) (x₀ : Here E (c.room i) x)
    (u : Spark E i s P₀)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L ((c.room i).to m) v → Way L ((c.room i).to m) (x ∘ m) v →
      Has L ((raw s.route P₀) ∘ m) (atW (c.home ∘ m) v) → Halt L ((c.room i).to m) v) :
    Excludes E i s (c.entry x) P₀ := by
  let d := p.table.known.book.original.form u.held.typed
  intro Y L m z r v a b
  exact (p.pull r).atAnchor (x₀.pull r) (t:=z.anchor) (by
    intro Z K n w r₁ w₀ j e
    let s₀ := (p.view.source.pull (r.comp r₁)).sameAt (d.pull (r.comp r₁))
      (v.anchor.pull r₁) (p.view.maps (r.comp r₁) w₀) e
    exact h (r.comp r₁) w₀ j ((b.pull r₁).byEq s₀)) (.refl L) v a v.anchor.same

end

section
/-! At a registered stage, collect the points supporting the truth value into one
list. Exclusion at all these points then yields stopping at the original base point. -/
variable {q : Obj X}

theorem Stay.quench [Deep i] (h : Stay E i s z₀ y g σ) (k : Built E i s)
    (a₀ : Exposes E i s P₀ t) (b₀ : HereNow E i s z₀ t)
    (p₀ : AtEnd E i s z₀ y g σ (flame s y g P₀))
    (a : Tickets E i s z₀ y g σ (flame s y g P₀) x u v q)
    (w₀ : Here E (component s.ground id x).room w)
    (e : Has E (raw σ (s.given i z₀)) (atW (via (component s.ground id y) (component s.ground id x) u) w))
    (b : Has E (denials i s z₀ (component s.ground id x)
      (raw (via (component s.ground id y) (component s.ground id x) u) (raw (via s.origin (component s.ground id y) g) s.route)) q) w) :
    Halt E (component s.ground id x).room w := by
  let l := (Receipted.larger a).link.obeys
  let α := h.track.projection.compose l
  let z := h.permanent k l (Receipted.choices a).typed
  let r := (k.book.original.compose h.track.target.obeys.view).compose l.view
  have d := (h.compare k l a₀.typed w₀).mp
    (b₀ (.refl E) (Receipted.typed a) (Receipted.kept a) α w₀ e)
  refine r.run a₀.held.typed w₀ ((a₀.reads (.refl E) r w₀).mp d) ?_
  intro Y L m w' r' w'₀ j u'

  exact (h.pull r').spend (k.pull r') ((h.ignite k a₀.toSpark).pull r') (AtEnd.pull p₀ r')
    (Receipted.pull a r') w'₀
    (h.before.persist r' (α.view.maps r' (w₀.pull r')) (α.view.maps r' w'₀)
      (α.view.future r' (w₀.pull r') w'₀ j) (e.pull r')) u'
    (z.move r' (w₀.pull r') w'₀ j (b.pull r'))

end

section
/-! A single witness of support suffices to obtain a list. This avoids deciding which
positions are available. -/
theorem Excludes.consume [Deep i] (l : Excludes E i s z₀ P₀) (k : Built E i s)
    (p : Warrant E i s z₀) (t₀ : Exposes E i s P₀ t)
    (j₁ : HereNow E i s z₀ t) : Ends E i s z₀ := by
  refine k.book.fromHere p.via.obeys p.note (p.fits k) p.persist ?_
  intro Y L m y f r y₀ y₁ z
  let h := (p.pull r).relay y₀ y₁ z.obeys
  let b := k.pull r
  let u₀ := t₀.pull r
  have d : AtEnd L i (s.to m) (z₀.to m) y (relayed (s.to m) y (z₀.to m) (via ((s.to m).atHome (z₀.to m)) (component (s.to m).ground id y) f)) (via ((s.to m).atHome (z₀.to m)) (component (s.to m).ground id y) f)
      (flame (s.to m) y (relayed (s.to m) y (z₀.to m) (via ((s.to m).atHome (z₀.to m)) (component (s.to m).ground id y) f)) (P₀ ∘ m)) :=
    Excludes.onStay (l.pull r) b u₀.toSpark h
  obtain ⟨x,u,v,q,a⟩ := h.split b (h.ignite b u₀.toSpark) d

  let e := Receipted.larger a
  let j := Receipted.choices a
  let f₀ := b.book.display.atSite (.refl L) (Receipted.typed a)
  refine ⟨_,_,_,_,Receipted.typed a,Receipted.kept a,e,j,_,z.obeys.compose e.link.obeys,
    fun r x => ((z.obeys.compose e.link.obeys).view.maps r x).same,?_⟩
  intro Z K n w o w₀ j₀ n₀
  exact (h.pull o).quench (b.pull o) (t₀.pull (r.comp o)) (HereNow.pull j₁ (r.comp o))
    (AtEnd.pull d o) (Receipted.pull a o) w₀ j₀
    ((h.pull o).adjust (b.pull o) (e.link.obeys.pull o) (f₀.pull o)
      (j.typed.pull o) w₀ n₀)

end

section
/-! Truth at the old point supplies the required replies in the inner field as the
anchor advances. -/
omit [WithTrees] in
theorem Exposes.trigger [Deep i] (a : Exposes E i s P₀ x) (k : Built E i s)
    (p : Warrant E i s z₀) (u : Has E (raw s.route P₀) z₀.anchor) :
    HereNow E i s z₀ x := by
  let h := k.book.original
  intro Y L m y π w r _ _ d w₀ j
  let g := (Warrant.source k p).pull r
  let l := d.view.old w₀
  let v := g.compose d.view
  let t := p.valid r l j
  exact (a.reads r v w₀).mpr (v.inject (a.held.pull r) w₀
    (a.held.move r (h.maps r (p.anchor.pull r)) (v.old w₀)
      (h.future r (p.anchor.pull r) (p.via.obeys.view.maps r l) t) (u.pull r)))

theorem Exposes.rise [Deep i] (a : Exposes E i s P₀ x) (p : Counting E i s c)
    (w₀ : Here E (c.room i) w)
    (h : Has E (meaning i s.base (c.room i) (raw c.home s.route) x) w) :
    Insists E i s (c.entry w) x := by
  let k := p.table.known
  let v := k.book.original.compose p.view
  obtain ⟨_,d⟩ := p.force a.typed
  intro Z K n z t z₀ e f
  refine (d.read (.refl E) w₀).mp
    (v.access a.held.typed w₀ ((a.reads (.refl E) v w₀).mp h) d.stable ?_) t z₀ e f
  intro Y L m y r y₀ _ b
  exact (d.read r y₀).mpr (HereNow.entails (k.pull r) (a.typed.pull r)
    ((a.pull r).trigger (k.pull r) ((p.pull r).actual y₀) b))

end

end Place.AddressClosure.LocalFields
end Annotated.Layered.Mahlo
