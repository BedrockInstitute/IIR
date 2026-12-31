module

public import IIR.MahloStep.OldDomains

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
/-! Interpret the small field along the given projection. Codes registered in the
original field express the guards in the small domain. -/
theorem Foyer.truth [Charged 0] [Deep i] (h : Foyer E i s c) (w₀ : Here E (c.room i) w)
    (a : Clause E i s x) :
    Insists E i s (c.entry w) x ↔ Has E (signAt i s c x) w := by
  obtain ⟨_,b⟩ := h.branch
  exact a.exactRead h.count b h.lamps (.refl E) w₀

end

section
/-! Express relative existence at inner positions as a reply condition that accepts
any evidence supplied there. -/
def NoAnswer (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (g w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
    Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
    TermAt L t (s.width ∘ m) →
    Has L (heardAt i (s.to m) (c.to m) (g ∘ m) t) v → Halt L ((c.room i).to m) v

def DemandAt (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (g w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
    NoAnswer L i (s.to m) (c.to m) (g ∘ m) v → Halt L ((c.room i).to m) v

theorem Waiting.silent [Charged 0] [Deep i] (h : Waiting E i s z₀ g) (a : Foyer E i s c)
    (g₀ : TermAt E g (line s.width s.width)) (w₀ : Here E (c.room i) w)
    (l : Warrant E i s z₀) (r : Proceed E i s z₀ (c.entry w)) : NoAnswer E i s c g w := by
  intro Y L m v t k v₀ u t₀ y
  let a' := a.pull k
  let b := a'.count.actual v₀
  let j := Proceed.chain (l.pull k) (a'.count.actual (w₀.pull k)) b
    (r.pull k) ((a'.count.direction (w₀.pull k) v₀).mp u)
  have d : Declines L i (s.to m) ((c.to m).entry v) (ticketOn i (s.to m) (g ∘ m) t) :=
    Proceed.without (l.pull k) b j (h k t₀)
  exact (a'.count.finished v₀).mpr (((a'.truth v₀ (a'.clause (g₀.pull k) t₀)).mpr y)
    (.refl _) b (.stay b) d)

theorem DemandAt.gives [Charged 0] [Deep i] (h : DemandAt E i s c g w) (a : Foyer E i s c)
    (g₀ : TermAt E g (line s.width s.width)) (w₀ : Here E (c.room i) w) :
    Gives E i s (c.entry w) g := by
  intro Y L m v k v₀ u q
  let f := a.pull k
  obtain ⟨y,y₀,t,_,b,e⟩ := f.count.dial (w₀.pull k) v₀ u
  let d := h k y₀ t (Waiting.silent q f (g₀.pull k) y₀ v₀ b)
  intro Z K n z l r z' b' v'
  exact Proceed.pay f.booklet (f.count.actual y₀) v₀ e
    ((f.count.finished y₀).mp d) r z' b' v'

end

section
variable {I q : Obj X} {o₀ y₀ : Obj X}

section
/-! At a successor denying every reply, the input must be visible. Use the address
carried by that position as the default candidate. -/
theorem NoAnswer.activates [Deep i] (d : NoAnswer E i s c g w)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x) (t₀ : TermAt E t (folio i s x))
    (u : Masked E i s c A₁ x t g) (w₀ : Here E (c.room i) w) :
    Has E (visible i (localNames i s.base) D₁ x t) w := by
  let a := h.sense.visibleAt k.typed t₀
  let p := h.ready.count
  obtain ⟨y,y',_⟩ := (p.actual w₀).booked
  refine a.extract w₀ (p.site.dismiss (p.site.fitsNo a.typed) w₀ ?_)
  intro Y L m v r v₀ e g'
  change Has L (Place.no ((c.room i).to m) (visible i (localNames i s.base) D₁ x t ∘ m)) v at g'
  rw [visibleMove] at g'
  exact d r v₀ e (y'.pull r)
    (Masked.issue (Masked.pull u r) (h.pull r) (k.pull r) (t₀.pull r)
      (y'.pull r) v₀ (.inl g'))

theorem NoAnswer.chosen [Deep i] (d : NoAnswer E i s c g w)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (u : Masked E i s c A₁ x t g) (w₀ : Here E (c.room i) w)
    (y' : TermAt E y (citizen i s))
    (z : Has E (VTree.member i i (localNames i s.base) (c.room i) D₁ y (roster i s o₀)) w)
    (a : Has E (holds A₁ (offspring i s x t) y) w) :
    Halt E (c.room i) w := by
  let j := h.room.sense
  let p := j.sub k.typed t₀
  let l := h.verdict.atPoint p y'
  refine h.room.all.casesAt j y' w₀ j.site.stopped z ?_
  intro Y L m v e r v₀ b e₀ _ g₀
  let a' := h.room.ready.booklet.pull r
  let s' := h.room.sense.pull r
  let q := h.verdict.respect r (p.pull r) (y'.pull r) (p.pull r)
    (a'.resident e₀).typed v₀ (s'.self (p.pull r) v₀) g₀
    (l.move r (w₀.pull r) v₀ b (a.pull r))
  exact d r v₀ b e₀
    (Masked.issue (Masked.pull u r) (h.room.pull r) (k.pull r) (t₀.pull r)
      e₀ v₀ (.inr q))

end

section
/-! Totality for the original formula supplies the inner replies directly. Inputs that
remain hidden require no witness. -/
theorem NoAnswer.follows [Deep i] (u : NoAnswer E i s c g w) (a : Foyer E i s c)
    (w₀ : Here E (c.room i) w) (r : Arrow L E m) {z : Obj Y} (z₀ : Here L ((c.room i).to m) z)
    (o : Way L ((c.room i).to m) (w ∘ m) z) :
    NoAnswer L i (s.to m) (c.to m) (g ∘ m) z := by
  intro Z K n v t j v₀ l
  let k := r.comp j
  exact u k v₀ (a.count.site.chain k (w₀.pull k) (z₀.pull j) v₀ (o.pull j) l)

theorem Masked.must [Deep i] (u : Masked E i s c A₁ x t g)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x))
    (p : AllSolved E i i (localNames i s.base) (c.room i) D₁ A₁ x (roster i s o₀) w) :
    DemandAt E i s c g w := by
  intro Y L m v r v₀ j d
  let h' := h.pull r
  let k' := k.pull r
  let a := h'.room.sense
  let t' := t₀.pull r
  have u' := Masked.pull u r
  let y := NoAnswer.activates d h'.room k' t' u' v₀
  let b := a.given k'.typed v₀ t' y
  let c₀ := a.sub k'.typed t'
  refine h'.verdict.useChoice c₀ h'.room.all.code v₀ (p r v₀ j c₀ b)
    a.site.stopped ?_
  intro Z K n z l b' z₀ o l₀ e g'
  exact NoAnswer.chosen (NoAnswer.follows d h'.room.ready v₀ b' z₀ o)
    (h'.pull b') (k'.pull b') (t'.pull b') (Masked.pull u' b') z₀ l₀ e g'

end

section
/-! Given relative replies for a family of open inputs, request a single new list from
the inner field. -/
structure EveryAnswer (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (I : Obj X) (H : Place.Row X) (w : Obj X) : Prop where
  arity : Form E I i
  bound : Internal E i s.width s.kinds I
  typed : TypedRows E s I H
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (I ∘ m) →
      DemandAt L i (s.to m) (c.to m) (atW (H ∘ m) t) (w ∘ m)

omit [WithTrees] in
theorem EveryAnswer.pull (h : EveryAnswer E i s c I H w) (r : Arrow L E m) :
    EveryAnswer L i (s.to m) (c.to m) (I ∘ m) (H ∘ m) (w ∘ m) :=
  ⟨h.arity.wk r,h.bound.pull r,TypedRows.pull h.typed r,fun j => h.each (r.comp j)⟩

theorem EveryAnswer.supply [Charged 0] [Deep i] (h : EveryAnswer E i s c I H w) (a : Foyer E i s c)
    (w₀ : Here E (c.room i) w) : Questions E i s (c.entry w) I H :=
  fun r t₀ => ⟨h.typed r t₀,
    DemandAt.gives (h.each r t₀) (a.pull r) (h.typed r t₀) (w₀.pull r)⟩

theorem EveryAnswer.choices [Charged 0] [Deep i] (h : EveryAnswer E i s c I H w) (a : Foyer E i s c)
    (w₀ : Here E (c.room i) w) : Collected E i s (c.entry w) I H := by
  obtain ⟨_,b⟩ := a.branch
  exact Questions.collect (h.supply a w₀) a.booklet b (a.count.actual w₀) h.arity h.bound

def AgainstList (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (I : Obj X) (H : Place.Row X) (w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v q : Obj Y}, Arrow L E m →
    Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
    Listed L i (s.to m) q →
    Has L (signAt i (s.to m) (c.to m) (tallied i (s.to m) (I ∘ m) (H ∘ m) q)) v →
      Halt L ((c.room i).to m) v

end

section
/-! Use a generic variable for the member index to obtain one question that works
under all subsequent open substitutions. -/
def FileOn (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (A : Place.Matrix X) (x : Obj X) (H : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (folio i s x ∘ m) →
      Masked L i (s.to m) (c.to m) (A ∘ m) (x ∘ m) t (atW (H ∘ m) t)

omit [WithTrees] in
theorem FileOn.pull (a : FileOn E i s c A₁ x H) (r : Arrow L E m) :
    FileOn L i (s.to m) (c.to m) (A₁ ∘ m) (x ∘ m) (H ∘ m) :=
  by
    intro Z K n t b u
    exact a (r.comp b) u

omit [WithTrees] in
theorem folioMoved (i : Nat) (s : Booklet X) (x : Obj X) (m : Y → X) :
    folio i s x ∘ m = folio i (s.to m) (x ∘ m) := rfl

theorem LocalAsk.openFile [Deep i] (h : LocalAsk E i s c D₁ o₀ A₁ f)
    (k : Resident E i s x) : ∃ H, FileOn E i s c A₁ x H := by
  let u := (k.folio h.room.ready.booklet).1
  have r : TermAt u.bind Prod.snd (folio i s x ∘ Prod.fst) := u.var
  rw [folioMoved] at r
  obtain ⟨v,e⟩ := (h.pull u.drop).masked (k.pull u.drop) r
  refine ⟨fun r w => v (r,w),?_⟩
  intro Y L m t b t₀
  exact Masked.pull e (Mahlo.along b u t₀)

theorem FileOn.requests [Deep i] (a : FileOn E i s c A₁ x H)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (p : AllSolved E i i (localNames i s.base) (c.room i) D₁ A₁ x (roster i s o₀) w) :
    EveryAnswer E i s c (folio i s x) H w := by
  obtain ⟨l,j⟩ := k.folio h.room.ready.booklet
  exact ⟨l,j,fun r t₀ => (a r t₀).typed,fun r t₀ =>
    (a r t₀).must (h.pull r) (k.pull r) t₀ (p.pull r)⟩

end

section
/-! Refusal of the whole list entails stopping. For a stable conclusion it therefore
suffices to handle any one entry encountered at a later position. -/
theorem Listed.useAt [Deep i] (h : Listed E i s q) (a : Foyer E i s c)
    (u₀ : TermAt E g (line s.width s.width)) (w₀ : Here E (c.room i) w)
    (z : Has E (Place.no (c.room i) (exclude i s (c.room i) (anchorPath s c) g q)) w)
    (p : Fixed E (c.room i) j P₀)
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      TermAt L t (itemsIn i s q ∘ m) →
      Has L (heardAt i (s.to m) (c.to m) (g ∘ m) (cardAt i (s.to m) (q ∘ m) t)) v →
        Has L (P₀ ∘ m) v) : Has E P₀ w := by
  let d := a.count.site
  let k := a.booklet
  let q₀ := (show Recorded _ _ _ _ _ _ _ from h).typed
  let u := Registering.valid a.reader k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt u₀) q₀
  refine p.extract w₀ (d.dismiss (d.fitsNo p.typed) w₀ ?_)
  intro Y L m v r v₀ l f
  refine (d.pull r).refute (u.typed.pull r) (w₀.pull r) (z.pull r) v₀ l ?_
  change Has L (exclude i s (c.room i) (anchorPath s c) g q ∘ m) v
  rw [excludeMove]
  refine denyAll (k.pull r) (a.reader.pull r) (u₀.pull r) (q₀.pull r) v₀ ?_
  intro Z K n x j x₀
  let y := r.comp j
  let t₀ := Listed.card (Listed.pull h y) (k.pull y) x₀
  let e := (a.pull y).decision (u₀.pull y) t₀
  refine (d.pull y).dismiss e.typed (v₀.pull j) ?_
  intro U G o w' r' w'₀ t v'
  let z' := y.comp r'
  change Has G (heardAt i (s.to (m ∘ n)) (c.to (m ∘ n))
    (g ∘ m ∘ n) (cardAt i (s.to (m ∘ n)) (q ∘ m ∘ n) x) ∘ o) w' at v'
  rw [heardMove] at v'
  let e₀ := j.comp r'
  exact (d.pull z').refute (p.typed.pull z') (v₀.pull e₀) (f.pull e₀) w'₀ t
    (b z' w'₀ (d.chain z' (w₀.pull z') (v₀.pull e₀) w'₀ (l.pull e₀) t)
      (x₀.pull r') v')

end

section
/-! After combining the lists in one field, the same list works for each input at
every successor. -/
def OnList (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) (q g w : Obj X) :=
  ∀ {j : Nat} {P : Place.Row X}, Fixed E (c.room i) j P →
    (∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
      Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      TermAt L t (itemsIn i s q ∘ m) →
      Has L (heardAt i (s.to m) (c.to m) (g ∘ m) (cardAt i (s.to m) (q ∘ m) t)) v →
        Has L (P ∘ m) v) → Has E P w

def GroupAt (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (I : Obj X) (H : Place.Row X) (q w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y}, Arrow L E m →
    Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
    TermAt L t (I ∘ m) → OnList L i (s.to m) (c.to m) (q ∘ m) (atW (H ∘ m) t) v

theorem Listed.answers [Deep i] (h : Listed E i s q) (a : Foyer E i s c)
    (b : Form E I i) (l : Internal E i s.width s.kinds I) (g : TypedRows E s I H)
    (w₀ : Here E (c.room i) w) (z : Has E (allRead i s c I H q) w) :
    GroupAt E i s c I H q w := by
  intro Y L m v t r v₀ j t₀
  have e := (h.settled a b l g).move r (w₀.pull r) v₀ j (z.pull r)
  rw [allReadMove] at e
  let y := Listed.pull h r
  let k := a.pull r
  intro j₀ P' p
  exact y.useAt k (g r t₀) v₀
    (y.onePaid k (b.wk r) (l.pull r) (TypedRows.pull g r) t₀ v₀ e) p

end

section
/-! Use a single list to obtain a registered reply for each member supplied at a
stronger position. -/
omit [WithTrees] in
theorem pouchMove (i : Nat) (s : Booklet X) (o q : Obj X) (m : Y → X) :
    pouch i s o q ∘ m = pouch i (s.to m) (o ∘ m) (q ∘ m) := rfl

omit [WithTrees] in
theorem chamberSolution (i : Nat) (s : Booklet X) (c : Counter X)
    (G : Grid X) (A : Place.Matrix X) (y b : Obj X) (m : Y → X) :
    solves i i (localNames i s.base) (c.room i) G A y b ∘ m =
      solves i i (localNames i (s.to m).base) ((c.to m).room i)
        (G ∘ m) (A ∘ m) (y ∘ m) (b ∘ m) := rfl

theorem Masked.solved [Deep i] (u : Masked E i s c A₁ x t g)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (w₀ : Here E (c.room i) w)
    (l : Listed E i s q) (d : OnList E i s c q g w) (y' : TermAt E y (citizen i s))
    (m₀ : Has E (visible i (localNames i s.base) D₁ x t) w)
    (e : Has E (similar i i (localNames i s.base) (c.room i) D₁ y (offspring i s x t)) w) :
    Has E (solves i i (localNames i s.base) (c.room i) D₁ A₁ y (pouch i s o₀ q)) w := by
  let s₀ := h.room.sense
  let b := (l.packed h.room).typed
  let j := s₀.sub k.typed t₀
  refine d (h.verdict.answered y' b) ?_
  intro Y L m v z r v₀ o z₀ a
  let h' := h.pull r
  let l' := Listed.pull l r
  let n := h'.room.sense
  let y₀ := h'.room.ready.booklet
  let u₀ := Listed.card l' y₀ z₀
  let p := (y₀.resident u₀).typed
  let a₀ := (s₀.visibleAt k.typed t₀).move r (w₀.pull r) v₀ o (m₀.pull r)
  let e₀ := (s₀.similarAt y' j).move r (w₀.pull r) v₀ o (e.pull r)
  have l₀ := t₀.pull r
  rw [folioMoved] at l₀
  let d₀ := Masked.reflect (Masked.pull u r) h'.room (k.pull r) l₀
    u₀ v₀ a₀ a
  let r₀ := n.sym (y'.pull r) (j.pull r) v₀ e₀
  let a₁ := h.verdict.respect r (j.pull r) p (y'.pull r) p v₀ r₀ (n.self p v₀) d₀
  rw [chamberSolution,pouchMove]
  exact h'.verdict.place (y'.pull r) (l'.packed h'.room).typed v₀ p
    (Listed.enclosed l' h'.room v₀ z₀) a₁

end

section
/-! Quantify from the position where a given witness is used to obtain relative
existence of a common list. -/
theorem AgainstList.refused [Charged 0] [Deep i] (h : AgainstList E i s c I H w) (a : Foyer E i s c)
    (w₀ : Here E (c.room i) w) (b : Form E I i) (t : Internal E i s.width s.kinds I)
    (d : TypedRows E s I H) : NoList E i s (c.entry w) I H := by
  intro Y L m q r q₀ Z K n z l z' y u
  let k := r.comp l
  let p := a.pull k
  obtain ⟨v,v₀,o,_,e,g⟩ := p.count.dial (w₀.pull k) z' y
  let q₁ := Listed.pull q₀ l
  let s₀ := (Listed.bound q₁ p.booklet (b.wk k) (t.pull k)
    (TypedRows.pull d k)).aggregate p.booklet
  have x : HereNow K i (s.to (m ∘ n)) ((c.to (m ∘ n)).entry v)
      (tallied i (s.to (m ∘ n)) (I ∘ m ∘ n) (H ∘ m ∘ n) (q ∘ n)) :=
    Proceed.live p.booklet e s₀.typed u
  let f := h k v₀ o q₁ ((p.truth v₀ s₀).mp (HereNow.entails p.booklet s₀.typed x))
  intro U B j x' y' β x₀ c₀ w'
  exact Proceed.pay p.booklet (p.count.actual v₀) z' g
    ((p.count.finished v₀).mp f) β x₀ c₀ w'

theorem EveryAnswer.still [Charged 0] [Deep i] (h : EveryAnswer E i s c I H w)
    (a : Foyer E i s c) (w₀ : Here E (c.room i) w) (v₀ : Here E (c.room i) v)
    (j : Way E (c.room i) w v) (r : AgainstList E i s c I H v) :
    Halt E (c.room i) v :=
  (a.count.finished v₀).mpr
    (h.choices a w₀ (.refl _) (a.count.actual v₀) ((a.count.direction w₀ v₀).mp j)
      (AgainstList.refused r a v₀ h.arity h.bound h.typed))

theorem EveryAnswer.withList [Charged 0] [Deep i] (h : EveryAnswer E i s c I H w)
    (a : Foyer E i s c) (w₀ : Here E (c.room i) w) (p : Fixed E (c.room i) j P₀)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v q : Obj Y}, Arrow L E m →
      Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      Listed L i (s.to m) q →
      Has L (signAt i (s.to m) (c.to m) (tallied i (s.to m) (I ∘ m) (H ∘ m) q)) v →
        Has L (P₀ ∘ m) v) : Has E P₀ w := by
  let t := a.count.site
  refine p.extract w₀ (t.dismiss (t.fitsNo p.typed) w₀ ?_)
  intro Y L m v r v₀ o e
  refine (h.pull r).still (a.pull r) (w₀.pull r) v₀ o ?_
  intro Z K n z q l z₀ d q₀ g
  let k := r.comp l
  exact (t.pull k).refute (p.typed.pull k) (v₀.pull l) (e.pull l) z₀ d
    (f k z₀ (t.chain k (w₀.pull k) (v₀.pull l) z₀ (o.pull l) d) q₀ g)

end

section
/-! In the inner field, combine the relative existence assertions for individual
inputs into one registered list valid for all of them. -/
theorem Foyer.settle [Charged 0] [Deep i] (a : Foyer E i s c) (w₀ : Here E (c.room i) w)
    (h : EveryAnswer E i s c I H w) (p : Fixed E (c.room i) j P₀)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v q : Obj Y}, Arrow L E m →
      Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      Listed L i (s.to m) q →
      GroupAt L i (s.to m) (c.to m) (I ∘ m) (H ∘ m) q v →
      Has L (P₀ ∘ m) v) :
    Has E P₀ w := by
  refine h.withList a w₀ p ?_
  intro Y L m v q r v₀ t q₀ d
  exact f r v₀ t q₀ (Listed.answers q₀ (a.pull r) (h.arity.wk r) (h.bound.pull r)
    (TypedRows.pull h.typed r) v₀ d)

end

end

end Place.AddressClosure.LocalFields
end Annotated.Layered.Mahlo
