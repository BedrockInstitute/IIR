module

public import IIR.MahloStep.Collection

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)

section
/-! Compress a unary script by choosing its result in the generic context. -/
variable [Book] [Recipes]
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

structure Compressed (E : Base X) (W F U A C f g : Obj X) : Prop where
  small : TermAt E g (line W W)
  agrees : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (W ∘ m) →
    EqAt L (call (W ∘ m) (F ∘ m) (C ∘ m) (call (W ∘ m) (W ∘ m) (g ∘ m) x))
      (call (U ∘ m) (F ∘ m) (f ∘ m) (call (W ∘ m) (U ∘ m) (A ∘ m) x)) (F ∘ m)

theorem Scoped.obtainSmall {U : Obj X}
    (l : Scoped E i M W A C U f) (k : Form E W i)
    (s : Form E U (i+1)) (t : Form E (localNames i M) (i+1))
    (n : TermAt E A (line W U)) (b : TermAt E C (line W (localNames i M))) :
    ∃ g, Compressed E W (localNames i M) U A C f g := by
  let z := use (k.wk k.drop) (s.wk k.drop) (n.pull k.drop) k.var
  obtain ⟨j,j₀,j₁⟩ := l k.drop z ⟨_,k.var,z.same⟩
  let v := funLam k k j₀
  refine ⟨_,v,?_⟩
  intro Y L m x r x₀
  let w := k.wk r
  let q := Script.beta w ((k.wk k.drop).wk (r.pair k)) (j₀.pull (r.pair k)) x₀
  exact (arrowEq w (t.wk r) (b.pull r).same (use w w (v.pull r) x₀) q).thenEq
    (j₁.pull (Mahlo.along r k x₀))

variable [WithTrees]

theorem Branches.obtainUnary [Deep i] (s : Branches E i W B A C (localNames i M))
    (l : Scoped E i M W A C (Name i (localNames i M)) f) :
    ∃ g, Compressed E W (localNames i M) (Name i (localNames i M)) A C f g :=
  l.obtainSmall s.base.small (VTree.names s.form) s.form s.names s.expr

end LocalFields
end AddressClosure
end Place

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

section
/-! Pair the scripts under the same input name and retain their judgmental equality. -/
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

def Agrees (E : Base X) (W C v f g z F : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (W ∘ m) →
      EqAt L (call (W ∘ m) (F ∘ m) (C ∘ m) (call (W ∘ m) (W ∘ m) (z ∘ m) x))
        (call (F ∘ m) (F ∘ m) (call (F ∘ m) (line (F ∘ m) (F ∘ m)) (v ∘ m) (call (W ∘ m) (F ∘ m) (C ∘ m) (call (W ∘ m) (W ∘ m) (f ∘ m) x)))
          (call (W ∘ m) (F ∘ m) (C ∘ m) (call (W ∘ m) (W ∘ m) (g ∘ m) x))) (F ∘ m)

omit [WithTrees] in
theorem Branches.pairAt (s : Branches E i W B A C (localNames i M))
    (l : ScopedPair E i M W C C C (localNames i M) (localNames i M) v)
    (x₀ : TermAt E f (line W W)) (y₀ : TermAt E g (line W W)) :
    ∃ z, TermAt E z (line W W) ∧ Agrees E W C v f g z (localNames i M) := by
  let k := s.base.small
  let u := k.wk k.drop
  let t := s.form.wk k.drop
  let a := use u u (x₀.pull k.drop) k.var
  let b := use u u (y₀.pull k.drop) k.var
  let j := use u t (s.expr.pull k.drop) a
  let p := use u t (s.expr.pull k.drop) b
  obtain ⟨h,h₀,h₁⟩ := l k.drop j ⟨_,a,j.same⟩ (.refl _) p ⟨_,b,p.same⟩
  let q := funLam k k h₀
  refine ⟨_,q,?_⟩
  intro Y L m x r x₁
  let w := k.wk r
  let e := Script.beta w ((k.wk k.drop).wk (r.pair k)) (h₀.pull (r.pair k)) x₁
  exact (arrowEq w (s.form.wk r) (s.expr.pull r).same (use w w (q.pull r) x₁) e).thenEq
    (h₁.pull (Mahlo.along r k x₁))

end LocalFields

end

section
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}
namespace LocalFields
open ObjectTrees

section
/-! Combine two previously typed requests into a single registered disjunction. -/
variable {h : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
variable {a₀ a₁ : Obj X}

def choiceRow (i : Nat) (M : Room X) (P Q : Place.Row X) :=
  Place.no M (both i (Place.no M P) (Place.no M Q))

structure Alternatives (E : Base X) (i : Nat) (s : Booklet X) (u : Obj X) : Prop where
  stored : ScopedPair E i s.base s.width s.text s.text s.text
    (localNames i s.base) (localNames i s.base) u
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {x y : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π →
    TermAt L x (localNames i (s.base.to m)) →
    TermAt L y (localNames i (s.base.to m)) →
    Represents L i (family i (s.base.to m).pt) N (forwards N π (words i (s.base.to m)))
      (call (localNames i (s.base.to m)) (localNames i (s.base.to m))
        (call (localNames i (s.base.to m)) (question i (s.base.to m) (localNames i (s.base.to m))) (u ∘ m) x) y)
      (choiceRow i N (meaning i (s.base.to m) N π x) (meaning i (s.base.to m) N π y))

omit [WithTrees] in
theorem Alternatives.pull (h : Alternatives E i s u) (r : Arrow L E m) :
    Alternatives L i (s.to m) (u ∘ m) := ⟨ScopedPair.pull h.stored r,fun j => h.reads (r.comp j)⟩

def ticketOn (i : Nat) (s : Booklet X) (f t : Obj X) :=
  call s.width (localNames i s.base) s.text (call s.width s.width f t)

def reflectsAt (i : Nat) (s : Booklet X) (N : Room X) (π : Place.Row X) (f t : Obj X) :=
  meaning i s.base N π (ticketOn i s f t)

structure Together (E : Base X) (i : Nat) (s : Booklet X) (f g v : Obj X) : Prop where
  prior : TermAt E f (line s.width s.width)
  extra : TermAt E g (line s.width s.width)
  result : TermAt E v (line s.width s.width)
  decode : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {t : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π → TermAt L t (s.width ∘ m) →
    Represents L i (family i (s.base.to m).pt) N (forwards N π (words i (s.base.to m)))
      (ticketOn i (s.to m) (v ∘ m) t)
      (choiceRow i N (reflectsAt i (s.to m) N π (f ∘ m) t)
        (reflectsAt i (s.to m) N π (g ∘ m) t))

theorem Alternatives.collect [Deep i] (j : Alternatives E i s u) (k : Built E i s)
    (a : TermAt E f (line s.width s.width)) (d : TermAt E g (line s.width s.width)) :
    ∃ v, Together E i s f g v := by
  obtain ⟨v,v₀,e⟩ := k.book.names.toBranches.pairAt j.stored a d
  refine ⟨_,a,d,v₀,?_⟩
  intro Y L m N π t r l t₀
  let b := (k.pull r).book.names.toBranches
  exact (j.reads r l (b.code (a.pull r) t₀) (b.code (d.pull r) t₀)).recode
    (Guard.along l) (b.code (v₀.pull r) t₀) (e r t₀)

omit [WithTrees] in
theorem Together.pull (h : Together E i s f g v) (r : Arrow L E m) :
    Together L i (s.to m) (f ∘ m) (g ∘ m) (v ∘ m) :=
  ⟨h.prior.pull r,h.extra.pull r,h.result.pull r,fun j => h.decode (r.comp j)⟩

end

section
/-! Either answer suffices and both rejections imply rejection of the combined request. -/
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
variable {a₀ a₁ : Obj X}
namespace Together
variable [Deep i] (h : Together E i s f g v) (k : Built E i s) (u₀ : View E i i s.base N π)
  (t₀ : TermAt E t s.width) (w₀ : Here E N w)
include h k u₀ t₀ w₀

theorem choose (d : Has E (reflectsAt i s N π f t) w ∨ Has E (reflectsAt i s N π g t) w) :
    Has E (reflectsAt i s N π v t) w := by
  let a := u₀.target
  let b := k.book.names.toBranches
  let r := Guard.fixed (Guard.along u₀) (b.code h.prior t₀)
  let l := Guard.fixed (Guard.along u₀) (b.code h.extra t₀)
  let y := r.flip a
  let z := l.flip a
  refine ((h.decode (.refl E) u₀ t₀).atPoint w₀).mpr
    (a.dismiss (a.meetAt y z).typed w₀ ?_)
  intro Y L m x j x₀ w₁ c
  obtain ⟨p,q⟩ := (paired (y.pull j) (z.pull j) x₀).mp c
  cases d with
  | inl l' => exact (a.pull j).against (r.typed.pull j) x₀ p (r.move j (w₀.pull j) x₀ w₁ (l'.pull j))
  | inr r' => exact (a.pull j).against (l.typed.pull j) x₀ q (l.move j (w₀.pull j) x₀ w₁ (r'.pull j))

theorem refuse (d : Has E (Place.no N (reflectsAt i s N π f t)) w)
    (e : Has E (Place.no N (reflectsAt i s N π g t)) w) :
    Has E (Place.no N (reflectsAt i s N π v t)) w := by
  let a := u₀.target
  let b := k.book.names.toBranches
  let y := (Guard.fixed (Guard.along u₀) (b.code h.prior t₀)).flip a
  let z := (Guard.fixed (Guard.along u₀) (b.code h.extra t₀)).flip a
  let c := a.meetAt y z
  let l := h.decode (.refl E) u₀ t₀
  refine a.dismiss (Guard.fixed (Guard.along u₀) (b.code h.result t₀)).typed w₀ ?_
  intro Y L m x j x₀ w₁ u
  exact (a.pull j).against (c.typed.pull j) x₀ ((l.reads j x₀).mp u)
    (c.move j (w₀.pull j) x₀ w₁ (((paired y z w₀).mpr ⟨d,e⟩).pull j))

end Together

end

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
/-! Amending a note to the disjunction preserves all former evidence. -/
def noteAt (z : Slip X) (f : Obj X) : Slip X := { z with note := f }

omit [Recipes] [WithTrees] in
theorem Warrant.amend (p : Warrant E i s z₀) (a : TermAt E f (line s.width s.width)) :
    Warrant E i s (noteAt z₀ f) :=
  ⟨p.age,p.booked,p.via,p.anchor,p.test,a,p.persist,p.valid⟩

omit [WithTrees] in
theorem Proceed.amend (p : Warrant E i s z₀)
    (h : Expands E i s.base s.origin s.route s.ground s.token s.width s.text s.date f g) :
    Proceed E i s (noteAt z₀ f) (noteAt z₀ g) :=
  ⟨(Proceed.stay p).rising,h,(Proceed.stay p).see⟩

theorem Together.expanded [Deep i] (h : Together E i s f g v) (k : Built E i s) :
    Expands E i s.base s.origin s.route s.ground s.token s.width s.text s.date f v := by
  intro Y L m z e r _ u Z K n t j t₀ U B l w a w₀ b
  let l₀ := (k.book.original.pull r).compose u.obeys.view
  let o := r.comp (j.comp a)
  rw [meaningMove] at b ⊢
  exact (h.pull o).choose (k.pull o) (l₀.pull (j.comp a)) (t₀.pull a) w₀ (.inl b)

theorem Together.grow [Deep i] (h : Together E i s z₀.note g v) (k : Built E i s)
    (p : Warrant E i s z₀) : Proceed E i s z₀ (noteAt z₀ v) :=
  Proceed.amend p (h.expanded k)

end

section
/-! The new request can be used after any further permitted change. -/
theorem Together.anyLater [Deep i] (h : Together E i s z₀.note g v) (k : Built E i s)
    (p : Warrant E i s z₁) (l : Proceed E i s (noteAt z₀ v) z₁)
    (t₀ : TermAt E t s.width) (a : HereNow E i s z₁ (ticketOn i s g t)) :
    Ends E i s z₁ := by
  let p₀ := p.amend h.result
  intro A L₀ r₀ y₀ g₀ m₀ y₁ y₂ j
  refine Proceed.pay k p₀ p (Proceed.amend p l.expands) ?_ m₀ y₁ y₂ j
  refine Warrant.hit k p₀ t₀ ?_
  intro Y L m y σ w r y₀ y₁ d w₀ b
  let c := ((Warrant.source k p).pull r).compose d.view
  exact (h.pull r).choose (k.pull r) c (t₀.pull r) w₀ (.inr (a r y₀ y₁ d w₀ b))

def Waiting (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (g : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (s.width ∘ m) → Declines L i (s.to m) (z.to m) (ticketOn i (s.to m) (g ∘ m) t)

def Gives (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (g : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Slip Y}, Arrow L E m →
    Warrant L i (s.to m) v → Proceed L i (s.to m) (z.to m) v →
    Waiting L i (s.to m) v (g ∘ m) → Ends L i (s.to m) v

theorem Together.respond [Deep i] (h : Together E i s z₀.note g v)
    (k : Built E i s) (p : Warrant E i s z₀) (a : Gives E i s z₀ g) :
    Ends E i s (noteAt z₀ v) := by
  refine a (.refl E) (p.amend h.result) (h.grow k p) ?_
  intro Y L m t r t₀ Z K n z j z' c b
  exact Together.anyLater (z₀:=z₀.to (m ∘ n))
    (h.pull (r.comp j)) (k.pull (r.comp j)) z' c (t₀.pull j) b

end

section
/-! Recover an action on a new projection via its graph and a pointwise comparison. -/
theorem ReadyAt.relocate [Deep i] (h : ReadyAt E i s a π H f) (k : Built E i s)
    (u : View E i i s.base a.room π) (e : Projection E i a d σ) :
    ReadyAt E i s d (raw σ π) (raw σ H) f := by
  refine ⟨h.term,?_,?_,?_⟩
  · intro Y L m x r x₀
    exact h.fits r (e.view.maps r x₀)
  · intro Y L m x y r x₀ y₀ v b
    exact h.moves r (e.view.maps r x₀) (e.view.maps r y₀) (e.view.future r x₀ y₀ v) b
  intro Y L m t g r t₀ t₁ p
  let a₁ := (e.pull r).compose p.obeys
  let l := a₁.asLink
  obtain ⟨y,_,c,b,q,y₀,y₁,_,act₀,z⟩ := h.paid r t₀ t₁ l
  let v := act₀.enlarge
  let d' := v.link.obeys
  let h₁ := l.obeys.compose d'
  let h₂ := a₁.compose d'
  have eq : EqualMap L (a.room.to m) (component s.ground m y).room
      (raw (via (component s.ground m t) (component s.ground m y) c)
        (via (a.to m) (component s.ground m t) (graph (a.room.to m) (component s.ground m t).room
          (raw (via (d.to m) (component s.ground m t) g) (σ ∘ m)))))
      (raw (via (component s.ground m t) (component s.ground m y) c)
        (raw (via (d.to m) (component s.ground m t) g) (σ ∘ m))) := by
    intro Z K n w j w₀
    exact expandGraph a₁.src.site a₁.dst.site a₁.view.maps j (d'.view.maps j w₀)
  let j₀ := p.obeys.compose d'
  refine ⟨_,_,_,_,_,y₀,y₁,j₀.asLink,Act.ofBought p v
    (expandGraph j₀.src.site j₀.dst.site j₀.view.maps) z.typed ?_,z⟩
  have d₁ : Refund L i (a.to m) (deck i s.width ∘ m)
      (after (claim i s.base π H s.width s.text f) m) := fun j =>
    h.refund k u (r.comp j)
  intro Z K n x f' j x₀ x₁
  exact Refund.change (R:=after (claim i s.base π H s.width s.text f) m) d₁ (k.baseOK.menuType.data.wk r)
    h₁ h₂ eq z.typed (Duplex.fromAction d₁ (k.baseOK.menuType.data.wk r) l act₀) j x₀ x₁

end

section
/-! Build a typed row of enlarged requests and transport it to the desired projection. -/
def Questions (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I : Obj X) (F : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m → TermAt L t (I ∘ m) →
    TermAt L (atW (F ∘ m) t) (line (s.width ∘ m) (s.width ∘ m)) ∧
    Gives L i (s.to m) (z.to m) (atW (F ∘ m) t)

def EnlargedNote (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I : Obj X) (F P : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m → TermAt L t (I ∘ m) →
    Together L i (s.to m) (z.note ∘ m) (atW (F ∘ m) t) (atW (P ∘ m) t)

def constant (P : Place.Row X) : Grid X := fun q _ => P q

theorem Alternatives.enlarge [Deep i] (b : Alternatives E i s u) (k : Built E i s)
    (p : Warrant E i s z₀) (t : Form E I i) (l : Questions E i s z₀ I H) :
    ∃ ρ, EnlargedNote E i s z₀ I H ρ ∧
      ReceiptRow E i s (s.atHome z₀) (s.view z₀) I (constant (s.given i z₀)) ρ := by
  obtain ⟨v,c⟩ := (b.pull t.drop).collect (k.pull t.drop) (p.note.pull t.drop)
    (l t.drop t.var).1
  have j : EnlargedNote E i s z₀ I H (fun a h => v (a,h)) := by
    intro Y L m x r x₀
    exact c.pull (Mahlo.along r t x₀)
  refine ⟨_,j,?_⟩
  intro Y L m x r x₀
  let z := j r x₀
  exact ⟨z.result,(Warrant.fits k p).pull r,p.persist.pull r,
    z.respond (k.pull r) (p.pull r) (l r x₀).2⟩

theorem ReceiptRow.transfer [Deep i] (p : ReceiptRow E i s a π I (constant H) τ)
    (k : Built E i s) (v : View E i i s.base a.room π) (l : Projection E i a d σ) :
    ReceiptRow E i s d (raw σ π) I (constant (raw σ H)) τ := by
  intro Y L m j r j₀
  exact ReadyAt.relocate (a:=a.to m) (d:=d.to m) (π:=π ∘ m) (H:=H ∘ m) (σ:=σ ∘ m)
    (p r j₀) (k.pull r) (v.pull r) (l.pull r)

end

section
/-! Return a single menu whose answers survive all future projections. -/
structure Settled (E : Base X) (i : Nat) (s : Booklet X) (a : Field X)
    (π H : Place.Row X) (I : Obj X) (ρ : Place.Row X) (q : Obj X) : Prop where
  row : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
      PaidAbove L i (s.to m) (a.to m) (π ∘ m) (H ∘ m) (atW (ρ ∘ m) j) (q ∘ m)

theorem ReadyAt.settle [Deep i] (k : Built E i s) (l : View E i i s.base a.room π)
    (p : ReadyAt E i s a π H f) (h : Projection E i a d σ)
    (v : Ready E i (deck i s.width) q)
    (c : bought i d (claim i s.base π H s.width s.text f) σ q E id) :
    PaidAbove E i s d (raw σ π) (raw σ H) f q := by
  intro Y L m w o r w₀ j Z K n x b x₀ a₀ b₀
  exact Duplex.allAt (p.refund k l) k.baseOK.menuType.data h v c r w₀ j b x₀ a₀ b₀

theorem ReceiptRow.settle [Deep i] (p : ReceiptRow E i s a π I (constant H) τ)
    (k : Built E i s) (l : View E i i s.base a.room π)
    (p₀ : Landing E i s y) (r : Projection E i a (component s.ground id y) σ)
    (t : Form E I i) (z : Internal E i s.width s.kinds I) :
    ∃ v θ γ q, Rise E i s (component s.ground id y) v θ γ q ∧
      Settled E i s (component s.ground id v) (raw θ (raw σ π)) (raw θ (raw σ H)) I τ q := by
  let u := l.compose r.view
  have d₁ : ReceiptRow E i s (component s.ground id y) (raw σ π) I (constant (raw σ H)) τ :=
    ReceiptRow.transfer p k l r
  obtain ⟨w,f,g,q,c⟩ := buildBatch k p₀.age p₀.booked u t z d₁
  refine ⟨_,_,_,_,⟨⟨c.typed,c.kept⟩,c.larger.back,c.choices⟩,⟨?_⟩⟩
  intro Y L m j a j₀
  exact ReadyAt.settle (a:=(component s.ground id y).to m) (d:=(component s.ground id w).to m)
    (π:=raw σ π ∘ m) (σ:=via (component s.ground id y) (component s.ground id w) f ∘ m) (H:=raw σ H ∘ m) (k.pull a) (u.pull a) (d₁ a j₀)
    (c.larger.link.obeys.pull a) (c.choices.typed.pull a) (c.holds a j₀)

end

end

end LocalFields

end

end AddressClosure
end Place

end

end Annotated.Layered.Mahlo
