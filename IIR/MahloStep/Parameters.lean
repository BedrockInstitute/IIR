module

public import IIR.MahloStep.Revision

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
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
/-! The menu denial is equivalent to rejecting each actually decoded card. -/
def exclude (i : Nat) (s : Booklet X) (N : Room X) (π : Place.Row X) (f q : Obj X) :=
  reject i s.base N π (deck i s.width) (issue i s.base s.width s.text f) q

def cardAt (i : Nat) (s : Booklet X) (q t : Obj X) :=
  Place.Registry.forget i (i+1) s.width (item i (deck i s.width) q t)

omit [WithTrees] in
theorem excludeMove (i : Nat) (s : Booklet X) (N : Room X) (π : Place.Row X) (f q : Obj X)
    (m : Y → X) : exclude i s N π f q ∘ m =
      exclude i (s.to m) (N.to m) (π ∘ m) (f ∘ m) (q ∘ m) :=
  moveReject i s.base N π (deck i s.width) (issue i s.base s.width s.text f) q m

theorem denotes [Deep i] (k : Built E i s) (l : View E i i s.base N π)
    (v : TermAt E f (line s.width s.width)) (b : Ready E i (deck i s.width) q)
    (w₀ : Here E N w) (t₀ : TermAt E t (classOf i (deck i s.width) q)) :
    Has E (Place.no N (meaning i s.base N π
      (call (deck i s.width) (localNames i s.base) (issue i s.base s.width s.text f) (item i (deck i s.width) q t)))) w ↔
    Has E (Place.no N (reflectsAt i s N π f (cardAt i s q t))) w := by
  let a := k.book.names.toBranches
  let p := a.base.menuType.data
  let j := itemAt p b t₀
  let h := project a.base.small (one E (i+1)) j
  exact Registering.change l (use p a.form (a.issueAt v) j) (a.code v h) (a.issueBeta v j) w₀

theorem deniesOne [Deep i] (k : Built E i s) (l : View E i i s.base N π)
    (v : TermAt E f (line s.width s.width)) (b : Ready E i (deck i s.width) q)
    (w₀ : Here E N w) (t₀ : TermAt E t (classOf i (deck i s.width) q))
    (h : Has E (exclude i s N π f q) w) :
    Has E (Place.no N (reflectsAt i s N π f (cardAt i s q t))) w :=
  (denotes k l v b w₀ t₀).mp (Registering.take l k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt v) b w₀ h t₀)

theorem denyAll [Deep i] (k : Built E i s) (l : View E i i s.base N π)
    (v : TermAt E f (line s.width s.width)) (b : Ready E i (deck i s.width) q)
    (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
      Arrow L E m → TermAt L t (classOf i (deck i s.width) q ∘ m) →
        Has L (Place.no (N.to m) (reflectsAt i (s.to m) (N.to m) (π ∘ m) (f ∘ m)
          (cardAt i (s.to m) (q ∘ m) t))) (w ∘ m)) :
    Has E (exclude i s N π f q) w := by
  refine Registering.introduce l k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt v) b w₀ ?_
  intro Y L m t r t₀
  rw [issueMove]
  exact (denotes (k.pull r) (l.pull r) (v.pull r) (b.pull r) (w₀.pull r) t₀).mpr (h r t₀)

end

section
/-! Combine the two denials without changing the underlying menu. -/
omit [WithTrees] in
theorem cardTyped [Deep i] (k : Built E i s) (b : Ready E i (deck i s.width) q)
    (t₀ : TermAt E t (classOf i (deck i s.width) q)) :
    TermAt E (cardAt i s q t) s.width :=
  project k.baseOK.small (one E (i+1)) (itemAt k.baseOK.menuType.data b t₀)

theorem Together.allNo [Deep i] (j : Together E i s f g v) (k : Built E i s)
    (l : View E i i s.base N π) (b : Ready E i (deck i s.width) q)
    (w₀ : Here E N w) (p : Has E (exclude i s N π f q) w)
    (r : Has E (exclude i s N π g q) w) : Has E (exclude i s N π v q) w := by
  refine denyAll k l j.result b w₀ ?_
  intro Y L m t a t₀
  have u : Has L (exclude i s N π f q ∘ m) (w ∘ m) := p.pull a
  have h : Has L (exclude i s N π g q ∘ m) (w ∘ m) := r.pull a
  rw [excludeMove] at h u
  let k₀ := k.pull a
  exact (j.pull a).refuse k₀ (l.pull a) (cardTyped k₀ (b.pull a) t₀) (w₀.pull a)
    (deniesOne k₀ (l.pull a) (j.prior.pull a) (b.pull a) (w₀.pull a) t₀ u)
    (deniesOne k₀ (l.pull a) (j.extra.pull a) (b.pull a) (w₀.pull a) t₀ h)

end

section
/-! Any common response answers the new request under failure of the old one. -/
def Answered (i : Nat) (s : Booklet X) (z : Slip X)
    (d : Field X) (σ : Place.Row X) (q g : Obj X) :=
  Place.no d.room (exclude i s d.room (raw σ (s.view z)) g q)

theorem Together.fresh [Deep i] (j : Together E i s z₀.note g v) (k : Built E i s)
    (p : Warrant E i s z₀) (l : Projection E i (s.atHome z₀) a σ)
    (b : Ready E i (deck i s.width) q)
    (u : PaidAbove E i s a (raw σ (s.view z₀)) (raw σ (s.given i z₀)) v q)
    (d₀ : Ground E i d) (t : Projection E i a d π) :
    Pointwise E i s z₀ d (raw π σ) q
      (exclude i s d.room (raw (raw π σ) (s.view z₀)) g q) := by
  intro Y L m w r w₀ h e e'
  let k' := k.pull r
  let p' := p.pull r
  let c := (l.compose t).pull r
  change Has L (exclude i s d.room (raw (raw π σ) (s.view z₀)) z₀.note q ∘ m) _ at e
  rw [excludeMove] at e e'
  exact u r (d₀.pull r) (t.pull r) (.refl L) w₀ h
    ((j.pull r).allNo k' ((Warrant.source k' p').compose c.view) (b.pull r) w₀ e e')

theorem Together.answer [Deep i] (j : Together E i s z₀.note g v) (k : Built E i s)
    (p : Warrant E i s z₀) (l : Projection E i (s.atHome z₀) a σ)
    (b : Ready E i (deck i s.width) q)
    (u : PaidAbove E i s a (raw σ (s.view z₀)) (raw σ (s.given i z₀)) v q)
    (d₀ : Ground E i d) (t : Projection E i a d π)
    (w₀ : Here E d.room w) (h : Has E (s.given i z₀) (atW σ (atW π w)))
    (e : Has E (absent i s z₀ d (raw π σ) q) w) :
    Has E (Answered i s z₀ d (raw π σ) q g) w := by
  let a₁ := (Warrant.source k p).compose (l.compose t).view
  let a₂ := Registering.valid a₁ k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt j.extra) b
  exact Pointwise.deny (j.fresh k p l b u d₀ t) k p (l.compose t) b a₂.typed w₀ h e

end

section
/-! After the real landing, choose one recorded menu and a witness for each question. -/
def Fulfilled (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (a : Field X) (σ : Place.Row X) (I : Obj X) (F : Place.Row X) (q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {π : Place.Row Y} {w t : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d π → Here L d.room w →
    Has L (s.given i z ∘ m) (atW (σ ∘ m) (atW π w)) →
    Has L (absent i (s.to m) (z.to m) d (raw π (σ ∘ m)) (q ∘ m)) w →
    TermAt L t (I ∘ m) →
      Has L (Answered i (s.to m) (z.to m) d (raw π (σ ∘ m)) (q ∘ m) (atW (F ∘ m) t)) w

omit [WithTrees] in
theorem Questions.pull (h : Questions E i s z₀ I H) (r : Arrow L E m) :
    Questions L i (s.to m) (z₀.to m) (I ∘ m) (H ∘ m) :=
  fun k => h (r.comp k)

theorem Questions.resolve [Deep i] (h : Questions E i s z₀ I H) (k : Built E i s)
    (c : Alternatives E i s u) (p : Warrant E i s z₀)
    (t : Form E I i) (z : Internal E i s.width s.kinds I)
    (a₀ : Landing E i s y)
    (l : Projection E i (s.atHome z₀) (component s.ground id y) σ) :
    ∃ v θ τ q, Rise E i s (component s.ground id y) v θ τ q ∧
      Fulfilled E i s z₀ (component s.ground id v) (raw θ σ) I H q := by
  obtain ⟨r,j,w⟩ := c.enlarge k p t h
  obtain ⟨v,θ,β,q,b,x⟩ :=
    ReceiptRow.settle w k (Warrant.source k p) a₀ l t z
  refine ⟨_,_,_,_,b,?_⟩
  intro Y L m d π w₀ j₀ e g u₀ m₀ h₀ a' t₀
  exact (j e t₀).answer (k.pull e) (p.pull e) ((l.compose b.toAge.down).pull e)
    (b.list.typed.pull e) (x.row e t₀) g u₀ m₀ h₀ a'

end

section
/-! A small recorded family of clauses can be read as a single universal guard. -/
structure Sentences (E : Base X) (i : Nat) (s : Booklet X) (I f : Obj X) : Prop where
  arity : Form E I i
  width : Internal E i s.width s.kinds I
  expr : TermAt E f (line I (localNames i s.base))
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (I ∘ m) → Clause L i (s.to m) (call (I ∘ m) (localNames i (s.base.to m)) (f ∘ m) t)

def universalAtHome (i : Nat) (s : Booklet X) (I f : Obj X) :=
  Guard.universal i (family i s.base.pt) (bright i s.base) I f

omit [WithTrees] in
theorem Sentences.pull (h : Sentences E i s I f) (r : Arrow L E m) :
    Sentences L i (s.to m) (I ∘ m) (f ∘ m) :=
  ⟨h.arity.wk r,h.width.pull r,h.expr.pull r,fun k => h.each (r.comp k)⟩

theorem Sentences.aggregate [Deep i] (h : Sentences E i s I f) (k : Built E i s) :
    Clause E i s (universalAtHome i s I f) := by
  let a := k.book.original.source
  let b := famTy a.points
  let u := (alwaysOn a).typed
  let t := h.arity
  refine ⟨universalAt b u t h.expr,k.book.blocks (.refl E) t h.width
    (oppositesAt b u t h.expr) ?_⟩
  let r := t.drop
  exact transfer ((h.each r t.var).opposite (k.pull r)).code
    (Guard.opposite (b.wk r) (u.pull r) (t.wk r) (h.expr.pull r) t.var).rev

theorem Sentences.read [Deep i] (h : Sentences E i s I f) (u : View E i i s.base N π)
    (w₀ : Here E N w) :
    Has E (meaning i s.base N π (universalAtHome i s I f)) w ↔
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y},
        Arrow L E m → TermAt L t (I ∘ m) →
        Has L (meaning i (s.base.to m) (N.to m) (π ∘ m) (call (I ∘ m) (localNames i (s.base.to m)) (f ∘ m) t)) (w ∘ m) := by
  let d := Guard.along u
  let a := (Guard.decode d).guards h.arity h.expr
  refine (Guard.every d (litAlong u) h.arity h.expr w₀).trans ?_
  constructor
  · intro b Y L m t r t₀
    have v := (a.pull r).apply (w₀.pull r) (b.pull r) t₀
    rw [Guard.hiMove,Guard.valueMove] at v
    exact v
  · intro p
    refine a.bring w₀ ?_
    intro Y L m t r t₀
    rw [Guard.hiMove, Guard.valueMove]
    exact p r t₀

end

section
/-! A registered clause gives a constant question with typed agreement. -/
theorem HereNow.byEq [Deep i] (k : Built E i s) (p : Warrant E i s z₀)
    (x₀ : TermAt E x (localNames i s.base)) (y₀ : TermAt E y (localNames i s.base))
    (e : EqAt E x y (localNames i s.base)) (a : HereNow E i s z₀ x) : HereNow E i s z₀ y := by
  intro Y L m t σ w r t₀ t₁ u w₀ b
  let v := ((Warrant.source k p).pull r).compose u.view
  exact (a r t₀ t₁ u w₀ b).byEq
    ((Guard.read v).guardEq (x₀.pull r) (y₀.pull r) (e.pull r) w₀)

structure Copies (E : Base X) (i : Nat) (s : Booklet X) (x g : Obj X) : Prop where
  form : TermAt E x (localNames i s.base)
  fixed : TermAt E g (line s.width s.width)
  same : ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (s.width ∘ m) →
      EqAt L (ticketOn i (s.to m) (g ∘ m) t) (x ∘ m) (localNames i (s.base.to m))

omit [WithTrees] in
theorem Copies.pull (h : Copies E i s x g) (r : Arrow L E m) :
    Copies L i (s.to m) (x ∘ m) (g ∘ m) :=
  ⟨h.form.pull r,h.fixed.pull r,fun k => h.same (r.comp k)⟩

omit [WithTrees] in
theorem Clause.asConstant [Deep i] (h : Clause E i s x) (k : Built E i s) :
    ∃ g, Copies E i s x g := by
  obtain ⟨t,t₀,l⟩ := h.code
  let v := k.baseOK.small
  let f := ignoreAt v v t₀
  refine ⟨_,h.typed,f,?_⟩
  intro Y L m y r y₀
  let z := k.book.names.toBranches.pull r
  let a := Script.beta (v.wk r) ((v.wk r).wk (v.wk r).drop)
    ((t₀.pull r).pull (v.wk r).drop) y₀
  exact (arrowEq z.base.small z.form z.expr.same
    (use z.base.small z.base.small (f.pull r) y₀) a).thenEq (l.pull r)

theorem Copies.ask [Deep i] (h : Copies E i s x g) (k : Built E i s)
    (a : Insists E i s z₀ x) : Gives E i s z₀ g := by
  intro Y L m v r v₀ b w
  refine a r v₀ b ?_
  obtain ⟨t,t₀,_⟩ := v₀.booked
  let y₀ := (k.pull r).book.names.toBranches.code (h.fixed.pull r) t₀
  intro Z K n u j u₀ c l
  exact w (.refl L) t₀ j u₀ c (HereNow.byEq (k.pull (r.comp j)) u₀
    (h.form.pull (r.comp j)) (y₀.pull j) ((h.same r t₀).rev.pull j) l)

end

section
/-! Use the stable interpretation to recover a clause from a successful lookup. -/
theorem Copies.reject [Deep i] (h : Copies E i s x g) (k : Built E i s)
    (b : Ready E i (deck i s.width) q) (l : View E i i s.base N π)
    (w₀ : Here E N w) (e : Has E (Place.no N (meaning i s.base N π x)) w) :
    Has E (exclude i s N π g q) w := by
  refine denyAll k l h.fixed b w₀ ?_
  intro Y L m t r t₀
  let a := cardTyped (k.pull r) (b.pull r) t₀
  let d := (k.pull r).book.names.toBranches.code (h.fixed.pull r) a
  have j : Has L (Place.no (N.to m) (meaning i s.base N π x ∘ m)) (w ∘ m) := e.pull r
  rw [meaningMove] at j
  exact (Registering.change (l.pull r) d (h.form.pull r) (h.same r a) (w₀.pull r)).mpr j

theorem Copies.confirm [Deep i] (h : Copies E i s x g) (k : Built E i s)
    (b : Ready E i (deck i s.width) q) (l : View E i i s.base N π)
    (w₀ : Here E N w) (e : Has E (Place.no N (exclude i s N π g q)) w) :
    Has E (meaning i s.base N π x) w := by
  let d := Guard.fixed (Guard.along l) h.form
  let u := Registering.valid l k.baseOK.menuType.data
    (k.book.names.toBranches.issueAt h.fixed) b
  refine d.extract w₀ (l.target.dismiss (l.target.fitsNo d.typed) w₀ ?_)
  intro Y L m t r t₀ j x'
  refine (l.target.pull r).refute (u.typed.pull r) (w₀.pull r) (e.pull r) t₀ j ?_
  change Has L (exclude i s N π g q ∘ m) t
  change Has L (Place.no (N.to m) (meaning i s.base N π x ∘ m)) t at x'
  rw [meaningMove] at x'
  rw [excludeMove]
  exact (h.pull r).reject (k.pull r) (b.pull r) (l.pull r) t₀ x'

end

section
/-! Prepare the actual questions and recover the universal clause from a common menu. -/
def AllTrue (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X) (I f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m → TermAt L t (I ∘ m) →
    Insists L i (s.to m) (z.to m) (call (I ∘ m) (localNames i (s.base.to m)) (f ∘ m) t)

def Describes (E : Base X) (i : Nat) (s : Booklet X) (I f : Obj X) (H : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m → TermAt L t (I ∘ m) →
    Copies L i (s.to m) (call (I ∘ m) (localNames i (s.base.to m)) (f ∘ m) t) (atW (H ∘ m) t)

omit [WithTrees] in
theorem AllTrue.pull (h : AllTrue E i s z₀ I f) (r : Arrow L E m) :
    AllTrue L i (s.to m) (z₀.to m) (I ∘ m) (f ∘ m) := fun k => h (r.comp k)

omit [WithTrees] in
theorem Proceed.allTrue (p : Warrant E i s z₀) (q : Warrant E i s z₁)
    (r : Proceed E i s z₀ z₁) (h : AllTrue E i s z₀ I f) :
    AllTrue E i s z₁ I f :=
  fun k t₀ => Proceed.withTruth (p.pull k) (q.pull k) (r.pull k) (h k t₀)

theorem Sentences.prepare [Deep i] (j : Sentences E i s I f) (k : Built E i s)
    (h : AllTrue E i s z₀ I f) :
    ∃ H, Describes E i s I f H ∧ Questions E i s z₀ I H := by
  let t := j.arity
  obtain ⟨x,q⟩ := (j.each t.drop t.var).asConstant (k.pull t.drop)
  have n : Describes E i s I f (fun a y => x (a,y)) :=
    fun r y => q.pull (Mahlo.along r t y)
  exact ⟨_,n,fun r y => ⟨(n r y).fixed,(n r y).ask (k.pull r) (h r y)⟩⟩

theorem Fulfilled.combine [Deep i] (b : Fulfilled E i s z₀ a σ I H q)
    (k : Built E i s) (p : Warrant E i s z₀) (h : Describes E i s I f H)
    (j : Sentences E i s I f) (l : Projection E i (s.atHome z₀) a σ)
    (r : Ready E i (deck i s.width) q) :
    Through E i s z₀ a σ q (universalAtHome i s I f) := by
  intro Y L m d π w e d₀ t w₀ u c
  let v := ((Warrant.source k p).pull e).compose ((l.pull e).compose t).view
  refine ((j.pull e).read v w₀).mpr ?_
  intro Z K n x y x₀
  let f₀ := e.comp y
  have c' : Has K (absent i (s.to m) (z₀.to m) d (raw π (σ ∘ m)) (q ∘ m) ∘ n)
      (w ∘ n) := c.pull y
  rw [absentMove] at c'
  exact (h f₀ x₀).confirm (k.pull f₀) (r.pull f₀) (v.pull y) (w₀.pull y)
    (b f₀ (d₀.pull y) (t.pull y) (w₀.pull y) (u.pull y) c' x₀)

end

section
/-! Universal truth in the small room is equivalent to every typed instance. -/
theorem Sentences.one [Deep i] (h : Sentences E i s I f) (k : Built E i s)
    (p : Warrant E i s z₀) (t₀ : TermAt E t I)
    (q : HereNow E i s z₀ (universalAtHome i s I f)) : HereNow E i s z₀ (call I (localNames i s.base) f t) := by
  intro Y L m y σ w j a b r w₀ d
  let l := ((Warrant.source k p).pull j).compose r.view
  exact ((h.pull j).read l w₀).mp (q j a b r w₀ d) (.refl L) (t₀.pull j)

theorem Sentences.takeEach [Deep i] (h : Sentences E i s I f) (k : Built E i s)
    (q : Insists E i s z₀ (universalAtHome i s I f)) : AllTrue E i s z₀ I f := by
  intro Y L m t r t₀ Z K n v a v₀ b u
  refine q (r.comp a) v₀ b ?_
  intro U B o z j z₁ e d
  let c := r.comp (a.comp j)
  intro R G n' z' o' a' b' c' f'
  exact u j z₁ e ((h.pull c).one (k.pull c) z₁ (t₀.pull (a.comp j)) d) a' b' c' f'

theorem Sentences.gain [Deep i] (h : Sentences E i s I f) (k : Built E i s)
    (a : Alternatives E i s u) (p : Warrant E i s z₀)
    (q : AllTrue E i s z₀ I f) (d : Landing E i s y)
    (l : Projection E i (s.atHome z₀) (component s.ground id y) σ) :
    Gain E i s z₀ (component s.ground id y) σ (universalAtHome i s I f) := by
  obtain ⟨H,w,b⟩ := h.prepare k q
  obtain ⟨v,θ,τ,t,o,u⟩ := Questions.resolve b k a p h.arity h.width d l
  exact ⟨_,_,_,_,o,Fulfilled.combine u k p w h (l.compose o.toAge.down) o.list.typed⟩

omit [WithTrees] in
theorem universalHereMove (i : Nat) (s : Booklet X) (I f : Obj X) (m : Y → X) :
    universalAtHome i s I f ∘ m = universalAtHome i (s.to m) (I ∘ m) (f ∘ m) := rfl

theorem Sentences.reply [Deep i] (h : Sentences E i s I f) (k : Built E i s)
    (a : Alternatives E i s u) (p : Warrant E i s z₀)
    (q : AllTrue E i s z₀ I f) (c : Declines E i s z₀ (universalAtHome i s I f)) :
    Ends E i s z₀ := by
  intro U B n z o j z₁ z₂ d
  refine forceBy k p (h.aggregate k) ?_ c j z₁ z₂ d
  intro Z K e y π l w t
  rw [universalHereMove]
  exact Sentences.gain (s:=s.to e) (z₀:=z₀.to e) (y:=y) (σ:=π)
    (h.pull l) (k.pull l) (a.pull l) (p.pull l)
    (AllTrue.pull q l) w t

theorem Sentences.exchange [Deep i] (h : Sentences E i s I f) (k : Built E i s)
    (a : Alternatives E i s u) (p : Warrant E i s z₀) :
    Insists E i s z₀ (universalAtHome i s I f) ↔ AllTrue E i s z₀ I f := by
  refine ⟨h.takeEach k,?_⟩
  intro g Y L m v r v₀ b c U B n z o j z₁ z₂ d
  rw [universalHereMove] at c
  exact (h.pull r).reply (k.pull r) (a.pull r) v₀
    (Proceed.allTrue (p.pull r) v₀ b (AllTrue.pull g r)) c j z₁ z₂ d

end

end LocalFields
end AddressClosure
end Place
end Annotated.Layered.Mahlo
