module

public import IIR.MahloStep.Challenges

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
/-! A registered small atom holds on the inner field exactly when its pullback along
the anchor holds. -/
theorem Exposes.lower [Deep i] (a : Exposes E i s P₀ x) (p : Counting E i s c)
    (w₀ : Here E (c.room i) w)
    (h : Insists E i s (c.entry w) x) :
    Has E (meaning i s.base (c.room i) (raw c.home s.route) x) w := by
  let k := p.table.known
  let v := k.book.original.compose p.view
  refine (a.reads (.refl E) v w₀).mpr ?_
  refine p.site.dismiss (p.site.fitsNo (v.form a.held.typed)) w₀ ?_
  intro Y L m y r y₀ j d
  let b := p.pull r
  have ne : Excludes L i (s.to m) ((c.to m).entry y) (P₀ ∘ m) := by
    refine b.excludes y₀ (a.toSpark.pull r) ?_

    intro Z K n v' r' u₀ t e
    exact (b.site.pull r').refute ((v.form a.held.typed).pull (r.comp r'))
      (y₀.pull r') (d.pull r') u₀ t e
  refine (b.finished y₀).mpr (h r (b.actual y₀)
    ((p.moving.read r (w₀.pull r) y₀).mp j) ?_)
  intro Z K n z r' z₁ j' t
  intro Z' K' n' z' f r₁ s₁ k₁ t₁
  exact Excludes.consume (Excludes.future (ne.pull r') ((b.actual y₀).pull r') z₁ j')
    (k.pull (r.comp r')) z₁ (a.pull (r.comp r')) t r₁ s₁ k₁ t₁

theorem Exposes.result [Deep i] (a : Exposes E i s P₀ x) (p : Counting E i s c) :
    Revealed E i s c x :=
  fun r w => ⟨(a.pull r).lower (p.pull r) w,(a.pull r).rise (p.pull r) w⟩

end

section
/-! At every registered guard node, each legal branch supplies an atom that can be
transported. -/
theorem Clause.horns [Deep i] (h : Clause E i s x) (k : Built E i s) :
    Form E (LocalFields.horns i s.base x) i ∧ Internal E i s.width s.kinds (LocalFields.horns i s.base x) :=
  ⟨VTree.size (localWords k.book.original.source).syntaxTy h.typed,
    ((Atlas.parts k) (.refl E) h.typed h.code).1⟩

theorem Clause.twigs [Deep i] (h : Clause E i s x) (k : Built E i s)
    (t₀ : TermAt E t (LocalFields.horns i s.base x)) : Clause E i s (twig i s.base x t) := by
  let b := (localWords k.book.original.source).syntaxTy
  exact ⟨use (h.horns k).1 (names b) (children b h.typed) t₀,
    (((Atlas.parts k) (.refl E) h.typed h.code).2 t₀).1⟩

theorem Clause.spark [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (t₀ : TermAt E t (LocalFields.horns i s.base x)) :
    Exposes E i s (right (words i s.base) (horn i s.base x t))
      (leaf i s.base (horn i s.base x t)) := by
  let b := (localWords k.book.original.source).syntaxTy
  let d := use (h.horns k).1 b (gates b h.typed) t₀
  refine leafFrom k d ⟨(localWords k.book.original.source).light (.refl E) d,?_⟩
  intro Y L m v r v₀
  exact (((Atlas.parts k) r (h.typed.pull r) (h.pull r).code).2 (t₀.pull r)).2 v₀

theorem Clause.leafReads [Charged 0] [Deep i] (h : Clause E i s x) (p : Counting E i s c)
    (t₀ : TermAt E t (LocalFields.horns i s.base x)) :
    Revealed E i s c (leaf i s.base (horn i s.base x t)) :=
  (h.spark p.table.known t₀).result p

end

section
/-! Register the branch atoms of each guard already in the table. Their parameters
range only over the width of the registered node. -/
theorem Clause.lamp [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (LocalFields.horns i s.base x)) :
    Clause E i s (leaf i s.base (horn i s.base x t)) :=
  ⟨(h.spark k t₀).typed,(v (.refl E) h.typed h.code t₀).1⟩

end

section
/-! Unfold the refusal conditions separately, including all new branches and
successors under change of base. -/
def NoFlares (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (x w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y},
    Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      TermAt L t (horns i M x ∘ m) →
      Has L (meaning i (M.to m) (N.to m) (π ∘ m)
        (flare i (M.to m) (x ∘ m) t)) v → Halt L (N.to m) v

theorem Clause.eachLight [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (t₀ : TermAt E t (LocalFields.horns i s.base x))
    (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (flare i s.base x t)) w ↔
    Has E (right (forwards N π (words i s.base)) (horn i s.base x t)) w ∧
      Has E (meaning i s.base N π (twig i s.base x t)) w := by
  let z := h.spark k t₀
  let b := (localWords k.book.original.source).syntaxTy
  have u : TermAt E (horn i s.base x t) (family i s.base.pt) :=
    use (h.horns k).1 b (gates b h.typed) t₀
  exact (duelReads z.typed (h.twigs k t₀).typed v w₀).trans
    (and_congr (Guard.atom (Guard.along v) (Guard.litAlong v) u w₀) Iff.rfl)

theorem Clause.sides [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π x) w ↔ NoFlares E i s.base N π x w := by
  refine (Guard.casesOf (Guard.along v) h.typed w₀).trans ?_
  constructor
  · intro a Y L m t u r t₀ e u₀ d
    obtain ⟨b,l⟩ := ((h.pull r).eachLight (k.pull r) u₀ (v.pull r) t₀).mp d
    refine a r t₀ e u₀ b ?_
    rw [Guard.hiMove,Guard.valueMove]
    exact l
  · intro a Y L m t u r t₀ e u₀ b l
    rw [Guard.hiMove,Guard.valueMove] at l
    exact a r t₀ e u₀ (((h.pull r).eachLight (k.pull r) u₀ (v.pull r) t₀).mpr ⟨b,l⟩)

end

section
/-! Gather the child questions at a node into a family of object formulas, each
excluding simultaneous truth of the corresponding conditions. -/
def rayPart (i : Nat) (s : Booklet X) (x t : Obj X) :=
  reverseOf i s (flare i s.base x t)

def rays (i : Nat) (s : Booklet X) (x : Obj X) :=
  funOf (horns i s.base x) (localNames i s.base) (rayPart i (s.to Prod.fst) (next x) Prod.snd)

def spectrum (i : Nat) (s : Booklet X) (x : Obj X) :=
  universalAtHome i s (horns i s.base x) (rays i s x)

omit [WithTrees] in
theorem reverseMove (i : Nat) (s : Booklet X) (x : Obj X) (m : Y → X) :
    reverseOf i s x ∘ m = reverseOf i (s.to m) (x ∘ m) :=
  Guard.negateMove i (family i s.base.pt) (bright i s.base) x m

omit [WithTrees] in
theorem rayPartMove (i : Nat) (s : Booklet X) (x t : Obj X) (m : Y → X) :
    rayPart i s x t ∘ m = rayPart i (s.to m) (x ∘ m) (t ∘ m) := by
  unfold rayPart
  rw [reverseMove, flareMove]
  rfl

omit [Recipes] [Book] [WithTrees] in
theorem rayAbsMove (a b : Obj X) (v : Family X) (m : Y → X) :
    funOf a b v ∘ m = funOf (a ∘ m) (b ∘ m) (v ∘ changed m) := rfl

omit [WithTrees] in
theorem raysMove (i : Nat) (s : Booklet X) (x : Obj X) (m : Y → X) :
    rays i s x ∘ m = rays i (s.to m) (x ∘ m) := by
  unfold rays
  rw [rayAbsMove,rayPartMove]
  rfl

omit [WithTrees] in
theorem rayFill (i : Nat) (s : Booklet X) (x t : Obj X) :
    fill (rayPart i (s.to Prod.fst) (next x) Prod.snd) t = rayPart i s x t :=
  rayPartMove i (s.to Prod.fst) (next x) Prod.snd (fun r => (r,t r))

end

section
/-! Gather the child questions at a node into a family of object formulas, each
excluding simultaneous truth of the corresponding conditions. -/
theorem Clause.pairCode [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (LocalFields.horns i s.base x)) :
    Clause E i s (flare i s.base x t) := by
  let b := k.book.original.source
  exact ⟨Guard.conjoinAt (localWords b) (h.spark k t₀).typed (h.twigs k t₀).typed
    (alwaysOn b).typed,(v (.refl E) h.typed h.code t₀).2⟩

end

section
/-! Gather the child questions at a node into a family of object formulas, each
excluding simultaneous truth of the corresponding conditions. -/
omit [Recipes] [WithTrees] in
theorem rayRule {F₀ : Family X} (u : Form E A i) (b : Form E B j)
    (f : TermAt u.bind F₀ (next B)) (q : TermAt E t A) (e : fill F₀ t = z) :
    EqAt E (call A B (funOf A B F₀) t) z B := by
  rw [← e]
  exact Script.beta u (b.wk u.drop) f q

theorem Clause.pairNeg [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (LocalFields.horns i s.base x)) :
    Clause E i s (rayPart i s x t) := (h.pairCode k v t₀).opposite k

theorem Clause.pairAlong [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) {a : Obj Y} (r : Arrow L E m)
    (a₀ : TermAt L a (LocalFields.horns i s.base x ∘ m)) :
    TermAt L (rayPart i (s.to m) (x ∘ m) a) (localNames i s.base ∘ m) := by
  let a' : TermAt L a (LocalFields.horns i (s.to m).base (x ∘ m)) := a₀
  exact ((h.pull r).pairNeg (k.pull r) (Lamps.pull v r) a').typed

theorem Clause.stem [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) :
    TermAt (h.horns k).1.bind (rayPart i (s.to Prod.fst) (next x) Prod.snd)
      (next (localNames i s.base)) := by
  let b := (h.horns k).1
  exact h.pairAlong k v b.drop b.var

theorem Clause.beta [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (LocalFields.horns i s.base x)) :
    EqAt E (call (LocalFields.horns i s.base x) (localNames i s.base) (rays i s x) t)
      (rayPart i s x t) (localNames i s.base) :=
  rayRule (h.horns k).1 (localWords k.book.original.source).namesTy (h.stem k v) t₀ (rayFill i s x t)

theorem Clause.light [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (v : Lamps E i s.base s.width s.text) :
    Sentences E i s (LocalFields.horns i s.base x) (rays i s x) := by
  let b := (h.horns k).1
  let d := (localWords k.book.original.source).namesTy
  let z := funLam b d (h.stem k v)
  refine ⟨b,(h.horns k).2,z,?_⟩
  intro Y L m y r y₀
  have w : Lamps L i (s.base.to m) (s.width ∘ m) (s.text ∘ m) := Lamps.pull v r
  let p := h.pull r
  let e := p.beta (k.pull r) w y₀
  rw [raysMove]
  exact ⟨e.first,transfer (p.pairNeg (k.pull r) w y₀).code e.rev⟩

end

section
/-! The family of negations indexed by the branches recovers the reading of the
original node pointwise. -/
theorem Clause.rayRead [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (b : Lamps E i s.base s.width s.text) (t₀ : TermAt E t (LocalFields.horns i s.base x))
    (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (call (LocalFields.horns i s.base x) (localNames i s.base) (rays i s x) t)) w ↔
      Has E (Place.no N (meaning i s.base N π (flare i s.base x t))) w := by
  let a := h.pairCode k b t₀
  let u := (h.light k b).each (.refl E) t₀
  let d := (Guard.read v).guardEq u.typed (a.opposite k).typed (h.beta k b t₀) w₀
  exact Iff.trans ⟨fun e => e.byEq d,fun e => e.byEq d.rev⟩ (a.negated v w₀)

theorem Clause.fold [Charged 0] [Deep i] (h : Clause E i s x) (k : Built E i s)
    (b : Lamps E i s.base s.width s.text)
    (v : View E i i s.base N π) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (spectrum i s x)) w ↔ Has E (meaning i s.base N π x) w := by
  refine ((h.light k b).read v w₀).trans (Iff.trans ?_ (h.sides k v w₀).symm)
  constructor
  · intro a Y L m w' t r w'₀ e t₀ d
    have u := a r t₀
    rw [raysMove] at u
    let p := h.pull r
    let z := k.pull r

    let g := p.pairCode z (Lamps.pull b r) t₀
    let l := v.pull r
    exact l.target.refute (Guard.fixed (Guard.along l) g.typed).typed (w₀.pull r)
      ((p.rayRead z (Lamps.pull b r) t₀ l (w₀.pull r)).mp u) w'₀ e d
  · intro a Y L m t r t₀
    rw [raysMove]
    let p := h.pull r
    let z := k.pull r
    let l := v.pull r
    let g := p.pairCode z (Lamps.pull b r) t₀
    refine (p.rayRead z (Lamps.pull b r) t₀ l (w₀.pull r)).mpr
      (l.target.dismiss (Guard.fixed (Guard.along l) g.typed).typed (w₀.pull r) ?_)
    intro Z K n w' j w'₀ e d
    unfold Guard.formula at d
    change Has K (meaning i (s.base.to m) (N.to m) (π ∘ m)
      (flare i (s.base.to m) (x ∘ m) t) ∘ n) w' at d
    rw [meaningMove,flareMove] at d
    exact a (r.comp j) w'₀ e (t₀.pull j) d

end

section
/-! A guard is denied exactly when its original semantic interpretation is denied. -/
theorem Revealed.refused [Deep i] (p : Counting E i s c) (x₀ : Clause E i s x)
    (h : Revealed E i s c x) (w₀ : Here E (c.room i) w) :
    Declines E i s (c.entry w) x ↔
      Has E (no (c.room i) (meaning i s.base (c.room i) (raw c.home s.route) x)) w := by
  let k := p.table.known
  let b := k.book.original.compose p.view
  let d := (Guard.fixed (Guard.along b) x₀.typed).typed
  constructor
  · intro u
    refine p.site.dismiss d w₀ ?_
    intro Y L m y j y₀ z a
    rw [meaningMove] at a
    let q := p.pull j
    let t := q.actual y₀
    exact (q.finished y₀).mpr (((h j y₀).mpr a) (.refl _) t (.stay t)
      (Proceed.without (q.actual (w₀.pull j)) t ((q.direction (w₀.pull j) y₀).mp z)
        (Declines.pull u j)))
  · intro g Y L m z r z₀ t a
    let q := p.pull r
    let l := w₀.pull r
    obtain ⟨v,v₀,o,_,e,e₁⟩ := q.dial l z₀ t
    let k' := k.pull r
    let j := x₀.typed.pull r
    have d' := (h r v₀).mp (HereNow.entails k' j (Proceed.live k' e j a))
    change Has L (meaning i (s.base.to m) ((c.room i).to m)
      ((raw c.home s.route) ∘ m) (x ∘ m)) v at d'
    rw [← meaningMove] at d'
    intro Z K n w' f n₀ d₀ h₀ t₀
    exact Proceed.pay k' (q.actual v₀) z₀ e₁ ((q.finished v₀).mp
      (q.site.refute (d.pull r) l (g.pull r) v₀ o d')) n₀ d₀ h₀ t₀

theorem Revealed.negative [Deep i] (p : Counting E i s c) (x₀ : Clause E i s x)
    (h : Revealed E i s c x) : Revealed E i s c (reverseOf i s x) := by
  intro Y L m w r w₀
  let q := p.pull r
  exact (Clause.negative (p.table.known.pull r) (q.actual w₀) (x₀.pull r)).trans
    ((Revealed.refused q (x₀.pull r) (Revealed.pull h r) w₀).trans
      ((x₀.pull r).negated ((p.table.known.book.original.compose p.view).pull r) w₀).symm)

end

section
/-! To conjoin two relatively true assertions, transport the first along the
successors encountered when applying the second. -/
theorem stableDuel [Deep i] (k : Built E i s) (p : Warrant E i s z₀)
    (x₀ : Clause E i s x) (y₀ : Clause E i s y) :
    Insists E i s z₀ (duel i s.base x y) ↔ Insists E i s z₀ x ∧ Insists E i s z₀ y := by
  constructor
  · intro h
    refine ⟨Carries.force ?_ h,Carries.force ?_ h⟩
    · intro Y L m v r v₀ b
      rw [duelMove] at b
      exact ((rawDuel (k.pull r) v₀ (x₀.pull r) (y₀.pull r)).mp b).1
    · intro Y L m v r v₀ b
      rw [duelMove] at b
      exact ((rawDuel (k.pull r) v₀ (x₀.pull r) (y₀.pull r)).mp b).2
  · rintro ⟨h,g⟩ Y L m v r v₀ j d
    refine h r v₀ j ?_
    intro Z K n u t u₀ l a
    let b := Proceed.chain (p.pull (r.comp t)) (v₀.pull t) u₀ (j.pull t) l
    intro U₁ D₁ o₁ w₁ f₁ p₁ p₂ p₃ p₄
    refine g (r.comp t) u₀ b ?_ p₁ p₂ p₃ p₄
    intro U D o w e w₀ v' a'
    let s₀ := (t.comp e)
    let r₀ := r.comp s₀
    have q : HereNow D i (s.to (m ∘ (n ∘ o))) w (x ∘ (m ∘ (n ∘ o))) := Proceed.live (k.pull r₀) v' (x₀.typed.pull r₀) (HereNow.pull a e)
    have z₁ : HereNow D i (s.to (m ∘ (n ∘ o))) w (duel i (s.base.to (m ∘ (n ∘ o))) (x ∘ (m ∘ (n ∘ o))) (y ∘ (m ∘ (n ∘ o)))) := (rawDuel (k.pull r₀) w₀ (x₀.pull r₀) (y₀.pull r₀)).mpr ⟨q,a'⟩

    intro U₂ D₂ o₂ w₂ f₂ r₁ r₂ r₃ r₄
    refine d s₀ w₀ (Proceed.chain (v₀.pull s₀) (u₀.pull e) w₀ (l.pull e) v') ?_ r₁ r₂ r₃ r₄
    change HereNow D i (s.to (m ∘ (n ∘ o))) w (duel i s.base x y ∘ (m ∘ (n ∘ o)))
    rw [duelMove]
    exact z₁

theorem Revealed.dual [Deep i] (p : Counting E i s c)
    (x₀ : Clause E i s x) (y₀ : Clause E i s y)
    (h : Revealed E i s c x) (d : Revealed E i s c y) :
    Revealed E i s c (duel i s.base x y) := by
  intro Y L m w r w₀
  rw [duelMove]
  let v := (p.table.known.book.original.compose p.view).pull r
  exact (stableDuel (p.table.known.pull r) ((p.pull r).actual w₀)
    (x₀.pull r) (y₀.pull r)).trans ((and_congr (h r w₀) (d r w₀)).trans
      (duelReads (M:=s.base.to m) (x₀.typed.pull r) (y₀.typed.pull r) v w₀).symm)

end

section
/-! Equivalence of readings along every projection suffices both at a position and in
the registered inner field. No equality of the original terms is required. -/
def SameReading (E : Base X) (i : Nat) (s : Booklet X) (x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {v : Obj Y},
    Arrow L E m → View L i i (s.base.to m) N π → Here L N v →
      (Has L (meaning i (s.base.to m) N π (x ∘ m)) v ↔
        Has L (meaning i (s.base.to m) N π (y ∘ m)) v)

omit [WithTrees] in
theorem SameReading.pull (a : SameReading E i s x y) (r : Arrow L E m) :
    SameReading L i (s.to m) (x ∘ m) (y ∘ m) := fun j => a (r.comp j)

omit [WithTrees] in
theorem SameReading.sym (a : SameReading E i s x y) : SameReading E i s y x :=
  fun j b v => (a j b v).symm

omit [WithTrees] in
theorem SameReading.live [Deep i] (a : SameReading E i s x y) (k : Built E i s)
    (p : Warrant E i s z₀) (h : HereNow E i s z₀ x) :
    HereNow E i s z₀ y := by
  intro Y L m t σ v r t₀ t₁ j v₀ b
  exact (a r (((Warrant.source k p).pull r).compose j.view) v₀).mp
    (h r t₀ t₁ j v₀ b)

omit [WithTrees] in
theorem SameReading.stable [Deep i] (a : SameReading E i s x y) (k : Built E i s)
    (h : Insists E i s z₀ x) : Insists E i s z₀ y := by
  intro Y L m v r v₀ j d
  refine h r v₀ j ?_
  intro Z K n u t u₀ l b
  intro U D o w f t₁ t₂ t₃ p
  exact d t u₀ l (SameReading.live (SameReading.pull a (r.comp t)) (k.pull (r.comp t)) u₀ b) t₁ t₂ t₃ p

theorem SameReading.read [Deep i] (a : SameReading E i s x y) (p : Counting E i s c)
    (h : Revealed E i s c x) : Revealed E i s c y := by
  intro Y L m v r v₀
  let k := p.table.known
  let q := (k.book.original.compose p.view).pull r
  exact Iff.trans ⟨SameReading.stable (SameReading.pull (SameReading.sym a) r) (k.pull r),
    SameReading.stable (SameReading.pull a r) (k.pull r)⟩ ((h r v₀).trans (a r q v₀))

end

end Place.AddressClosure.LocalFields
end Annotated.Layered.Mahlo
