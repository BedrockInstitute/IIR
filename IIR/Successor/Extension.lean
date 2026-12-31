module

public import IIR.Successor.Worlds

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel.Roster
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

section
variable (h : Logic E i C T s₁ M D)
include h

section
/-! Combine a successor position and its strengthened registration into an edge. -/
theorem linkChange (w₀ : Here E M w)
    (γ₀ : TermAt E γ (Agenda i C T)) (e : EqAt E η δ (Agenda i C T)) :
    Has E (links i C T M D γ η) w ↔ Has E (links i C T M D γ δ) w := by
  let a₀ := task h
  let p := (linked (h.pull a₀.drop) (γ₀.pull a₀.drop) a₀.var).typed.use (w₀.pull a₀.drop)
  let q := sameFill a₀ p e.first e.second e
  exact ⟨fun r => r.byEq q,fun r => r.byEq q.rev⟩

theorem edgeTo (p : TermAt E w (Seat i C T M))
    (v₀ : Here E M v) (e : Way E M (oldPoint i C T M w) v)
    (δ₀ : TermAt E δ (Agenda i C T))
    (b : Stronger E i C T M D (current i C T M w) v δ) :
    Way E (station i C T M D) w (seat i C T M v δ) := by
  let t := currentAt h p
  let a := seatAt h v₀ δ₀
  let e' := oldPointEq h v₀ δ₀
  let b' := currentEq h v₀ δ₀
  let q := h.site.points
  let x₀ := h.site.passage q.drop ((oldAt h p).pull q.drop) q.var
  let r := sameFill q x₀ e'.first e'.second e'
  refine (progresses h p a).mpr ⟨e.byEq r.rev,?_⟩
  let k₀ := (linked h t b'.first).typed q.drop q.var
  let k := sameFill q k₀ e'.first e'.second e'
  intro Y L m u j s₀
  exact (readLink h t b'.first e'.first).mp
    (((linkChange h v₀ t b').mpr ((readLink h t δ₀ v₀).mpr b)).byEq k.rev) s₀

end

section
/-! Denial at a successor is equivalent to testing the reply condition anew at each
strengthening of the registration. -/
theorem denyAt (a₀ : TermAt E w (Seat i C T M)) (d : Fixed E M (i+1) α) :
    Has E (Mahlo.Place.no (station i C T M D) (promotes i C T M D α)) w ↔
      Denies E i C T D M (current i C T M w) (oldPoint i C T M w) α := by
  constructor
  · intro g Y L m v η r v₀ e η₀ b p
    let j := h.pull r
    let y := seatAt j v₀ η₀
    let l := edgeTo j (a₀.pull r) v₀ e η₀ b
    let k := (paidEq j (d.pull r) (oldPointEq j v₀ η₀) (currentEq j v₀ η₀)).mpr p
    let o := ((site h).pull r).refute ((fit h d).pull r) (a₀.pull r) (g.pull r) y l (decodePull.mpr k)
    exact (paidEq j j.site.stopped (oldPointEq j v₀ η₀) (currentEq j v₀ η₀)).mp
      (decodePull.mp o)
  · intro p
    refine (site h).dismiss (fit h d) a₀ ?_
    intro Y L m v r v₀ e q
    let j := h.pull r
    obtain ⟨s',b₀⟩ := (progresses j (a₀.pull r) v₀).mp e
    exact decodePull.mpr (p r (oldAt j v₀) s' (currentAt j v₀) b₀ (decodePull.mp q))

end

section
/-! Commute denial with the interpretation only for the codes actually supplied. -/
theorem replace (a₀ : Fixed E M (i+1) α) (b₀ : Fixed E M (i+1) β)
    (e : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (M.to m) v → (Has L (α ∘ m) v ↔ Has L (β ∘ m) v))
    (p : TermAt E w (Seat i C T M)) :
    Has E (promotes i C T M D α) w ↔ Has E (promotes i C T M D β) w := by
  let γ₀ := currentAt h p
  let w₀ := oldAt h p
  rw [decodeAt,decodeAt]
  exact ⟨fun k => through h γ₀ w₀ a₀ b₀ k (fun r x₀ _ => (e r x₀).mp),
    fun k => through h γ₀ w₀ b₀ a₀ k (fun r x₀ _ => (e r x₀).mpr)⟩

variable (t₀ : Equipped E i C T)
include t₀

theorem refuted (a₀ : TermAt E a T) (w₀ : TermAt E w (Seat i C T M)) :
    Has E (promotes i C T M D (Mahlo.Place.right D (s₁.deny a))) w ↔
      Has E (Mahlo.Place.no (station i C T M D)
        (promotes i C T M D (Mahlo.Place.right D a))) w := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let d := h.fixed r a₀
  let n := h.fixed r (h.syntaxAt.deny r a₀)
  obtain ⟨_,x₀⟩ := t₀.seed
  refine (replace h n (d.flip h.site) (fun u v => h.deny u (a₀.pull u) v) w₀).trans ?_
  refine decodeAt.trans (Iff.trans ?_ (denyAt h w₀ d).symm)
  exact opposite h (currentAt h w₀) (oldAt h w₀) t₀.parts x₀ a₀

theorem gain (a₀ : TermAt E a T) (w₀ : TermAt E w (Seat i C T M))
    (k : Has E (Mahlo.Place.no (station i C T M D)
        (promotes i C T M D (Mahlo.Place.right D (s₁.deny a)))) w) :
    Has E (promotes i C T M D (Mahlo.Place.right D a)) w := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let b₀ := h.syntaxAt.deny r a₀
  obtain ⟨_,x₀⟩ := t₀.seed
  let n := h.fixed r b₀
  let d := h.fixed r a₀
  let j := currentAt h w₀
  let v := oldAt h w₀
  let p := (opposite h j v t₀.parts x₀ b₀).mpr ((denyAt h w₀ n).mp k)
  refine decodeAt.mpr (through h j v (n.flip h.site) d p ?_)
  intro Y L m z l z₀ _ g
  refine (d.pull l).extract z₀ ((h.site.pull l).dismiss (((d.flip h.site).pull l).typed) z₀ ?_)
  intro Z K s' w u q e t
  exact (h.site.pull (l.comp u)).refute (n.typed.pull (l.comp u)) (z₀.pull u)
    (g.pull u) q e ((h.deny (l.comp u) (a₀.pull (l.comp u)) q).mpr t)

end

end

section
/-! The reading of each well-formed code in T is stable in the field of lists. The
code type remains T. -/
omit [Book] [WithTrees] [WithComputation] [Deep i] in
theorem promotePull :
    promotes i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) (α ∘ m) =
      (promotes i C T M D α) ∘ m := rfl

omit [Book] [WithTrees] [WithComputation] [Deep i] in
theorem rollAt :
    Mahlo.Place.right (roll i C T M D) a =
      promotes i C T M D (Mahlo.Place.right D a) := rfl

variable (h : Logic E i C T s₁ M D)
include h

variable (t₀ : Equipped E i C T)
include t₀

theorem stableAt (a₀ : TermAt E a T) :
    Fixed E (station i C T M D) (i+1) (promotes i C T M D (Mahlo.Place.right D a)) := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let d : Fixed E M (i+1) (Mahlo.Place.right D a) := h.fixed r a₀
  refine ⟨fit h d,movement h d,?_⟩
  intro Y L m v g v₀ k
  rw [← promotePull]
  refine gain (h.pull g) (t₀.pull g) (a₀.pull g) v₀ ?_
  let b := h.syntaxAt.deny r a₀
  let n : Fixed E M (i+1) (Mahlo.Place.right D (s₁.deny a)) := h.fixed r b
  have e := (fit h n).pull g
  rw [← promotePull] at e
  refine ((site h).pull g).dismiss e v₀ ?_
  intro Z K l v' u v₀' g' x₀
  let j := g.comp u
  have b' := refuted (h.pull j) (t₀.pull j) (a₀.pull j) v₀'
  rw [← promotePull] at x₀
  have x₁ := b'.mp x₀
  have q := (((site h).fitsNo (fit h d)).pull j)
  exact ((site h).pull j).refute q (v₀.pull u) (k.pull u) v₀' g' x₁

end

section
/-! The same list condition interprets the code under every open substitution and
gives its pointwise computation laws. -/
omit [Book] [WithTrees] [WithComputation] [Deep i] in
theorem rollPull {b : Obj Y} :
    Mahlo.Place.right ((roll i C T M D) ∘ m) b =
      promotes i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) (Mahlo.Place.right (D ∘ m) b) := rfl

variable (h : Logic E i C T s₁ M D)
include h

variable (t₀ : Equipped E i C T)
include t₀

theorem register {b : Obj Y} (r : Arrow L E m) (a₀ : TermAt L b (T ∘ m)) :
    Fixed L ((station i C T M D).to m) (i+1) (Mahlo.Place.right ((roll i C T M D) ∘ m) b) := by
  rw [rollPull]
  exact stableAt (h.pull r) (t₀.pull r) a₀

theorem truth {v : Obj Y} (r : Arrow L E m) (v₀ : Here L ((station i C T M D).to m) v) :
    Has L (Mahlo.Place.right ((roll i C T M D) ∘ m) (s₁.light ∘ m)) v := by
  rw [rollPull]
  let j := h.pull r
  exact unchanged j (t₀.pull r) (h.fixed r (h.syntaxAt.light.pull r)) v₀
    (h.light r (oldAt j v₀))

theorem denied {v b : Obj Y} (r : Arrow L E m) (a₀ : TermAt L b (T ∘ m))
    (v₀ : Here L ((station i C T M D).to m) v) :
    Has L (Mahlo.Place.right ((roll i C T M D) ∘ m) ((s₁.to m).deny b)) v ↔
      Has L (Mahlo.Place.no ((station i C T M D).to m)
        (Mahlo.Place.right ((roll i C T M D) ∘ m) b)) v := by
  rw [rollPull,rollPull]
  exact refuted (h.pull r) (t₀.pull r) a₀ v₀

end

section
/-! Conjunction commutes with the change of interpretation at the same level. -/
variable (h : Logic E i C T s₁ M D)
include h

theorem togetherAt (c₁ : CanPair E i C)
    (w₀ : TermAt E w (Seat i C T M)) (a₀ : Fixed E M (i+1) α) (b₀ : Fixed E M (i+1) β) :
    Has E (promotes i C T M D (both (i+1) α β)) w ↔
      Has E (promotes i C T M D α) w ∧ Has E (promotes i C T M D β) w := by
  rw [decodeAt,decodeAt,decodeAt]
  let z := currentAt h w₀
  let q := oldAt h w₀
  let c := h.site.meetAt a₀ b₀
  constructor
  · intro g
    exact ⟨through h z q c a₀ g (fun r v₀ _ p => ((paired (a₀.pull r) (b₀.pull r) v₀).mp p).1),
      through h z q c b₀ g (fun r v₀ _ p => ((paired (a₀.pull r) (b₀.pull r) v₀).mp p).2)⟩
  · rintro ⟨l,r⟩
    exact throughTwo h z q a₀ c₁ b₀ c l r
      (fun m v₀ _ x₀ y₀ => (paired (a₀.pull m) (b₀.pull m) v₀).mpr ⟨x₀,y₀⟩)

theorem combination (c₁ : CanPair E i C)
    (w₀ : TermAt E w (Seat i C T M))
    (x₀ : TermAt E a T) (y₀ : TermAt E b T) :
    Has E (promotes i C T M D (Mahlo.Place.right D (s₁.meet a b))) w ↔
      Has E (promotes i C T M D (Mahlo.Place.right D a)) w ∧
      Has E (promotes i C T M D (Mahlo.Place.right D b)) w := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let p := h.fixed r x₀
  let q := h.fixed r y₀
  refine Iff.trans ?_ (togetherAt h c₁ w₀ p q)
  refine replace h (h.fixed r (h.syntaxAt.meet r x₀ y₀)) (h.site.meetAt p q) ?_ w₀
  exact fun g v₀ => (h.meet g (x₀.pull g) (y₀.pull g) v₀).trans
    (paired (p.pull g) (q.pull g) v₀).symm

end

section
open Annotated.Layered.Mahlo.VTree (hi)

section
/-! Universal quantification over a matching width works for each current width code
and for any old width admitting a section. -/
omit [Recipes] [WithTrees] in
theorem own (c₀ : Form E C (i+1)) (u : TermAt E I (Marks i C)) :
    Spans E i C (Slots i C I) (i+1) :=
  let q := slotsAt c₀ u
  ⟨_,Prod.snd,Prod.snd,c₀,q,u,⟨q.var,q.var,q.var.same⟩⟩

variable (h : Logic E i C T s₁ M D)
include h

variable (a₀ : Form E A j) (f₀ : TermAt E f (line A T))
include a₀ f₀

omit [Recipes]
  [WithTrees]
  [WithComputation]
  [Deep i] in
theorem oldRows : Mahlo.Place.Batch E M j (i+1) A (hi D A T f) :=
  ⟨a₀,fun r q => h.fixed r (use (a₀.wk r) (h.syntaxAt.syntaxTy.wk r) (f₀.pull r) q)⟩

variable (t₀ : Equipped E i C T)
include t₀

theorem newRows : Mahlo.Place.Batch E (station i C T M D) j (i+1) A
    (hi (roll i C T M D) A T f) := by
  refine ⟨a₀,?_⟩
  intro Y L m x r q
  exact register h t₀ r (use (a₀.wk r) (h.syntaxAt.syntaxTy.wk r) (f₀.pull r) q)

omit h t₀ a₀ f₀ [Book] [WithTrees] [WithComputation] [Deep i] in
theorem eachPull {b : Obj Y} :
    Mahlo.Place.right (hi (roll i C T M D) A T f ∘ m) b =
    promotes i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m)
      (Mahlo.Place.right (hi D A T f ∘ m) b) := rfl

theorem carriesAll (p : Spans E i C A j) (l : j ≤ i+1) (w₀ : TermAt E w (Seat i C T M)) :
    Has E (promotes i C T M D (gather A (hi D A T f))) w ↔
    Has E (gather A (hi (roll i C T M D) A T f)) w := by
  let t := currentAt h w₀
  let q := oldAt h w₀
  let d := oldRows h a₀ f₀
  let e := newRows h a₀ f₀ t₀
  rw [decodeAt]
  constructor
  · intro u
    refine e.bring w₀ ?_
    intro Y L m b r b₀
    rw [eachPull,decodeAt]
    exact extractOne (h.pull r) (t.pull r) (q.pull r) (d.pull r) l (u.pull r) b₀
  · intro u
    refine togetherAll h t q d l p ?_
    intro Y L m b r b₀
    have k := (e.pull r).apply (w₀.pull r) (u.pull r) b₀
    rw [eachPull,decodeAt] at k
    exact k

end

section
/-! The field of lists retains the old syntax and the original guards. -/
omit [Book] [WithTrees] [WithComputation] [Deep i] in
theorem gridPull :
    roll i C T M D ∘ m = roll i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) := rfl

variable (h : Logic E i C T s₁ M D)
include h

variable (t₀ : Equipped E i C T)
include t₀

theorem entirety (u : TermAt E I (Marks i C)) (f₀ : TermAt E f (Rules i C T I))
    (w₀ : TermAt E w (Seat i C T M)) :
    Has E (promotes i C T M D (Mahlo.Place.right D (s₁.each I f))) w ↔
    Has E (gather (Slots i C I) (hi (roll i C T M D) (Slots i C I) T f)) w := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let l := slotsAt h.syntaxAt.content u
  let g := oldRows h l f₀
  let k := h.fixed r (h.syntaxAt.each r u f₀)
  refine Iff.trans ?_ (carriesAll h l f₀ t₀ (own h.syntaxAt.content u) (Nat.le_refl _) w₀)
  exact replace h k (gatherFixed h g (Nat.le_refl _))
    (fun m v₀ => h.each m (u.pull m) (f₀.pull m) v₀) w₀

theorem logic : Logic E i C T s₁ (station i C T M D) (roll i C T M D) := by
  refine ⟨h.syntaxAt,site h,fun r => register h t₀ r,fun r => truth h t₀ r,
    fun r => denied h t₀ r,?_,?_⟩
  · intro Y L m a b v r x₀ y₀ v₀
    rw [rollPull,rollPull,rollPull]
    exact combination (h.pull r) (t₀.parts.pull r) v₀ x₀ y₀
  · intro Y L m I f v r i₀ f₀ v₀
    rw [rollPull,gridPull]
    exact entirety (h.pull r) (t₀.pull r) i₀ f₀ v₀

end

end

section
/-! At the empty registration, quotation and the original field reading agree in both
directions. In particular one can recover stopping in the old field. -/
def blank (i : Nat) (C T : Obj X) (s₁ : Ops X) :=
  funOf (Tree i C T) T (s₁.light ∘ Prod.fst)
def start (i : Nat) (C T : Obj X) (s₁ : Ops X) (M : Room X) (w : Obj X) :=
  seat i C T M w (blank i C T s₁)

variable (h : Logic E i C T s₁ M D)
include h

theorem blankAt : TermAt E (blank i C T s₁) (Agenda i C T) :=
  funLam (tree h) h.syntaxAt.syntaxTy (h.syntaxAt.light.pull (tree h).drop)

theorem clear (x₀ : TermAt E x (Tree i C T)) (w₀ : Here E M w) :
    Has E (mentions i C T (blank i C T s₁) x D) w := by
  let j := tree h
  let eq := Annotated.Layered.Script.beta j (h.syntaxAt.syntaxTy.wk j.drop)
    (h.syntaxAt.light.pull j.drop) x₀
  exact (guardEq h eq w₀).mpr (h.light (GeneralIIR.Tight.Section.Arrow.refl _) w₀)

theorem startAt (w₀ : Here E M w) :
    Here E (station i C T M D) (start i C T s₁ M w) :=
  seatAt h w₀ (blankAt h)

theorem onBlank (t₀ : Equipped E i C T) (w₀ : Here E M w) (d : Fixed E M (i+1) α) :
    Has E (promotes i C T M D α) (start i C T s₁ M w) ↔ Has E α w := by
  let j := blankAt h
  refine (seatReads h d w₀ j).trans ?_
  obtain ⟨_,u⟩ := t₀.seed
  refine ⟨?_,admissibleName h j w₀ d u⟩
  intro p
  obtain ⟨_,_,i₀,f₀,k⟩ := splitPay h j w₀ d p
  let l := GeneralIIR.Tight.Section.Arrow.refl E
  refine k l w₀ (h.site.stay l w₀) ((group h j i₀ f₀).bring w₀ ?_)
  intro Y L m a r a₀
  exact clear (h.pull r)
    (use ((slotsAt h.syntaxAt.content i₀).wk r) ((tree h).wk r) (f₀.pull r) a₀) (w₀.pull r)

theorem reflects (t₀ : Equipped E i C T) (w₀ : Here E M w) :
    Halt E (station i C T M D) (start i C T s₁ M w) ↔ Halt E M w :=
  onBlank h t₀ w₀ h.site.stopped

end

end Annotated.Layered.StableTest.Width.SameLevel.Roster

end

/-! One real free branch over x, at the same room and guard table. -/
set_option maxRecDepth 3600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open StableTest.Rise (Slot Equal)

def indices (w : Point) (x : w.D) := items w.i w.C w.T x.val
theorem indicesAt (w : Point) (x : w.D) : Form w.base (indices w x) (w.i+1) :=
  itemsAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy x.property

abbrev fresh (w : Point) (x : w.D) : Point :=
  let r := (indicesAt w x).drop
  w.after r (w.here.pull r)

def line (w : Point) (x : w.D) : Step w (fresh w x) :=
  let r := (indicesAt w x).drop
  .along w r (w.here.pull r) (w.site.stay r (w.here.pull r))

def item (w : Point) (x : w.D) : (fresh w x).D :=
  let u := indicesAt w x
  let h := w.view.syntaxAt.pull u.drop
  ⟨_,childAt h.content h.syntaxTy (x.property.pull u.drop) u.var⟩

abbrev guard (w : Point) (x : w.D) :=
  lit w.i (w.C ∘ Prod.fst) (w.T ∘ Prod.fst) (w.deck ∘ Prod.fst)
    (x.val ∘ Prod.fst) (Prod.snd : Obj (w.X × Term))

def active (w : Point) (x : w.D) {v : Point} (a : Step (fresh w x) v) : Prop :=
  ∀ P : (v : Point) → ((fresh w x).D → v.D) → Prop,
    (∀ {Y : Type} {L : Base Y} {m : Y → (fresh w x).X} {t : Obj Y}
      (r : Arrow L (fresh w x).base m) (u : Here L ((fresh w x).room.to m) t),
      Way L ((fresh w x).room.to m) ((fresh w x).term ∘ m) t →
      Has L (guard w x ∘ m) t → P ((fresh w x).after r u) ((fresh w x).past r u)) →
    P v (send a)

theorem activate {Y : Type} {L : Base Y} {m : Y → (fresh w x).X} {t : Obj Y}
    (r : Arrow L (fresh w x).base m) (u : Here L ((fresh w x).room.to m) t)
    (e : Way L ((fresh w x).room.to m) ((fresh w x).term ∘ m) t)
    (g : Has L (guard w x ∘ m) t) :
    active w x (.along (fresh w x) r u e) :=
  fun _ p => p r u e g

theorem hits (a : Step (fresh w x) v) (g : active w x a) :
    inside v (send a (item w x)) (send a (send (line w x) x)) := by
  refine g (fun v f => inside v (f (item w x)) (f (send (line w x) x))) ?_
  intro Y L m t r u _ h
  let k := indicesAt w x
  let l := k.drop.comp r
  exact registered (w.view.pull l) (x.property.pull l) u (k.var.pull r) h

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain
