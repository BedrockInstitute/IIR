module

public import IIR.LeastHeight.Enlargement

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3800
set_option maxHeartbeats 680000
namespace Annotated.Layered.Ground.Width.SameLevel.Roster
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

section
/-! An entry persists in every strengthening of the list world. -/
omit [WithTrees] [WithComputation] [Low i] in
theorem decodeAt :
    Has E (promotes i C T M D α) v ↔
      Paid E i C T D M (current i C T M v) (oldPoint i C T M v) α :=
  Iff.of_eq (congrArg (Able E) promoteEq)

omit [WithTrees] [WithComputation] [Low i] in
theorem decodePull {b : Obj Y} :
    Has L ((promotes i C T M D α) ∘ m) b ↔
      Paid L i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m)
        (current i (C ∘ m) (T ∘ m) (M.to m) b)
        (oldPoint i (C ∘ m) (T ∘ m) (M.to m) b) (α ∘ m) :=
  decodeAt (i:=i) (C:=C ∘ m) (T:=T ∘ m) (D:=D ∘ m) (M:=M.to m) (α:=α ∘ m)

variable (h : Logic E i C T s₁ M D)
include h

theorem growing (d : Fixed E M i α) (p : TermAt E w (Seat i C T M))
    (q : TermAt E v (Seat i C T M)) (e : Way E (station i C T M D) w v)
    (k : Has E (promotes i C T M D α) w) :
    Has E (promotes i C T M D α) v := by
  obtain ⟨a₀,b₀⟩ := (progresses h p q).mp e
  exact decodeAt.mpr (advance h (currentAt h p) (currentAt h q) b₀
    (oldAt h p) (oldAt h q) a₀ d (decodeAt.mp k))

theorem movement (d : Fixed E M i α) :
    Travels E (station i C T M D) (promotes i C T M D α) := by
  intro Y L m w v r p q e k
  let j := h.pull r
  obtain ⟨a₀,b₀⟩ := (progresses j p q).mp e
  exact decodePull.mpr (advance j (currentAt j p) (currentAt j q) b₀
    (oldAt j p) (oldAt j q) a₀ (d.pull r) (decodePull.mp k))

end

section
/-! The site is formed at the same level. Its projection to the old site preserves
just extension and stopping. -/
variable (h : Logic E i C T s₁ M D)
include h

theorem site : Site E i (station i C T M D) := by
  refine ⟨chart h,?_,?_,?_⟩
  · intro Y L m p r p₀
    let k := h.pull r
    refine (progresses k p₀ p₀).mpr ⟨h.site.stay r (oldAt k p₀),?_⟩
    exact fun _ _ _ _ q => q
  · intro Y L m p q v r p₀ q₀ v₀ l u
    let k := h.pull r
    obtain ⟨a₀,b₀⟩ := (progresses k p₀ q₀).mp l
    obtain ⟨d₀,e₀⟩ := (progresses k q₀ v₀).mp u
    let c₀ := oldAt k p₀
    let t₀ := oldAt k q₀
    let j₀ := oldAt k v₀
    refine (progresses k p₀ v₀).mpr ⟨h.site.chain r c₀ t₀ j₀ a₀ d₀,?_⟩
    exact fun f z₀ s p₀' x₀ =>
      b₀ f z₀ (k.site.chain f (t₀.pull f) (j₀.pull f) z₀ (d₀.pull f) s)
        p₀' (e₀ f z₀ s p₀' x₀)
  · exact fun r => movement h h.site.stopped r

end

section
/-! Old truths persist at any register. The only extra data for the world are covers
of trees and of Bool. -/
structure Equipped (E : Base X) (i : Nat) [Low i] (C T : Obj X) : Prop where
  seed : Able E (Tree i C T)
  parts : CanPair E i C

omit [WithTrees] [WithComputation] in
theorem Equipped.pull (t : Equipped E i C T) (r : Arrow L E m) :
    Equipped L i (C ∘ m) (T ∘ m) := ⟨t.seed.pull r,t.parts.pull r⟩

variable (h : Logic E i C T s₁ M D)
include h

variable (t₀ : Equipped E i C T)
include t₀

theorem unchanged (d : Fixed E M i α) (p : TermAt E w (Seat i C T M))
    (k : Has E α (oldPoint i C T M w)) :
    Has E (promotes i C T M D α) w := by
  obtain ⟨x,x₀⟩ := t₀.seed
  exact decodeAt.mpr (admissibleName h (currentAt h p) (oldAt h p) d x₀ k)

theorem view : View E i i M (station i C T M D) (route i C T M) := by
  refine ⟨h.site,site h,fun r p => oldAt (h.pull r) p,
    fun r p q e => ((progresses (h.pull r) p q).mp e).1,?_⟩
  intro Y L m u r p k
  let j := h.pull r
  obtain ⟨_,x₀⟩ := t₀.seed.pull r
  exact decodePull.mpr (admissibleName j (currentAt j p) (oldAt j p) j.site.stopped x₀ k)

end

section
variable (h : Logic E i C T s₁ M D)
include h

section
/-! Read the new register using the projection equations of the original syntax. -/
variable (d : Fixed E M i α)
include d

theorem paidEq (e : EqAt E w v M.pt) (g₀ : EqAt E γ δ (Agenda i C T)) :
    Paid E i C T D M γ w α ↔ Paid E i C T D M δ v α := by
  let p := h.site.points
  let q := task h
  let l := sameFill p (recordAt (h.pull p.drop) (g₀.first.pull p.drop) p.var (d.pull p.drop))
    e.first e.second e
  let u := sameFill q (recordAt (h.pull q.drop) q.var (e.second.pull q.drop) (d.pull q.drop))
    g₀.first g₀.second g₀
  exact ⟨fun t => (t.byEq l).byEq u,fun t => (t.byEq u.rev).byEq l.rev⟩

theorem seatReads (w₀ : Here E M w) (γ₀ : TermAt E γ (Agenda i C T)) :
    Has E (promotes i C T M D α) (seat i C T M w γ) ↔ Paid E i C T D M γ w α :=
  decodeAt.trans (paidEq h d (oldPointEq h w₀ γ₀) (currentEq h w₀ γ₀))

end

section
/-! Reassemble an arbitrary successor site and its stronger register into an actual
edge. -/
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
/-! Negation at arbitrary successors amounts to renewing the obligation at each actual
strengthened register. -/
theorem denyAt (a₀ : TermAt E w (Seat i C T M)) (d : Fixed E M i α) :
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
/-! Commute negation only for an actual code. -/
theorem replace (a₀ : Fixed E M i α) (b₀ : Fixed E M i β)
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
/-! Every genuine code of T is stable in the list world, and its interpretation still
uses the original T. -/
omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem promotePull :
    promotes i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) (α ∘ m) =
      (promotes i C T M D α) ∘ m := rfl

omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem rollAt :
    Mahlo.Place.right (roll i C T M D) a =
      promotes i C T M D (Mahlo.Place.right D a) := rfl

variable (h : Logic E i C T s₁ M D)
include h

variable (t₀ : Equipped E i C T)
include t₀

theorem stableAt (a₀ : TermAt E a T) :
    Fixed E (station i C T M D) i (promotes i C T M D (Mahlo.Place.right D a)) := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let d : Fixed E M i (Mahlo.Place.right D a) := h.fixed r a₀
  refine ⟨fit h d,movement h d,?_⟩
  intro Y L m v g v₀ k
  rw [← promotePull]
  refine gain (h.pull g) (t₀.pull g) (a₀.pull g) v₀ ?_
  let b := h.syntaxAt.deny r a₀
  let n : Fixed E M i (Mahlo.Place.right D (s₁.deny a)) := h.fixed r b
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
/-! Read the same obligation and its individual computation rules under all open
substitutions. -/
omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem rollPull {b : Obj Y} :
    Mahlo.Place.right ((roll i C T M D) ∘ m) b =
      promotes i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) (Mahlo.Place.right (D ∘ m) b) := rfl

variable (h : Logic E i C T s₁ M D)
include h

variable (t₀ : Equipped E i C T)
include t₀

theorem register {b : Obj Y} (r : Arrow L E m) (a₀ : TermAt L b (T ∘ m)) :
    Fixed L ((station i C T M D).to m) i (Mahlo.Place.right ((roll i C T M D) ∘ m) b) := by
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
/-! Commutation with conjunction at the same level. -/
variable (h : Logic E i C T s₁ M D)
include h

theorem togetherAt (c₁ : CanPair E i C)
    (w₀ : TermAt E w (Seat i C T M)) (a₀ : Fixed E M i α) (b₀ : Fixed E M i β) :
    Has E (promotes i C T M D (both i α β)) w ↔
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

end Annotated.Layered.Ground.Width.SameLevel.Roster
