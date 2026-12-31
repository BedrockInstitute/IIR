module

public import IIR.Successor.Collection

@[expose] public section

set_option autoImplicit false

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
/-! Require the additional test only for the entries of the list under consideration. -/
variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
include p₀

theorem appendBundle (w₀ : Here E M w) (i₀ : TermAt E I (Marks i C))
    (f₀ : TermAt E f (Rules i C (Tree i C T) I))
    (q : Has E (due i C T D γ I f) w)
    (l : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
      TermAt L a ((Slots i C I) ∘ m) →
      Has L (Mahlo.Place.right (D ∘ m) (plug P m
        (call ((Slots i C I) ∘ m) ((Tree i C T) ∘ m) (f ∘ m) a))) (w ∘ m)) :
    Has E (due i C T D (afterRule i C T s₁ γ P) I f) w := by
  refine (group h (appended h γ₀ p₀) i₀ f₀).bring w₀ ?_
  intro Y L m a r a₀
  let k := use ((slotsAt h.syntaxAt.content i₀).wk r) ((tree h).wk r) (f₀.pull r) a₀
  exact (appendedReads (h.pull r) (γ₀.pull r) (p₀.pull (r.pair (tree h))) k (w₀.pull r)).mpr
    ⟨((group h γ₀ i₀ f₀).pull r).apply (w₀.pull r) (q.pull r) a₀,l r a₀⟩

end

section
/-! Interpret relative denial in the field of lists. The converse uses only a single
given code and its registration. -/
def Denies (E : Base X) (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X)
    (γ w : Obj X) (α : Mahlo.Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v η : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L η (line ((Tree i C T) ∘ m) (T ∘ m)) →
    Stronger L i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) (γ ∘ m) v η →
    Paid L i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m) η v (α ∘ m) →
    Paid L i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m) η v (M.stop ∘ m)

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

variable (w₀ : Here E M w) (c₁ : CanPair E i C)
include w₀ c₁

theorem oppose (d : Fixed E M (i+1) α)
    (p : Paid E i C T D M γ w (Mahlo.Place.no M α)) :
    Denies E i C T D M γ w α := by
  intro Y L m v η r v₀ e η₀ j l
  let k := (h.pull r).site
  let f' := d.flip h.site
  let b := advance (h.pull r) (γ₀.pull r) η₀ j (w₀.pull r) v₀ e (f'.pull r) (p.pull r)
  refine throughTwo (h.pull r) η₀ v₀ (f'.pull r) (c₁.pull r) (d.pull r) k.stopped b l ?_
  exact fun s t _ n q => (k.pull s).against (d.typed.pull (r.comp s)) t n q

theorem singleYes (x₀ : TermAt E x (Tree i C T)) (a₀ : TermAt E a T) :
    Paid E i C T D M (afterRule i C T s₁ γ (a ∘ Prod.fst)) w (Mahlo.Place.right D a) := by
  let b₀ := a₀.pull (tree h).drop
  let r₀ := GeneralIIR.Tight.Section.Arrow.refl E
  refine one h (appended h γ₀ b₀) w₀ (h.fixed r₀ a₀) c₁ x₀ ?_
  intro Y L m v r v₀ _ p
  exact ((appendedReads (h.pull r) (γ₀.pull r) (b₀.pull (r.pair (tree h)))
    (x₀.pull r) v₀).mp p).2

end

section
/-! Expressibility of a in the same syntax is used only to choose the challenge γ ∧ a. -/
variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (w₀ : Here E M w) (c₁ : CanPair E i C)
include w₀ c₁

theorem opposite (x₀ : TermAt E x (Tree i C T)) (a₀ : TermAt E a T) :
    Paid E i C T D M γ w (Mahlo.Place.no M (Mahlo.Place.right D a)) ↔
      Denies E i C T D M γ w (Mahlo.Place.right D a) := by
  let r₀ := GeneralIIR.Tight.Section.Arrow.refl E
  let d := h.fixed r₀ a₀
  refine ⟨oppose h γ₀ w₀ c₁ d,?_⟩
  intro p
  let b₀ := a₀.pull (tree h).drop
  let t := appended h γ₀ b₀
  let k := p r₀ w₀ (h.site.stay r₀ w₀) t (appendedStep h γ₀ b₀)
    (singleYes h γ₀ w₀ c₁ x₀ a₀)
  obtain ⟨_,_,i₀,f₀,j⟩ := splitPay h t w₀ h.site.stopped k
  let l := settled h γ₀ i₀ f₀
  refine pay h γ₀ w₀ (d.flip h.site) i₀ f₀ ?_
  intro Y L m v r v₀ e u
  refine (h.site.pull r).dismiss (d.typed.pull r) v₀ ?_
  intro Z K n z r' z₀ e' q
  let s := r.comp r'
  let y := (l.pull r).move r' (v₀.pull r') z₀ e' (u.pull r')
  exact j s z₀ (h.site.chain s (w₀.pull s) (v₀.pull r') z₀ (e.pull r') e')
    (appendBundle (h.pull s) (γ₀.pull s) (b₀.pull (s.pair (tree h))) z₀ (i₀.pull s)
      (f₀.pull s) y (fun t _ => q.pull t))

end

section
/-! Form pointwise implication for a strengthened registration at the original level,
without quantifying over all types. -/
def checks (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (γ δ : Obj X) : Grid X :=
  fun p y => arrowTo (i+1) M (mentions i C T δ (fun _ => y) D)
    (mentions i C T γ (fun _ => y) D) p

def links (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X) (γ δ : Obj X) :=
  gather (Tree i C T) (checks i C T M D γ δ)

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem readAt (x₀ : TermAt E x (Tree i C T)) :
    Fixed E M (i+1) (mentions i C T γ x D) :=
  h.fixed (GeneralIIR.Tight.Section.Arrow.refl _) (inspect h γ₀ x₀)

variable (δ₀ : TermAt E δ (line (Tree i C T) T))
include δ₀

theorem linkBatch : Mahlo.Place.Batch E M (i+1) (i+1) (Tree i C T) (checks i C T M D γ δ) :=
  ⟨tree h,fun r a₀ => (h.pull r).site.arrow
    (readAt (h.pull r) (δ₀.pull r) a₀) (readAt (h.pull r) (γ₀.pull r) a₀)⟩

theorem linked : Fixed E M (i+1) (links i C T M D γ δ) :=
  ((linkBatch h γ₀ δ₀).valid h.site).levelAt (Nat.max_self _)

theorem readLink (w₀ : Here E M w) :
    Has E (links i C T M D γ δ) w ↔ Stronger E i C T M D γ w δ := by
  let j := linkBatch h γ₀ δ₀
  let d := linked h γ₀ δ₀
  constructor
  · intro p Y L m v a r v₀ e a₀ q
    let b := d.move r (w₀.pull r) v₀ e (p.pull r)
    exact (h.site.pull r).arrive (readAt (h.pull r) (δ₀.pull r) a₀)
      (readAt (h.pull r) (γ₀.pull r) a₀) v₀ ((j.pull r).apply v₀ b a₀) q
  · intro p
    refine j.bring w₀ ?_
    intro Y L m a r a₀
    refine (h.site.pull r).produce (readAt (h.pull r) (δ₀.pull r) a₀)
      (readAt (h.pull r) (γ₀.pull r) a₀) (w₀.pull r) ?_
    exact fun g v₀ e q => p (r.comp g) v₀ e (a₀.pull g) q

end

section
/-! A position consists of an old point and a registration of candidates. Use
judgemental β for the coordinates, since definitional reduction alone does not
suffice. -/
def Agenda (i : Nat) (C T : Obj X) := line (Tree i C T) T
def Seat (i : Nat) (C T : Obj X) (M : Room X) :=
  Duo (i+1) (i+1) M.pt (Agenda i C T)
def seat (i : Nat) (C T : Obj X) (M : Room X) (w γ : Obj X) :=
  Width.put (i+1) (i+1) M.pt (Agenda i C T) w γ
def oldPoint (i : Nat) (C T : Obj X) (M : Room X) (v : Obj X) :=
  fill (fst (i+1) (i+1) M.pt (Agenda i C T)) v
def current (i : Nat) (C T : Obj X) (M : Room X) (v : Obj X) :=
  fill (snd (i+1) (i+1) M.pt (Agenda i C T)) v

variable (h : Logic E i C T s₁ M D)
include h

theorem seats : Form E (Seat i C T M) (i+1) :=
  (duo h.site.points (task h)).level (Nat.max_self _)

theorem oldAt (r₀ : TermAt E v (Seat i C T M)) :
    Here E M (oldPoint i C T M v) := Annotated.Layered.Script.project h.site.points (task h) r₀

theorem currentAt (r₀ : TermAt E v (Seat i C T M)) :
    TermAt E (current i C T M v) (Agenda i C T) :=
  let t := h.site.points
  (proj₂ t (constant t (task h)) r₀).conv (constBeta t (oldAt h r₀) (task h))

variable (w₀ : Here E M w) (γ₀ : TermAt E γ (Agenda i C T))
include w₀ γ₀

theorem seatAt : TermAt E (seat i C T M w γ) (Seat i C T M) :=
  putAt h.site.points (task h) w₀ γ₀

theorem oldPointEq : EqAt E (oldPoint i C T M (seat i C T M w γ)) w M.pt :=
  let t := h.site.points
  firstBeta t (constant t (task h)) w₀ (γ₀.conv (constBeta t w₀ (task h)).rev)

theorem currentEq :
    EqAt E (current i C T M (seat i C T M w γ)) γ (Agenda i C T) :=
  let t := h.site.points
  let q := constBeta t w₀ (task h)
  (secondBeta t (constant t (task h)) w₀ (γ₀.conv q.rev)).conv q

end

section
/-! The types of positions, advances and stopping all lie at the same level. -/
def route (i : Nat) (C T : Obj X) (M : Room X) : Mahlo.Place.Row X :=
  fun q p => oldPoint i C T M (fun _ => p) q
def promotes (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X) (α : Mahlo.Place.Row X) :
    Mahlo.Place.Row X :=
  fun q p => Record i C T D M (current i C T M (fun _ => p))
    (oldPoint i C T M (fun _ => p)) α q
def roll (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  fun q x => promotes i C T M D (Mahlo.Place.right D (fun _ => x)) q
def directions (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  fun p u v =>
    let w := oldPoint i C T M (fun _ => u)
    let w' := oldPoint i C T M (fun _ => v)
    let γ := current i C T M (fun _ => u)
    let δ := current i C T M (fun _ => v)
    (times (i+1) (i+1) (cell M.rel w w' p) (atW (links i C T M D γ δ) w' p)).ty

def station (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X) : Room X :=
  ⟨Seat i C T M,directions i C T M D,promotes i C T M D M.stop⟩

variable (h : Logic E i C T s₁ M D)
include h

omit h [WithTrees] [WithComputation] [Deep i] [Book] in
theorem promoteEq :
    atW (promotes i C T M D α) v =
      Record i C T D M (current i C T M v) (oldPoint i C T M v) α := rfl

theorem fit (d : Fixed E M (i+1) α) :
    Mahlo.Place.Fits E (station i C T M D) (i+1) (promotes i C T M D α) := by
  intro Y L m v r v₀
  let j := h.pull r
  change Form L (atW (promotes i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) (α ∘ m)) v) (i+1)
  rw [promoteEq]
  exact recordAt j (currentAt j v₀) (oldAt j v₀) (d.pull r)

theorem chart : Chart E (i+1) (station i C T M D) := by
  refine ⟨seats h,?_,fun r => fit h h.site.stopped r⟩
  intro Y L m a b r p q
  let k := h.pull r
  let l := linked k (currentAt k p) (currentAt k q)
  exact (timesForm (h.site.passage r (oldAt k p) (oldAt k q))
    (l.typed.use (oldAt k q))).level (Nat.max_self _)

theorem progresses (p : TermAt E w (Seat i C T M)) (q : TermAt E v (Seat i C T M)) :
    Way E (station i C T M D) w v ↔
      Way E M (oldPoint i C T M w) (oldPoint i C T M v) ∧
      Stronger E i C T M D (current i C T M w) (oldPoint i C T M v) (current i C T M v) := by
  let a₀ := h.site.passage (GeneralIIR.Tight.Section.Arrow.refl _) (oldAt h p) (oldAt h q)
  let b₀ := (linked h (currentAt h p) (currentAt h q)).typed.use (oldAt h q)
  rw [← readLink h (currentAt h p) (currentAt h q) (oldAt h q)]
  exact ⟨Able.split a₀ b₀,fun r => Able.paired a₀ b₀ r.1 r.2⟩

end

section
/-! A given registration remains valid in the field of lists after any strengthening. -/
omit [WithTrees] [WithComputation] [Deep i] in
theorem decodeAt :
    Has E (promotes i C T M D α) v ↔
      Paid E i C T D M (current i C T M v) (oldPoint i C T M v) α :=
  Iff.of_eq (congrArg (Able E) promoteEq)

omit [WithTrees] [WithComputation] [Deep i] in
theorem decodePull {b : Obj Y} :
    Has L ((promotes i C T M D α) ∘ m) b ↔
      Paid L i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m)
        (current i (C ∘ m) (T ∘ m) (M.to m) b)
        (oldPoint i (C ∘ m) (T ∘ m) (M.to m) b) (α ∘ m) :=
  decodeAt (i:=i) (C:=C ∘ m) (T:=T ∘ m) (D:=D ∘ m) (M:=M.to m) (α:=α ∘ m)

variable (h : Logic E i C T s₁ M D)
include h

theorem growing (d : Fixed E M (i+1) α) (p : TermAt E w (Seat i C T M))
    (q : TermAt E v (Seat i C T M)) (e : Way E (station i C T M D) w v)
    (k : Has E (promotes i C T M D α) w) :
    Has E (promotes i C T M D α) v := by
  obtain ⟨a₀,b₀⟩ := (progresses h p q).mp e
  exact decodeAt.mpr (advance h (currentAt h p) (currentAt h q) b₀
    (oldAt h p) (oldAt h q) a₀ d (decodeAt.mp k))

theorem movement (d : Fixed E M (i+1) α) :
    Travels E (station i C T M D) (promotes i C T M D α) := by
  intro Y L m w v r p q e k
  let j := h.pull r
  obtain ⟨a₀,b₀⟩ := (progresses j p q).mp e
  exact decodePull.mpr (advance j (currentAt j p) (currentAt j q) b₀
    (oldAt j p) (oldAt j q) a₀ (d.pull r) (decodePull.mp k))

end

section
/-! Form a Site at the same level. Its projection to the old positions needs only
preservation of advance and lifting of stopping. -/
variable (h : Logic E i C T s₁ M D)
include h

theorem site : Site E (i+1) (station i C T M D) := by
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
/-! Old truth persists at every registration. The two covers required for the field
are those for trees and Bool. -/
structure Equipped (E : Base X) (i : Nat) [Deep i] (C T : Obj X) : Prop where
  seed : Able E (Tree i C T)
  parts : CanPair E i C

omit [WithTrees] [WithComputation] in
theorem Equipped.pull (t : Equipped E i C T) (r : Arrow L E m) :
    Equipped L i (C ∘ m) (T ∘ m) := ⟨t.seed.pull r,t.parts.pull r⟩

variable (h : Logic E i C T s₁ M D)
include h

variable (t₀ : Equipped E i C T)
include t₀

theorem unchanged (d : Fixed E M (i+1) α) (p : TermAt E w (Seat i C T M))
    (k : Has E α (oldPoint i C T M w)) :
    Has E (promotes i C T M D α) w := by
  obtain ⟨x,x₀⟩ := t₀.seed
  exact decodeAt.mpr (admissibleName h (currentAt h p) (oldAt h p) d x₀ k)

theorem view : View E (i+1) (i+1) M (station i C T M D) (route i C T M) := by
  refine ⟨h.site,site h,fun r p => oldAt (h.pull r) p,
    fun r p q e => ((progresses (h.pull r) p q).mp e).1,?_⟩
  intro Y L m u r p k
  let j := h.pull r
  obtain ⟨_,x₀⟩ := t₀.seed.pull r
  exact decodePull.mpr (admissibleName j (currentAt j p) (oldAt j p) j.site.stopped x₀ k)

end

section
/-! Recover a new registration using the computation equations for projections in the
object calculus. -/
variable (h : Logic E i C T s₁ M D)
include h
variable (d : Fixed E M (i+1) α)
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

end Annotated.Layered.StableTest.Width.SameLevel.Roster
