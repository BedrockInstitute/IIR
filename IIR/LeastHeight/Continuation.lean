module

public import IIR.LeastHeight.OpenTerms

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
/-! A list extracted from a proof of stopping requires responses only for its own
candidates. -/
def probes (i : Nat) (C T : Obj X) (D : Grid X) (P : Family X)
    (I f : Obj X) : Grid X :=
  fun q x => D q (solveOn (Slots i C I) (Tree i C T) f P (q,x))
def checksOn (i : Nat) (C T : Obj X) (D : Grid X) (P : Family X)
    (I f : Obj X) :=
  gather (Slots i C I) (probes i C T D P I f)

variable (h : Logic E i C T s₁ M D)
include h

variable (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (i₀ : TermAt E I (Marks i C)) (f₀ : TermAt E f (Rules i C (Tree i C T) I))
include p₀ i₀ f₀

theorem tested : Mahlo.Place.Batch E M i i (Slots i C I)
    (probes i C T D P I f) := by
  let b₀ := slotsAt h.syntaxAt.content i₀
  refine ⟨b₀,?_⟩
  intro Y L m z r c₀
  let x₀ := use (b₀.wk r) ((tree h).wk r) (f₀.pull r) c₀
  exact h.fixed r (p₀.pull (insertOver r (tree h) x₀))

theorem checkAll : Fixed E M i (checksOn i C T D P I f) :=
  ((tested h p₀ i₀ f₀).valid h.site).levelAt (Nat.max_self _)

theorem onRow (w₀ : Here E M w)
    (γ₀ : TermAt E γ (Agenda i C T)) (k : Has E (due i C T D γ I f) w)
    (q : Has E (checksOn i C T D P I f) w) :
    Has E (due i C T D (afterRule i C T s₁ γ P) I f) w := by
  refine appendBundle h γ₀ p₀ w₀ i₀ f₀ k ?_
  exact fun r x₀ => ((tested h p₀ i₀ f₀).pull r).apply (w₀.pull r) (q.pull r) x₀

end

section
/-! The original register provides evidence that the requested tests cannot all hold
together. -/
variable (h : Logic E i C T s₁ M D)
include h
variable (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (γ₀ : TermAt E γ (Agenda i C T)) (w₀ : Here E M w)
include p₀ γ₀ w₀

theorem takeRecord (k : Paid E i C T D M (afterRule i C T s₁ γ P) w M.stop) :
    ∃ I f, TermAt E I (Marks i C) ∧ TermAt E f (Rules i C (Tree i C T) I) ∧
      Paid E i C T D M γ w (Mahlo.Place.no M (checksOn i C T D P I f)) := by
  obtain ⟨I,f,i₀,f₀,j⟩ := splitPay h (appended h γ₀ p₀) w₀ h.site.stopped k
  let b₀ := checkAll h p₀ i₀ f₀
  let l := settled h γ₀ i₀ f₀
  refine ⟨I,f,i₀,f₀,pay h γ₀ w₀ (b₀.flip h.site) i₀ f₀ ?_⟩
  intro Y L m v r v₀ e u
  refine (h.site.pull r).dismiss (b₀.typed.pull r) v₀ ?_
  intro Z K n z s z₀ m₀ q
  let p := r.comp s
  let y := (l.pull r).move s (v₀.pull s) z₀ m₀ (u.pull s)
  exact j p z₀ (h.site.chain p (w₀.pull p) (v₀.pull s) z₀ (e.pull s) m₀)
    (onRow (h.pull p) (p₀.pull (p.pair (tree h))) (i₀.pull p) (f₀.pull p) z₀ (γ₀.pull p) y q)

end

section
/-! If all the listed tests hold at any successor, the original incompatibility proof
gives stopping there. -/
def AllMen (E : Base X) (A : Obj X) (D : Grid X) (P : Family X) (w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) →
    Has L (Mahlo.Place.right (D ∘ m) (plug P m a)) (w ∘ m)

variable (h : Logic E i C T s₁ M D)
include h

variable (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (i₀ : TermAt E I (Marks i C))
  (f₀ : TermAt E f (Rules i C (Tree i C T) I))
include p₀ i₀ f₀

theorem showAll (v₀ : TermAt E v (Seat i C T M))
    (g : AllMen E (Slots i C I) (roll i C T M D)
      (solveOn (Slots i C I) (Tree i C T) f P) v) :
    Paid E i C T D M (current i C T M v) (oldPoint i C T M v)
      (checksOn i C T D P I f) := by
  refine togetherAll h (currentAt h v₀) (oldAt h v₀)
    (tested h p₀ i₀ f₀) (Nat.le_refl _) (own h.syntaxAt.content i₀) ?_
  intro Y L m a r a₀
  have y := g r a₀
  rw [rollPull,decodeAt] at y
  exact y

theorem applyAll (t₀ : Equipped E i C T)
    (w₀ : TermAt E w (Seat i C T M))
    (k : Paid E i C T D M (current i C T M w) (oldPoint i C T M w)
      (Mahlo.Place.no M (checksOn i C T D P I f)))
    (v₀ : TermAt E v (Seat i C T M)) (e : Way E (station i C T M D) w v)
    (g : AllMen E (Slots i C I) (roll i C T M D)
      (solveOn (Slots i C I) (Tree i C T) f P) v) :
    Halt E (station i C T M D) v := by
  let q := checkAll h p₀ i₀ f₀
  let z := GeneralIIR.Tight.Section.Arrow.refl E
  obtain ⟨m,n⟩ := (progresses h w₀ v₀).mp e
  refine (decodeAt (α:=M.stop) (i:=i) (C:=C) (T:=T) (D:=D) (M:=M)).mpr ?_
  exact oppose h (currentAt h w₀) (oldAt h w₀) t₀.parts q k z (oldAt h v₀)
    m (currentAt h v₀) n (showAll h p₀ i₀ f₀ v₀ g)

end

section
/-! A challenge adds just the current input guard and the denial of a response to this
candidate. -/
def opposed (s₁ : Ops X) (a : Obj X) (P : Family X) : Family X :=
  (s₁.to Prod.fst).meet (a ∘ Prod.fst) ((s₁.to Prod.fst).deny P)

def issueTo (i : Nat) (C T : Obj X) (s₁ : Ops X) (γ a : Obj X) (P : Family X) :=
  afterRule i C T s₁ γ (opposed s₁ a P)

variable (h : Logic E i C T s₁ M D)
include h

variable (a₀ : TermAt E a T) (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
include a₀ p₀

theorem opposedAt : TermAt (tree h).bind (opposed s₁ a P) (T ∘ Prod.fst) :=
  let r := (tree h).drop
  h.syntaxAt.meet r (a₀.pull r) (h.syntaxAt.deny r p₀)

variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem approved : TermAt E (issueTo i C T s₁ γ a P) (Agenda i C T) :=
  appended h γ₀ (opposedAt h a₀ p₀)

theorem refusal (t₀ : Equipped E i C T) (w₀ : Here E M w)
    (x₀ : TermAt E x (Tree i C T)) :
    Paid E i C T D M (issueTo i C T s₁ γ a P) w
      (Mahlo.Place.right D (fill (opposed s₁ a P) x)) := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let q := opposedAt h a₀ p₀
  refine one h (appended h γ₀ q) w₀ (h.fixed r (q.pull (x₀.insert (tree h)))) t₀.parts x₀ ?_
  intro Y L m v f v₀ _ e
  exact ((appendedReads (h.pull f) (γ₀.pull f) (q.pull (f.pair (tree h)))
    (x₀.pull f) v₀).mp e).2

end

section
variable (h : Logic E i C T s₁ M D)
include h

section
/-! At any proper successor, a reply by a candidate leads to stopping by the denial
just added. -/
variable (t₀ : Equipped E i C T)
  (a₀ : TermAt E a T) (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (γ₀ : TermAt E γ (Agenda i C T))
  (w₀ : Here E M w)
include t₀ a₀ p₀ γ₀ w₀

theorem signed (x₀ : TermAt E x (Tree i C T)) :
    Has E (Mahlo.Place.right (roll i C T M D) a)
      (seat i C T M w (issueTo i C T s₁ γ a P)) ∧
    Has E (Mahlo.Place.no (station i C T M D)
      (Mahlo.Place.right (roll i C T M D) (fill P x)))
      (seat i C T M w (issueTo i C T s₁ γ a P)) := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let q := logic h t₀
  let l := approved h a₀ p₀ γ₀
  let j := seatAt h w₀ l
  let u : TermAt E (fill P x) T := p₀.pull (x₀.insert (tree h))
  let k := h.syntaxAt.deny r u
  let d := h.fixed r (h.syntaxAt.meet r a₀ k)
  have b := (seatReads h d w₀ l).mpr (refusal h a₀ p₀ γ₀ t₀ w₀ x₀)
  obtain ⟨c₀,n⟩ := (combination h t₀.parts j a₀ k).mp b
  rw [rollAt,rollAt]
  exact ⟨c₀,(refuted h t₀ u j).mp n⟩

theorem bars :
    Bars E (station i C T M D) (seat i C T M w (issueTo i C T s₁ γ a P))
      (Tree i C T) (roll i C T M D) P := by
  intro Y L m v b r v₀ e b₀ k
  let q := h.pull r
  let j := t₀.pull r
  let l := p₀.pull (r.pair (tree h))
  let g := signed q j (a₀.pull r) l (γ₀.pull r) (w₀.pull r) b₀
  let t := seatAt q (w₀.pull r) (approved q (a₀.pull r) l (γ₀.pull r))
  let d := (logic q j).fixed (GeneralIIR.Tight.Section.Arrow.refl _) (l.pull (b₀.insert (tree q)))
  rw [gridPull] at k
  exact (site q).refute d.typed t g.2 v₀ e k

end

section
/-! If all candidates are denied at a successor, the input guard supplies every
original test needed for this list. -/
variable (a₀ : TermAt E a T) (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (i₀ : TermAt E I (Marks i C)) (f₀ : TermAt E f (Rules i C (Tree i C T) I))
include a₀ p₀ i₀ f₀

theorem blocked (v₀ : Here E M v) (l : Has E (Mahlo.Place.right D a) v)
    (b : Bars E M v (Slots i C I) D (solveOn (Slots i C I) (Tree i C T) f P)) :
    AllMen E (Slots i C I) D (solveOn (Slots i C I) (Tree i C T) f (opposed s₁ a P)) v := by
  intro Y L m x r x₀
  let c₀ := use ((slotsAt h.syntaxAt.content i₀).wk r) ((tree h).wk r) (f₀.pull r) x₀
  let q := p₀.pull (insertOver r (tree h) c₀)
  let k := h.syntaxAt.deny r q
  refine (h.meet r (a₀.pull r) k (v₀.pull r)).mpr ⟨l.pull r,(h.deny r q (v₀.pull r)).mpr ?_⟩
  refine (h.site.pull r).dismiss (h.fixed r q).typed (v₀.pull r) ?_
  exact fun g u₀ e p => b (r.comp g) u₀ e (x₀.pull g) p

end

end

section
/-! Record substitution for the compiled list register explicitly to avoid unfolding
its definition prematurely. -/
omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem stationPull :
    (station i C T M D).to m = station i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) := rfl

omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem recordPull :
    (Record i C T D M γ w α) ∘ m =
    Record i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m) (γ ∘ m) (w ∘ m) (α ∘ m) := rfl

omit [WithTrees] [WithComputation] [Low i] in
theorem Paid.pull' (p : Paid E i C T D M γ w α) (r : Arrow L E m) :
    Paid L i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m) (γ ∘ m) (w ∘ m) (α ∘ m) :=
  by rw [Paid,← recordPull]; exact p.pull r

end

section
variable (h : Logic E i C T s₁ M D)
include h

section
/-! This list works for the requested bounded relation at every successor site. -/
variable (t₀ : Equipped E i C T)
  (a₀ : TermAt E a T) (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (i₀ : TermAt E I (Marks i C)) (f₀ : TermAt E f (Rules i C (Tree i C T) I))
include t₀ a₀ p₀ i₀ f₀

theorem winning (w₀ : TermAt E w (Seat i C T M))
    (k : Paid E i C T D M (current i C T M w) (oldPoint i C T M w)
      (Mahlo.Place.no M (checksOn i C T D (opposed s₁ a P) I f))) :
    Wins E i C T (station i C T M D) (roll i C T M D) w a P I f := by
  intro Y L m v r v₀ e l b
  let q := h.pull r
  let j := t₀.pull r
  let u := a₀.pull r
  let y := p₀.pull (r.pair (tree h))
  rw [gridPull] at b l
  rw [stationPull] at v₀ e b ⊢
  exact applyAll q (opposedAt q u y) (i₀.pull r) (f₀.pull r) j (w₀.pull r) (k.pull' r) v₀ e
    (blocked (logic q j) u y (i₀.pull r) (f₀.pull r) v₀ l b)

end

section
/-! All bounded queries at the original site use a common list world. Each actual
query opens its own challenge. -/
variable (t₀ : Equipped E i C T)
  (a₀ : TermAt E a T) (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
  (w₀ : TermAt E w (Seat i C T M))
include t₀ a₀ p₀ w₀

theorem challenge :
    ∃ v, Challenge E i C T (station i C T M D) (roll i C T M D) w a P v := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let q := currentAt h w₀
  let z := oldAt h w₀
  let u := approved h a₀ p₀ q
  let d := opposedAt h a₀ p₀
  let e := h.site.stay r z
  obtain ⟨_,x₀⟩ := t₀.seed
  refine ⟨_,seatAt h z u,edgeTo h w₀ z e u (appendedStep h q d),
    (signed h t₀ a₀ p₀ q z x₀).1,?_,?_⟩
  · intro Y L m v b g
    exact bars h t₀ a₀ p₀ q z g
  · intro k
    let p := (seatReads h h.site.stopped z u).mp k
    obtain ⟨_,_,i₀,f₀,n⟩ := takeRecord h d q z p
    refine ⟨_,_,i₀,f₀,?_⟩
    intro Y L m v g
    exact winning h t₀ a₀ p₀ i₀ f₀ w₀ n g

end

end

end Annotated.Layered.Ground.Width.SameLevel.Roster
