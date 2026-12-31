module

public import IIR.LeastHeight.Collection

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
/-! Universal quantification for an open family indexed by the specified width. -/
variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (w₀ : Here E M w) (p : Mahlo.Place.Batch E M j i A G) (l : j ≤ i)
include w₀ p l

omit w₀ γ₀ [Recipes] [WithTrees] [WithComputation] [Low i] in
theorem gatherFixed : Fixed E M i (gather A G) :=
  (p.valid h.site).levelAt (Nat.max_eq_right l)

theorem togetherAll (a₀ : Spans E i C A j)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
      TermAt L a (A ∘ m) →
      Paid L i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m) (γ ∘ m) (w ∘ m)
        (Mahlo.Place.right (G ∘ m) a)) :
    Paid E i C T D M γ w (gather A G) := by
  let b₀ := p.size
  let r₀ := b₀.drop
  obtain ⟨z,z₀,g⟩ := (decode (h.pull r₀) (γ₀.pull r₀) (w₀.pull r₀)
    (p.item r₀ b₀.var)).mp (k r₀ b₀.var)
  obtain ⟨_,_,i₀,f₀,s⟩ := merge h a₀ b₀ z₀
  let d := (p.valid h.site).levelAt (Nat.max_eq_right l)
  refine pay h γ₀ w₀ d i₀ f₀ ?_
  intro Y L m v r v₀ e u₀
  refine (p.pull r).bring v₀ ?_
  intro Z K n a t j₀
  let y := r.comp t
  let a₁ := insertOver y b₀ j₀
  let q := s y (γ₀.pull y) (v₀.pull t) (u₀.pull t) j₀
  exact oneMenu (h.pull r₀) (γ₀.pull r₀) (w₀.pull r₀) (p.item r₀ b₀.var)
    z₀ g (v₀.pull t) a₁ (e.pull t) q

theorem extractOne (u : Paid E i C T D M γ w (gather A G)) (a₁ : TermAt E a A) :
    Paid E i C T D M γ w (Mahlo.Place.right G a) :=
  through h γ₀ w₀ (gatherFixed h p l) (p.part a₁) u
    (fun r v₀ _ x₀ => (p.pull r).apply v₀ x₀ (a₁.pull r))

end

section
/-! For a single name x, extract only the entry for x. -/
def mentions (i : Nat) (C T γ x : Obj X) (D : Grid X) :=
  Mahlo.Place.right D (read i C T γ x)

variable (h : Logic E i C T s₁ M D)
include h

theorem singleton (u : TermAt E x (Tree i C T)) :
    ∃ I f, TermAt E I (Marks i C) ∧ TermAt E f (Rules i C (Tree i C T) I) :=
  let a₀ := full h.syntaxAt.content
  ⟨_,_,alwaysAt h.syntaxAt.content,funLam a₀ (tree h) (u.pull a₀.drop)⟩

variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (w₀ : Here E M w) (d : Fixed E M i α)
include w₀ d

theorem admissibleName (u : TermAt E x (Tree i C T)) (a₀ : Has E α w) :
    Paid E i C T D M γ w α := by
  obtain ⟨_,_,i₀,f₀⟩ := singleton h u
  exact pay h γ₀ w₀ d i₀ f₀ (fun r v₀ e _ => d.move r (w₀.pull r) v₀ e (a₀.pull r))

theorem one (c₁ : CanPair E i C) (u : TermAt E x (Tree i C T))
    (b₀ : Entails E M w (mentions i C T γ x D) α) :
    Paid E i C T D M γ w α := by
  obtain ⟨_,_,_,_,_,i₀,t⟩ := c₁
  let l := slotsAt h.syntaxAt.content i₀
  let a := t.give (GeneralIIR.Tight.Section.Arrow.refl _) (trueBit E)
  let f₀ := funLam l (tree h) (u.pull l.drop)
  refine pay h γ₀ w₀ d i₀ f₀ ?_
  intro Y L m v r v₀ e p
  let eq := arrowAlong (tree h).same h.syntaxAt.syntaxTy.same γ₀.same
    (Annotated.Layered.Script.beta l ((tree h).wk l.drop) (u.pull l.drop) a)
  exact b₀ r v₀ e ((guardEq (h.pull r) (eq.pull r) v₀).mp
    (((group h γ₀ i₀ f₀).pull r).apply v₀ p (a.pull r)))

end

section
/-! To advance, it suffices that the later register implies the earlier one at each
actual name. -/
def Stronger (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (γ w δ : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L a ((Tree i C T) ∘ m) →
    Has L (mentions i (C ∘ m) (T ∘ m) (δ ∘ m) a (D ∘ m)) v →
    Has L (mentions i (C ∘ m) (T ∘ m) (γ ∘ m) a (D ∘ m)) v

omit [WithTrees] [WithComputation] [Low i] in
theorem Stronger.pull (p : Stronger E i C T M D γ w δ) (r : Arrow L E m) :
    Stronger L i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) (γ ∘ m) (w ∘ m) (δ ∘ m) :=
  fun u => p (r.comp u)

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

variable (δ₀ : TermAt E δ (line (Tree i C T) T)) (b₀ : Stronger E i C T M D γ v δ)
include δ₀ b₀

theorem follows (i₀ : TermAt E I (Marks i C)) (f₀ : TermAt E f (Rules i C (Tree i C T) I)) :
    Entails E M v (due i C T D δ I f) (due i C T D γ I f) := by
  intro Y L m u r a₀ e l
  refine ((group h γ₀ i₀ f₀).pull r).bring a₀ ?_
  intro Z K n p j t
  let q := r.comp j
  let d₀ := use ((slotsAt h.syntaxAt.content i₀).wk q) ((tree h).wk q) (f₀.pull q) t
  exact b₀ q (a₀.pull j) (e.pull j) d₀
    (((group h δ₀ i₀ f₀).pull q).apply (a₀.pull j) (l.pull j) t)

theorem advance (w₀ : Here E M w) (v₀ : Here E M v) (e : Way E M w v)
    (d : Fixed E M i α) (p : Paid E i C T D M γ w α) :
    Paid E i C T D M δ v α := by
  obtain ⟨_,_,i₀,f₀,k⟩ := splitPay h γ₀ w₀ d p
  refine pay h δ₀ v₀ d i₀ f₀ ?_
  intro Y L m z r z₀ y₀ l
  exact k r z₀ (h.site.chain r (w₀.pull r) (v₀.pull r) z₀ (e.pull r) y₀)
    (follows h γ₀ δ₀ b₀ i₀ f₀ r z₀ y₀ l)

end

section
/-! Add a test and read the entries back individually without first deciding the truth
of any earlier entry. -/
def afterRule (i : Nat) (C T : Obj X) (s₁ : Ops X) (γ : Obj X) (P : Family X) :=
  funOf (Tree i C T) T ((s₁.to Prod.fst).meet
    (read i (C ∘ Prod.fst) (T ∘ Prod.fst) (γ ∘ Prod.fst) Prod.snd) P)
variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

variable (p₀ : TermAt (tree h).bind P (T ∘ Prod.fst))
include p₀

theorem appended :
    TermAt E (afterRule i C T s₁ γ P) (line (Tree i C T) T) :=
  let q := tree h
  funLam q h.syntaxAt.syntaxTy
    (h.syntaxAt.meet q.drop (inspect (h.pull q.drop) (γ₀.pull q.drop) q.var) p₀)

theorem appendedEq (x₀ : TermAt E x (Tree i C T)) :
    EqAt E (read i C T (afterRule i C T s₁ γ P) x)
      (s₁.meet (read i C T γ x) (fill P x)) T :=
  let q := tree h
  Annotated.Layered.Script.beta q (h.syntaxAt.syntaxTy.wk q.drop)
    (h.syntaxAt.meet q.drop (inspect (h.pull q.drop) (γ₀.pull q.drop) q.var) p₀) x₀

theorem appendedReads (x₀ : TermAt E x (Tree i C T)) (w₀ : Here E M w) :
    Has E (mentions i C T (afterRule i C T s₁ γ P) x D) w ↔
      Has E (mentions i C T γ x D) w ∧ Has E (Mahlo.Place.right D (fill P x)) w := by
  refine (guardEq h (appendedEq h γ₀ p₀ x₀) w₀).trans ?_
  exact h.meet (GeneralIIR.Tight.Section.Arrow.refl _) (inspect h γ₀ x₀)
    (p₀.pull (x₀.insert (tree h))) w₀

theorem appendedStep :
    Stronger E i C T M D γ w (afterRule i C T s₁ γ P) := by
  intro Y L m v a r v₀ _ a₀ k
  exact ((appendedReads (h.pull r) (γ₀.pull r) (p₀.pull (r.pair (tree h))) a₀ v₀).mp k).1

end

section
/-! Ask for the additional test only on the matching list. -/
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
/-! Relative negation in a list world. The reverse implication uses just one code
reached and its entry. -/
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

theorem oppose (d : Fixed E M i α)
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
/-! The representation of a in the same syntax is needed only to choose the challenge
γ ∧ a. -/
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
/-! Pointwise implication between the strengthened and earlier registers is formed at
the original level, without quantifying over all types. -/
def checks (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (γ δ : Obj X) : Grid X :=
  fun p y => arrowTo i M (mentions i C T δ (fun _ => y) D)
    (mentions i C T γ (fun _ => y) D) p

def links (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X) (γ δ : Obj X) :=
  gather (Tree i C T) (checks i C T M D γ δ)

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem readAt (x₀ : TermAt E x (Tree i C T)) :
    Fixed E M i (mentions i C T γ x D) :=
  h.fixed (GeneralIIR.Tight.Section.Arrow.refl _) (inspect h γ₀ x₀)

variable (δ₀ : TermAt E δ (line (Tree i C T) T))
include δ₀

theorem linkBatch : Mahlo.Place.Batch E M i i (Tree i C T) (checks i C T M D γ δ) :=
  ⟨tree h,fun r a₀ => (h.pull r).site.arrow
    (readAt (h.pull r) (δ₀.pull r) a₀) (readAt (h.pull r) (γ₀.pull r) a₀)⟩

theorem linked : Fixed E M i (links i C T M D γ δ) :=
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
/-! A site consists of an old point and a candidate register. Read the coordinates by
judgemental β, which requires a derivation. -/
def Agenda (i : Nat) (C T : Obj X) := line (Tree i C T) T
def Seat (i : Nat) (C T : Obj X) (M : Room X) :=
  Duo i i M.pt (Agenda i C T)
def seat (i : Nat) (C T : Obj X) (M : Room X) (w γ : Obj X) :=
  Width.put i i M.pt (Agenda i C T) w γ
def oldPoint (i : Nat) (C T : Obj X) (M : Room X) (v : Obj X) :=
  fill (fst i i M.pt (Agenda i C T)) v
def current (i : Nat) (C T : Obj X) (M : Room X) (v : Obj X) :=
  fill (snd i i M.pt (Agenda i C T)) v

variable (h : Logic E i C T s₁ M D)
include h

theorem seats : Form E (Seat i C T M) i :=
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
/-! Sites, extension and stopping are all types at the same level. -/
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
    (times i i (cell M.rel w w' p) (atW (links i C T M D γ δ) w' p)).ty

def station (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X) : Room X :=
  ⟨Seat i C T M,directions i C T M D,promotes i C T M D M.stop⟩

variable (h : Logic E i C T s₁ M D)
include h

omit h [WithTrees] [WithComputation] [Low i] [Book] in
theorem promoteEq :
    atW (promotes i C T M D α) v =
      Record i C T D M (current i C T M v) (oldPoint i C T M v) α := rfl

theorem fit (d : Fixed E M i α) :
    Mahlo.Place.Fits E (station i C T M D) i (promotes i C T M D α) := by
  intro Y L m v r v₀
  let j := h.pull r
  change Form L (atW (promotes i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) (α ∘ m)) v) i
  rw [promoteEq]
  exact recordAt j (currentAt j v₀) (oldAt j v₀) (d.pull r)

theorem chart : Chart E i (station i C T M D) := by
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

end Annotated.Layered.Ground.Width.SameLevel.Roster
