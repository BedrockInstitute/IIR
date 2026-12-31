module

public import IIR.Successor.LocalTruth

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
/-! From satisfaction of the registration on the combined list recover the part for
any specified original input. -/
variable {K₁ N : Family X}
variable (h : Logic E i C T s₁ M D)
include h
variable (i₀ : TermAt E I (Marks i C))
  (k₀ : TermAt (slotsAt h.syntaxAt.content i₀).bind K₁ (Marks i (C ∘ Prod.fst)))
  (n₀ : TermAt (slotsAt h.syntaxAt.content i₀).bind N
    (Rules i (C ∘ Prod.fst) ((Tree i C T) ∘ Prod.fst) K₁))
include i₀ k₀ n₀
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem retrieve (w₀ : Here E M w)
    (l : Has E (due i C T D γ (batch i C I K₁) (bundle i C T I K₁ N)) w)
    (p : TermAt E a (Slots i C I)) :
    Has E (due i C T D γ (fill K₁ a) (fill N a)) w := by
  let t := slotsAt h.syntaxAt.content i₀
  let k := group h γ₀ (batchAt h.syntaxAt.content i₀ k₀) (bundleAt h i₀ k₀ n₀)
  refine (group h γ₀ (k₀.pull (p.insert t)) (n₀.pull (p.insert t))).bring w₀ ?_
  intro Y L m b r b₀
  let q := h.pull r
  let u := i₀.pull r
  let d₀ := takeRow h.syntaxAt.content i₀ k₀ r
  let f₀ := restrictAt h i₀ n₀ r
  let a₀ := p.pull r
  let e := bundleEq q u d₀ f₀ a₀ b₀
  let eq₀ := arrowAlong (tree q).same q.syntaxAt.syntaxTy.same (γ₀.pull r).same e
  exact (guardEq q eq₀ (w₀.pull r)).mp
    ((k.pull r).apply (w₀.pull r) (l.pull r) (indexAt q.syntaxAt.content u d₀ a₀ b₀))

end

section
/-! Give a common inclusion condition for several replies produced at a single open
branch. -/
variable (h : Logic E i C T s₁ M D)
include h

theorem over {l : Family X} (i₀ : TermAt E I (Marks i C))
    (l₀ : TermAt (slotsAt h.syntaxAt.content i₀).bind l
      (Menu i (C ∘ Prod.fst) (T ∘ Prod.fst))) :
    ∃ I' f', TermAt E I' (Marks i C) ∧ TermAt E f' (Rules i C (Tree i C T) I') ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {γ w a : Obj Y}, Arrow L E m →
        TermAt L γ (line (Tree i (C ∘ m) (T ∘ m)) (T ∘ m)) →
        Here L (M.to m) w → Has L (due i (C ∘ m) (T ∘ m) (D ∘ m) γ (I' ∘ m) (f' ∘ m)) w →
        TermAt L a ((Slots i C I) ∘ m) →
        Has L (allAt i (C ∘ m) (T ∘ m) (D ∘ m) γ (fill (rebase l m) a)) w := by
  let t := slotsAt h.syntaxAt.content i₀
  let q := h.pull t.drop
  let u := sizeAt q l₀
  let n := namesAt q l₀
  refine ⟨_,_,batchAt h.syntaxAt.content i₀ u,bundleAt h i₀ u n,?_⟩
  intro Y L m γ w a r γ₀ w₀ p b₀
  exact retrieve (h.pull r) (i₀.pull r) (takeRow h.syntaxAt.content i₀ u r)
    (restrictAt h i₀ n r) γ₀ w₀ p b₀

end

section
/-! Combine the whole open family once its input type is covered by a width admitting
a section. -/
def Includes (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (I f A : Obj X) (P : Family X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {γ w a : Obj Y}, Arrow L E m →
    TermAt L γ (line (Tree i (C ∘ m) (T ∘ m)) (T ∘ m)) →
    Here L (M.to m) w → Has L (due i (C ∘ m) (T ∘ m) (D ∘ m) γ (I ∘ m) (f ∘ m)) w →
    TermAt L a (A ∘ m) →
    Has L (allAt i (C ∘ m) (T ∘ m) (D ∘ m) γ (plug P m a)) w

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem atEq (e : EqAt E z z₁ (Menu i C T)) (w₀ : Here E M w) :
    Has E (allAt i C T D γ z) w ↔ Has E (allAt i C T D γ z₁) w :=
  let p := roster h
  let q := (paidAt (h.pull p.drop) (γ₀.pull p.drop) p.var).typed.use (w₀.pull p.drop)
  let eq := sameFill p q e.first e.second e
  ⟨fun r => r.byEq eq,fun r => r.byEq eq.rev⟩

omit γ₀ in
theorem merge (u₀ : Spans E i C A j) (a₀ : Form E A j)
    (l₀ : TermAt a₀.bind P (Menu i (C ∘ Prod.fst) (T ∘ Prod.fst))) :
    ∃ I' f', TermAt E I' (Marks i C) ∧ TermAt E f' (Rules i C (Tree i C T) I') ∧
      Includes E i C T M D I' f' A P := by
  obtain ⟨I,P₀,Q₀,_,_,i₀,p⟩ := u₀
  let l := slotsAt h.syntaxAt.content i₀
  let e := l₀.pull (insertOver l.drop a₀ p.value)
  obtain ⟨J,F,j₀,F₀,k⟩ := over h i₀ e
  refine ⟨_,_,j₀,F₀,?_⟩
  intro Y L m γ w x r g₀ w₀ u x₀
  let y := p.give r x₀
  let j' := (a₀.wk r)
  let a := p.recover r x₀
  let t := sameBody j' ((roster (h.pull r)).wk j'.drop) (l₀.pull (r.pair a₀)) a.first a.second a
  exact (atEq (h.pull r) g₀ t w₀).mp (k r g₀ w₀ u y)

end

section
/-! Use two given lists simultaneously. A Boolean selects between lists already
formed, avoiding selection between types at the same level. -/
abbrev CanPair (E : Base X) (i : Nat) [Deep i] (C : Obj X) :=
  Spans E i C (K bool) 0

variable (h : Logic E i C T s₁ M D)
include h

theorem bothCovered (c₁ : CanPair E i C)
    (z₀ : TermAt E z (Menu i C T)) (z₀' : TermAt E z₁ (Menu i C T)) :
    ∃ I' f', TermAt E I' (Marks i C) ∧ TermAt E f' (Rules i C (Tree i C T) I') ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {γ w : Obj Y}, Arrow L E m →
        TermAt L γ (line (Tree i (C ∘ m) (T ∘ m)) (T ∘ m)) →
        Here L (M.to m) w → Has L (due i (C ∘ m) (T ∘ m) (D ∘ m) γ (I' ∘ m) (f' ∘ m)) w →
        Has L (allAt i (C ∘ m) (T ∘ m) (D ∘ m) γ (z ∘ m)) w ∧
        Has L (allAt i (C ∘ m) (T ∘ m) (D ∘ m) γ (z₁ ∘ m)) w := by
  let t := (bit E).drop
  let l := constCaseAt ((roster h).wk t) (z₀.pull t) (z₀'.pull t) (bit E).var
  obtain ⟨I',f',i₀,y₀,p⟩ := merge h c₁ (bit E) l
  refine ⟨I',f',i₀,y₀,?_⟩
  intro Y L m γ w r γ₀ w₀ e
  let h' := h.pull r
  have v₀ := constCaseEq (roster h') (z₀.pull r) (z₀'.pull r) true (trueBit L).same
  have v₁ := constCaseEq (roster h') (z₀.pull r) (z₀'.pull r) false (falseBit L).same
  exact ⟨(atEq h' γ₀ v₀ w₀).mp (p r γ₀ w₀ e (trueBit L)),
    (atEq h' γ₀ v₁ w₀).mp (p r γ₀ w₀ e (falseBit L))⟩

end

section
variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

section
/-! Transport evidence for a fixed list and combine two such witnesses at the same
position. -/
variable (w₀ : Here E M w) (d : Fixed E M (i+1) α)
include w₀ d

theorem oneMenu {v : Obj Y} (z₀ : TermAt E z (Menu i C T))
    (a₀ : Able E (Listens i C T D M γ z w α))
    (v₀ : Here L (M.to m) v) (r : Arrow L E m) (u₀ : Way L (M.to m) (w ∘ m) v)
    (l : Has L ((allAt i C T D γ z) ∘ m) v) :
    Has L (α ∘ m) v := by
  let k := paidAt h γ₀ z₀
  let p := h.site.arrow k d
  exact (h.site.pull r).arrive (k.pull r) (d.pull r) v₀
    (p.move r (w₀.pull r) v₀ u₀ (a₀.pull r)) l

theorem through (e : Fixed E M (i+1) β) (a₀ : Paid E i C T D M γ w α)
    (p : Entails E M w α β) : Paid E i C T D M γ w β := by
  obtain ⟨I',f',i₀,f₀,g⟩ := splitPay h γ₀ w₀ d a₀
  exact pay h γ₀ w₀ e i₀ f₀ (fun r v₀ e₀ u₀ => p r v₀ e₀ (g r v₀ e₀ u₀))

theorem throughTwo (c₁ : CanPair E i C) (e : Fixed E M (i+1) β)
    (l : Fixed E M (i+1) θ) (a₀ : Paid E i C T D M γ w α) (b₀ : Paid E i C T D M γ w β)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      Has L (α ∘ m) v → Has L (β ∘ m) v → Has L (θ ∘ m) v) :
    Paid E i C T D M γ w θ := by
  obtain ⟨z,z₀,k⟩ := (decode h γ₀ w₀ d).mp a₀
  obtain ⟨z',z₁,l'⟩ := (decode h γ₀ w₀ e).mp b₀
  obtain ⟨_,_,i₀,f₀,g⟩ := bothCovered h c₁ z₀ z₁
  refine pay h γ₀ w₀ l i₀ f₀ ?_
  intro Y L m v r v₀ u₀ t
  obtain ⟨j,h'⟩ := g r (γ₀.pull r) v₀ t
  exact p r v₀ u₀ (oneMenu h γ₀ w₀ d z₀ k v₀ r u₀ j) (oneMenu h γ₀ w₀ e z₁ l' v₀ r u₀ h')

end

section
/-! Interpret universal quantification over an open family of the specified width. -/
variable (w₀ : Here E M w) (p : Mahlo.Place.Batch E M j (i+1) A G) (l : j ≤ i+1)
include w₀ p l

omit w₀ γ₀ [Recipes] [WithTrees] [WithComputation] [Deep i] in
theorem gatherFixed : Fixed E M (i+1) (gather A G) :=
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

end

section
/-! For a singleton reply at x, only the registration for that name is needed. -/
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
variable (w₀ : Here E M w) (d : Fixed E M (i+1) α)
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
/-! Advance requires only that the later registration imply the earlier one at each
name. -/
def Stronger (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (γ w δ : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L a ((Tree i C T) ∘ m) →
    Has L (mentions i (C ∘ m) (T ∘ m) (δ ∘ m) a (D ∘ m)) v →
    Has L (mentions i (C ∘ m) (T ∘ m) (γ ∘ m) a (D ∘ m)) v

omit [WithTrees] [WithComputation] [Deep i] in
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
    (d : Fixed E M (i+1) α) (p : Paid E i C T D M γ w α) :
    Paid E i C T D M δ v α := by
  obtain ⟨_,_,i₀,f₀,k⟩ := splitPay h γ₀ w₀ d p
  refine pay h δ₀ v₀ d i₀ f₀ ?_
  intro Y L m z r z₀ y₀ l
  exact k r z₀ (h.site.chain r (w₀.pull r) (v₀.pull r) z₀ (e.pull r) y₀)
    (follows h γ₀ δ₀ b₀ i₀ f₀ r z₀ y₀ l)

end

section
/-! Append a given test and read the result entry by entry. This requires no advance
choice of truth values for the old registration. -/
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

end Annotated.Layered.StableTest.Width.SameLevel.Roster
