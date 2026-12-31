module

public import IIR.Successor.Restriction

@[expose] public section

set_option autoImplicit false

section
/-! Put the answers of a dependent family into one name. The combined
name itself has constant light, so no admissibility need be predicted. -/
set_option maxRecDepth 3300
set_option maxHeartbeats 650000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}
variable [Recipes] [WithTrees]
open Annotated.Layered.Script.Arithmetic (rebase)
variable {F : Family X} {R : Script.Row X}

def load (i : Nat) (C T I : Obj X) (s : Ops X) (F : Family X) (R : Script.Row X) :=
  allLit i C T s (batch i C I F) (heap i C I F (Tree i C T) R)

def relocate (R : Script.Row X) (m : Y → X) : Script.Row Y :=
  fun r => R ((m r.1.1,r.1.2),r.2)

omit [Book] in
theorem loadShift (i : Nat) (C T I : Obj X) (s : Ops X) (F : Family X) (R : Script.Row X)
    (m : Y → X) :
    load i C T I s F R ∘ m = load i (C ∘ m) (T ∘ m) (I ∘ m) (s.to m)
      (rebase F m) (relocate R m) := rfl

variable [WithComputation] [Deep i] (h : Logic E i C T s M D)
include h

variable (j : TermAt E I (Marks i C))
    (p : TermAt (slotsAt h.syntaxAt.content j).bind F (Marks i (C ∘ Prod.fst)))
    (q : TermAt (sizesAt h.syntaxAt.content j p).bind R (valueType (Tree i C T)))
include j p q

theorem loadAt : TermAt E (load i C T I s F R) (Tree i C T) :=
  let c := h.syntaxAt.content
  allLitAt h (batchAt c j p) (heapAt c j p (treeAt c h.syntaxAt.syntaxTy) q)

theorem loadHit (w₀ : Here E M w)
    (a₀ : TermAt E a (Slots i C I)) (b₀ : TermAt E b (fill (sizes i C F) a))
    {y : Obj X} (e : y = load i C T I s F R) :
    Has E (belongs i C T s D (Script.useAt R a b) y) w := by
  rw [e]
  let c := h.syntaxAt.content
  let u := treeAt c h.syntaxAt.syntaxTy
  exact listedEq h (batchAt c j p) (heapAt c j p u q) w₀
    (indexAt c j p a₀ b₀) (heapEq c j p u q a₀ b₀)

theorem carry (r : Arrow L E m) {a b t : Obj Y} (u : Here L (M.to m) t)
    (a₀ : TermAt L a (Slots i C I ∘ m))
    (b₀ : TermAt L b (fill (sizes i (C ∘ m) (rebase F m)) a)) :
    Has L (belongs i (C ∘ m) (T ∘ m) (s.to m) (D ∘ m)
      (Script.useAt (relocate R m) a b) (load i C T I s F R ∘ m)) t := by
  let c := h.syntaxAt.content
  let w := slotsAt c j
  let l := sizesAt c j p
  exact loadHit (h.pull r) (j.pull r) (takeRow c j p r)
    (q.pull ((r.pair w).pair l)) u a₀ b₀ (loadShift i C T I s F R m)

end Annotated.Layered.StableTest.Width.SameLevel

end

section
/-! Return to the root before the free branch was appended.
Every actual candidate over that branch lies in this one root name. -/
set_option maxRecDepth 3600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

def dispatched (w : Point) (I f : Family w.X) : Script.Row w.X :=
  let A := Slots w.i (w.C ∘ Prod.fst) I
  call (A ∘ Prod.fst) (valueType w.names) (f ∘ Prod.fst) Prod.snd

structure Covers (w : Point) (x : w.D) (I f : Family w.X) (b : w.D) : Prop where
  carries : ∀ {Y : Type} {L : Base Y} {m : Y → (fresh w x).X} {t a : Obj Y}
      (_r : Arrow L (fresh w x).base m)
      (_u : Here L ((fresh w x).room.to m) t),
      TermAt L a (Slots w.i (fresh w x).C I ∘ m) →
      Has L (belongs w.i ((fresh w x).C ∘ m) ((fresh w x).T ∘ m) ((fresh w x).s.to m)
        ((fresh w x).deck ∘ m)
        (call (Slots w.i (fresh w x).C I ∘ m) ((fresh w x).names ∘ m) (f ∘ m) a)
        ((send (line w x) b).val ∘ m)) t

theorem gatherMenu (w : Point) (x : w.D) {I f : Obj (fresh w x).X}
    (p : TermAt (fresh w x).base I (Marks w.i (fresh w x).C))
    (l : TermAt (fresh w x).base f (Rules w.i (fresh w x).C (fresh w x).names I)) :
    ∃ b : w.D, Covers w x I f b := by
  let u := fresh w x
  let c := w.view.syntaxAt.content
  let d := w.view.syntaxAt.syntaxTy
  let j := domAt c d x.property
  let h := slotsAt c j
  let k := sizesAt c j p
  have q : TermAt k.bind (dispatched w I f) (valueType w.names) :=
    use (k.wk k.drop) ((tree u).wk k.drop) (l.pull k.drop) k.var
  refine ⟨⟨_,loadAt w.view j p q⟩,⟨?_⟩⟩
  intro Y L m t a r u₀ a₀
  exact carry w.view j p q (h.drop.comp r) u₀ (h.var.pull r) a₀

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

set_option maxRecDepth 2500
set_option maxHeartbeats 480000

section
/-! Issue one challenge in the original syntax. Take a list only after obtaining
evidence that the challenge stops. -/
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

def Bars (E : Base X) (M : Room X) (w A : Obj X) (D : Grid X) (P : Family X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L b (A ∘ m) → Has L (Mahlo.Place.right (D ∘ m) (plug P m b)) v →
    Halt L (M.to m) v

def solveOn (A B f : Obj X) (P : Family X) : Family X :=
  feed P (call (A ∘ Prod.fst) (B ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd)

def Wins (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (w a : Obj X) (P : Family X) (I f : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    Has L (Mahlo.Place.right (D ∘ m) (a ∘ m)) v →
    Bars L (M.to m) v ((Slots i C I) ∘ m) (D ∘ m)
      (rebase (solveOn (Slots i C I) (Tree i C T) f P) m) → Halt L (M.to m) v

structure Challenge (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (w a : Obj X) (P : Family X) (v : Obj X) : Prop where
  here : Here E M v
  path : Way E M w v
  lit : Has E (Mahlo.Place.right D a) v
  bars : Bars E M v (Tree i C T) D P
  collect : Halt E M v →
    ∃ I f, TermAt E I (Marks i C) ∧ TermAt E f (Rules i C (Tree i C T) I) ∧
      Wins E i C T M D w a P I f

end Annotated.Layered.StableTest.Width.SameLevel.Roster

namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Script
variable [Book] [Recipes] [WithTrees] [WithComputation]

def Contests (w : Point) : Prop :=
  ∀ {a : Obj w.X} {P : Family w.X}, TermAt w.base a w.T →
    TermAt (tree w).bind P (w.T ∘ Prod.fst) →
    ∃ v, Roster.Challenge w.base w.i w.C w.T w.room w.deck w.term a P v

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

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
/-! A list obtained from stopping requires replies only for the candidates it
contains. -/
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

theorem tested : Mahlo.Place.Batch E M (i+1) (i+1) (Slots i C I)
    (probes i C T D P I f) := by
  let b₀ := slotsAt h.syntaxAt.content i₀
  refine ⟨b₀,?_⟩
  intro Y L m z r c₀
  let x₀ := use (b₀.wk r) ((tree h).wk r) (f₀.pull r) c₀
  exact h.fixed r (p₀.pull (insertOver r (tree h) x₀))

theorem checkAll : Fixed E M (i+1) (checksOn i C T D P I f) :=
  ((tested h p₀ i₀ f₀).valid h.site).levelAt (Nat.max_self _)

theorem onRow (w₀ : Here E M w)
    (γ₀ : TermAt E γ (Agenda i C T)) (k : Has E (due i C T D γ I f) w)
    (q : Has E (checksOn i C T D P I f) w) :
    Has E (due i C T D (afterRule i C T s₁ γ P) I f) w := by
  refine appendBundle h γ₀ p₀ w₀ i₀ f₀ k ?_
  exact fun r x₀ => ((tested h p₀ i₀ f₀).pull r).apply (w₀.pull r) (q.pull r) x₀

end

section
/-! Recover from the original registration the evidence that the specified tests
cannot hold simultaneously. -/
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
/-! If all tests on the list hold at a successor, the evidence from the original
registration gives stopping there. -/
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
/-! The challenge adds only the guard of the current input and denial of the reply at
the candidate in question. -/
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
/-! At a successor, a reply by any candidate gives stopping by the denial just added. -/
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
/-! If every listed candidate is refused at a successor, the input guard implies all
original tests required by this list. -/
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
/-! State the substitution equation for the compiled registration explicitly so it can
be used without unfolding the entire definition. -/
omit [Book] [WithTrees] [WithComputation] [Deep i] in
theorem stationPull :
    (station i C T M D).to m = station i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) := rfl

omit [Book] [WithTrees] [WithComputation] [Deep i] in
theorem recordPull :
    (Record i C T D M γ w α) ∘ m =
    Record i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m) (γ ∘ m) (w ∘ m) (α ∘ m) := rfl

omit [WithTrees] [WithComputation] [Deep i] in
theorem Paid.pull' (p : Paid E i C T D M γ w α) (r : Arrow L E m) :
    Paid L i (C ∘ m) (T ∘ m) (D ∘ m) (M.to m) (γ ∘ m) (w ∘ m) (α ∘ m) :=
  by rw [Paid,← recordPull]; exact p.pull r

end

end Annotated.Layered.StableTest.Width.SameLevel.Roster
