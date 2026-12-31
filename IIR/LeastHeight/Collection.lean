module

public import IIR.LeastHeight.Worlds

@[expose] public section

set_option autoImplicit false

section
/-! Combine the two levels of response lists with their individual guards into a new
name at the original site. -/
set_option maxRecDepth 3800
set_option maxHeartbeats 680000
namespace Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u v z x y s t f g n F I J : Obj X} {i j k l : Nat}
open Annotated.Layered.Ground.Canopy
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable (c₀ : Form E C i) (t₀ : Form E T i)
include c₀ t₀
variable {D : Family X} {G R : Row X}
variable (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include i₀ d₀

def packAll (i : Nat) (C T I : Obj X) (D : Family X) (G R : Row X) :=
  issue i C T (batch i C I D) (heap i C I D T G) (heap i C I D (Tree i C T) R)

variable (g₀ : TermAt (sizesAt c₀ i₀ d₀).bind G (valueType T))
  (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType (Tree i C T)))
include g₀ r₀

theorem packAllAt : TermAt E (packAll i C T I D G R) (Tree i C T) :=
  issueAt c₀ t₀ (batchAt c₀ i₀ d₀) (heapAt c₀ i₀ d₀ t₀ g₀)
    (heapAt c₀ i₀ d₀ (treeAt c₀ t₀) r₀)

theorem packWidth :
    Same E (items i C T (packAll i C T I D G R)) (Slots i C (batch i C I D)) i :=
  itemsEq c₀ t₀ (batchAt c₀ i₀ d₀) (heapAt c₀ i₀ d₀ t₀ g₀)
    (heapAt c₀ i₀ d₀ (treeAt c₀ t₀) r₀)

variable (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C D) a))
include p q

theorem packIndex :
    ∃ z, TermAt E z (items i C T (packAll i C T I D G R)) ∧
      EqAt E (root i C (batch i C I D) z) (address i C I D a b) (Bin C) := by
  obtain ⟨z,l,e⟩ := indexAt c₀ i₀ d₀ p q
  exact ⟨z,l.conv (packWidth c₀ t₀ i₀ d₀ g₀ r₀).rev,e⟩

variable (z₀ : TermAt E z (items i C T (packAll i C T I D G R)))
  (e : EqAt E (root i C (batch i C I D) z) (address i C I D a b) (Bin C))
include z₀ e

open Annotated.Layered.Tableau (Coin)

theorem packValue :
    Coin E i (Tree i C T) (child i C T (packAll i C T I D G R) z)
      (Annotated.Layered.Script.useAt R a b) := by
  let u := treeAt c₀ t₀
  let b₀ := z₀.conv (packWidth c₀ t₀ i₀ d₀ g₀ r₀)
  let x := childEq c₀ t₀ (batchAt c₀ i₀ d₀) (heapAt c₀ i₀ d₀ t₀ g₀)
    (heapAt c₀ i₀ d₀ u r₀) b₀
  let y := r₀.pull (insertOver (p.insert (slotsAt c₀ i₀)) (sizesAt c₀ i₀ d₀) q)
  exact (Coin.ofEq u x.first x).trans (heapEq c₀ i₀ d₀ u r₀ p q b₀ e) u x.first x.second y

theorem packGuard :
    Coin E i T (gate i C T (packAll i C T I D G R) z) (Annotated.Layered.Script.useAt G a b) := by
  let b₀ := z₀.conv (packWidth c₀ t₀ i₀ d₀ g₀ r₀)
  let x := gateEq c₀ t₀ (batchAt c₀ i₀ d₀) (heapAt c₀ i₀ d₀ t₀ g₀)
    (heapAt c₀ i₀ d₀ (treeAt c₀ t₀) r₀) b₀
  let y := g₀.pull (insertOver (p.insert (slotsAt c₀ i₀)) (sizesAt c₀ i₀ d₀) q)
  exact (Coin.ofEq t₀ x.first x).trans (heapEq c₀ i₀ d₀ t₀ g₀ p q b₀ e) t₀ x.first x.second y

end Annotated.Layered.Ground.Width.SameLevel

end

section
set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! Construct and read one actual Σ witness without forming a domain of all
predicates. -/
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

def allowance (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ w : Obj X)
    (α : Mahlo.Place.Row X) : Family X :=
  Listens i (C ∘ Prod.fst) (T ∘ Prod.fst) (D ∘ Prod.fst) (M.to Prod.fst)
    (γ ∘ Prod.fst) Prod.snd (w ∘ Prod.fst) (α ∘ Prod.fst)
def file (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ w : Obj X)
    (α : Mahlo.Place.Row X) :=
  abs (Menu i C T) (K (U i)) (allowance i C T D M γ w α)
def docket (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ w : Obj X)
    (α : Mahlo.Place.Row X) :=
  sum i i (Menu i C T) (file i C T D M γ w α)
def Record (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X) (γ w : Obj X)
    (α : Mahlo.Place.Row X) : Obj X :=
  fun p => (docket i C T D M γ w α p).ty

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (w₀ : Here E M w) (d : Fixed E M i α)
include w₀ d

theorem allowanceAt :
    Form (roster h).bind (allowance i C T D M γ w α) i :=
  let a₀ := roster h
  listensAt (h.pull a₀.drop) (γ₀.pull a₀.drop) (w₀.pull a₀.drop) (d.pull a₀.drop) a₀.var

theorem fileAt :
    TermAt E (file i C T D M γ w α) (line (Menu i C T) (K (U i))) :=
  chooseType (roster h) (allowanceAt h γ₀ w₀ d)

theorem recordAt : Form E (Record i C T D M γ w α) i :=
  (sumForm (roster h) (fileAt h γ₀ w₀ d)).level (Nat.max_self _)

theorem decode : Able E (Record i C T D M γ w α) ↔
    ∃ z, TermAt E z (Menu i C T) ∧ Able E (Listens i C T D M γ z w α) := by
  let t := roster h
  let p := fileAt h γ₀ w₀ d
  let a₀ := allowanceAt h γ₀ w₀ d
  constructor
  · rintro ⟨k,v₀⟩
    let l := proj₁ t p v₀
    exact ⟨_,l,_,(proj₂ t p v₀).conv (letType t a₀ l)⟩
  · rintro ⟨z,z₀,k,v₀⟩
    exact ⟨_,Annotated.Layered.Script.pack t p z₀ (v₀.conv (letType t a₀ z₀).rev)⟩

end Annotated.Layered.Ground.Width.SameLevel.Roster

/-! Record the externally given width of the list and the candidates at each entry at
the original level. No definitional unfolding of the computation equations is
required. -/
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

def ticket (i : Nat) (C T I f : Obj X) := tag i C (Tree i C T) I f
variable (h : Logic E i C T s₁ M D)
include h

variable (i₀ : TermAt E I (Marks i C))
  (f₀ : TermAt E f (Rules i C (Tree i C T) I))
include i₀ f₀

theorem ticketAt : TermAt E (ticket i C T I f) (Menu i C T) :=
  tagAt h.syntaxAt.content (tree h) i₀ f₀

theorem takeSize :
    Same E (Slots i C (size i C T (ticket i C T I f))) (Slots i C I) i :=
  slotEq h.syntaxAt.content (markEq h.syntaxAt.content (tree h) i₀ f₀)

theorem takeName (a₀ : TermAt E a (Slots i C I)) :
    EqAt E (call (Slots i C (size i C T (ticket i C T I f))) (Tree i C T)
      (names i C T (ticket i C T I f)) a) (call (Slots i C I) (Tree i C T) f a) (Tree i C T) :=
  let p := takeSize h i₀ f₀
  arrowAlong p (tree h).same ((ruleEq h.syntaxAt.content (tree h) i₀ f₀).conv
    (funEq p.second p.rev (tree h).same)) (a₀.conv p.rev).same

variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀

theorem takeDue (w₀ : Here E M w)
    (p : Has E (allAt i C T D γ (ticket i C T I f)) w) :
    Has E (due i C T D γ I f) w := by
  let z₀ := ticketAt h i₀ f₀
  let t := group h γ₀ (sizeAt h z₀) (namesAt h z₀)
  refine (group h γ₀ i₀ f₀).bring w₀ ?_
  intro Y L m a r a₀
  let q := h.pull r
  let e := takeName q (i₀.pull r) (f₀.pull r) a₀
  let u := arrowAlong (tree q).same q.syntaxAt.syntaxTy.same (γ₀.pull r).same e
  exact (guardEq q u (w₀.pull r)).mp ((t.pull r).apply (w₀.pull r) (p.pull r)
    (a₀.conv (takeSize q (i₀.pull r) (f₀.pull r)).rev))

end Annotated.Layered.Ground.Width.SameLevel.Roster

/-! Decompose an answer into a typed list and its derived rules. The construction
works for open terms. -/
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

abbrev Paid (E : Base X) (i : Nat) (C T : Obj X) (D : Grid X) (M : Room X)
    (γ w : Obj X) (α : Mahlo.Place.Row X) :=
  Able E (Record i C T D M γ w α)

def Entails (E : Base X) (M : Room X) (w : Obj X) (α β : Mahlo.Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    Has L (α ∘ m) v → Has L (β ∘ m) v

variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (w₀ : Here E M w) (d : Fixed E M i α)
include w₀ d

theorem pay (i₀ : TermAt E I (Marks i C))
    (f₀ : TermAt E f (Rules i C (Tree i C T) I))
    (p : Entails E M w (due i C T D γ I f) α) :
    Paid E i C T D M γ w α := by
  let z₀ := ticketAt h i₀ f₀
  refine (decode h γ₀ w₀ d).mpr ⟨_,z₀,h.site.produce (paidAt h γ₀ z₀) d w₀ ?_⟩
  exact fun r v₀ e l => p r v₀ e
    (takeDue (h.pull r) (i₀.pull r) (f₀.pull r) (γ₀.pull r) v₀ l)

theorem splitPay (p : Paid E i C T D M γ w α) :
    ∃ I f, TermAt E I (Marks i C) ∧ TermAt E f (Rules i C (Tree i C T) I) ∧
      Entails E M w (due i C T D γ I f) α := by
  obtain ⟨z,z₀,k⟩ := (decode h γ₀ w₀ d).mp p
  let b₀ := paidAt h γ₀ z₀
  refine ⟨_,_,sizeAt h z₀,namesAt h z₀,?_⟩
  intro Y L m v r v₀ e u
  let b := h.site.arrow b₀ d
  exact (h.site.pull r).arrive (b₀.pull r) (d.pull r) v₀
    (b.move r (w₀.pull r) v₀ e (k.pull r)) u

end Annotated.Layered.Ground.Width.SameLevel.Roster

end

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
variable {K₁ N : Family X}

section
/-! Choose a width code separately at each input. Each constituent of the dependent
union of lists can be read back at the original site. -/
def value (i : Nat) (C T : Obj X) (K₁ N : Family X) : ((X × Term) × Term) → Term :=
  call (sizes i C K₁ ∘ Prod.fst) (valueType (Tree i C T)) (N ∘ Prod.fst) Prod.snd
def bundle (i : Nat) (C T I : Obj X) (K₁ N : Family X) :=
  heap i C I K₁ (Tree i C T) (value i C T K₁ N)

variable (h : Logic E i C T s₁ M D)
include h

variable (i₀ : TermAt E I (Marks i C))
  (k₀ : TermAt (slotsAt h.syntaxAt.content i₀).bind K₁ (Marks i (C ∘ Prod.fst)))
  (n₀ : TermAt (slotsAt h.syntaxAt.content i₀).bind N
    (Rules i (C ∘ Prod.fst) ((Tree i C T) ∘ Prod.fst) K₁))
include i₀ k₀ n₀

theorem valueAt :
    TermAt (sizesAt h.syntaxAt.content i₀ k₀).bind (value i C T K₁ N)
      (valueType (Tree i C T)) :=
  let t := slotsAt h.syntaxAt.content i₀
  let p := sizesAt h.syntaxAt.content i₀ k₀
  use (p.wk p.drop) ((tree h).wk (t.drop.comp p.drop)) (n₀.pull p.drop) p.var

theorem bundleAt : TermAt E (bundle i C T I K₁ N)
    (Rules i C (Tree i C T) (batch i C I K₁)) :=
  heapAt h.syntaxAt.content i₀ k₀ (tree h) (valueAt h i₀ k₀ n₀)

omit [WithTrees]
  k₀ in
theorem restrictAt (r : Arrow L E m) :
    TermAt (slotsAt (h.syntaxAt.content.wk r) (i₀.pull r)).bind (rebase N m)
      (Rules i ((C ∘ m) ∘ Prod.fst) ((Tree i C T) ∘ m ∘ Prod.fst) (rebase K₁ m)) :=
  n₀.pull (r.pair (slotsAt h.syntaxAt.content i₀))

open Annotated.Layered.Tableau (Coin)
theorem bundleEq (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C K₁) a))
    (z₀ : TermAt E z (Slots i C (batch i C I K₁)))
    (e : EqAt E (root i C (batch i C I K₁) z) (address i C I K₁ a b) (Bin C)) :
    Coin E i (Tree i C T) (call (Slots i C (batch i C I K₁)) (Tree i C T)
      (bundle i C T I K₁ N) z)
      (call (Slots i C (fill K₁ a)) (Tree i C T) (fill N a) b) :=
  heapEq h.syntaxAt.content i₀ k₀ (tree h) (valueAt h i₀ k₀ n₀) p q z₀ e

end

section
/-! From satisfaction of the combined list recover the entry for any specified
original input. -/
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
  let c := q.syntaxAt.content
  obtain ⟨z,z₀,y⟩ := indexAt c u d₀ a₀ b₀
  let path := bundleEq q u d₀ f₀ a₀ b₀ z₀ y
  let name := tree q
  let x₁ := use (slotsAt c (batchAt c u d₀)) name (bundleAt q u d₀ f₀) z₀
  let x₂ := use (slotsAt c (d₀.pull (a₀.insert (slotsAt c u)))) name
    (f₀.pull (a₀.insert (slotsAt c u))) b₀
  let s := name.drop
  let v₁ := inspect (q.pull s) ((γ₀.pull r).pull s) name.var
  let d := (q.fixed s v₁).typed.use ((w₀.pull r).pull s)
  exact path.lift name x₁ x₂ d ((k.pull r).apply (w₀.pull r) (l.pull r) z₀)

end

end

section
/-! A uniform inclusion law permits several replies to a single open branch. -/
omit [Book] [Recipes] [WithTrees] [WithComputation] [Low i] in
theorem batchPull (i : Nat) (C I : Obj X) (P : Family X) (m : Y → X) :
    batch i C I P ∘ m = batch i (C ∘ m) (I ∘ m) (rebase P m) := rfl

omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem bundlePull (i : Nat) (C T I : Obj X) (P Q : Family X) (m : Y → X) :
    bundle i C T I P Q ∘ m = bundle i (C ∘ m) (T ∘ m) (I ∘ m) (rebase P m) (rebase Q m) := rfl

end

section
variable (h : Logic E i C T s₁ M D)
include h

section
/-! A uniform inclusion law permits several replies to a single open branch. -/
theorem collected {U₁ N : Family X} (i₀ : TermAt E I (Marks i C))
    (u : TermAt (slotsAt h.syntaxAt.content i₀).bind U₁ (Marks i (C ∘ Prod.fst)))
    (n : TermAt (slotsAt h.syntaxAt.content i₀).bind N
      (Rules i (C ∘ Prod.fst) ((Tree i C T) ∘ Prod.fst) U₁)) :
    ∃ I' f', TermAt E I' (Marks i C) ∧ TermAt E f' (Rules i C (Tree i C T) I') ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {γ w a : Obj Y}, Arrow L E m →
        TermAt L γ (line (Tree i (C ∘ m) (T ∘ m)) (T ∘ m)) →
        Here L (M.to m) w → Has L (due i (C ∘ m) (T ∘ m) (D ∘ m) γ (I' ∘ m) (f' ∘ m)) w →
        TermAt L a ((Slots i C I) ∘ m) →
        Has L (due i (C ∘ m) (T ∘ m) (D ∘ m) γ (fill (rebase U₁ m) a) (fill (rebase N m) a)) w := by
  refine ⟨_,_,batchAt h.syntaxAt.content i₀ u,bundleAt h i₀ u n,?_⟩
  intro Y L m γ w a r γ₀ w₀ p b₀
  let b := batchPull i C I U₁ m
  let g := bundlePull i C T I U₁ N m
  let e := congr (congrArg (fun x y => Has L (due i (C ∘ m) (T ∘ m) (D ∘ m) γ x y) w) b) g
  exact retrieve (h.pull r) (i₀.pull r) (takeRow h.syntaxAt.content i₀ u r)
    (restrictAt h i₀ n r) γ₀ w₀ (e.mp p) b₀

end

section
/-! A uniform inclusion law permits several replies to a single open branch. -/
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
  obtain ⟨I',f',j₀,g₀,k⟩ := collected h i₀ u n
  refine ⟨_,_,j₀,g₀,?_⟩
  intro Y L m γ w a r γ₀ w₀ p b₀
  exact k r γ₀ w₀ p b₀

end

end

section
/-! A cover of the input type by a width with a section suffices to combine the whole
open family. -/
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
  let e : TermAt l.bind (feed P P₀) (Menu i (C ∘ Prod.fst) (T ∘ Prod.fst)) :=
    l₀.pull (insertOver l.drop a₀ p.value)
  obtain ⟨J,F,j₀,F₀,k⟩ := over h i₀ e
  refine ⟨_,_,j₀,F₀,?_⟩
  intro Y L m γ w x r g₀ w₀ u x₀
  let y := p.give r x₀
  let j' := (a₀.wk r)
  let a := p.recover r x₀
  have t : EqAt L (fill (rebase (feed P P₀) m) (plug Q₀ m x)) (plug P m x)
      (Menu i (C ∘ m) (T ∘ m)) := sameBody j' ((roster (h.pull r)).wk j'.drop) (l₀.pull (r.pair a₀)) a.first a.second a
  have v := k r g₀ w₀ u y
  exact (atEq (h.pull r) g₀ t w₀).mp v

end

section
/-! Use both lists simultaneously. The Boolean selects between lists that have already
been formed, without selecting types in the same universe. -/
abbrev CanPair (E : Base X) (i : Nat) [Low i] (C : Obj X) :=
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
/-! Transport satisfaction of a fixed list and combine two such witnesses at the same
site. -/
variable (h : Logic E i C T s₁ M D)
include h
variable (γ₀ : TermAt E γ (line (Tree i C T) T))
include γ₀
variable (w₀ : Here E M w) (d : Fixed E M i α)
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

theorem through (e : Fixed E M i β) (a₀ : Paid E i C T D M γ w α)
    (p : Entails E M w α β) : Paid E i C T D M γ w β := by
  obtain ⟨I',f',i₀,f₀,g⟩ := splitPay h γ₀ w₀ d a₀
  exact pay h γ₀ w₀ e i₀ f₀ (fun r v₀ e₀ u₀ => p r v₀ e₀ (g r v₀ e₀ u₀))

theorem throughTwo (c₁ : CanPair E i C) (e : Fixed E M i β)
    (l : Fixed E M i θ) (a₀ : Paid E i C T D M γ w α) (b₀ : Paid E i C T D M γ w β)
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

end Annotated.Layered.Ground.Width.SameLevel.Roster
