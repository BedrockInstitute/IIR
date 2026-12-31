module

public import IIR.LeastHeight.Formulae
public import IIR.LeastHeight.Operations

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3000
set_option maxHeartbeats 640000
namespace Annotated.Layered.Ground.Width
open Annotated.Write hiding U
open Annotated.Layered.StableTest.Width (Bin bin join half halfAt joinAt sectionEq constCase constCaseAt constCaseEq)
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo (Able)
open Annotated.Layered.Tableau (Coin)
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J x y : Obj X} {i j k l : Nat}

section
variable {D : Family X} {R : Row X}

def unload (i : Nat) (C I : Obj X) (D : Family X) (R : Row X) (z : Obj X) :=
  useAt R (id1 i C I D z) (id2 i C I D z)

def heap (i : Nat) (C I : Obj X) (D : Family X) (A : Obj X) (R : Row X) :=
  funOf (Slots i C (batch i C I D)) A
    (unload i (C ∘ Prod.fst) (I ∘ Prod.fst) (rebase D Prod.fst)
      (fun r => R ((r.1.1.1,r.1.2),r.2)) Prod.snd)

variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include c₀ i₀ d₀

theorem takeRow (h : Arrow L E m) :
    TermAt (slotsAt (c₀.wk h) (i₀.pull h)).bind (rebase D m) (Marks i ((C ∘ m) ∘ Prod.fst)) :=
  d₀.pull (h.pair (slotsAt c₀ i₀))

abbrev valueType (A : Obj X) : Row X := fun x => A x.1.1

variable (a₀ : Form E A j)
  (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType A))
include a₀ r₀

omit a₀ in
theorem takeAt {z : Obj Y} (h : Arrow L E m) (l : TermAt L z ((Slots i C (batch i C I D)) ∘ m)) :
    TermAt L (unload i (C ∘ m) (I ∘ m) (rebase D m)
      (fun r => R ((m r.1.1,r.1.2),r.2)) z) (A ∘ m) := by
  let u := takeRow c₀ i₀ d₀ h
  let e := id1At (c₀.wk h) (i₀.pull h) u l
  let t := id2At (c₀.wk h) (i₀.pull h) u l
  let s := slotsAt c₀ i₀
  let p := insertOver h s e
  exact r₀.pull (insertOver p (sizesAt c₀ i₀ d₀) t)

theorem heapAt :
    TermAt E (heap i C I D A R) (fun q => Slots i C (batch i C I D) q ⟶ A q) := by
  let s := slotsAt c₀ (batchAt c₀ i₀ d₀)
  exact funLam s a₀ (takeAt c₀ i₀ d₀ r₀ s.drop s.var)

end

section
/-! Read from any two witnesses for the same centre. The expression
remains typed even before the proofs come from a decoded gate. -/
variable {D : Family X} {R : Row X}
variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include c₀ i₀ d₀

def output (i : Nat) (C I : Obj X) (D : Family X) (R : Row X) (z t : Obj X) :=
  useAt R (outerAt i C I (column i C I D) z t) (innerAt i C I (column i C I D) z t)
def labels (i : Nat) (C I : Obj X) (D : Family X) (z : Obj X) :=
  bits i C I (column i C I D) z

theorem labelsAt (h : TermAt E z (Bin C)) : Form E (labels i C I D z) 0 :=
  bitsAt c₀ i₀ (columnAt c₀ i₀ d₀) h

variable (a₀ : Form E A j)
  (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType A))
include a₀ r₀

omit a₀ in
theorem outputAt {w u : Obj Y} (h : Arrow L E m) (l : TermAt L w (Bin (C ∘ m)))
    (v₀ : TermAt L u (labels i (C ∘ m) (I ∘ m) (rebase D m) w)) :
    TermAt L (output i (C ∘ m) (I ∘ m) (rebase D m)
      (fun r => R ((m r.1.1,r.1.2),r.2)) w u) (A ∘ m) := by
  let d := takeRow c₀ i₀ d₀ h
  let z := columnAt (c₀.wk h) (i₀.pull h) d
  let p := older (c₀.wk h) (i₀.pull h) z l v₀
  let q := newer (c₀.wk h) (i₀.pull h) z l v₀
  let g := insertOver h (slotsAt c₀ i₀) p
  exact r₀.pull (insertOver g (sizesAt c₀ i₀ d₀) (q.conv (indexEq (c₀.wk h) (i₀.pull h) d p)))

theorem outputShift (e : EqAt E x y (Bin C)) (p : TermAt E t (labels i C I D x)) :
    EqAt E (output i C I D R x t) (output i C I D R y t) A := by
  let k := bin c₀
  let r := k.drop
  let d := labelsAt (c₀.wk r) (i₀.pull r) (takeRow c₀ i₀ d₀ r) k.var
  let g := r.comp d.drop
  let u := p.conv (sameFill k d e.first e.second e)
  exact togetherBody k d e.first e.second e p u p.same (a₀.wk g)
    (outputAt c₀ i₀ d₀ r₀ g (k.var.pull d.drop) d.var)

theorem outputPath [Fits j] (w : TermAt E x (Bin C))
    (p : TermAt E t (labels i C I D x)) (q : TermAt E u (labels i C I D x))
    (e : Coin E 0 (labels i C I D x) t u) :
    Coin E j A (output i C I D R x t) (output i C I D R x u) := by
  let h := labelsAt c₀ i₀ d₀ w
  let r := outputAt c₀ i₀ d₀ r₀ (GeneralIIR.Tight.Section.Arrow.refl E) w p
  let f := outputAt c₀ i₀ d₀ r₀ h.drop (w.pull h.drop) h.var
  exact e.lift h p q (idForm (a₀.wk h.drop) (r.pull h.drop) f) (Coin.refl a₀ r)

end

section
/-! The same address witnesses both the centre equation and the result
path. Only the last step transports along an object-language identity. -/
variable {D : Family X} {R : Row X}
variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include c₀ i₀ d₀
variable (a₀ : Form E A j)
  (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType A))
include a₀ r₀
variable (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C D) a))
include p q

theorem outputBeta :
    EqAt E (output i C I D R (address i C I D a b)
      (mix i C I (column i C I D) a b)) (useAt R a b) A := by
  let l := slotsAt c₀ i₀
  let h := sizesAt c₀ i₀ d₀
  let J₀ := columnAt c₀ i₀ d₀
  let b₀ := q.conv (indexEq c₀ i₀ d₀ p).rev
  let x := visibleOuter c₀ i₀ J₀ p b₀
  let y := (visibleInner c₀ i₀ J₀ p b₀).conv (indexEq c₀ i₀ d₀ p)
  let t := sameFill l h x.first p x
  let v := y.conv t.rev
  exact togetherBody l h x.first p x v.first q v
    (a₀.wk (l.drop.comp h.drop)) r₀

variable (z₀ : TermAt E z (Slots i C (batch i C I D)))
  (e : EqAt E (root i C (batch i C I D) z) (address i C I D a b) (Bin C))
include z₀ e

omit p q a₀ r₀ in
theorem addressKeys :
    TermAt E (unpack i C I (column i C I D) z) (labels i C I D (address i C I D a b)) := by
  let k := bin c₀
  let h := labelsAt (c₀.wk k.drop) (i₀.pull k.drop) (takeRow c₀ i₀ d₀ k.drop) k.var
  let r := unpackAt c₀ i₀ (columnAt c₀ i₀ d₀) z₀
  exact r.conv (sameFill k h e.first e.second e)

omit p q in
theorem fromRoot :
    EqAt E (call (Slots i C (batch i C I D)) A (heap i C I D A R) z)
      (output i C I D R (address i C I D a b) (unpack i C I (column i C I D) z)) A := by
  let s := slotsAt c₀ (batchAt c₀ i₀ d₀)
  let r := takeAt c₀ i₀ d₀ r₀ s.drop s.var
  let h := unpackAt c₀ i₀ (columnAt c₀ i₀ d₀) z₀
  exact (beta s (a₀.wk s.drop) r z₀).thenEq (outputShift c₀ i₀ d₀ a₀ r₀ e h)

theorem heapEq [Fits j] :
    Coin E j A (call (Slots i C (batch i C I D)) A (heap i C I D A R) z)
      (useAt R a b) := by
  let J₀ := columnAt c₀ i₀ d₀
  let b₀ := q.conv (indexEq c₀ i₀ d₀ p).rev
  let u := addressKeys c₀ i₀ d₀ z₀ e
  let v := mixAt c₀ i₀ J₀ p b₀
  let same := visibleAt c₀ i₀ J₀ p b₀ u
  let path := outputPath c₀ i₀ d₀ a₀ r₀ e.second u v same
  let l := fromRoot c₀ i₀ d₀ a₀ r₀ z₀ e
  let r := outputBeta c₀ i₀ d₀ a₀ r₀ p q
  exact ((Coin.ofEq a₀ l.first l).trans path a₀ l.first l.second r.first).trans
    (Coin.ofEq a₀ r.first r) a₀ l.first r.first r.second

end

end Annotated.Layered.Ground.Width

end

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Width
variable {C T I J R f g h u v r w q : Obj X} {p₀ q₀ : Family X}
namespace Pool
def marks (i : Nat) (C I J : Obj X) (p : Family X) : Family X :=
  sel i (C ∘ Prod.fst) (I ∘ Prod.fst) (J ∘ Prod.fst) p

def union (i : Nat) (C I J R : Obj X) (p : Family X) :=
  batch i C R (marks i C I J p)

def reads (i : Nat) (C I J T f g : Obj X) (p : Family X) : Script.Row X :=
  take i (C ∘ Prod.fst ∘ Prod.fst) (I ∘ Prod.fst ∘ Prod.fst) (J ∘ Prod.fst ∘ Prod.fst)
    (T ∘ Prod.fst ∘ Prod.fst) (f ∘ Prod.fst ∘ Prod.fst) (g ∘ Prod.fst ∘ Prod.fst)
    (p ∘ Prod.fst) Prod.snd

def merge (i : Nat) (C I J R T f g : Obj X) (p : Family X) :=
  heap i C R (marks i C I J p) T (reads i C I J T f g p)

variable [WithComputation] [Low i]
  (c : Form E C i) (a₀ : TermAt E I (Marks i C)) (b₀ : TermAt E J (Marks i C))
include c a₀ b₀
variable (r₀ : TermAt E R (Marks i C)) (sp : Split (slotsAt c r₀) (bit E) p₀ q₀)
include r₀ sp

theorem atMarks : TermAt (slotsAt c r₀).bind (marks i C I J p₀) (Marks i (C ∘ Prod.fst)) :=
  let a := slotsAt c r₀
  selects (c.wk a.drop) (a₀.pull a.drop) (b₀.pull a.drop) sp.value

theorem unionAt : TermAt E (union i C I J R p₀) (Marks i C) :=
  batchAt c r₀ (atMarks c a₀ b₀ r₀ sp)

theorem overSide (k : Bool) (t₀ : TermAt E x (Slots i C (if k then I else J))) :
    TermAt E x (fill (sizes i C (marks i C I J p₀)) (fill q₀ (yesNo k))) :=
  t₀.conv (sizeEq c a₀ b₀ k (sp.recover (.refl E) (bitYN E k))).rev

variable (d : Form E T i)
  (f₀ : TermAt E f (line (Slots i C I) T)) (g₀ : TermAt E g (line (Slots i C J) T))
include d f₀ g₀

theorem readsAt :
    TermAt (sizesAt c r₀ (atMarks c a₀ b₀ r₀ sp)).bind (reads i C I J T f g p₀) (valueType T) :=
  let v := sizesAt c r₀ (atMarks c a₀ b₀ r₀ sp)
  let z := (slotsAt c r₀).drop.comp v.drop
  applyAt (c.wk z) (a₀.pull z) (b₀.pull z) (d.wk z) (f₀.pull z) (g₀.pull z)
    (sp.value.pull v.drop) v.var

theorem mergeAt : TermAt E (merge i C I J R T f g p₀) (line (Slots i C (union i C I J R p₀)) T) :=
  heapAt c r₀ (atMarks c a₀ b₀ r₀ sp) d (readsAt c a₀ b₀ r₀ sp d f₀ g₀)

theorem emitEq (k : Bool) (t₀ : TermAt E x (Slots i C (if k then I else J)))
    (q : EqAt E (call (Slots i C (if k then I else J)) T (if k then f else g) x) t T) :
    ∃ z, TermAt E z (Slots i C (union i C I J R p₀)) ∧
      Coin E i T (call (Slots i C (union i C I J R p₀)) T (merge i C I J R T f g p₀) z) t := by
  let h := atMarks c a₀ b₀ r₀ sp
  let p := sp.give (.refl E) (bitYN E k)
  let v := overSide c a₀ b₀ r₀ sp k t₀
  obtain ⟨z,a,e⟩ := indexAt c r₀ h p v
  let l : Coin E i _ _ _ := heapEq c r₀ h d (readsAt c a₀ b₀ r₀ sp d f₀ g₀) p v a e
  let r := (takeEq c a₀ b₀ d f₀ g₀ k (sp.recover (.refl E) (bitYN E k)) t₀).thenEq q
  let u := use (slotsAt c (unionAt c a₀ b₀ r₀ sp)) d (mergeAt c a₀ b₀ r₀ sp d f₀ g₀) a
  exact ⟨z,a,l.trans (Coin.ofEq d r.first r) d u r.first r.second⟩
end Pool

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Width
variable {C T I J R f g h u v r w q : Obj X} {p₀ q₀ : Family X}
namespace Pool
variable [WithComputation] [Low i]
  (c : Form E C i) (a₀ : TermAt E I (Marks i C)) (b₀ : TermAt E J (Marks i C))
include c a₀ b₀
variable (r₀ : TermAt E R (Marks i C)) (sp : Split (slotsAt c r₀) (bit E) p₀ q₀)
include r₀ sp
variable (d : Form E T i)
  (f₀ : TermAt E f (line (Slots i C I) T)) (g₀ : TermAt E g (line (Slots i C J) T))
include d f₀ g₀

theorem combined {F : Test X} (s : Test.Real E i T F)
    (left₀ : Filled E i C I T f F) (right₀ : Filled E i C J T g F)
    (x₀ : TermAt E x (Slots i C (union i C I J R p₀))) :
    F.here E (call (Slots i C (union i C I J R p₀)) T (merge i C I J R T f g p₀) x) := by
  let z := atMarks c a₀ b₀ r₀ sp
  let w := slotsAt c (unionAt c a₀ b₀ r₀ sp)
  let e := id1At c r₀ z x₀
  let t := id2At c r₀ z x₀
  let b := sp.take (.refl E) e
  let h₀ := takeAt c r₀ z (readsAt c a₀ b₀ r₀ sp d f₀ g₀) w.drop w.var
  let k := beta w (d.wk w.drop) h₀ x₀
  exact s.transport d k.second k.first (Coin.ofEq d k.second k.rev)
    (takeWith c a₀ b₀ d f₀ g₀ s left₀ right₀ b t)

theorem mergeFilled {F : Test X} (s : Test.Real E i T F)
    (left₀ : Filled E i C I T f F) (right₀ : Filled E i C J T g F) :
    Filled E i C (union i C I J R p₀) T (merge i C I J R T f g p₀) F := by
  intro Y L m x r x₀
  exact combined (c.wk r) (a₀.pull r) (b₀.pull r) (r₀.pull r) (sp.pull r)
    (d.wk r) (f₀.pull r) (g₀.pull r) (s.pull r) (fun e => left₀ (r.comp e))
    (fun e => right₀ (r.comp e)) x₀

end Pool

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Ground.Width (Marks Slots marksAt slotsAt Split)
variable {C T I J R f g u v w q : Obj X} {p₀ q₀ : Family X}
variable {F G : Test X} {s : Rule X}

namespace Hull
open Pool
variable [WithComputation] [Low i]

theorem together (p : Hull E i C T s F) (b : BaseWidth E i C)
    (d : Form E T i) (t₀ : TermAt E t T)
    (x₀ : TermAt E x T) (h : F.here E x)
    {k : Family X} (v : TermAt E I (Marks i C))
    (r : TermAt (slotsAt b.carrier v).bind k (T ∘ Prod.fst))
    (w : F.run (slotsAt b.carrier v).bind Prod.fst k)
    (z : ∀ {G : Test X}, Test.Real E i T G → G.here E x →
      G.run (slotsAt b.carrier v).bind Prod.fst k → (s.act id G).here E t) : F.here E t := by
  let c := b.carrier
  obtain ⟨R,_,_,a₀,sp⟩ := b.signals
  let j₀ := slotsAt c a₀
  let e := slotsAt c v
  let u₀ := unionAt c a₀ v a₀ sp
  let f₀ := repeatAt j₀ d x₀
  let g₀ := funLam e d r
  let q := mergeAt c a₀ v a₀ sp d f₀ g₀
  refine p.supply (.refl E) u₀ q t₀
    (mergeFilled c a₀ v a₀ sp d f₀ g₀ p.real (repeats c a₀ d x₀ p.real h)
      (fillAt c d v r p.real w)) (z (realImage c d u₀ q) ?_ ?_)
  · let p₁ := sp.give (.refl E) (trueBit E)
    exact emitEq c a₀ v a₀ sp d f₀ g₀ true p₁ (repeatEq j₀ d x₀ p₁)
  · let l₁ := e.drop
    let u := c.wk l₁
    let a₁ := a₀.pull l₁
    let b₁ := v.pull l₁
    let r₁ := sp.pull l₁
    let t₁ := TermAt.pull (w := fun z : (X × Word) × Word => (z.1.1,z.2)) r (l₁.pair e)
    let h₁ := e.wk l₁
    let q₂ := emitEq (t := k) (x := Prod.snd) u a₁ b₁ a₁ r₁ (d.wk l₁) (f₀.pull l₁) (g₀.pull l₁) false e.var
      (beta h₁ ((d.wk l₁).wk h₁.drop) t₁ e.var)
    exact q₂

end Hull

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.Ground.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X}
variable {s : Inference X} {H : Test X} [WithComputation] [Low i]
namespace System
variable (h : System E i C M T s H)
include h
variable (p₀ : Opened E M T p)
include p₀

theorem plusPremise (a₀ : Opened E M T r) (a : Derives E i M T H r)
    (v : TermAt E I (Marks i C)) {w : Desk (X × Word)}
    (r₀ : Opened (slotsAt h.source.carrier v).bind (M.to Prod.fst) (T ∘ Prod.fst) w)
    (y : Derives (slotsAt h.source.carrier v).bind i (M.to Prod.fst) (T ∘ Prod.fst) (H.to Prod.fst) w)
    (z : ∀ {G : Claim X}, Claim.Real E i M T G → G.here E r →
      G.run (slotsAt h.source.carrier v).bind Prod.fst w → (s.act id G).here E p) :
    Derives E i M T H p := by
  let b := slotsAt h.source.carrier v
  refine h.hull.together h.source h.board.space (h.board.write p₀) (h.board.write a₀) a
    v ((h.board.pull b.drop).write r₀) y ?_
  intro K k l l'
  exact (h.board.agree (h.regular.real (.refl E) (Claim.observe h.board k)) p₀).mpr
    (z (Claim.observe h.board k) l l')
end System

end Annotated.Layered.Ground.Tableau
