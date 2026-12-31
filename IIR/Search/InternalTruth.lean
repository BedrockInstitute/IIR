module

public import IIR.Search.Negation

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}
open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.StableTest.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Deep i]
variable [Recipes] [WithTrees]

section
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
open Annotated.Layered.Mahlo.VTree (hi)

namespace Alphabet
variable (U₀ : Alphabet X)
def spelling (i : Nat) :=
  funOf U₀.A (U₀.Formulas i) ((U₀.to Prod.fst).atom i Prod.snd)
def inscription (i : Nat) (a : Obj X) :=
  call U₀.A (U₀.Formulas i) (U₀.spelling i) a
def archive (i : Nat) (D : Grid X) := hi D U₀.A (U₀.Formulas i) (U₀.spelling i)
end Alphabet
namespace Language
variable (h : Language E i U₀) [BottomRoom]
include h
theorem spelling : TermAt E (U₀.spelling i) (line U₀.A (U₀.Formulas i)) :=
  funLam h.atoms.size h.formulas ((h.pull h.atoms.size.drop).atom h.atoms.size.var)
theorem inscription (a₀ : TermAt E a U₀.A) :
    EqAt E (U₀.inscription i a) (U₀.atom i a) (U₀.Formulas i) :=
  beta h.atoms.size (h.formulas.wk h.atoms.size.drop)
    ((h.pull h.atoms.size.drop).atom h.atoms.size.var) a₀
end Language

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]
open Annotated.Layered.Mahlo.Place (right)
variable {k k₁ k₂ : Bool} {b c : Obj X}

omit [BottomRoom] in
theorem changeSign (p₀ : U₀.live i E p) (e : EqAt E x y (U₀.Formulas i)) (k : Bool)
    (u : U₀.done i E H (U₀.add i p k x)) : U₀.done i E H (U₀.add i p k y) := by
  let a := h.lang.formulas
  let G : Test X :=
    ⟨fun L m t => (U₀.to m).done i L (H.to m) ((U₀.to m).add i (p.to m) k t)⟩
  have g : Test.Real E (i+1) (U₀.Formulas i) G := by
    intro Y L m t f t₀
    have v := h.real f ((h.lang.board.pull f).extend (p₀.pull f) k t₀)
    cases k <;> exact v
  exact Test.Real.transport (F := G) g a e.first e.second (Coin.ofEq a e.first e) u

omit [BottomRoom] in
theorem sameSign (p₀ : U₀.live i E p) (e : EqAt E x y (U₀.Formulas i)) (k : Bool) :
    U₀.done i E H (U₀.add i p k x) ↔ U₀.done i E H (U₀.add i p k y) :=
  ⟨h.changeSign p₀ e k,h.changeSign p₀ e.rev k⟩

end Certified

section
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
variable [BottomRoom]

theorem quoted (a₀ : TermAt E a U₀.A) (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w ↔
      U₀.assumes i E H (U₀.table i w) true a :=
  let e := s.proof.lang.inscription a₀
  (s.truth e.first w₀).trans (s.proof.sameSign (s.allowed w₀) e false)

theorem denied (a₀ : TermAt E a U₀.A) (w₀ : U₀.valid i E w) :
    Has E (Mahlo.Place.no (R.place i U₀) (right (U₀.archive i R.deck) a)) w ↔
      U₀.assumes i E H (U₀.table i w) false a :=
  let e := s.proof.lang.inscription a₀
  (s.denial e.first w₀).trans (s.proof.sameSign (s.allowed w₀) e true)

theorem library : Batch E (R.place i U₀) (i+1) (i+1) U₀.A (U₀.archive i R.deck) :=
  alongFamily s.batch s.proof.lang.atoms.size s.proof.lang.spelling

end Shows

end

end Annotated.Layered.Tableau

end

section
set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

section
/-! Pull the previous width back along the projection of the new base onto the old
one, keeping the dependency of the small fibres. -/
variable [Recipes]
namespace Next
open Width.Rise (core coreAt base baseAt readA insertA toA readB insertB toB)
variable [WithTrees] [WithComputation] [Deep i]

def carrier (i : Nat) (B F : Obj X) := core i (Tree i B F) (Bin B)

def cut (i : Nat) (B F : Obj X) := readB i (Tree i B F) (Bin B)

def dilation (i : Nat) (B F x : Obj X) : Dilate X :=
  let I := mark i (B ∘ Prod.fst) (F ∘ Prod.fst) Prod.snd
  let C := carrier i B F ∘ Prod.fst
  let P := rebase (cut i B F) Prod.fst
  let S := rebase (insertB i (Tree i B F) (Bin B) x) Prod.fst
  ⟨shiftCode i C (B ∘ Prod.fst) I P,clipRow i C (B ∘ Prod.fst) I P,
    backRow i C (B ∘ Prod.fst) I P S⟩

variable (b₀ : Form E B (i+1)) (f₁ : Form E F (i+1))
  (x₀ : TermAt E x (Tree i B F))
include b₀ f₁

theorem carrierAt : Form E (carrier i B F) (i+1) :=
  coreAt (treeAt b₀ f₁) (bin b₀)

include x₀
theorem design : Design E i (Label i B F) (arity i B F) (carrier i B F) (dilation i B F x) := by
  let a := system b₀ f₁
  let u := a.base.drop
  let h := b₀.wk u
  let k := f₁.wk u
  let e := markAt h k a.base.var
  let r := (toB (treeAt b₀ f₁) (bin b₀) x₀).pull u
  let c := (carrierAt b₀ f₁).wk u
  let q := refit c h r e
  exact ⟨a,carrierAt b₀ f₁,shiftAt c h r e,
    changeTarget (slotsAt h e) ((a.pull u).field a.base.var) (widthEq h k a.base.var).rev q⟩

end Next

end

section
/-! For the entire old domain and for each old width, supply a new label and a
projection back to the old input type with a section. -/
variable [Deep i]

def Spans (E : Base X) (i : Nat) [Deep i] (C A : Obj X) (j : Nat) : Prop :=
  ∃ (I : Obj X) (P Q : Family X) (c₀ : Form E C (i+1)) (a₀ : Form E A j)
    (u₀ : TermAt E I (Marks i C)), Split (slotsAt c₀ u₀) a₀ P Q

theorem Spans.pull (h : Spans E i C A j) (r : Arrow L E m) :
    Spans L i (C ∘ m) (A ∘ m) j := by
  obtain ⟨_,_,_,c₀,a₀,u₀,s⟩ := h
  exact ⟨_,_,_,c₀.wk r,a₀.wk r,u₀.pull r,s.pull r⟩

theorem Spans.small (c₀ : Form E C (i+1)) (s : TermAt E c (Bin C)) (a₀ : Form E A i) :
    Spans E i C A i :=
  ⟨_,_,_,c₀,a₀,allAt c₀ a₀,Width.small c₀ a₀ s⟩

variable [Recipes] [WithTrees] [WithComputation]
open Width.Rise

theorem Initial.whole (f₁ : Form E F (i+1)) :
    Spans E i (Initial.carrier i F) (Mahlo.VTree.Name i F) (i+1) :=
  let q := Initial.carrierAt f₁
  ⟨_,_,_,q,Mahlo.VTree.names f₁,alwaysAt q,
    (extract q).chain (toA (Mahlo.VTree.names f₁) (Annotated.Layered.Script.one E (i+1)) (sole E (i+1)))⟩

theorem Initial.branch (f₁ : Form E F (i+1)) (h : TermAt E x (Mahlo.VTree.Name i F))
    (a₀ : Form E A i) :
    Spans E i (Initial.carrier i F) A i :=
  Spans.small (Initial.carrierAt f₁) (Initial.pointAt f₁ h) a₀

theorem Next.whole (b₁ : Form E B (i+1)) (f₁ : Form E F (i+1))
    (e : TermAt E c (Bin B)) :
    Spans E i (Next.carrier i B F) (Tree i B F) (i+1) :=
  let q := Next.carrierAt b₁ f₁
  ⟨_,_,_,q,treeAt b₁ f₁,alwaysAt q,(extract q).chain (toA (treeAt b₁ f₁) (bin b₁) e)⟩

theorem Next.rise (b₁ : Form E B (i+1)) (f₁ : Form E F (i+1))
    (h : TermAt E x (Tree i B F)) (u : TermAt E I (Marks i B)) :
    Spans E i (Next.carrier i B F) (Slots i B I) (i+1) :=
  let q := Next.carrierAt b₁ f₁
  let s := toB (treeAt b₁ f₁) (bin b₁) h
  ⟨_,_,_,q,slotsAt b₁ u,shiftAt q b₁ s u,refit q b₁ s u⟩

end

end Annotated.Layered.StableTest.Width.SameLevel

end

section
/-! The request to the proof-search construction. Equations are
conditional on their full open interpretation in the old room. -/
set_option maxHeartbeats 440000
set_option maxRecDepth 3800
namespace Annotated.Layered.StableTest.Width.SameLevel.Citation
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {i j : Nat} {A C T a b c e f I x y z w : Obj X}
variable {M N : Room X} {G D : Grid X} {s : Ops X}

abbrev Everywhere (E : Base X) (M : Room X) (α : Mahlo.Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (M.to m) w → Has L (α ∘ m) w
abbrev Coincide (E : Base X) (M : Room X) (α β : Mahlo.Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (M.to m) w → (Has L (α ∘ m) w ↔ Has L (β ∘ m) w)

abbrev Atom (G : Grid X) (a : Obj X) := Mahlo.Place.right G a

structure Letters (E : Base X) (M : Room X) (i : Nat) (A : Obj X) (G : Grid X) : Prop where
  source : Site E (i+1) M
  batch : Batch E M (i+1) (i+1) A G
  yes : ∃ a, TermAt E a A ∧ Everywhere E M (Atom G a)
  empty : ∃ a, TermAt E a A ∧ Coincide E M (Atom G a) M.stop

structure Equations (E : Base X) (i : Nat) [Deep i] (C : Obj X)
    (M N : Room X) (A : Obj X) (G H : Grid X) : Prop where
  truth : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → Everywhere L (M.to m) (Atom (G ∘ m) a) →
    Everywhere L (N.to m) (Atom (H ∘ m) a)
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → TermAt L b (A ∘ m) →
    Coincide L (M.to m) (Atom (G ∘ m) a) (no (M.to m) (Atom (G ∘ m) b)) →
    Coincide L (N.to m) (Atom (H ∘ m) a) (no (N.to m) (Atom (H ∘ m) b))
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b c : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → TermAt L b (A ∘ m) → TermAt L c (A ∘ m) →
    Coincide L (M.to m) (Atom (G ∘ m) a)
      (Mahlo.Place.both (i+1) (Atom (G ∘ m) b) (Atom (G ∘ m) c)) →
    Coincide L (N.to m) (Atom (H ∘ m) a)
      (Mahlo.Place.both (i+1) (Atom (H ∘ m) b) (Atom (H ∘ m) c))
  every : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a I f : Obj Y} {j : Nat},
    Arrow L E m → TermAt L a (A ∘ m) → Form L I j → TermAt L f (line I (A ∘ m)) →
    Spans L i (C ∘ m) I j → j ≤ i+1 →
    Coincide L (M.to m) (Atom (G ∘ m) a) (gather I (hi (G ∘ m) I (A ∘ m) f)) →
    Coincide L (N.to m) (Atom (H ∘ m) a) (gather I (hi (H ∘ m) I (A ∘ m) f))

structure Handoff (E : Base X) (M N : Room X) (A : Obj X) (G H : Grid X) : Prop where
  start : ∀ {w}, Here E M w → ∃ v, Here E N v ∧ (Halt E N v → Halt E M w) ∧
    ∀ {a}, TermAt E a A → Has E (Atom G a) w → Has E (Atom H a) v

structure Extension (E : Base X) (i : Nat) [Deep i] (C : Obj X)
    (M : Room X) (A : Obj X) (G : Grid X) where
  room : Room X
  π : Mahlo.Place.Row X
  T : Obj X
  ops : Ops X
  deck : Grid X
  index : Obj X
  view : View E (i+1) (i+1) M room π
  logic : Logic E i C T ops room deck
  typed : TermAt E index (line A T)
  laws : Equations E i C M room A G (hi deck A T index)
  entry : Handoff E M room A G (hi deck A T index)

abbrev Offer (E : Base X) (i : Nat) [Deep i] (C : Obj X) (M : Room X) :=
  ∀ {A : Obj X} {G : Grid X}, Letters E M i A G → Nonempty (Extension E i C M A G)

end Annotated.Layered.StableTest.Width.SameLevel.Citation

end

set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

section
open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.StableTest.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Deep i]
variable [Recipes] [WithTrees]
open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
variable [BottomRoom]
open Annotated.Layered.StableTest.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
open Annotated.Layered.StableTest.Width.SameLevel (Spans)
open Annotated.Layered.StableTest.Width.SameLevel.Citation (Coincide Everywhere Atom)
open Annotated.Layered.Mahlo.Place (both paired)
variable {b c : Obj X}

section
theorem constant (a₀ : TermAt E a U₀.A)
    (v : Everywhere E U₀.pt (right U₀.obs a)) (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w :=
  let z := s.allowed w₀
  (s.quoted a₀ w₀).mpr (s.proof.fromOld z a₀ (v (.refl _) z.base))

theorem opposite (a₀ : TermAt E a U₀.A) (b₀ : TermAt E b U₀.A)
    (v : Coincide E U₀.pt (right U₀.obs a) (Mahlo.Place.no U₀.pt (right U₀.obs b)))
    (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w ↔
      Has E (Mahlo.Place.no (R.place i U₀) (right (U₀.archive i R.deck) b)) w := by
  let z := s.allowed w₀
  refine (s.quoted a₀ w₀).trans (Iff.trans ?_ (s.denied b₀ w₀).symm)
  exact ⟨s.proof.inferOne z a₀ true b₀ false (fun f q => (v f q).mp),
    s.proof.inferOne z b₀ false a₀ true (fun f q => (v f q).mpr)⟩

end

section
theorem joint (a₀ : TermAt E a U₀.A) (b₀ : TermAt E b U₀.A) (c₀ : TermAt E c U₀.A)
    (v : Coincide E U₀.pt (right U₀.obs a) (both (i+1) (right U₀.obs b) (right U₀.obs c)))
    (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w ↔
      Has E (both (i+1) (right (U₀.archive i R.deck) b) (right (U₀.archive i R.deck) c)) w := by
  let z := s.allowed w₀
  let B := s.proof.lang.atoms.part b₀
  let C := s.proof.lang.atoms.part c₀
  let bd := paired (s.library.part b₀) (s.library.part c₀) w₀
  refine (s.quoted a₀ w₀).trans (Iff.trans ?_
    ((bd.trans (and_congr (s.quoted b₀ w₀) (s.quoted c₀ w₀))).symm))
  constructor
  · intro u
    refine ⟨s.proof.inferOne z a₀ true b₀ true ?_ u,
      s.proof.inferOne z a₀ true c₀ true ?_ u⟩
    · intro Y L m w f q t
      exact ((paired (B.pull f) (C.pull f) q).mp ((v f q).mp t)).1
    · intro Y L m w f q t
      exact ((paired (B.pull f) (C.pull f) q).mp ((v f q).mp t)).2
  · intro u
    refine s.proof.inferTwo z b₀ true c₀ true a₀ true ?_ u.1 u.2
    intro Y L m w f q x y
    exact (v f q).mpr ((paired (B.pull f) (C.pull f) q).mpr ⟨x,y⟩)

end

end Shows

end

section
open Annotated.Layered.Mahlo.Place (Room Here Batch Grid Has right cell gather)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.StableTest.Width (Split plug)
variable {M : Room X} {D : Grid X} {I J f g w : Obj X} {π σ : Family X} {o : Nat}

section
def sample (I A f : Obj X) (π : Family X) :=
  call (I ∘ Prod.fst) (A ∘ Prod.fst) (f ∘ Prod.fst) π

def reindex (I J A f : Obj X) (π : Family X) :=
  funOf J A (sample I A f π)
theorem atEq (h : Batch E M j i A D) (w₀ : Here E M w) (e : EqAt E x y A)
    (z : Has E (right D x) w) : Has E (right D y) w :=
  Able.byEq z (sameFill h.size (h.inside w₀) e.first e.second e)

variable (I₀ : Form E I j) (J₀ : Form E J l) (d : Form E A i)
  (sp : Split J₀ I₀ π σ) (f₀ : TermAt E f (line I A))
include sp f₀ d

theorem sampleAt :
    TermAt J₀.bind (sample I A f π) (A ∘ Prod.fst) :=
  use (I₀.wk J₀.drop) (d.wk J₀.drop) (f₀.pull J₀.drop) sp.value

theorem reindexAt : TermAt E (reindex I J A f π) (line J A) :=
  funLam J₀ d (sampleAt I₀ J₀ d sp f₀)

theorem reindexEq (x₀ : TermAt E x J) :
    EqAt E (call J A (reindex I J A f π) x) (call I A f (plug π id x)) A :=
  beta J₀ (d.wk J₀.drop) (sampleAt I₀ J₀ d sp f₀) x₀

end

section
theorem gatherOver (I₀ : Form E I j) (J₀ : Form E J l)
    (sp : Split J₀ I₀ π σ) (f₀ : TermAt E f (line I A)) (h : Batch E M i o A D) (w₀ : Here E M w) :
    Has E (gather I (hi D I A f)) w ↔
      Has E (gather J (hi D J A (reindex I J A f π))) w := by
  let d := h.size
  let p := Shows.alongFamily h I₀ f₀
  let q := Shows.alongFamily h J₀ (reindexAt I₀ J₀ d sp f₀)
  constructor
  · intro v
    refine q.bring w₀ ?_
    intro Y L m x e x₀
    let z := w₀.pull e
    let u := reindexEq (I₀.wk e) (J₀.wk e) (d.wk e) (sp.pull e) (f₀.pull e) x₀
    have a := atEq (h.pull e) z u.rev ((p.pull e).apply z (Able.pull v e) (sp.take e x₀))
    exact a
  · intro v
    refine p.bring w₀ ?_
    intro Y L m x e x₀
    let z := w₀.pull e
    let t := sp.give e x₀
    let u := reindexEq (I₀.wk e) (J₀.wk e) (d.wk e) (sp.pull e) (f₀.pull e) t
    let a := atEq (h.pull e) z u ((q.pull e).apply z (Able.pull v e) t)
    exact atEq (p.pull e) z (sp.recover e x₀) a

end

end

end Annotated.Layered.Tableau
