module

public import IIR.LeastHeight.Atoms

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 4400
set_option maxHeartbeats 680000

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
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]
namespace Certified
variable (h : Certified E i U₀ H)
include h
theorem evaluate : ∃ R, Shows E i U₀ H R := by
  let b := h.lang.board
  let z := b.space
  let a := h.lang.formulas
  let p := (b.pull z.drop).read z.var
  let z' := z.wk z.drop
  let k := z.drop.comp z'.drop
  let c := b.pull k
  obtain ⟨P,hP⟩ := c.passage (p.pull z'.drop) (c.read z'.var)
  obtain ⟨Q,hQ⟩ := h.real z.drop p
  let d := z.wk a.drop
  let f := a.drop.comp d.drop
  let g := b.pull f
  obtain ⟨D,hD⟩ := h.real f (g.extend (g.read d.var) false (a.var.pull d.drop))
  let R : Evaluation X := ⟨fun q x y => P ((q,x),y),fun q x => Q (q,x),fun q x y => D ((q,x),y)⟩
  refine ⟨R,h,?_,?_,?_⟩
  · intro Y L m u v e u₀ v₀
    exact hP.pull (insertOver (insertOver e z u₀) z' v₀)
  · intro Y L m w e w₀
    exact hQ.pull (insertOver e z w₀)
  · intro Y L m t w e t₀ w₀
    exact hD.pull (insertOver (insertOver e a t₀) d w₀)
end Certified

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
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
open Annotated.Layered.Ground.Width.SameLevel (Spans)
open Annotated.Layered.Ground.Width.SameLevel.Citation (Coincide Everywhere Atom)
open Annotated.Layered.Mahlo.Place (both paired)
variable {b c : Obj X}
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
end Shows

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
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
open Annotated.Layered.Ground.Width.SameLevel (Spans)
open Annotated.Layered.Ground.Width.SameLevel.Citation (Coincide Everywhere Atom)
open Annotated.Layered.Mahlo.Place (both paired)
variable {b c : Obj X}
theorem joint (a₀ : TermAt E a U₀.A) (b₀ : TermAt E b U₀.A) (c₀ : TermAt E c U₀.A)
    (v : Coincide E U₀.pt (right U₀.obs a) (both i (right U₀.obs b) (right U₀.obs c)))
    (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w ↔
      Has E (both i (right (U₀.archive i R.deck) b) (right (U₀.archive i R.deck) c)) w := by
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
end Shows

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

open Annotated.Layered.Mahlo.Place (Room Here Batch Grid Has right cell gather)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Ground.Width (Split plug)
variable {M : Room X} {D : Grid X} {I J f g w : Obj X} {π σ : Family X} {o : Nat}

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

open Annotated.Layered.Mahlo.Place (Room Here Batch Grid Has right cell gather)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Ground.Width (Split plug)
variable {M : Room X} {D : Grid X} {I J f g w : Obj X} {π σ : Family X} {o : Nat}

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
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
open Annotated.Layered.Ground.Width.SameLevel (Spans)
open Annotated.Layered.Ground.Width.SameLevel.Citation (Coincide Everywhere Atom)
open Annotated.Layered.Mahlo.Place (both paired)
variable {b c : Obj X}
theorem wide (a₀ : TermAt E a U₀.A)
    (I₀ : Form E I j) (f₀ : TermAt E f (line I U₀.A)) (q : Spans E i U₀.C I j)
    (v : Coincide E U₀.pt (right U₀.obs a) (gather I (hi U₀.obs I U₀.A f)))
    (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w ↔
      Has E (gather I (hi (U₀.archive i R.deck) I U₀.A f)) w := by
  obtain ⟨J,π,σ,c₀,_,J₀,sp⟩ := q
  let Z := slotsAt c₀ J₀
  let b := s.proof.lang.atoms
  let g₀ := reindexAt I₀ Z b.size sp f₀
  refine (s.entire a₀ J₀ g₀ ?_ w₀).trans (gatherOver I₀ Z sp f₀ s.library w₀).symm
  intro Y L m t e t₀
  exact (v e t₀).trans
    (gatherOver (I₀.wk e) (Z.wk e) (sp.pull e) (f₀.pull e) (b.pull e) t₀)

theorem equations :
    Ground.Width.SameLevel.Citation.Equations E i U₀.C U₀.pt (R.place i U₀) U₀.A
      U₀.obs (U₀.archive i R.deck) :=
  ⟨fun f a₀ u => fun g => (s.pull (f.comp g)).constant (a₀.pull g) (fun r => u (g.comp r)),
    fun f a₀ b₀ u => fun g => (s.pull (f.comp g)).opposite (a₀.pull g) (b₀.pull g)
      (fun r => u (g.comp r)),
    fun f a₀ b₀ c₀ u => fun g => (s.pull (f.comp g)).joint (a₀.pull g) (b₀.pull g) (c₀.pull g)
      (fun r => u (g.comp r)),
    fun f a₀ k j g _ u => fun r => (s.pull (f.comp r)).wide (a₀.pull r) (k.wk r)
      (j.pull r) (g.pull r) (fun l => u (r.comp l))⟩
end Shows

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
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}
variable (c : Defined E i U₀ d)
include c
theorem readAll (w₀ : U₀.valid i E w) (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i))) :
    Has E (right R.deck (d.allOf i U₀ I f)) w ↔
      Has E (gather (Slots i U₀.C I) (hi R.deck (Slots i U₀.C I) (U₀.Formulas i) f)) w := by
  let k := slotsAt c.lang.content v₀
  let z := alongFamily s.batch k f₀
  rw [s.allRead c w₀ v₀ f₀]
  constructor
  · intro v
    refine z.bring w₀ ?_
    intro Y L m x g x₀
    let a := use (k.wk g) (c.lang.formulas.wk g) (f₀.pull g) x₀
    exact ((s.pull g).truth a (w₀.pull g)).mpr (v g x₀)
  · intro v Y L m x g x₀
    let a := use (k.wk g) (c.lang.formulas.wk g) (f₀.pull g) x₀
    exact ((s.pull g).truth a (w₀.pull g)).mp
      ((z.pull g).apply (w₀.pull g) (Able.pull v g) x₀)
end Shows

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
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
namespace Shows
variable (s : Shows E i U₀ H R)
include s
open Annotated.Layered.Ground.Width (Split plug constCase constCaseEq constCaseAt bitYN yesNo)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Mahlo.Place (gather)
variable {d : Connectives X}
theorem truthAtom (a₀ : TermAt E a U₀.A)
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
      Arrow L E m → Here L (U₀.pt.to m) w → Has L (right (U₀.obs ∘ m) (a ∘ m)) w)
    (w₀ : U₀.valid i E w) : Has E (right R.deck (U₀.atom i a)) w :=
  (s.truth (s.proof.lang.atom a₀) w₀).mpr
    (s.proof.fromOld (s.allowed w₀) a₀ (v (.refl E) (s.allowed w₀).base))

theorem logic (c : Defined E i U₀ d)
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
      Here L (U₀.pt.to m) w → Has L (right (U₀.obs ∘ m) (d.unit ∘ m)) w) :
    Ground.Width.Logic E i U₀.C (U₀.Formulas i) (d.ops i U₀) (R.place i U₀) R.deck :=
  ⟨c.syntaxAt,s.site,fun g => (s.pull g).fixed,
    fun g w₀ => (s.pull g).truthAtom (c.letter.pull g) (fun f => v (g.comp f)) w₀,
    fun g => (s.pull g).negation (c.pull g),fun g => (s.pull g).readMeet (c.pull g),
    fun g v₀ f₀ w₀ => (s.pull g).readAll (c.pull g) w₀ v₀ f₀⟩
end Shows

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
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Low i]
variable [Recipes] [WithTrees]

open Annotated.Layered.Mahlo.Place (cell right View)
variable {R : Evaluation X}
open Annotated.Layered.Ground.Width.SameLevel.Citation (Letters Offer Extension)

theorem provide (b : BaseWidth E i C) : Offer E i C M := by
  intro A G l
  let U₀ : Alphabet X := ⟨C,A,M,G⟩
  let k : Language E i U₀ := ⟨b,l.source,l.batch⟩
  obtain ⟨H,g⟩ := realize k
  obtain ⟨R,s⟩ := g.evaluate
  obtain ⟨a,a₀,v⟩ := l.yes
  obtain ⟨t,t₀,u⟩ := l.empty
  obtain ⟨I,P,Q,h₀,y⟩ := b.signals
  let d : Connectives X := ⟨a,I,P,Q⟩
  let c : Defined E i U₀ d := ⟨k,a₀,h₀,y⟩
  exact ⟨⟨R.place i U₀,U₀.project i,U₀.Formulas i,d.ops i U₀,R.deck,U₀.spelling i,
    s.view,s.logic c v,k.spelling,s.equations,s.handoff a₀ t₀ v u⟩⟩

end Annotated.Layered.Ground.Tableau

end

namespace Annotated.Layered.Script.Arithmetic.SmallPath
open Write Counting
open SetLogic (PR)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

section
/- A finite route is represented by a length and an actual stream.
   In particular its definition uses no elimination into a universe. -/
def Stream : Obj X := K (ℕᵢ ⟶ ℕᵢ)

abbrev Tape (E : Base X) (f : Obj X) := TermAt E f Stream

def get (f n : Obj X) := call (K ℕᵢ) (K ℕᵢ) f n
def shiftIn (f : Obj X) : Success X := fun x n _ => get (K (f x)) (K n) ()
def consWord (x f : Term) : Term := fn ℕᵢ ℕᵢ (fun n => recurse x (fun j _ => val ℕᵢ ℕᵢ f j) n)
def shiftWord (f : Term) : Term := fn ℕᵢ ℕᵢ (fun n => val ℕᵢ ℕᵢ f (Counting.next n))
def push (x f : Obj X) : Obj X := fun a => consWord (x a) (f a)
def tail (f : Obj X) : Obj X := fun a => shiftWord (f a)

theorem streamAt (E : Base X) : Form E Stream 0 := funSpace (nat E) (nat E)

theorem getAt (s : Tape E f) (p : Num E n) : Num E (get f n) :=
  use (nat E) (nat E) s p

theorem adding (p : Num E x) (s : Tape E f) :
    Course E 0 (number _) x (shiftIn f) :=
  ⟨nat _,p,fun r n _ => getAt (s.pull r) n⟩

theorem pushAt (p : Num E x) (s : Tape E f) : Tape E (push x f) :=
  funLam (nat E) (nat E) (((adding p s).pull (nat E).drop).apply (nat E).var)

theorem pushEq (p : Num E x) (s : Tape E f) (n₀ : Num E n) :
    EqAt E (get (push x f) n) (applied 0 (number _) (runNat 0 (number _) x (shiftIn f)) n)
      (K ℕᵢ) :=
  beta (nat E) (nat _) (((adding p s).pull (nat E).drop).apply (nat E).var) n₀

theorem pushZero (p : Num E x) (s : Tape E f) :
    EqAt E (get (push x f) (K Counting.zero)) x (K ℕᵢ) :=
  (pushEq p s (start E)).thenEq (adding p s).beginEq

theorem pushNext (p : Num E x) (s : Tape E f) (n₀ : Num E n) :
    EqAt E (get (push x f) (succ n)) (get f n) (K ℕᵢ) :=
  (pushEq p s (increment n₀)).thenEq ((adding p s).endEq n₀)

theorem tailAt (s : Tape E f) : Tape E (tail f) :=
  funLam (nat E) (nat E) (getAt (s.pull (nat E).drop) (increment (nat E).var))

theorem tailEq (s : Tape E f) (n₀ : Num E n) :
    EqAt E (get (tail f) n) (get f (succ n)) (K ℕᵢ) :=
  beta (nat E) (nat _) (getAt (s.pull (nat E).drop) (increment (nat E).var)) n₀

theorem transport (x₀ : Num E x) (y₀ : Num E y) (a₀ : Num E a) (b₀ : Num E b)
    (e : IsEqual E x a) (d : IsEqual E y b) (h : Have E (holds q x y)) :
    Have E (holds q a b) :=
  along (D := holds q (a ∘ Prod.fst) Prod.snd) (relates q (a₀.pull (nat E).drop) (nat E).var) y₀ b₀ d
    (along (D := holds q Prod.snd (y ∘ Prod.fst)) (relates q (nat E).var (y₀.pull (nat E).drop)) x₀ a₀ e h)

end

section
def checkStep (q : PR 2) (f k n : Obj X) : Obj X :=
  fun r => holds lessCode n k r ⟶ holds q (get f (succ n)) (get f n) r

def checks (q : PR 2) (f k : Obj X) : Obj X :=
  prod (K ℕᵢ) (checkStep q (f ∘ Prod.fst) (k ∘ Prod.fst) Prod.snd)

def entries (q : PR 2) (x y k f : Obj X) : Obj X :=
  Path.andAt (equalN (get f (K Counting.zero)) x)
    (Path.andAt (equalN (get f k) y) (checks q f k))

def stepWord (q : PR 2) (x y k : Term) : Term :=
  (sum 0 0 Stream
    (abs Stream (K (U 0)) (entries q (K x) (K y) (K k) Prod.snd)) ()).ty

def stepN (q : PR 2) (x y k : Obj X) : Obj X :=
  fun z => stepWord q (x z) (y z) (k z)

theorem checkAt (q : PR 2) (s : Tape E f) (d : Num E k) (e : Num E n) :
    Form E (checkStep q f k n) 0 :=
  funSpace (Range.ltAt e d) (relates q (getAt s (increment e)) (getAt s e))

theorem checksAt (q : PR 2) (s : Tape E f) (d : Num E k) :
    Form E (checks q f k) 0 := by
  let a := nat E
  exact makePi a (checkAt q (s.pull a.drop) (d.pull a.drop) a.var)

theorem run (s : Tape E f) (d : Num E k) (h : Have E (checks q f k)) (e : Num E n)
    (v : Range.Lt E n k) : Have E (holds q (get f (succ n)) (get f n)) := by
  let a := nat E
  let z := h.atArg a (checkAt q (s.pull a.drop) (d.pull a.drop) a.var) e
  exact Have.use z (Range.ltAt e d) (relates q (getAt s (increment e)) (getAt s e)) v

theorem verify (s : Tape E f) (d : Num E k)
    (h : ∀ {Y : Type} {F : Base Y} {m : Y → X} {n : Obj Y}, Arrow F E m → Num F n →
      Range.Lt F n (k ∘ m) → Have F (holds q (get (f ∘ m) (succ n)) (get (f ∘ m) n))) :
    Have E (checks q f k) := by
  let a := nat E
  let t := s.pull a.drop
  let b := Range.ltAt a.var (d.pull a.drop)
  exact abstractArg a (checkAt q t (d.pull a.drop) a.var)
    (imply b (relates q (getAt t (increment a.var)) (getAt t a.var))
      (h (a.drop.comp b.drop) (a.var.pull b.drop) (given b.var)))

theorem entriesAt (q : PR 2) (i : Num E x) (j : Num E y) (d : Num E k) (s : Tape E f) :
    Form E (entries q x y k f) 0 :=
  timesForm (idForm (nat E) (getAt s (start E)) i)
    (timesForm (idForm (nat E) (getAt s d) j) (checksAt q s d))

theorem leg (q : PR 2) (i : Num E x) (j : Num E y) (d : Num E k) :
    Form E (stepN q x y k) 0 := by
  let a := streamAt E
  exact sumForm a (chooseType a
    (entriesAt q (i.pull a.drop) (j.pull a.drop) (d.pull a.drop) a.var))

theorem buildTrack (i : Num E x) (j : Num E y) (d : Num E k) (s : Tape E f)
    (e : IsEqual E (get f (K Counting.zero)) x) (w : IsEqual E (get f k) y)
    (p : Have E (checks q f k)) : Have E (stepN q x y k) := by
  let a := streamAt E
  let b := entriesAt q (i.pull a.drop) (j.pull a.drop) (d.pull a.drop) a.var
  let l := idForm (nat E) (getAt s d) j
  let r := checksAt q s d
  obtain ⟨_,t⟩ := Path.giveBoth (idForm (nat E) (getAt s (start E)) i) (timesForm l r)
    e (Path.giveBoth l r w p)
  exact given (pack a (chooseType a b) s (t.conv (letType a b s).rev))

theorem exposeTrack (i : Num E x) (j : Num E y) (d : Num E k)
    (h : Have E (stepN q x y k)) :
    ∃ f, Tape E f ∧ IsEqual E (get f (K Counting.zero)) x ∧ IsEqual E (get f k) y ∧
      Have E (checks q f k) := by
  let a := streamAt E
  let b := entriesAt q (i.pull a.drop) (j.pull a.drop) (d.pull a.drop) a.var
  obtain ⟨_,t⟩ := h
  let s := proj₁ a (chooseType a b) t
  let u := given ((proj₂ a (chooseType a b) t).conv (letType a b s))
  let l := idForm (nat E) (getAt s d) j
  let r := checksAt q s d
  obtain ⟨x₀,w⟩ := Path.getBoth (idForm (nat E) (getAt s (start E)) i) (timesForm l r) u
  exact ⟨_,s,x₀,Path.getBoth l r w⟩

end

end Annotated.Layered.Script.Arithmetic.SmallPath
