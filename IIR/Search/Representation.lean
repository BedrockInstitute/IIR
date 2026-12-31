module

public import IIR.Search.InternalTruth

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
theorem entire (a₀ : TermAt E a U₀.A) (J₀ : TermAt E J (Marks i U₀.C))
    (g₀ : TermAt E g (line (Slots i U₀.C J) U₀.A))
    (v : Coincide E U₀.pt (right U₀.obs a)
      (gather (Slots i U₀.C J) (hi U₀.obs (Slots i U₀.C J) U₀.A g))) (w₀ : U₀.valid i E w) :
    Has E (right (U₀.archive i R.deck) a) w ↔
      Has E (gather (Slots i U₀.C J)
        (hi (U₀.archive i R.deck) (Slots i U₀.C J) U₀.A g)) w := by
  let h := s.proof
  let k := slotsAt h.lang.content J₀
  let p := alongFamily h.lang.atoms k g₀
  let q := alongFamily s.library k g₀
  constructor
  · intro u
    refine q.bring w₀ ?_
    intro Y L m x f x₀
    let d := s.pull f
    let z := w₀.pull f
    let e := d.proof.lang.cite (J₀.pull f) (g₀.pull f) x₀
    apply (d.quoted e z).mpr
    refine d.proof.inferOne (d.allowed z) (a₀.pull f) true e true ?_
      ((d.quoted (a₀.pull f) z).mp (Able.pull u f))
    intro Z K n t l t₀ y
    let r := f.comp l
    exact (p.pull r).apply t₀ ((v r t₀).mp y) (x₀.pull l)
  · intro u
    refine (s.quoted a₀ w₀).mpr (h.inferMany (s.allowed w₀) a₀ J₀ g₀ ?_ ?_)
    · intro Y L m t f t₀ _ d
      exact (v f t₀).mpr ((p.pull f).bring t₀ (fun e l => d e l))
    · intro Y L m x f x₀
      let d := s.pull f
      let e := d.proof.lang.cite (J₀.pull f) (g₀.pull f) x₀
      exact (d.quoted e (w₀.pull f)).mp ((q.pull f).apply (w₀.pull f) (Able.pull u f) x₀)

end

section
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
    StableTest.Width.SameLevel.Citation.Equations E i U₀.C U₀.pt (R.place i U₀) U₀.A
      U₀.obs (U₀.archive i R.deck) :=
  ⟨fun f a₀ u => fun g => (s.pull (f.comp g)).constant (a₀.pull g) (fun r => u (g.comp r)),
    fun f a₀ b₀ u => fun g => (s.pull (f.comp g)).opposite (a₀.pull g) (b₀.pull g)
      (fun r => u (g.comp r)),
    fun f a₀ b₀ c₀ u => fun g => (s.pull (f.comp g)).joint (a₀.pull g) (b₀.pull g) (c₀.pull g)
      (fun r => u (g.comp r)),
    fun f a₀ k j g _ u => fun r => (s.pull (f.comp r)).wide (a₀.pull r) (k.wk r)
      (j.pull r) (g.pull r) (fun l => u (r.comp l))⟩

end

end Shows

section
namespace Alphabet
variable (U₀ : Alphabet X)
def initial (i : Nat) (w a b : Obj X) : Desk X :=
  ⟨w,startWith (U₀.Formulas i) (U₀.atom i a),startWith (U₀.Formulas i) (U₀.atom i b)⟩
end Alphabet

omit [WithTrees] [Recipes] [WithComputation] in
theorem fromConstant [Fits j] (d : Form E A j) (t₀ : TermAt E t A) (x₀ : TermAt E x A)
    (v : Occurs E j A (startWith A t) x) : Coin E j A t x := by
  obtain ⟨n,n₀,y⟩ := v
  let q := constantEq d t₀ n₀
  exact Coin.trans (Coin.ofEq d t₀ q.rev) y d t₀ q.first x₀
namespace Language
variable (h : Language E i U₀) [BottomRoom]
include h

theorem cleanStart (a₀ : TermAt E a U₀.A) :
    U₀.clean i (startWith (U₀.Formulas i) (U₀.atom i a)) E id := by
  intro Y L m x f x₀ v
  let d := h.pull f
  let t := d.atom (a₀.pull f)
  exact Test.Real.transport (d.tagTest true) d.formulas t x₀
    (fromConstant d.formulas t x₀ v) (d.stampTrue (a₀.pull f))
end Language

end

namespace Language
variable (h : Language E i U₀) [BottomRoom]
include h

theorem readStart (a₀ : TermAt E a U₀.A) (w₀ : Here E U₀.pt w) (k : Bool)
    (u : Has E (U₀.signed k a) w) :
    U₀.require i k (startWith (U₀.Formulas i) (U₀.atom i a)) w E id := by
  intro Y L m x f x₀ v _
  let d := h.pull f
  let t := d.atom (a₀.pull f)
  exact Test.Real.transport (d.part k (w₀.pull f)) d.formulas t x₀
    (fromConstant d.formulas t x₀ v) ((d.sayLetter k (a₀.pull f) (w₀.pull f)).mpr
      (Able.pull u f))

theorem startAt {b : Obj X} (w₀ : Here E U₀.pt w) (a₀ : TermAt E a U₀.A)
    (b₀ : TermAt E b U₀.A) : U₀.live i E (U₀.initial i w a b) :=
  ⟨w₀,constant h.formulas (h.atom a₀),constant h.formulas (h.atom b₀)⟩

end Language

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

theorem handoff (a₀ : TermAt E a U₀.A) (b₀ : TermAt E b U₀.A)
    (v : Everywhere E U₀.pt (right U₀.obs a))
    (u : Coincide E U₀.pt (right U₀.obs b) U₀.pt.stop) :
    StableTest.Width.SameLevel.Citation.Handoff E U₀.pt (R.place i U₀) U₀.A U₀.obs
      (U₀.archive i R.deck) := by
  constructor
  intro w w₀
  let h := s.proof
  let g := h.lang
  let p₀ := g.startAt w₀ a₀ b₀
  refine ⟨_,s.point p₀,?_,?_⟩
  · intro e
    let z := h.readback p₀ ⟨g.cleanStart a₀,g.cleanStart b₀⟩ ((s.halted p₀).mp e)
    have r : Has E (U₀.signed false b) w := by
      refine g.site.dismiss (g.atoms.part b₀).typed w₀ ?_
      intro Y L m t f t₀ _ k
      exact (u f t₀).mp k
    exact z (.refl E) w₀ (g.site.stay (.refl _) w₀)
      ⟨g.readStart a₀ w₀ true (v (.refl _) w₀),g.readStart b₀ w₀ false r⟩
  · intro x x₀ e
    let y := g.inscription x₀
    exact (s.atTable y.first p₀).mpr
      (h.replaceResult p₀ y.rev (h.fromOld p₀ x₀ e))

end Shows

end Annotated.Layered.Tableau

end

/-! Paths and judgmental equality both transport a guard at a fixed world. -/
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
  {m : Y → X} {n : Z → Y} {i j : Nat} {C T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}
variable [Deep i] (h : Logic E i C T s M D)
include h

theorem guardPath (x₀ : TermAt E x T) (y₀ : TermAt E y T) (w₀ : Here E M w)
    (p : Able E (equate (i+1) T x y)) :
    Has E (Mahlo.Place.right D x) w ↔ Has E (Mahlo.Place.right D y) w := by
  let u := h.syntaxAt.syntaxTy
  exact bothPaths u ((h.fixed u.drop u.var).typed.use (w₀.pull u.drop)) x₀ y₀ p

omit [Deep i] in
theorem guardEq (e : EqAt E x y T) (w₀ : Here E M w) :
    Has E (Mahlo.Place.right D x) w ↔ Has E (Mahlo.Place.right D y) w := by
  let u := h.syntaxAt.syntaxTy
  let q := sameFill u ((h.fixed u.drop u.var).typed.use (w₀.pull u.drop)) e.first e.second e
  exact ⟨fun p => p.byEq q,fun p => p.byEq q.rev⟩

end Annotated.Layered.StableTest.Width.SameLevel
