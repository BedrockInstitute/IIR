module

public import IIR.Ordinary.Operations

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3600
set_option maxHeartbeats 600000
namespace Annotated.Layered.Mahlo.VTree.Press
open Annotated.Write hiding U
open Annotated.Layered.Script Place Guard
open Canopy (Recipes WithTrees)
open ObjectTrees (FamilyOf)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y u v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}
variable {d : Settings X} {H : Grid X} {P Q : Place.Row X}

namespace Active
variable [Recipes] [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i]
variable (p : Active E i M N π V A J B d)
include p

section
/-! Use the specified two-element width for negation. For small universal
quantification, first quantify the negated readings and then use stability to remove
double negation. -/
theorem flipRead (x₀ : TermAt E x (small i V A J)) :
    Gives E i M N π V A J B (neg i V A J d x) (Place.no N (lit i M N π V A J B x)) := by
  let b := p.chooseAt x₀ x₀
  let s := p.view.target
  let g := over p.list (p.widths.field p.two) b
  refine convertNot s (p.stageRead p.two b) ((g.valid s).levelAt (Nat.max_self _))
    (p.eval x₀) ?_
  intro Y L m w r w₀
  let q := pickRead (p.list.pull r) (x₀.pull r) (x₀.pull r) (p.divided.pull r) w₀
  exact q.trans ⟨fun z => z.1,fun z => ⟨z,z⟩⟩

theorem everyRead (v₀ : TermAt E v V)
    (f₀ : TermAt E f (line (see i V A v) (small i V A J))) :
    Gives E i M N π V A J B (each i V A J d v f)
      (gather (see i V A v) (hi (tracks i M N π V A J B) (see i V A v) (small i V A J) f)) :=
  let s := p.view.target
  let b := p.stepAt v₀ f₀
  again s (p.flipRead b) (p.eval b)
    (((over p.list (p.widths.field v₀) f₀).valid s).levelAt (Nat.max_self _))
    (p.stageRead v₀ f₀).reads

theorem pairRead (x₀ : TermAt E x (small i V A J)) (y₀ : TermAt E y (small i V A J)) :
    Gives E i M N π V A J B (con i V A J d x y)
      (both i (lit i M N π V A J B x) (lit i M N π V A J B y)) := by
  refine replace (p.everyRead p.two (p.chooseAt x₀ y₀))
    (p.view.target.meetAt (p.eval x₀) (p.eval y₀)) ?_
  intro Y L m w r w₀
  let q := pickRead (p.list.pull r) (x₀.pull r) (y₀.pull r) (p.divided.pull r) w₀
  exact q.trans (paired ((p.eval x₀).pull r) ((p.eval y₀).pull r) w₀).symm

end

section
/-! Read a single old guard directly. A letter of empty width uses empty elimination
only at the small level. -/
theorem leafRead (x₀ : TermAt E x J) :
    Gives E i M N π V A J B (leaf i V A J d x) (Place.no N (den i M N π J B x)) := by
  let b := over p.list (p.widths.field p.zero) p.barrenAt
  let c := clause p.widths p.alphabet p.view p.old p.zero x₀ p.barrenAt
  let s := p.view.target
  refine removeRight s c (p.orig x₀) ((b.valid s).levelAt (Nat.max_self _)) ?_
  intro Y L m w r w₀
  refine (b.pull r).bring w₀ ?_
  intro Z K n y t y₀
  exact impossible ((b.item (r.comp t) y₀).typed.use (w₀.pull t)) (y₀.conv (p.closed.pull (r.comp t)))

theorem atomRead (x₀ : TermAt E x J) :
    Gives E i M N π V A J B (atom i V A J d x) (den i M N π J B x) :=
  let s := p.view.target
  again s (p.flipRead (p.leafAt x₀)) (p.eval (p.leafAt x₀)) (p.orig x₀) (p.leafRead x₀).reads

theorem logic :
    Logic E i M N π V A (small i V A J) (expand i M V A J B) (operations i V A J d) := by
  refine ⟨p.asSyntax,p.view,?_,?_,?_,?_,?_⟩
  · intro w w₀
    exact ((p.atomRead p.sun).atPoint w₀).mpr (p.shines (.refl E) w₀)
  · intro w w₀ u
    exact p.view.target.against (p.orig p.sun).typed w₀ ((p.leafRead p.sun).atPoint w₀ |>.mp u)
      (p.shines (.refl E) w₀)
  · intro x x₀
    rw [negOp]
    exact p.flipRead x₀
  · intro x y x₀ y₀
    rw [conOp]
    exact p.pairRead x₀ y₀
  · intro v f v₀ f₀
    rw [eachOp]
    exact p.everyRead v₀ f₀

end

end Active

section
open Annotated.Layered.Tableau

section
/-! Choose a constantly true letter once. The resulting operations on small formulas
work under every substitution and at every position where they are interpreted. -/
open ObjectTrees.Free (Positive)
variable {B : Obj X} {d : Settings X}
variable [Recipes] [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]

theorem program (p : Setup E i V A J d)
    (k : TermAt E B (line J (localNames i M)))
    (a : EqAt E (explain i M J B d.sun) (vacant i (family i M.pt)) (localNames i M)) :
    Program E i M V A (small i V A J) (expand i M V A J B) (operations i V A J d) := by
  intro Y L m N π r e
  rw [expandMove, operationsMove]
  refine Active.logic ⟨p.pull r,e,k.pull r,?_⟩
  let b := original e (vacantAt (localWords e.source).syntaxTy)
  have u := a.pull r
  rw [Guard.emptyMove] at u
  let q := b.recode (Guard.along e) u.first u
  intro Z K n w t w₀
  exact (q.reads t w₀).mpr (trueEverywhere (Guard.along e) t w₀)

end

section
open ObjectTrees (Handler applied chain branch sup Study)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X} {P : Guard.Property X} {l : Nat}

section
/-! Open induction on trees with small branching is available for representable
predicates. The induction hypothesis retains the entire successor context of each
child. -/
variable [WithW] [Deep i] [Deep l]

theorem structural (h : FamilyOf E i A B)
    (test : Say h.tree.bind l (Guard.asks P)) (x₀ : TermAt E x (treeOf i A B))
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a f : Obj Y},
      Arrow L E m → TermAt L a (A ∘ m) → TermAt L f (branch i (A ∘ m) (B ∘ m) a) →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {u : Obj Z}, Arrow K L n →
        TermAt K u (see i (A ∘ m) (B ∘ m) a ∘ n) →
        P K (m ∘ n) (Script.call (see i (A ∘ m) (B ∘ m) a ∘ n)
          (treeOf i A B ∘ m ∘ n) (f ∘ n) u)) →
      P L m (sup i (A ∘ m) (B ∘ m) a f)) :
    P E id x := by
  obtain ⟨D,d⟩ := test
  let q : Study E i l A B (funOf (treeOf i A B) (hold (U l)) D) :=
    ⟨h,chooseType h.tree d.form⟩
  refine (d.read (x₀.insert h.tree)).mp ((q.prove x₀ ?_).byEq (letType h.tree d.form x₀))
  intro Y L m a f r a₀ f₀ ih
  let t := (h.pull r).cons a₀ f₀
  refine Able.byEq ((d.read (Mahlo.along r h.tree t)).mpr (step r a₀ f₀ ?_))
    (letType (h.tree.wk r) (d.form.wk (r.pair h.tree)) t).rev
  intro Z K n u s u₀
  let z := r.comp s
  let y := use ((h.pull z).field (a₀.pull s)) (h.tree.wk z) (f₀.pull s) u₀
  let b := (q.pull z).specialize (a₀.pull s) (f₀.pull s) (ih.pull s) u₀
  exact (d.read (Mahlo.along z h.tree y)).mp (b.byEq (letType (h.tree.wk z)
    (d.form.wk (z.pair h.tree)) y))

omit [WithW] [Deep i] [Deep l] in
theorem exchange (b : Form E T i) (test : Say b.bind l (Guard.asks P))
    (r : Arrow L E m) {y z : Obj Y} (p : EqAt L y z (T ∘ m)) (h : P L m y) :
    P L m z := by
  obtain ⟨D,d⟩ := test
  let c := (ObjectTrees.reflChange r).more b p.first p.second p
  exact (d.read c.snd).mp (((d.read c.fst).mpr h).byEq (c.atType d.form))

end

section
/-! Induction on small formulas uses only predicates displayed at the current level.
Split the pair labelling a W-node and recover the original presentation by judgemental
equality. -/
variable [WithW] [Deep i]

theorem restore (h : FamilyOf E i A B)
    (e : EqAt E x y A) (p : TermAt E f (branch i A B x)) (q : TermAt E f (branch i A B y)) :
    EqAt E (sup i A B x f) (sup i A B y f) (treeOf i A B) := by
  let z := (ObjectTrees.reflChange (.refl E)).more h.base e.first e.second e
  let d := z.more h.second p q p.same
  let r := h.base.drop.comp h.second.drop
  exact d.onValue (h.tree.wk r) ((h.pull r).cons (h.base.var.pull h.second.drop) h.second.var)

theorem infer [Deep l] (h : FamilyOf E i V A) (j : Form E J i)
    (test : Say (smallAt h j).bind l (Guard.asks P))
    (x₀ : TermAt E x (small i V A J))
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a f : Obj Y},
      Arrow L E m → TermAt L v (V ∘ m) → TermAt L a (J ∘ m) →
      TermAt L f (line (see i (V ∘ m) (A ∘ m) v) (small i V A J ∘ m)) →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {u : Obj Z}, Arrow K L n →
        TermAt K u (see i (V ∘ m) (A ∘ m) v ∘ n) →
        P K (m ∘ n) (Script.call (see i (V ∘ m) (A ∘ m) v ∘ n)
          (small i V A J ∘ m ∘ n) (f ∘ n) u)) →
      P L m (issue i (V ∘ m) (A ∘ m) (J ∘ m) v a f)) :
    P E id x := by
  refine structural (plan h j) test x₀ ?_
  intro Y L m a f r a₀ f₀ ih
  let h₁ := h.pull r
  let j₁ := j.wk r
  let v := Couple.inside h₁.base j₁ a₀
  let b := Couple.outside h₁.base j₁ a₀
  let w := tollEq h₁ j₁ a₀
  let g := f₀.conv (funEq w.first w (smallAt h₁ j₁).same)
  let e := etaPair h₁.base (chooseType h₁.base (j₁.wk h₁.base.drop)) a₀
  let t := restore (plan h₁ j₁) e (childAt h₁ j₁ v b g) f₀
  refine exchange (smallAt h j) test r t (step r v b g ?_)
  intro Z K n u s u₀
  let k := w.pull s
  let y := u₀.conv k.rev
  let p := arrowAlong k ((smallAt h₁ j₁).wk s).same (f₀.pull s).same y.same
  exact exchange (smallAt h j) test (r.comp s) p (ih s y)

end

end

end

end Annotated.Layered.Mahlo.VTree.Press

end

section
set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}
open Canopy (Recipes WithTrees)
open Annotated.Layered.Tableau
variable [Recipes] {V A W T R B S F : Obj X} {M N : Room X} {π : Place.Row X}
  {j : Cases X} {o : Press.Ops X} {c : Table X}

section
def arena (i : Nat) (M N : Room X) (π : Place.Row X) (V A W T R : Obj X) : Data X :=
  ⟨N,V,A,W,T,Press.series i M N π T R⟩

omit [Book] in
theorem arenaMove (i : Nat) (M N : Room X) (π : Place.Row X) (V A W T R : Obj X) (m : Y → X) :
    (arena i M N π V A W T R).to m =
      arena i (M.to m) (N.to m) (π ∘ m) (V ∘ m) (A ∘ m) (W ∘ m) (T ∘ m) (R ∘ m) := by
  unfold arena Data.to
  simp only [Press.seriesMove]

variable (z₀ : Width.Inventory E i V A M N π j J B S F)
include z₀

theorem prices (W T R : Obj X) : Priced E i (arena i M N π V A W T R) j := by
  intro Y L m x r x₀
  let z := z₀.pull r
  exact ⟨z.sites,fun f => z.travelAt f,fun f => z.hitAt f (x₀.pull f)⟩

theorem registered (W T R : Obj X) (x₀ : TermAt E x J) :
    Registered E i (arena i M N π V A W T R) (Press.den i M N π J B x) := by
  refine ⟨z₀.sites,fun f => z₀.travelAt f,?_⟩
  intro Y L m u r v
  rw [Press.denMove]
  exact z₀.lightAt r (x₀.pull r) v

theorem siteData [WithTrees] [Deep i] (w₀ : Form E W i)
    (l : Press.Logic E i M N π V A T R o) : SiteData E i (arena i M N π V A W T R) :=
  ⟨l.view.target,l.rows,z₀.h,w₀,z₀.closed,z₀.two,z₀.single,z₀.lower⟩

end

section
variable [WithTrees] [Deep i]
  (b : Press.Program E i M V A T R o) (v₀ : View E i i M N π)
include b v₀

section
omit [WithTrees] [Deep i] in
theorem initial (s : SiteData E i (arena i M N π V A W T R)) :
    Initial E (arena i M N π V A W T R) o.yes (funOf W T (next o.no)) := by
  let k : Form E W i := s.options
  let h := b.localAt v₀
  refine ⟨h.yesAt, funLam k h.small (h.noAt.pull k.drop),?_,?_⟩
  · intro Y L m v r y
    change Has L (Press.den i M N π T R o.yes ∘ m) v
    rw [Press.denMove]
    exact (b r (v₀.pull r)).on y
  · intro Y L m v x r y x₀ g
    let j := b r (v₀.pull r)
    let z := k.wk r
    let e := Script.beta z (j.small.wk z.drop) (j.noAt.pull z.drop) x₀
    have f := g.byEq ((s.pull r).truthEq y e)
    change Has L (Press.den i M N π T R o.no ∘ m) v at f
    rw [Press.denMove] at f
    exact j.off y f

end

section
theorem testable (W : Obj X) (x₀ : TermAt E x T) (y : Press.Means E i M N π T R x P) :
    Testable E (arena i M N π V A W T R) P := by
  intro Y L m p r p₀
  rw [arenaMove] at p₀ ⊢
  let l := b r (v₀.pull r)
  let t₀ : TermAt L p.test (T ∘ m) := p₀.test
  let q := x₀.pull r
  refine ⟨_,l.pairAt t₀ q,?_⟩
  intro Z K n v f z
  refine ((l.together t₀ q).reads f z).trans ?_
  refine (paired ((l.evaluated t₀).row.pull f) ((l.evaluated q).row.pull f) z).trans ?_
  refine and_congr Iff.rfl ?_
  change Has K (Press.den i (M.to m) (N.to m) (π ∘ m) (T ∘ m) (R ∘ m) (x ∘ m) ∘ n) v ↔ _
  rw [← Press.denMove]
  exact y.reads (r.comp f) z

end

end

end Annotated.Layered.Mahlo.VTree.Inner

end

set_option maxRecDepth 3600
set_option maxHeartbeats 600000
namespace Annotated.Layered.Mahlo.VTree.Press
open Annotated.Write hiding U
open Annotated.Layered.Script Place Guard
open Canopy (Recipes WithTrees)
open ObjectTrees (FamilyOf)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y u v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}

section
/-! Assign one small tree to each given letter and recover its reading at every
position. -/
variable {d : Settings X} {H : Grid X} {P Q : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees.Free (Positive)
variable {B : Obj X} {d : Settings X}
variable [Recipes] [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]

omit [WithW] [Annotated.Layered.Zero.Up i] in
theorem active (p : Setup E i V A J d)
    (k : TermAt E B (line J (localNames i M)))
    (a : EqAt E (explain i M J B d.sun) (vacant i (family i M.pt)) (localNames i M)) :
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y}, Arrow L E m →
      View L i i (M.to m) N π →
      Active L i (M.to m) N π (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) (d.to m) := by
  intro Y L m N π r e
  refine ⟨p.pull r,e,k.pull r,?_⟩
  let b := original e (vacantAt (localWords e.source).syntaxTy)
  have u := a.pull r
  rw [Guard.emptyMove] at u
  let q := b.recode (Guard.along e) u.first u
  intro Z K n w t w₀
  exact (q.reads t w₀).mpr (trueEverywhere (Guard.along e) t w₀)

omit [Book] [Recipes] [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom] in
theorem atomMove (i : Nat) (V A J : Obj X) (d : Settings X) (x : Obj X) (m : Y → X) :
    atom i V A J d x ∘ m =
      atom i (V ∘ m) (A ∘ m) (J ∘ m) (d.to m) (x ∘ m) := by
  cases i <;> rfl

end

section
/-! Extend the alphabet of old edges by a constantly true letter. Record the
judgemental equation for every subsequent input. -/
variable {p q t : Obj X} {d : Settings X}
open Orchard (roster owner light)
variable [Recipes]

structure Alphabet (E : Base X) (i : Nat) (M : Room X) (p J B a : Obj X) : Prop where
  alphabet : Form E J i
  old : TermAt E B (line J (localNames i M))
  sun : TermAt E a J
  blue : EqAt E (explain i M J B a) (vacant i (family i M.pt)) (localNames i M)
  lamp : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x z : Obj Y},
    Arrow L E m → TermAt L x (roster i (localNames i M) p ∘ m) →
    TermAt L z (Ix i (localNames i (M.to m)) (owner i (localNames i (M.to m)) (p ∘ m) x)) →
    ∃ u, TermAt L u (J ∘ m) ∧
    EqAt L (explain i (M.to m) (J ∘ m) (B ∘ m) u)
      (light i (localNames i (M.to m)) (p ∘ m) x z) (localNames i (M.to m))

theorem Alphabet.pull (z : Alphabet E i M p J B a) (r : Arrow L E m) :
    Alphabet L i (M.to m) (p ∘ m) (J ∘ m) (B ∘ m) (a ∘ m) := by
  have t := z.blue.pull r
  rw [emptyMove] at t
  refine ⟨z.alphabet.wk r,z.old.pull r,z.sun.pull r,t,?_⟩
  intro Z K n x b s x₀ b₀
  exact z.lamp (x:=x) (z:=b) (r.comp s) x₀ b₀

variable [WithTrees] [Deep i] [BottomRoom]
theorem letters (s : Site E i M)
    (p₀ : Menu.Ready E i (Name i (localNames i M)) p) :
    ∃ J B a, Alphabet E i M p J B a := by
  let h := (localWords s).namesTy
  let b := vacantAt (localWords s).syntaxTy
  let I := (Orchard.packet h p₀).total
  let f := Orchard.lampsAt h p₀
  obtain ⟨d,d₀,l,u,_⟩ := Orchard.together h (VTree.tagAt h I f) (Menu.singleAt h b)
  obtain ⟨a,a₀,j⟩ := u (.refl E) (Menu.singleHit h b).1
  refine ⟨_,_,_,arity h d₀,gateAt h d₀,a₀,j.rev.thenEq (Menu.singleHit h b).2,?_⟩
  intro Y L m x z r x₀ z₀
  let g := h.wk r
  let w := I.wk r
  let e := f.pull r
  obtain ⟨v,v₀,t⟩ := Orchard.lampsBeta g (p₀.pull r) x₀ z₀
  obtain ⟨y,y₀,k⟩ := l r (v₀.conv (tagBeta g w e).rev)
  exact ⟨y,y₀,(k.rev.thenEq (Menu.tagged g w e v₀)).thenEq t⟩

end

end Annotated.Layered.Mahlo.VTree.Press
