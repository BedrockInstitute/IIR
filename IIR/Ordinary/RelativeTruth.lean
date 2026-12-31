module

public import IIR.Ordinary.Widths

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 520000
set_option maxRecDepth 3200
namespace Annotated.Layered.Mahlo.ObjectTrees.Free.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Tableau
open Canopy (Recipes WithTrees)
open Place (side sideAt chooseSide)
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
    {m : Y → X} {i j l : Nat} {V W L A B a b u v f g t x y z P Q : Obj X}

section
open Place (Question Say)
variable {C D R S T I J e r s : Obj X} {d p q : Family X}

section
def onTo (i : Nat) (W T f : Obj X) : Question X := fun F m =>
  Onto F i (W ∘ m) (T ∘ m) (f ∘ m)

def covered (i : Nat) (V A T : Obj X) : Question X := fun F m =>
  Covers F i (V ∘ m) (A ∘ m) (T ∘ m)

def allSums (i : Nat) (V A T : Obj X) : Question X := fun F m =>
  Wide F i (V ∘ m) (A ∘ m) (T ∘ m)

variable [Deep i]

theorem askOnto (w : Form E W i) (k : Form E T i) (z : TermAt E f (line W T)) :
    Say E i (onTo i W T f) := by
  let a₀ := w.wk k.drop
  let r := k.drop.comp a₀.drop
  let y := k.var.pull a₀.drop
  let x := use (w.wk r) (k.wk r) (z.pull r) a₀.var
  let j := Say.embody (idForm (k.wk r) x y)
  exact Say.each k (Say.reply a₀ j (Nat.le_refl _)) (Nat.le_refl _)

theorem askCovered (h : FamilyOf E i V A) (k : Form E T i) :
    Say E i (covered i V A T) := by
  let v := h.base
  let a := (h.pull v.drop).field v.var
  let b := k.wk v.drop
  let u := (funSpace a b).level (Nat.max_self _)
  let w := askOnto (a.wk u.drop) (b.wk u.drop) u.var
  exact Say.reply v (Say.reply u w (Nat.le_refl _)) (Nat.le_refl _)

end

section
def together (i : Nat) (V A W f : Obj X) :=
  sumOf i W (ObjectTrees.chain W V (hold (U i)) A f)

variable [Deep i]
variable (h : FamilyOf E i V A)
include h

theorem togetherAt (w : Form E W i) (f₀ : TermAt E f (line W V)) :
    Form E (together i V A W f) i :=
  sumWell w (chainAt w h.base (univ E i) h.fibers f₀)

omit [Deep i] in
theorem Wide.collect (w : Form E W i) (v : Wide E i V A W) (f₀ : TermAt E f (line W V)) :
    Covers E i V A (together i V A W f) :=
  v (.refl E) w (use (w.wk w.drop) (h.base.wk w.drop) (f₀.pull w.drop) w.var)

theorem askWide (w : Form E W i) : Say E i (allSums i V A W) := by
  let k := (funSpace w h.base).level (Nat.max_self _)
  let u := h.pull k.drop
  let q := askCovered u (togetherAt u (w.wk k.drop) k.var)
  refine (Say.each k q (Nat.le_refl _)).congr ?_
  intro Y F m r
  constructor
  · intro s Z G n z b t t₀
    let j := h.pull (r.comp z)
    let g := funLam b j.base t₀
    exact Covers.ofEq j (overOpen j b t₀) (s z g)
  · intro s Z G n f z f₀
    exact Wide.collect (h.pull (r.comp z)) (w.wk (r.comp z)) (s.pull z) f₀

theorem Wide.change (k : Same E S T i) (v : Wide E i V A S) :
    Wide E i V A T := by
  let u := univ E i
  have g : Form u.bind Prod.snd i := u.var
  obtain ⟨t,j⟩ := askWide (h.pull u.drop) g
  let q := (j.read (k.first.insert u)).mpr v
  exact (j.read (k.second.insert u)).mp (q.byEq (sameFill u j.form k.first k.second k))

end

section
variable [Deep i] (h : FamilyOf E i L A)
include h

theorem byTag (v₀ : Form (labelAt h).bind d i) (a₀ : TermAt E a (label i L))
    (k : ∀ (b : Bool), Able E (fill d (named i L (letter i L a) (side b)))) :
    Able E (fill d a) := by
  let x₀ := letterAt h a₀
  let y₀ := flagAt h a₀
  let p := namedAt h x₀ y₀
  let q := bit E
  let z := namedAt (h.pull q.drop) (x₀.pull q.drop) q.var
  let j := along q.drop (labelAt h) z
  let u := Place.bySides (v₀.wk j) k y₀
  exact u.byEq (sameFill (labelAt h) v₀ p a₀ (etaPair h.base (constant h.base q) a₀))

variable [WithW] (s₀ : Study E i i (label i L) (arity i L A) P)
include s₀

theorem byStep
    (g : ∀ {Y : Type} {F : Base Y} {m : Y → X} {x t : Obj Y} (b : Bool),
      Arrow F E m → TermAt F x (L ∘ m) →
      let a := named i (L ∘ m) x (side b)
      TermAt F t (branch i (label i L ∘ m) (arity i L A ∘ m) a) →
      Able F (expect i i (label i L ∘ m) (arity i L A ∘ m) a t (P ∘ m)) →
      Able F (goal i i (label i L ∘ m) (arity i L A ∘ m) (P ∘ m) a t)) :
    Able E (rule i i (label i L) (arity i L A) P) := by
  let a₀ := labelAt h
  let t := (s₀.pull a₀.drop).localType a₀.var
  refine Able.all a₀ t ?_
  let z := a₀.wk a₀.drop
  let w := s₀.pull a₀.drop
  let j := ((w.pull z.drop).localType z.var).level (Nat.max_self _)
  refine byTag (h.pull a₀.drop) j a₀.var ?_
  intro b
  let u := letterAt (h.pull a₀.drop) a₀.var
  let n := namedAt (h.pull a₀.drop) u (sideAt a₀.bind b)
  let d := w.domain n
  let e := w.pull d.drop
  let v := n.pull d.drop
  let g₁ := e.antecedent v d.var
  let g₂ := e.consequence v d.var
  refine Able.all d (e.inst v d.var) (Able.abstract g₁ g₂ ?_)
  exact g b (a₀.drop.comp (d.drop.comp g₁.drop)) (u.pull (d.drop.comp g₁.drop))
    (d.var.pull g₁.drop) ⟨_,g₁.var⟩

end

section
variable [Recipes]

def Assesses (E : Base X) (i : Nat) (L A P : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃x : Obj Y⦄,
    Arrow F E m → TermAt F x (codes i L A ∘ m) →
      (Able F (see i (codes i L A ∘ m) (P ∘ m) x) ↔
       Wide F i (codes i L A ∘ m) (decodes i L A ∘ m) (value i (L ∘ m) (A ∘ m) x))

theorem Assesses.pull (s : Assesses E i L A P) (r : Arrow F E m) :
    Assesses F i (L ∘ m) (A ∘ m) (P ∘ m) := by
  intro Z G n x t
  exact s (r.comp t)

abbrev Course (E : Base X) (i : Nat) (L A P : Obj X) :=
  Study E i i (label i L) (arity i L A) P

variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i L A)
include h

theorem provide : ∃ P, Course E i L A P ∧ Assesses E i L A P := by
  let v := values h
  let t := v.base
  obtain ⟨d,j⟩ := askWide (v.pull t.drop) ((v.pull t.drop).field t.var)
  refine ⟨_,⟨plan h,chooseType t j.form⟩,?_⟩
  intro Y F m x r x₀
  let z := t.wk r
  let u := letType z (j.form.wk (r.pair t)) x₀
  let g := j.read (Mahlo.along r t x₀)
  exact ⟨fun a => g.mp (a.byEq u),fun a => (g.mpr a).byEq u.rev⟩

theorem leaf (x₀ : TermAt E x L)
    (f₀ : TermAt E f (branch i (label i L) (arity i L A) (named i L x (side false)))) :
    Wide E i (codes i L A) (decodes i L A)
      (value i L A (sup i (label i L) (arity i L A) (named i L x (side false)) f)) := by
  let k := (plan h).field (namedAt h x₀ (falseBit E))
  let t := (over h k f₀).conv (funEq k (diff h x₀ (falseBit E)) (univ E i).same)
  let z := (decodeStep h x₀ false f₀).thenEq (atFirst (h.field x₀) t)
  let v := values h
  exact Wide.change v z.rev (First.wide v (first h x₀))

end

section
variable [Deep i] [WithW] [Recipes] [WithTrees] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i L A)
include h

def fieldsAt (i : Nat) (L A a f : Obj X) :=
  value i (next L) (next A) (Script.call (next a) (next (codes i L A)) (next f) Prod.snd)

theorem rows (x₀ : TermAt E x L) (f₀ : TermAt E f (line (see i L A x) (codes i L A))) :
    Pairing E i (value i L A (sum i L A x f)) (see i L A x) (fieldsAt i L A (see i L A x) f) := by
  let a := h.field x₀
  let v := values h
  let s := use (a.wk a.drop) (v.base.wk a.drop) (f₀.pull a.drop) a.var
  exact ⟨v.field (sumAt h x₀ f₀),a,(v.pull a.drop).field s,sumEq h x₀ f₀⟩

theorem more (s₀ : Course E i L A P) (g₀ : Assesses E i L A P) (x₀ : TermAt E x L)
    (f₀ : TermAt E f (branch i (label i L) (arity i L A) (named i L x (side true))))
    (w : Able E (expect i i (label i L) (arity i L A) (named i L x (side true)) f P)) :
    Wide (h.field x₀).bind i (next (codes i L A)) (next (decodes i L A))
      (fieldsAt i L A (see i L A x) f) := by
  let a := h.field x₀
  let u := a.drop
  let n := namedAt h x₀ (trueBit E)
  let z := (sumArity h x₀).pull u
  let y := a.var.conv z.rev
  let k := h.pull u
  let v := values k
  let b := f₀.pull u
  let p := (s₀.pull u).specialize (n.pull u) b (w.pull u) y
  let e := arrowAlong z v.base.same b.same y.same
  let q := (g₀ u e.first).mp p
  exact Wide.change v (imageSame v.base v.fibers e.first e) q

theorem joint (s₀ : Course E i L A P) (g₀ : Assesses E i L A P) (x₀ : TermAt E x L)
    (f₀ : TermAt E f (branch i (label i L) (arity i L A) (named i L x (side true))))
    (w : Able E (expect i i (label i L) (arity i L A) (named i L x (side true)) f P)) :
    Wide E i (codes i L A) (decodes i L A) (value i L A (sum i L A x f)) := by
  let a := (plan h).field (namedAt h x₀ (trueBit E))
  let k := f₀.conv (funEq a (sumArity h x₀) (codesAt h).same)
  exact First.extend (values h) (first h x₀) (rows h x₀ k) (more h s₀ g₀ x₀ f₀ w)

end

section
variable [Recipes]

omit [Book] in
theorem decodesAlong (i : Nat) (L A : Obj X) (m : Y → X) :
    decodes i L A ∘ m = decodes i (L ∘ m) (A ∘ m) := rfl

omit [Recipes] [Book] in
theorem codesAlong (i : Nat) (L A : Obj X) (m : Y → X) :
    codes i L A ∘ m = codes i (L ∘ m) (A ∘ m) := rfl

theorem Assesses.now (s : Assesses E i L A P) (x₀ : TermAt E x (codes i L A)) :
    Able E (see i (codes i L A) P x) ↔
      Wide E i (codes i L A) (decodes i L A) (value i L A x) := by
  have q := s (.refl E) x₀
  simp only [Function.comp_id] at q
  exact q

variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i L A)
include h

theorem phase (s₀ : Course E i L A P) (g₀ : Assesses E i L A P)
    (b : Bool) (x₀ : TermAt E x L)
    (t₀ : TermAt E t (branch i (label i L) (arity i L A) (named i L x (side b))))
    (u₀ : Able E (expect i i (label i L) (arity i L A) (named i L x (side b)) t P)) :
    Able E (goal i i (label i L) (arity i L A) P (named i L x (side b)) t) := by
  let w := s₀.cons (namedAt h x₀ (sideAt E b)) t₀
  apply (g₀.now w).mpr
  cases b with
  | false => exact leaf h x₀ t₀
  | true => exact joint h s₀ g₀ x₀ t₀ u₀

end

section
variable [Deep i] [WithW] [Recipes] [WithTrees] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i L A)
include h

theorem method (s₀ : Course E i L A P) (g₀ : Assesses E i L A P) :
    Able E (rule i i (label i L) (arity i L A) P) := by
  refine byStep h s₀ ?_
  intro Y F m x t b r x₀
  dsimp only
  intro t₀ u₀
  exact phase (h.pull r) (s₀.pull r) (g₀.pull r) b x₀ t₀ u₀

theorem allWidths (u₀ : TermAt E u (codes i L A)) :
    Wide E i (codes i L A) (decodes i L A) (value i L A u) := by
  obtain ⟨_,s,v⟩ := provide h
  obtain ⟨_,t⟩ := method h s v
  exact (v.now u₀).mp ⟨_,s.apply t u₀⟩

theorem complete : Closed E i (codes i L A) (decodes i L A) := by
  intro Y F m S r _ v
  rw [codesAlong, decodesAlong] at v ⊢
  obtain ⟨_,t,e⟩ := v
  let k := h.pull r
  exact Wide.change (values k) e (allWidths k t)

theorem combined (u₀ : TermAt E u (codes i L A))
    (f₀ : TermAt E f (line (value i L A u) (codes i L A))) :
    Covers E i (codes i L A) (decodes i L A) (total i L A (value i L A u) f) :=
  Wide.collect (values h) (getAt h u₀) (allWidths h u₀) f₀

end

section
def Returns (E : Base X) (i : Nat) (A B t s : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃x : Obj Y⦄, Arrow F E m → TermAt F x (B ∘ m) →
    Able F (equate i (B ∘ m) (Script.call (A ∘ m) (B ∘ m) (t ∘ m)
      (Script.call (B ∘ m) (A ∘ m) (s ∘ m) x)) x)

def Retraction (E : Base X) (i : Nat) (V A T : Obj X) : Prop :=
  ∃ e t s, TermAt E e V ∧ TermAt E t (line (see i V A e) T) ∧
    TermAt E s (line T (see i V A e)) ∧ Returns E i (see i V A e) T t s

variable [Deep i]

theorem Onto.sectionAt (a₀ : Form E A i) (b₀ : Form E B i)
    (t₀ : TermAt E t (line A B)) (w : Onto E i A B t) :
    ∃ s, TermAt E s (line B A) ∧ Returns E i A B t s := by
  obtain ⟨x,x₀,u⟩ := w b₀.drop b₀.var
  refine ⟨_,funLam b₀ a₀ x₀,?_⟩
  intro Y F m y r y₀
  let b₁ := b₀.wk r
  let a₁ := a₀.wk r
  let j := Mahlo.along r b₀ y₀
  let q := beta (D := relabel x m) b₁ (a₁.wk b₁.drop) (x₀.pull (r.pair b₀)) y₀
  let e := arrowEq a₁ b₁ (t₀.pull r).same q.first q
  exact (Coin.ofEq b₁ e.first e).trans (Coin.pull u j) b₁ e.first e.second y₀

theorem Covers.pairOfMaps (h : FamilyOf E i V A) (k : Form E T i) (v : Covers E i V A T) :
    Retraction E i V A T := by
  obtain ⟨e,e₀,t,t₀,z⟩ := v
  obtain ⟨s,s₀,q⟩ := z.sectionAt (h.field e₀) k t₀
  exact ⟨e,t,s,e₀,t₀,s₀,q⟩

variable [Recipes] [WithTrees] [WithW] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i L A)
include h

theorem merge (u₀ : TermAt E u (codes i L A))
    (f₀ : TermAt E f (line (value i L A u) (codes i L A))) :
    Retraction E i (codes i L A) (decodes i L A) (total i L A (value i L A u) f) :=
  (combined h u₀ f₀).pairOfMaps (values h) (totalAt h (getAt h u₀) f₀)

end

end

namespace Duplex
open Place
variable {I J : Obj X}

section
/-! The two-way selector from ScreenPreMahloSifterSwitch with small domains and a target one level higher. -/
variable {p : Obj X}

def motive (i : Nat) (I J W : Obj X) :=
  line (see i (hold Write.bool) (either i (next I) (next J)) Prod.snd) (next W)

def pickAt (i : Nat) (I J W f g x : Obj X) : Obj X :=
  fun r => Script.choose (i+1) (funOf (hold Write.bool) (hold (U (i+1))) (motive i I J W) r) (f r) (g r) (x r)

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W (i+1))
include a₀ b₀ w₀

theorem motiveTy [Deep i] : Form (bit E).bind (motive i I J W) (i+1) :=
  (funSpace (mapType (bit _) ((branchType a₀ b₀).pull (bit E).drop) (bit E).var)
    (w₀.wk (bit E).drop)).level (Nat.max_eq_right (Nat.le_succ i))

variable (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include p₀ q₀

theorem atBit [Deep i] (x₀ : TermAt E x (hold Write.bool)) :
    TermAt E (pickAt i I J W f g x) (line (see i (hold Write.bool) (either i I J) x) W) := by
  let c := bit E
  let d := motiveTy a₀ b₀ w₀
  let l := branchType a₀ b₀
  let v := funEq (mapType c l (trueBit E)) (chooseSide a₀ b₀ true) w₀.same
  let u := funEq (mapType c l (falseBit E)) (chooseSide a₀ b₀ false) w₀.same
  exact (byBit (chooseType c d)
    ((p₀.conv v.rev).conv (letType c d (trueBit E)).rev)
    ((q₀.conv u.rev).conv (letType c d (falseBit E)).rev) x₀).conv (letType c d x₀)

theorem atTag [Deep i] (r : Bool) :
    EqAt E (pickAt i I J W f g (side r)) (if r then f else g)
      (line (see i (hold Write.bool) (either i I J) (side r)) W) := by
  let c := bit E
  let d := motiveTy a₀ b₀ w₀
  let l := branchType a₀ b₀
  let v := funEq (mapType c l (trueBit E)) (chooseSide a₀ b₀ true) w₀.same
  let u := funEq (mapType c l (falseBit E)) (chooseSide a₀ b₀ false) w₀.same
  let e := (p₀.conv v.rev).conv (letType c d (trueBit E)).rev
  let k := (q₀.conv u.rev).conv (letType c d (falseBit E)).rev
  exact (bitBeta (chooseType c d) e k r).conv (letType c d (sideAt E r))

end

section
/-! The two-way selector from ScreenPreMahloSifterSelect with small domains and a target one level higher. -/
def code (i : Nat) (I J : Obj X) (r : Bool) (x : Obj X) : Obj X :=
  fun q => (Script.sum 0 i (hold Write.bool) (either i I J) q).pair (side r q) (x q)
def labelOf (i : Nat) (I J x : Obj X) : Obj X :=
  fun q => (Script.sum 0 i (hold Write.bool) (either i I J) q).fst (x q)
def valueOf (i : Nat) (I J x : Obj X) : Obj X :=
  fun q => (Script.sum 0 i (hold Write.bool) (either i I J) q).snd (x q)
def chooseBy (i : Nat) (I J W f g x : Obj X) :=
  Script.call (see i (hold Write.bool) (either i I J) (labelOf i I J x)) W
    (pickAt i I J W f g (labelOf i I J x)) (valueOf i I J x)

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W (i+1))
include a₀ b₀

theorem inject [Deep i] (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    TermAt E (code i I J r x) (coproduct i I J) :=
  pack (bit E) (branchType a₀ b₀) (sideAt E r) (x₀.conv (chooseSide a₀ b₀ r).rev)

variable (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include p₀ q₀ w₀

theorem selectAt [Deep i] (x₀ : TermAt E x (coproduct i I J)) :
    TermAt E (chooseBy i I J W f g x) W := by
  let t := bit E
  let d := branchType a₀ b₀
  let v := proj₁ t d x₀
  exact use (mapType t d v) w₀ (atBit a₀ b₀ w₀ p₀ q₀ v) (proj₂ t d x₀)

theorem selectBeta [Deep i] (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    EqAt E (chooseBy i I J W f g (code i I J r x)) (Script.call (if r then I else J) W (if r then f else g) x) W := by
  let t := bit E
  let d := branchType a₀ b₀
  let o := sideAt E r
  let h := x₀.conv (chooseSide a₀ b₀ r).rev
  let y₀ := inject a₀ b₀ r x₀
  let u₀ := proj₁ t d y₀
  let v₀ := firstBeta t d o h
  let h₀ := sameBody t (motiveTy a₀ b₀ w₀)
    (atBit (a₀.wk t.drop) (b₀.wk t.drop) (w₀.wk t.drop) (p₀.pull t.drop)
      (q₀.pull t.drop) t.var) o u₀ v₀.rev
  let e := (proj₂ t d y₀).conv (imageSame t d u₀ v₀)
  let q := h₀.rev.thenEq (atTag a₀ b₀ w₀ p₀ q₀ r)
  let a := arrowAlong (imageSame t d u₀ v₀).rev w₀.same q.first.same e.same
  exact a.rev.thenEq (arrowAlong (chooseSide a₀ b₀ r) w₀.same q (secondBeta t d o h))

end

end Duplex

end Annotated.Layered.Mahlo.ObjectTrees.Free.Width
