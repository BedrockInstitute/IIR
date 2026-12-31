module

public import IIR.LeastHeight.Start

@[expose] public section

set_option autoImplicit false

/-! A formula language for the last universe. Both the labels of the
width and its arguments are data. No quantification over U (i+1). -/
namespace Annotated.Layered.StableTest.Width
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {C T : Obj X}
  {D : Grid X} {M : Room X}

structure Ops (X : Type) where
  light : Obj X
  opposite : X → Term → Term
  joint : X → Term → Term → Term
  total : X → Term → Term → Term

namespace Ops
variable (s : Ops X)
def to (m : Y → X) : Ops Y :=
  ⟨s.light ∘ m,s.opposite ∘ m,s.joint ∘ m,s.total ∘ m⟩
def deny (x : Obj X) : Obj X := fun p => s.opposite p (x p)
def meet (x y : Obj X) : Obj X := fun p => s.joint p (x p) (y p)
def each (I f : Obj X) : Obj X := fun p => s.total p (I p) (f p)
end Ops

variable {s : Ops X}
structure Syntax (E : Base X) (i : Nat) (C T : Obj X) (s : Ops X) : Prop where
  content : Form E C (i+1)
  syntaxTy : Form E T (i+1)
  light : TermAt E s.light T
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L ((s.to m).deny x) (T ∘ m)
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L y (T ∘ m) → TermAt L ((s.to m).meet x y) (T ∘ m)
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f : Obj Y}, Arrow L E m →
    TermAt L I (Marks i (C ∘ m)) → TermAt L f (line (Slots i (C ∘ m) I) (T ∘ m)) →
    TermAt L ((s.to m).each I f) (T ∘ m)

theorem Syntax.pull (h : Syntax E i C T s) (r : Arrow L E m) :
    Syntax L i (C ∘ m) (T ∘ m) (s.to m) :=
  ⟨h.content.wk r,h.syntaxTy.wk r,h.light.pull r,fun a => h.deny (r.comp a),
   fun a => h.meet (r.comp a),fun a => h.each (r.comp a)⟩

structure Logic (E : Base X) (i : Nat) (C T : Obj X) (s : Ops X) (M : Room X) (D : Grid X) : Prop where
  syntaxAt : Syntax E i C T s
  site : Site E (i+1) M
  fixed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
    TermAt L f (T ∘ m) → Fixed L (M.to m) (i+1) (Annotated.Layered.Mahlo.Place.right (D ∘ m) f)
  light : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (M.to m) w → Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) (s.light ∘ m)) w
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x w : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → Here L (M.to m) w →
    (Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) ((s.to m).deny x)) w ↔ Has L (Annotated.Layered.Mahlo.Place.no (M.to m) (Annotated.Layered.Mahlo.Place.right (D ∘ m) x)) w)
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L y (T ∘ m) → Here L (M.to m) w →
    (Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) ((s.to m).meet x y)) w ↔
      Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) x) w ∧ Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) y) w)
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f w : Obj Y}, Arrow L E m →
    TermAt L I (Marks i (C ∘ m)) → TermAt L f (line (Slots i (C ∘ m) I) (T ∘ m)) →
    Here L (M.to m) w →
    (Has L (Annotated.Layered.Mahlo.Place.right (D ∘ m) ((s.to m).each I f)) w ↔
      Has L (gather (Slots i (C ∘ m) I) (hi (D ∘ m) (Slots i (C ∘ m) I) (T ∘ m) f)) w)

theorem Logic.pull (h : Logic E i C T s M D) (r : Arrow L E m) :
    Logic L i (C ∘ m) (T ∘ m) (s.to m) (M.to m) (D ∘ m) :=
  ⟨h.syntaxAt.pull r,h.site.pull r,fun a => h.fixed (r.comp a),fun a => h.light (r.comp a),
    fun a => h.deny (r.comp a),fun a => h.meet (r.comp a),fun a => h.each (r.comp a)⟩

end Annotated.Layered.StableTest.Width

section
set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

/-! Local reasoning about displayed predicates. The semantic action on a
substitution is mentioned in each conclusion. No family of all formulas
in a fixed universe is required. -/

theorem repPull (h : Say E i P) (r : Arrow L E m) : Say L i (P.alongMap m) := by
  obtain ⟨_,k⟩ := h
  exact ⟨_,k.pull r⟩

theorem persist (h : Say E i P) (r : Arrow L E m) (v : P E id) : P L m := by
  obtain ⟨_,d⟩ := h
  exact (d.read r).mp (((d.read (.refl _)).mpr v).pull r)

theorem liftTo [Fits j] (h : Say E i P) (b : i ≤ j) : Say E j P := by
  obtain ⟨A,k⟩ := h
  refine ⟨line (K (unit j)) A,(funSpace (one E j) k.form).level (Nat.max_eq_left b),?_⟩
  intro Y L m r
  refine Iff.trans ?_ (k.read r)
  let H := one L j
  let G := k.form.wk r
  exact ⟨fun z => Able.arg z H G ⟨_,sole L j⟩,
    fun z => Able.abstract H G (z.pull H.drop)⟩

def Coin (E : Base X) (i : Nat) (A x y : Obj X) := Able E (Tall.pathAt i A x y)

namespace Coin
theorem pull (e : Coin E i A x y) (r : Arrow L E m) :
    Coin L i (A ∘ m) (x ∘ m) (y ∘ m) := Able.pull e r

variable [Fits i] [Fits j]
theorem refl (h : Form E A i) (s : TermAt E x A) : Coin E i A x x :=
  ⟨_,reflexive h s⟩

theorem ofEq (h : Form E A i) (s : TermAt E x A) (d : EqAt E x y A) :
    Coin E i A x y := ⟨_,(reflexive h s).conv (Tall.pathLast h s d)⟩

theorem lift (e : Coin E i A x y) (h : Form E A i)
    (sx : TermAt E x A) (sy : TermAt E y A) {D : Family X}
    (f : Form h.bind D j) (p : Able E (fill D x)) : Able E (fill D y) := by
  obtain ⟨_,a⟩ := e
  obtain ⟨_,b⟩ := p
  exact ⟨_,Tall.carryAt h f sx sy a b⟩

theorem subst (e : Coin E i A x y) (h : Form E A i)
    (sx : TermAt E x A) (sy : TermAt E y A) (f : Say h.bind j V)
    (p : V E (fun u => (u,x u))) : V E (fun u => (u,y u)) := by
  obtain ⟨d,b⟩ := f
  exact (b.read (insertOver (.refl E) h sy)).mp
    (e.lift h sx sy b.form ((b.read (insertOver (.refl E) h sx)).mpr p))

theorem rev (e : Coin E i A x y) (h : Form E A i)
    (sx : TermAt E x A) (sy : TermAt E y A) : Coin E i A y x :=
  e.lift h sx sy (idForm (h.wk h.drop) h.var (sx.pull h.drop)) (refl h sx)

theorem trans (e : Coin E i A x y) (d : Coin E i A y z) (h : Form E A i)
    (sx : TermAt E x A) (sy : TermAt E y A) (sz : TermAt E z A) : Coin E i A x z :=
  d.lift h sy sz (idForm (h.wk h.drop) (sx.pull h.drop) h.var) e
end Coin

end Annotated.Layered.Tableau

end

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
variable {A B C T s t a b c u v z f g n F I J p q x y : Obj X} {i j k l : Nat}

section
/-! Dependent Boolean elimination at level zero, including the open empty case. -/
def grant (a : Obj X) : Obj X := fun r => ident 0 bool (a r) yes
def fair (a b : Obj X) : Obj X := fun r => a r ⟶ b r
def splitBit (D : Family X) (y n t : Obj X) : Obj X :=
  fun r => choose 0 (fn bool (U 0) (fun u => D (r,u))) (y r) (n r) (t r)

theorem granted (p : Bit E a) : Form E (grant a) 0 :=
  idForm (bit E) p (trueBit E)

theorem grantEq (h : EqAt E a b (K bool)) : Same E (grant a) (grant b) 0 :=
  sameFill (bit E) (granted (bit E).var) h.first h.second h

variable {D : Family X} (d : Form (bit E).bind D 0)
  (y₀ : TermAt E y (fill D (K yes))) (n₀ : TermAt E n (fill D (K no)))
include d y₀ n₀

theorem splitAtBit (t₀ : Bit E t) : TermAt E (splitBit D y n t) (fill D t) :=
  (byBit (chooseType (bit E) d)
    (y₀.conv (letType (bit E) d (trueBit E)).rev)
    (n₀.conv (letType (bit E) d (falseBit E)).rev) t₀).conv
    (letType (bit E) d t₀)

theorem splitYes : EqAt E (splitBit D y n (K yes)) y (fill D (K yes)) :=
  (bitBeta (chooseType (bit E) d)
    (y₀.conv (letType (bit E) d (trueBit E)).rev)
    (n₀.conv (letType (bit E) d (falseBit E)).rev) true).conv
    (letType (bit E) d (trueBit E))

theorem splitNo : EqAt E (splitBit D y n (K no)) n (fill D (K no)) :=
  (bitBeta (chooseType (bit E) d)
    (y₀.conv (letType (bit E) d (trueBit E)).rev)
    (n₀.conv (letType (bit E) d (falseBit E)).rev) false).conv
    (letType (bit E) d (falseBit E))

omit d y₀ n₀ in
theorem bitProof (d₀ : Form (bit E).bind D 0) (h : Able E (fill D (K yes)))
    (k : Able E (fill D (K no))) (t₀ : Bit E t) : Able E (fill D t) := by
  obtain ⟨_,r⟩ := h
  obtain ⟨_,s⟩ := k
  exact ⟨_,splitAtBit d₀ r s t₀⟩
def codeOff (a : Term) := fn bool (U 0)
  (fun b => choose 1 (fn bool (U 1) fun _ => U 0) a (unit 0) b)
def off (A e : Obj X) : Obj X :=
  fun x => transport 0 0 bool (codeOff (A x)) no yes (e x) (star 0)

omit d y₀ n₀ in
theorem offAt (h : Form E A 0) (r : TermAt E p (grant (K no))) :
    TermAt E (off A p) A := by
  let b := bit E
  let s := branchAt (univ b.bind 0) (h.wk b.drop) (one _ 0) b.var
  let l := (letType b s (falseBit E)).thenEq (branchRight (univ E 0) h (one E 0))
  let u := (letType b s (trueBit E)).thenEq (branchLeft (univ E 0) h (one E 0))
  exact (move b (chooseType b s) (falseBit E) (trueBit E) r ((sole E 0).conv l.rev)).conv u

end

section
/-! Path induction where both the Boolean argument and the evidence occur
in the motive. No elimination into a family of types is required. -/
def fromYes (t : Obj X) : Obj X := fun r => ident 0 bool yes (t r)
def baseYes {X : Type} : Obj X := K (refl 0 bool yes)
theorem edge (b : Bit E a) : Form E (fromYes a) 0 :=
  idForm (bit E) (trueBit E) b
theorem baseAt (E : Base X) : TermAt E baseYes (fromYes (K yes)) :=
  reflexive (bit E) (trueBit E)

def motion (D : Family (X × Word)) : Obj X :=
  fun r => lam bool (fun b => ident 0 bool yes b ⟶ U 0)
    (fun b => fn (ident 0 bool yes b) (U 0) fun p => D ((r,b),p))
def twice (D : Family (X × Word)) (b p : Obj X) : Obj X :=
  fun r => D ((r,b r),p r)

variable {D : Family (X × Word)}
  (d : Form (edge (bit E).var).bind D 0)
include d

theorem motionAt : TermAt E (motion D) (atPath 0 0 (K bool) (K yes)) :=
  lambda (bit E) (funSpace (edge (bit E).var) (univ _ 0))
    (chooseType (edge (bit E).var) d)

theorem motionBeta (b₀ : Bit E b) (p₀ : TermAt E p (fromYes b)) :
    Same E (fun r => Write.result 0 0 bool yes (motion D r) (b r) (p r)) (twice D b p) 0 := by
  let u := edge (bit E).var
  let z := beta (bit E) (funSpace u (univ _ 0)) (chooseType u d) b₀
  let h := b₀.insert (bit E)
  let t := d.wk (h.pair u)
  exact (arrowEq (edge b₀) (univ E 0) z p₀ p₀.same).thenEq (letType (edge b₀) t p₀)

theorem pathProof (r : Able E (twice D (K yes) baseYes))
    (b₀ : Bit E b) (p₀ : TermAt E p (fromYes b)) : Able E (twice D b p) := by
  obtain ⟨_,z⟩ := r
  exact ⟨_,(Script.path (bit E) (trueBit E) (motionAt d)
    (z.conv (motionBeta d (trueBit E) (baseAt E)).rev) b₀ p₀).conv (motionBeta d b₀ p₀)⟩

end

section
/-! Pointwise uniqueness at the positive bit. For a variable end point
we define a map on paths by Boolean elimination. At yes it is constant,
and its homotopy to the identity is given by path induction. -/
def normFamily {X : Type} : Family X := fair (fromYes Prod.snd) (fromYes Prod.snd)
def posMap {X : Type} : Obj X :=
  funOf (fromYes (K yes)) (fromYes (K yes)) baseYes
def negMap {X : Type} : Obj X :=
  funOf (fromYes (K no)) (fromYes (K no)) Prod.snd
def normalizer (t : Obj X) := splitBit normFamily posMap negMap t
def normalized (t p : Obj X) := call (fromYes t) (fromYes t) (normalizer t) p
def homotopy {X : Type} : Family (X × Word) :=
  fun r => ident 0 (fromYes (fun s : (X × Word) × Word => s.1.2) r)
    (normalized (fun s : (X × Word) × Word => s.1.2) Prod.snd r) r.2

theorem normForm (E : Base X) : Form (bit E).bind normFamily 0 :=
  funSpace (edge (bit E).var) (edge (bit E).var)
theorem posAt (E : Base X) : TermAt E posMap (fill normFamily (K yes)) :=
  let h := edge (trueBit E)
  funLam h h (baseAt h.bind)
theorem negAt (E : Base X) : TermAt E negMap (fill normFamily (K no)) :=
  let h := edge (falseBit E)
  funLam h h h.var

theorem normalizedAt (s : Bit E t) (p₀ : TermAt E p (fromYes t)) :
    TermAt E (normalized t p) (fromYes t) :=
  use (edge s) (edge s) (splitAtBit (normForm E) (posAt E) (negAt E) s) p₀

theorem normalizedYes (p₀ : TermAt E p (fromYes (K yes))) :
    EqAt E (normalized (K yes) p) baseYes (fromYes (K yes)) := by
  let h := edge (trueBit E)
  let q := splitYes (normForm E) (posAt E) (negAt E)
  exact (arrowEq h h q p₀ p₀.same).thenEq (beta h (h.wk h.drop) (baseAt _) p₀)

theorem sameLoop (p₀ : TermAt E p (fromYes (K yes))) :
    Coin E 0 (fromYes (K yes)) baseYes p := by
  let h := edge (bit E).var
  let z := idForm (h.wk h.drop) (normalizedAt ((bit E).var.pull h.drop) h.var) h.var
  have d : Form h.bind homotopy 0 := z
  let a := edge (trueBit E)
  let e := normalizedYes (baseAt E)
  let w := Coin.ofEq a e.first e
  have t : Coin E 0 (fromYes (K yes)) (normalized (K yes) p) p :=
    pathProof d w (trueBit E) p₀
  let k := normalizedYes p₀
  exact (Coin.ofEq a k.second k.rev).trans t a k.second k.first p₀

end

section
/-! Eliminate an arbitrary proof of a Boolean test only into small types. -/
def twin (a : Obj X) : Family (X × Word) :=
  fun r => ident 0 (grant a r.1.1) r.1.2 r.2
def pin (a : Obj X) : Obj X :=
  fun r => pi (grant a r) (fun p => pi (grant a r) fun q => ident 0 (grant a r) p q)
def pinOnce (a p : Obj X) : Obj X :=
  fun r => pi (grant a r) (fun q => ident 0 (grant a r) (p r) q)

theorem twinAt (a₀ : Bit E a) :
    Form ((granted a₀).wk (granted a₀).drop).bind (twin a) 0 := by
  let h := granted a₀
  let k := h.wk h.drop
  exact idForm (k.wk k.drop) (h.var.pull k.drop) k.var

theorem pinAt (a₀ : Bit E a) : Form E (pin a) 0 := by
  let h := granted a₀
  exact makePi h (makePi (h.wk h.drop) (twinAt a₀))

theorem pinYes (E : Base X) : Able E (pin (K yes)) := by
  let h := granted (trueBit E)
  let k := h.wk h.drop
  let p := h.var.pull k.drop
  let z := edge (trueBit k.bind)
  let l := sameLoop p
  let r := sameLoop k.var
  let e := (l.rev z (baseAt _) p).trans r z p (baseAt _) k.var
  obtain ⟨_,t⟩ := e
  let v := twinAt (trueBit E)
  exact ⟨_,lambda h (makePi k v) (lambda k v t)⟩

theorem pinNo (E : Base X) : Able E (pin (K no)) := by
  let h := granted (falseBit E)
  let k := h.wk h.drop
  let v := makePi k (twinAt (falseBit E))
  exact ⟨_,lambda h v (offAt v h.var)⟩

theorem unique (a₀ : Bit E a) (p₀ : TermAt E p (grant a)) (q₀ : TermAt E q (grant a)) :
    Coin E 0 (grant a) p q := by
  obtain ⟨_,h⟩ := bitProof (pinAt (bit E).var) (pinYes E) (pinNo E) a₀
  let k := granted a₀
  let v := twinAt a₀
  let f := applyTerm k (makePi (k.wk k.drop) v) h p₀
  exact ⟨_,applyTerm k (v.wk ((p₀.insert k).pair (k.wk k.drop))) f q₀⟩

end

section
/-! Short-circuit conjunction where the second query can inspect
the proof of the first. Its output is a single Boolean. -/
def choices (b : Obj X) := fair (grant b) (K bool)
def showAt (b f p : Obj X) := call (grant b) (K bool) f p
def openYes {X : Type} : Obj X :=
  funOf (choices (K yes)) (K bool) (showAt (K yes) Prod.snd baseYes)
def openNo {X : Type} : Obj X := funOf (choices (K no)) (K bool) (K no)
def select (b : Obj X) := splitBit (fair (choices Prod.snd) (K bool)) openYes openNo b
def gate (b f : Obj X) := call (choices b) (K bool) (select b) f

theorem choicesAt (b₀ : Bit E b) : Form E (choices b) 0 :=
  funSpace (granted b₀) (bit E)
theorem showAtBit (b₀ : Bit E b) (f₀ : TermAt E f (choices b)) (p₀ : TermAt E p (grant b)) :
    Bit E (showAt b f p) :=
  use (granted b₀) (bit E) f₀ p₀

theorem openYesAt (E : Base X) :
    TermAt E openYes (fair (choices (K yes)) (K bool)) :=
  let a := choicesAt (trueBit E)
  funLam a (bit E) (showAtBit (trueBit _) a.var (baseAt _))

theorem openNoAt (E : Base X) :
    TermAt E openNo (fair (choices (K no)) (K bool)) :=
  funLam (choicesAt (falseBit E)) (bit E) (falseBit _)

theorem gateAt (b₀ : Bit E b) (f₀ : TermAt E f (choices b)) : Bit E (gate b f) :=
  let k := funSpace (choicesAt (bit E).var) (bit _)
  use (choicesAt b₀) (bit E) (splitAtBit k (openYesAt E) (openNoAt E) b₀) f₀

theorem gateYes (f₀ : TermAt E f (choices (K yes))) :
    EqAt E (gate (K yes) f) (showAt (K yes) f baseYes) (K bool) := by
  let k := funSpace (choicesAt (bit E).var) (bit _)
  let h := choicesAt (trueBit E)
  let e := arrowEq h (bit E) (splitYes k (openYesAt E) (openNoAt E)) f₀ f₀.same
  exact e.thenEq (beta h (bit _) (showAtBit (trueBit _) h.var (baseAt _)) f₀)

theorem gateNo (f₀ : TermAt E f (choices (K no))) :
    EqAt E (gate (K no) f) (K no) (K bool) := by
  let k := funSpace (choicesAt (bit E).var) (bit _)
  let h := choicesAt (falseBit E)
  let e := arrowEq h (bit E) (splitNo k (openYesAt E) (openNoAt E)) f₀ f₀.same
  exact e.thenEq (beta h (bit _) (falseBit _) f₀)

end

section
/-! The two path components behind one accepted mask. -/
def stamp (b f : Obj X) : Obj X :=
  funOf (grant b) (K (U 0)) (grant (showAt (b ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd))
def tags (b f : Obj X) := sum 0 0 (grant b) (stamp b f)
def ticket (b f : Obj X) : Obj X := fun r => (tags b f r).ty
def bothKeys (b f p q : Obj X) : Obj X := fun r => (tags b f r).pair (p r) (q r)
def firstKey (b f z : Obj X) : Obj X := fun r => (tags b f r).fst (z r)
def lastKey (b f z : Obj X) : Obj X := fun r => (tags b f r).snd (z r)

variable (b₀ : Bit E b) (f₀ : TermAt E f (choices b))
include b₀ f₀

theorem stampAt : TermAt E (stamp b f) (fair (grant b) (K (U 0))) :=
  let a := granted b₀
  chooseType a (granted (showAtBit (b₀.pull a.drop) (f₀.pull a.drop) a.var))

theorem stampBeta (p₀ : TermAt E p (grant b)) :
    Same E (call (grant b) (K (U 0)) (stamp b f) p) (grant (showAt b f p)) 0 :=
  let a := granted b₀
  letType a (granted (showAtBit (b₀.pull a.drop) (f₀.pull a.drop) a.var)) p₀

theorem ticketForm : Form E (ticket b f) 0 :=
  sumForm (granted b₀) (stampAt b₀ f₀)
theorem assemble (p₀ : TermAt E p (grant b)) (q₀ : TermAt E q (grant (showAt b f p))) :
    TermAt E (bothKeys b f p q) (ticket b f) :=
  pack (granted b₀) (stampAt b₀ f₀) p₀ (q₀.conv (stampBeta b₀ f₀ p₀).rev)

theorem firstKeyAt (z₀ : TermAt E z (ticket b f)) : TermAt E (firstKey b f z) (grant b) :=
  proj₁ (granted b₀) (stampAt b₀ f₀) z₀
theorem lastKeyAt (z₀ : TermAt E z (ticket b f)) :
    TermAt E (lastKey b f z) (grant (showAt b f (firstKey b f z))) :=
  (proj₂ (granted b₀) (stampAt b₀ f₀) z₀).conv (stampBeta b₀ f₀ (firstKeyAt b₀ f₀ z₀))

end

end Annotated.Layered.Ground.Width
