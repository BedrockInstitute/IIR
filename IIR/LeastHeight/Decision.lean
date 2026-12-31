module

public import IIR.LeastHeight.Start

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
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
end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

/-! The flag eliminator branches over a variable of the object theory.
It applies even when the result lives in the last displayed universe. -/
theorem splitBit [Fits j] (h : Bit E x) (t : Form E A j)
    (pos : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Coin L 0 (K Write.bool) (x ∘ m) (K yes) → Able L (A ∘ m))
    (neg : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Coin L 0 (K Write.bool) (x ∘ m) (K no) → Able L (A ∘ m)) : Able E A := by
  let b₀ := bit E
  let D := (funSpace (idForm (bit _) (h.pull b₀.drop) b₀.var)
    (t.wk b₀.drop)).level (Nat.zero_max j)
  let C := chooseType b₀ D
  let l := idForm b₀ h (trueBit E)
  let r := idForm b₀ h (falseBit E)
  obtain ⟨_,v⟩ := Able.abstract l t (pos l.drop ⟨_,l.var⟩)
  obtain ⟨_,w⟩ := Able.abstract r t (neg r.drop ⟨_,r.var⟩)
  let g := (byBit C (v.conv (letType b₀ D (trueBit E)).rev)
    (w.conv (letType b₀ D (falseBit E)).rev) h).conv (letType b₀ D h)
  exact Able.arg ⟨_,g⟩ (idForm b₀ h h) t (Coin.refl b₀ h)

theorem byFlag [Fits j] (h : Bit E x) (t : Say E j P)
    (pos : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Coin L 0 (K Write.bool) (x ∘ m) (K yes) → P L m)
    (neg : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Coin L 0 (K Write.bool) (x ∘ m) (K no) → P L m) : P E id := by
  obtain ⟨_,c⟩ := t
  exact c.now.mp (splitBit h c.form (fun r e => (c.read r).mpr (pos r e))
    (fun r e => (c.read r).mpr (neg r e)))

theorem impossible [Low j] (e : Coin E 0 (K Write.bool) (K yes) (K no))
    (t : Say E j P) : P E id := by
  obtain ⟨_,c⟩ := t
  obtain ⟨_,d⟩ := e
  exact c.now.mp ⟨_,Ground.voidAt c.form d⟩

end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

/-! Tagged alternatives. Even an open tag may be eliminated into
an arbitrary representable predicate. No extraction of a ground tag. -/
def alike (i : Nat) (A x y : Obj X) : Question X :=
  Question.yes (Tall.pathAt i A x y)

theorem sayCoin [Fits i] (h : Form E A i) (a : TermAt E x A) (b : TermAt E y A) :
    Say E i (alike i A x y) := Say.embody (idForm h a b)

def alternatives (P Q : Question X) : Question X :=
  Question.one (K Write.bool)
    (Question.join (Question.send (alike 0 (K Write.bool) Prod.snd (K yes)) (P.alongMap Prod.fst))
    (Question.send (alike 0 (K Write.bool) Prod.snd (K no)) (Q.alongMap Prod.fst)))

theorem options [Fits j] (p : Say E j P) (q : Say E j Q) :
    Say E j (alternatives P Q) := by
  let d := bit E
  have y₀ := liftTo (sayCoin (bit _) d.var (trueBit _)) (Nat.zero_le j)
  have n₀ := liftTo (sayCoin (bit _) d.var (falseBit _)) (Nat.zero_le j)
  exact Say.reply d ((y₀.arrow (repPull p d.drop)).pair (n₀.arrow (repPull q d.drop))) (Nat.zero_le _)

theorem onLeft [Low j] (p : Say E j P) (q : Say E j Q)
    (v : P E id) : alternatives P Q E id := by
  refine ⟨_,trueBit _,?_,?_⟩
  · intro Y L m r _
    exact persist (P := P) (m := m) p r v
  · intro Y L m r d
    exact impossible d (repPull q r)

theorem onRight [Low j] (p : Say E j P) (q : Say E j Q)
    (v : Q E id) : alternatives P Q E id := by
  refine ⟨_,falseBit _,?_,?_⟩
  · intro Y L m r d
    have g : Coin L 0 (K Write.bool) (K no) (K yes) := d
    exact impossible (g.rev (bit L) (falseBit L) (trueBit L)) (repPull p r)
  · intro Y L m r _
    exact persist (P := Q) (m := m) q r v

theorem byCases [Fits j] {R : Question X} (v : alternatives P Q E id) (t : Say E j R)
    (hl : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → P L m → R L m)
    (hr : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → Q L m → R L m) :
    R E id := by
  obtain ⟨u,u₀,p,q⟩ := v
  exact byFlag u₀ t (fun r e => hl r (p r e)) (fun r e => hr r (q r e))
end Annotated.Layered.Ground.Tableau

namespace Annotated.Layered.Ground.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

open Annotated.Counting
variable {r u k : Obj X}

/-! Case analysis at the displayed level does not form a type in level j+1.
The successor proof is in an open context with the predecessor available. -/
theorem twoCases [Fits j] (d : Say (nat E).bind j V)
    (b : V E (fun x => (x,Counting.zero)))
    (c : V (nat E).bind (fun p => (p.1,Counting.next p.2)))
    (h : Num E u) : V E (fun x => (x,u x)) := by
  obtain ⟨D,e⟩ := d
  let a₀ := nat E
  obtain ⟨_,b₀⟩ := (e.read (insertOver (.refl E) a₀ (start E))).mpr b
  obtain ⟨_,c₀⟩ := (e.read (insertOver a₀.drop a₀ (increment a₀.var))).mpr c
  exact (e.read (insertOver (.refl E) a₀ h)).mp ⟨_,Tall.splitAt e.form b₀ c₀ h⟩

def Seq (A : Obj X) := line (K ℕᵢ) A
def time (A r k : Obj X) := call (K ℕᵢ) A r k
def startWith (A t : Obj X) := funOf (K ℕᵢ) A (t ∘ Prod.fst)
def skip (A r : Obj X) := funOf (K ℕᵢ) A (time (A ∘ Prod.fst) (r ∘ Prod.fst) (succ Prod.snd))
def push (j : Nat) (A t r : Obj X) :=
  funOf (K ℕᵢ) A (fun p => Nova.chooseNat j (fun _ => A p.1) (t p.1)
    (fun k => val ℕᵢ (A p.1) (r p.1) k) p.2)

variable (h : Form E A j)
include h
theorem sequences : Form E (Seq A) j := (funSpace (nat E) h).level (Nat.zero_max j)

theorem readAt (R : TermAt E r (Seq A)) (u₀ : Num E u) :
    TermAt E (time A r u) A := use (nat E) h R u₀

theorem constant (s : TermAt E t A) : TermAt E (startWith A t) (Seq A) :=
  funLam (nat E) h (s.pull (nat E).drop)
theorem constantEq (s : TermAt E t A) (u₀ : Num E u) :
    EqAt E (time A (startWith A t) u) t A :=
  beta (nat E) (h.wk (nat E).drop) (s.pull (nat E).drop) u₀

theorem tail (R : TermAt E r (Seq A)) : TermAt E (skip A r) (Seq A) :=
  let d := nat E
  funLam d h (readAt (h.wk d.drop) (R.pull d.drop) (increment d.var))
theorem tailEq (R : TermAt E r (Seq A)) (u₀ : Num E u) :
    EqAt E (time A (skip A r) u) (time A r (succ u)) A :=
  let d := nat E
  beta d (h.wk d.drop) (readAt (h.wk d.drop) (R.pull d.drop) (increment d.var)) u₀

variable [Fits j] (s : TermAt E t A) (R : TermAt E r (Seq A))
include s R

theorem putAt (u₀ : Num E u) :
    TermAt E (fun p => Nova.chooseNat j (fun _ => A p) (t p)
      (fun k => val ℕᵢ (A p) (r p) k) (u p)) A :=
  let d := nat E
  Tall.splitAt (h.wk d.drop) s (readAt (h.wk d.drop) (R.pull d.drop) d.var) u₀

theorem pushAt : TermAt E (push j A t r) (Seq A) :=
  let d := nat E
  funLam d h (putAt (h.wk d.drop) (s.pull d.drop) (R.pull d.drop) d.var)

theorem putEq (u₀ : Num E u) :
    EqAt E (time A (push j A t r) u)
      (fun p => Nova.chooseNat j (fun _ => A p) (t p)
        (fun k => val ℕᵢ (A p) (r p) k) (u p)) A :=
  let d := nat E
  beta d (h.wk d.drop) (putAt (h.wk d.drop) (s.pull d.drop) (R.pull d.drop) d.var) u₀

theorem headEq : EqAt E (time A (push j A t r) (K Counting.zero)) t A :=
  let d := nat E
  (putEq h s R (start E)).thenEq
    (Tall.splitZero (h.wk d.drop) s (readAt (h.wk d.drop) (R.pull d.drop) d.var))

theorem restEq (u₀ : Num E u) :
    EqAt E (time A (push j A t r) (succ u)) (time A r u) A :=
  let d := nat E
  (putEq h s R (increment u₀)).thenEq
    (Tall.splitNext (h.wk d.drop) s (readAt (h.wk d.drop) (R.pull d.drop) d.var) u₀)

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

open Annotated.Counting
open Annotated.Layered.Mahlo.Place (Row Grid atW cell)
variable {r u k v s : Obj X} {H : Grid X} {D : Row X}
/-! A validation of all finite paths using an arbitrary displayed
relation on the ambient carrier. The relation need not be decidable. -/
structure Graph (E : Base X) (j : Nat) (A : Obj X) (H : Grid X) (D : Row X) : Prop where
  domain : Form E A j
  edge : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → TermAt L y (A ∘ m) → Form L (cell (H ∘ m) x y) j
  localAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → Form L (atW (D ∘ m) x) j

def arc (A : Obj X) (H : Grid X) (r k : Obj X) :=
  cell H (time A r k) (time A r (succ k))

def Steps (E : Base X) (A : Obj X) (H : Grid X) (r u : Obj X) :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃k : Obj Y⦄, Arrow L E m → Num L k →
    Able L (Tall.Earlier k (u ∘ m)) → Able L (arc (A ∘ m) (H ∘ m) (r ∘ m) k)

def Valid (E : Base X) (j : Nat) (A : Obj X) (H : Grid X) (D : Row X) (t : Obj X) :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃r u : Obj Y⦄, Arrow L E m →
    TermAt L r (Seq (A ∘ m)) → Num L u →
    Coin L j (A ∘ m) (t ∘ m) (time (A ∘ m) r (K Counting.zero)) →
    Steps L (A ∘ m) (H ∘ m) r u → Able L (atW (D ∘ m) (time (A ∘ m) r u))

theorem Steps.pull (s : Steps E A H r u) (g : Arrow L E m) :
    Steps L (A ∘ m) (H ∘ m) (r ∘ m) (u ∘ m) :=
  fun _ _ _ _ f => s (g.comp f)

theorem Valid.pull (s : Valid E j A H D t) (g : Arrow L E m) :
    Valid L j (A ∘ m) (H ∘ m) (D ∘ m) (t ∘ m) :=
  fun _ _ _ _ _ f => s (g.comp f)

namespace Graph
variable (g : Graph E j A H D)
include g

theorem pull (f : Arrow L E m) : Graph L j (A ∘ m) (H ∘ m) (D ∘ m) :=
  ⟨g.domain.wk f,fun r => g.edge (f.comp r),fun r => g.localAt (f.comp r)⟩

theorem edgeAt (x₀ : TermAt E x A) (y₀ : TermAt E y A) : Form E (cell H x y) j :=
  g.edge (.refl E) x₀ y₀

theorem check (x₀ : TermAt E x A) : Form E (atW D x) j :=
  g.localAt (.refl E) x₀

theorem arcAt (r₀ : TermAt E r (Seq A)) (k₀ : Num E k) : Form E (arc A H r k) j :=
  g.edgeAt (readAt g.domain r₀ k₀) (readAt g.domain r₀ (increment k₀))

theorem saySteps (r₀ : TermAt E r (Seq A)) (u₀ : Num E u) :
    Say E j (fun L m => Steps L (A ∘ m) (H ∘ m) (r ∘ m) (u ∘ m)) := by
  let d := nat E
  let q := Say.send (Say.embody (Tall.earlier d.var (u₀.pull d.drop)))
    (Say.embody ((g.pull d.drop).arcAt (r₀.pull d.drop) d.var))
  refine (Say.each d (q.transport (Nat.zero_max j)) (Nat.zero_le _)).congr ?_
  intro Y L m f
  constructor
  · intro a Z J n k r s z
    exact a r s (.refl _) z
  · intro a Z J n k r s T I l w z
    exact a (r.comp w) (s.pull w) z

theorem sayValid [Fits j] (t₀ : TermAt E t A) :
    Say E j (fun L m => Valid L j (A ∘ m) (H ∘ m) (D ∘ m) (t ∘ m)) := by
  let d := sequences g.domain
  let e := nat d.bind
  let f := d.drop.comp e.drop
  let b := g.pull f
  let r₀ := d.var.pull e.drop
  let s := sayCoin b.domain (t₀.pull f) (readAt b.domain r₀ (start _))
  let v := b.saySteps r₀ e.var
  let l := Say.embody (b.check (readAt b.domain r₀ e.var))
  refine (Say.each d (Say.each e (s.arrow (v.arrow l)) (Nat.zero_le _)) (Nat.le_refl _)).congr ?_
  intro Y L m f₀
  constructor
  · intro a Z J n r u p q w y z
    exact a p q (.refl _) w (.refl _) y (.refl _) z
  · intro a Z J n r p q T I l u b₀ w U J' n' p' y T' K o f' z
    exact a (((p.comp b₀).comp p').comp f') (q.pull ((b₀.comp p').comp f'))
      (w.pull (p'.comp f')) (Able.pull y f') z
end Graph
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

open Annotated.Counting
open Annotated.Layered.Mahlo.Place (Row Grid atW cell)
variable {r u k v s : Obj X} {H : Grid X} {D : Row X}
namespace Graph
variable (g : Graph E j A H D)
include g

theorem localEq (d : EqAt E x y A) : Same E (atW D x) (atW D y) j :=
  sameFill g.domain (g.localAt g.domain.drop g.domain.var) d.first d.second d

theorem edgeEq (d : EqAt E x y A) (e : EqAt E a b A) :
    Same E (cell H x a) (cell H y b) j :=
  let h := g.domain
  (sameFill h (g.edge h.drop h.var (e.first.pull h.drop)) d.first d.second d).thenEq
    (sameFill h (g.edge h.drop (d.second.pull h.drop) h.var) e.first e.second e)

variable [Low j]
theorem travel (p : TermAt E x A) (q : TermAt E y A) (e : Coin E j A x y)
    (v : Able E (atW D x)) : Able E (atW D y) :=
  e.lift g.domain p q (g.localAt g.domain.drop g.domain.var) v

theorem travelEdge (t₀ : TermAt E t A) (p : TermAt E x A) (q : TermAt E y A)
    (e : Coin E j A x y) (v : Able E (cell H t x)) : Able E (cell H t y) :=
  e.lift g.domain p q (g.edge g.domain.drop (t₀.pull g.domain.drop) g.domain.var) v

theorem travelLeft (t₀ : TermAt E t A) (p : TermAt E x A) (q : TermAt E y A)
    (e : Coin E j A x y) (v : Able E (cell H x t)) : Able E (cell H y t) :=
  e.lift g.domain p q (g.edge g.domain.drop g.domain.var (t₀.pull g.domain.drop)) v

theorem roll (p : TermAt E x A) (q : TermAt E y A) (e : Coin E j A x y)
    (v : Valid E j A H D x) : Valid E j A H D y := by
  intro Y L m r u f r₀ u₀ a b
  have k := g.domain.wk f
  exact v f r₀ u₀ ((e.pull f).trans a k (p.pull f) (q.pull f) (readAt k r₀ (start L))) b

theorem vacant (r₀ : TermAt E r (Seq A)) :
    Steps E A H r (K Counting.zero) := by
  intro Y L m k f k₀ h
  obtain ⟨_,w⟩ := Able.byEq h (Tall.noneAt k₀)
  exact ⟨_,Ground.voidAt ((g.pull f).arcAt (r₀.pull f) k₀) w⟩

theorem origin (t₀ : TermAt E t A) (a : Valid E j A H D t) : Able E (atW D t) :=
  let eq := constantEq g.domain t₀ (start E)
  (a (.refl E) (constant g.domain t₀) (start E) (Coin.ofEq g.domain t₀ eq.rev)
    (g.vacant (constant g.domain t₀))).byEq (g.localEq eq)

omit [Low j] in
theorem dropStep (r₀ : TermAt E r (Seq A)) (u₀ : Num E u)
    (h : Steps E A H r (succ u)) : Steps E A H (skip A r) u := by
  intro Y L m k f k₀ t
  let R := r₀.pull f
  let d := g.domain.wk f
  exact (h f (increment k₀) (t.byEq (Tall.belowAt k₀ (u₀.pull f)).rev)).byEq
    ((g.pull f).edgeEq (tailEq d R k₀) (tailEq d R (increment k₀))).rev

end Graph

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

open Annotated.Counting
open Annotated.Layered.Mahlo.Place (Row Grid atW cell)
variable {r u k v s : Obj X} {H : Grid X} {D : Row X}
namespace Graph
variable (g : Graph E j A H D)
include g

variable [Low j]

theorem addStep (t₀ : TermAt E t A) (r₀ : TermAt E r (Seq A)) (u₀ : Num E u)
    (b : Able E (cell H t (time A r (K Counting.zero)))) (c : Steps E A H r u) :
    Steps E A H (push j A t r) (succ u) := by
  intro Y L m k f k₀ y
  let d := nat L
  let w := g.pull f
  let s := t₀.pull f
  let q := r₀.pull f
  let p := pushAt w.domain s q
  let a := Tall.earlier d.var ((increment (u₀.pull f)).pull d.drop)
  let a₁ := (w.pull d.drop).arcAt (p.pull d.drop) d.var
  let a₂ := (funSpace a a₁).level (Nat.zero_max j)
  let r := g.domain.wk f
  refine Able.arg (twoCases (Say.embody a₂) ?_ ?_ k₀) (Tall.earlier k₀ (increment (u₀.pull f)))
    (w.arcAt p k₀) y
  · let e := w.edgeEq (headEq r s q) (restEq r s q (start L))
    exact Able.abstract (Tall.earlier (start L) (increment (u₀.pull f))) (w.arcAt p (start L))
      (((b.pull f).byEq e.rev).pull (Form.drop _))
  · let u₁ := (u₀.pull f).pull d.drop
    let w₁ := w.pull d.drop
    let a₃ := Tall.earlier (increment d.var) (increment u₁)
    let e := w₁.edgeEq (restEq w₁.domain (s.pull d.drop) (q.pull d.drop) d.var)
      (restEq w₁.domain (s.pull d.drop) (q.pull d.drop) (increment d.var))
    let h₀ := (Able.byEq ⟨_,a₃.var⟩ ((Tall.belowAt d.var u₁).pull a₃.drop))
    have j₀ := c ((f.comp d.drop).comp a₃.drop) (d.var.pull a₃.drop) h₀
    exact Able.abstract a₃ (w₁.arcAt (p.pull d.drop) (increment d.var))
      (j₀.byEq (e.rev.pull a₃.drop))

theorem follow (t₀ : TermAt E t A) (x₀ : TermAt E x A)
    (c : Valid E j A H D t) (b : Able E (cell H t x)) : Valid E j A H D x := by
  intro Y L m r u f r₀ u₀ a y
  let w := g.pull f
  let d := w.domain
  let h := t₀.pull f
  have e := w.travelEdge h (x₀.pull f) (readAt d r₀ (start _)) a (b.pull f)
  have v := c f (pushAt d h r₀) (increment u₀) (Coin.ofEq d h (headEq d h r₀).rev)
    (w.addStep h r₀ u₀ e y)
  exact v.byEq (w.localEq (restEq d h r₀ u₀))
end Graph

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

open Annotated.Counting
open Annotated.Layered.Mahlo.Place (Row Grid atW cell)
variable {r u k v s : Obj X} {H : Grid X} {D : Row X}
namespace Graph
variable (g : Graph E j A H D)
include g

/-- Both directions hold on the open carrier. The heap of child proofs
is supplied one substitution at a time. -/
theorem close [Low j] (t₀ : TermAt E t A) (l : Able E (atW D t))
    (next : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (A ∘ m) → Able L (cell (H ∘ m) (t ∘ m) x) →
      Valid L j (A ∘ m) (H ∘ m) (D ∘ m) x) :
    Valid E j A H D t := by
  intro Y L m r u f r₀ u₀ a y
  let w := g.pull f
  let d := nat L
  let w₁ := w.pull d.drop
  let q := r₀.pull d.drop
  let x₀ := readAt w.domain r₀ (start L)
  let prop := (w₁.saySteps q d.var).arrow (Say.embody
    (w₁.check (readAt w₁.domain q d.var)))
  refine (twoCases prop ?_ ?_ u₀) (.refl L) y
  · intro Z J n e _
    exact (w.travel (t₀.pull f) x₀ a (l.pull f)).pull e
  · intro Z J n e c
    let v := w₁.pull e
    let R := q.pull e
    let t₁ := t₀.pull ((f.comp d.drop).comp e)
    let e₀ := d.drop.comp e
    let x₁ := readAt v.domain R (increment (start J))
    let k := d.var.pull e
    have p : Steps J (A ∘ m ∘ Prod.fst ∘ n) (H ∘ m ∘ Prod.fst ∘ n) (r ∘ Prod.fst ∘ n) (succ (Prod.snd ∘ n)) := c
    have b := p (.refl J) (start J) ⟨_,Tall.firstAt k⟩
    let r₁ := (a.pull e₀).rev v.domain t₁ (x₀.pull e₀)
    let h := v.travelLeft x₁ (x₀.pull e₀) t₁ r₁ b
    have z := next (f.comp e₀) x₁ h
    have u₁ := z (.refl J) (tail v.domain R) k
      (Coin.ofEq v.domain x₁ (tailEq v.domain R (start J)).rev) (v.dropStep R k p)
    exact u₁.byEq (v.localEq (tailEq v.domain R k))

end Graph

end Annotated.Layered.Ground.Tableau
