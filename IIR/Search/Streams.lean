module

public import IIR.LeastHeight.Logic

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U

section
open Annotated.Layered.Script
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

section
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

theorem impossible [Fits j] [BottomRoom] (e : Coin E 0 (K Write.bool) (K yes) (K no))
    (t : Say E j P) : P E id := by
  obtain ⟨_,c⟩ := t
  obtain ⟨_,d⟩ := e
  exact c.now.mp ⟨_,BottomRoom.blastAt c.form d⟩

end

section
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

theorem onLeft [Fits j] [BottomRoom] (p : Say E j P) (q : Say E j Q)
    (v : P E id) : alternatives P Q E id := by
  refine ⟨_,trueBit _,?_,?_⟩
  · intro Y L m r _
    exact persist (P := P) (m := m) p r v
  · intro Y L m r d
    exact impossible d (repPull q r)

theorem onRight [Fits j] [BottomRoom] (p : Say E j P) (q : Say E j Q)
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

end

section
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

end

end

section
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}

section
open Annotated.Counting
open Annotated.Layered.Mahlo.Place (Row Grid atW cell)
variable {r u k v s : Obj X} {H : Grid X} {D : Row X}

section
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

end

namespace Graph
variable (g : Graph E j A H D)
include g

section
theorem localEq (d : EqAt E x y A) : Same E (atW D x) (atW D y) j :=
  sameFill g.domain (g.localAt g.domain.drop g.domain.var) d.first d.second d

theorem edgeEq (d : EqAt E x y A) (e : EqAt E a b A) :
    Same E (cell H x a) (cell H y b) j :=
  let h := g.domain
  (sameFill h (g.edge h.drop h.var (e.first.pull h.drop)) d.first d.second d).thenEq
    (sameFill h (g.edge h.drop (d.second.pull h.drop) h.var) e.first e.second e)

variable [Fits j]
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

theorem vacant [BottomRoom] (r₀ : TermAt E r (Seq A)) :
    Steps E A H r (K Counting.zero) := by
  intro Y L m k f k₀ h
  obtain ⟨_,w⟩ := Able.byEq h (Tall.noneAt k₀)
  exact ⟨_,BottomRoom.blastAt ((g.pull f).arcAt (r₀.pull f) k₀) w⟩

theorem origin [BottomRoom] (t₀ : TermAt E t A) (a : Valid E j A H D t) : Able E (atW D t) :=
  let eq := constantEq g.domain t₀ (start E)
  (a (.refl E) (constant g.domain t₀) (start E) (Coin.ofEq g.domain t₀ eq.rev)
    (g.vacant (constant g.domain t₀))).byEq (g.localEq eq)

omit [Fits j] in
theorem dropStep (r₀ : TermAt E r (Seq A)) (u₀ : Num E u)
    (h : Steps E A H r (succ u)) : Steps E A H (skip A r) u := by
  intro Y L m k f k₀ t
  let R := r₀.pull f
  let d := g.domain.wk f
  exact (h f (increment k₀) (t.byEq (Tall.belowAt k₀ (u₀.pull f)).rev)).byEq
    ((g.pull f).edgeEq (tailEq d R k₀) (tailEq d R (increment k₀))).rev

end

section
variable [Fits j]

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

end

section
/-- Both directions hold on the open carrier. The heap of child proofs
is supplied one substitution at a time. -/
theorem close [Fits j] (t₀ : TermAt E t A) (l : Able E (atW D t))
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

end

end Graph

end

section
open Annotated.Layered.Mahlo.Canopy hiding Valid
open Annotated.Layered.StableTest.Width (Marks Slots marksAt slotsAt)
variable {C T t₁ g f I J u v : Obj X}
namespace Plant

section
/-! The same polynomial for proof and formula trees. A leaf retains
its entire payload, even when its arity is empty. -/
def label (i : Nat) (C T : Obj X) := Tall.carrier (i+1) (i+1) (Marks i C) (T ∘ Prod.fst)
def index (i : Nat) (C T a : Obj X) := Tall.fst (i+1) (i+1) (Marks i C) (T ∘ Prod.fst) a
def datum (i : Nat) (C T a : Obj X) := Tall.snd (i+1) (i+1) (Marks i C) (T ∘ Prod.fst) a
def set (i : Nat) (C T I t : Obj X) := Tall.pair (i+1) (i+1) (Marks i C) (T ∘ Prod.fst) I t
def arity (i : Nat) (C T : Obj X) :=
  funOf (label i C T) (K (U (i+1)))
    (Slots i (C ∘ Prod.fst) (index i (C ∘ Prod.fst) (T ∘ Prod.fst) Prod.snd))
variable [WithComputation] [Deep i] (c : Form E C (i+1)) (d : Form E T (i+1))
include c d
theorem cell : Tall.Cell E (i+1) (i+1) (Marks i C) (T ∘ Prod.fst) :=
  ⟨marksAt c,d.wk (marksAt c).drop⟩
theorem labelAt : Form E (label i C T) (i+1) := (cell c d).form.level (Nat.max_self _)
theorem indexAt (s : TermAt E a (label i C T)) : TermAt E (index i C T a) (Marks i C) :=
  (cell c d).before s
theorem datumAt (s : TermAt E a (label i C T)) : TermAt E (datum i C T a) T :=
  (cell c d).after s
theorem setAt (v : TermAt E I (Marks i C)) (s : TermAt E t T) :
    TermAt E (set i C T I t) (label i C T) := (cell c d).packAt v s
theorem system : FamilyOf E (i+1) (label i C T) (arity i C T) :=
  let l := labelAt c d
  let e := c.wk l.drop
  ⟨l,chooseType l (slotsAt e (indexAt e (d.wk l.drop) l.var))⟩
theorem width (s : TermAt E a (label i C T)) :
    Same E (Mahlo.see (i+1) (label i C T) (arity i C T) a)
      (Slots i C (index i C T a)) (i+1) :=
  let l := labelAt c d
  let e := c.wk l.drop
  letType l (slotsAt e (indexAt e (d.wk l.drop) l.var)) s

variable [Recipes]
def Tree (i : Nat) (C T : Obj X) :=
  treeOf (i+1) (label i C T) (arity i C T)
def root (i : Nat) (C T x : Obj X) :=
  headAt (i+1) (label i C T) (arity i C T) x
def desc (i : Nat) (C T x : Obj X) :=
  lower (i+1) (label i C T) (arity i C T) x
def tag (i : Nat) (C T x : Obj X) := index i C T (root i C T x)
def pos (i : Nat) (C T x : Obj X) := Slots i C (tag i C T x)
def dataAt (i : Nat) (C T x : Obj X) := datum i C T (root i C T x)
def sub (i : Nat) (C T x b : Obj X) := call (pos i C T x) (Tree i C T) (desc i C T x) b
def node (i : Nat) (C T I g f : Obj X) :=
  sup (i+1) (label i C T) (arity i C T) (set i C T I g) f

variable [WithTrees]

theorem trees : Form E (Tree i C T) (i+1) := (system c d).tree

theorem rootAt (h : TermAt E x (Tree i C T)) : TermAt E (root i C T x) (label i C T) :=
  (system c d).heading h

theorem tagAt (h : TermAt E x (Tree i C T)) : TermAt E (tag i C T x) (Marks i C) :=
  indexAt c d (rootAt c d h)

theorem positions (h : TermAt E x (Tree i C T)) : Form E (pos i C T x) (i+1) :=
  slotsAt c (tagAt c d h)

theorem payload (h : TermAt E x (Tree i C T)) :
    TermAt E (dataAt i C T x) T :=
  datumAt c d (rootAt c d h)

theorem descAt (h : TermAt E x (Tree i C T)) :
    TermAt E (desc i C T x) (line (pos i C T x) (Tree i C T)) := by
  let p := width c d (rootAt c d h)
  exact ((system c d).familyBelow h).conv (funEq p.first p (trees c d).same)

theorem child (h : TermAt E x (Tree i C T)) (s : TermAt E b (pos i C T x)) :
    TermAt E (sub i C T x b) (Tree i C T) :=
  use (positions c d h) (trees c d) (descAt c d h) s

end

section
variable [Recipes] [WithTrees] [WithComputation] [Deep i]
  (c : Form E C (i+1)) (d : Form E T (i+1))
include c d
variable (m₀ : TermAt E I (Marks i C)) (s : TermAt E t T) (r : TermAt E f (line (Slots i C I) (Tree i C T)))
include m₀ s

omit [Recipes] [WithTrees] in
theorem chosenWidth :
    Same E (Mahlo.see (i+1) (label i C T) (arity i C T) (set i C T I t)) (Slots i C I) (i+1) :=
  let h := setAt c d m₀ s
  (width c d h).thenEq (StableTest.Width.SameLevel.slotEq c ((cell c d).beforeEq m₀ s h.same))

include r
theorem family : TermAt E f (branch (i+1) (label i C T) (arity i C T) (set i C T I t)) :=
  let e := (chosenWidth c d m₀ s).rev
  r.conv (funEq e.first e (trees c d).same)

theorem formNode : TermAt E (node i C T I t f) (Tree i C T) :=
  (system c d).cons (setAt c d m₀ s) (family c d m₀ s r)
theorem rootEq : EqAt E (root i C T (node i C T I t f)) (set i C T I t) (label i C T) :=
  (system c d).headingBeta (setAt c d m₀ s) (family c d m₀ s r)
theorem indexEq : EqAt E (tag i C T (node i C T I t f)) I (Marks i C) :=
  (cell c d).beforeEq m₀ s (rootEq c d m₀ s r)
theorem dataEq : EqAt E (dataAt i C T (node i C T I t f)) t T :=
  (cell c d).afterEq m₀ s (rootEq c d m₀ s r)
theorem posEq : Same E (pos i C T (node i C T I t f)) (Slots i C I) (i+1) :=
  StableTest.Width.SameLevel.slotEq c (indexEq c d m₀ s r)

theorem descEq : EqAt E (desc i C T (node i C T I t f)) f
    (line (pos i C T (node i C T I t f)) (Tree i C T)) :=
  let p := (chosenWidth c d m₀ s).thenEq (posEq c d m₀ s r).rev
  ((system c d).lowerBeta (setAt c d m₀ s) (family c d m₀ s r)).conv
    (funEq p.first p (trees c d).same)

theorem subEq (a₀ : TermAt E a (Slots i C I)) :
    EqAt E (sub i C T (node i C T I t f) a) (call (Slots i C I) (Tree i C T) f a) (Tree i C T) :=
  let p := posEq c d m₀ s r
  arrowAlong p (trees c d).same (descEq c d m₀ s r) (a₀.conv p.rev).same

end

end Plant

end

end

end Annotated.Layered.Tableau
