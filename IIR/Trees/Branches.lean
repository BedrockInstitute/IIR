module

public import IIR.Derived.Computation
public import IIR.Trees.Signatures

@[expose] public section

set_option autoImplicit false

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithConstructors] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace ObjectTrees

abbrev Dec (E : Base X) (i : Nat) (W D : Obj X) :=
  Decoder E (stub i).r (hold (unit 0)) (hold (unit 0)) W D
abbrev Signs (i : Nat) : Obj X := hold (stub i).sig
abbrev Shape (E : Base X) (i : Nat) (S : Obj X) := PlainSig E i S
def payload (i : Nat) (W D S : Obj X) : Obj X :=
  fun q => (stub i).shapeType (W q) (D q) (S q) (star 0)
def band (i : Nat) (A : Obj X) : Obj X := fun q => fork i (A q)
def body (i : Nat) (A B : Obj X) :=
  funOf A (Signs i) (band i (see i (next A) (next B) Prod.snd))
def stage (i : Nat) (W D A B : Obj X) :=
  payload i (next W) (next D) (call (next A) (Signs i) (next (body i A B)) Prod.snd)
def ending (i : Nat) (A : Obj X) : Obj X :=
  fun q => fn (A q ⟶ unit 0) (stub i).sig fun _ => tips i

def reads (A W D b : Obj X) : Obj X :=
  fun q => fn (A q) (unit 0) (fun a => val (W q) (unit 0) (D q) (val (A q) (W q) (b q) a))

def rest (i : Nat) (W D A : Obj X) :=
  payload i (next W) (next D)
    (call (line (next A) (hold (unit 0))) (Signs i) (next (ending i A))
      (reads (next A) (next W) (next D) Prod.snd))
def nil (i : Nat) : Obj X := hold (star i)
def strip (i : Nat) (W D A b : Obj X) :=
  link i (line A W) (rest i W D A) b (nil i)

theorem signs (E : Base X) (i : Nat) : Form E (Signs i) (i+1) :=
  (plain E i).sig
theorem unpack (p : Dec E i W D) (s : Shape E i S) : Form E (payload i W D S) i :=
  p.payload s (Script.sole _ _)
theorem retag (p : Dec E i W D) (s : Shape E i S) (r : Shape E i R)
    (e₀ : EqAt E S R (Signs i)) :
    Same E (payload i W D S) (payload i W D R) i := by
  let z₀ := signs E i
  exact sameFill z₀ (unpack (p.pull z₀.drop) z₀.var) s r e₀
theorem bodyType (h : Form E A i) (m : TermAt E B (family i A)) :
    TermAt E (body i A B) (line A (Signs i)) :=
  funLam h (signs E i) (forkType (mapType (h.wk h.drop) (m.pull h.drop) h.var))
theorem openBody (h : Form E A i) (m : TermAt E B (family i A)) (n : TermAt E a A) :
    EqAt E (call A (Signs i) (body i A B) a) (band i (see i A B a)) (Signs i) :=
  beta h ((signs E i).wk h.drop) (forkType (mapType (h.wk h.drop) (m.pull h.drop) h.var)) n

section
variable (p : Dec E i W D) (h : Form E A i)
include p h

theorem argPair (m : TermAt E B (family i A)) :
    Pairing E i (payload i W D (roots i A B)) A (stage i W D A B) := by
  let k := bodyType h m
  let v₀ := use (h.wk h.drop) ((signs E i).wk h.drop) (k.pull h.drop) h.var
  exact ⟨unpack p (rootType h m),h,unpack (p.pull h.drop) v₀,p.argEq h k (Script.sole _ _)⟩

theorem slotEq (m : TermAt E B (family i A)) (n : TermAt E a A) :
    Same E (fill (stage i W D A B) a) (payload i W D (band i (see i A B a))) i :=
  retag p (use h (signs E i) (bodyType h m) n) (forkType (mapType h m n)) (openBody h m n)

omit [WithConstructors] in
theorem fields : Form E (line A W) i := p.fields h (trivialMap h)

end

theorem finishType (E : Base X) (i : Nat) :
    TermAt E (hold (tips i)) (Signs i) := tipType E i

section
variable (p : Dec E i W D) (h : Form E A i)
include p h
theorem finish : TermAt E (ending i A) (line (line A (hold (unit 0))) (Signs i)) :=
  funLam (p.results h (trivialMap h)) (signs E i) (tipType _ i)
theorem following (v₀ : TermAt E b (line A W)) :
    Shape E i (call (line A (hold (unit 0))) (Signs i) (ending i A) (reads A W D b)) :=
  use (p.results h (trivialMap h)) (signs E i)
    (finish p h) (p.values h (trivialMap h) v₀)

theorem fieldPair :
    Pairing E i (payload i W D (band i A)) (line A W) (rest i W D A) := by
  let w := fields p h
  let y₀ := following (p.pull w.drop) (h.wk w.drop) w.var
  exact ⟨unpack p (forkType h),w,unpack (p.pull w.drop) y₀,
    p.recEq h (trivialMap h) (finish p h) (Script.sole _ _)⟩

theorem tip (v₀ : TermAt E b (line A W)) :
    Same E (fill (rest i W D A) b) (hold (unit i)) i := by
  let r := p.results h (trivialMap h)
  let w := p.values h (trivialMap h) v₀
  let e₀ := beta r ((signs E i).wk r.drop) (tipType _ i) w
  let j₀ := Script.sole E 0
  exact (retag p (following p h v₀) (tipType E i) e₀).thenEq (p.endEq j₀ j₀ j₀)

theorem nilAt (v₀ : TermAt E b (line A W)) :
    TermAt E (nil i) (fill (rest i W D A) b) :=
  (Script.sole E i).conv (tip p h v₀).rev
theorem stripType (v₀ : TermAt E b (line A W)) :
    TermAt E (strip i W D A b) (payload i W D (band i A)) :=
  (fieldPair p h).join v₀ (nilAt p h v₀)

def kids (i : Nat) (W D A t : Obj X) :=
  fst i (line A W) (rest i W D A) t

theorem rebuild (r : TermAt E t (payload i W D (band i A))) :
    EqAt E (strip i W D A (kids i W D A t)) t (payload i W D (band i A)) := by
  let z₀ := fieldPair p h
  let v₀ := z₀.left r
  let a₀ := z₀.right r
  let m := tip p h v₀
  let e₀ := unitPath (a₀.conv m)
  exact (z₀.vary v₀ (nilAt p h v₀) a₀ (e₀.rev.conv m.rev)).thenEq (z₀.restore r)
end
end ObjectTrees

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithConstructors] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace ObjectTrees

def decoding (i : Nat) (A B : Obj X) : Obj X :=
  fun q => (stub i).out (roots i A B q)
def cargo (i : Nat) (A B : Obj X) :=
  payload i (treeOf i A B) (decoding i A B) (roots i A B)
def roll (i : Nat) (A B x : Obj X) : Obj X :=
  fun q => (stub i).intro (roots i A B q) (star 0) (x q)
def address (i : Nat) (A B : Obj X) :=
  stage i (treeOf i A B) (decoding i A B) A B
def branch (i : Nat) (A B a : Obj X) := line (see i A B a) (treeOf i A B)
def cover (i : Nat) (A B a b : Obj X) :=
  strip i (treeOf i A B) (decoding i A B) (see i A B a) b
def make (i : Nat) (A B a b : Obj X) :=
  link i A (address i A B) a (cover i A B a b)
def sup (i : Nat) (A B a b : Obj X) := roll i A B (make i A B a b)
def top (i : Nat) (A B x : Obj X) := fst i A (address i A B) x
def dataAt (i : Nat) (A B x : Obj X) := snd i A (address i A B) x
def down (i : Nat) (A B x : Obj X) :=
  kids i (treeOf i A B) (decoding i A B) (see i A B (top i A B x)) (dataAt i A B x)
def angles (i : Nat) (A B : Obj X) :=
  branch i (next A) (next B) Prod.snd

structure FamilyOf (E : Base X) (i : Nat) (A B : Obj X) : Prop where
  base : Form E A i
  fibers : TermAt E B (family i A)

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p

omit [WithConstructors] in
theorem pull {m : Y → X} (r : Arrow L E m) :
    FamilyOf L i (A ∘ m) (B ∘ m) := ⟨p.base.wk r,p.fibers.pull r⟩
theorem fixed : Shape E i (roots i A B) := rootType p.base p.fibers
theorem decoder : Dec E i (treeOf i A B) (decoding i A B) :=
  (plain E i).decoder p.fixed
theorem tree : Form E (treeOf i A B) i := treeWell p.base p.fibers
theorem incoming : Form E (cargo i A B) i := unpack p.decoder p.fixed
theorem raw (t₀ : TermAt E t (cargo i A B)) : TermAt E (roll i A B t) (treeOf i A B) :=
  (plain E i).intro p.fixed (Script.sole E 0) t₀
omit [WithConstructors] in
theorem field (n : TermAt E a A) : Form E (see i A B a) i := mapType p.base p.fibers n
theorem domain (n : TermAt E a A) : Form E (branch i A B a) i :=
  fields p.decoder (p.field n)
theorem second : Form p.base.bind (angles i A B) i :=
  (p.pull p.base.drop).domain p.base.var
theorem pair : Pairing E i (cargo i A B) A (address i A B) :=
  argPair p.decoder p.base p.fibers
theorem packAt (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    TermAt E (cover i A B a b) (fill (address i A B) a) :=
  (stripType p.decoder (p.field n) v₀).conv (slotEq p.decoder p.base p.fibers n).rev
theorem packed (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    TermAt E (make i A B a b) (cargo i A B) :=
  p.pair.join n (p.packAt n v₀)
theorem cons (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    TermAt E (sup i A B a b) (treeOf i A B) := p.raw (p.packed n v₀)

theorem root (s : TermAt E x (cargo i A B)) : TermAt E (top i A B x) A :=
  p.pair.left s
theorem remain (s : TermAt E x (cargo i A B)) :
    TermAt E (dataAt i A B x)
      (payload i (treeOf i A B) (decoding i A B) (band i (see i A B (top i A B x)))) :=
  (p.pair.right s).conv (slotEq p.decoder p.base p.fibers (p.root s))
theorem below (s : TermAt E x (cargo i A B)) :
    TermAt E (down i A B x) (branch i A B (top i A B x)) :=
  (fieldPair p.decoder (p.field (p.root s))).left (p.remain s)
theorem back (s : TermAt E x (cargo i A B)) :
    EqAt E (make i A B (top i A B x) (down i A B x)) x (cargo i A B) := by
  let n := p.root s
  let c := p.pair
  let k₀ := slotEq p.decoder p.base p.fibers n
  let e₀ := (rebuild p.decoder (p.field n) (p.remain s)).conv k₀.rev
  exact (c.vary n (p.packAt n (p.below s)) (c.right s) e₀).thenEq (c.restore s)
end FamilyOf
end ObjectTrees

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithConstructors] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace ObjectTrees

def twice (m : Y → X) (a b : Obj Y) : Y → (X × Term) × Term :=
  fun y => ((m y,a y),b y)
def projectAt (m : Y → X) (x : Obj Y) : Y → X × Term :=
  fun y => (m y,x y)
def arranged (i : Nat) (A B : Obj X) : (X × Term) × Term → X × Term :=
  projectAt (Prod.fst ∘ Prod.fst) (make i (again A) (again B) (next Prod.snd) Prod.snd)
def split (i : Nat) (A B x : Obj X) :=
  twice id (top i A B x) (down i A B x)
def reduced (i : Nat) (A B : Obj X) (c : PairSig X) : Family X :=
  c ∘ twice Prod.fst (top i (next A) (next B) Prod.snd) (down i (next A) (next B) Prod.snd)

theorem openBranches (p : Dec E i W D) (h : Form E A i)
    (s : TermAt E B (family i A)) :
    TermAt (argPair p h s).tail.bind
      (kids i (again W) (again D) (see i (again A) (again B) (next Prod.snd)) Prod.snd)
      (line (see i (again A) (again B) (next Prod.snd)) (again W)) := by
  let c := (argPair p h s).tail
  let r := c.drop
  let q := p.pull (h.drop.comp r)
  let n := h.var.pull r
  let k₀ := h.wk (h.drop.comp r)
  let m := s.pull (h.drop.comp r)
  let e₀ := slotEq q k₀ m n
  let v₀ := c.var.conv e₀
  exact (fieldPair q (mapType k₀ m n)).left v₀

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p

theorem readBranches : TermAt p.pair.tail.bind
    (kids i (again (treeOf i A B)) (again (decoding i A B))
      (see i (again A) (again B) (next Prod.snd)) Prod.snd)
    (angles i A B ∘ Prod.fst) :=
  openBranches p.decoder p.base p.fibers

theorem unchanged (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    Change E p.second.bind (twice id a b) (split i A B (make i A B a b)) := by
  let y₀ := p.packAt n v₀
  let m := p.pair
  let z₀ := p.packed n v₀
  let j₀ := (reflChange (GeneralIIR.Section.Arrow.refl E)).more m.first n (m.left z₀) (m.beta₁ n y₀).rev
  let k₀ := j₀.more m.tail y₀ (m.right z₀) (m.beta₂ n y₀).rev
  let s := p.field n
  let r := (fieldPair p.decoder s).beta₁ v₀ (nilAt p.decoder s v₀)
  let l := k₀.onValue (p.second.wk m.tail.drop) p.readBranches
  exact j₀.more p.second v₀ (p.below z₀) (r.rev.thenEq l)

theorem pairArrow : Arrow p.second.bind p.incoming.bind (arranged i A B) :=
  let r := p.second.drop
  let j₀ := p.base.drop.comp r
  along j₀ p.incoming ((p.pull j₀).packed (p.base.var.pull r) p.second.var)

theorem extract (h : Form p.incoming.bind e j)
    (u₀ : TermAt p.second.bind c (e ∘ arranged i A B)) :
    TermAt p.incoming.bind (reduced i A B c) e := by
  let w := p.incoming
  let q := p.pull w.drop
  let a₀ := q.root w.var
  let b₀ := q.below w.var
  let l := along (along w.drop p.base a₀) p.second b₀
  let k₀ := (reflChange w.drop).more w (q.packed a₀ b₀) w.var (q.back w.var)
  exact (u₀.pull l).conv (k₀.atType h)

theorem reducing (h : Form p.incoming.bind e j)
    (u₀ : TermAt p.second.bind c (e ∘ arranged i A B))
    (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    EqAt E (act (cargo i A B) e (abs (cargo i A B) e (reduced i A B c)) (make i A B a b)) (c ∘ twice id a b)
      (fill e (make i A B a b)) := by
  let x₀ := beta p.incoming h (p.extract h u₀) (p.packed n v₀)
  let k₀ := (p.unchanged n v₀).onValue (h.wk p.pairArrow) u₀
  exact x₀.thenEq k₀.rev
end FamilyOf
end ObjectTrees

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithConstructors] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace ObjectTrees

def sectionOf (l : Nat) (W P : Obj X) :=
  prod W (see l (next W) (next P) Prod.snd)
def expected (l : Nat) (W A P b : Obj X) :=
  prod A (see l (next W) (next P) (Script.call (next A) (next W) (next b) Prod.snd))
def moves (l : Nat) (W A P g b : Obj X) :=
  let child := Script.call (next A) (next W) (next b) Prod.snd
  abs A (see l (next W) (next P) child)
    (act (next W) (see l (again W) (again P) Prod.snd) (next g) child)

omit [WithConstructors] in
theorem collectClaims (v : Form E W i) (p : TermAt E P (family l W))
    (h : Form E A i) (s : TermAt E b (line A W)) :
    Form E (expected l W A P b) (max i l) :=
  makePi h (mapType (v.wk h.drop) (p.pull h.drop)
    (use (h.wk h.drop) (v.wk h.drop) (s.pull h.drop) h.var))

def expect (i l : Nat) (A B a b P : Obj X) :=
  expected l (treeOf i A B) (see i A B a) P b
def goal (i l : Nat) (A B P a b : Obj X) := see l (treeOf i A B) P (sup i A B a b)
def instanceAt (i l : Nat) (A B P a b : Obj X) :=
  line (expect i l A B a b P) (goal i l A B P a b)
def onBranch (i l : Nat) (A B P a : Obj X) :=
  prod (branch i A B a) (instanceAt i l (next A) (next B) (next P) (next a) Prod.snd)
def rule (i l : Nat) (A B P : Obj X) :=
  prod A (onBranch i l (next A) (next B) (next P) Prod.snd)

def callRoot (i l : Nat) (A B P f a : Obj X) :=
  act A (onBranch i l (next A) (next B) (next P) Prod.snd) f a
def callStep (i l : Nat) (A B P f a b : Obj X) :=
  act (branch i A B a) (instanceAt i l (next A) (next B) (next P) (next a) Prod.snd)
    (callRoot i l A B P f a) b
def callNode (i l : Nat) (A B P f a b x : Obj X) :=
  Script.call (expect i l A B a b P) (goal i l A B P a b) (callStep i l A B P f a b) x

structure Study (E : Base X) (i l : Nat) (A B P : Obj X) : Prop
    extends FamilyOf E i A B where
  motive : TermAt E P (family l (treeOf i A B))

namespace Study
variable (c₀ : Study E i l A B P)
include c₀
local notation "Tree" => treeOf i A B
local notation "Aux" => decoding i A B

omit [WithConstructors] in
theorem pull {m : Y → X} (r : Arrow L E m) :
    Study L i l (A ∘ m) (B ∘ m) (P ∘ m) :=
  ⟨c₀.toFamilyOf.pull r,c₀.motive.pull r⟩

theorem inst (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    Form E (instanceAt i l A B P a b) (max i l) := by
  let h := collectClaims c₀.tree c₀.motive (c₀.field n) v₀
  let k₀ := mapType c₀.tree c₀.motive (c₀.cons n v₀)
  exact (funSpace h k₀).level (by simp)

theorem localType (n : TermAt E a A) :
    Form E (onBranch i l A B P a) (max i l) := by
  let h := c₀.domain n
  let q := (c₀.pull h.drop).inst (n.pull h.drop) h.var
  exact (makePi h q).level (Nat.max_eq_right (Nat.le_max_left ..))

theorem method (w : TermAt E f (rule i l A B P))
    (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    TermAt E (callStep i l A B P f a b) (instanceAt i l A B P a b) := by
  let h := c₀.base
  let g₀ := applyTerm h ((c₀.pull h.drop).localType h.var) w n
  let d₀ := c₀.domain n
  let q := (c₀.pull d₀.drop).inst (n.pull d₀.drop) d₀.var
  exact applyTerm d₀ q g₀ v₀

theorem invoke (w : TermAt E f (rule i l A B P))
    (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a))
    (t₀ : TermAt E x (expect i l A B a b P)) :
    TermAt E (callNode i l A B P f a b x) (goal i l A B P a b) :=
  use (collectClaims c₀.tree c₀.motive (c₀.field n) v₀)
    (mapType c₀.tree c₀.motive (c₀.cons n v₀)) (c₀.method w n v₀) t₀
end Study
end ObjectTrees

end Annotated.Mahlo

/-! An open step with three parameters after every change of base gives a W
eliminator. The third argument is the entire function of recursive values on the
subtrees. -/
namespace Annotated.Mahlo
open Write Script

variable [Book] [WithConstructors] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace ObjectTrees

abbrev Handler (X : Type) := X → Term → Term → Term → Term

def applied (H : Handler X) (a b t : Obj X) : Obj X := fun q => H q (a q) (b q) (t q)
def layer₁ (i l : Nat) (A B P : Obj X) (H : Handler X) (a b : Obj X) : Obj X :=
  fun q => fn (expect i l A B a b P q) (goal i l A B P a b q) fun t => H q (a q) (b q) t
def layer₂ (i l : Nat) (A B P : Obj X) (H : Handler X) (a : Obj X) : Obj X :=
  abs (branch i A B a) (instanceAt i l (next A) (next B) (next P) (next a) Prod.snd)
    (layer₁ i l (next A) (next B) (next P) (H ∘ Prod.fst) (next a) Prod.snd)
def layer₃ (i l : Nat) (A B P : Obj X) (H : Handler X) : Obj X :=
  abs A (onBranch i l (next A) (next B) (next P) Prod.snd)
    (layer₂ i l (next A) (next B) (next P) (H ∘ Prod.fst) Prod.snd)

def Action (E : Base X) (i l : Nat) (A B P : Obj X) (H : Handler X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b t : Obj Y⦄,
    Arrow L E m → TermAt L a (A ∘ m) →
    TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
    TermAt L t (expect i l (A ∘ m) (B ∘ m) a b (P ∘ m)) →
    TermAt L (applied (H ∘ m) a b t) (goal i l (A ∘ m) (B ∘ m) (P ∘ m) a b)

variable {H : Handler X}

omit [WithConstructors] in
theorem Action.pull (p : Action E i l A B P H) (r : Arrow L E m) :
    Action L i l (A ∘ m) (B ∘ m) (P ∘ m) (H ∘ m) := by
  intro Z K n a b t e
  exact p (r.comp e)

namespace Study
variable (p : Study E i l A B P)
include p
theorem antecedent (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    Form E (expect i l A B a b P) (max i l) :=
  collectClaims p.tree p.motive (p.field a₀) b₀

theorem consequence (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    Form E (goal i l A B P a b) l := mapType p.tree p.motive (p.cons a₀ b₀)

variable (c : Action E i l A B P H)
include c
theorem methodOne (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    TermAt E (layer₁ i l A B P H a b) (instanceAt i l A B P a b) := by
  let h := p.antecedent a₀ b₀
  exact funLam h (p.consequence a₀ b₀) (c h.drop (a₀.pull h.drop) (b₀.pull h.drop) h.var)

theorem methodTwo (a₀ : TermAt E a A) :
    TermAt E (layer₂ i l A B P H a) (onBranch i l A B P a) := by
  let h := p.domain a₀
  let t₀ := p.pull h.drop
  exact lambda h (t₀.inst (a₀.pull h.drop) h.var)
    (t₀.methodOne (c.pull h.drop) (a₀.pull h.drop) h.var)

theorem methodThree : TermAt E (layer₃ i l A B P H) (rule i l A B P) := by
  let h := p.base
  exact lambda h ((p.pull h.drop).localType h.var) ((p.pull h.drop).methodTwo (c.pull h.drop) h.var)

theorem betaThree (a₀ : TermAt E a A) :
    EqAt E (callRoot i l A B P (layer₃ i l A B P H) a) (layer₂ i l A B P H a) (onBranch i l A B P a) := by
  let q := p.pull p.base.drop
  exact Script.beta p.base (q.localType p.base.var)
    (q.methodTwo (c.pull p.base.drop) p.base.var) a₀

theorem betaTwo (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (callStep i l A B P (layer₃ i l A B P H) a b) (layer₁ i l A B P H a b) (instanceAt i l A B P a b) := by
  let h := p.domain a₀
  let q := p.pull h.drop
  let u₀ := q.inst (a₀.pull h.drop) h.var
  exact (applyEq h u₀ (p.betaThree c a₀) b₀ b₀.same).thenEq
    (Script.beta h u₀ (q.methodOne (c.pull h.drop) (a₀.pull h.drop) h.var) b₀)

theorem betaOne (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
    (t₀ : TermAt E t (expect i l A B a b P)) :
    EqAt E (callNode i l A B P (layer₃ i l A B P H) a b t) (applied H a b t) (goal i l A B P a b) := by
  let h := p.antecedent a₀ b₀
  let k := p.consequence a₀ b₀
  exact (arrowEq h k (p.betaTwo c a₀ b₀) t₀ t₀.same).thenEq
    (Script.beta h (k.wk h.drop) (c h.drop (a₀.pull h.drop) (b₀.pull h.drop) h.var) t₀)
end Study

end ObjectTrees
end Annotated.Mahlo

/-!
A W type as a two-field description. Its motive is interpreted at an
arbitrary universe level. Projecting the recursive field of the computed
hypotheses discards the information at the final unit field.
-/
namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {P : Obj X} {l : Nat}

namespace ObjectTrees

def requirement (i l : Nat) (W D P S x : Obj X) : Obj X :=
  fun q => (stub i).hypotheses l (W q) (D q) (S q) (P q) (star 0) (x q)

def extras (i l : Nat) (W D P A x : Obj X) :=
  let children := kids i W D A x
  let remaining := snd i (line A W) (rest i W D A) x
  let y := Script.call (line A (hold (unit 0))) (Signs i) (ending i A) (reads A W D children)
  requirement i l W D P y remaining

def projectAtField (i l : Nat) (W D P A x t : Obj X) : Obj X :=
  fun q => (times (max i l) (max i l) (expected l W A P (kids i W D A x) q)
    (extras i l W D P A x q)).fst (t q)

def trace (i l : Nat) (A B P x : Obj X) :=
  requirement i l (treeOf i A B) (decoding i A B) P (roots i A B) x

def projected (i l : Nat) (A B P a b t : Obj X) :=
  projectAtField i l (treeOf i A B) (decoding i A B) P (see i A B a) (cover i A B a b) t

def adapt (i l : Nat) (A B P f a b : Obj X) :=
  funOf (trace i l A B P (make i A B a b)) (goal i l A B P a b)
    (callNode i l (next A) (next B) (next P) (next f) (next a) (next b)
      (projected i l (next A) (next B) (next P) (next a) (next b) Prod.snd))

def process (i l : Nat) (A B P x : Obj X) :=
  line (trace i l A B P x) (see l (treeOf i A B) P (roll i A B x))

def need (i l : Nat) (A B P : Obj X) :=
  process i l (next A) (next B) (next P) Prod.snd
def adapted (i l : Nat) (A B P f : Obj X) :=
  adapt i l (again A) (again B) (again P) (again f) (next Prod.snd) Prod.snd
def worker (i l : Nat) (A B P f : Obj X) :=
  abs (cargo i A B) (need i l A B P) (reduced i A B (adapted i l A B P f))

def induct (i l : Nat) (A B P f : Obj X) : Obj X :=
  fun q => (stub i).elim l (roots i A B q) (P q) (worker i l A B P f q)

def atTree (i l : Nat) (A B P g x : Obj X) :=
  act (treeOf i A B) (see l (next (treeOf i A B)) (next P) Prod.snd) g x

def subtree (i l : Nat) (A B P g a b : Obj X) :=
  moves l (treeOf i A B) (see i A B a) P g b

end ObjectTrees
end Annotated.Mahlo

namespace Annotated
open Write Script Mahlo Mahlo.ObjectTrees

/-- The two derived laws needed by the set interpretation. Both concern
the actual elimination term, fixed independently of their proofs. -/
class WithW [Book] : Prop extends WithConstructors where
  expand {X : Type} {E : Base X} {i l : Nat} {A B P f : Obj X} :
    Study E i l A B P → TermAt E f (rule i l A B P) →
    TermAt E (induct i l A B P f) (sectionOf l (treeOf i A B) P)
  redex {X : Type} {E : Base X} {i l : Nat} {A B P f a b : Obj X} :
    Study E i l A B P → TermAt E f (rule i l A B P) →
    TermAt E a A → TermAt E b (branch i A B a) →
    EqAt E (atTree i l A B P (induct i l A B P f) (sup i A B a b))
      (callNode i l A B P f a b (subtree i l A B P (induct i l A B P f) a b))
      (goal i l A B P a b)

end Annotated
