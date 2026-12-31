module

public import IIR.Search.Sequences

@[expose] public section

set_option autoImplicit false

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

section
variable {F G : Claim X}

section
variable {s : Inference X} {H : Test X} [WithComputation] [Deep i]
namespace System
variable (h : System E i C M T s H)
include h
variable (p₀ : Opened E M T p)
include p₀

theorem noPremise [BottomRoom]
    (z : ∀ {G : Claim X}, Claim.Real E (i+1) M T G → (s.act id G).here E p) :
    Derives E i M T H p := by
  refine Hull.vacuous h.source.carrier h.board.space h.hull (h.board.write p₀) ?_
  intro K k
  exact (h.board.agree (h.regular.real (.refl E) (Claim.observe h.board k)) p₀).mpr
    (z (Claim.observe h.board k))

theorem onePremise (r₀ : Opened E M T r) (y : Derives E i M T H r)
    (z : ∀ {G : Claim X}, Claim.Real E (i+1) M T G → G.here E r →
      (s.act id G).here E p) : Derives E i M T H p := by
  refine Hull.single h.source.carrier h.board.space h.hull (h.board.write p₀)
    h.source (h.board.write r₀) y ?_
  intro K k l
  exact (h.board.agree (h.regular.real (.refl E) (Claim.observe h.board k)) p₀).mpr
    (z (Claim.observe h.board k) l)

theorem eachPremise (v : TermAt E I (Marks i C)) {w : Desk (X × Word)}
    (r₀ : Opened (slotsAt h.source.carrier v).bind (M.to Prod.fst) (T ∘ Prod.fst) w)
    (y : Derives (slotsAt h.source.carrier v).bind i (M.to Prod.fst) (T ∘ Prod.fst) (H.to Prod.fst) w)
    (z : ∀ {G : Claim X}, Claim.Real E (i+1) M T G → G.run (slotsAt h.source.carrier v).bind Prod.fst w →
      (s.act id G).here E p) : Derives E i M T H p := by
  let b := slotsAt h.source.carrier v
  refine Hull.family h.source.carrier h.board.space h.hull (h.board.write p₀) v
    ((h.board.pull b.drop).write r₀) y ?_
  intro K k l
  exact (h.board.agree (h.regular.real (.refl E) (Claim.observe h.board k)) p₀).mpr
    (z (Claim.observe h.board k) l)

theorem plusPremise (a₀ : Opened E M T r) (a : Derives E i M T H r)
    (v : TermAt E I (Marks i C)) {w : Desk (X × Word)}
    (r₀ : Opened (slotsAt h.source.carrier v).bind (M.to Prod.fst) (T ∘ Prod.fst) w)
    (y : Derives (slotsAt h.source.carrier v).bind i (M.to Prod.fst) (T ∘ Prod.fst) (H.to Prod.fst) w)
    (z : ∀ {G : Claim X}, Claim.Real E (i+1) M T G → G.here E r →
      G.run (slotsAt h.source.carrier v).bind Prod.fst w → (s.act id G).here E p) :
    Derives E i M T H p := by
  let b := slotsAt h.source.carrier v
  refine h.hull.together h.source h.board.space (h.board.write p₀) (h.board.write a₀) a
    v ((h.board.pull b.drop).write r₀) y ?_
  intro K k l l'
  exact (h.board.agree (h.regular.real (.refl E) (Claim.observe h.board k)) p₀).mpr
    (z (Claim.observe h.board k) l l')

end System

end

section
structure Ext (E : Base X) (j : Nat) (M : Room X) (T : Obj X) (p r : Desk X) : Prop where
  point : Way E M p.pt r.pt
  left : Sub E j T p.pos r.pos
  right : Sub E j T p.neg r.neg

theorem Ext.pull (h : Ext E j M T p r) (e : Arrow L E m) :
    Ext L j (M.to m) (T ∘ m) (p.to m) (r.to m) :=
  ⟨h.point.pull e,Sub.pull h.left e,Sub.pull h.right e⟩

theorem Ext.comp (e : Ext E j M T p r) (f : Ext E j M T r u₁) (b : Board E j M T)
    (p₀ : Opened E M T p) (r₀ : Opened E M T r) (u₀ : Opened E M T u₁) :
    Ext E j M T p u₁ :=
  ⟨b.site.chain (.refl E) p₀.base r₀.base u₀.base e.point f.point,
    Sub.comp e.left f.left,Sub.comp e.right f.right⟩
namespace Board
variable [Fits j] (b : Board E j M T)
include b
omit [Fits j] in
theorem stay (p₀ : Opened E M T p) : Ext E j M T p p :=
  ⟨b.site.stay (.refl _) p₀.base,Sub.idem,Sub.idem⟩

theorem follows (h : Opened E M T p) (k : Bool) (t₀ : TermAt E t T) :
    Ext E j M T p (p.added j T k t) := by
  cases k
  · exact ⟨(b.stay h).point,Sub.idem,Sub.includeAfter b.form h.no t₀⟩
  · exact ⟨(b.stay h).point,Sub.includeAfter b.form h.yes t₀,Sub.idem⟩

theorem keep (h : Opened E M T p) (z : Opened E M T r) (e : Ext E j M T p r)
    (k : Bool) (t₀ : TermAt E t T) :
    Ext E j M T (p.added j T k t) (r.added j T k t) := by
  cases k
  · exact ⟨e.point,e.left,Sub.pushBoth b.form h.no z.no t₀ e.right⟩
  · exact ⟨e.point,Sub.pushBoth b.form h.yes z.yes t₀ e.left,e.right⟩

theorem keepInside (h : Opened E M T p) (z : Opened E M T r) (e : Ext E j M T p r)
    (k : Bool) (t₀ : TermAt E t T) (v : r.mentions E j T k t) :
    Ext E j M T (p.added j T k t) r := by
  cases k
  · exact ⟨e.point,e.left,Sub.prepend b.form h.no z.no t₀ v e.right⟩
  · exact ⟨e.point,Sub.prepend b.form h.yes z.yes t₀ v e.left,e.right⟩

theorem includes (h : Opened E M T p) (k : Bool) (t₀ : TermAt E t T) :
    (p.added j T k t).mentions E j T k t := by
  cases k
  · exact Occurs.head b.form h.no t₀
  · exact Occurs.head b.form h.yes t₀

theorem passage (h : Opened E M T p) (z : Opened E M T r) :
    Say E j (fun L m => Ext L j (M.to m) (T ∘ m) (p.to m) (r.to m)) := by
  let q := Say.embody (b.site.passage (.refl E) h.base z.base)
  let k := Sub.say b.form h.yes z.yes
  let r₀ := Sub.say b.form h.no z.no
  refine (q.pair (k.pair r₀)).congr ?_
  intro Y L m e
  exact ⟨fun t => ⟨t.1,t.2.1,t.2.2⟩,fun t => ⟨t.point,t.left,t.right⟩⟩
end Board

def ForAll (E : Base X) (M : Room X) (T : Obj X) (F : Claim X) :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃p : Desk Y⦄, Arrow L E m →
    Opened L (M.to m) (T ∘ m) p → F.run L m p

theorem total [Fits j] (b : Board E j M T) (g : Claim.Real E j M T F) :
    Say E j (fun L m => ForAll L (M.to m) (T ∘ m) (F.to m)) := by
  let h := b.space
  refine (Say.each h (Claim.represent b g h.drop h.var) (Nat.le_refl _)).congr ?_
  intro Y L m z
  constructor
  · intro a Z K n p k p₀
    let d := z.comp k
    let b₁ := b.pull d
    exact (b₁.agree (g.pull d) p₀).mp (a k (b₁.write p₀))
  · intro a Z K n p k p₀
    exact a k ((b.pull (z.comp k)).read p₀)

end

end

section
variable {F G : Claim X} {H : Test X}

section
/-! An alphabet with stable readings at the old site. -/
structure Alphabet (X : Type) where
  C : Obj X
  A : Obj X
  pt : Room X
  obs : Grid X

namespace Alphabet
variable (U₀ : Alphabet X)
def to (m : Y → X) : Alphabet Y := ⟨U₀.C ∘ m,U₀.A ∘ m,U₀.pt.to m,U₀.obs ∘ m⟩
def payload (i : Nat) := Couple.pairType (i+1) 0 U₀.A (K Write.bool)
def stamp (i : Nat) (u v : Obj X) := Couple.pair (i+1) 0 U₀.A (K Write.bool) u v
variable [Recipes]
def Formulas (i : Nat) := Plant.Tree i U₀.C (U₀.payload i)
def brand (i : Nat) (x : Obj X) := Plant.dataAt i U₀.C (U₀.payload i) x
def letter (i : Nat) (x : Obj X) := Couple.left (i+1) 0 U₀.A (K Write.bool) (U₀.brand i x)
def flag (i : Nat) (x : Obj X) := Couple.right (i+1) 0 U₀.A (K Write.bool) (U₀.brand i x)
def index (i : Nat) (x : Obj X) := Plant.tag i U₀.C (U₀.payload i) x
def interval (i : Nat) (x : Obj X) := Plant.pos i U₀.C (U₀.payload i) x
def kid (i : Nat) (x a : Obj X) := Plant.sub i U₀.C (U₀.payload i) x a

def blank (i : Nat) := funOf (Slots i U₀.C (emptyTag i U₀.C)) (U₀.Formulas i)
  (fun y => BottomRoom.blast (i+1) (U₀.Formulas i y.1)
    (val (unit i) Tall.falsehood (StableTest.Width.key i (U₀.C ∘ Prod.fst)
      (emptyTag i (U₀.C ∘ Prod.fst)) Prod.snd y) (star i)))

def atom (i : Nat) (x : Obj X) :=
  Plant.node i U₀.C (U₀.payload i) (emptyTag i U₀.C) (U₀.stamp i x (K yes)) (U₀.blank i)
def composite (i : Nat) (x I f : Obj X) :=
  Plant.node i U₀.C (U₀.payload i) I (U₀.stamp i x (K no)) f
end Alphabet

structure Language (E : Base X) (i : Nat) (U₀ : Alphabet X)
    [WithComputation] [Deep i] : Prop where
  widths : BaseWidth E i U₀.C
  site : Site E (i+1) U₀.pt
  atoms : Batch E U₀.pt (i+1) (i+1) U₀.A U₀.obs

end

section
variable {U₀ : Alphabet X} [WithComputation] [Deep i]

namespace Language
variable (h : Language E i U₀)
include h

section
theorem pull (e : Arrow L E m) : Language L i (U₀.to m) :=
  ⟨h.widths.pull e,h.site.pull e,h.atoms.pull e⟩

theorem content : Form E U₀.C (i+1) := h.widths.carrier
theorem payload : Form E (U₀.payload i) (i+1) :=
  (Couple.form h.atoms.size (bit E)).level (Nat.max_zero _)
theorem stamp (a₀ : TermAt E x U₀.A) (t₀ : Bit E t) :
    TermAt E (U₀.stamp i x t) (U₀.payload i) :=
  Couple.pack h.atoms.size (bit E) a₀ t₀

variable [Recipes] [WithTrees]
theorem formulas : Form E (U₀.Formulas i) (i+1) := Plant.trees h.content h.payload
theorem board : Board E (i+1) U₀.pt (U₀.Formulas i) := ⟨h.site,h.formulas⟩
theorem label (x₀ : TermAt E x (U₀.Formulas i)) :
    TermAt E (U₀.brand i x) (U₀.payload i) :=
  Plant.payload h.content h.payload x₀
theorem flag (x₀ : TermAt E x (U₀.Formulas i)) : Bit E (U₀.flag i x) :=
  Couple.outside h.atoms.size (bit E) (h.label x₀)
theorem letter (x₀ : TermAt E x (U₀.Formulas i)) :
    TermAt E (U₀.letter i x) U₀.A :=
  Couple.inside h.atoms.size (bit E) (h.label x₀)

theorem index (x₀ : TermAt E x (U₀.Formulas i)) :
    TermAt E (U₀.index i x) (Marks i U₀.C) := Plant.tagAt h.content h.payload x₀
theorem interval (x₀ : TermAt E x (U₀.Formulas i)) :
    Form E (U₀.interval i x) (i+1) := slotsAt h.content (h.index x₀)
theorem child (x₀ : TermAt E x (U₀.Formulas i)) (a₀ : TermAt E a (U₀.interval i x)) :
    TermAt E (U₀.kid i x a) (U₀.Formulas i) :=
  Plant.child h.content h.payload x₀ a₀

end

section
variable [Recipes] [WithTrees]

section
open Annotated.Layered.StableTest.Width (keyAt bin rootAt)
variable [BottomRoom]

theorem blank : TermAt E (U₀.blank i)
    (line (Slots i U₀.C (emptyTag i U₀.C)) (U₀.Formulas i)) := by
  let d := h.content
  let k := slotsAt d (emptyTagAt d)
  let q := d.wk k.drop
  let e := emptyTagAt q
  let b₀ := bin q
  let g := (funSpace (one k.bind i) (Tall.absurdForm k.bind)).level (Nat.max_zero _)
  let v := (keyAt q e k.var).conv (constBeta b₀ (rootAt q e k.var) g)
  let w := use (one k.bind i) (Tall.absurdForm k.bind) v (sole k.bind i)
  exact funLam k h.formulas (BottomRoom.blastAt (h.formulas.wk k.drop) w)

variable (t₀ : TermAt E t U₀.A)
include t₀
theorem atom : TermAt E (U₀.atom i t) (U₀.Formulas i) :=
  Plant.formNode h.content h.payload (emptyTagAt h.content) (h.stamp t₀ (trueBit E)) h.blank

theorem atomEq :
    EqAt E (U₀.brand i (U₀.atom i t)) (U₀.stamp i t (K yes)) (U₀.payload i) :=
  Plant.dataEq h.content h.payload (emptyTagAt h.content) (h.stamp t₀ (trueBit E)) h.blank

theorem atomFlag : EqAt E (U₀.flag i (U₀.atom i t)) (K yes) (K Write.bool) :=
  (Couple.rightEq h.atoms.size (bit E) (h.atomEq t₀)).thenEq
    (Couple.last h.atoms.size (bit E) t₀ (trueBit E))

theorem atomLetter : EqAt E (U₀.letter i (U₀.atom i t)) t U₀.A :=
  (Couple.leftEq h.atoms.size (bit E) (h.atomEq t₀)).thenEq
    (Couple.first h.atoms.size (bit E) t₀ (trueBit E))

end

section
variable (t₀ : TermAt E t U₀.A) (v₀ : TermAt E I (Marks i U₀.C))
  (f₀ : TermAt E f (line (Slots i U₀.C I) (U₀.Formulas i)))
include t₀ v₀ f₀

theorem comp : TermAt E (U₀.composite i t I f) (U₀.Formulas i) :=
  Plant.formNode h.content h.payload v₀ (h.stamp t₀ (falseBit E)) f₀

theorem compFlag : EqAt E (U₀.flag i (U₀.composite i t I f)) (K no) (K Write.bool) :=
  let e := Plant.dataEq h.content h.payload v₀ (h.stamp t₀ (falseBit E)) f₀
  (Couple.rightEq h.atoms.size (bit E) e).thenEq
    (Couple.last h.atoms.size (bit E) t₀ (falseBit E))

theorem compWidth :
    Same E (U₀.interval i (U₀.composite i t I f)) (Slots i U₀.C I) (i+1) :=
  Plant.posEq h.content h.payload v₀ (h.stamp t₀ (falseBit E)) f₀

theorem compChild (a₀ : TermAt E a (Slots i U₀.C I)) :
    EqAt E (U₀.kid i (U₀.composite i t I f) a)
      (call (Slots i U₀.C I) (U₀.Formulas i) f a) (U₀.Formulas i) :=
  Plant.subEq h.content h.payload v₀ (h.stamp t₀ (falseBit E)) f₀ a₀

end

end

end Language

section
namespace Alphabet
variable (U₀ : Alphabet X)
def signed (k : Bool) (a : Obj X) : Mahlo.Place.Row X :=
  fun x => if k then U₀.obs x (a x) else Mahlo.Place.no U₀.pt (Mahlo.Place.right U₀.obs a) x

variable [Recipes]
def tag (i : Nat) (x : Obj X) (k : Bool) (E : Base X) :=
  Coin E 0 (K Write.bool) (U₀.flag i x) (StableTest.Width.yesNo k)

def part (i : Nat) (k : Bool) (w : Obj X) : Test X :=
  ⟨fun L m x => Has L ((U₀.to m).signed k ((U₀.to m).letter i x)) (w ∘ m)⟩

def require (i : Nat) (k : Bool) (r w : Obj X) : Question X :=
  fun L m => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃x : Obj Z⦄, Arrow K L n →
    TermAt K x (U₀.Formulas i ∘ m ∘ n) →
    Occurs K (i+1) (U₀.Formulas i ∘ m ∘ n) (r ∘ m ∘ n) x →
    (U₀.to (m ∘ n)).tag i x true K → (U₀.part i k w).run K (m ∘ n) x

def readPair (i : Nat) (p : Desk X) (w : Obj X) : Question X :=
  Question.join (U₀.require i true p.pos w) (U₀.require i false p.neg w)

def terminal (i : Nat) : Claim X :=
  ⟨fun L m p => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃v : Obj Z⦄, Arrow K L n →
    Here K (U₀.pt.to (m ∘ n)) v → Way K (U₀.pt.to (m ∘ n)) (p.pt ∘ n) v →
    ((U₀.to (m ∘ n)).readPair i (p.to n) v) K id → Halt K (U₀.pt.to (m ∘ n)) v⟩
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
omit [Recipes] [WithTrees] in
theorem signed (k : Bool) (a₀ : TermAt E a U₀.A) :
    Fixed E U₀.pt (i+1) (U₀.signed k a) := by
  let w := h.atoms.part a₀
  cases k
  · have y := h.site.negative w.typed w.move
    rw [Nat.max_self] at y
    exact y
  · exact w

theorem tag (x₀ : TermAt E x (U₀.Formulas i)) (k : Bool) :
    Say E (i+1) (fun L m => (U₀.to m).tag i (x ∘ m) k L) :=
  liftTo (sayCoin (bit E) (h.flag x₀) (StableTest.Width.bitYN E k)) (Nat.zero_le _)

theorem part (k : Bool) (w₀ : Here E U₀.pt w) :
    Test.Real E (i+1) (U₀.Formulas i) (U₀.part i k w) := by
  intro Y L m t f t₀
  let d := h.pull f
  exact Say.embody ((d.signed k (d.letter t₀)).typed.use (w₀.pull f))

theorem tagTest (k : Bool) :
    Test.Real E (i+1) (U₀.Formulas i)
      ⟨fun L m x => (U₀.to m).tag i x k L⟩ :=
  fun r x => (h.pull r).tag x k

theorem require (k : Bool) (r₀ : TermAt E q (Seq (U₀.Formulas i)))
    (w₀ : Here E U₀.pt w) : Say E (i+1) (U₀.require i k q w) := by
  let d := h.formulas
  let e := realListed d r₀ d.drop d.var
  let z := (h.pull d.drop).tag d.var true
  let v := h.part k w₀ d.drop d.var
  refine (Say.each d (e.arrow (z.arrow v)) (Nat.le_refl _)).congr ?_
  intro Y L m f
  constructor
  · intro b Z J n x g x₀ w y
    exact b g x₀ (.refl J) w (.refl J) y
  · intro b Z J n x g x₀ R U l u k₀ W I o a b₀
    exact b ((g.comp u).comp a) (x₀.pull (u.comp a)) (Occurs.pull k₀ a) b₀
end Language

end

namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]

section
theorem pair (p₀ : Opened E U₀.pt (U₀.Formulas i) p) (w₀ : Here E U₀.pt w) :
    Say E (i+1) (U₀.readPair i p w) :=
  (h.require true p₀.yes w₀).pair (h.require false p₀.no w₀)

theorem terminal : Claim.Real E (i+1) U₀.pt (U₀.Formulas i) (U₀.terminal i) := by
  intro Y L m p f p₀
  let d := h.pull f
  let z := d.site.points
  let v := Say.embody (d.site.passage z.drop (p₀.base.pull z.drop) z.var)
  let e := (d.pull z.drop).pair (p₀.pull z.drop) z.var
  let q := Say.embody (d.site.bottom z.drop z.var)
  refine (Say.each z (v.arrow (e.arrow q)) (Nat.le_refl _)).congr ?_
  intro Z K n r
  constructor
  · intro b W J o w t w₀ v y
    exact b t w₀ (.refl J) v (.refl J) y
  · intro b W J o w t w₀ X' J' u g x R N l a w₁
    exact b ((t.comp g).comp a) (w₀.pull (g.comp a)) (Able.pull x a) w₁

omit h [WithTrees] [WithComputation] [Deep i] in
theorem weakenPair (r₀ : Ext E (i+1) U₀.pt (U₀.Formulas i) p r)
    (a₀ : U₀.readPair i r w E id) : U₀.readPair i p w E id := by
  exact ⟨fun _ _ _ _ f x₀ p₁ => a₀.1 f x₀ (r₀.left f x₀ p₁),
    fun _ _ _ _ f x₀ p₁ => a₀.2 f x₀ (r₀.right f x₀ p₁)⟩

theorem forwardPair (w₀ : Here E U₀.pt w) (v₀ : Here E U₀.pt v)
    (e : Way E U₀.pt w v) (a₀ : U₀.readPair i p w E id) :
    U₀.readPair i p v E id := by
  constructor
  · intro Y L m x f t₀ a k
    let d := h.pull f
    exact (d.signed true (d.letter t₀)).move (.refl L) (w₀.pull f) (v₀.pull f) (e.pull f)
      (a₀.1 f t₀ a k)
  · intro Y L m x f t₀ a k
    let d := h.pull f
    exact (d.signed false (d.letter t₀)).move (.refl L) (w₀.pull f) (v₀.pull f) (e.pull f)
      (a₀.2 f t₀ a k)

end

section
theorem more (k : Bool) (s : TermAt E q (Seq (U₀.Formulas i))) (w₀ : Here E U₀.pt w)
    (t₀ : TermAt E t (U₀.Formulas i)) (a₀ : U₀.require i k q w E id)
    (read : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      (U₀.to m).tag i (t ∘ m) true L → (U₀.part i k w).run L m (t ∘ m)) :
    U₀.require i k (push (i+1) (U₀.Formulas i) t q) w E id := by
  intro Y L m x f x₀ a v
  let d := h.pull f
  refine Occurs.split d.formulas (s.pull f) (t₀.pull f) x₀ a (h.part k w₀ f x₀) ?_ ?_
  · intro Z J n g p
    let e := f.comp g
    let d₁ := h.pull e
    let t₁ := t₀.pull e
    let x₁ := x₀.pull g
    have b := Test.Real.transport (d₁.tagTest true) d₁.formulas x₁ t₁
      (p.rev d₁.formulas t₁ x₁) (Coin.pull v g)
    exact Test.Real.transport (d₁.part k (w₀.pull e)) d₁.formulas t₁ x₁ p (read e b)
  · intro Z J n g p
    exact a₀ (f.comp g) (x₀.pull g) p (Coin.pull v g)

theorem addTruth (p₀ : Opened E U₀.pt (U₀.Formulas i) p) (w₀ : Here E U₀.pt w)
    (t₀ : TermAt E t (U₀.Formulas i)) (k : Bool) (a₀ : U₀.readPair i p w E id)
    (q₀ : (U₀.part i k w).here E t) :
    U₀.readPair i (p.added (i+1) (U₀.Formulas i) k t) w E id := by
  cases k
  · exact ⟨a₀.1,h.more false p₀.no w₀ t₀ a₀.2 (fun e _ => Able.pull q₀ e)⟩
  · exact ⟨h.more true p₀.yes w₀ t₀ a₀.1 (fun e _ => Able.pull q₀ e),a₀.2⟩

theorem addComposite [BottomRoom] (p₀ : Opened E U₀.pt (U₀.Formulas i) p)
    (w₀ : Here E U₀.pt w) (t₀ : TermAt E t (U₀.Formulas i)) (k : Bool)
    (a₀ : U₀.readPair i p w E id) (e : U₀.tag i t false E) :
    U₀.readPair i (p.added (i+1) (U₀.Formulas i) k t) w E id := by
  have l : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      (U₀.to m).tag i (t ∘ m) true L → (U₀.part i k w).run L m (t ∘ m) := by
    intro Y L m f b
    let r := (h.flag t₀).pull f
    let p := (Coin.rev b (bit L) r (trueBit L)).trans (Coin.pull e f)
      (bit L) (trueBit L) r (falseBit L)
    exact impossible p (h.part k w₀ f (t₀.pull f))
  cases k
  · exact ⟨a₀.1,h.more false p₀.no w₀ t₀ a₀.2 l⟩
  · exact ⟨h.more true p₀.yes w₀ t₀ a₀.1 l,a₀.2⟩

end

end Language

section
variable [Recipes] [WithTrees]

namespace Alphabet
variable (U₀ : Alphabet X)

/-- Supply all negative instances of a formula used positively. -/
def up (i : Nat) (F : Claim X) : Claim X :=
  ⟨fun L m p => ∃ t, TermAt L t (U₀.Formulas i ∘ m) ∧
    Occurs L (i+1) (U₀.Formulas i ∘ m) p.pos t ∧ (U₀.to m).tag i t false L ∧
    ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃a : Obj Z⦄, Arrow K L n →
      TermAt K a ((U₀.to m).interval i t ∘ n) →
      F.run K (m ∘ n) ((p.to n).added (i+1) (U₀.Formulas i ∘ m ∘ n) false
        ((U₀.to (m ∘ n)).kid i (t ∘ n) a))⟩

/-- A negative principal formula has a specified positive instance. -/
def down (i : Nat) (F : Claim X) : Claim X :=
  ⟨fun L m p => ∃ t, TermAt L t (U₀.Formulas i ∘ m) ∧
    Occurs L (i+1) (U₀.Formulas i ∘ m) p.neg t ∧ (U₀.to m).tag i t false L ∧
    ∃ a, TermAt L a ((U₀.to m).interval i t) ∧
      F.run L m (p.added (i+1) (U₀.Formulas i ∘ m) true ((U₀.to m).kid i t a))⟩
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
variable (v₀ : Claim.Real E (i+1) U₀.pt (U₀.Formulas i) F)
include v₀

theorem up : Claim.Real E (i+1) U₀.pt (U₀.Formulas i) (U₀.up i F) := by
  intro Y L m p f p₀
  let a := h.pull f
  let d := a.formulas
  let b := a.pull d.drop
  let w := b.interval d.var
  let e := d.drop.comp w.drop
  let b₁ := a.pull e
  let z := b₁.child (d.var.pull w.drop) w.var
  let u := v₀ (f.comp e) (b₁.board.extend (p₀.pull e) false z)
  let v := (b.tag d.var false).pair (Say.each w u (Nat.le_refl _))
  exact Say.reply d ((realListed d p₀.yes d.drop d.var).pair v) (Nat.le_refl _)
theorem down : Claim.Real E (i+1) U₀.pt (U₀.Formulas i) (U₀.down i F) := by
  intro Y L m p f p₀
  let a := h.pull f
  let d := a.formulas
  let b := a.pull d.drop
  let w := b.interval d.var
  let e := d.drop.comp w.drop
  let b₁ := a.pull e
  let z := b₁.child (d.var.pull w.drop) w.var
  let u := v₀ (f.comp e) (b₁.board.extend (p₀.pull e) true z)
  let v := (b.tag d.var false).pair (Say.reply w u (Nat.le_refl _))
  exact Say.reply d ((realListed d p₀.no d.drop d.var).pair v) (Nat.le_refl _)
end Language

end

end

end

end Annotated.Layered.Tableau
