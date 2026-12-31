module

public import IIR.Programs.Uniqueness

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Endpoint
open Write _root_.Annotated.Layered.Script _root_.Annotated.Layered.Script.Arithmetic _root_.Annotated.Layered.Script.Arithmetic.Path IIR.Beth
open SetLogic (PR)
variable [Book] [Wide.Syntax] [Wide.Rules] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {q : PR 2}
variable {x y : Obj X} {m n : Nat}
open IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (cons F)
open SetLogic.PR (Good)
open SetLogic.PR.Arith (v₁ up₂ SetTI TI Progress)
variable {w v u : Place} {N : Names} {d : Diagram (frame q N)}

section
/-! Transport of membership through equal names in the object worlds. -/
variable {a b : N.At w}

theorem rightMember (h : SameAt d a b) (r : Go q w v) (t : N.At v)
    (e : Mem d v t (writeAt r a)) : Mem d v t (writeAt r b) := by
  let u : Args N 1 w := fun _ => a
  let y := cons b u
  have z : Sat d w (cons a u) (.all (SetLogic.imp (.mem 0 2) (.mem 0 1))) := by
    intro v f t
    apply Diagram.imply
    intro i k p
    rw [insert,insert] at p ⊢
    have prem := (Diagram.lookup (d := d) (w := i) _ 0 2).mp p
    exact (Diagram.lookup (d := d) (w := i) _ 0 1).mpr prem
  let σ : Args N 3 v := cons t (moveAt r y)
  have j : Sat d v σ (SetLogic.imp (.mem 0 2) (.mem 0 1)) := h u (.all (SetLogic.imp (.mem 0 2) (.mem 0 1))) z r t
  exact (Diagram.lookup (d := d) (w := v) σ 0 1).mp
    (applyAt (n := 3) (d := d) (w := v) (B := .mem 0 1) (A := .mem 0 2) (ρ := σ) (fun {i} => @j i)
      ((Diagram.lookup (d := d) (w := v) σ 0 2).mpr e))

theorem leftMember (h : SameAt d a b) (r : Go q w v) (t : N.At v)
    (e : Mem d v (writeAt r a) t) : Mem d v (writeAt r b) t := by
  let u : Args N 1 w := fun _ => a
  let y := cons b u
  have z : Sat d w (cons a u) (.all (SetLogic.imp (.mem 2 0) (.mem 1 0))) := by
    intro v f t
    apply Diagram.imply
    intro i k p
    rw [insert,insert] at p ⊢
    have prem := (Diagram.lookup (d := d) (w := i) _ 2 0).mp p
    exact (Diagram.lookup (d := d) (w := i) _ 1 0).mpr prem
  let σ : Args N 3 v := cons t (moveAt r y)
  have j : Sat d v σ (SetLogic.imp (.mem 2 0) (.mem 1 0)) := h u (.all (SetLogic.imp (.mem 2 0) (.mem 1 0))) z r t
  exact (Diagram.lookup (d := d) (w := v) σ 1 0).mp
    (applyAt (n := 3) (d := d) (w := v) (B := .mem 1 0) (A := .mem 2 0) (ρ := σ) (fun {i} => @j i)
      ((Diagram.lookup (d := d) (w := v) σ 2 0).mpr e))

end

section
/-! Reflecting equality by the ordinal properties of the object numerals. -/
variable {l : Numerals q N}

structure Ordinals (d : Diagram (frame q N)) (l : Numerals q N) : Prop where
  lt : ∀ {w} (x y : Index w), Have w.base (holds lessCode x.val y.val) →
    Mem d w (l.name x) (l.name y)
  irrefl : ∀ {w} (y : Index w), Mem d w (l.name y) (l.name y) → End q w

theorem Ordinals.eqCase (o : Ordinals d l) (x y : Index w)
    (e : SameAt d (l.name x) (l.name y))
    (k : ∀ {v} (a : Go q w v), IsEqual v.base (shift a x).val (shift a y).val → End q v) :
    End q w := by
  refine compareOpen x.property y.property (member q w.num) ?_ ?_ ?_
  · intro Y F f r h
    let a := Go.wk q w r
    have s := o.lt (shift a x) (shift a y) h
    rw [← l.change,← l.change] at s
    apply o.irrefl (shift a y)
    rw [← l.change]
    exact leftMember e a _ s
  · exact fun r => k (Go.wk q w r)
  · intro Y F f r h
    let a := Go.wk q w r
    have s := o.lt (shift a y) (shift a x) h
    rw [← l.change,← l.change] at s
    apply o.irrefl (shift a y)
    rw [← l.change]
    exact rightMember e a _ s

theorem descendPath (x : Index w) (a : Go q w v)
    (p : Travel w.base q x.val w.term) :
    Travel v.base q (shift a x).val v.term :=
  Path.compose (q := q) (x.property.pull a.weakening) (w.num.pull a.weakening) v.num
    (carryPath p a.weakening) a.along

theorem Ordinals.puncture (o : Ordinals d l) (x y : Index w)
    (e : SameAt d (l.name x) (l.name y)) (h : Away w.base q x.val w.term)
    (t : Travel w.base q y.val w.term) : End q w := by
  refine o.eqCase x y e ?_
  intro v a p
  let i := (shift a x).property
  let j := (shift a y).property
  let r := nat v.base
  have b : Over v.base (route q Prod.snd (v.term ∘ Prod.fst)) 0 :=
    routeType q r.var (v.num.pull r.drop)
  have s := along b j i (Multiple.reversePath i j p) (descendPath y a t)
  exact cross (q := q) i (w.num.pull a.weakening) v.num (h.pull a.weakening) a.along s

end

section
/-! The actual negative test as membership in a selected subset. -/
abbrev Guard (_q : PR 2) := ∀ {w : Place}, Index w → Prop
def chosen (q : PR 2) : Guard q := fun {w} x => Away w.base q x.val w.term

structure Selection (d : Diagram (frame q N)) (l : Numerals q N)
    (P : Guard q) (o : N.At w) : Prop where
  enter : ∀ {v} (a : Go q w v) (x : Index v), P x → Mem d v (l.name x) (writeAt a o)
  cover : ∀ {v} (a : Go q w v) (y : N.At v), Mem d v y (writeAt a o) →
    (∀ {u} (b : Go q v u) (x : Index u), P x → SameAt d (l.name x) (writeAt b y) →
      End q u) → End q v

variable {l : Numerals q N} {P : Guard q} {o t : N.At w}

theorem Selection.subset (h : Selection d l P t) (k : Natural d l o)
    (a : Go q w v) (y : N.At v) (m : Mem d v y (writeAt a t)) :
    Mem d v y (writeAt a o) := by
  apply d.mem.stable
  intro u b fail
  refine h.cover (link a b) (writeAt b y) (ship (d := d) (w := v) b m) ?_
  intro r c x _ e
  apply fail c
  rw [← past,Pair,insert]
  change Mem d r (writeAt c (writeAt b y)) (writeAt (link (link a b) c) o)
  exact leftMember e (here q r) _ (k.intro (link (link a b) c) x)

theorem Selection.sign (h : Selection d l (chosen q) t) (k : Ordinals d l)
    (a : Go q w v) (x : Index v) :
    Mem d v (l.name x) (writeAt a t) ↔ Away v.base q x.val v.term := by
  refine ⟨?_,h.enter a x⟩
  intro m
  apply (site q v.base).dismiss (coneType q x.property) v.num
  intro Y F f z r i path come
  let u : Place := ⟨Y,F,z,i⟩
  let b : Go q v u := ⟨f,r,path⟩
  refine h.cover (link a b) (writeAt b (l.name x)) (ship (d := d) (w := v) b m) ?_
  intro s c y away eq
  change SameAt d (l.name y) (writeAt (link b c) (l.name x)) at eq
  rw [l.change] at eq
  exact k.puncture y (shift (link b c) x) eq away (descendPath (shift b x) c come)

end

end Annotated.Layered.Endpoint

/-! Interpret a stable object predicate as persistent truth in open contexts. Verify
each direction of the correspondence between the two relative negations in arbitrary
open contexts. -/
namespace Annotated.Layered.NamesModel
open Write _root_.Annotated.Layered.Script _root_.Annotated.Layered.Script.Arithmetic.Path _root_.Annotated.Layered.Mahlo _root_.Annotated.Layered.Mahlo.VTree
open _root_.Annotated.Layered.Script.Arithmetic hiding K
open SetLogic (PR)
open IIR.Beth IIR.Beth.Frame
open _root_.Annotated.Layered.Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable [Book] [Wide.Syntax] [Wide.Rules] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

def Accept (w : Endpoint.Place) (R : Place.Row w.X) :=
  Place.Has w.base R w.term

omit [Wide.Rules]
  [WithComputation] in
theorem persists (h : Place.Fixed w.base (room q) l R) (a : Go q w v)
    (p : Accept w R) : Accept v (R ∘ a.subst) :=
  h.move a.weakening (w.num.pull a.weakening) v.num a.along (p.pull a.weakening)

theorem rejects (h : Place.Fits w.base (room q) l R) :
    Accept w (Place.no (room q) R) ↔
    ∀ {v} (a : Go q w v), Accept v (R ∘ a.subst) → End q v := by
  constructor
  · intro t v a e
    exact (site q v.base).refute (h.pull a.weakening) (w.num.pull a.weakening)
      (t.pull a.weakening) v.num a.along e
  · intro t
    apply (site q w.base).dismiss h w.num
    intro Y L f u k i p e
    exact t (v := ⟨Y,L,u,i⟩) ⟨f,k,p⟩ e

theorem stability (h : Place.Fixed w.base (room q) l R)
    (k : ∀ {v} (a : Go q w v),
      (∀ {u} (b : Go q v u), Accept u (R ∘ (link a b).subst) → End q u) → End q v) :
    Accept w R := by
  apply h.extract w.num
  apply (rejects ((site q w.base).fitsNo h.typed)).mpr
  intro v a t
  exact k a ((rejects (w := v) (q := q) (h.typed.pull a.weakening)).mp t)

theorem positive (h : Place.Fixed w.base (room q) l R) (p : End q w) :
    Accept w R :=
  stability h (fun a _ => Endpoint.later a p)

end Annotated.Layered.NamesModel

namespace Annotated.Layered.Encoding

section
open _root_.Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Write _root_.Annotated.Layered.Script _root_.Annotated.Layered.Mahlo
open _root_.Annotated.Layered.Script.Arithmetic hiding K

section
/-! Natural-number histories use an explicitly annotated function space at each position. -/
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] [WithElim] {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z}
variable {F H A B I J x y z a b f g k t u v m n : Obj X} {i j : Nat}

def listOf (F : Obj X) := line (K Counting.ℕᵢ) (VTree.Name 0 F)
def unionOf (F v f : Obj X) := VTree.plainFamily 0 F v (K Counting.ℕᵢ) f

def useTail (F f : Obj X) : Success X := fun p k _ => val Counting.ℕᵢ (VTree.Name 0 F p) (f p) k
def extend (F a f : Obj X) :=
  Wide.recursion (VTree.Name 0 F) a (useTail F f)
def fresh (F v : Obj X) : Success X := fun p _ f =>
  extend (K (F p)) (unionOf (K (F p)) (K (v p)) (K f)) (K f) ()
def recordAt (F v : Obj X) :=
  Wide.recursion (listOf F) (fixed (K Counting.ℕᵢ) (VTree.Name 0 F) (Vacant.nil F)) (fresh F v)
def history (F v n : Obj X) := call (K Counting.ℕᵢ) (listOf F) (recordAt F v) n
def read (F v n k : Obj X) := call (K Counting.ℕᵢ) (VTree.Name 0 F) (history F v n) k
def code (F v n : Obj X) := read F v n (K Counting.zero)

variable (h : Form E F 1)
include h

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules] in
omit [WithElim] in
theorem listForm : Form E (listOf F) 1 := funSpace (nat E) (VTree.names h)

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules] in
omit [WithElim] in
theorem nextCourse (s : TermAt E a (VTree.Name 0 F)) (p : TermAt E f (listOf F)) :
    Course E 1 (VTree.Name 0 (F ∘ Prod.fst)) a (useTail F f) := by
  refine ⟨(VTree.names h).wk (nat E).drop,s,?_⟩
  intro Y L m n u r i _
  exact use (nat L) ((VTree.names h).wk r) (p.pull r) i

omit [Vacant.Syntax]
  [Vacant.Rules] in
omit [WithElim] in
theorem extendAt (s : TermAt E a (VTree.Name 0 F)) (p : TermAt E f (listOf F)) :
    TermAt E (extend F a f) (listOf F) :=
  Wide.full (VTree.names h) (nextCourse h s p)

variable (r : TermAt E v F)
include r

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules] in
omit [WithElim] in
theorem unionAt (p : TermAt E f (listOf F)) : TermAt E (unionOf F v f) (VTree.Name 0 F) :=
  VTree.make h (nat E) (keep (nat E) h r) p

omit h r [Book]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [WithTrees]
  [WithElim] in
theorem freshAt {m : Y → X} {u n : Obj Y} (F v : Obj X) :
    (fun y => fresh F v (m y) (n y) (u y)) =
    extend (F ∘ m) (unionOf (F ∘ m) (v ∘ m) u) u := by
  funext y
  rfl

omit [WithElim] in
theorem build : Course E 1 (listOf F ∘ Prod.fst) (fixed (K Counting.ℕᵢ) (VTree.Name 0 F) (Vacant.nil F)) (fresh F v) := by
  refine ⟨(listForm h).wk (nat E).drop,
    keep (nat E) (VTree.names h) (Vacant.nilAt h),?_⟩
  intro Y L m n u t _ p
  rw [freshAt]
  exact extendAt (h.wk t) (unionAt (h.wk t) (r.pull t) p) p

omit [WithElim] in
theorem historyAt (i : Num E n) : TermAt E (history F v n) (listOf F) :=
  use (nat E) (listForm h) (Wide.full (listForm h) (build h r)) i

omit [WithElim] in
theorem valueAt (i : Num E n) (j : Num E k) : TermAt E (read F v n k) (VTree.Name 0 F) :=
  use (nat E) (VTree.names h) (historyAt h r i) j

omit [WithElim] in
theorem codeAt (i : Num E n) : TermAt E (code F v n) (VTree.Name 0 F) :=
  valueAt h r i (start E)

end

section
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z}
variable {F H A B I J x y z a b f g k t u v m n : Obj X} {i j : Nat}
variable (h : Form E F 1) (r : TermAt E v F)
include h r

section
/-! Reading the two table constructors changes the codomain annotation via its beta law. -/
theorem nilAt (p : Num E k) :
    EqAt E (read F v (K Counting.zero) k) (Vacant.nil F) (VTree.Name 0 F) := by
  let u := arrowEq (nat E) (VTree.names h) (Wide.beginEq (listForm h) (build h r)) p p.same
  exact u.thenEq (Script.beta (nat E) ((VTree.names h).wk (nat E).drop)
    ((Vacant.nilAt h).pull (nat E).drop) p)

omit r [Wide.Rules]
  [Vacant.Rules] in
theorem passIndex (p : Num E k)
    (b : EqAt E (history F v (succ n)) (fun x => fresh F v x (n x) (history F v n x)) (listOf F)) :
    EqAt E (read F v (succ n) k)
      (call (K Counting.ℕᵢ) (VTree.Name 0 F)
        (extend F (unionOf F v (history F v n)) (history F v n)) k)
      (VTree.Name 0 F) := by
  have e : EqAt E (history F v (succ n))
      (extend F (unionOf F v (history F v n)) (history F v n)) (listOf F) := by
    have j := freshAt (m := id) (n := n) (u := history F v n) F v
    have r' : (fun x => fresh F v x (n x) (history F v n x)) =
        extend F (unionOf F v (history F v n)) (history F v n) := j
    rw [r'] at b
    exact b
  let a := nat E
  let g := VTree.names h
  exact arrowEq a g e p p.same

end

section
/-! Reading the two table constructors changes the codomain annotation via its beta law. -/
theorem consAt (i : Num E n) (p : Num E k) :
    EqAt E (read F v (succ n) k)
      (call (K Counting.ℕᵢ) (VTree.Name 0 F)
        (extend F (unionOf F v (history F v n)) (history F v n)) k)
      (VTree.Name 0 F) :=
  passIndex (v := v) (n := n) h p (Wide.endEq (listForm h) (build h r) i)

theorem successorAt (i : Num E n) :
    EqAt E (code F v (succ n)) (unionOf F v (history F v n)) (VTree.Name 0 F) :=
  let b := historyAt h r i
  (consAt h r i (start E)).thenEq (Wide.beginEq (VTree.names h) (nextCourse h (unionAt h r b) b))

theorem carryAt (i : Num E n) (p : Num E k) :
    EqAt E (read F v (succ n) (succ k)) (read F v n k) (VTree.Name 0 F) :=
  let b := historyAt h r i
  (consAt h r i (increment p)).thenEq (Wide.endEq (VTree.names h) (nextCourse h (unionAt h r b) b) p)

theorem varyAt (s : Num E m) (_t : Num E n) (e : EqAt E m n (K Counting.ℕᵢ)) :
    EqAt E (code F v m) (code F v n) (VTree.Name 0 F) :=
  arrowEq (nat E) (VTree.names h) (arrowEq (nat E) (listForm h) (Wide.full (listForm h) (build h r)).same s e) (start E) (start E).same

end

end

section
/-! Names have an internal identity type as well as judgemental equality. -/
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [Recipes] [WithTrees] [WithElim] {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z}
variable {F H A B I J x y z a b f g k t u v m n : Obj X} {i j : Nat}

abbrev SameName (E : Base X) (F a b : Obj X) :=
  Have E (Mahlo.path 1 (VTree.Name 0 F) a b)

variable (h : Form E F 1)
include h

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [WithElim] in
theorem pathCong (s : TermAt E a (VTree.Name 0 F)) (s' : TermAt E x (VTree.Name 0 F))
    (t : TermAt E b (VTree.Name 0 F)) (t' : TermAt E y (VTree.Name 0 F))
    (e : EqAt E a x (VTree.Name 0 F)) (g : EqAt E b y (VTree.Name 0 F)) :
    Same E (Mahlo.path 1 (VTree.Name 0 F) a b) (Mahlo.path 1 (VTree.Name 0 F) x y) 1 := by
  let u := VTree.names h
  let k := u.wk u.drop
  exact together u k s s' e t t' g (idForm (k.wk k.drop) (u.var.pull k.drop) k.var)

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [WithElim] in
theorem readSame (s : TermAt E a (VTree.Name 0 F)) (t : TermAt E b (VTree.Name 0 F))
    (e : EqAt E a b (VTree.Name 0 F)) : SameName E F a b :=
  (given (reflexive (VTree.names h) s)).convert (pathCong h s s s t s.same e)

variable (r : TermAt E v F)
include r

omit [WithElim] in
theorem restate (s : TermAt E a (VTree.Name 0 F)) (i : Num E m) (j : Num E n)
    (e : IsEqual E m n) (u : SameName E F a (code F v m)) : SameName E F a (code F v n) :=
  let b := nat E
  along (idForm ((VTree.names h).wk b.drop) (s.pull b.drop)
    (codeAt (h.wk b.drop) (r.pull b.drop) b.var)) i j e u

omit [WithElim] in
theorem respect (i : Num E m) (j : Num E n) (e : IsEqual E m n) :
    SameName E F (code F v m) (code F v n) :=
  restate h r (codeAt h r i) i j e (given (reflexive (VTree.names h) (codeAt h r i)))

end

end

section
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write Annotated.Layered.Script Annotated.Layered.Mahlo
open Annotated.Layered.Script.Arithmetic hiding K

section
/-! At each interpreted position, use equality of names at level zero as the motive
for induction on the natural numbers. This avoids quantifying over all of U₁ to obtain
identities between table entries. -/
structure Panel (X : Type) where
  F : Obj X
  lamp : Obj X
  M : Place.Room X
  D : Place.Grid X
  atP : Obj X

def Panel.to {X Y : Type} (p : Panel X) (m : Y → X) : Panel Y :=
  ⟨p.F ∘ m, p.lamp ∘ m, p.M.to m, p.D ∘ m, p.atP ∘ m⟩

def Panel.item [Wide.Syntax] [Recipes] [Vacant.Syntax] {X : Type} (p : Panel X) (n k : Obj X) : Obj X :=
  Place.atW (VTree.similar 0 0 p.F p.M p.D
    (read p.F p.lamp n k) (code p.F p.lamp (minus k n))) p.atP

def readLine [Wide.Syntax] [Recipes] [Vacant.Syntax] (p : Panel Unit) (n : Term) : Term :=
  prod (K Counting.ℕᵢ) ((p.to Prod.fst).item (K n) Prod.snd) ()

def Panel.all [Wide.Syntax] [Recipes] [Vacant.Syntax] {X : Type} (p : Panel X) (n : Obj X) : Obj X :=
  fun x => readLine (p.to (fun _ => x)) (n x)

structure Licensed [Book] {X : Type} (E : Base X) (p : Panel X) : Prop where
  view : VTree.Sense E 0 0 p.F p.M p.D
  bright : TermAt E p.lamp p.F
  here : Place.Here E p.M p.atP

variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y}
  {p : Panel X} {n k : Obj X}
namespace Licensed
variable (a : Licensed E p)
include a

omit [Wide.Syntax]
  [Wide.Rules]
  [Vacant.Syntax]
  [Vacant.Rules]
  [Recipes]
  [WithTrees]
  [WithComputation] in
theorem pull {m : Y → X} (f : Arrow L E m) : Licensed L (p.to m) :=
  ⟨a.view.pull f,a.bright.pull f,a.here.pull f⟩

theorem itemAt (s : Num E n) (t : Num E k) : Form E (p.item n k) 0 :=
  (a.view.similarAt (valueAt a.view.syntaxTy a.bright s t)
    (codeAt a.view.syntaxTy a.bright (diff t s))).typed.use a.here

theorem allAt (s : Num E n) : Form E (p.all n) 0 :=
  let b := nat E
  makePi b ((a.pull b.drop).itemAt (s.pull b.drop) b.var)

theorem actualPath (s : Num E n) (t : Num E k)
    (g : SameName E p.F (read p.F p.lamp n k) (code p.F p.lamp (minus k n))) :
    Have E (p.item n k) := by
  let u := valueAt a.view.syntaxTy a.bright s t
  let z := codeAt a.view.syntaxTy a.bright (diff t s)
  exact (a.view.linkedVia a.view.computeAt u z z a.here g).mpr (a.view.self z a.here)

theorem first (t : Num E k) : Have E (p.item (K Counting.zero) k) := by
  let z := start E
  let h := a.view.syntaxTy
  let r := a.bright
  have e := (nilAt h r t).thenEq (nilAt h r z).rev
  let s := valueAt h r z t
  exact a.actualPath z t (restate h r s z (diff t z)
    (Multiple.reversePath (diff t z) z (annihilate t)) (readSame h s (codeAt h r z) e))

theorem head (s : Num E n) : Have E (p.item n (K Counting.zero)) :=
  let h := a.view.syntaxTy
  let r := a.bright
  a.actualPath s (start E) (readSame h (codeAt h r s) (codeAt h r (diff (start E) s))
    (varyAt h r s (diff (start E) s) (baseDiff s).rev))

theorem member (s : Num E n) (t : Num E k) (f : Have E (p.all n)) :
    Have E (p.item n k) :=
  let b := nat E
  Have.atArg f b ((a.pull b.drop).itemAt (s.pull b.drop) b.var) t

end Licensed

end

section
/-! Read the sequence one step at a time using equality of names at level zero.
Universal quantification ranges over actual term indices, and equality concerns the
names at the current position. -/
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y}
  {p : Panel X} {n k : Obj X}
namespace Licensed
variable (a : Licensed E p)
include a

theorem skip (s : Num E n) (f : Have E (p.all n)) (t : Num E k) :
    Have E (p.item (succ n) (succ k)) := by
  let h := a.view.syntaxTy
  let r := a.bright
  let u := valueAt h r s t
  let w := valueAt h r (increment s) (increment t)
  let b := codeAt h r (diff t s)
  let l := diff (increment t) (increment s)
  let e := codeAt h r l
  let one := a.view.conform w u a.here (carryAt h r s t)
  let g := a.view.trans w u b a.here one (a.member s t f)
  let line := respect h r (diff t s) l (Multiple.reversePath l (diff t s) (shift t s))
  let two := (a.view.linkedVia a.view.computeAt b e e a.here line).mpr (a.view.self e a.here)
  exact a.view.trans w b e a.here g two

theorem nextItem (s : Num E n) (e : Have E (p.all n)) (t : Num E k) :
    Have E (p.item (succ n) k) := by
  let b := nat E
  let d := (a.pull b.drop).itemAt (increment (s.pull b.drop)) b.var
  let u := (a.pull b.drop).skip (s.pull b.drop) (e.pull b.drop) b.var
  exact splitNumber d (a.head (increment s)) u t

theorem nextTable (s : Num E n) (e : Have E (p.all n)) :
    Have E (p.all (succ n)) := by
  let b := nat E
  let d := (a.pull b.drop).itemAt (increment (s.pull b.drop)) b.var
  exact abstractArg b d ((a.pull b.drop).nextItem (s.pull b.drop) (e.pull b.drop) b.var)

theorem starts : Have E (p.all (K Counting.zero)) :=
  let b := nat E
  abstractArg b ((a.pull b.drop).itemAt (start _) b.var) ((a.pull b.drop).first b.var)

theorem complete (s : Num E n) : Have E (p.all n) := by
  let b := nat E
  let t := (a.pull b.drop).allAt b.var
  let j := b.drop.comp t.drop
  exact induct (D := (p.to Prod.fst).all Prod.snd) t a.starts
    ((a.pull j).nextTable (b.var.pull t.drop) (given t.var)) s

theorem actual (s : Num E n) (t : Num E k) :
    Place.Has E (VTree.similar 0 0 p.F p.M p.D
      (read p.F p.lamp n k) (code p.F p.lamp (minus k n))) p.atP :=
  a.member s t (a.complete s)

end Licensed

end

end

end Annotated.Layered.Encoding
