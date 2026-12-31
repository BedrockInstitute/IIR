module

public import IIR.Derived.Computation
public import IIR.Induction.Transport

@[expose] public section

set_option autoImplicit false

namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}

variable [WithElim]

theorem Scheme.induct (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (h : TermAt E P (property r l I O (atFamily r I O S))) :
    Form E (fun x => (spec r I O x).induction l (S x) (P x))
      (max (max r.data (r.ih l)) (max r.data l)) := by
  let d := p.byMotive s h
  exact funSpace d.algebraType d.sectionSpace

theorem Scheme.predicateStep (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) (l : Nat) :
    Form E (fun x => (spec r I O x).predicateStep l (S x))
      (max (max r.data (l+1)) (max (max r.data (r.ih l)) (max r.data l))) := by
  let h := (p.decoder s).propertyForm l
  exact makePi h ((p.pull h.drop).induct (s.pull h.drop) h.var)

theorem Induction.eliminate (p : Induction E r I O S P l)
    (k : TermAt E g (provesStep r l I O S P)) :
    TermAt E (byInduction r l I O S P g) (sections r l I O (atFamily r I O S) P) := by
  let q := p.toScheme
  let h := p.toDecoder.propertyForm l
  let d := applyTerm q.sig ((q.pull q.sig.drop).predicateStep q.sig.var l) (q.elimHead l) p.signature
  let a := applyTerm h ((q.pull h.drop).induct (p.signature.pull h.drop) h.var) d p.pred
  exact use p.algebraType p.sectionSpace a k

end Annotated.Script

namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}
open GeneralIIR.Builder

theorem changed {B D : Obj X} (e : Same E a B i) (w : B = D) :
    Same E a D i := w ▸ e

theorem paired (A B : TypeAt (Fixed.site E) l) (h : Includes Fixed.atTable Sums) :
    (Indexed.smallPair A B h).code = fun x => (times l l (A.code x) (B.code x)).ty := by
  funext x
  exact Words.written A B h x

variable [WithIR]
theorem Motive.shown (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (R : Value p.labelled.q.sig) (y₀ : Value p.labelled.q.p.I)
    (t : Value (p.labelled.q.input R y₀)) :
    (p.labelled.hyp R y₀ t).code = IHAt ⟨.indexed k,i,j⟩ l I O T v P R.code y₀.code t.code := rfl

theorem Motive.labelBranch (p : Motive E ⟨.indexed k,i,j⟩ I O T v P l)
    (A : TypeAt (Fixed.site E) i) (b : Value (p.labelled.q.p.maps A))
    (f₀ : Value (p.labelled.q.field A b)) :
    (p.labelled.branchIH A b f₀).code =
      premises ⟨.indexed k,i,j⟩ l I O T P A.code b.code f₀.code := rfl

theorem Motive.basic (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (R : Value p.unmarked.q.sig) (y₀ : Obj X)
    (t : Value (p.unmarked.q.input R)) :
    (p.unmarked.hyp R t).code = IHAt ⟨.plain,i,j⟩ l I O T v P R.code y₀ t.code := rfl

theorem Motive.plainBranch (p : Motive E ⟨.plain,i,j⟩ I O T v P l)
    (A : TypeAt (Fixed.site E) i) (b : Obj X)
    (f₀ : Value (p.unmarked.q.field A)) :
    (p.unmarked.branchIH A f₀).code =
      premises ⟨.plain,i,j⟩ l I O T P A.code b f₀.code := rfl

end Annotated.Script

section
/-! IH at a nonterminal label. The displayed second component retains
the continuation at all of the decoded outputs. -/
set_option maxHeartbeats 1200000
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {r : IIR.Levels}
  {I O T v a u f g S z y : Obj X} {i j k l : Nat}
variable {P w : Obj X}

namespace Motive
variable [WithIR] (p : Motive E r I O T v P l) (q : TermAt E z I)
include p q

theorem ihArg (h : Form E a r.i) (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    Same E (IHAt r l I O T v P (fun x => (spec r I O x).arg (a x) (S x)) z f)
      (IHAt r l I O T v P (fun x => val (a x) (sigTy r I O x) (S x)
        (firstOf r I O T v a S z f x)) z (restOf r I O T v a S z f)) (r.ih l) := by
  let b := p.payload (p.arg h s) q
  rcases r with ⟨_|k,i,j⟩
  · refine changed (Fixed.equalType (p.unmarked.hypArg (Fixed.ty h) (Fixed.tm (funSpace h p.sig) s)
      (Fixed.tm b t))) ?_
    unfold GeneralIIR.Builder.Plain.Pred.later
    erw [p.basic _ z]
    rfl
  · refine changed (Fixed.equalType (p.labelled.hypArg (Fixed.ty h) (Fixed.tm (funSpace h p.sig) s)
      (Fixed.tm p.ty q) (Fixed.tm b t))) ?_
    unfold GeneralIIR.Builder.Indexed.Pred.later
    erw [p.shown]
    rfl

theorem ihRec (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    let k := children r I O T v a u S z f
    let B := premises r l I O T P a u k
    let D := furtherIH r l I O T v P a u S z f
    Same E (IHAt r l I O T v P
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z f)
      (fun x => (times (r.ih l) (r.ih l) (B x) (D x)).ty) (r.ih l) := by
  let b := p.payload (p.recField h m s) q
  let c := funSpace (p.results h m) p.sig
  rcases r with ⟨_|k,i,j⟩
  · refine changed (Fixed.equalType (p.unmarked.hypRec (Fixed.ty h) (Fixed.tm c s) (Fixed.tm b t))) ?_
    unfold GeneralIIR.Builder.Plain.Pred.newest GeneralIIR.Builder.Plain.Pred.remaining
    erw [paired _ _ p.unmarked.q.pairs,p.plainBranch _ u,p.basic _ z]
    rfl
  · refine changed (Fixed.equalType (p.labelled.hypRec (Fixed.ty h) (Fixed.tm (funSpace h p.ty) m)
      (Fixed.tm c s) (Fixed.tm p.ty q) (Fixed.tm b t))) ?_
    unfold GeneralIIR.Builder.Indexed.Pred.newest GeneralIIR.Builder.Indexed.Pred.remaining
    erw [paired _ _ p.labelled.q.pairs,p.labelBranch,p.shown]
    rfl

end Motive
end Annotated.Script

end

/-! Concrete annotated constructor arguments and the constant motive. -/
namespace Annotated.Counting
open Write

def v := plain.out signature
def entry (b : Term) := plain.shapeType ℕᵢ v (either b) (star 0)
def choices : SumTy := ⟨0,0,bool,fn bool (U 0) entry⟩

def zero := plain.intro signature (star 0) (choices.pair yes (star 0))
def step : SumTy := times 0 0 (unit 0 ⟶ ℕᵢ) (unit 0)
def next (n : Term) :=
  plain.intro signature (star 0)
    (choices.pair no (step.pair (fn (unit 0) ℕᵢ fun _ => n) (star 0)))

def motive := fn ℕᵢ (U 0) fun _ => ℕᵢ

end Annotated.Counting

section
/-! The natural signature, its Boolean tests, and the decoded carrier. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] {X : Type} {E : Base X}
  {a b f g : Obj X} {i j : Nat}

abbrev Num (E : Base X) (a : Obj X) := TermAt E a (K ℕᵢ)
abbrev Bit (E : Base X) (a : Obj X) := TermAt E a (K bool)
abbrev Sig (E : Base X) (a : Obj X) := TermAt E a (K plain.sig)
abbrev Payload (S : Obj X) := fun x => plain.shapeType ℕᵢ Counting.v (S x) (star 0)
abbrev Input (a : Obj X) : Obj X := fun x => entry (a x)
abbrev Any (E : Base X) (t : Obj X) := TermAt E t (K (unit 0))

theorem basic (E : Base X) : Scheme E plain.r (K plain.I) (K plain.O) :=
  Scheme.basic 0 (one E 0)

def fixed (a b f : Obj X) : Obj X := fun x => fn (a x) (b x) fun _ => f x

theorem keep (s : Form E a i) (w : Form E b j) (u : TermAt E f b) :
    TermAt E (fixed a b f) (fun x => a x ⟶ b x) :=
  funLam s w (u.pull s.drop)

theorem unchanged (s : Form E a i) (w : Form E b j) (u : TermAt E f b)
    (t : TermAt E g a) : EqAt E (call a b (fixed a b f) g) f b :=
  beta s (w.wk s.drop) (u.pull s.drop) t

theorem pointMap (E : Base X) :
    TermAt E (K (fn (unit 0) (unit 0) fun _ => star 0)) (K (unit 0 ⟶ unit 0)) :=
  keep (one E 0) (one E 0) (sole E 0)

theorem unitArrow (E : Base X) : Form E (K (unit 0 ⟶ unit 0)) 0 :=
  funSpace (one E 0) (one E 0)

variable [WithIR]

theorem terminal (E : Base X) : Sig E (K done) :=
  (basic E).stop (sole E 0) (sole E 0)

theorem branchSig (E : Base X) : Sig E (K branch) :=
  (basic E).recField (one E 0) (pointMap E) (keep (unitArrow E) (basic E).sig (terminal E))

def flags := fn bool (U 1) fun _ => plain.sig

theorem bitContinuation (E : Base X) :
    TermAt E (K flags) (K (bool ⟶ U 1)) :=
  constant (bit E) (basic E).sig

theorem applyChoice (s : Bit E a) : Same E (fun x => fibre bool 1 flags (a x))
    (K plain.sig) 1 :=
  constBeta (bit E) s (basic E).sig

theorem decision (t : Bit E a) : Sig E (fun x => either (a x)) :=
  (byBit (bitContinuation E)
    ((terminal E).conv (applyChoice (trueBit E)).rev)
    ((branchSig E).conv (applyChoice (falseBit E)).rev) t).conv (applyChoice t)

theorem yesSig (E : Base X) : EqAt E (K (either yes)) (K done) (K plain.sig) :=
  (bitBeta (bitContinuation E)
    ((terminal E).conv (applyChoice (trueBit E)).rev)
    ((branchSig E).conv (applyChoice (falseBit E)).rev) true).conv (applyChoice (trueBit E))

theorem noSig (E : Base X) : EqAt E (K (either no)) (K branch) (K plain.sig) :=
  (bitBeta (bitContinuation E)
    ((terminal E).conv (applyChoice (trueBit E)).rev)
    ((branchSig E).conv (applyChoice (falseBit E)).rev) false).conv (applyChoice (falseBit E))

theorem decideSig (E : Base X) :
    TermAt E (K (fn bool plain.sig either)) (K (bool ⟶ plain.sig)) :=
  funLam (bit E) (basic _).sig (decision (bit E).var)

theorem sig (E : Base X) : Sig E (K signature) :=
  (basic E).arg (bit E) (decideSig E)

end Annotated.Script.Arithmetic

namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithData] {X : Type}

theorem decoding (E : Base X) :
    Decoder E plain.r (K plain.I) (K plain.O) (K ℕᵢ) (K Counting.v) :=
  (basic E).decoder (sig E)

theorem nat (E : Base X) : Form E (K ℕᵢ) 0 :=
  (decoding E).fiber (sole E 0)

end Annotated.Script.Arithmetic

end

/-! Joint change of the family labels and both projections of a sum. -/
namespace Annotated.Script
open Write
variable [Book] {X : Type} {E : Base X} {a b c f : Obj X} {i j : Nat}

theorem sumRight (p : Form E a i) (h : TermAt E b (fun x => a x ⟶ U j))
    (e : EqAt E b c (fun x => a x ⟶ U j)) :
    Same E (fun x => (sum i j a b x).ty) (fun x => (sum i j a c x).ty) (max i j) :=
  let z := funSpace p (univ E j)
  sameFill z (sumForm (p.wk z.drop) z.var) h e.second e

structure Recast (E : Base X) (a b c : Obj X) (i j : Nat) : Prop where
  base : Form E a i
  left : TermAt E b (fun x => a x ⟶ U j)
  right : TermAt E c (fun x => a x ⟶ U j)
  equiv : EqAt E b c (fun x => a x ⟶ U j)

namespace Recast
variable (h : Recast E a b c i j)
include h

theorem pairEq : Same E (fun x => (sum i j a b x).ty) (fun x => (sum i j a c x).ty)
    (max i j) := sumRight h.base h.left h.equiv

theorem fstEq (t : TermAt E f (fun x => (sum i j a c x).ty)) :
    EqAt E (fun x => (sum i j a b x).fst (f x)) (fun x => (sum i j a c x).fst (f x)) a := by
  let s := funSpace h.base (univ E j)
  let w := h.base.wk s.drop
  let r := sumForm w s.var
  let q := s.drop.comp r.drop
  exact togetherBody s r h.left h.right h.equiv (t.conv h.pairEq.rev) t
    (t.conv h.pairEq.rev).same (h.base.wk q)
    (proj₁ (h.base.wk q) (s.var.pull r.drop) r.var)

theorem sndEq (t : TermAt E f (fun x => (sum i j a c x).ty)) :
    EqAt E (fun x => (sum i j a b x).snd (f x)) (fun x => (sum i j a c x).snd (f x))
      (fun x => fibre (a x) j (b x) ((sum i j a b x).fst (f x))) := by
  let s := funSpace h.base (univ E j)
  let w := h.base.wk s.drop
  let r := sumForm w s.var
  let q := s.drop.comp r.drop
  let k := h.base.wk q
  let v := s.var.pull r.drop
  exact togetherBody s r h.left h.right h.equiv (t.conv h.pairEq.rev) t
    (t.conv h.pairEq.rev).same (mapType k v (proj₁ k v r.var)) (proj₂ k v r.var)
end Recast

end Annotated.Script

/-! Computing the input type under all three signature reductions. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithData] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def tail (f : Term) := val (unit 0 ⟶ unit 0) plain.sig
  (fn (unit 0 ⟶ unit 0) plain.sig fun _ => done)
  (plain.values ℕᵢ Counting.v (unit 0) (fn (unit 0) (unit 0) fun _ => star 0) f)

theorem shape (s : Sig E S) : Form E (Payload S) 0 :=
  (decoding E).payload s (sole E 0)

theorem shapeCong (s : Sig E S) (h : Sig E H) (w : EqAt E S H (K plain.sig)) :
    Same E (Payload S) (Payload H) 0 :=
  sameFill (basic E).sig (shape (basic E).sig.var) s h w

theorem input (b₀ : Bit E b) : Form E (Input b) 0 := shape (decision b₀)

theorem inputFamily (E : Base X) : TermAt E (K (fn bool (U 0) entry)) (K (bool ⟶ U 0)) :=
  chooseType (bit E) (input (bit E).var)

theorem chooseShape (E : Base X) : Same E (Payload (K signature)) (K choices.ty) 0 := by
  let h := bit E
  let k := h.var
  let s := use (bit _) (basic _).sig (decideSig _) k
  let d := decision k
  let b := beta (bit _) (basic _).sig (decision (bit _).var) k
  let f := shapeCong s d b
  exact ((decoding E).argEq h (decideSig E) (sole E 0)).thenEq
    (sumRight h (chooseType h (shape s)) (lamEq h (univ _ 0) f))

theorem doneEq (E : Base X) : Same E (Payload (K done)) (K (unit 0)) 0 :=
  (decoding E).endEq (sole E 0) (sole E 0) (sole E 0)

theorem atZero (E : Base X) : Same E (K (entry yes)) (K (unit 0)) 0 :=
  (shapeCong (decision (trueBit E)) (terminal E) (yesSig E)).thenEq (doneEq E)

theorem functions (E : Base X) : Form E (K (unit 0 ⟶ ℕᵢ)) 0 := funSpace (one E 0) (nat E)

theorem branchTail (t : TermAt E f (K (unit 0 ⟶ ℕᵢ))) :
    Sig E (fun x => tail (f x)) ∧
    EqAt E (fun x => tail (f x))
      (K done) (K plain.sig) := by
  let u := (decoding E).values (one E 0) (pointMap E) t
  exact ⟨use (unitArrow E) (basic E).sig (keep (unitArrow E) (basic E).sig (terminal E)) u,
    unchanged (unitArrow E) (basic E).sig (terminal E) u⟩

theorem atBranch (E : Base X) : Same E (Payload (K branch)) (K Counting.step.ty) 0 := by
  let a := functions E
  let s := branchTail a.var
  let b := (shapeCong s.1 (terminal _) s.2).thenEq (doneEq _)
  let d := keep (unitArrow E) (basic E).sig (terminal E)
  exact ((decoding E).recEq (one E 0) (pointMap E) d (sole E 0)).thenEq
    (sumRight a (chooseType a (shape s.1)) (lamEq a (univ _ 0) b))

theorem atNext (E : Base X) : Same E (K (entry no)) (K Counting.step.ty) 0 :=
  (shapeCong (decision (falseBit E)) (branchSig E) (noSig E)).thenEq (atBranch E)

end Annotated.Script.Arithmetic

/-! Constructors and projections for the labelled natural numbers. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book]  {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

section
variable [WithData]

def outer : SumTy := plain.normalPair ℕᵢ Counting.v bool (fn bool plain.sig either) (star 0)
def inner : SumTy := plain.recPair ℕᵢ Counting.v (unit 0) (fn (unit 0) (unit 0) fun _ => star 0)
  (fn (unit 0 ⟶ unit 0) plain.sig fun _ => done) (star 0)

theorem outerCast (E : Base X) : Recast E (K bool) (K outer.B) (K choices.B) 0 0 := by
  let s := bit E
  let g := use (bit _) (basic _).sig (decideSig _) s.var
  let d := decision s.var
  let b := beta (bit _) (basic _).sig (decision (bit _).var) s.var
  exact ⟨s,chooseType s (shape g),inputFamily E,
    lamEq s (univ _ 0) (shapeCong g d b)⟩

theorem innerCast (E : Base X) :
    Recast E (K (unit 0 ⟶ ℕᵢ)) (K inner.B) (K Counting.step.B) 0 0 := by
  let a := functions E
  let s := branchTail a.var
  let b := (shapeCong s.1 (terminal _) s.2).thenEq (doneEq _)
  exact ⟨a,chooseType a (shape s.1),constant a (one E 0),lamEq a (univ _ 0) b⟩

def tag (b f : Obj X) : Obj X := fun x => choices.pair (b x) (f x)
def marked (a : Obj X) : Obj X := fun x => choices.fst (a x)
def payloadOf (a : Obj X) : Obj X := fun x => choices.snd (a x)
def root (a : Obj X) : Obj X := fun x => plain.intro signature (star 0) (a x)
def recordStep (n : Obj X) : Obj X := fun x =>
  Counting.step.pair (fn (unit 0) ℕᵢ fun _ => n x) (star 0)
def lookup (a : Obj X) : Obj X := fun x => val (unit 0) ℕᵢ (Counting.step.fst (a x)) (star 0)
def succ (m : Obj X) : Obj X := fun x => Counting.next (m x)

abbrev Tagged (E : Base X) (a : Obj X) := TermAt E a (K choices.ty)
abbrev Record (E : Base X) (a : Obj X) := TermAt E a (K Counting.step.ty)

theorem toTag (s : Bit E b) (t : TermAt E f (Input b)) : Tagged E (tag b f) :=
  pack (bit E) (inputFamily E) s
    (t.conv (letType (bit E) (input (bit E).var) s).rev)

theorem markedBit (s : Tagged E a) : Bit E (marked a) :=
  proj₁ (bit E) (inputFamily E) s

theorem contents (s : Tagged E a) : TermAt E (payloadOf a) (Input (marked a)) :=
  (proj₂ (bit E) (inputFamily E) s).conv
    (letType (bit E) (input (bit E).var) (markedBit s))

theorem restore (s : Tagged E a) :
    EqAt E (tag (marked a) (payloadOf a)) a (K choices.ty) :=
  etaPair (bit E) (inputFamily E) s

end

section
variable [WithConstructors]

theorem roll (s : Tagged E a) : Num E (root a) :=
  (basic E).intro (sig E) (sole _ 0) (s.conv (chooseShape E).rev)

theorem startTag (E : Base X) : TermAt E (K (star 0)) (K (entry yes)) :=
  (sole E 0).conv (atZero E).rev

theorem start (E : Base X) : Num E (K Counting.zero) :=
  roll (toTag (trueBit E) (startTag E))

theorem record (s : Num E n) : Record E (recordStep n) :=
  pairOf (functions E) (one E 0) (keep (one E 0) (nat E) s) (sole _ 0)

theorem nextTag (s : Num E n) : TermAt E (recordStep n) (K (entry no)) :=
  (record s).conv (atNext E).rev

theorem increment (s : Num E n) : Num E (succ n) :=
  roll (toTag (falseBit E) (nextTag s))

theorem getChild (s : Record E a) : Num E (lookup a) :=
  use (one E 0) (nat E) (project (functions E) (one E 0) s) (sole _ 0)

end

end Annotated.Script.Arithmetic
