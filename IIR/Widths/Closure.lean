module

public import IIR.Widths.IndexTypes

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

section
variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable [Deep i]
variable {W D S R A B x y u v a b f g z t k : Obj X}

section
def flag (i : Nat) : Obj X := hold (Write.lift 0 i Write.bool).ty
def key (i : Nat) (b : Bool) : Obj X :=
  hold ((Write.lift 0 i Write.bool).pair (if b then yes else no) (star i))
def select (i : Nat) (S R : Obj X) : Obj X := fun q => fn (flag i q) (wire i).sig fun k =>
  choose (i+1) (fn bool (U (i+1)) fun _ => (wire i).sig) (S q) (R q) ((Write.lift 0 i Write.bool).fst k)
def join (i : Nat) (S R : Obj X) : Obj X := add i (flag i) (select i S R)

omit [WithData] in
theorem flagType (E : Base X) (i : Nat) [Layered.Fits i] : Form E (flag i) i :=
  (timesForm (bit E) (one E i)).level (Nat.zero_max i)
omit [WithData] in
theorem keyType (E : Base X) (i : Nat) [Layered.Fits i] (b : Bool) : TermAt E (key i b) (flag i) := by
  cases b
  · exact pairOf (bit E) (one E i) (falseBit E) (Script.sole E i)
  · exact pairOf (bit E) (one E i) (trueBit E) (Script.sole E i)

section
variable (s : Sig E i S) (r : Sig E i R)
include s r

def choice (i : Nat) (S R k : Obj X) : Obj X :=
  fun q => choose (i+1) (fn bool (U (i+1)) fun _ => (wire i).sig) (S q) (R q)
    ((Write.lift 0 i Write.bool).fst (k q))

theorem pick (t : TermAt E k (flag i)) : Sig E i (choice i S R k) := by
  let h := typed E i
  let o := project (bit E) (one E i) t
  exact (byBit (constant (bit E) h) (s.conv (constBeta (bit E) (trueBit E) h).rev)
    (r.conv (constBeta (bit E) (falseBit E) h).rev) o).conv (constBeta (bit E) o h)

theorem selectType : TermAt E (select i S R) (line (flag i) (sig i)) := by
  let h := flagType E i
  exact funLam h (typed E i) (pick (s.pull h.drop) (r.pull h.drop) h.var)

theorem combine : Sig E i (join i S R) :=
  argument (flagType E i) (selectType s r)

theorem chosen (b₀ : Bool) :
    EqAt E (call (flag i) (sig i) (select i S R) (key i b₀)) (if b₀ then S else R) (sig i) := by
  let h := flagType E i
  let p := bit E
  let d := typed E i
  let l := beta h (d.wk h.drop) (pick (s.pull h.drop) (r.pull h.drop) h.var) (keyType E i b₀)
  apply l.thenEq
  have e : TermAt E (hold (if b₀ then yes else no)) (hold Write.bool) := by
    cases b₀
    · exact falseBit E
    · exact trueBit E
  let split := constant p d
  let y₁ := s.conv (constBeta p (trueBit E) d).rev
  let y₂ := r.conv (constBeta p (falseBit E) d).rev
  let y := bitFn split y₁ y₂
  let proj := firstBeta p (constant p (one E i)) e
    ((Script.sole E i).conv (constBeta p e (one E i)).rev)
  let v := (applyEq p (mapType (bit _) (split.pull p.drop) p.var) y.same e proj.rev).rev
  let w := v.conv (constBeta p e d)
  apply w.thenEq
  exact (bitBeta split y₁ y₂ b₀).conv (constBeta p e d)

end

end

section
abbrev PairSig (X : Type) := Family (X × Term)
abbrev FamilyBase (E : Base X) (i : Nat) [Layered.Fits i] :=
  (famTy (show Form (univ E i).bind Prod.snd i from (univ E i).var)).bind

abbrev next (t : Obj X) : Family X := t ∘ Prod.fst
abbrev again (t : Obj X) : PairSig X := next (next t)
abbrev see (i : Nat) (W D a : Obj X) := call W (hold (U i)) D a
abbrev fields (i : Nat) (W D a : Obj X) := line (see i W D a) W
abbrev answered (i : Nat) (W D a b : Obj X) := answers i W D (see i W D a) b

def only (i : Nat) (Q : Family X) : Family X :=
  fun q => Q (q.1,fibre (unit i) i q.2 (star i))

def askOne (i : Nat) (Q : Family X) : Obj X :=
  ask i (hold (unit i)) (funOf (family i (hold (unit i))) (sig i) (only i Q))

variable {Q : Family X}

omit [WithData] in
theorem restore (h : Form E A i) (q : Sig (univ E i).bind i Q) :
    Sig E i (fill Q A) := q.pull (h.insert (univ E i))

omit [WithData] in
theorem atOne (q : Sig (univ E i).bind i Q) :
    Sig (famTy (one E i)).bind i (only i Q) := by
  let z := famTy (one E i)
  let y := mapType (one z.bind i) z.var (Script.sole _ i)
  exact q.pull (along z.drop (univ E i) y)

theorem request (q : Sig (univ E i).bind i Q) :
    Sig E i (askOne i Q) :=
  askLam (one E i) (atOne q)

def takeFamily (i : Nat) (q : PairSig X) : Family X :=
  ask i Prod.snd (funOf (family i Prod.snd) (sig i) q)
def all (i : Nat) (q : PairSig X) := askOne i (takeFamily i q)

theorem whole {Q : PairSig X} (s : Sig (FamilyBase E i) i Q) : Sig E i (all i Q) :=
  request (askLam (show Form (univ E i).bind Prod.snd i from (univ E i).var) s)

def answerTail (i : Nat) (f g : Obj X) :=
  funOf f (sig i) (endSig i (call (next f) (hold (U i)) (next g) Prod.snd))

def answerSig (i : Nat) (f g : Obj X) :=
  join i (endSig i f) (add i f (answerTail i f g))

theorem answerType (h : Form E f i) (w : TermAt E g (family i f)) :
    Sig E i (answerSig i f g) :=
  combine (stop h) (addLam h (stop (mapType (h.wk h.drop) (w.pull h.drop) h.var)))

def move (i : Nat) (f g : Obj X) : PairSig X := fun q =>
  answerSig i (app₂ i (f ∘ Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) Prod.snd)
    (appFamily i (again f) (g ∘ Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) Prod.snd) q

theorem moving (o : Operator E i f g) : Sig (FamilyBase E i) i (move i f g) := by
  let e := univ E i
  let A₀ : Form e.bind Prod.snd i := e.var
  let k := famTy A₀
  let p := o.pull (e.drop.comp k.drop)
  let h := A₀.wk k.drop
  exact answerType (domType p.dom h k.var) (p.applyFamily h k.var)

def first (i : Nat) (W D f a b : Obj X) :=
  app₂ i f (see i W D a) (answered i W D a b)

def firstFamily (i : Nat) (W D f g a b : Obj X) :=
  appFamily i f g (see i W D a) (answered i W D a b)

def second (i : Nat) (W D f g a b t : Obj X) :=
  app₃ i f g (see i W D a) (answered i W D a b) t

end

end

section
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable [Layered.Fits i]
variable {W D S R A B x y u v a b f g z t k : Obj X}

def relabel (d : Family X) (m : Y → X) : Family Y := fun q => d (m q.1,q.2)

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace ObjectTrees

def link (i : Nat) (A : Obj X) (d : Family X) (a b : Obj X) : Obj X :=
  fun x => (sum i i A (funOf A (hold (U i)) d) x).pair (a x) (b x)
def fst (i : Nat) (A : Obj X) (d : Family X) (a : Obj X) : Obj X :=
  fun x => (sum i i A (funOf A (hold (U i)) d) x).fst (a x)
def snd (i : Nat) (A : Obj X) (d : Family X) (a : Obj X) : Obj X :=
  fun x => (sum i i A (funOf A (hold (U i)) d) x).snd (a x)

structure Pairing (E : Base X) (i : Nat) (T A : Obj X) (d : Family X) : Prop where
  total : Form E T i
  first : Form E A i
  tail : Form first.bind d i
  convert : Same E T (sumOf i A (funOf A (hold (U i)) d)) i

namespace Pairing
variable (s : Pairing E i T A d)
include s
omit [Layered.Fits i] in
theorem pull {m : Y → X} (r : Arrow L E m) :
    Pairing L i (T ∘ m) (A ∘ m) (relabel d m) := by
  let h := s.first.wk r
  exact ⟨s.total.wk r,h,s.tail.wk (along (r.comp h.drop) s.first h.var),s.convert.pull r⟩

theorem join (n : TermAt E a A) (v₀ : TermAt E b (fill d a)) :
    TermAt E (link i A d a b) T :=
  (pack s.first (chooseType s.first s.tail) n (v₀.conv (letType s.first s.tail n).rev)).conv
    s.convert.rev
theorem left (w : TermAt E t T) : TermAt E (fst i A d t) A :=
  proj₁ s.first (chooseType s.first s.tail) (w.conv s.convert)
theorem right (w : TermAt E t T) : TermAt E (snd i A d t) (fill d (fst i A d t)) :=
  (proj₂ s.first (chooseType s.first s.tail) (w.conv s.convert)).conv
    (letType s.first s.tail (s.left w))
theorem restore (w : TermAt E t T) :
    EqAt E (link i A d (fst i A d t) (snd i A d t)) t T :=
  (etaPair s.first (chooseType s.first s.tail) (w.conv s.convert)).conv s.convert.rev
theorem beta₁ (n : TermAt E a A) (v₀ : TermAt E b (fill d a)) :
    EqAt E (fst i A d (link i A d a b)) a A :=
  firstBeta s.first (chooseType s.first s.tail) n (v₀.conv (letType s.first s.tail n).rev)
theorem beta₂ (n : TermAt E a A) (v₀ : TermAt E b (fill d a)) :
    EqAt E (snd i A d (link i A d a b)) b (fill d a) :=
  let c := letType s.first s.tail n
  (secondBeta s.first (chooseType s.first s.tail) n (v₀.conv c.rev)).conv c
theorem vary {b₀ : Obj X} (n : TermAt E a A)
    (v₀ : TermAt E b (fill d a)) (v₁ : TermAt E b₀ (fill d a))
    (e₀ : EqAt E b b₀ (fill d a)) :
    EqAt E (link i A d a b) (link i A d a b₀) T := by
  let h := s.tail.wk (n.insert s.first)
  let w := (s.pull h.drop).join (n.pull h.drop) h.var
  exact sameBody h (s.total.wk h.drop) w v₀ v₁ e₀
end Pairing
end ObjectTrees

end

section
variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def package (i : Nat) (A B : Obj X) :=
  join i (endSig i (productOf i A B)) (join i (endSig i (sumOf i A B)) (endSig i (treeOf i A B)))
def batch (i : Nat) : PairSig X := package i (next Prod.snd) Prod.snd
def triplet (i : Nat) : Obj X := all i (batch i)

theorem packed (E : Base X) (i : Nat) [Deep i] : Sig (FamilyBase E i) i (batch i) := by
  let h : Form (univ E i).bind Prod.snd i := (univ E i).var
  let d := famTy h
  let t := h.wk d.drop
  exact combine (stop (productWell t d.var))
    (combine (stop (sumWell t d.var)) (stop (treeWell t d.var)))

theorem tripletType (E : Base X) (i : Nat) [Deep i] : Sig E i (triplet i) := whole (packed E i)

def Each (P : Obj X → Prop) (i : Nat) (A B : Obj X) :=
  P (productOf i A B) ∧ P (sumOf i A B) ∧ P (treeOf i A B)

omit [Book] [WithData] in
theorem Each.map {P Q : Obj X → Prop} (m : ∀ {v}, P v → Q v) (h : Each P i A B) :
    Each Q i A B := ⟨m h.1,m h.2.1,m h.2.2⟩

def either (i : Nat) (A B : Obj X) : Obj X :=
  fun q => fn bool (U i) fun k => choose (i+1) (fn bool (U (i+1)) fun _ => U i) (A q) (B q) k
def coproduct (i : Nat) (A B : Obj X) : Obj X :=
  fun q => (sum 0 i (hold Write.bool) (either i A B) q).ty
def path (i : Nat) (A x y : Obj X) : Obj X :=
  fun q => ident i (A q) (x q) (y q)

omit [WithData] in
theorem branchType [Deep i] (h : Form E A i) (k : Form E B i) :
    TermAt E (either i A B) (line (hold Write.bool) (hold (U i))) := by
  let u := bit E
  let q := bit u.bind
  let v := univ u.bind i
  let t := byBit (constant q v)
    ((h.wk u.drop).conv (constBeta q (trueBit _) v).rev)
    ((k.wk u.drop).conv (constBeta q (falseBit _) v).rev) u.var
  exact funLam u (univ E i) (t.conv (constBeta q u.var v))

omit [WithData] in
theorem coprodWell [Deep i] (h : Form E A i) (k : Form E B i) :
    Form E (coproduct i A B) i :=
  (sumForm (bit E) (branchType h k)).level (Nat.zero_max i)

def choiceSig (i : Nat) (A : Obj X) := askOne i (endSig i (coproduct i (next A) Prod.snd))
def unions (i : Nat) : Obj X := askOne i (choiceSig i Prod.snd)

theorem choiceWell [Deep i] (h : Form E A i) : Sig E i (choiceSig i A) := by
  let t := univ E i
  exact request (stop (coprodWell (h.wk t.drop) t.var))
theorem unionsType (E : Base X) (i : Nat) [Deep i] : Sig E i (unions i) :=
  request (choiceWell (show Form (univ E i).bind Prod.snd i from (univ E i).var))

def offset (i : Nat) (A x : Obj X) :=
  add i A (funOf A (sig i) (endSig i (path i (next A) (next x) Prod.snd)))
def paths (i : Nat) (A : Obj X) :=
  add i A (funOf A (sig i) (offset i (next A) Prod.snd))
def identities (i : Nat) : Obj X := askOne i (paths i Prod.snd)

theorem offsetType [Deep i] (h : Form E A i) (t : TermAt E x A) : Sig E i (offset i A x) :=
  addLam h (stop (idForm (h.wk h.drop) (t.pull h.drop) h.var))
theorem pathsType [Deep i] (h : Form E A i) : Sig E i (paths i A) :=
  addLam h (offsetType (h.wk h.drop) h.var)
theorem identitiesType (E : Base X) (i : Nat) [Deep i] : Sig E i (identities i) :=
  request (pathsType (show Form (univ E i).bind Prod.snd i from (univ E i).var))

omit [WithData] in
theorem voidType (E : Base X) (i : Nat) [Layered.Fits i] : Form E (void i) i :=
  rise i (idForm (bit E) (trueBit E) (falseBit E))
omit [WithData] in
theorem bitsType (E : Base X) (i : Nat) [Layered.Fits i] : Form E (bits i) i := rise i (bit E)

def stock (i : Nat) : Obj X :=
  join i (join i (endSig i (void i)) (endSig i (hold (unit i))))
    (join i (endSig i (bits i)) (endSig i (numeral i)))

theorem available (E : Base X) (i : Nat) [Deep i] : Sig E i (stock i) :=
  combine (combine (stop (voidType E i)) (stop (one E i)))
    (combine (stop (bitsType E i)) (stop (numeralType E i)))

def Initial (P : Obj X → Prop) (i : Nat) :=
  P (void i) ∧ P (hold (unit i)) ∧ P (bits i) ∧ P (numeral i)

omit [Book] [WithData] in
theorem Initial.map {P Q : Obj X → Prop} (m : ∀ {v}, P v → Q v) (h : Initial P i) :
    Initial Q i := ⟨m h.1,m h.2.1,m h.2.2.1,m h.2.2.2⟩

def close (i : Nat) (R f g : Obj X) := join i R (all i (move i f g))
def sub (i : Nat) (R f g : Obj X) := box i (close i R f g)
def decode (i : Nat) (R f g : Obj X) := output i (close i R f g)
theorem sign [Deep i] (r : Sig E i R) (o : Operator E i f g) : Sig E i (close i R f g) :=
  combine r (whole (moving o))

theorem smallAt [Deep i] [Charged i] (r : Sig E i R) (o : Operator E i f g) :
    Form E (sub i R f g) i := small (sign r o)

theorem decodeAt [Deep i] [Charged i] (r : Sig E i R) (o : Operator E i f g) :
    TermAt E (decode i R f g) (family i (sub i R f g)) :=
  (marked (sign r o)).inspect (Script.sole E 0)

end

section
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}
variable {G P Q : Obj X}

section
abbrev cls (i : Nat) (u : Obj X) := family i (family i u)
abbrev policy (i : Nat) (u : Obj X) := line (family i u) (family i u)

structure Zone (E : Base X) (i : Nat) (u G W D : Obj X) : Prop where
  base : Form E u i
  qual : TermAt E G (cls i u)
  names : Form E W i
  read : TermAt E D (family i W)

theorem Zone.pull {m : Y → X} (s : Zone E i u G W D) (r : Arrow L E m) :
    Zone L i (u ∘ m) (G ∘ m) (W ∘ m) (D ∘ m) :=
  ⟨s.base.wk r,s.qual.pull r,s.names.wk r,s.read.pull r⟩

def meet (i : Nat) (A B : Obj X) : Obj X := fun q => (times i i (A q) (B q)).ty
def entry (i : Nat) (u G P t : Obj X) := meet i (see i (family i u) G P) (see i u P t)
def column (i : Nat) (u G W D t : Obj X) :=
  funOf (line u W) (hold (U i)) (entry i (next u) (next G) (answers i (next W) (next D) (next u) Prod.snd) (next t))
def member (i : Nat) (u G W D t : Obj X) :=
  sumOf i (line u W) (column i u G W D t)
def pool (i : Nat) (u G W D : Obj X) :=
  funOf u (hold (U i)) (member i (next u) (next G) (next W) (next D) Prod.snd)

variable [Layered.Fits i]
theorem goodEntry (s : Form E u i) (q : TermAt E G (cls i u))
    (h : TermAt E P (family i u)) (x₀ : TermAt E t u) :
    Form E (entry i u G P t) i :=
  (timesForm (mapType (famTy s) q h) (mapType s h x₀)).level (Nat.max_self _)

namespace Zone
variable (s : Zone E i u G W D)
include s

omit [Layered.Fits i] in
theorem carriers : Form E (line u W) i :=
  (funSpace s.base s.names).level (Nat.max_self _)

theorem value (p : TermAt E b (line u W)) :
    TermAt E (answers i W D u b) (family i u) := by
  let h := s.base
  let w := s.names.wk h.drop
  exact chooseType h (mapType w (s.read.pull h.drop)
    (use (h.wk h.drop) w (p.pull h.drop) h.var))

theorem typedColumn (h : TermAt E t u) :
    TermAt E (column i u G W D t) (family i (line u W)) := by
  let d := s.carriers
  let z := s.pull d.drop
  exact chooseType d (goodEntry z.base z.qual (z.value d.var) (h.pull d.drop))

theorem readColumn (h : TermAt E t u) (l : TermAt E b (line u W)) :
    Same E (see i (line u W) (column i u G W D t) b) (entry i u G (answers i W D u b) t) i := by
  let d := s.carriers
  let z := s.pull d.drop
  exact letType d (goodEntry z.base z.qual (z.value d.var) (h.pull d.drop)) l

theorem typedMember (h : TermAt E t u) :
    Form E (member i u G W D t) i :=
  sumWell s.carriers (s.typedColumn h)

theorem typedPool : TermAt E (pool i u G W D) (family i u) :=
  chooseType s.base ((s.pull s.base.drop).typedMember s.base.var)

theorem readPool (h : TermAt E t u) :
    Same E (see i u (pool i u G W D) t) (member i u G W D t) i :=
  letType s.base ((s.pull s.base.drop).typedMember s.base.var) h

end Zone

end

section
structure Receipt (E : Base X) (i : Nat) (W D u v a b : Obj X) : Prop where
  root : TermAt E a W
  domain : Same E (see i W D a) u i
  parts : TermAt E b (line u W)
  result : EqAt E (answers i W D u b) v (family i u)

def Stored (E : Base X) (i : Nat) (W D u v : Obj X) :=
  ∃ a b, Receipt E i W D u v a b

abbrev Able (E : Base X) (A : Obj X) := ∃ t, TermAt E t A

theorem Able.byEq (p : Able E A) (e : Same E A B i) : Able E B := by
  obtain ⟨_,t⟩ := p
  exact ⟨_,t.conv e⟩

theorem Able.pull {m : Y → X} (p : Able E A) (r : Arrow L E m) : Able L (A ∘ m) := by
  obtain ⟨_,t⟩ := p
  exact ⟨_,t.pull r⟩

theorem Able.arg (p : Able E (line A B)) (h : Form E A i) (k : Form E B j)
    (t : Able E A) : Able E B := by
  obtain ⟨_,f₀⟩ := p
  obtain ⟨_,e⟩ := t
  exact ⟨_,use h k f₀ e⟩

theorem Able.abstract (h : Form E A i) (k : Form E B j) (q : Able h.bind (next B)) :
    Able E (line A B) := by
  obtain ⟨_,t⟩ := q
  exact ⟨_,funLam h k t⟩

theorem Able.split [Layered.Fits i] (h : Form E A i) (q : Form E B i)
    (p : Able E (meet i A B)) : Able E A ∧ Able E B := by
  obtain ⟨_,w⟩ := p
  let l := project h q w
  exact ⟨⟨_,l⟩,⟨_,(proj₂ h (constant h q) w).conv (constBeta h l q)⟩⟩

namespace Zone
variable (s : Zone E i u G W D)
include s

theorem enroll [Layered.Fits i] (h : TermAt E t u) (l : TermAt E b (line u W))
    (e : EqAt E (answers i W D u b) P (family i u))
    (a₀ : Able E (see i (family i u) G P)) (w : Able E (see i u P t)) :
    Able E (see i u (pool i u G W D) t) := by
  let q := s.value l
  let a₁ := a₀.byEq (imageSame (famTy s.base) s.qual q e).rev
  let t₁ := w.byEq (arrowEq s.base (univ E i) e h h.same).rev
  obtain ⟨_,q₀⟩ := a₁
  obtain ⟨_,t₀⟩ := t₁
  let z := pairOf (mapType (famTy s.base) s.qual q) (mapType s.base q h) q₀ t₀
  let b₀ := z.conv (s.readColumn h l).rev
  exact ⟨_,(pack s.carriers (s.typedColumn h) l b₀).conv (s.readPool h).rev⟩

theorem stored [Layered.Fits i] (p : Stored E i W D u P)
    (h : TermAt E t u) (a₀ : Able E (see i (family i u) G P)) (w : Able E (see i u P t)) :
    Able E (see i u (pool i u G W D) t) := by
  obtain ⟨_,_,e⟩ := p
  exact s.enroll h e.parts e.result a₀ w

theorem reveal [Layered.Fits i] (h : TermAt E t u) (w : Able E (see i u (pool i u G W D) t)) :
    ∃ b, TermAt E b (line u W) ∧ Able E (see i (family i u) G (answers i W D u b)) ∧
       Able E (see i u (answers i W D u b) t) := by
  obtain ⟨_,p⟩ := w.byEq (s.readPool h)
  let b₀ := proj₁ s.carriers (s.typedColumn h) p
  let c := (proj₂ s.carriers (s.typedColumn h) p).conv (s.readColumn h b₀)
  let q := s.value b₀
  exact ⟨_,b₀,Able.split (mapType (famTy s.base) s.qual q) (mapType s.base q h) ⟨_,c⟩⟩

end Zone

end

end

end Annotated.Layered.Mahlo
