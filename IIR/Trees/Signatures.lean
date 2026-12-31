module

public import IIR.Trees.Operators

@[expose] public section

set_option autoImplicit false

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

abbrev PairSig (X : Type) := Family (X × Term)
abbrev FamilyBase (E : Base X) (i : Nat) :=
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

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def package (i : Nat) (A B : Obj X) :=
  join i (endSig i (productOf i A B)) (join i (endSig i (sumOf i A B)) (endSig i (treeOf i A B)))
def batch (i : Nat) : PairSig X := package i (next Prod.snd) Prod.snd
def triplet (i : Nat) : Obj X := all i (batch i)

theorem packed (E : Base X) (i : Nat) : Sig (FamilyBase E i) i (batch i) := by
  let h : Form (univ E i).bind Prod.snd i := (univ E i).var
  let d := famTy h
  let t := h.wk d.drop
  exact combine (stop (productWell t d.var))
    (combine (stop (sumWell t d.var)) (stop (treeWell t d.var)))

theorem tripletType (E : Base X) (i : Nat) : Sig E i (triplet i) := whole (packed E i)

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
theorem branchType (h : Form E A i) (k : Form E B i) :
    TermAt E (either i A B) (line (hold Write.bool) (hold (U i))) := by
  let u := bit E
  let q := bit u.bind
  let v := univ u.bind i
  let t := byBit (constant q v)
    ((h.wk u.drop).conv (constBeta q (trueBit _) v).rev)
    ((k.wk u.drop).conv (constBeta q (falseBit _) v).rev) u.var
  exact funLam u (univ E i) (t.conv (constBeta q u.var v))

omit [WithData] in
theorem coprodWell (h : Form E A i) (k : Form E B i) :
    Form E (coproduct i A B) i :=
  (sumForm (bit E) (branchType h k)).level (Nat.zero_max i)

def choiceSig (i : Nat) (A : Obj X) := askOne i (endSig i (coproduct i (next A) Prod.snd))
def unions (i : Nat) : Obj X := askOne i (choiceSig i Prod.snd)

theorem choiceWell (h : Form E A i) : Sig E i (choiceSig i A) := by
  let t := univ E i
  exact request (stop (coprodWell (h.wk t.drop) t.var))
theorem unionsType (E : Base X) (i : Nat) : Sig E i (unions i) :=
  request (choiceWell (show Form (univ E i).bind Prod.snd i from (univ E i).var))

def offset (i : Nat) (A x : Obj X) :=
  add i A (funOf A (sig i) (endSig i (path i (next A) (next x) Prod.snd)))
def paths (i : Nat) (A : Obj X) :=
  add i A (funOf A (sig i) (offset i (next A) Prod.snd))
def identities (i : Nat) : Obj X := askOne i (paths i Prod.snd)

theorem offsetType (h : Form E A i) (t : TermAt E x A) : Sig E i (offset i A x) :=
  addLam h (stop (idForm (h.wk h.drop) (t.pull h.drop) h.var))
theorem pathsType (h : Form E A i) : Sig E i (paths i A) :=
  addLam h (offsetType (h.wk h.drop) h.var)
theorem identitiesType (E : Base X) (i : Nat) : Sig E i (identities i) :=
  request (pathsType (show Form (univ E i).bind Prod.snd i from (univ E i).var))

omit [WithData] in
theorem voidType (E : Base X) (i : Nat) : Form E (void i) i :=
  rise i (idForm (bit E) (trueBit E) (falseBit E))
omit [WithData] in
theorem bitsType (E : Base X) (i : Nat) : Form E (bits i) i := rise i (bit E)

def stock (i : Nat) : Obj X :=
  join i (join i (endSig i (void i)) (endSig i (hold (unit i))))
    (join i (endSig i (bits i)) (endSig i (numeral i)))

theorem available (E : Base X) (i : Nat) : Sig E i (stock i) :=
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
theorem sign (r : Sig E i R) (o : Operator E i f g) : Sig E i (close i R f g) :=
  combine r (whole (moving o))

theorem smallAt (r : Sig E i R) (o : Operator E i f g) :
    Form E (sub i R f g) i := small (sign r o)

theorem decodeAt (r : Sig E i R) (o : Operator E i f g) :
    TermAt E (decode i R f g) (family i (sub i R f g)) :=
  (marked (sign r o)).inspect (Script.sole E 0)

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G P Q : Obj X}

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

theorem goodEntry (s : Form E u i) (q : TermAt E G (cls i u))
    (h : TermAt E P (family i u)) (x₀ : TermAt E t u) :
    Form E (entry i u G P t) i :=
  (timesForm (mapType (famTy s) q h) (mapType s h x₀)).level (Nat.max_self _)

namespace Zone
variable (s : Zone E i u G W D)
include s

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

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G P Q : Obj X}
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

theorem Able.split (h : Form E A i) (q : Form E B i)
    (p : Able E (meet i A B)) : Able E A ∧ Able E B := by
  obtain ⟨_,w⟩ := p
  let l := project h q w
  exact ⟨⟨_,l⟩,⟨_,(proj₂ h (constant h q) w).conv (constBeta h l q)⟩⟩

namespace Zone
variable (s : Zone E i u G W D)
include s

theorem enroll (h : TermAt E t u) (l : TermAt E b (line u W))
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

theorem stored (p : Stored E i W D u P)
    (h : TermAt E t u) (a₀ : Able E (see i (family i u) G P)) (w : Able E (see i u P t)) :
    Able E (see i u (pool i u G W D) t) := by
  obtain ⟨_,_,e⟩ := p
  exact s.enroll h e.parts e.result a₀ w

theorem reveal (h : TermAt E t u) (w : Able E (see i u (pool i u G W D) t)) :
    ∃ b, TermAt E b (line u W) ∧ Able E (see i (family i u) G (answers i W D u b)) ∧
       Able E (see i u (answers i W D u b) t) := by
  obtain ⟨_,p⟩ := w.byEq (s.readPool h)
  let b₀ := proj₁ s.carriers (s.typedColumn h) p
  let c := (proj₂ s.carriers (s.typedColumn h) p).conv (s.readColumn h b₀)
  let q := s.value b₀
  exact ⟨_,b₀,Able.split (mapType (famTy s.base) s.qual q) (mapType s.base q h) ⟨_,c⟩⟩

end Zone

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {m : Y → X} {r s : Obj X}

theorem Receipt.pull (e : Receipt E i W D u v a b) (j : Arrow L E m) :
    Receipt L i (W ∘ m) (D ∘ m) (u ∘ m) (v ∘ m) (a ∘ m) (b ∘ m) :=
  ⟨e.root.pull j,e.domain.pull j,e.parts.pull j,e.result.pull j⟩

theorem Receipt.fit (e : Receipt E i W D u v a b) (t : Form E W i) (h : Form E u i) :
    TermAt E b (fields i W D a) :=
  e.parts.conv (funEq h e.domain.rev t.same)

theorem Receipt.on (e : Receipt E i W D u v a b) (h : Form E u i)
    (p : TermAt E t u) :
    Same E (see i u (answers i W D u b) t) (see i u v t) i :=
  arrowEq h (univ E i) e.result p p.same

theorem Receipt.update (e : Receipt E i W D u v a b)
    (z : EqAt E v r (family i u)) :
    Receipt E i W D u r a b :=
  ⟨e.root,e.domain,e.parts,e.result.thenEq z⟩

variable {G H P Q C : Obj X}

def entails (i : Nat) (u P Q : Obj X) :=
  prod u (line (see i (next u) (next P) Prod.snd) (see i (next u) (next Q) Prod.snd))

theorem Able.all {d : Family X} (h : Form E u i) (v : Form h.bind d j)
    (w : Able h.bind d) : Able E (prod u d) := by
  obtain ⟨_,e⟩ := w
  exact ⟨_,lambda h v e⟩

theorem Able.atPoint {d : Family X} (h : Form E u i) (v : Form h.bind d j)
    (w : Able E (prod u d)) (c : TermAt E x u) : Able E (fill d x) := by
  obtain ⟨_,e⟩ := w
  exact ⟨_,applyTerm h v e c⟩

theorem entailType (h : Form E u i) (p : TermAt E P (family i u))
    (q : TermAt E Q (family i u)) :
    Form E (entails i u P Q) i := by
  let a₀ := mapType (h.wk h.drop) (p.pull h.drop) h.var
  let b₀ := mapType (h.wk h.drop) (q.pull h.drop) h.var
  exact (makePi h (funSpace a₀ b₀)).level (by simp)

theorem entailUse (h : Form E u i) (p : TermAt E P (family i u))
    (q : TermAt E Q (family i u)) (m : Able E (entails i u P Q))
    (c : TermAt E t u) (k : Able E (see i u P t)) : Able E (see i u Q t) := by
  let a₀ := mapType (h.wk h.drop) (p.pull h.drop) h.var
  let b₀ := mapType (h.wk h.drop) (q.pull h.drop) h.var
  let f₀ := Able.atPoint h (funSpace a₀ b₀) m c
  exact f₀.arg (mapType h p c) (mapType h q c) k

theorem entail (h : Form E u i) (p : TermAt E P (family i u))
    (q : TermAt E Q (family i u))
    (proofAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
      Arrow L E m → TermAt L x (u ∘ m) → Able L (see i (u ∘ m) (P ∘ m) x) → Able L (see i (u ∘ m) (Q ∘ m) x)) :
    Able E (entails i u P Q) := by
  let a₀ := mapType (h.wk h.drop) (p.pull h.drop) h.var
  let b₀ := mapType (h.wk h.drop) (q.pull h.drop) h.var
  exact Able.all h (funSpace a₀ b₀) (Able.abstract a₀ b₀
    (proofAt (h.drop.comp a₀.drop) (h.var.pull a₀.drop) ⟨_,a₀.var⟩))

theorem Zone.enrollAll (s : Zone E i u G W D) (p : TermAt E P (family i u))
    (q : Stored E i W D u P) (g₀ : Able E (see i (family i u) G P)) : Able E (entails i u P (pool i u G W D)) := by
  obtain ⟨_,_,e⟩ := q
  exact entail s.base p s.typedPool
    (fun r t₀ l => (s.pull r).stored ⟨_,_,e.pull r⟩ t₀ (g₀.pull r) l)

theorem Able.paired (p : Form E P i) (q : Form E Q i)
    (r : Able E P) (s : Able E Q) : Able E (meet i P Q) := by
  obtain ⟨_,x₀⟩ := r
  obtain ⟨_,y₀⟩ := s
  exact ⟨_,pairOf p q x₀ y₀⟩

theorem Zone.extend (s : Zone E i u G W D) (h : TermAt E b (line u W))
    (p : Able E (see i (family i u) G (answers i W D u b))) :
    Able E (entails i u (answers i W D u b) (pool i u G W D)) := by
  refine entail s.base (s.value h) s.typedPool ?_
  intro Y L m x r c v₀
  exact (s.pull r).enroll c (h.pull r) ((s.value h).pull r).same (p.pull r) v₀

end Annotated.Mahlo
