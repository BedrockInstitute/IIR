module

public import IIR.Induction.Transport

@[expose] public section

set_option autoImplicit false

/-! A dependent operation on families. -/
namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

abbrev hold (t : Term) : Obj X := fun _ => t
abbrev line (a b : Obj X) : Obj X := fun z => a z ⟶ b z
def family (i : Nat) (A : Obj X) := line A (hold (U i))

theorem famTy (h : Form E A i) : Form E (family i A) (i+1) :=
  (funSpace h (univ E i)).level (Nat.max_eq_right (Nat.le_succ _))

def opDomain (i : Nat) (f A B : Term) :=
  fibre (A ⟶ U i) i (app (U i) (fun T => (T ⟶ U i) ⟶ U i) f A) B

def firstType (i : Nat) : Obj X :=
  hold (pi (U i) fun A => (A ⟶ U i) ⟶ U i)
def secondType (i : Nat) (f : Obj X) : Obj X :=
  fun q => pi (U i) fun A => pi (A ⟶ U i) fun B => opDomain i (f q) A B ⟶ U i

structure Operator (E : Base X) (i : Nat) (f g : Obj X) : Prop where
  dom : TermAt E f (firstType i)
  fibers : TermAt E g (secondType i f)

abbrev app₂ (i : Nat) (f A B : Obj X) : Obj X := fun q => opDomain i (f q) (A q) (B q)

def opPart (i : Nat) (f A : Term) :=
  pi (A ⟶ U i) fun B => opDomain i f A B ⟶ U i

abbrev appFamily (i : Nat) (f g A B : Obj X) : Obj X := fun q =>
  app (A q ⟶ U i) (fun H => opDomain i (f q) (A q) H ⟶ U i)
    (app (U i) (opPart i (f q)) (g q) (A q)) (B q)

abbrev app₃ (i : Nat) (f g A B c : Obj X) :=
  call (app₂ i f A B) (hold (U i)) (appFamily i f g A B) c

theorem firstWell (E : Base X) (i : Nat) : Form E (firstType i) (i+1) := by
  let d := univ E i
  let w := famTy (show Form d.bind Prod.snd i from d.var)
  exact (makePi d (funSpace w (univ _ i))).level (by simp)

theorem domType (p : TermAt E f (firstType i)) (h : Form E A i)
    (w : TermAt E B (family i A)) : Form E (app₂ i f A B) i := by
  let d := univ E i
  let r := famTy (show Form d.bind Prod.snd i from d.var)
  exact mapType (famTy h) (applyTerm d (funSpace r (univ _ i)) p h) w

theorem partType (p : TermAt E f (firstType i)) (h : Form E A i) :
    Form E (fun q => pi (A q ⟶ U i) fun B => opDomain i (f q) (A q) B ⟶ U i) (i+1) := by
  let w := famTy h
  let k := famTy (domType (p.pull w.drop) (h.wk w.drop) w.var)
  exact (makePi w k).level (by simp)

theorem secondWell (p : TermAt E f (firstType i)) :
    Form E (secondType i f) (i+1) := by
  let d := univ E i
  exact (makePi d (partType (p.pull d.drop) d.var)).level (by simp)

theorem Operator.pull {m : Y → X} (p : Operator E i f g) (e : Arrow L E m) :
    Operator L i (f ∘ m) (g ∘ m) :=
  ⟨p.dom.pull e,p.fibers.pull e⟩

theorem Operator.applyFamily (p : Operator E i f g) (h : Form E A i)
    (w : TermAt E B (family i A)) :
    TermAt E (appFamily i f g A B) (family i (app₂ i f A B)) := by
  let d := univ E i
  let e := famTy h
  let r := applyTerm d (partType (p.dom.pull d.drop) d.var) p.fibers h
  exact applyTerm e (famTy (domType (p.dom.pull e.drop) (h.wk e.drop) e.var)) r w

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

open IIR (Levels)
def level (i : Nat) : Levels := ⟨.plain,i,i+1⟩
def wire (i : Nat) : Params := ⟨level i,unit 0,U i⟩
def sig (i : Nat) : Obj X := hold (wire i).sig
def box (i : Nat) (S : Obj X) : Obj X := fun z => (wire i).family (S z)
def output (i : Nat) (S : Obj X) : Obj X := fun z => (wire i).out (S z)
def endSig (i : Nat) (s : Obj X) : Obj X :=
  fun z => (wire i).stop (star 0) (s z)

abbrev Sig (E : Base X) (i : Nat) (S : Obj X) := TermAt E S (sig i)
abbrev Marked (E : Base X) (i : Nat) (W D : Obj X) :=
  Decoder E (level i) (hold (unit 0)) (hold (U i)) W D

omit [WithData] in
theorem core (E : Base X) (i : Nat) :
    Scheme E (level i) (hold (unit 0)) (hold (U i)) :=
  Scheme.basic i (univ E i)

theorem typed (E : Base X) (i : Nat) : Form E (sig i) (i+1) :=
  (core E i).sig.level (Nat.max_self _)

theorem small (s : Sig E i S) : Form E (box i S) i :=
  (core E i).carrier s
theorem marked (s : Sig E i S) : Marked E i (box i S) (output i S) :=
  (core E i).decoder s

theorem stop (h : Form E u i) : Sig E i (endSig i u) :=
  (core E i).stop (Script.sole E 0) h

def add (i : Nat) (A S : Obj X) : Obj X :=
  fun q => (wire i).arg (A q) (S q)
def ask (i : Nat) (A S : Obj X) : Obj X :=
  fun q => (wire i).recField (A q) (fn (A q) (unit 0) fun _ => star 0) (S q)

def answers (i : Nat) (W D A x : Obj X) : Obj X :=
  fun q => fn (A q) (U i) (fun v => val (W q) (U i) (D q) (val (A q) (W q) (x q) v))

omit [WithData] in
theorem trivialMap (h : Form E A i) : TermAt E (fun q => fn (A q) (unit 0) fun _ => star 0)
    (line A (hold (unit 0))) :=
  funLam h (one E 0) (Script.sole _ 0)

theorem argument (h : Form E A i) (s : TermAt E S (line A (sig i))) :
    Sig E i (add i A S) :=
  (core E i).arg h s

theorem recursive (h : Form E A i) (s : TermAt E S (line (family i A) (sig i))) :
    Sig E i (ask i A S) :=
  (core E i).recField h (trivialMap h) s

variable {Q : Family X}

theorem addLam (h : Form E A i) (q : Sig h.bind i Q) :
    Sig E i (add i A (funOf A (sig i) Q)) :=
  argument h (funLam h (typed E i) q)

theorem askLam (h : Form E A i) (q : Sig (famTy h).bind i Q) :
    Sig E i (ask i A (funOf (family i A) (sig i) Q)) :=
  recursive h (funLam (famTy h) (typed E i) q)

variable (p : Marked E i W D)
include p

omit [WithData] in
theorem readAll (h : Form E A i) (t₀ : TermAt E t (line A W)) :
    TermAt E (answers i W D A t) (family i A) :=
  p.values h (trivialMap h) t₀

omit [WithData] in
theorem pointOf (t₀ : TermAt E t W) : Form E (call W (hold (U i)) D t) i :=
  mapType (p.fiber (Script.sole E 0)) (p.inspect (Script.sole E 0)) t₀

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def productOf (i : Nat) (A B : Obj X) : Obj X := fun q => pi (A q) fun v => fibre (A q) i (B q) v
def sumOf (i : Nat) (A B : Obj X) : Obj X := fun q => (sum i i A B q).ty
def stub (i : Nat) : Params := ⟨⟨.plain,i,0⟩,unit 0,unit 0⟩
def tips (i : Nat) : Term := (stub i).stop (star 0) (star 0)
def fork (i : Nat) (A : Term) : Term :=
  (stub i).recField A (fn A (unit 0) fun _ => star 0)
    (fn (A ⟶ unit 0) (stub i).sig fun _ => tips i)
def roots (i : Nat) (A B : Obj X) : Obj X :=
  fun q => (stub i).arg (A q) (fn (A q) (stub i).sig fun x => fork i (fibre (A q) i (B q) x))
def treeOf (i : Nat) (A B : Obj X) : Obj X := fun q => (stub i).family (roots i A B q)
abbrev PlainSig (E : Base X) (i : Nat) (S : Obj X) := TermAt E S (hold (stub i).sig)

omit [WithData] in
theorem plain (E : Base X) (i : Nat) :
    Scheme E (stub i).r (hold (unit 0)) (hold (unit 0)) :=
  Scheme.basic i (one E 0)
theorem tipType (E : Base X) (i : Nat) : PlainSig E i (hold (tips i)) :=
  (plain E i).stop (Script.sole E 0) (Script.sole E 0)
theorem forkType (h : Form E A i) : PlainSig E i (fun q => fork i (A q)) := by
  let v := plain E i
  let m := trivialMap h
  exact v.recField h m (funLam (v.results h m) v.sig (tipType _ i))

section
variable (h : Form E A i) (b₀ : TermAt E B (family i A))
include h b₀

omit [WithData] in
theorem productWell : Form E (productOf i A B) i :=
  (makePi h (mapType (h.wk h.drop) (b₀.pull h.drop) h.var)).level (Nat.max_self _)
omit [WithData] in
theorem sumWell : Form E (sumOf i A B) i :=
  (sumForm h b₀).level (Nat.max_self _)
theorem rootType : PlainSig E i (roots i A B) := by
  let d := mapType (h.wk h.drop) (b₀.pull h.drop) h.var
  exact (plain E i).arg h (funLam h (plain E i).sig (forkType d))
theorem treeWell : Form E (treeOf i A B) i :=
  (plain E i).carrier (rootType h b₀)
end

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

theorem actualNumber (E : Base X) : Form E (hold Counting.ℕᵢ) 0 := by
  let p := plain E 0
  let b := bit E
  let h := p.sig
  let d := tipType E 0
  let c := forkType (one E 0)
  let d' := d.conv (constBeta b (trueBit E) h).rev
  let c' := c.conv (constBeta b (falseBit E) h).rev
  let t := byBit (constant (bit b.bind) (h.wk b.drop)) (d'.pull b.drop) (c'.pull b.drop) b.var
  let s := t.conv (constBeta (bit _) b.var (h.wk b.drop))
  exact p.carrier (p.arg b (funLam b h s))

def raiseTerm (i : Nat) (A : Term) : Term :=
  match i with
  | 0 => A
  | j+1 => (Write.lift 0 (j+1) A).ty
def raise (i : Nat) (A : Obj X) : Obj X :=
  fun q => raiseTerm i (A q)

omit [WithData] in
theorem rise (i : Nat) (h : Form E A 0) : Form E (raise i A) i := by
  cases i with
  | zero => exact h
  | succ j => exact (timesForm h (one E (j+1))).level (Nat.zero_max _)

def numeral (i : Nat) : Obj X := raise i (hold Counting.ℕᵢ)
def void (i : Nat) : Obj X := raise i (hold (ident 0 Write.bool yes no))
def bits (i : Nat) : Obj X := raise i (hold Write.bool)

theorem numeralType (E : Base X) (i : Nat) : Form E (numeral i) i := rise i (actualNumber E)

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {F : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

inductive Body : Type → Type 1 where
  | ret {X : Type} (T t : Obj X) : Body X
  | param {X : Type} (a : Obj X) (c : Body (X × Term)) : Body X

namespace Body

def type : {X : Type} → Body X → Obj X
  | _, .ret T _ => T
  | _, .param a b => prod a b.type

def term : {X : Type} → Body X → Obj X
  | _, .ret _ t => t
  | _, .param a b => abs a b.type b.term

def Ready : {X : Type} → Body X → Base X → Prop
  | _, .ret T t, E => ∃ i, Form E T i ∧ TermAt E t T
  | _, .param a b, E => ∃ i, ∃ h : Form E a i, b.Ready h.bind

theorem give (h : Form E a i) (t : TermAt E f a) : (ret a f).Ready E := ⟨_,h,t⟩
theorem atParam {b : Body (X × Term)} (h : Form E a i) (t : b.Ready h.bind) :
    (param a b).Ready E := ⟨_,h,t⟩
theorem Ready.out {p : Body X} (s : p.Ready E) :
    ∃ i, Form E p.type i ∧ TermAt E p.term p.type := by
  induction p with
  | ret => exact s
  | param a p ih =>
    obtain ⟨_,h,b⟩ := s
    obtain ⟨_,d,w⟩ := ih b
    exact ⟨_,makePi h d,lambda h d w⟩

theorem Ready.has {p : Body X} (s : p.Ready E) : TermAt E p.term p.type := by
  obtain ⟨_,_,q⟩ := s.out
  exact q
end Body

namespace Body

def reindex : {X Y : Type} → Body Y → (X → Y) → Body X
  | _,_, .ret T t, m => .ret (T ∘ m) (t ∘ m)
  | _,_, .param a b, m => .param (a ∘ m) (b.reindex fun p => (m p.1,p.2))

omit [Book] in
theorem type_reindex (p : Body Y) (m : X → Y) : (p.reindex m).type = p.type ∘ m := by
  induction p generalizing X with
  | ret => rfl
  | param a b ih => rw [reindex,type,ih]; rfl

omit [Book] in
theorem term_reindex (p : Body Y) (m : X → Y) : (p.reindex m).term = p.term ∘ m := by
  induction p generalizing X with
  | ret => rfl
  | param a b ih => rw [reindex,term,ih,type_reindex]; rfl

theorem Ready.pull {s : X → Y} {p : Body Y} (h : p.Ready F) (a : Arrow E F s) :
    (p.reindex s).Ready E := by
  induction p generalizing X with
  | ret =>
    obtain ⟨i,q,b⟩ := h
    exact give (q.wk a) (b.pull a)
  | param b c ih =>
    obtain ⟨i,q,b⟩ := h
    exact atParam (q.wk a) (ih b (a.pair q))

def place (b : Body (X × Term)) (t : Obj X) := b.reindex fun x => (x,t x)
end Body

structure Reduces (E : Base X) (f : Obj X) (b : Body X) : Prop where
  ready : b.Ready E
  equal : EqAt E f b.term b.type

theorem Body.Ready.identity {q : Body X} (h : q.Ready E) :
    Reduces E q.term q := ⟨h,h.has.same⟩

variable {B : Body (X × Term)}
theorem Reduces.arg (h : Reduces E f (.param a B)) (t : TermAt E v a) :
    Reduces E (act a B.type f v) (B.place v) := by
  obtain ⟨_,u,d⟩ := h.ready
  obtain ⟨_,w,s⟩ := d.out
  refine ⟨d.pull (t.insert u),?_⟩
  rw [Body.place,Body.term_reindex,Body.type_reindex]
  exact (applyEq u w h.equal t t.same).thenEq (beta u w s t)

end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

theorem along {m : Y → X} {w : Obj Y} (r : Arrow L E m)
    (h : Form E A i) (t₀ : TermAt L w (A ∘ m)) :
    Arrow L h.bind (fun y => (m y,w y)) := insertOver r h t₀

namespace ObjectTrees

variable {m n : Y → X} {p q : Obj Y}

structure Change (L : Base Y) (E : Base X) (m n : Y → X) : Prop where
  fst : Arrow L E m
  snd : Arrow L E n
  same : ∀ ⦃Γ r⦄, L.pt Γ r → E.link Γ (m r) Γ (n r) .id

theorem reflChange (r : Arrow L E m) : Change L E m m :=
  ⟨r,r,Link.unit r⟩

namespace Change
variable (h : Change L E m n)
include h

theorem atType (v₀ : Form E A i) :
    Same L (A ∘ m) (A ∘ n) i := by
  exact Link.types (r := h.fst) (k := h.snd) h.same v₀

theorem onValue (a₀ : Form E A i) (v₀ : TermAt E t A) :
    EqAt L (t ∘ m) (t ∘ n) (A ∘ m) := by
  exact Link.terms (r := h.fst) (k := h.snd) h.same a₀ v₀

theorem more (a₀ : Form E A i) (v₀ : TermAt L p (A ∘ m))
    (v₁ : TermAt L q (A ∘ n)) (z₀ : EqAt L p q (A ∘ m)) :
    Change L a₀.bind (fun y => (m y,p y)) (fun y => (n y,q y)) :=
  ⟨along h.fst a₀ v₀,along h.snd a₀ v₁,
   Link.extend (r := h.fst) (k := h.snd) h.same a₀ v₀ v₁ z₀⟩

end Change
end ObjectTrees
end Annotated.Mahlo

namespace Annotated.Mahlo
open Write Script

variable [Book] [WithData] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def flag (i : Nat) : Obj X := hold (Write.lift 0 i Write.bool).ty
def key (i : Nat) (b : Bool) : Obj X :=
  hold ((Write.lift 0 i Write.bool).pair (if b then yes else no) (star i))
def select (i : Nat) (S R : Obj X) : Obj X := fun q => fn (flag i q) (wire i).sig fun k =>
  choose (i+1) (fn bool (U (i+1)) fun _ => (wire i).sig) (S q) (R q) ((Write.lift 0 i Write.bool).fst k)
def join (i : Nat) (S R : Obj X) : Obj X := add i (flag i) (select i S R)

omit [WithData] in
theorem flagType (E : Base X) (i : Nat) : Form E (flag i) i :=
  (timesForm (bit E) (one E i)).level (Nat.zero_max i)
omit [WithData] in
theorem keyType (E : Base X) (i : Nat) (b : Bool) : TermAt E (key i b) (flag i) := by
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

end Annotated.Mahlo
