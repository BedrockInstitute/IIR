import IIR.Universes.Part01

set_option autoImplicit false

section
/-! 选小规则的输入是两个对象层开项。两者接收同一族，后者再接收第一项所给类型的一点。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

abbrev app₂ (f A B : Obj X) := act (act f A) B
abbrev app₃ (g A B c : Obj X) := act (app₂ g A B) c

end IIR.Mahlo

end

section
/-! 同一层 i 的全族请求。先取码，接着在该码的真实解码上取子码族，后缀由这次全部解码决定。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

abbrev PairSig (X : Type) := Family (X × Term)

variable {Q : PairSig X}

end IIR.Mahlo

end

section
/-! 两个反射构造子都作为一等函数使用。第二个构造子的末输入采用反射后第一支的解码。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

abbrev next (t : Obj X) : Family X := t ∘ Prod.fst
abbrev again (t : Obj X) : PairSig X := next (next t)

end IIR.Mahlo

end

section
/-! Π、Σ 和单一 W 的输入同为一个依赖族。W 是普通单签名的族，输出只取零层单位。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def sumOf (i : Nat) (A B : Obj X) : Obj X := fun q => (sum i i A B q).ty
def stub (i : Nat) : Params := ⟨⟨.plain,i,0⟩,unit 0,unit 0⟩
def tips (i : Nat) : Term := (stub i).stop (star 0) (star 0)
def fork (i : Nat) (A : Term) : Term :=
  (stub i).recField A (lam fun _ => star 0) (lam fun _ => tips i)
def roots (i : Nat) (A B : Obj X) : Obj X :=
  fun q => (stub i).arg (A q) (lam fun x => fork i (B q ⬝ x))
def treeOf (i : Nat) (A B : Obj X) : Obj X := fun q => (stub i).family (roots i A B q)
abbrev PlainSig (E : Base X) (i : Nat) (S : Obj X) := TermAt E S (hold (stub i).sig)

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

theorem sumWell : Form E (sumOf i A B) i :=
  (sumForm h b₀).level (Nat.max_self _)
theorem rootType : PlainSig E i (roots i A B) := by
  let d := mapType (h.wk h.drop) (b₀.pull h.drop) h.var
  exact (plain E i).arg h (funLam h (plain E i).sig (forkType d))
theorem treeWell : Form E (treeOf i A B) i :=
  (plain E i).carrier (rootType h b₀)
end

end IIR.Mahlo

end

section
/-! 同层不交并按零层布尔分派，仍用原来的和形成。路径类型对两个真实端点都开放。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def either (i : Nat) (A B : Obj X) : Obj X :=
  fun q => lam fun k => choose (i+1) (lam fun _ => U i) (A q) (B q) k
def coproduct (i : Nat) (A B : Obj X) : Obj X :=
  fun q => (sum 0 i (hold Write.bool) (either i A B) q).ty
def path (i : Nat) (A x y : Obj X) : Obj X :=
  fun q => ident i (A q) (x q) (y q)

theorem branchType (h : Form E A i) (k : Form E B i) :
    TermAt E (either i A B) (line (hold Write.bool) (hold (U i))) := by
  let u := bit E
  let q := bit u.bind
  let v := univ u.bind i
  let t := byBit (constant q v)
    ((h.wk u.drop).conv (constBeta q (trueBit _) v).rev)
    ((k.wk u.drop).conv (constBeta q (falseBit _) v).rev) u.var
  exact funLam u (univ E i) (t.conv (constBeta q u.var v))

theorem coprodWell (h : Form E A i) (k : Form E B i) :
    Form E (coproduct i A B) i :=
  (sumForm (bit E) (branchType h k)).level (Nat.zero_max i)

end IIR.Mahlo

end

section
/-! 布尔、空类型、自然数和单位。第 0 层直接用原 Counting.ℕᵢ，更高层的自然数用带单位的等价抬升。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def raiseTerm (i : Nat) (A : Term) : Term :=
  match i with
  | 0 => A
  | j+1 => (Write.lift 0 (j+1) A).ty
def raise (i : Nat) (A : Obj X) : Obj X :=
  fun q => raiseTerm i (A q)

theorem rise (i : Nat) (h : Form E A 0) : Form E (raise i A) i := by
  cases i with
  | zero => exact h
  | succ j => exact (timesForm h (one E (j+1))).level (Nat.zero_max _)

def void (i : Nat) : Obj X := raise i (hold (ident 0 Write.bool yes no))

theorem voidType (E : Base X) (i : Nat) : Form E (void i) i :=
  rise i (idForm (bit E) (trueBit E) (falseBit E))

end IIR.Mahlo

end

section
/-! 本宇宙内整族小谓词的并。每个条目带资格和该点的实际成员，不假定资格对所有谓词成立。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G P Q : Obj X}

def meet (i : Nat) (A B : Obj X) : Obj X := fun q => (times i i (A q) (B q)).ty

end IIR.Mahlo

end

section
/-! 单条实收和读回。资格与成员证共享一个地址。地址见证在元层选取，最后在原 Π 上同时抽取。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G P Q : Obj X}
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

end IIR.Mahlo

end

section
/-! 逐点蕴涵是原对象的 Π 型。可按显式弱化构造，此后反复用于真实参数。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q C : Obj X}

theorem Able.all {d : Family X} (h : Form E u i) (v : Form h.bind d j)
    (w : Able h.bind d) : Able E (prod u d) := by
  obtain ⟨_,e⟩ := w
  exact ⟨_,lambda h v e⟩

theorem Able.atPoint {d : Family X} (h : Form E u i) (v : Form h.bind d j)
    (w : Able E (prod u d)) (c : TermAt E x u) : Able E (fill d x) := by
  obtain ⟨_,e⟩ := w
  exact ⟨_,applyTerm h v e c⟩

end IIR.Mahlo

end
