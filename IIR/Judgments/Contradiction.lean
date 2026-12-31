module

public import IIR.Judgments.Closed

@[expose] public section

set_option autoImplicit false

/-! Equality of the two Boolean constructors eliminates into every level.
The only use of transport here has a Boolean index. -/
namespace Annotated.Mahlo.VTree
open Write Script
variable [Book] {X : Type} {E : Base X} {i j : Nat} {A B x : Obj X}
def side (b : Bool) : Obj X := hold (if b then Write.yes else Write.no)

theorem sideAt (E : Base X) (b : Bool) : TermAt E (side b) (hold Write.bool) := by
  cases b
  · exact falseBit _
  · exact trueBit _

theorem chooseSide (h : Form E A i) (p : Form E B i) (b : Bool) :
    Same E (see i (hold Write.bool) (either i A B) (side b)) (if b then A else B) i := by
  let d := bit E
  let q := constant d (univ E i)
  let y' := h.conv (constBeta d (trueBit _) (univ _ i)).rev
  let n' := p.conv (constBeta d (falseBit _) (univ _ i)).rev
  let t' := d.var
  let z := (byBit (q.pull d.drop) (y'.pull d.drop) (n'.pull d.drop) t').conv
    (constBeta (bit _) t' (univ _ i))
  let e' := beta d (univ _ i) z (sideAt E b)
  apply e'.thenEq
  exact (bitBeta q y' n' b).conv (constBeta d (sideAt E b) (univ E i))

def forget (l i : Nat) (A b : Obj X) : Obj X :=
  fun q => (times l i (A q) (unit i)).fst (b q)

def contradiction : Obj X := hold (ident 0 Write.bool Write.yes Write.no)
theorem contraTy (E : Base X) : Form E contradiction 0 :=
  idForm (bit E) (trueBit E) (falseBit E)
def toBase (i : Nat) (x : Obj X) :=
  match i with
  | 0 => x
  | j+1 => forget 0 (j+1) contradiction x

theorem toBaseAt (x₀ : TermAt E x (void i)) : TermAt E (toBase i x) contradiction := by
  cases i with
  | zero => exact x₀
  | succ j => exact project (contraTy E) (one E (j+1)) x₀

def trivialize (i j : Nat) (A : Obj X) := funOf (void i) A (fun q =>
  transport 0 j Write.bool (either j (hold (unit j)) A q.1)
    Write.yes Write.no (toBase i Prod.snd q) (star j))

theorem trivializeAt (i : Nat) (k : Form E A j) :
    TermAt E (trivialize i j A) (line (void i) A) := by
  let n := voidType E i
  let B := k.wk n.drop
  let u₀ := one n.bind j
  let e := toBaseAt n.var
  let q := Annotated.Mahlo.branchType u₀ B
  let b := (Script.sole n.bind j).conv (chooseSide u₀ B true).rev
  exact funLam n k
    ((Script.move (bit n.bind) q (trueBit _) (falseBit _) e b).conv (chooseSide u₀ B false))

theorem impossible (k : Form E A j) (x₀ : TermAt E x (void i)) : Able E A :=
  ⟨_,use (voidType E i) k (trivializeAt i k) x₀⟩

end Annotated.Mahlo.VTree

/-! The everywhere-zero program detects a closed proof of the identity
of the two Boolean constructors, in the annotated calculus itself. -/

namespace Annotated.Boolean
open Write Script Script.Arithmetic Mahlo.VTree
variable [Book]

def collision : GeneralIIR.Term := run (ident 0 Write.bool Write.yes Write.no)

def Refutable : Prop := ∃ t, GeneralIIR.Section.Check table (.has [] t collision)

theorem explode {a : Term} {i : Nat} (h : Refutable) (p : Form single (Script.Arithmetic.K a) i) :
    Instantiated a := by
  obtain ⟨_,w⟩ := (sectionIff (a := ident 0 Write.bool Write.yes Write.no) (contraTy single)).mp h
  exact (sectionIff p).mpr (impossible (i := 0) p w)

variable [WithElim]

theorem loop (h : groundInduction .null) : Refutable := by
  let d : Over single contradiction 0 := contraTy (nat single).bind
  have a : Have single (progressive .null contradiction) := by
    apply byStep .null d
    intro X E m n r x e
    exact examine (reindex d r) x e x (given (Script.reflexive (nat E) (start E)))
  exact (sectionIff (a := ident 0 Write.bool Write.yes Write.no) (contraTy single)).mpr
    (Have.atArg (h d a) (nat single) d (start single))

theorem all (h : Refutable) (q : SetLogic.PR 2) : Instantiated (Counting.allPoints q) :=
  explode h (total q single)

theorem criterion : Refutable ↔ Instantiated (Counting.allPoints .null) :=
  ⟨fun h => all h .null, fun p => loop ((groundIff _).mpr ((testIff _).mp p))⟩

end Annotated.Boolean

/-! The object-language Boolean identity, the zero program and inconsistency
of the external union. The common program determines both directions. -/

namespace Annotated.Boolean
open SetLogic IIR.RecursiveMahlo
attribute [local instance] Model.book Model.trees

def FalseIdentity : Prop :=
  ∃ t, Nonempty (GeneralIIR.Surface GeneralIIR.Builder.standard (.has [] t collision))

theorem inBook : FalseIdentity ↔ Refutable := GeneralIIR.Builder.closed collision

theorem atZero : FalseIdentity ↔ Model.Derives (AccAll .null) :=
  inBook.trans criterion

theorem kill : Provable KP (neg (PR.WF .null)) := by
  apply completeKP (PR.pure_wf .null).dual
  intro D M e k
  rw [TrueIn,sat_neg]
  intro h
  obtain ⟨w,nat⟩ := Origin.has_natural k e
  let f : PR.Frame M w := ⟨k,e,nat⟩
  let a := f.arithmetic
  have g : Seven.Graph.empty M.mem a.zero.val := f.correct.first
  exact g a.zero.val (((PR.wf_arithmetic k e .null).mp h w f) a.zero.val
    (fun z h => (g z h).elim) (fun i p => p i (a.null _)) a.zero)

end Annotated.Boolean

/-! Erasure of a *function* allows use of an unlabelled argument.
Only the Boolean contradiction and the accessibility queries are needed. -/

namespace IIR.Deriv

/-- A closed answer type in a context extended by an irrelevant argument.
Use only the native explicit substitution and the equality of its projection. -/
theorem applyConstant {A B C f t : Expr} {i j : Nat}
    (a : Deriv (.ty [] A i)) (b : Deriv (.ty [] B j))
    (k : Deriv (.tm [A] B.wk C (.U j)))
    (p : Deriv (.has [] f (.pi A C))) (u : Deriv (.has [] t A)) :
    Deriv (.has [] (.app f t) B) := by
  have r := u.conv a.substId.sym
  have s := snoc a (identity empty) r
  have w := first a (identity empty) r
  have d := (b.substComp (.wk a) s).conv (univSub j w.source)
  exact (p.app u).conv ((k.sym.tySub s).trans (d.trans ((b.tySub w).trans b.substId)))

end IIR.Deriv

namespace IIR.Mahlo.Direct

/-- A contradiction in the unlabelled calculus at the Boolean type. -/
def Crashes : Prop := ∃ t, IIR.Deriv (.has [] t
  (Write.run (Write.ident 0 Write.bool Write.yes Write.no)))

end IIR.Mahlo.Direct

namespace Annotated.Boolean
open Write Script Script.Arithmetic Mahlo.VTree
open IIR.Mahlo.Direct (Crashes)
attribute [local instance] Model.book Model.trees

theorem eraseClash (h : Refutable) : Crashes := by
  obtain ⟨t,⟨e⟩⟩ := h
  exact ⟨t.erase,e.erase GeneralIIR.Builder.faithful⟩

theorem eliminateBare (h : Crashes) (q : SetLogic.PR 2) : IIR.Proves q := by
  obtain ⟨t,u⟩ := h
  let a := contraTy single
  let b := total q single
  obtain ⟨a₀⟩ := a.has (x := ()) ⟨.empty⟩
  obtain ⟨b₀⟩ := b.has (x := ()) ⟨.empty⟩
  obtain ⟨k⟩ := b.sub (x := ()) (y := ()) (Γ := [collision]) (Δ := []) (σ := .p) ⟨.weaken a₀⟩
  obtain ⟨p⟩ := (trivializeAt 0 b).has (x := ()) ⟨.empty⟩
  let e := GeneralIIR.Builder.faithful
  unfold IIR.Proves
  rw [← eraseAccAll q]
  exact ⟨_,IIR.Deriv.applyConstant (i := 0) (j := 0) (A := collision.erase)
    (C := (Counting.allPoints q [collision]).erase)
    (f := (trivialize 0 0 (Script.Arithmetic.K (Counting.allPoints q)) () []).erase)
    (a₀.erase e) (b₀.erase e) (k.erase e) (p.erase e) u⟩

end Annotated.Boolean
