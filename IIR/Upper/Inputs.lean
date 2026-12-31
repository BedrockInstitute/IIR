module

public import IIR.Upper.Extension

@[expose] public section

set_option autoImplicit false

/-! The introduction argument type in the original syntax and the carrier decode
pointwise to the same partial equivalence relation. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic Numeric
variable {T S H : Predicate (Digits M w)} {n : Nat} {p q : Key (Digits M w)}
variable {f : Frame M w} {B : Motive (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)

variable {c : Params (Digits M w)} {j l : Nat}
variable (ctx : Authorized (machine f) T c p)

variable (al : Allied (machine f) T c p q)

open IIR.Ordinary
variable {sh : Shape} {E F x' y' z' t t' u v : Digits M w}
variable (h : Bridge (machine f) T c p q sh)

open Evaluate Write
variable {l : Nat} {a : Write.Params} {S Z : Write.Term}

include s h
theorem inputForm (m₀ : a.r.shape = sh)
    (l₀ : Parameters (machine f) l x a (a.family S) (a.out S) p)
    (r₀ : Parameters (machine f) l y a (a.family S) (a.out S) q)
    (t : Eval (machine f) l x S = some p.root)
    (t' : Eval (machine f) l y S = some q.root)
    (e : sh ≠ .plain → Eval (machine f) l x Z = some z)
    (e' : sh ≠ .plain → Eval (machine f) l y Z = some z')
    (k : Q (machine f) T c.index z z') :
    Form (machine f) T l x y (a.input S Z) (Node (machine f) T p z) := by
  subst sh
  obtain ⟨_,u,L⟩ := extension (exactMachine f) l₀ t e
  obtain ⟨_,v,R⟩ := extension (exactMachine f) r₀ t' e'
  apply Form.intro
  rw [Write.Params.input,u,v]
  exact inputDescribes s h L R k

end
end Table

end IIR

/-! Translate the index and family parameters of the object syntax to a key with a
shape tag. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

def key (m : Machine A) (r : Levels) (I x : A) : Key A :=
  ⟨(match r.shape with | .plain => m.zero | .indexed _ => m.succ m.zero),I,x⟩

def Clan (m : Machine A) (T : Predicate A) (r : Levels) (I x : A) :=
  Node m T (key m r I x)

theorem mode (o : r.shape = .plain → I = pt m) : Labelled m r.shape (key m r I x) := by
  rcases r with ⟨_ | k,l,n⟩
  · exact ⟨rfl,o rfl⟩
  exact rfl

theorem ready (h : m.Exact) (z : Names m d e p I O)
    (o : p.r.shape = .plain → I = pt m) (t : Present m d e S x) :
    Evaluate.Parameters m d e p (p.family S) (p.out S) (key m p.r I x) := by
  refine ⟨⟨_,z.index,z.output⟩,?_,?_⟩
  · have g := Present.symbol (m := m) (d := d) (e := e) (.fam p.r)
    rcases p with ⟨⟨_ | k,l,n⟩,a,b⟩
    · obtain rfl := o rfl
      exact ⟨_,(g.call h z.output (Realize.markedFam_plain ..)).call h t
        (Realize.markedFam_plain_end h _),rfl⟩
    exact ⟨_,((g.call h z.index (Realize.markedFam_index m k _)).call h z.output
      (Realize.markedFam_output ..)).call h t (Realize.markedFam_signature h ..),
      fun y => Realize.fam_end h ..⟩
  have g := z.tag h (b := .out p.r) (u := Realize.outCore m p.r.shape) rfl
  rcases p with ⟨⟨_ | k,l,n⟩,a,b⟩
  · exact g.call h t (Realize.out_plain ..)
  exact g.call h t (Realize.out_index m k x)
end Carrier

end IIR

/-! Arguments satisfying the premises of the object Π-type yield both lower-level code
and value equalities and higher-level decoding properties. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

abbrev Basis (m : Machine A) (T : Predicate A) (r : Levels) (I I' O x y : A) :=
  Bridge m T (packet m r I O) (key m r I x) (key m r I' y) r.shape

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

include s
theorem index_level (l : r.top < n) (g : Inputs (machine f) T r I I' O O') :
    Univ (machine f) T r.data I I' := by
  have a := Nat.lt_of_le_of_lt (Nat.le_max_left r.data r.sig) l
  cases e : r.shape with
  | plain =>
    obtain ⟨rfl,rfl,_⟩ := g.plain e
    exact encode_unit s a
  | indexed k =>
    exact s.subtype (by simp [Levels.data,e]; omega) a (g.indexed e).1

theorem related (l : r.top < n) (g : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) :
    Allied (machine f) T (packet (machine f) r I O)
      (key (machine f) r I x) (key (machine f) r I' y) := by
  have u := supports (machine f) (payloads (machine f))
  have v := signaturePer s u (Schema.solid s u l g)
  refine ⟨authorized s (v.left b) rfl,?_,rfl,b⟩
  exact (decode s (index_level s l g)).2.2.symm

omit s in
theorem data_le (r : Levels) : r.i ≤ r.data := by
  rcases r with ⟨_ | k,i,j⟩
  · exact Nat.le_refl _
  exact Nat.le_max_left .. 

theorem basis (l : r.top < n) (g : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) :
    Basis (machine f) T r I I' O x y :=
  buildBridge s (mode fun h => (g.plain h).1) (mode fun h => (g.plain h).2.1) rfl
    (data_le r) (Nat.lt_of_le_of_lt (Nat.le_max_left ..) l)
    (index_level s l g) (related s l g b)

theorem low (l : r.top < n) (g : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) (k : Q (machine f) T I z z') :
    Univ (machine f) T r.data
      ((key (machine f) r I x).type (machine f) z)
      ((key (machine f) r I' y).type (machine f) z') :=
  formCarrier s (related s l g b) rfl (data_le r)
    (Nat.lt_of_le_of_lt (Nat.le_max_left ..) l) (index_level s l g) k

end Carrier

end IIR

/-! The original fam declaration returns a family code at the stated data level. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

abbrev Fams (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  Maps m (Codes m T r I O) (Indexed m T r I fun _ => Univ m T r.data)

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

include s

theorem fam_form (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (p.sig ⟶ p.bindIx fun _ => U p.r.data)
      (Fams (machine f) T p.r I O) := by
  apply Form.prod (exactMachine f) s.checks (sig_form s (supports ..) l g)
  intro x y _
  apply bind_index s (g.next x y)
  intro i u v t z z' _ _ _ _ _
  exact Form.level s.checks (Nat.lt_of_le_of_lt (Nat.le_max_left ..) l)

theorem fam_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.fam r)) (.const (.fam r))
      (Symbol.fam r).type := by
  apply constant s (exactMachine f) (b := .fam r)
    (R := Parameters (machine f) T r (Fams (machine f) T r))
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := fun p => p.sig ⟶ p.bindIx fun _ => U p.r.data)
    intro I I' O O' z
    have k := fam_form s (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k ⊢
    exact k
  rcases r with ⟨_ | k,i,j⟩
  · intro O O' u
    rw [Realize.code,Realize.markedFam_plain,Realize.markedFam_plain,lifted]
    intro x y h
    rw [Realize.markedFam_plain_end (exactMachine f),
      Realize.markedFam_plain_end (exactMachine f),lifted]
    have t : Inputs (machine f) T ⟨.plain,i,j⟩ (pt (machine f)) (pt (machine f)) O O' :=
      ⟨rfl,rfl,u⟩
    exact low s l t h (index_zero s t rfl)
  intro I I' t
  rw [Realize.code,Realize.markedFam_index,Realize.markedFam_index,lifted]
  intro O O' u
  rw [Realize.markedFam_output,Realize.markedFam_output,lifted]
  intro x y h
  rw [Realize.markedFam_signature (exactMachine f),
    Realize.markedFam_signature (exactMachine f),lifted]
  intro z z' w
  rw [Realize.fam_end (exactMachine f),Realize.fam_end (exactMachine f),lifted]
  exact low s l (r := ⟨.indexed k,i,j⟩) (I := I) (I' := I') (O := O) (O' := O') ⟨t,u⟩ h w

end Carrier

end IIR

/-! In a fixed pair of syntactic environments, family members and introduction
arguments use the same relation. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

structure Root (m : Machine A) (T : Predicate A) (d : Nat) (e e' : A)
    (p : Write.Params) (I I' O O' : A) (S : Term) (x y : A) : Prop where
  data : Data m T d e e' p I I' O O'
  left : Present m d e S x
  right : Present m d e' S y
  valid : Codes m T p.r I O x y

variable {u u' : A}

section
variable (a₀ : Root m T d e e' p I I' O O' S x y)

include a₀ in
theorem Root.later {i : Nat}
    (g : Later m d e i u) (g' : Later m d e' i u') :
    Root m T i u u' p I I' O O' S x y :=
  ⟨a₀.data.later g g',a₀.left.later g,a₀.right.later g',a₀.valid⟩

include a₀ in
theorem Root.next (u u' : A) :
    Root m T (d+1) (m.pair e u) (m.pair e' u') p I I' O O' S x y :=
  a₀.later (.more .here _) (.more .here _)

theorem root (h : m.Exact) (g : Data m T d e e' p I I' O O')
    (v : Codes m T p.r I O x y) :
    Root m T (d+1) (m.pair e x) (m.pair e' y) p I I' O O' (bound d) x y :=
  ⟨g.next x y,Present.last h,Present.last h,v⟩

end
open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

variable (l₀ : p.r.top < n) (a₀ : Root (machine f) T d e e' p I I' O O' S x y)
variable (k : Q (machine f) T I z z')
variable (t : Present (machine f) d e Z z) (t' : Present (machine f) d e' Z z')

include s l₀ a₀ k t t'

theorem Root.input :
    Form (machine f) T d e e' (p.input S Z) (Clan (machine f) T p.r I x z) :=
  inputForm s (basis s l₀ a₀.data.args a₀.valid) rfl
    (ready (exactMachine f) a₀.data.left (fun g => (a₀.data.args.plain g).1) a₀.left)
    (ready (exactMachine f) a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right)
    a₀.left.now a₀.right.now (fun _ => t.now) (fun _ => t'.now) k

theorem Root.family :
    Form (machine f) T d e e' (p.atIndex (p.family S) Z) (Clan (machine f) T p.r I x z) := by
  have b := basis s l₀ a₀.data.args a₀.valid
  have l := ready (exactMachine f) a₀.data.left (fun g => (a₀.data.args.plain g).1) a₀.left
  have r := ready (exactMachine f) a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right
  obtain ⟨u,h,j⟩ := l.atFam
  obtain ⟨v,h',j'⟩ := r.atFam
  apply Form.intro
  cases sh : p.r.shape with
  | plain =>
    obtain ⟨rfl,rfl⟩ := index_unique s a₀.data.args sh k
    simp only [Evaluate.AtFam,sh] at j j'
    simp only [Write.Params.atIndex,sh,h.now,h'.now,j,j']
    exact b.domain _ _ k
  | indexed _ =>
    simp only [Evaluate.AtFam,sh] at j j'
    simp only [Write.Params.atIndex,sh]
    rw [eval_call (exactMachine f) h.now t.now,eval_call (exactMachine f) h'.now t'.now,j,j']
    exact b.domain _ _ k
end Carrier

end IIR

/-! The original object types of introduction and decoding. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

def Introduce (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  All m (Codes m T r I O) fun x _ => Indexed m T r I fun z =>
    Maps m (Clan m T r I x z) (Clan m T r I x z)

def Decode (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  All m (Codes m T r I O) fun x _ => Indexed m T r I fun z =>
    Maps m (Clan m T r I x z) (Out m T r O z)

def introduceType (p : Write.Params) :=
  pi p.sig fun S => p.bindIx fun z => p.input S z ⟶ p.atIndex (p.family S) z

def decodeType (p : Write.Params) :=
  pi p.sig fun S => p.bindIx fun z => p.atIndex (p.family S) z ⟶ p.output z

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

include s
theorem intro_form (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (introduceType p) (Introduce (machine f) T p.r I O) := by
  unfold Introduce introduceType
  apply Form.prod (exactMachine f) s.checks (sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.input s l k a a')
  intro w w' _
  exact (j.next w w').family s l k (a.next _) (a'.next _)

theorem out_form (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (decodeType p) (Decode (machine f) T p.r I O) := by
  unfold Decode decodeType
  apply Form.prod (exactMachine f) s.checks (sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.family s l k a a')
  intro w w' _
  exact output_form s (j.data.next w w') k (a.next _) (a'.next _)

end Carrier

end IIR
