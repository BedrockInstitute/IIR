module

public import IIR.Verification.Horn

@[expose] public section

set_option autoImplicit false

/-! For each judgement generated on standard inputs obtain both a numerical bound and
a proof height. Either bound can be enlarged freely, so the finitely many premises of
a rule can occur together at a common stage. -/
namespace SetLogic.Test
variable {n : Nat} {P : Program} {t k i : Nat}

def Stage (P : Program) (k : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | i+1, t => t < k ∧ ∃ c ∈ P, ∃ v : Fin c.arity → Nat,
      (∀ l, v l < k) ∧ c.out.eval usual v = t ∧
      ∀ x ∈ c.args, Stage P k i (x.eval usual v)

theorem stage_lt (h : Stage P k i t) : t < k := by
  cases i with
  | zero => exact False.elim h
  | succ j => exact h.1

theorem assignment_bound (v : Fin n → Nat) : ∃ g, ∀ i, v i ≤ g := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨g,h⟩ := ih (fun i => v i.succ)
    refine ⟨max (v 0) g,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (h j) (Nat.le_max_right _ _)

theorem together {α : Type} (L : List α) (R : α → Nat → Nat → Prop)
    (h : ∀ x ∈ L, ∃ d, ∀ k ≥ d, ∀ i ≥ d, R x k i) :
    ∃ d, ∀ k ≥ d, ∀ i ≥ d, ∀ x ∈ L, R x k i := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨d,hx⟩ := h x (by simp)
    obtain ⟨e,hs⟩ := ih (fun y m => h y (List.mem_cons_of_mem x m))
    refine ⟨max d e,?_⟩
    intro k hk i hi y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact hx k (by omega) i (by omega)
    · exact hs k (by omega) i (by omega) y h

theorem stages (h : Produces P t) : ∃ d, ∀ k ≥ d, ∀ i ≥ d, Stage P k i t := by
  induction h with
  | step c m v _ ih =>
    obtain ⟨g,q⟩ := assignment_bound v
    obtain ⟨d,w⟩ := together c.args (fun x k i => Stage P k i (x.eval usual v)) ih
    refine ⟨c.out.eval usual v + g + d + 1,?_⟩
    intro k hk i hi
    cases i with
    | zero => omega
    | succ j =>
      exact ⟨by omega,c,m,v,fun x => Nat.lt_of_le_of_lt (q x) (by omega),
        rfl,w k (by omega) j (by omega)⟩

end SetLogic.Test

/-! Every standard proof can be registered at all sufficiently large bounds using the
same grid. For the converse use the exact row induction for TestHit. -/
namespace SetLogic.Test
variable {P : Program} {b t k V : Nat}

def Covers (P : Program) (V k : Nat) :=
  ∀ i < k, ∀ z < k, ((V.testBit (joinNat i z) = true) ↔ Stage P k i z)

theorem verify_stage (h : Covers P V k) : Verified usual P V k := by
  intro i ik z zk u
  have w : Stage P k i z := (h i ik z zk).mp u
  cases i with
  | zero => exact False.elim w
  | succ j =>
    obtain ⟨_,c,m,v,g,r,e⟩ := w
    refine ⟨c,m,v,g,r,?_⟩
    intro x hx
    have t := e x hx
    have jk := Nat.lt_trans (Nat.lt_succ_self j) (show j+1 < k from ik)
    exact ⟨stage_lt t,j,jk,Nat.lt_succ_self _,(h j jk _ (stage_lt t)).mpr t⟩

theorem certificate (p : Produces P t) :
    ∃ k V, V < 2^(joinNat k k) ∧ Verified usual P V k ∧
      t < k ∧ ∃ i < k, V.testBit (joinNat i t) = true := by
  obtain ⟨i,h⟩ := stages p
  let k := i+1
  have ik : i < k := Nat.lt_succ_self _
  obtain ⟨V,q,e⟩ := square_bits k (Stage P k)
  have d := h k (Nat.le_of_lt ik) i (Nat.le_refl _)
  exact ⟨k,V,q,verify_stage e,stage_lt d,i,ik,(e i ik t (stage_lt d)).mpr d⟩

theorem eventually_hit (p : Produces P t) :
    ∃ b, ∀ b' ≥ b, (hit P).eval usual (PR.args b' t) := by
  obtain ⟨k,V,_,q,h,e⟩ := certificate p
  refine ⟨max k V + 1,?_⟩
  intro b' hb
  exact (eval_hit usual P b' t).mpr
    ⟨k,show k < b' by omega,V,show V < b' by omega,q,h,e⟩

theorem hit_iff : (∃ b, (hit P).eval usual (PR.args b t)) ↔ Produces P t := by
  constructor
  · rintro ⟨_,h⟩
    exact of_hit h
  · intro h
    obtain ⟨b,h⟩ := eventually_hit h
    exact ⟨b,h b (Nat.le_refl _)⟩

theorem hit_mono {N : Type} {a : Ops N} {b b' t : N}
    (inc : ∀ x, a.less x b → a.less x b') (h : (hit P).eval a (PR.args b t)) :
    (hit P).eval a (PR.args b' t) := by
  obtain ⟨k,lk,V,lV,q⟩ := (eval_hit a P b t).mp h
  exact (eval_hit a P b' t).mpr ⟨k,inc k lk,V,inc V lV,q⟩

end SetLogic.Test

/-! Two positive rules build the negative description of a fixed number level by
level. The final entry uses the same original sentence code. -/
namespace SetLogic.Uniform
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open Test PR PR.Arith Horn
variable {N : Type} {h w : D}

def baseForm : F 1 := neg (Empty 0)
def prevForm : F 2 := neg (Next 0 v₁)

def upCode (u : Pat n) := Raw.every (Raw.either (Raw.form prevForm) u)
def completeCode (u : Pat n) := Raw.derive Raw.z
  (Raw.one (Raw.every (Raw.either u (Raw.form Action.L))))

def startRule : Rule := ⟨0, .join .zero (ofPat (Raw.form baseForm)), []⟩
def stepRule : Rule :=
  ⟨2, .join (.succ (.var 0)) (ofPat (upCode (.var 1))), [.join (.var 0) (.var 1)]⟩
def quoted : Test.Program := [startRule, stepRule]

theorem reject_shape (n k : Nat) :
    Raw.form (k := 0) (reject (n := n) k) = Raw.form (reject (n := 0) k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change upCode (Raw.form (reject (n := n+1) k)) = upCode (Raw.form (reject (n := 1) k))
    rw [ih,ih 1]

def numCode (k : Nat) := encode (Raw.form (reject (n := 0) k))

def initial (a : Ops N) := (ofPat (Raw.form baseForm)).eval a Fin.elim0
def grow (a : Ops N) (i r : N) := (ofPat (upCode (.var 1))).eval a (args i r)
def finish (a : Ops N) (r : N) := (ofPat (completeCode (.var 0))).eval a (Algebra.single r)

theorem quote_closed {a : Ops N} {Q : N → Prop} :
    Test.Closed a quoted Q ↔ (Q (a.join a.zero (initial a)) ∧
      ∀ i r, Q (a.join i r) → Q (a.join (a.succ i) (grow a i r))) := by
  constructor
  · intro cl
    constructor
    · exact cl startRule (.head _) Fin.elim0 (by intro p h; cases h)
    · intro i r t
      apply cl stepRule (.tail _ (.head _)) (args i r)
      intro p hp
      change Tm 2 at p
      replace hp : p = .join (.var 0) (.var 1) := List.mem_singleton.mp hp
      subst p
      exact t
  · rintro ⟨s,m⟩ c h v q
    rcases List.mem_cons.mp h with rfl|h
    · change Fin 0 → N at v
      rw [show v = Fin.elim0 from funext fun i => Fin.elim0 i]
      exact s
    obtain rfl := List.mem_singleton.mp h
    change Fin 2 → N at v
    rw [Algebra.args_eq v] at q ⊢
    exact m (v 0) (v 1) (q _ (.head _))

theorem initial_nat : initial usual = numCode 0 := by
  have y := encode_eval (n := 0) Fin.elim0 (Raw.form baseForm)
  rw [Rules.eval_form] at y
  rw [show (fun i : Fin 0 => encode (Fin.elim0 i)) = Fin.elim0 from funext fun i => Fin.elim0 i] at y
  exact y.symm

theorem grow_nat (i k : Nat) : grow usual i (numCode k) = numCode (k+1) := by
  have e (u : Word) : grow usual i (encode u) = encode (upCode u) := by
    let v := args Raw.z u
    have q := encode_eval v (upCode (.var 1))
    have e : Horn.eval v (upCode (.var 1)) = upCode u := by
      simp only [upCode,Raw.every,Raw.either,Raw.tag,Raw.z,Horn.eval,
        Rules.eval_lit,Rules.eval_form]
      rfl
    rw [e] at q
    exact q.symm
  unfold numCode
  rw [e]
  change _ = encode (upCode (Raw.form (reject (n:=1) k)))
  rw [reject_shape 1 k]

theorem finish_nat (k : Nat) :
    finish usual (numCode k) = encode (Raw.target [claim k]) := by
  let v := Algebra.single (Raw.form (k:=0) (reject (n:=0) k))
  have e : Horn.eval v (completeCode (.var 0)) = Raw.target [claim k] := by
    simp only [completeCode,Raw.target,Raw.derive,Raw.fact,Raw.z,Raw.one,Raw.every,Raw.either,
      Raw.tag, Horn.eval, Rules.eval_lit,Rules.eval_form]
    rfl
  have q := encode_eval v (completeCode (.var 0))
  rw [e] at q
  rw [Algebra.single_eq (fun i => encode (v i))] at q
  exact q.symm

theorem quote_success (k : Nat) : Produces quoted (joinNat k (numCode k)) := by
  have c : Test.Closed usual quoted (Produces quoted) := fun _ m _ => Produces.step _ m _
  have z := quote_closed.mp c
  induction k with
  | zero =>
    have b := z.1
    have h : ∀ n, usual.join usual.zero n = joinNat 0 n := fun _ => rfl
    rw [initial_nat,h] at b
    exact b
  | succ k ih =>
    have v := z.2 k _ ih
    rw [grow_nat] at v
    exact v

end SetLogic.Uniform

/-! Eliminate the arity and the specified formula code carried by a premise one at a
time. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

def fst : Word → Word
  | .join a _ => a
  | _ => z

def snd : Word → Word
  | .join _ b => b
  | _ => z

def count : Word → Nat
  | .join _ t => count t + 1
  | _ => 0

@[simp] theorem count_lit (i : Nat) : count (lit i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

@[simp] theorem lit_inj {i j : Nat} : (lit i : Word) = lit j ↔ i = j :=
  ⟨fun h => by simpa using congrArg count h, fun h => by rw [h]⟩

@[simp] theorem s_inj : s a = s b ↔ a = b := by simp [s]
@[simp] theorem s_not_z : s a ≠ z := by simp [s,z]

@[simp] theorem tag_inj {i j : Nat} :
    tag i a b = tag j c d ↔ i = j ∧ a = c ∧ b = d := by simp [tag]

theorem form_inj {A B : F n} (e : form (k := 0) A = form B) : A = B := by
  induction A <;> cases B <;>
    simp only [form, mem, nmem, ad, nad, both, either, every, exists₁, tag_inj,
      lit_inj, Fin.val_inj] at e <;> first | contradiction | grind

theorem seq_inj {Γ Δ : Seq n} (e : seq (k := 0) Γ = seq Δ) : Γ = Δ := by
  induction Γ generalizing Δ with
  | nil => cases Δ <;> first | rfl | contradiction
  | cons A Γ ih =>
    cases Δ with
    | nil => contradiction
    | cons B Δ =>
      obtain ⟨h,k⟩ := Pat.join.inj e
      rw [form_inj h, ih k]

theorem seq_nil {Γ : Seq n} (h : z = seq (k := 0) Γ) : Γ = [] := (seq_inj (Γ := []) (Δ := Γ) h).symm

theorem seq_pair {Γ : Seq n} (h : join a b = seq Γ) :
    ∃ (A : F n) (Δ : Seq n), a = form A ∧ b = seq Δ ∧ Γ = A :: Δ := by
  cases Γ with
  | nil => contradiction
  | cons A Γ =>
    obtain ⟨p,q⟩ := Pat.join.inj h
    exact ⟨A,Γ,p,q,rfl⟩

theorem lit_step (h : s a = lit n) : ∃ i, a = lit i ∧ n = i+1 := by
  cases n with
  | zero => contradiction
  | succ n => exact ⟨n,s_inj.mp h,rfl⟩

def Arity (a : Word) (P : Nat → Prop) : Prop := ∃ i, a = lit i ∧ P i

theorem Arity.atNat {P : Nat → Prop} (h : Arity (lit n) P) : P n := by
  obtain ⟨i,e,q⟩ := h
  exact lit_inj.mp e ▸ q

theorem Arity.prev {P : Nat → Prop} (h : Arity (s a) P) : Arity a (fun n => P (n+1)) := by
  obtain ⟨i,e,q⟩ := h
  obtain ⟨_,u,rfl⟩ := lit_step e
  exact ⟨_,u,q⟩

end SetLogic.Horn.Check

/-! Assign a recovery motive to each fact. For untyped operations, assert a
computation result only when the input decodes at the applicable arity. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

inductive Address : {n m : Nat} → Word → Ren n m → Prop where
  | raise {n : Nat} : Address shift (Fin.succ : Ren n (n+1))
  | twice {n : Nat} : Address Raw.shift₂ (SetLogic.shift₂ : Ren n (n+2))
  | plug {n : Nat} (x : Fin n) : Address (assign (lit x.val)) (cons x id : Ren (n+1) n)
  | next {n m : Nat} {r : Word} {σ : Ren n m} : Address r σ → Address (under r) (up σ)

def Number (n : Word) := ∃ i, n = lit i
def Position (n x : Word) := Arity n fun m => ∃ i : Fin m, x = lit i.val
def Formula (n a : Word) := Arity n fun m => ∃ A : F m, a = form A
def PureForm (n a : Word) := Arity n fun m => ∃ A : F m, a = form A ∧ Pure A
def Bounded (n a : Word) := Arity n fun m => ∃ A : F m, a = form A ∧ Matrix A
def Dual (a b : Word) := ∀ {m} (A : F m), a = form A → b = form (neg A)
def Move (r x y : Word) := ∀ {m n} {σ : Ren m n}, Address r σ →
  ∀ i, x = lit i.val → y = lit (σ i).val
def Rename (r a b : Word) := ∀ {m n} {σ : Ren m n}, Address r σ →
  ∀ (A : F m), a = form A → b = form (ren σ A)
def Closure (n a b : Word) := ∀ {m} (A : F m), n = lit m → a = form A → b = form (close A)
def Lifted (g d : Word) := ∀ {m} (Γ : Seq m), g = seq Γ → d = seq (lift Γ)
def Present (a g : Word) := ∀ {m} (Γ : Seq m), g = seq Γ → ∃ A ∈ Γ, a = form A
def Subset (g d : Word) := ∀ {m} (Γ Δ : Seq m), g = seq Γ → d = seq Δ → Γ ⊆ Δ
def Many (n g : Word) := Arity n fun m => ∃ Γ : Seq m, g = seq Γ
def Axiom (Ax : AxSet) (a : Word) := ∃ C, a = form C ∧ Ax C
def Derives (Ax : AxSet) (n g : Word) := Arity n fun m => ∃ Γ : Seq m, g = seq Γ ∧ Deriv Ax Γ

abbrev Extra := Nat → Word → Prop
def ignore : Extra := fun _ _ => False

def value (Ax : AxSet) (U : Extra) (t : Word) :=
  let a := snd t
  let b := fst a
  let c := snd a
  match count (fst t) with
  | 0 => Number a
  | 1 => Position b c
  | 2 => Formula b c
  | 3 => PureForm b c
  | 4 => Bounded b (fst c)
  | 5 => Dual b c
  | 6 => Move b (fst c) (snd c)
  | 7 => Rename b (fst c) (snd c)
  | 8 => Closure b (fst c) (snd c)
  | 9 => Lifted b c
  | 10 => Present b c
  | 11 => Subset b c
  | 12 => Many b c
  | 13 => Axiom KP a
  | 14 => Axiom Ax a
  | 15 => Derives Ax b c
  | i => U i a

theorem read_deriv {Ax : AxSet} {Γ : Seq n}
    (h : Derives Ax (lit n) (seq Γ)) : Deriv Ax Γ := by
  obtain ⟨Δ,e,d⟩ := Arity.atNat h
  exact seq_inj e ▸ d

end SetLogic.Horn.Check

/-! Reconstruct valid positions in the original Fin type. Verification of bounded
formulas relies only on original formulas generated by the six rules. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

variable (Ax : AxSet) (U : Extra)

theorem checkNum : NumbersSem (value Ax U) where
  zeroNat := ⟨0,rfl⟩
  succNat _ h := by
    obtain ⟨n,rfl⟩ := (show Number _ from h)
    exact ⟨n+1,rfl⟩
  zeroVar _ h := by
    obtain ⟨n,rfl⟩ := (show Number _ from h)
    exact ⟨n+1,rfl,0,rfl⟩
  succVar _ _ h := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from h)
    exact ⟨n+1,rfl,i.succ,rfl⟩

theorem checkForm : FormulaRulesSem (value Ax U) where
  formulaMem _ _ _ x y := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    obtain ⟨j,rfl⟩ := Arity.atNat (n := n) (show Position _ _ from y)
    exact ⟨n,rfl,.mem i j,rfl⟩
  formulaNmem _ _ _ x y := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    obtain ⟨j,rfl⟩ := Arity.atNat (n := n) (show Position _ _ from y)
    exact ⟨n,rfl,.nmem i j,rfl⟩
  formulaAd _ _ x := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    exact ⟨n,rfl,.ad i,rfl⟩
  formulaNad _ _ x := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    exact ⟨n,rfl,.nad i,rfl⟩

  formulaBoth _ _ _ x y := by
    obtain ⟨n,rfl,a,rfl⟩ := (show Formula _ _ from x)
    obtain ⟨b,rfl⟩ := Arity.atNat (n := n) (show Formula _ _ from y)
    exact ⟨n,rfl,.and a b,rfl⟩
  formulaEither _ _ _ x y := by
    obtain ⟨n,rfl,a,rfl⟩ := (show Formula _ _ from x)
    obtain ⟨b,rfl⟩ := Arity.atNat (n := n) (show Formula _ _ from y)
    exact ⟨n,rfl,.or a b,rfl⟩
  formulaEvery _ _ x := by
    obtain ⟨n,rfl,a,rfl⟩ := Arity.prev (show Formula (s _) _ from x)
    exact ⟨n,rfl,.all a,rfl⟩
  formulaExists₁ _ _ x := by
    obtain ⟨n,rfl,a,rfl⟩ := Arity.prev (show Formula (s _) _ from x)
    exact ⟨n,rfl,.ex a,rfl⟩

theorem checkPureForm : PureRulesSem (value Ax U) where
  pureFormMem _ _ _ x y := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    obtain ⟨j,rfl⟩ := Arity.atNat (n := n) (show Position _ _ from y)
    exact ⟨n,rfl,.mem i j,rfl,.pos⟩
  pureFormNmem _ _ _ x y := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    obtain ⟨j,rfl⟩ := Arity.atNat (n := n) (show Position _ _ from y)
    exact ⟨n,rfl,.nmem i j,rfl,.negative⟩
  pureFormBoth _ _ _ x y := by
    obtain ⟨n,rfl,a,rfl,ha⟩ := (show PureForm _ _ from x)
    obtain ⟨b,rfl,hb⟩ := Arity.atNat (n := n) (show PureForm _ _ from y)
    exact ⟨n,rfl,.and a b,rfl,.both ha hb⟩
  pureFormEither _ _ _ x y := by
    obtain ⟨n,rfl,a,rfl,ha⟩ := (show PureForm _ _ from x)
    obtain ⟨b,rfl,hb⟩ := Arity.atNat (n := n) (show PureForm _ _ from y)
    exact ⟨n,rfl,.or a b,rfl,.join ha hb⟩
  pureFormEvery _ _ x := by
    obtain ⟨n,rfl,a,rfl,ha⟩ := Arity.prev (show PureForm (s _) _ from x)
    exact ⟨n,rfl,.all a,rfl,.each ha⟩
  pureFormExists₁ _ _ x := by
    obtain ⟨n,rfl,a,rfl,ha⟩ := Arity.prev (show PureForm (s _) _ from x)
    exact ⟨n,rfl,.ex a,rfl,.some ha⟩

theorem checkBounded : BoundedRulesSem (value Ax U) where
  boundedMem _ _ _ x y := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    obtain ⟨j,rfl⟩ := Arity.atNat (n := n) (show Position _ _ from y)
    exact ⟨n,rfl,.mem i j,rfl,.pos⟩
  boundedNmem _ _ _ x y := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    obtain ⟨j,rfl⟩ := Arity.atNat (n := n) (show Position _ _ from y)
    exact ⟨n,rfl,.nmem i j,rfl,.negated⟩
  boundedBoth _ _ _ _ _ _ _ x y := by
    obtain ⟨n,rfl,a,rfl,ha⟩ := (show Bounded _ _ from x)
    obtain ⟨b,rfl,hb⟩ := Arity.atNat (n := n) (show Bounded _ _ from y)
    exact ⟨n,rfl,.and a b,rfl,.both ha hb⟩
  boundedEither _ _ _ _ _ _ _ x y := by
    obtain ⟨n,rfl,a,rfl,ha⟩ := (show Bounded _ _ from x)
    obtain ⟨b,rfl,hb⟩ := Arity.atNat (n := n) (show Bounded _ _ from y)
    exact ⟨n,rfl,.or a b,rfl,.either ha hb⟩
  boundedBall _ _ _ _ _ x y := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    obtain ⟨a,rfl,ha⟩ := Arity.atNat (n := n+1) (show Bounded _ _ from y)
    exact ⟨n,rfl,SetLogic.ball i a,rfl,.every ha⟩
  boundedBex _ _ _ _ _ x y := by
    obtain ⟨n,rfl,i,rfl⟩ := (show Position _ _ from x)
    obtain ⟨a,rfl,ha⟩ := Arity.atNat (n := n+1) (show Bounded _ _ from y)
    exact ⟨n,rfl,SetLogic.bex i a,rfl,.some ha⟩

end SetLogic.Horn.Check

/-! When a formula of given arity matches the specified binary pattern, recover the
same positions and immediate subformulas. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

theorem seeMem {A : F n} {i j : Word} (e : mem i j = form A) :
    ∃ (u : Fin n) (v : Fin n), i = lit u.val ∧ j = lit v.val ∧ A = .mem u v := by
  cases A <;> simp [form, mem, nmem, ad, nad, both, either, every, exists₁] at e
  exact ⟨_,_,e.1,e.2,rfl⟩

theorem seeNmem {A : F n} {i j : Word} (e : nmem i j = form A) :
    ∃ (u : Fin n) (v : Fin n), i = lit u.val ∧ j = lit v.val ∧ A = .nmem u v := by
  cases A <;> simp [form, mem, nmem, ad, nad, both, either, every, exists₁] at e
  exact ⟨_,_,e.1,e.2,rfl⟩

theorem seeAd {A : F n} {i : Word} (e : ad i = form A) :
    ∃ (u : Fin n), i = lit u.val ∧ A = .ad u := by
  cases A <;> simp [form, mem, nmem, ad, nad, both, either, every, exists₁] at e
  exact ⟨_,e,rfl⟩

theorem seeNad {A : F n} {i : Word} (e : nad i = form A) :
    ∃ (u : Fin n), i = lit u.val ∧ A = .nad u := by
  cases A <;> simp [form, mem, nmem, ad, nad, both, either, every, exists₁] at e
  exact ⟨_,e,rfl⟩

theorem seeBoth {A : F n} {a b : Word} (e : both a b = form A) :
    ∃ (u : F n) (v : F n), a = form u ∧ b = form v ∧ A = .and u v := by
  cases A <;> simp [form, mem, nmem, ad, nad, both, either, every, exists₁] at e
  exact ⟨_,_,e.1,e.2,rfl⟩

theorem seeEither {A : F n} {a b : Word} (e : either a b = form A) :
    ∃ (u : F n) (v : F n), a = form u ∧ b = form v ∧ A = .or u v := by
  cases A <;> simp [form, mem, nmem, ad, nad, both, either, every, exists₁] at e
  exact ⟨_,_,e.1,e.2,rfl⟩

theorem seeEvery {A : F n} {a : Word} (e : every a = form A) :
    ∃ (u : F (n+1)), a = form u ∧ A = .all u := by
  cases A <;> simp [form, mem, nmem, ad, nad, both, either, every, exists₁] at e
  exact ⟨_,e,rfl⟩

theorem seeExists {A : F n} {a : Word} (e : exists₁ a = form A) :
    ∃ (u : F (n+1)), a = form u ∧ A = .ex u := by
  cases A <;> simp [form, mem, nmem, ad, nad, both, either, every, exists₁] at e
  exact ⟨_,e,rfl⟩

end SetLogic.Horn.Check
