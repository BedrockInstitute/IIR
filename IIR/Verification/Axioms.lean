module

public import IIR.Verification.Operations

@[expose] public section

set_option autoImplicit false

/-! Generate every well-formed original formula, pure formula and matrix. For matrices
also obtain bounded representations of both polarities. -/
namespace SetLogic.Horn.Rules.Core
open Raw Pat
variable {Q : Word → Prop} (L : Core Q) {k n m : Nat}
include L

theorem numeral (n : Nat) : Q (num (lit n)) := by
  induction n with
  | zero => exact L.zeroNat
  | succ n ih => exact L.succNat _ ih

theorem position (i : Fin n) : Q (variableAt (lit n) (lit i.val)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact L.zeroVar _ (L.numeral n)
    | succ i => exact L.succVar _ _ (ih i)

theorem typed (A : F n) : Q (formula (lit n) (form A)) := by
  induction A with
  | mem i j => exact L.formulaMem _ _ _ (L.position i) (L.position j)
  | nmem i j => exact L.formulaNmem _ _ _ (L.position i) (L.position j)
  | ad i => exact L.formulaAd _ _ (L.position i)
  | nad i => exact L.formulaNad _ _ (L.position i)
  | and _ _ a b => exact L.formulaBoth _ _ _ a b
  | or _ _ a b => exact L.formulaEither _ _ _ a b
  | all _ a => exact L.formulaEvery _ _ a
  | ex _ a => exact L.formulaExists₁ _ _ a

theorem pure {A : F n} (ha : Pure A) : Q (pureForm (lit n) (form A)) := by
  induction ha with
  | @pos _ i j => exact L.pureFormMem _ _ _ (L.position i) (L.position j)
  | @negative _ i j => exact L.pureFormNmem _ _ _ (L.position i) (L.position j)
  | both _ _ a b => exact L.pureFormBoth _ _ _ a b
  | join _ _ a b => exact L.pureFormEither _ _ _ a b
  | each _ a => exact L.pureFormEvery _ _ a
  | some _ a => exact L.pureFormExists₁ _ _ a

theorem matrix {A : F n} (ha : Matrix A) :
    ∃ p q, Q (bounded (lit n) (form A) p q) := by
  induction ha with
  | @pos _ i j => exact ⟨_,_,L.boundedMem _ _ _ (L.position i) (L.position j)⟩
  | @negated _ i j => exact ⟨_,_,L.boundedNmem _ _ _ (L.position i) (L.position j)⟩
  | both _ _ a b =>
    obtain ⟨_,_,ha⟩ := a
    obtain ⟨_,_,hb⟩ := b
    exact ⟨_,_,L.boundedBoth _ _ _ _ _ _ _ ha hb⟩
  | either _ _ a b =>
    obtain ⟨_,_,ha⟩ := a
    obtain ⟨_,_,hb⟩ := b
    exact ⟨_,_,L.boundedEither _ _ _ _ _ _ _ ha hb⟩
  | @every _ x _ _ a =>
    obtain ⟨_,_,ha⟩ := a
    exact ⟨_,_,L.boundedBall _ _ _ _ _ (L.position x) ha⟩
  | @some _ x _ _ a =>
    obtain ⟨_,_,ha⟩ := a
    exact ⟨_,_,L.boundedBex _ _ _ _ _ (L.position x) ha⟩

theorem negative (A : F n) : Q (dual (form A) (form (neg A))) := by
  induction A with
  | mem i j => exact L.dualMem _ _
  | nmem i j => exact L.dualNmem _ _
  | ad i => exact L.dualAd _
  | nad i => exact L.dualNad _
  | and _ _ a b => exact L.dualBoth _ _ _ _ a b
  | or _ _ a b => exact L.dualEither _ _ _ _ a b
  | all _ a => exact L.dualEvery _ _ a
  | ex _ a => exact L.dualExists _ _ a

end SetLogic.Horn.Rules.Core

/-! Lift the renaming relation through the actual binders without assuming prior
verification of arbitrary renaming tables. -/
namespace SetLogic.Horn.Rules.Core
open Raw Pat
variable {Q : Word → Prop} (L : Core Q) {k n m : Nat}
include L

def Acts (Q : Word → Prop) (r : Word) (σ : Ren n m) :=
  ∀ i, Q (move r (lit i.val) (lit (σ i).val))

theorem actShift : Acts Q shift (Fin.succ : Ren n (n+1)) := fun _ => L.moveShift _

theorem actShift₂ : Acts Q Raw.shift₂ (SetLogic.shift₂ : Ren n (n+2)) := fun _ => L.moveShift₂ _

theorem actAssign (x : Fin n) : Acts Q (assign (lit x.val)) (cons x id : Ren (n+1) n) := by
  intro i
  cases i using Fin.cases with
  | zero => exact L.moveHead _
  | succ i => exact L.moveTail _ _

theorem actUnder {r : Word} {σ : Ren n m} (h : Acts Q r σ) : Acts Q (under r) (up σ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact L.moveBound _
  | succ i => exact L.moveStep _ _ _ (h i)

theorem mapped {r : Word} {σ : Ren n m} (h : Acts Q r σ) (A : F n) :
    Q (rename r (form A) (form (ren σ A))) := by
  induction A generalizing r m with
  | mem i j => exact L.renameMem _ _ _ _ _ (h i) (h j)
  | nmem i j => exact L.renameNmem _ _ _ _ _ (h i) (h j)
  | ad i => exact L.renameAd _ _ _ (h i)
  | nad i => exact L.renameNad _ _ _ (h i)
  | and _ _ a b => exact L.renameBoth _ _ _ _ _ (a h) (b h)
  | or _ _ a b => exact L.renameEither _ _ _ _ _ (a h) (b h)
  | all _ a => exact L.renameEvery _ _ _ (a (L.actUnder h))
  | ex _ a => exact L.renameExists₁ _ _ _ (a (L.actUnder h))

theorem shut (A : F n) : Q (closure (lit n) (form A) (form (close A))) := by
  induction n with
  | zero => exact L.closeZero _
  | succ n ih => exact L.closeSucc _ _ _ (ih (.all A))

theorem liftAll (Γ : Seq n) : Q (lifted (seq Γ) (seq (lift Γ))) := by
  induction Γ with
  | nil => exact L.liftEmpty
  | cons A _ ih => exact L.liftCons _ _ _ _ (L.mapped L.actShift A) ih

theorem sequence (Γ : Seq n) : Q (many (lit n) (seq Γ)) := by
  induction Γ with
  | nil => exact L.manyEmpty _ (L.numeral _)
  | cons A _ ih => exact L.manyCons _ _ _ (L.typed A) ih

theorem appeared {Γ : Seq n} {A : F n} (h : A ∈ Γ) : Q (present (form A) (seq Γ)) := by
  induction h with
  | head => exact L.first _ _
  | tail _ _ ih => exact L.later _ _ _ ih

theorem inclusion {Γ Δ : Seq n} (h : Γ ⊆ Δ) : Q (subset (seq Γ) (seq Δ)) := by
  induction Γ with
  | nil => exact L.noItems _
  | cons _ _ ih =>
    exact L.moreItems _ _ _ (L.appeared (h List.mem_cons_self))
      (ih fun _ w => h (List.mem_cons_of_mem _ w))

omit L in
theorem stable (σ : Ren n m) (h : ∀ i, (σ i).val = i.val) (A : F n) :
    form (k := k) (ren σ A) = form A := by
  induction A generalizing m with
  | mem | nmem | ad | nad => simp [ren, form, h]
  | and _ _ a b => rw [ren, form, form, a σ h, b σ h]
  | or _ _ a b => rw [ren, form, form, a σ h, b σ h]
  | all _ a | ex _ a =>
    rw [ren, form, form, a]
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (h i)

omit L in
@[simp] theorem embedded (A : F 0) :
    form (k := k) (embed (n := n) A) = form A := stable _ (fun i => Fin.elim0 i) A

end SetLogic.Horn.Rules.Core

/-! Expand the three axiom schemes in the original syntax, cancelling a double dual
once in the induction premise. -/
namespace SetLogic.Horn.Rules.Core
open Raw Pat
variable {Q : Word → Prop} (L : Core Q) {k n m : Nat}
include L

omit L in
theorem found_code (A : F (n+1)) : form (k := k) (found A) =
    indOut (form (ren (up Fin.succ) A)) (form (neg A)) (form A) := by
  simp only [found, imp, neg, neg_neg]
  rfl

omit L in
theorem sep_code (A : F (n+1)) : form (k := k) (separate A) =
    sepOut (form (ren (up SetLogic.shift₂) A)) (form (neg (ren (up SetLogic.shift₂) A))) := rfl

omit L in
theorem col_code (A : F (n+2)) : form (k := k) (collect A) =
    colOut (form (neg (ren (up (up Fin.succ)) A))) (form (ren (up (up SetLogic.shift₂)) A)) := rfl

theorem kp {C : F 0} (h : KP C) : Q (base (form C)) := by
  cases h with
  | extAx => exact L.extAx
  | pairAx => exact L.pairAx
  | union => exact L.unionAx
  | inf => exact L.infAx
  | ind A h =>
    have cl := L.shut (found A)
    rw [found_code] at cl
    exact L.foundation _ _ _ _ _ (L.pure h) (L.mapped (L.actUnder L.actShift) A)
      (L.negative A) cl
  | sep A h =>
    obtain ⟨_,_,b⟩ := L.matrix h
    have cl := L.shut (separate A)
    rw [sep_code] at cl
    exact L.separation _ _ _ _ _ _ _ b (L.mapped (L.actUnder L.actShift₂) A)
      (L.negative _) cl
  | col A h =>
    obtain ⟨_,_,b⟩ := L.matrix h
    have cl := L.shut (collect A)
    rw [col_code] at cl
    exact L.collection _ _ _ _ _ _ _ _ b (L.mapped (L.actUnder (L.actUnder L.actShift)) A)
      (L.negative _) (L.mapped (L.actUnder (L.actUnder L.actShift₂)) A) cl

end SetLogic.Horn.Rules.Core

section
/-! Produce an explicit result of the finite program from any original derivation,
including derivations of open sequents. -/
namespace SetLogic.Horn.Rules.Core
open Raw Pat
variable {Q : Word → Prop} (L : Core Q) {k n m : Nat}
include L

theorem derive_of {Ax : AxSet}
    (law : ∀ {C : F 0}, Ax C → Q (axiomOf (form C))) {Γ : Seq n}
    (p : Deriv Ax Γ) : Q (target Γ) := by
  induction p with
  | @init n a => exact L.init _ _ _ (L.sequence [a, neg a]) (L.negative _)
  | @ax n C h =>
    apply L.axiomRule _ _ (L.sequence [embed (n := n) C])
    rw [embedded]
    exact law h
  | @sub n Γ Δ e _ ih => exact L.sub _ _ _ (L.sequence Δ) (L.inclusion e) ih
  | @cut n a Γ _ _ l r => exact L.cut _ _ _ _ (L.sequence Γ) (L.negative a) l r
  | @and n a b Γ _ _ l r => exact L.bothRule _ _ _ _ (L.sequence (.and a b :: Γ)) l r
  | @or n a b Γ _ ih => exact L.eitherRule _ _ _ _ (L.sequence (.or a b :: Γ)) ih
  | @all n a Γ _ ih => exact L.allRule _ _ _ _ (L.sequence (.all a :: Γ)) (L.liftAll Γ) ih
  | @ex n a x Γ _ ih =>
    exact L.existsRule _ _ _ _ _ (L.sequence (.ex a :: Γ)) (L.position x)
      (L.mapped (L.actAssign x) a) ih
  | @fresh n Γ _ ih => exact L.fresh _ _ _ (L.sequence Γ) (L.liftAll Γ) ih

theorem sProof {b : Basis} (e : Q (axiomOf (form b.extra))) {Γ : Seq n}
    (p : Deriv (S₀ b) Γ) : Q (target Γ) := by
  refine L.derive_of ?_ p
  intro C h
  cases h with
  | base a => exact L.fromBase _ (L.kp a)
  | extra => exact e

end SetLogic.Horn.Rules.Core

namespace SetLogic.Horn.Rules
open Raw
variable {n : Nat} {b : Basis} {Γ : Seq n}

theorem small_generated (p : Deriv (S₀ b) Γ) : Generated (small b) (target Γ) := by
  obtain ⟨L,e⟩ := (small_iff b).mp (generated_closed _)
  exact L.sProof e p

end SetLogic.Horn.Rules

end

/-! Additional rules for KPΠ₃. The recursive table check requires generation of each
entry by KP and counts the final three binders exactly. -/
namespace SetLogic.Horn.Rules
open Raw Pat

def three {k : Nat} (w : Pat k) := Raw.ball z (Raw.bex (lit 1) (Raw.ball (lit 2) w))
def reflex {k : Nat} (na t u : Pat k) :=
  either (exists₁ (every (exists₁ na))) (exists₁ (both t u))

def scopeMem : Clause := mk3 fun d i j => 
  (scopeOut d (mem i j) (mem i j), [])
def scopeNmem : Clause := mk3 fun d i j => 
  (scopeOut d (nmem i j) (nmem i j), [])
def scopeAd : Clause := mk2 fun d i => 
  (scopeOut d (ad i) (ad i), [])
def scopeNad : Clause := mk2 fun d i => 
  (scopeOut d (nad i) (nad i), [])
def scopeBoth : Clause := mk5 fun d a b u v => 
  (scopeOut d (both a b) (both u v), [scopeOut d a u, scopeOut d b v])
def scopeEither : Clause := mk5 fun d a b u v => 
  (scopeOut d (either a b) (either u v), [scopeOut d a u, scopeOut d b v])
def scopeEvery : Clause := mk3 fun d a u => 
  (scopeOut d (every a) (Raw.ball d u), [scopeOut (s d) a u])
def scopeExists : Clause := mk3 fun d a u => 
  (scopeOut d (exists₁ a) (Raw.bex d u), [scopeOut (s d) a u])

def scopeRules : Program := [scopeMem, scopeNmem, scopeAd, scopeNad, scopeBoth, scopeEither, scopeEvery, scopeExists]

def emptyTable : Clause := mk0 
  (fragment (form (inside (n := 1) 0 [])), [])
def consTable : Clause := mk3 fun c f t => 
  (fragment (both f t), [base c, scopeOut z c f, fragment t])
def emptyArgs : Clause := mk2 fun i a => 
  (members z i a a, [])
def consArgs : Clause := mk4 fun n i a b => 
  (members (s n) i a (both (mem i z) b), [members n (s i) a b])

def tableRules : Program := [emptyTable, consTable, emptyArgs, consArgs]

def reflect : Clause := mk9 fun n a p q na w t u out => 
  (axiomOf out, [bounded (s (s (s n))) a p q, dual a na, rename (under (under (under shift))) a w, fragment t, members n (lit 1) (three w) u, closure n (reflex na t u) out])

def tRules : Program := [reflect]

def big : Program := common ++ scopeRules ++ tableRules ++ tRules
end SetLogic.Horn.Rules

/-! Derivability condition D2 for arbitrary externally given sentences of S₀ and T.
Combine any two certificates supplied by a model, including inputs with nonstandard
heights. -/
namespace SetLogic.Horn
open Raw Rules

namespace Rules.Core
variable {Q : Word → Prop} (L : Core Q) {n : Nat}
include L

theorem str {Γ Δ : Seq n} (h : Γ ⊆ Δ) (p : Q (target Γ)) : Q (target Δ) :=
  L.sub _ _ _ (L.sequence Δ) (L.inclusion h) p

theorem eliminate (A : F n) {Γ : Seq n} (p : Q (target (A :: Γ)))
    (r : Q (target (neg A :: Γ))) : Q (target Γ) :=
  L.cut _ _ _ _ (L.sequence Γ) (L.negative A) p r

theorem apply_imp {A B : F n} (p : Q (target [imp A B])) (q : Q (target [A])) :
    Q (target [B]) := by
  refine L.eliminate A (L.str ?_ q) ?_
  · intro x h
    exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
  refine L.eliminate (imp A B) (L.str ?_ p) ?_
  · intro x h
    exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
  apply L.derive_of (Ax := fun _ => False) (fun f => f.elim)
  rw [imp,neg,neg_neg]
  apply Deriv.and
  · refine .sub ?_ (.init A)
    intro x h
    simp at h ⊢
    exact h.imp_right Or.inl
  · refine .sub ?_ (.init B)
    intro x h
    simp at h ⊢
    exact h.elim (fun e => .inr (.inr e)) Or.inl

end Rules.Core

def box (P : Program) (A : F 0) := Form.success P (target [A])

theorem model_core {D : Type} {M : Model D} (K : KPRules M) {P : Program}
    (p : common ⊆ P) : Core (fun w => TrueIn M (Form.success P w)) :=
  core_iff.mp fun c h => success_closed K P c (p h)

end SetLogic.Horn
