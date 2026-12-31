module

public import IIR.Arithmetization.Schemes

@[expose] public section

set_option autoImplicit false

/-! Extract from the program the rules needed to use arbitrary internal codes in
formulas of the original language. The verified standard generator supplies the KP
axiom codes separately. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {Q : α → Prop} {P : Program}

theorem closed_split {X Y : Program} :
    closed Q (X ++ Y) ↔ closed Q X ∧ closed Q Y := by
  simp [closed,or_imp,forall_and]

structure Logic (Q : α → Prop) : Prop extends NumbersSem Q, FormulaRulesSem Q,
    DualRulesSem Q, MoveRulesSem Q, RenameRulesSem Q, ListsSem Q, LogicSem Q

theorem makeLogic (h : closed Q P) (p : Rules.common ⊆ P) : Logic Q := by
  have g : closed Q Rules.common := fun c e => h c (p e)
  simp only [Rules.common,closed_split] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,_⟩,_⟩,d⟩,e⟩,f⟩,l⟩,_⟩,t⟩,_⟩ := g
  exact ⟨makeNumbersSem a,makeFormulaRulesSem b,makeDualRulesSem d,makeMoveRulesSem e,
    makeRenameRulesSem f,makeListsSem l,makeLogicSem t⟩

theorem siteLogic (u : Site) (p : Rules.common ⊆ P) :
    Logic (Element.accepted u P) :=
  makeLogic (Element.accepts u P) p

theorem siteKP (u : Site) (p : Rules.common ⊆ P) {C : F 0} (c : KP C) :
    Element.accepted u P (axiomOf (form C)) := by
  have g : Generated P (Raw.axiomOf (Raw.form C)) := by
    have h : Closed (Generated P) Rules.common := fun a ha => generated_closed P a (p ha)
    have L := Rules.core_iff.mp h
    exact L.fromBase _ (L.kp c)
  have z := (Element.standard u P _).mpr (realize u.K g)
  simp only [literal,Raw.axiomOf,Raw.fact,applyPat,inst_lit,inst_form] at z
  exact z

end SetLogic.Horn.Runtime

/-! For each unary predicate give positive and negative formulas indexed by the
variable position. Predicate 0 keeps its original spelling. The length of the
remaining context may be nonstandard. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {n m : Nat}

structure Spelling (α : Type) where
  pos : Nat → α
  neg : Nat → α

def originalAd : Spelling α := ⟨fun i => ad (lit i),fun i => nad (lit i)⟩

def nextIdx (ρ : Fin n → Nat) : Fin (n+1) → Nat :=
  cons 0 (fun i => ρ i + 1)

theorem next_fin : nextIdx (Fin.val : Fin n → Nat) = Fin.val := by
  funext i
  cases i using Fin.cases <;> rfl

theorem next_up (ρ : Fin n → Nat) (f : Ren m n) :
    nextIdx ρ ∘ up f = nextIdx (ρ ∘ f) := by
  funext i
  cases i using Fin.cases <;> rfl

variable (ξ : Nat → Spelling α)

def spell {n : Nat} (ρ : Fin n → Nat) : Scheme.F n → α
  | .mem x y => mem (lit (ρ x)) (lit (ρ y))
  | .nmem x y => nmem (lit (ρ x)) (lit (ρ y))
  | .ad j i => (ξ j).pos (ρ i)
  | .nad j i => (ξ j).neg (ρ i)
  | .and a b => both (spell ρ a) (spell ρ b)
  | .or a b => either (spell ρ a) (spell ρ b)
  | .all a => every (spell (nextIdx ρ) a)
  | .ex a => exists₁ (spell (nextIdx ρ) a)

theorem spell_ren (ρ : Fin n → Nat) (f : Ren m n) (A : Scheme.F m) :
    spell ξ ρ (Scheme.ren f A) = spell ξ (ρ ∘ f) A := by
  induction A generalizing n <;>
    simp only [Scheme.ren,spell,next_up,Function.comp_apply, *]

def send (A : Scheme.F n) : α := spell ξ Fin.val A

theorem send_original (a : ξ 0 = originalAd) (A : F n) :
    send ξ (Scheme.original A) = form A := by
  unfold send
  induction A <;> simp only [Scheme.original,spell,form,next_fin, *] <;> rfl

theorem send_embed (C : Scheme.F 0) :
    send ξ (Scheme.embed (n := n) C) = send ξ C := by
  rw [send,Scheme.embed,spell_ren,send]
  exact congrArg (fun f => spell ξ f C) (funext fun i => Fin.elim0 i)

theorem send_every (A : Scheme.F (n+1)) :
    send ξ (.all A) = every (send ξ A) := by rw [send,spell,next_fin]; rfl

theorem send_some (A : Scheme.F (n+1)) :
    send ξ (.ex A) = exists₁ (send ξ A) := by rw [send,spell,next_fin]; rfl

def line : Scheme.Seq n → α
  | [] => z
  | a :: g => join (send ξ a) (line g)

def bump (a : α) : Nat → α
  | 0 => a
  | n+1 => s (bump a n)

def Strong (Q : α → Prop) (w : α) :=
  ∀ n, Q (num n) → Q (derive n (singleton w))

def Assumptions (Q : α → Prop) : Scheme.AxSet := fun C => Strong Q (send ξ C)

end SetLogic.Horn.Runtime

/-! To expand a unary predicate it suffices to type the indices in use, make the
positive and negative codes dual and preserve each elementary movement of variables by
renaming. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {Q : α → Prop} {ξ : Nat → Spelling α}
  {n m : Nat} {r a : α}

structure Regular (Q : α → Prop) (t : Spelling α) : Prop where
  positive : ∀ n i, Q (num n) → Q (variableAt n (lit i)) → Q (formula n (t.pos i))
  negative : ∀ n i, Q (num n) → Q (variableAt n (lit i)) → Q (formula n (t.neg i))
  forward : ∀ i, Q (dual (t.pos i) (t.neg i))
  reverse : ∀ i, Q (dual (t.neg i) (t.pos i))
  movePos : ∀ r i j, Q (move r (lit i) (lit j)) → Q (rename r (t.pos i) (t.pos j))
  moveNeg : ∀ r i j, Q (move r (lit i) (lit j)) → Q (rename r (t.neg i) (t.neg j))

structure Filled (Q : α → Prop) (ξ : Nat → Spelling α) : Prop extends Logic Q where
  valid : ∀ j, Regular Q (ξ j)

theorem regular_ad (L : Logic Q) : Regular Q originalAd where
  positive _ _ _ f := L.formulaAd _ _ f
  negative _ _ _ f := L.formulaNad _ _ f
  forward _ := L.dualAd _
  reverse _ := L.dualNad _
  movePos _ _ _ h := L.renameAd _ _ _ h
  moveNeg _ _ _ h := L.renameNad _ _ _ h

def Bounds (Q : α → Prop) (a : α) (ρ : Fin n → Nat) :=
  ∀ i, Q (variableAt a (lit (ρ i)))

def Move (Q : α → Prop) (r : α) (ρ σ : Fin n → Nat) :=
  ∀ i, Q (move r (lit (ρ i)) (lit (σ i)))

namespace Logic
variable (L : Logic Q)
include L

theorem next_bounds {ρ : Fin n → Nat} (h : Q (num a)) (b : Bounds Q a ρ) :
    Bounds Q (s a) (nextIdx ρ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact L.zeroVar _ h
  | succ i => exact L.succVar _ _ (b i)

theorem next_move {ρ τ : Fin n → Nat} (h : Move Q r ρ τ) :
    Move Q (under r) (nextIdx ρ) (nextIdx τ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact L.moveBound _
  | succ i => exact L.moveStep _ _ _ (h i)

theorem count (n : Nat) (h : Q (num a)) : Q (num (bump a n)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact L.succNat _ ih

theorem bound (n : Nat) (h : Q (num a)) :
    Bounds Q (bump a n) (Fin.val : Fin n → Nat) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    simpa only [next_fin,bump] using L.next_bounds (L.count n h) ih

theorem actShift :
    Move Q shift (Fin.val : Fin n → Nat) (Fin.val ∘ Fin.succ) :=
  fun _ => L.moveShift _

theorem actAssign (x : Fin n) :
    Move Q (assign (lit x.val)) Fin.val (Fin.val ∘ cons x id) := by
  intro i
  cases i using Fin.cases with
  | zero => exact L.moveHead _
  | succ i => exact L.moveTail _ _

end Logic
end SetLogic.Horn.Runtime

/-! Check on each external formula of the expanded language that expansion commutes
with movement and duality. All judgements on positive and negative codes belong to the
original program. -/
namespace SetLogic.Horn.Runtime.Filled
variable {α : Type} [Cells α] {Q : α → Prop} {ξ : Nat → Spelling α}
  {n m : Nat} {r a : α} (L : Filled Q ξ)
include L

theorem valid_spell {ρ : Fin n → Nat} (h : Q (num a)) (g : Bounds Q a ρ)
    (A : Scheme.F n) : Q (formula a (spell ξ ρ A)) := by
  induction A generalizing a with
  | mem x y => exact L.formulaMem _ _ _ (g x) (g y)
  | nmem x y => exact L.formulaNmem _ _ _ (g x) (g y)
  | ad j x => exact (L.valid j).positive _ _ h (g x)
  | nad j x => exact (L.valid j).negative _ _ h (g x)
  | and _ _ l r => exact L.formulaBoth _ _ _ (l h g) (r h g)
  | or _ _ l r => exact L.formulaEither _ _ _ (l h g) (r h g)
  | all _ l => exact L.formulaEvery _ _ (l (L.succNat _ h) (L.next_bounds h g))
  | ex _ l => exact L.formulaExists₁ _ _ (l (L.succNat _ h) (L.next_bounds h g))

theorem typed (h : Q (num a)) (A : Scheme.F n) :
    Q (formula (bump a n) (send ξ A)) :=
  L.valid_spell (L.count n h) (L.bound n h) A

theorem moved {ρ σ : Fin n → Nat} (f : Move Q r ρ σ) (A : Scheme.F n) :
    Q (rename r (spell ξ ρ A) (spell ξ σ A)) := by
  induction A generalizing r with
  | mem x y => exact L.renameMem _ _ _ _ _ (f x) (f y)
  | nmem x y => exact L.renameNmem _ _ _ _ _ (f x) (f y)
  | ad j i => exact (L.valid j).movePos _ _ _ (f i)
  | nad j i => exact (L.valid j).moveNeg _ _ _ (f i)
  | and _ _ x y => exact L.renameBoth _ _ _ _ _ (x f) (y f)
  | or _ _ x y => exact L.renameEither _ _ _ _ _ (x f) (y f)
  | all _ x => exact L.renameEvery _ _ _ (x (L.next_move f))
  | ex _ x => exact L.renameExists₁ _ _ _ (x (L.next_move f))

theorem renamed {f : Ren n m} (p : Move Q r Fin.val (Fin.val ∘ f)) (A : Scheme.F n) :
    Q (rename r (send ξ A) (send ξ (Scheme.ren f A))) := by
  rw [send,send,spell_ren]
  exact L.moved p A

theorem opposite (ρ : Fin n → Nat) (A : Scheme.F n) :
    Q (dual (spell ξ ρ A) (spell ξ ρ (Scheme.neg A))) := by
  induction A with
  | mem => exact L.dualMem _ _
  | nmem => exact L.dualNmem _ _
  | ad j _ => exact (L.valid j).forward _
  | nad j _ => exact (L.valid j).reverse _
  | and _ _ x y => exact L.dualBoth _ _ _ _ (x ρ) (y ρ)
  | or _ _ x y => exact L.dualEither _ _ _ _ (x ρ) (y ρ)
  | all _ x => exact L.dualEvery _ _ (x _)
  | ex _ x => exact L.dualExists _ _ (x _)

theorem negative (A : Scheme.F n) :
    Q (dual (send ξ A) (send ξ (Scheme.neg A))) := L.opposite _ A

end SetLogic.Horn.Runtime.Filled

/-! Compile the nine rules of an external derivation back into the program with an
arbitrary fixed internal context length as a suffix. Every new external variable
precedes that suffix. -/
namespace SetLogic.Horn.Runtime.Filled
variable {α : Type} [Cells α] {Q : α → Prop} {ξ : Nat → Spelling α}
  {n : Nat} {a : α} (L : Filled Q ξ)
include L

theorem typed_line (h : Q (num a)) (Γ : Scheme.Seq n) :
    Q (many (bump a n) (line ξ Γ)) := by
  induction Γ with
  | nil => exact L.manyEmpty _ (L.count n h)
  | cons A Γ ih => exact L.manyCons _ _ _ (L.typed h A) ih

theorem raised (Γ : Scheme.Seq n) : Q (lifted (line ξ Γ) (line ξ (Scheme.lift Γ))) := by
  induction Γ with
  | nil => exact L.liftEmpty
  | cons A Γ ih => exact L.liftCons _ _ _ _ (L.renamed L.actShift A) ih

theorem occurs {A : Scheme.F n} {Γ : Scheme.Seq n} (h : A ∈ Γ) :
    Q (present (send ξ A) (line ξ Γ)) := by
  induction h with
  | head => exact L.first _ _
  | tail _ _ ih => exact L.later _ _ _ ih

theorem contains {Γ Δ : Scheme.Seq n} (h : Γ ⊆ Δ) :
    Q (subset (line ξ Γ) (line ξ Δ)) := by
  induction Γ with
  | nil => exact L.noItems _
  | cons _ _ ih =>
    exact L.moreItems _ _ _ (L.occurs (h List.mem_cons_self))
      (ih fun _ w => h (List.mem_cons_of_mem _ w))

theorem translate {Γ : Scheme.Seq n} (p : Scheme.Deriv (Assumptions ξ Q) Γ)
    (h : Q (num a)) : Q (derive (bump a n) (line ξ Γ)) := by
  induction p with
  | @init n A =>
    exact L.init _ _ _ (L.typed_line h [A, Scheme.neg A]) (L.negative A)
  | @ax n C g =>
    rw [line,send_embed]
    exact g _ (L.count n h)
  | @sub n Γ Δ e _ ih => exact L.sub _ _ _ (L.typed_line h Δ) (L.contains e) ih
  | @cut n A Γ _ _ l r => exact L.cut _ _ _ _ (L.typed_line h Γ) (L.negative A) l r
  | @and n A B Γ _ _ l r => exact L.bothRule _ _ _ _ (L.typed_line h (.and A B :: Γ)) l r
  | @or n A B Γ _ ih => exact L.eitherRule _ _ _ _ (L.typed_line h (.or A B :: Γ)) ih
  | @all n A Γ _ ih =>
    have f := L.typed_line h (.all A :: Γ)
    rw [line,send_every] at f ⊢
    exact L.allRule _ _ _ _ f (L.raised Γ) ih
  | @ex n A x Γ _ ih =>
    have f := L.typed_line h (.ex A :: Γ)
    rw [line,send_some] at f ⊢
    exact L.existsRule _ _ _ _ _ f (L.bound n h x) (L.renamed (L.actAssign x) A) ih
  | @fresh n Γ _ ih => exact L.fresh _ _ _ (L.typed_line h Γ) (L.raised Γ) ih

theorem strong_of_models {C : Scheme.F 0}
    (p : ∀ N : Scheme.Model Nat, Scheme.Models N (Assumptions ξ Q) → Scheme.TrueIn N C) :
    Strong Q (send ξ C) :=
  fun _ h => L.translate (Scheme.complete p) h

end SetLogic.Horn.Runtime.Filled

/-! Every expanded model supplied by completeness satisfies KP on the original
language. Unary formulas with identical expansions agree pointwise in each such model,
without special axioms for the extra unary predicates. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {Q : α → Prop} {ξ : Nat → Spelling α}

theorem Filled.equal_imp (L : Filled Q ξ) {A B : Scheme.F 1} (e : send ξ A = send ξ B) :
    Assumptions ξ Q (.all (Scheme.imp A B)) := by
  intro n h
  rw [send_every]
  have r := L.typed_line h [.all (Scheme.imp A B)]
  rw [line,send_every] at r
  apply L.allRule _ _ _ z r L.liftEmpty
  refine L.eitherRule _ _ _ _ (L.typed_line h [Scheme.imp A B]) ?_
  have q := L.typed_line h [Scheme.neg A,B]
  rw [line,line,← e] at q
  change Q (derive _ (join (send ξ (Scheme.neg A)) (singleton (send ξ B))))
  rw [← e]
  exact L.sub _ _ _ q (L.contains (Γ := [A,Scheme.neg A]) (Δ := [Scheme.neg A,A])
      (by intro x hx; simp at hx ⊢; exact hx.symm))
    (L.init _ _ _ (L.typed_line h [A,Scheme.neg A]) (L.negative A))

theorem Filled.equivalent (L : Filled Q ξ) {A B : Scheme.F 1} (e : send ξ A = send ξ B)
    {N : Scheme.Model Nat} (m : Scheme.Models N (Assumptions ξ Q)) (x : Nat) :
    Scheme.Sat N (cons x Fin.elim0) A ↔ Scheme.Sat N (cons x Fin.elim0) B := by
  exact ⟨(Scheme.sat_imp ..).mp (m (L.equal_imp e) x),
    (Scheme.sat_imp ..).mp (m (L.equal_imp e.symm) x)⟩

theorem model_kp {u : Site} {P : Program} (p : Rules.common ⊆ P)
    {ξ : Nat → Spelling (Element u)}
    (L : Filled (Element.accepted u P) ξ) (e : ξ 0 = originalAd)
    {N : Scheme.Model Nat} (m : Scheme.Models N (Assumptions ξ (Element.accepted u P))) :
    KPRules (Scheme.forget N) := by
  apply (kp_rules _).mp
  intro C h
  apply (Scheme.true_original _ _).mp
  apply m
  intro n g
  have f := L.typed_line g [Scheme.original C]
  rw [line,send_original ξ e] at f
  rw [send_original ξ e]
  exact L.axiomRule _ _ f (siteKP u p h)

end SetLogic.Horn.Runtime
