module

public import IIR.Language.Displayed

@[expose] public section

set_option autoImplicit false

/-!
# A presentation by unary application

This judgement uses the same alphabet of fully annotated words. The
word for unary application is the familiar expansion at the last
variable. Binary application has no independent formation, congruence
or beta rule. There is a notation rule 'abbrevCall' whose last premise
is the actual typed composite of unary application and substitution.
-/
namespace GeneralIIR

inductive Unary (d : Display) : Cell → Type where
  | empty : Unary d (.ok [])
  | extend {Γ Δ A B i} :
      Unary d (.context Γ Δ) → Unary d (.term Γ A B (.U i)) →
      Unary d (.context (A :: Γ) (B :: Δ))
  | contextSymm {Γ Δ} : Unary d (.context Γ Δ) → Unary d (.context Δ Γ)
  | contextTrans {Γ Δ Θ} : Unary d (.context Γ Δ) → Unary d (.context Δ Θ) →
      Unary d (.context Γ Θ)
  | arrowSymm {Γ Δ σ τ} : Unary d (.arrow Γ σ τ Δ) → Unary d (.arrow Γ τ σ Δ)
  | arrowTrans {Γ Δ σ τ ρ} : Unary d (.arrow Γ σ τ Δ) → Unary d (.arrow Γ τ ρ Δ) →
      Unary d (.arrow Γ σ ρ Δ)
  | symm {Γ t u A} : Unary d (.term Γ t u A) → Unary d (.term Γ u t A)
  | trans {Γ t u v A} : Unary d (.term Γ t u A) → Unary d (.term Γ u v A) →
      Unary d (.term Γ t v A)
  | changeEnds {Γ Γ' Δ Δ' σ τ} :
      Unary d (.context Γ Γ') → Unary d (.context Δ Δ') →
      Unary d (.arrow Γ σ τ Δ) → Unary d (.arrow Γ' σ τ Δ')
  | changeBase {Γ Δ t u A} :
      Unary d (.context Γ Δ) → Unary d (.term Γ t u A) → Unary d (.term Δ t u A)
  | convert {Γ t u A B i} :
      Unary d (.term Γ t u A) → Unary d (.term Γ A B (.U i)) → Unary d (.term Γ t u B)

  | terminal {Γ} : Unary d (.ok Γ) → Unary d (.map Γ .nil [])
  | unique {Γ σ} : Unary d (.map Γ σ []) → Unary d (.arrow Γ σ .nil [])
  | identity {Γ} : Unary d (.ok Γ) → Unary d (.map Γ .id Γ)
  | comp {Γ Δ Δ' Θ σ τ ρ θ} :
      Unary d (.context Δ Δ') → Unary d (.arrow Δ σ τ Θ) → Unary d (.arrow Γ ρ θ Δ) →
      Unary d (.arrow Γ (.comp Δ σ ρ) (.comp Δ' τ θ) Θ)
  | leftId {Γ Δ σ} : Unary d (.map Γ σ Δ) →
      Unary d (.arrow Γ (.comp Δ .id σ) σ Δ)
  | rightId {Γ Δ σ} : Unary d (.map Γ σ Δ) →
      Unary d (.arrow Γ (.comp Γ σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Unary d (.map Θ σ Ξ) → Unary d (.map Δ τ Θ) → Unary d (.map Γ ρ Δ) →
      Unary d (.arrow Γ (.comp Δ (.comp Θ σ τ) ρ) (.comp Θ σ (.comp Δ τ ρ)) Ξ)
  | weaken {Γ A i} : Unary d (.ty Γ A i) → Unary d (.map (A :: Γ) .p Γ)
  | last {Γ A i} : Unary d (.ty Γ A i) →
      Unary d (.has (A :: Γ) .q (pull Γ i A .p))
  | snoc {Γ Δ A A' i σ τ t u} :
      Unary d (.term Δ A A' (.U i)) → Unary d (.arrow Γ σ τ Δ) →
      Unary d (.term Γ t u (pull Δ i A σ)) →
      Unary d (.arrow Γ (.snoc A σ t) (.snoc A' τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Unary d (.ty Δ A i) → Unary d (.map Γ σ Δ) → Unary d (.has Γ t (pull Δ i A σ)) →
      Unary d (.arrow Γ (.comp (A :: Δ) .p (.snoc A σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Unary d (.ty Δ A i) → Unary d (.map Γ σ Δ) → Unary d (.has Γ t (pull Δ i A σ)) →
      Unary d (.term Γ (.sub (A :: Δ) (pull Δ i A .p) .q (.snoc A σ t)) t (pull Δ i A σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Unary d (.ty Θ A i) → Unary d (.map Δ σ Θ) → Unary d (.has Δ t (pull Θ i A σ)) →
      Unary d (.map Γ τ Δ) →
      Unary d (.arrow Γ (.comp Δ (.snoc A σ t) τ)
        (.snoc A (.comp Δ σ τ) (.sub Δ (pull Θ i A σ) t τ)) (A :: Θ))
  | snocId {Γ A i} :
      Unary d (.ty Γ A i) → Unary d (.arrow (A :: Γ) (.snoc A .p .q) .id (A :: Γ))

  | subst {Γ Δ Δ' A A' i t u σ τ} :
      Unary d (.context Δ Δ') → Unary d (.term Δ A A' (.U i)) →
      Unary d (.term Δ t u A) → Unary d (.arrow Γ σ τ Δ) →
      Unary d (.term Γ (.sub Δ A t σ) (.sub Δ' A' u τ) (pull Δ i A σ))
  | substId {Γ A t} :
      Unary d (.has Γ t A) → Unary d (.term Γ (.sub Γ A t .id) t A)
  | substComp {Γ Δ Θ A i σ τ t} :
      Unary d (.ty Θ A i) → Unary d (.has Θ t A) → Unary d (.map Δ σ Θ) → Unary d (.map Γ τ Δ) →
      Unary d (.term Γ (.sub Δ (pull Θ i A σ) (.sub Θ A t σ) τ)
        (.sub Θ A t (.comp Δ σ τ)) (pull Θ i A (.comp Δ σ τ)))
  | univ {Γ} (i : Nat) : Unary d (.ok Γ) → Unary d (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Unary d (.map Γ σ Δ) →
      Unary d (.term Γ (.sub Δ (.U (i+1)) (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Unary d (.term Γ A A' (.U i)) → Unary d (.term (A :: Γ) B B' (.U j)) →
      Unary d (.term Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Unary d (.ty Δ A i) → Unary d (.ty (A :: Δ) B j) → Unary d (.map Γ σ Δ) →
      Unary d (.term Γ (pull Δ (max i j) (.pi A B) σ)
        (.pi (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))) (.U (max i j)))

  | lam {Γ A A' B B' i j t u} :
      Unary d (.term Γ A A' (.U i)) → Unary d (.term (A :: Γ) B B' (.U j)) →
      Unary d (.term (A :: Γ) t u B) →
      Unary d (.term Γ (.lam A B t) (.lam A' B' u) (.pi A B))
  | openPi {Γ A A' B B' i j f g} :
      Unary d (.term Γ A A' (.U i)) → Unary d (.term (A :: Γ) B B' (.U j)) →
      Unary d (.term Γ f g (.pi A B)) →
      Unary d (.term (A :: Γ) (applyLast Γ i j A B f) (applyLast Γ i j A' B' g) B)
  | openLam {Γ A B i j t} :
      Unary d (.ty Γ A i) → Unary d (.ty (A :: Γ) B j) →
      Unary d (.has (A :: Γ) t B) →
      Unary d (.term (A :: Γ) (applyLast Γ i j A B (.lam A B t)) t B)
  | abbrevCall {Γ A B i j f t} :
      Unary d (.ty Γ A i) → Unary d (.ty (A :: Γ) B j) →
      Unary d (.has Γ f (.pi A B)) → Unary d (.has Γ t A) →
      Unary d (.has Γ (.sub (A :: Γ) B (applyLast Γ i j A B f) (.atArg A t))
        (inst Γ j A B t)) →
      Unary d (.term Γ (.app A B f t)
        (.sub (A :: Γ) B (applyLast Γ i j A B f) (.atArg A t)) (inst Γ j A B t))
  | eta {Γ A B i j f} :
      Unary d (.ty Γ A i) → Unary d (.ty (A :: Γ) B j) → Unary d (.has Γ f (.pi A B)) →
      Unary d (.term Γ (.lam A B (applyLast Γ i j A B f)) f (.pi A B))
  | lamSub {Γ Δ A B i j t σ} :
      Unary d (.ty Δ A i) → Unary d (.ty (A :: Δ) B j) → Unary d (.has (A :: Δ) t B) →
      Unary d (.map Γ σ Δ) →
      Unary d (.term Γ (.sub Δ (.pi A B) (.lam A B t) σ)
        (.lam (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))
          (.sub (A :: Δ) B t (.lift Γ A σ))) (pull Δ (max i j) (.pi A B) σ))

  | constant {Γ} (s : IIR.Symbol) : Unary d (.ok Γ) → Unary d (.ty [] (d.type s) (d.level s)) →
      Unary d (.has Γ (.const s) (d.localType s))
  | constSub {Γ Δ σ} (s : IIR.Symbol) :
      Unary d (.ok Γ) → Unary d (.map Γ σ Δ) → Unary d (.ty [] (d.type s) (d.level s)) →
      Unary d (.term Γ (.sub Δ (d.localType s) (.const s) σ) (.const s) (d.localType s))
  | compute {i} (r : IIR.Rule) :
      Unary d (.ty [] (d.lawType r) i) →
      Unary d (.has [] (d.lhs r) (d.lawType r)) →
      Unary d (.has [] (d.rhs r) (d.lawType r)) →
      Unary d (.term [] (d.lhs r) (d.rhs r) (d.lawType r))

end GeneralIIR

/-! The endpoints of a displayed judgement are themselves available, with
their full annotations and no choice of a derivation made by the metatheory. -/
namespace GeneralIIR.Unary

variable {d : Display} {Γ Δ : Context} {σ τ : Arr} {t u A : Term}

def left (p : Unary d (.term Γ t u A)) : Unary d (.has Γ t A) := p.trans p.symm
def right (p : Unary d (.term Γ t u A)) : Unary d (.has Γ u A) := p.symm.trans p
def firstMap (p : Unary d (.arrow Γ σ τ Δ)) : Unary d (.map Γ σ Δ) := p.arrowTrans p.arrowSymm
def secondMap (p : Unary d (.arrow Γ σ τ Δ)) : Unary d (.map Γ τ Δ) := p.arrowSymm.arrowTrans p
def firstCtx (p : Unary d (.context Γ Δ)) : Unary d (.ok Γ) := p.contextTrans p.contextSymm
def secondCtx (p : Unary d (.context Γ Δ)) : Unary d (.ok Δ) := p.contextSymm.contextTrans p

def Ends (d : Display) : Cell → Type
  | .context Γ Δ | .arrow Γ _ _ Δ => Unary d (.ok Γ) × Unary d (.ok Δ)
  | .term Γ _ _ _ => Unary d (.ok Γ)

def ends {g : Cell} : Unary d g → Ends d g
  | .empty => ⟨.empty,.empty⟩
  | .extend c a => ⟨.extend c.firstCtx a.left,.extend c.secondCtx (.changeBase c a.right)⟩
  | .contextSymm v => ⟨v.secondCtx,v.firstCtx⟩
  | .contextTrans p q => ⟨p.firstCtx,q.secondCtx⟩
  | .arrowSymm p | .symm p | .unique p | .leftId p | .rightId p | .substId p => let a := ends p; a
  | .arrowTrans p _ | .trans p _ | .convert p _ => let a := ends p; a
  | .changeEnds p q _ => ⟨p.secondCtx,q.secondCtx⟩
  | .changeBase p _ => p.secondCtx
  | .terminal c => ⟨c,.empty⟩
  | .identity c => ⟨c,c⟩
  | .comp _ p q | .assoc p _ q => ⟨(ends q).1,(ends p).2⟩
  | .weaken a => ⟨.extend (ends a) a,ends a⟩
  | .last a => .extend (ends a) a
  | .snoc a q _ => ⟨(ends q).1,.extend (ends a) a.left⟩
  | .first _ p _ | .second _ _ p => let a := ends p; a
  | .snocComp a _ _ q => ⟨(ends q).1,.extend (ends a) a⟩
  | .snocId a => ⟨.extend (ends a) a,.extend (ends a) a⟩
  | .subst _ _ _ p | .substComp _ _ _ p => (ends p).1
  | .univ _ c | .constant _ c _ => c
  | .univSub _ p | .constSub _ _ p _ => (ends p).1
  | .pi p _ | .lam p _ _ | .abbrevCall p _ _ _ _ | .eta p _ _ => let a := ends p; a
  | .piSub _ _ q | .lamSub _ _ _ q => (ends q).1
  | .openPi p _ _ | .openLam p _ _ => .extend (ends p) p.left
  | .compute _ _ _ _ => .empty

def base (t : Unary d (.term Γ t u A)) : Unary d (.ok Γ) := t.ends
def fromCtx (s : Unary d (.arrow Γ σ τ Δ)) : Unary d (.ok Γ) := s.ends.1
def toCtx (s : Unary d (.arrow Γ σ τ Δ)) : Unary d (.ok Δ) := s.ends.2

end GeneralIIR.Unary

/-! Binary application, its full congruence and its computation
are admissible using the unary rules. -/
namespace GeneralIIR.Unary
variable {d : Display} {Γ : Context} {A A' B B' t u f g : Term} {i j : Nat}

def argument (a : Unary d (.ty Γ A i)) (v : Unary d (.has Γ t A)) :
    Unary d (.map Γ (.atArg A t) (A :: Γ)) :=
  .snoc a (.identity a.base) (v.convert (substId a).symm)

def call (a : Unary d (.ty Γ A i)) (b : Unary d (.ty (A :: Γ) B j))
    (h : Unary d (.has Γ f (.pi A B))) (v : Unary d (.has Γ t A)) :
    Unary d (.term Γ (.app A B f t)
      (.sub (A :: Γ) B (applyLast Γ i j A B f) (.atArg A t)) (inst Γ j A B t)) :=
  .abbrevCall a b h v (.subst b.base b (.openPi a b h) (argument a v))

def app (a : Unary d (.term Γ A A' (.U i))) (b : Unary d (.term (A :: Γ) B B' (.U j)))
    (h : Unary d (.term Γ f g (.pi A B))) (v : Unary d (.term Γ t u A)) :
    Unary d (.term Γ (.app A B f t) (.app A' B' g u) (inst Γ j A B t)) :=
  let p := extend a.base a
  let s := snoc a (identity a.base) (v.convert (substId a.left).symm)
  let r := call a.left b.left h.left v.left
  let e := subst p b (openPi a b h) s
  let q := call a.right (.changeBase p b.right) (h.right.convert (pi a b)) (v.right.convert a)
  let k := (subst p (.univ j b.base) b s).convert (.univSub j s.firstMap)
  (r.trans e).trans (q.symm.convert k.symm)

def beta (a : Unary d (.ty Γ A i)) (b : Unary d (.ty (A :: Γ) B j))
    (v : Unary d (.has (A :: Γ) t B)) (x : Unary d (.has Γ u A)) :
    Unary d (.term Γ (.app A B (.lam A B t) u)
      (.sub (A :: Γ) B t (.atArg A u)) (inst Γ j A B u)) :=
  (call a b (.lam a b v) x).trans (.subst b.base b (.openLam a b v) (argument a x))

end GeneralIIR.Unary

/-!
A level is omitted in a displayed word only where the level of its
type can be read from the word itself. The computation below is total
on arbitrary words. Its correctness theorem is for derivations.
-/
namespace GeneralIIR.Grade
variable (d : Display)

mutual
def atWord (v : Nat) : Term → Nat
  | .U i => i + 2
  | .q => v
  | .const s => d.level s
  | .pi A B => max (atWord v A).pred (atWord (atWord v A).pred B).pred + 1
  | .lam A B _ => max (atWord v A).pred (atWord (atWord v A).pred B).pred
  | .app A B _ _ => (atWord (atWord v A).pred B).pred
  | .sub Δ A _ _ => (atWord (current Δ) A).pred
def current : Context → Nat
  | [] => 0
  | A :: Γ => (atWord (current Γ) A).pred
end

def height (Γ : Context) (A : Term) := atWord d (current d Γ) A

def spine : Context → List Nat
  | [] => []
  | A :: Γ => (height d Γ A).pred :: spine Γ

variable {d}
variable {Γ Δ : Context} {A B t : Term} {i j : Nat}

theorem sameHead (h : spine d Γ = spine d Δ) : current d Γ = current d Δ := by
  cases Γ <;> cases Δ <;> simp only [spine, List.cons.injEq,reduceCtorEq] at h
  · rfl
  · exact h.1

theorem across (h : spine d Γ = spine d Δ) (t : Term) :
    height d Γ t = height d Δ t := congrArg (fun v => atWord d v t) (sameHead h)

theorem extendHead (h : height d Γ A = height d Γ B) (t : Term) :
    height d (A :: Γ) t = height d (B :: Γ) t := by
  apply across
  simp only [spine, h]

@[simp] theorem uni : height d Γ (.U i) = i + 2 := rfl
@[simp] theorem var : height d (A :: Γ) .q = (height d Γ A).pred := rfl
@[simp] theorem tag {s} : height d Γ (.const s) = d.level s := rfl
@[simp] theorem sub {σ} : height d Γ (.sub Δ A t σ) = (height d Δ A).pred := rfl
@[simp] theorem change {σ} : height d Γ (pull Δ i A σ) = i + 1 := rfl
@[simp] theorem prod :
    height d Γ (.pi A B) = max (height d Γ A).pred (height d (A :: Γ) B).pred + 1 := rfl
@[simp] theorem lam :
    height d Γ (.lam A B t) = max (height d Γ A).pred (height d (A :: Γ) B).pred := rfl
@[simp] theorem app {u} :
    height d Γ (.app A B t u) = (height d (A :: Γ) B).pred := rfl

def Agreement (d : Display) : Cell → Prop
  | .context Γ Δ => spine d Γ = spine d Δ
  | .arrow .. => True
  | .term Γ t u A =>
      height d Γ t + 1 = height d Γ A ∧ height d Γ u + 1 = height d Γ A

theorem valid {g : Cell} (p : Tree d g) : Agreement d g := by
  induction p <;> simp only [Agreement] at * <;>
    try exact True.intro
  all_goals try simp only [uni, var, tag, sub, change, prod, lam, app, inst, Display.localType, spine,
      Nat.add_right_cancel_iff, Nat.pred_succ] at *
  all_goals try simp only [true_and, and_true] at *
  all_goals try rfl
  case symm h => exact h.symm
  case trans h k => exact ⟨h.1,k.2⟩
  case convert h k => rw [k.2, ←k.1]; exact h
  case last h => rw [h.1]; exact ⟨rfl,rfl⟩
  case second _ _ h => exact h.1
  case substId h => rw [←h.1]; exact ⟨rfl,rfl⟩
  case substComp _ _ _ h => rw [h.1]; rfl
  case beta _ _ _ h => rw [h.1]; exact ⟨rfl,rfl⟩
  case eta _ _ h => exact h.1
  case lamSub _ _ a b => rw [a.1,b.1]; rfl
  case compute a b _ => exact ⟨a.1,b.2⟩
  case extend h b => rw [←across h, ←h, b.1, b.2]
  case contextSymm h => exact h.symm
  case contextTrans h k => exact h.trans k
  case changeBase h b => simp only [←across h]; exact b
  case subst h _ _ b => rw [←across h, b.1, b.2]; exact ⟨rfl,rfl⟩
  case pi a b =>
    simp only [←extendHead (a.1.trans a.2.symm), a.1, a.2, b.1, b.2, Nat.pred_succ, and_self]
  case lam _ a b =>
    simp only [←extendHead (a.1.trans a.2.symm), a.1, a.2, b.1, b.2, Nat.pred_succ]
  case app _ a b _ =>
    simp only [←extendHead (a.1.trans a.2.symm), b.1, b.2, Nat.pred_succ, and_self]

theorem equal {u} (h : Tree d (.term Γ t u A)) :
    height d Γ t = height d Γ u := Nat.add_right_cancel (((valid h).1).trans (valid h).2.symm)

theorem ty (h : Tree d (.ty Γ A i)) : height d Γ A = i + 1 :=
  Nat.add_right_cancel (valid h).1

theorem unique (h : Tree d (.ty Γ A i)) (k : Tree d (.ty Γ A j)) : i = j :=
  Nat.add_right_cancel ((ty h).symm.trans (ty k))

theorem principal (h : Tree d (.has Γ t A)) (k : Tree d (.has Γ t B)) :
    height d Γ A = height d Γ B := ((valid h).1).symm.trans (valid k).1

theorem distinct (h : Tree d (.term Γ (.U i) (.U j) A)) : i = j :=
  by have a := equal h; simp only [uni] at a; exact Nat.add_right_cancel a

end GeneralIIR.Grade

/-!
Every conversion has a type on the correct level. Context equalities
between telescopes respect every entry. These are admissibility results,
with actual trees as outputs.
-/
namespace GeneralIIR.Tree
open Grade
variable {d : Display} {Γ Δ Θ : Context} {A B C t u : Term} {i j : Nat}

def telescope (d : Display) : Context → Context → Type
  | [], [] => Unit
  | A :: Γ, B :: Δ => Tree d (.context Γ Δ) × Tree d (.term Γ A B (.U (height d Γ A).pred))
  | _, _ => Empty

def revTel (p : telescope d Γ Δ) : telescope d Δ Γ := by
  cases Γ <;> cases Δ
  · exact ()
  · exact Empty.elim p
  · exact Empty.elim p
  · exact ⟨p.1.contextSymm, by
      rw [←across (valid p.1), ←equal p.2]
      exact .changeBase p.1 p.2.symm⟩

def joinTel (p : telescope d Γ Δ) (q : telescope d Δ Θ) : telescope d Γ Θ := by
  cases Γ <;> cases Δ <;> cases Θ
  all_goals try exact ()
  all_goals try exact Empty.elim p
  all_goals try exact Empty.elim q
  exact ⟨p.1.contextTrans q.1, p.2.trans (.changeBase p.1.contextSymm (by
    have z := q.2
    rw [← across (valid p.1), ← equal p.2] at z
    exact z))⟩

def Tel (d : Display) : Cell → Type
  | .context Γ Δ => telescope d Γ Δ
  | _ => Unit

def allTel {g : Cell} : Tree d g → Tel d g
  | .empty => ()
  | .extend c a => ⟨c,by rw [Grade.ty a.left]; exact a⟩
  | .contextSymm p => revTel (allTel p)
  | .contextTrans p q => joinTel (allTel p) (allTel q)
  | .arrowSymm _ | .arrowTrans _ _ | .symm _ | .trans _ _ | .changeEnds _ _ _ |
    .changeBase _ _ | .convert _ _ | .terminal _ | .unique _ | .identity _ | .comp _ _ _ |
    .leftId _ | .rightId _ | .assoc _ _ _ | .weaken _ | .last _ | .snoc _ _ _ |
    .first _ _ _ | .second _ _ _ | .snocComp _ _ _ _ | .snocId _ | .subst _ _ _ _ |
    .substId _ | .substComp _ _ _ _ | .univ _ _ | .univSub _ _ | .pi _ _ |
    .piSub _ _ _ | .lam _ _ _ | .app _ _ _ _ | .beta _ _ _ _ | .eta _ _ _ |
    .lamSub _ _ _ _ | .constant _ _ _ | .constSub _ _ _ _ | .compute _ _ _ _ => ()

def components (p : Tree d (.context Γ Δ)) : telescope d Γ Δ := allTel p

def extended (c : Tree d (.context (A :: Γ) Δ)) :
    Σ B : Term, Σ Θ : Context, PLift (Δ = B :: Θ) × Tree d (.context Γ Θ) ×
      Tree d (.term Γ A B (.U (height d Γ A).pred)) := by
  cases Δ with
  | nil => exact Empty.elim (components c)
  | cons B Θ => exact ⟨B,Θ,⟨rfl⟩,components c⟩

def Boundary (d : Display) : Cell → Type
  | .term Γ _ _ A => Σ i, Tree d (.ty Γ A i)
  | _ => Unit

def allTypes {g : Cell} : Tree d g → Boundary d g
  | .symm p => let x := allTypes p; x
  | .trans p _ => let x := allTypes p; x
  | .changeBase c p => let z := allTypes p; ⟨_,.changeBase c z.2⟩
  | .convert _ a => ⟨_,a.right⟩
  | .last a => ⟨_,.action a (.weaken a)⟩
  | .second a s _ => ⟨_,.action a s⟩
  | .subst _ a _ s => ⟨_,.action a.left s.firstMap⟩
  | .substId p => let x := allTypes p; x
  | .substComp a _ s r => ⟨_,.action a (.comp s.fromCtx s r)⟩
  | .univ _ c => ⟨_,.univ _ c⟩
  | .univSub _ s => ⟨_,.univ _ s.fromCtx⟩
  | .pi a _ => ⟨_,.univ _ a.base⟩
  | .piSub _ _ s => ⟨_,.univ _ s.fromCtx⟩
  | .lam a b _ => ⟨_,.pi a.left b.left⟩
  | .app a b _ t => ⟨_,.instantiate a.left b.left t.left⟩
  | .beta a b _ t => ⟨_,.instantiate a b t⟩
  | .eta a b _ => ⟨_,.pi a b⟩
  | .lamSub a b _ s => ⟨_,.action (.pi a b) s⟩
  | .constant _ c a | .constSub _ c _ a => ⟨_,.action a (.terminal c)⟩
  | .compute _ a _ _ => ⟨_,a⟩
  | .empty | .extend _ _ | .contextSymm _ | .contextTrans _ _ |
    .arrowSymm _ | .arrowTrans _ _ | .changeEnds _ _ _ | .terminal _ | .unique _ |
    .identity _ | .comp _ _ _ | .leftId _ | .rightId _ | .assoc _ _ _ | .weaken _ |
    .snoc _ _ _ | .first _ _ _ | .snocComp _ _ _ _ | .snocId _ => ()

def typeExists (p : Tree d (.term Γ t u A)) : Σ i, Tree d (.ty Γ A i) := allTypes p

def typeOf (h : Tree d (.term Γ t u A)) : Tree d (.ty Γ A (height d Γ t)) := by
  obtain ⟨l,a⟩ := typeExists h
  rw [Nat.add_right_cancel (((valid h).1).trans (ty a))]
  exact a

end GeneralIIR.Tree

/-!
Principal endpoint annotations. The type chosen for a word depends only
on the word and the context. The target chosen for a substitution depends
only on the substitution and its source. They need not be correct on
arbitrary untyped syntax. No derivation search is involved.
-/
namespace GeneralIIR.Anchor
open Grade
variable {d : Display} {Γ Δ Γ' Δ' Θ : Context} {A B A' B' t u : Term} {i j : Nat}
  {σ τ : Arr}

def dest (Γ : Context) : Arr → Context
  | .nil => []
  | .id => Γ
  | .p => Γ.tail
  | .comp Δ σ _ => dest Δ σ
  | .snoc A σ _ => A :: dest Γ σ

def guess (d : Display) (Γ : Context) : Term → Term
  | .U i => .U (i+1)
  | .q => match Γ with
    | [] => .U 0
    | A :: Δ => pull Δ (height d Δ A).pred A .p
  | .const s => d.localType s
  | .pi A B => .U (height d Γ (.pi A B)).pred
  | .lam A B _ => .pi A B
  | .app A B _ t => inst Γ (height d (A :: Γ) B).pred A B t
  | .sub Δ A _ σ => pull Δ (height d Δ A).pred A σ

def Reaches (d : Display) (Γ : Context) (σ : Arr) (Δ : Context) :=
  ∀ ⦃Γ'⦄, Tree d (.context Γ Γ') → Tree d (.context (dest Γ' σ) Δ)

def Checks (d : Display) (Γ : Context) (t A : Term) :=
  ∀ ⦃Γ'⦄, Tree d (.context Γ Γ') → Σ i, Tree d (.term Γ (guess d Γ' t) A (.U i))

def Reaches.move (r : Reaches d Γ σ Δ) (a : Tree d (.context Γ Γ'))
    (b : Tree d (.context Δ Δ')) : Reaches d Γ' σ Δ' :=
  fun _ c => (r (a.contextTrans c)).contextTrans b

def Checks.move (h : Checks d Γ t A) (p : Tree d (.context Γ Δ)) :
    Checks d Δ t A := fun _ c => ⟨_, .changeBase p (h (p.contextTrans c)).2⟩

def Checks.adjust (h : Checks d Γ t A) (p : Tree d (.term Γ A B (.U i))) :
    Checks d Γ t B := fun _ c => by
  obtain ⟨j,e⟩ := h c
  cases Grade.unique e.right p.left
  exact ⟨_, .trans e p⟩

def pullEquals (c : Tree d (.context Δ Δ')) (a : Tree d (.term Δ A A' (.U i)))
    (s : Tree d (.arrow Γ σ τ Δ)) :
    Tree d (.term Γ (pull Δ i A σ) (pull Δ' i A' τ) (.U i)) :=
  (.subst c (.univ i c.firstCtx) a s : Tree d _).convert (.univSub i s.firstMap)

def atSub (a : Tree d (.ty Δ A i)) (s : Tree d (.map Γ σ Δ)) :
    Checks d Γ (.sub Δ A t σ) (pull Δ i A σ) := fun _ _ => by
  rw [guess, Grade.ty a]
  exact ⟨_,.action a s⟩

def subBoth (c : Tree d (.context Δ Δ')) (a : Tree d (.term Δ A A' (.U i)))
    (s : Tree d (.arrow Γ σ τ Δ)) :
    Checks d Γ (.sub Δ' A' t τ) (pull Δ i A σ) :=
  (atSub (.changeBase c a.right) (.changeEnds s.fromCtx c s.secondMap)).adjust
    (pullEquals c a s).symm

def atPi (a : Tree d (.ty Γ A i)) (b : Tree d (.ty (A :: Γ) B j)) :
    Checks d Γ (.pi A B) (.U (max i j)) := fun _ c => by
  rw [guess, ←across (valid c), prod, Grade.ty a, Grade.ty b]
  exact ⟨_,.univ _ a.base⟩

def atApp {f} (a : Tree d (.ty Γ A i)) (b : Tree d (.ty (A :: Γ) B j))
    (t₀ : Tree d (.has Γ t A)) : Checks d Γ (.app A B f t) (inst Γ j A B t) :=
    fun _ c => by
  have ext := c.extend a
  rw [guess, ←across (valid ext), Grade.ty b]
  exact ⟨_,(pullEquals ext b (.argument a t₀)).symm⟩

def appBoth {f} (a : Tree d (.term Γ A A' (.U i)))
    (b : Tree d (.term (A :: Γ) B B' (.U j))) (h : Tree d (.term Γ t u A)) :
    Checks d Γ (.app A' B' f u) (inst Γ j A B t) :=
  let c := a.base.extend a
  let e := Tree.snoc a (Tree.identity a.base) (h.convert a.left.actId.symm)
  (atApp a.right (.changeBase c b.right) (h.right.convert a)).adjust (pullEquals c b e).symm

def atQ (a : Tree d (.ty Γ A i)) : Checks d (A :: Γ) .q (pull Γ i A .p) :=
    fun _ c => by
  obtain ⟨B,Δ,⟨rfl⟩,w,e⟩ := c.extended
  rw [Grade.ty a] at e
  rw [guess, ←across (valid w), Grade.ty e.right]
  exact ⟨_,(pullEquals w e (.weaken a)).symm⟩

def atP (_a : Tree d (.ty Γ A i)) : Reaches d (A :: Γ) .p Γ :=
    fun _ c => by
  obtain ⟨B,Δ,⟨rfl⟩,w,_⟩ := c.extended
  exact w.contextSymm

def atPair (a : Tree d (.ty Δ A i)) (r : Reaches d Γ σ Δ) :
    Reaches d Γ (.snoc A σ t) (A :: Δ) :=
  fun _ c => (Tree.extend (r c).contextSymm a).contextSymm

def localSymbol {s} (h : Tree d (.ok Γ)) (a : Tree d (.ty [] (d.type s) (d.level s))) :
    Checks d Γ (.const s) (d.localType s) :=
  fun _ _ => ⟨_, .action a (.terminal h)⟩

end GeneralIIR.Anchor
