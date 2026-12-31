module

public import IIR.Bounds.HeadMeasure

@[expose] public section

set_option autoImplicit false

namespace GeneralIIR.LevelSemantics

section
open IIR Stratification.FiniteBounds

section
/-! Measuring the output binder of data declarations and both open computation laws. -/
def charge : Head → Nat
  | .inl (.fam r) | .inl (.intro r) | .inl (.out r) | .inl (.elim r _)
  | .inr (.out r) | .inr (.elim r _) => r.j+1
  | _ => 0

def nose : GeneralIIR.Term → Nat
  | .const s => charge (.inl s)
  | .lam _ _ t | .app _ _ t _ => nose t
  | _ => 0

theorem onTypes (s : IIR.Symbol) : charge (.inl s) ≤ Builder.finished.display.level s := by
  cases s <;> first | exact Nat.zero_le _ | skip
  all_goals cases ‹IIR.Levels›
  all_goals cases ‹IIR.Shape›
  all_goals first
    | exact Nat.le_max_left _ _
    | exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem onLaws (r : IIR.Rule) : charge (.inr r) ≤ nose (Builder.finished.display.lhs r) := by
  cases r <;> first | exact Nat.zero_le _ | skip
  all_goals cases ‹IIR.Levels›
  all_goals cases ‹IIR.Shape›
  all_goals exact Nat.le_refl _

end

section
/-! The telescope of each constant already exposes every level used by
its semantic law. The test ignores annotations, application arguments, and
the substitution attached to a term. -/
def scan : IIR.Expr → Nat
  | .const s => s.cut - 1
  | .U i => i+1
  | .pi a b => max (scan a) (scan b)
  | .lam t | .app t _ | .sub t _ => scan t
  | .q => 0

def pick : List Bool → IIR.Expr → Nat
  | [], t => scan t
  | false :: p, .pi a _ => pick p a
  | true :: p, .pi _ b => pick p b
  | _, _ => 0

theorem pick_le (p : List Bool) (t : IIR.Expr) : pick p t ≤ scan t := by
  induction p generalizing t with
  | nil => exact Nat.le_refl _
  | cons b l e =>
    cases t <;> cases b <;> simp only [pick,scan,Nat.zero_le]
    · exact Nat.le_trans (e _) (Nat.le_max_left _ _)
    · exact Nat.le_trans (e _) (Nat.le_max_right _ _)

theorem sig_top (r : Levels) : r.top = r.sig := by
  unfold Levels.top Levels.data Levels.sig
  cases r.shape <;> simp <;> omega

theorem along (t : IIR.Expr) (p : List Bool) {n : Nat} (e : n = pick p t) :
    n ≤ scan t := e ▸ pick_le p t

theorem pair (t : IIR.Expr) (p q : List Bool) {i j : Nat}
    (a : i+1 = pick p t) (b : j+1 = pick q t) : max i j+2-1 ≤ scan t := by
  have x := along t p a
  have y := along t q b
  omega

theorem expose (s : Symbol) : s.cut-1 ≤ scan s.type := by
  cases s
  case unit | star | yes | no | bool => exact Nat.le_refl _
  case eq | refl => exact along _ [false] rfl
  case cases => exact along _ [false,true] rfl
  case sigma | pair | fst | snd => exact pair _ [false] [true,false,true] rfl rfl
  case path => exact pair _ [false] [true,true,false,true,true] rfl rfl
  case sig r =>
    rw [Symbol.cut,sig_top]
    rcases r with ⟨_|k,i,j⟩
    · exact along _ [true] rfl
    · exact along _ [true,true] rfl
  case stop r =>
    rcases r with ⟨_|k,i,j⟩
    · exact along _ [true,true] rfl
    · exact along _ [true,true,true,true] rfl
  case arg r =>
    rcases r with ⟨_|k,i,j⟩
    · exact along _ [true,true,true] rfl
    · exact along _ [true,true,true,true] rfl
  case recField r =>
    rcases r with ⟨_|k,i,j⟩
    · exact along _ [true,true,true] rfl
    · exact along _ [true,true,true,true,true] rfl
  case fold r l =>
    rcases r with ⟨_|k,i,j⟩
    · exact pair _ [true,false,false] [true,false,true] rfl rfl
    · exact pair _ [true,true,false,false] [true,true,false,true] rfl rfl
  case fam r | intro r | out r =>
    rcases r with ⟨_|k,i,j⟩
    · exact along _ [true,false] rfl
    · exact along _ [true,true,false] rfl
  case elim r l =>
    rcases r with ⟨_|k,i,j⟩
    · exact pair _ [true,false] [true,true,false,true] rfl rfl
    · exact pair _ [true,true,false] [true,true,true,false,true,true] rfl rfl

theorem ruleExpose (r : Rule) :
    r.cut-1 ≤ max (scan (IIR.Write.run r.law.lhs)) (scan (IIR.Write.run r.law.rhs)) := by
  cases r
  case singleton => exact Nat.le_max_right _ _
  all_goals first | exact Nat.le_max_left _ _ | skip
  all_goals cases ‹Levels›
  all_goals cases ‹Shape›
  all_goals exact Nat.le_max_left _ _

end

section
/-! Account for the upper universe of the declarations. Every premise of
a displayed primitive equation has its own genuine derivation. -/
def needed : Head → Nat
  | .inl s => s.cut
  | .inr r => r.cut

def exposed : Cell → Nat
  | .term _ t u _ => max (scan t.erase) (scan u.erase)
  | _ => 0

def peak : List Head → Nat
  | [] => 0
  | h :: hs => max (needed h) (peak hs)

theorem peakAppend (l k : List Head) : peak (l ++ k) = max (peak l) (peak k) := by
  induction l with
  | nil => exact (Nat.zero_max _).symm
  | cons i l ih => simp only [List.cons_append,peak,ih,Nat.max_assoc]

variable {g : Cell} {h : Nat} {d : Display}

def fits (n : Nat) {g : Cell} (p : Tree d g) : Prop :=
  annotation p ≤ n → peak (heads p) ≤ n+1 ∧ exposed g ≤ n ∧ endLevels g ≤ n

theorem ruleBound (r : Rule) (h : Nat) (a : scan (Write.run r.law.lhs) ≤ h)
    (b : scan (Write.run r.law.rhs) ≤ h) : r.cut ≤ h+1 := by
  have c := Nat.le_trans (ruleExpose r) (Nat.max_le.mpr ⟨a,b⟩)
  omega

set_option maxHeartbeats 1000000 in
theorem telescope (m : Matches d) (n : Nat) (p : Tree d g) : fits n p := by
  induction p <;>
    simp_all only [fits,annotation,heads,peakAppend,peak,needed,exposed,
      endLevels,Cell.ok,Cell.map,Cell.has,Cell.ty,applyLast,pull,GeneralIIR.Term.erase,
      term,context,scan,m.declaration,m.source,m.target,Nat.max_le,Nat.zero_le,and_true,true_and] <;>
    try grind only [expose]
  case compute r _ _ _ p q s =>
    have b := ruleBound r n
    grind only

theorem seenHead (p : Tree d g) (m : Matches d) (t : annotation p ≤ h) {u : Head}
    (a : u ∈ heads p) : needed u ≤ h+1 := by
  suffices q : ∀ (l : List Head), u ∈ l → needed u ≤ peak l from
    Nat.le_trans (q _ a) ((telescope m h p) t).1
  intro l r
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp r with rfl|w
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih w) (Nat.le_max_right _ _)

end

end

section
/-! Interpret the given decorated tree with the exact local cutoff,
retaining arbitrary marked-level constraints on that very tree. -/
open IIR Stratification.FiniteBounds IIR.Space
variable {d : Display} {F : Nat → Prop} {n : Nat} {A : Type} {V : Space A}
variable {Γ Δ : GeneralIIR.Context} {σ : GeneralIIR.Arr}

theorem ownLevel (m : Matches d) {i : Nat} {a b : GeneralIIR.Term}
    (p : Tree d (.term Γ a b (.U i))) (h : annotation p ≤ n) : i ≤ n := by
  have t := ((telescope m n p) h).2.2
  simp only [endLevels,term,Nat.max_le] at t
  exact t.1.2

theorem atSymbol (m : Matches d) (w : Thin.Laws F V (n+1)) (s : Symbol) (e : Covers F [.inl s])
    (b : s.cut ≤ n+1) :
    V.trueAt (Cell.has Γ (.const s) (d.localType s)).erase := by
  change V.trueAt (.tm _ (.const s) (.const s) (d.localType s).erase)
  rw [Display.localType,erase_pull,m.declaration]
  apply Space.unit
  intro x y _
  have z : V.Env [] V.zero V.zero := by rw [Space.Env]; exact ⟨rfl,rfl⟩
  have q := (w.symbols s (permitted e) b []).1 z
  change V.has (V.eval (s.type.sub .nil) x) (V.eval (.const s) x) (V.eval (.const s) y)
  rw [Language.subAt V.exactApp _ (Language.nil _ _),Language.decl,Language.decl]
  rw [Language.decl] at q
  exact q

theorem atLaw (m : Matches d) (w : Thin.Laws F V (n+1)) (r : Rule) (e : Covers F [.inr r])
    (b : r.cut ≤ n+1) :
    V.trueAt (Cell.term [] (d.lhs r) (d.rhs r) (d.lawType r)).erase := by
  change V.trueAt (.tm [] (d.lhs r).erase (d.rhs r).erase (d.lawType r).erase)
  rw [m.source,m.target,m.result]
  exact w.equations r (paid e) b []

/-! The same tree induction serves all four height conventions.
A predicate on declaration and equation heads isolates the local constraints.
At the bottom cell a declaration needs the interpretation of its type,
so the constant case has to keep the induction hypothesis for formation. -/
def Licensed (P : Head → Prop) (l : List Head) := ∀ h ∈ l, P h

variable {P : Head → Prop} {l r : List Head}

theorem Licensed.left (h : Licensed P (l ++ r)) : Licensed P l :=
  fun x e => h x (List.mem_append_left r e)

theorem Licensed.right (h : Licensed P (l ++ r)) : Licensed P r :=
  fun x e => h x (List.mem_append_right l e)

theorem Licensed.single {x : Head} (h : Licensed P [x]) : P x :=
  h x (List.mem_cons_self ..)

structure LocalRules (d : Display) (P : Head → Prop) (V : Space A) (n : Nat) : Prop where
  levels : ∀ i, i+1 ≤ n+1 → V.Q (V.univ (i+1)) (V.univ i) (V.univ i)
  products : ∀ i j, max i j ≤ n+1 → V.PiForm i j
  functions : ∀ i, i ≤ n+1 → V.PiIntro i
  symbol : ∀ {Γ} (s : Symbol), P (.inl s) → s.cut ≤ n+1 →
    V.trueAt (Cell.ty [] (d.type s) (d.level s)).erase →
    V.trueAt (Cell.has Γ (.const s) (d.localType s)).erase
  equation : ∀ r : Rule, P (.inr r) → r.cut ≤ n+1 →
    V.trueAt (Cell.term [] (d.lhs r) (d.rhs r) (d.lawType r)).erase

theorem LocalRules.substitution (w : LocalRules d P V n) (s : Symbol)
    (e : P (.inl s)) (b : s.cut ≤ n+1)
    (a : V.trueAt (Cell.map Γ σ Δ).erase)
    (f : V.trueAt (Cell.ty [] (d.type s) (d.level s)).erase) :
    V.trueAt (Cell.term Γ (.sub Δ (d.localType s) (.const s) σ)
      (.const s) (d.localType s)).erase := by
  apply Space.same_value (w.symbol (Γ := Γ) s e b f)
  intro r h
  obtain ⟨_,_,g,_⟩ := a h
  change V.eval (IIR.Expr.sub (.const s) σ.erase) r = V.eval (.const s) r
  rw [Language.subAt V.exactApp _ g,Language.decl,Language.decl]

theorem LocalRules.sound (m : Matches d) (w : LocalRules d P V n)
    {g : Cell} (p : Tree d g) (e : Licensed P (heads p))
    (hb : annotation p ≤ n) : V.trueAt g.erase := by
  induction p with
  | empty =>
    exact rfl
  | extend _ _ p q =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left hb.2.1
    have q := q e.right hb.2.2.1
    exact Space.longer p q
  | contextSymm _ p =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e hb.2.1
    exact Eq.symm p
  | contextTrans _ _ p q =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left hb.2.1
    have q := q e.right hb.2.2.1
    exact Eq.trans p q
  | arrowSymm _ p =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e hb.2.1
    exact Space.sends_rev p
  | arrowTrans _ _ p q =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left hb.2.1
    have q := q e.right hb.2.2.1
    exact Space.sends_chain p q
  | symm _ p =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e hb.2.1
    exact Space.Equal.reverse p
  | trans _ _ p q =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left hb.2.1
    have q := q e.right hb.2.2.1
    exact Space.Equal.trans p q
  | changeEnds _ _ _ p q r =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left.left hb.2.1
    have q := q e.left.right hb.2.2.1
    have r := r e.right hb.2.2.2.1
    exact Space.change_sub p q r
  | changeBase _ _ p q =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left hb.2.1
    have q := q e.right hb.2.2.1
    exact Space.change_ctx p q
  | convert _ _ p q =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left hb.2.1
    have q := q e.right hb.2.2.1
    exact Space.convert p q
  | terminal _ _ =>
    exact V.terminal _
  | unique _ p =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e hb.2.1
    exact Space.unique p
  | identity _ _ =>
    exact V.id _
  | comp _ _ _ _ q r =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have q := q e.left.right hb.2.2.1
    have r := r e.right hb.2.2.2.1
    exact Space.comp q r
  | leftId _ p =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e hb.2.1
    exact Space.leftId p
  | rightId _ p =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e hb.2.1
    exact Space.rightId p
  | assoc _ _ _ p q r =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left.left hb.2.1
    have q := q e.left.right hb.2.2.1
    have r := r e.right hb.2.2.2.1
    exact Space.assoc p q r
  | weaken _ _ =>
    exact V.projection _ _
  | last _ _ =>
    exact V.latest _ _
  | snoc _ _ _ p q r =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left.left hb.2.1
    have q := q e.left.right hb.2.2.1
    have r := r e.right hb.2.2.2.1
    exact Space.snoc (Space.Equal.left p) q r
  | first _ _ _ _ q r =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have q := q e.left.right hb.2.2.1
    have r := r e.right hb.2.2.2.1
    exact Space.takeFirst q r
  | second _ _ _ _ q r =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have q := q e.left.right hb.2.2.1
    have r := r e.right hb.2.2.2.1
    exact Space.takeLast q r
  | snocComp _ _ _ _ p q r s =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left.left.left hb.2.1
    have q := q e.left.left.right hb.2.2.1
    have r := r e.left.right hb.2.2.2.1
    have s := s e.right hb.2.2.2.2.1
    exact Space.snocComp p q r s
  | snocId _ _ =>
    exact V.snocId _ _
  | subst _ _ _ _ _ _ r s =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have r := r e.left.right hb.2.2.2.1
    have s := s e.right hb.2.2.2.2.1
    exact Space.replace r s
  | substId _ p =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e hb.2.1
    exact Space.substId p
  | substComp _ _ _ _ _ q r s =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have q := q e.left.left.right hb.2.2.1
    have r := r e.left.right hb.2.2.2.1
    have s := s e.right hb.2.2.2.2.1
    exact Space.substComp q r s
  | univ i _ _ =>
    simp only [annotation,endLevels,term,Nat.max_le] at hb
    exact university (w.levels i (by omega))
  | univSub i _ p =>
    rw [heads] at e
    rw [annotation] at hb
    have h := (Nat.max_le.mp hb)
    have l := h.1
    simp only [endLevels,term,Nat.max_le] at l
    exact Space.univSub (w.levels i (by omega)) (p e (Nat.max_le.mp h.2).1)
  | @pi _ _ _ _ _ i j z z' p q =>
    rw [heads] at e
    simp only [annotation,Nat.max_le] at hb
    have t := ownLevel m z hb.2.1
    have u := ownLevel m z' hb.2.2.1
    exact form (w.products i j (by omega)) (p e.left hb.2.1) (q e.right hb.2.2.1)
  | @piSub _ _ _ _ i j _ z z' _ p q r =>
    rw [heads] at e
    simp only [annotation,Nat.max_le] at hb
    have t := ownLevel m z hb.2.1
    have u := ownLevel m z' hb.2.2.1
    exact Space.piSub (w.products i j (by omega)) (p e.left.left hb.2.1)
      (q e.left.right hb.2.2.1) (r e.right hb.2.2.2.1)
  | @lam _ _ _ _ _ i j _ _ z z' _ p q r =>
    rw [heads] at e
    simp only [annotation,Nat.max_le] at hb
    have t := ownLevel m z hb.2.1
    have u := ownLevel m z' hb.2.2.1
    exact Space.abstract (w.products i j (by omega)) (w.functions _ (by omega))
      (Space.Equal.left (p e.left.left hb.2.1)) (Space.Equal.left (q e.left.right hb.2.2.1))
      (r e.right hb.2.2.2.1)
  | app _ _ _ _ _ _ r s =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have r := r e.left.right hb.2.2.2.1
    have s := s e.right hb.2.2.2.2.1
    exact Space.application r s
  | beta _ _ _ _ p _ r s =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have p := p e.left.left.left hb.2.1
    have r := r e.left.right hb.2.2.2.1
    have s := s e.right hb.2.2.2.2.1
    exact Space.beta p r s
  | eta _ _ _ _ _ r =>
    simp only [annotation,Nat.max_le] at hb
    rw [heads] at e
    have r := r e.right hb.2.2.2.1
    exact Space.eta r
  | @lamSub _ _ _ _ i j _ _ z z' _ _ p q r s =>
    rw [heads] at e
    simp only [annotation,Nat.max_le] at hb
    have t := ownLevel m z hb.2.1
    have u := ownLevel m z' hb.2.2.1
    exact Space.lamSub (Space.abstract (w.products i j (by omega)) (w.functions _ (by omega))
      (p e.left.left.left hb.2.1) (q e.left.left.right hb.2.2.1) (r e.left.right hb.2.2.2.1))
      (s e.right hb.2.2.2.2.1)
  | constant j _ _ _ q =>
    rw [heads] at e
    simp only [annotation,Nat.max_le] at hb
    have h := (telescope m n _ hb.2.2.1).2.1
    simp only [exposed,m.declaration,Nat.max_self] at h
    have t := expose j
    exact w.symbol j e.left.left.single (by omega) (q e.right hb.2.2.1)
  | constSub j _ _ _ _ q r =>
    rw [heads] at e
    simp only [annotation,Nat.max_le] at hb
    have h := (telescope m n _ hb.2.2.2.1).2.1
    simp only [exposed,m.declaration,Nat.max_self] at h
    have t := expose j
    exact w.substitution j e.left.left.left.single (by omega) (q e.left.right hb.2.2.1)
      (r e.right hb.2.2.2.1)
  | compute j _ _ _ _ _ _ =>
    rw [heads] at e
    simp only [annotation,Nat.max_le] at hb
    have a := (telescope m n _ hb.2.2.1).2.1
    have b := (telescope m n _ hb.2.2.2.1).2.1
    simp only [exposed,m.source,m.target,Nat.max_self] at a b
    exact w.equation j e.left.left.left.single (ruleBound j _ a b)

theorem preciseAt (m : Matches d) (w : Thin.Laws F V (n+1)) {g : Cell} (p : Tree d g)
    (e : Covers F (heads p)) (hb : annotation p ≤ n) : V.trueAt g.erase := by
  let rules : LocalRules d (fun x => Covers F [x]) V n :=
    ⟨w.levels, w.products, w.functions,
      fun s cost bound _ => atSymbol m w s cost bound, atLaw m w⟩
  apply rules.sound m p _ hb
  intro x hx y hy
  rw [List.mem_singleton] at hy
  subst y
  exact e x hx

end

end GeneralIIR.LevelSemantics
