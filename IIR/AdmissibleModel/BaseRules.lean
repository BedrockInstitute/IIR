module

public import IIR.AdmissibleModel.ExtraLevels

@[expose] public section

set_option autoImplicit false

namespace GeneralIIR.Bottom

section
/-! At height two and without an active data layer, the argument
universe for signatures is always the zeroth one. This interface
charges no high carrier to the caller. The remaining two declarations
will be interpreted on an empty family. -/
open IIR Stratification.FiniteBounds LevelSemantics Tight

def Keep : Symbol → Prop
  | .fam r | .out r => r.data = 0
  | _ => True

structure Certified {A : Type} (V : Space A) : Prop where
  symbols : ∀ s, ¬ ordinaryHead (.inl s) → accessible 3 (.inl s) →
    ZeroCost (.inl s) → Keep s → V.Equal [] (.const s) (.const s) s.type
  laws : ∀ r, ¬ ordinaryHead (.inr r) → accessible 3 (.inr r) →
    ZeroCost (.inr r) → V.trueAt (r.law.goal [])

theorem small {r : Levels} (h : r.top + 2 ≤ 3) :
    r.i = 0 ∧ r.j ≤ 1 ∧ r.data ≤ 1 := by
  rcases r with ⟨_|k,i,j⟩ <;>
    simp only [Levels.top,Levels.data,Levels.sig] at h ⊢ <;> omega

theorem signature {r : Levels} (h : accessible 3 (.inl (.sig r))) :
    r.i = 0 ∧ r.j ≤ 1 ∧ r.data ≤ 1 :=
  small (Or.resolve_left h (id : ¬ False))

theorem fold {r : Levels} {l : Nat} (h : accessible 3 (.inl (.fold r l))) :
    r.i = 0 ∧ r.j ≤ 1 ∧ r.data ≤ 1 ∧ l ≤ 1 := by
  have p := Or.resolve_left h (id : ¬ False)
  change max r.top l + 2 ≤ 3 at p
  obtain ⟨u,v,w⟩ := small (r := r) (by omega)
  exact ⟨u,v,w,by omega⟩

end

section
open IIR IIR.Table GeneralIIR.Joint SetLogic SetLogic.PR

/-! A replacement only for the two residual heads. The identity type of
the two different booleans is empty in every legal table. A constant
program inhabits each declared product once the displayed type has
been interpreted. -/
noncomputable section

def voidCode {A : Type} (m : Machine A) := Table.path m (two m) m.zero (m.succ m.zero)

def four {A : Type} (m : Machine A) (x : A) := m.k₁ (m.k₁ (m.k₁ (m.k₁ x)))

def revised {A : Type} (m : Machine A) : Symbol → A
  | .fam ⟨.indexed 1,_,_⟩ => four m (voidCode m)
  | .out ⟨.indexed 1,_,_⟩ => four m (m.k₁ m.zero)
  | u => Realize.code m u

variable {D : Type} {M : Model D} {w : D}
  {m : Machine (Digits M w)} {p : Rules (Digits M w)} {T : (Digits M w) → Prop}
  {n : Nat} {x y z k : Digits M w}

theorem existsCode (h : Table.Checks m p n T) : Has m T (voidCode m) := by
  have a := h.closed.bit
  apply h.closed.path a
  · rw [h.origin.correct.bit a]
    exact ⟨rfl,.inl rfl⟩
  rw [h.origin.correct.bit a]
  exact ⟨rfl,.inr rfl⟩

theorem vacant (h : Table.Checks m p n T) (u : Q m T (voidCode m) x y) : False := by
  have j := (h.origin.correct.identity _ _ _ (existsCode h)).2.2.2
  change Q m T (voidCode m) = _ at j
  rw [j] at u
  have e := u.1
  rw [h.origin.correct.bit h.closed.bit] at e
  exact m.nonzero _ e.1.symm

variable (s : Spine m p (n+2) T) (e : m.Exact)

abbrev variant := s.world e (revised m)
def Supplies (a : Expr) (r u : Digits M w) :=
  ∀ k, (variant s e).eval a r = some k → Has m T k → Q m T k u u

theorem giveLevel (r : Digits M w) : Supplies s e (.U 1) r (voidCode m) := by
  intro k g _
  rw [Language.level] at g
  obtain rfl := Option.some.inj g
  obtain ⟨_,u,_,v⟩ := s.lower 1 (by omega)
  change Q m T (tower m 1) _ _
  rw [v]
  exact ⟨existsCode u.checks,existsCode u.checks,rfl⟩

variable {a b : Expr} {r u : Digits M w}

theorem givePi (v : ∀ i, Supplies s e b (m.pair r i) u) :
    Supplies s e (.pi a b) r (m.k₁ u) := by
  intro k g z
  let V := variant s e
  rw [Language.prod V.exactApp] at g
  cases h : V.eval a r with
  | none => rw [h] at g; contradiction
  | some i =>
    rw [h] at g
    have eq : arrow m i (m.curry (V.compile b) r) = k := Option.some.inj g
    subst k
    obtain ⟨w,t⟩ := s.checks.origin.correct.product _ _ z
    rw [t]
    intro x y l
    obtain ⟨j,_,d,_,v₀⟩ := w.2 _ _ l
    refine ⟨u,u,m.kxy ..,m.kxy ..,j,d,?_⟩
    rw [e.curried] at d
    exact v x j d v₀.1

theorem giveEmpty (v : ∀ d, (variant s e).eval a r = some d → d = voidCode m) :
    Supplies s e (.pi a b) r u := by
  intro k g z
  let V := variant s e
  rw [Language.prod V.exactApp] at g
  cases q : V.eval a r with
  | none => rw [q] at g; contradiction
  | some i =>
    rw [q] at g
    have eq : arrow m i (m.curry (V.compile b) r) = k := Option.some.inj g
    subst k
    rw [(s.checks.origin.correct.product _ _ z).2]
    intro x y l
    rw [v _ q] at l
    exact (vacant s.checks l).elim

end

/-! The four binders of the residual indexed declarations. The type
formation premise of each use is enough, including under conversion. -/
noncomputable section

theorem rolled {A : Type} {V : Space A} {a b : Expr} {r u : A}
    (t : V.eval (.app a b) r = some u) :
    ∃ j k, V.eval a r = some j ∧ V.eval b r = some k ∧ V.ap j k = some u := by
  rw [Language.app V.exactApp] at t
  cases h : V.eval a r <;> cases g : V.eval b r <;>
    simp only [h,g,Machine.call,Option.bind_some,Option.bind_none] at t <;> try contradiction
  exact ⟨_,_,rfl,rfl,t⟩

variable {D : Type} {M : Model D} {w : D}
  {m : Machine (Digits M w)} {p : Rules (Digits M w)} {T : (Digits M w) → Prop}
  {n : Nat} {x y z k : Digits M w}
variable (s : Spine m p (n+2) T) (e : m.Exact)

theorem returnVoid {a b c d : Expr} {i j : Nat}
    (t : (variant s e).eval
      (((Expr.app (.const (.fam ⟨.indexed 1,i,j⟩)) a).app b).app c |>.app d) k = some x) :
    x = voidCode m := by
  obtain ⟨t₃,_,r₃,_,d₃⟩ := rolled t
  obtain ⟨t₂,_,r₂,_,d₂⟩ := rolled r₃
  obtain ⟨t₁,_,r₁,_,d₁⟩ := rolled r₂
  obtain ⟨t₀,_,r₀,_,d₀⟩ := rolled r₁
  rw [Language.decl] at r₀
  obtain rfl := Option.some.inj r₀
  change m.ap (four m (voidCode m)) _ = _ at d₀
  rw [four,m.kxy] at d₀
  obtain rfl := Option.some.inj d₀
  change m.ap _ _ = _ at d₁ d₂ d₃
  rw [m.kxy] at d₁
  obtain rfl := Option.some.inj d₁
  rw [m.kxy] at d₂
  obtain rfl := Option.some.inj d₂
  rw [m.kxy] at d₃
  exact (Option.some.inj d₃).symm

def Claims {A : Type} (V : Space A) (u : Symbol) : Prop :=
  V.Equal [] (.const u) (.const u) u.type

theorem usePremise (u : Symbol) {l : Nat}
    (h : (variant s e).Equal [] u.type u.type (.U l))
    (g : Supplies s e u.type m.zero (revised m u)) : Claims (variant s e) u := by
  have t := h.1 (r := m.zero) (s := m.zero) ⟨rfl,rfl⟩
  rw [Language.level] at t
  obtain ⟨k,t,x,y,a,b,r⟩ := t
  obtain rfl := Option.some.inj t
  obtain ⟨_,_,h',v⟩ := s.lower l ((s.checks.below _).mp (s.checks.clean r))
  change Q m T (tower m l) x y at r
  rw [v] at r
  apply Space.unit
  rintro _ _ ⟨rfl,rfl⟩
  rw [Language.decl]
  exact ⟨_,a,_,_,rfl,rfl,g _ a (h'.grows r.1)⟩

theorem family {j l : Nat}
    (h : (variant s e).Equal [] (Symbol.fam ⟨.indexed 1,0,j⟩).type
      (Symbol.fam ⟨.indexed 1,0,j⟩).type (.U l)) :
    Claims (variant s e) (.fam ⟨.indexed 1,0,j⟩) := by
  apply usePremise s e _ h
  repeat' (apply givePi; intro)
  exact giveLevel s e _

theorem decoder {i j l : Nat}
    (h : (variant s e).Equal [] (Symbol.out ⟨.indexed 1,i,j⟩).type
      (Symbol.out ⟨.indexed 1,i,j⟩).type (.U l)) :
    Claims (variant s e) (.out ⟨.indexed 1,i,j⟩) := by
  apply usePremise s e _ h
  iterate 4 (apply givePi; intro)
  apply giveEmpty
  intro _ t
  exact returnVoid s e t

end

end

section
/-! Instantiate the common soundness induction at height two.
Here declarations are validated only at actual uses. In the two
residual declarations the proof of formation controls the Pi codes
needed for the empty interpretation. -/
open IIR Stratification.FiniteBounds IIR.Space GeneralIIR.LevelSemantics
variable {d : Display} {j : Nat} {A : Type} {V : Space A}

structure Kernel (V : Space A) (j : Nat) : Prop where
  levels : ∀ i, i+1 ≤ j+1 → V.Q (V.univ (i+1)) (V.univ i) (V.univ i)
  products : ∀ i k, max i k ≤ j+1 → V.PiForm i k
  functions : ∀ i, i ≤ j+1 → V.PiIntro i
  symbols : ∀ s : Symbol, accessible 3 (.inl s) → Tight.ZeroCost (.inl s) → s.cut ≤ j+1 →
    ∀ i, V.Equal [] s.type s.type (.U i) → V.Equal [] (.const s) (.const s) s.type
  equations : ∀ r : Rule, accessible 3 (.inr r) → Tight.ZeroCost (.inr r) → r.cut ≤ j+1 →
    V.trueAt (r.law.goal [])

variable {Γ Δ : GeneralIIR.Context} {σ : GeneralIIR.Arr}

theorem atSymbolUnder (m : Matches d) (w : Kernel V j) (s : Symbol) (e : Within (fun _ => False) 3 [.inl s])
    (b : s.cut ≤ j+1) (z₀ : Tight.ZeroCost (.inl s))
    (k : V.trueAt (Cell.ty [] (d.type s) (d.level s)).erase) :
    V.trueAt (Cell.has Γ (.const s) (d.localType s)).erase := by
  change V.trueAt (.tm _ (.const s) (.const s) (d.localType s).erase)
  rw [Display.localType,erase_pull,m.declaration]
  apply Space.unit
  intro x y _
  have z : V.Env [] V.zero V.zero := by rw [Space.Env]; exact ⟨rfl,rfl⟩
  change V.Equal [] (d.type s).erase (d.type s).erase (.U (d.level s)) at k
  rw [m.declaration] at k
  have q := (w.symbols s e.one z₀ b _ k).1 z
  change V.has (V.eval (s.type.sub .nil) x) (V.eval (.const s) x) (V.eval (.const s) y)
  rw [Language.subAt V.exactApp _ (Language.nil _ _),Language.decl,Language.decl]
  rw [Language.decl] at q
  exact q

theorem atLawUnder (m : Matches d) (w : Kernel V j) (r : Rule) (e : Within (fun _ => False) 3 [.inr r])
    (b : r.cut ≤ j+1) (z₀ : Tight.ZeroCost (.inr r)) :
    V.trueAt (Cell.term [] (d.lhs r) (d.rhs r) (d.lawType r)).erase := by
  change V.trueAt (.tm [] (d.lhs r).erase (d.rhs r).erase (d.lawType r).erase)
  rw [m.source,m.target,m.result]
  exact w.equations r e.one z₀ b

theorem localAt (m : Matches d) (w : Kernel V j) {g : Cell} (p : Tree d g)
    (e : Within (fun _ => False) 3 (heads p)) (hb : annotation p ≤ j) : V.trueAt g.erase := by
  let P := fun x => Within (fun _ => False) 3 [x] ∧ Tight.ZeroCost x
  let rules : LocalRules d P V j :=
    ⟨w.levels, w.products, w.functions,
      fun s h b => atSymbolUnder m w s h.1 b h.2,
      fun r h b => atLawUnder m w r h.1 b h.2⟩
  have free := Tight.freeTwo m p e (fun _ => id)
  exact rules.sound m p (fun x hx => ⟨e.single x hx, free x hx⟩) hb

end

section
/-! Exact preservation of the program computed by the compiler on all
expressions free of the two overridden symbols. The statement includes
explicit substitutions and programs below lambda. -/
open IIR

def cleanHead : Symbol → Bool
  | .fam ⟨.indexed 1,_,_⟩ | .out ⟨.indexed 1,_,_⟩ => false
  | _ => true

mutual
  def cleanExp : Expr → Bool
    | .U _ | .q => true
    | .const s => cleanHead s
    | .pi a b | .app a b => cleanExp a && cleanExp b
    | .lam t => cleanExp t
    | .sub a σ => cleanExp a && cleanSub σ
  def cleanSub : IIR.Sub → Bool
    | .id | .nil | .p => true
    | .comp σ τ => cleanSub σ && cleanSub τ
    | .snoc σ t => cleanSub σ && cleanExp t
end

variable {A : Type} (m : Machine A)
def altered : IIR.Language A := { Realize.language m with sym := revised m }

theorem common (s : Symbol) (h : cleanHead s = true) :
    revised m s = Realize.code m s := by
  cases s <;> try rfl
  all_goals
    rename_i r
    rcases r with ⟨_|(_|_|_),i,j⟩ <;> first | rfl | contradiction

mutual
  theorem compExp (t : Expr) (h : cleanExp t = true) :
      (altered m).compile t = (Realize.language m).compile t := by
    cases t with
    | U _ | q => rfl
    | const s => exact congrArg m.k₁ (common _ _ h)
    | pi a b =>
      obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [Language.compile,Language.compile,compExp a u,compExp b v]
      rfl
    | app a b =>
      obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [Language.compile,Language.compile,compExp a u,compExp b v]
      rfl
    | lam a =>
      rw [Language.compile,Language.compile,compExp a h]
      rfl
    | sub t σ =>
      obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [Language.compile,Language.compile,compExp t u,compSub σ v]
      rfl

  theorem compSub (σ : IIR.Sub) (h : cleanSub σ = true) :
      (altered m).compileSub σ = (Realize.language m).compileSub σ := by
    cases σ with
    | nil | id | p => rfl
    | comp σ τ =>
      obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [Language.compileSub,Language.compileSub,compSub σ u,compSub τ v]
      rfl
    | snoc σ t =>
      obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
      rw [Language.compileSub,Language.compileSub,compSub σ u,compExp t v]
      rfl
end
theorem eval (t : Expr) (h : cleanExp t = true) (r : A) :
    (altered m).eval t r = (Realize.language m).eval t r :=
  congrArg (fun f => m.ap f r) (compExp _ _ h)

end

section
/-! Every permitted law and the declarations retained from the
original model are compiled using only unmodified symbols. -/
open IIR Stratification.FiniteBounds Tight

theorem asShape {r : Levels} (v : r.data = 0) : r.shape = .plain ∨ r.shape = .indexed 0 := by
  rcases r with ⟨_|k,i,j⟩
  · exact .inl rfl
  change max i k = 0 at v
  have : k = 0 := by omega
  exact .inr (by rw [this])

def Retained (s : Symbol) := cleanHead s = true ∧ cleanExp s.type = true
def Untouched (r : Rule) :=
  cleanExp (Write.run r.law.lhs) = true ∧
  cleanExp (Write.run r.law.rhs) = true ∧
  cleanExp (Write.run r.law.ty) = true

set_option maxHeartbeats 800000 in
theorem retained (s : Symbol) (z : ZeroCost (.inl s)) (v : Keep s) : Retained s := by
  cases s <;> first | exact ⟨rfl,rfl⟩ | skip
  case sig r | stop r | arg r | recField r | fold r _ =>
    rcases r with ⟨_|_,_,_⟩ <;> exact ⟨rfl,rfl⟩
  case fam r | out r =>
    have b := asShape (r := r) v
    rcases r with ⟨s,_,_⟩
    change s = _ ∨ s = _ at b
    rcases b with rfl|rfl <;> exact ⟨rfl,rfl⟩
  case intro r | elim r _ =>
    have b : r.data = 0 := by first | exact z.1 | exact z.1.1
    have e := asShape b
    rcases r with ⟨s,_,_⟩
    change s = _ ∨ s = _ at e
    rcases e with rfl|rfl <;> exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem untouched (r : Rule) (z : ZeroCost (.inr r)) : Untouched r := by
  cases r <;> first | exact ⟨rfl,rfl,rfl⟩ | skip
  case boolean _ v => cases v <;> exact ⟨rfl,rfl,rfl⟩
  case stop r _ | arg r _ | recField r _ =>
    rcases r with ⟨_|_,_,_⟩ <;> exact ⟨rfl,rfl,rfl⟩
  case out r | elim r _ =>
    have b : r.data = 0 := by first | exact z.1 | exact z.1.1
    have e := asShape b
    rcases r with ⟨s,_,_⟩
    change s = _ ∨ s = _ at e
    rcases e with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

end

end GeneralIIR.Bottom
