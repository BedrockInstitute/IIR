module

public import IIR.Heights.OrdinalDomain

@[expose] public section

set_option autoImplicit false

/-!
# The least witness of each standard length

The least witness is selected for a definable predicate, using the given
model's own induction. Arbitrary subsets of its ordinals need not have
least elements. Here and below, index 0 denotes the first Mahlo ordinal.
-/
namespace MahloDomains.Stages
open SetLogic Formula IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α β γ : D} {i j : Nat}

def First (M : Model D) (w : D) (i : Nat) (α : D) :=
  chain M (Recursive M w) i α ∧ ∀ β, M.mem β α → ¬ chain M (Recursive M w) i β

theorem firstMark (p : chain M (Recursive M w) i α) : Recursive M w α := by
  cases i with
  | zero => exact p
  | succ _ => exact p.1

theorem asOrdinal (p : chain M (Recursive M w) i α) : Origin.Ordinal M α := by
  obtain ⟨_,h,_⟩ := firstMark p
  exact h.1.1

def dCandidate (i : Nat) : Defines .unbounded (n := 1)
    (fun _ M ρ => ∃ U, Root M i (ρ 0) U) := by
  apply Defines.ex
  exact (dRoot i).weaken

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e

theorem First.compare (p : First M w i α) (q : chain M (Recursive M w) i β) :
    M.mem α β ∨ α = β := by
  rcases Origin.compare k e α β (asOrdinal p.1) (asOrdinal q) with h|h|h
  · exact .inl h
  · exact .inr h
  · exact (p.2 _ h q).elim

theorem First.unique (p : First M w i α) (q : First M w i β) : α = β :=
  (p.compare k e q.1).resolve_left (fun h => q.2 _ h p.1)

include o

theorem first (t : ∃ α, chain M (Recursive M w) i α) : ∃ α, First M w i α := by
  have r (z : D) : (∃ U, Root M i z U) ↔ chain M (Recursive M w) i z := by
    constructor
    · rintro ⟨U,u⟩
      exact (readRoot k e o).mp ⟨U,((dRoot i).spec M e (cons U (one z))).mpr u⟩
    intro h
    obtain ⟨U,b⟩ := (readRoot k e o).mpr h
    exact ⟨U,((dRoot i).spec M e (cons U (one z))).mp b⟩
  obtain ⟨α,g,m⟩ := Origin.minimal k e (dCandidate i) Fin.elim0
    ((exists_congr r).mpr t)
  exact ⟨α,(r α).mp g,fun β b a => m _ b ((r β).mpr a)⟩

omit o in
theorem First.next (p : First M w i α) (q : First M w (i+1) β) :
    M.mem α β ∧ ∀ γ, M.mem α γ → M.mem γ β → ¬ Recursive M w γ := by
  have oa := asOrdinal q.1
  obtain ⟨⟨_,δ,d,v⟩,u⟩ := q
  constructor
  · rcases p.compare k e v with h|rfl
    · exact oa.1 _ d _ h
    · exact d
  exact fun γ t g r => u γ g ⟨r,α,t,p.1⟩

theorem First.initial (p : First M w i α) :
    M.mem β α ∧ Recursive M w β ↔ ∃ j, j < i ∧ First M w j β := by
  induction i generalizing α with
  | zero =>
    constructor
    · rintro ⟨l,g⟩
      exact (p.2 _ l g).elim
    · rintro ⟨_,l,_⟩
      exact (Nat.not_lt_zero _ l).elim
  | succ i ih =>
    have h : ∃ γ, chain M (Recursive M w) i γ := by
      obtain ⟨_,z,_,v⟩ := p.1
      exact ⟨z,v⟩
    obtain ⟨γ,t⟩ := first k e o h
    obtain ⟨l,v⟩ := t.next k e p
    constructor
    · rintro ⟨m,r⟩
      rcases Origin.compare k e β γ ((asOrdinal p.1).lower m) (asOrdinal t.1) with b|rfl|b
      · obtain ⟨j,jl,q⟩ := (ih t).mp ⟨b,r⟩
        exact ⟨j,Nat.lt_succ_of_lt jl,q⟩
      · exact ⟨i,Nat.lt_succ_self _,t⟩
      · exact (v _ b m r).elim
    rintro ⟨j,s,q⟩
    refine ⟨?_,firstMark q.1⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ s) with h|rfl
    · exact (asOrdinal p.1).1 γ l β ((ih t).mpr ⟨j,h,q⟩).1
    · exact (q.unique k e t).symm ▸ l

end MahloDomains.Stages

/-!
# Reflecting to iterated limits of marked admissibles

At each fixed depth, the coverage clause is a bounded matrix. Pack a
covering domain and an answer to the original question into a single
answer. Reflection of the package gives both properties in one target.
-/
namespace MahloDomains.Stages
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n i : Nat} {d : D} {A : F (n+2)}
  {ρ : Fin n → D}

def Tier (M : Model D) : Nat → D → Prop
  | 0, a => Marked M a
  | i+1, a => Marked M a ∧ ∀ x, M.mem x a → ∃ b, M.mem b a ∧ M.mem x b ∧ Tier M i b

theorem Tier.base (p : Tier M i d) : Marked M d := by
  cases i with
  | zero => exact p
  | succ _ => exact p.1

def dTier : (i : Nat) → Defines .bounded (n := 1) (fun _ M ρ => Tier M i (ρ 0))
  | 0 => dMarked
  | i+1 => by
    have lift {k : Nat} {v : Val k} (j : Formula.Index v) :
        Defines .bounded (n := k) (fun D M ρ => Tier M i (v D M ρ)) :=
      at1 (P := fun _ M => Tier M i) (dTier i) j
    simp only [Tier]
    repeat' first | apply lift | apply onMarked | formula_step

def Contest (M : Model D) (i : Nat) :=
  ∀ {n} (A : F (n+2)), Matrix A → ∀ ρ, Move.ForAll A M ρ →
    ∃ d, Tier M i d ∧ ∃ m : Members M d ρ,
      Move.ForAll A (onDomain M d) (Slice.down m)

def covers (M : Model D) (i : Nat) :=
  ∀ x, ∃ b, M.mem x b ∧ Tier M i b

theorem Contest.spread (t : Contest M i) : covers M i := by
  intro x
  have d : Move.ForAll (.or (.mem 1 2) (.nmem 1 2)) M (one x) := by
    intro y
    exact ⟨x,Classical.em (M.mem y x)⟩
  obtain ⟨b,p,m,_⟩ := t _ (.either .pos .negated) _ d
  exact ⟨b,m 0,p⟩

def prompt (i : Nat) (A : F (n+2)) : F (n+2) :=
  .and (bex 0 (Sharing.ignore A))
    (bex 0 (.and (.mem 2 0) (ren (fun _ => 0) (dTier i).form)))

theorem promptPure (i : Nat) (h : Matrix A) : Matrix (prompt i A) :=
  .both (.some (h.rename _)) (.some (.both .pos ((dTier i).valid.rename _)))

theorem readPrompt (e : Extensional M) (z x : D) :
    Sat M (cons z (cons x ρ)) (prompt i A) ↔
      (∃ y, M.mem y z ∧ Sat M (cons y (cons x ρ)) A) ∧
      ∃ b, M.mem b z ∧ M.mem x b ∧ Tier M i b := by
  simp only [prompt,Sat,sat_bex,Sharing.ignore,sat_ren,cons_up]
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  exact and_congr_right fun _ => and_congr_right fun _ => (dTier i).spec M e (fun _ => b)

end MahloDomains.Stages

/-!
# Joint reflection of coverage and of the old test

The admissibility of the old target supplies only transitivity here.
Each covering domain can depend on the input in that target.
-/
namespace MahloDomains.Stages
open SetLogic Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n i : Nat} {d : D} {A : F (n+2)} {ρ : Fin n → D}

theorem together (k : KPRules M) (e : Extensional M)
    (v : covers M i) (p : Move.ForAll A M ρ) : Move.ForAll (prompt i A) M ρ := by
  intro x
  obtain ⟨b,t,l⟩ := v x
  obtain ⟨y,m⟩ := p x
  obtain ⟨z,h,g⟩ := k.pair y b
  exact ⟨z,(readPrompt e z x).mpr ⟨⟨y,h,m⟩,b,g,t,l⟩⟩

theorem obtainBoth (e : Extensional M) (p : Marked M d) (h : Matrix A)
    (m : Members M d ρ) (t : Move.ForAll (prompt i A) (onDomain M d) (Slice.down m)) :
    Tier M (i+1) d ∧ Move.ForAll A (onDomain M d) (Slice.down m) := by
  have q := (Parameters.inner p.1.trans (promptPure i h) m).mp t
  refine ⟨⟨p,?_⟩,(Parameters.inner p.1.trans h m).mpr ?_⟩
  · intro x s
    obtain ⟨z,u,r⟩ := q x s
    obtain ⟨b,l,f,g⟩ := ((readPrompt e z x).mp r).2
    exact ⟨b,p.1.trans u l,f,g⟩
  intro x s
  obtain ⟨z,u,r⟩ := q x s
  obtain ⟨y,b,l⟩ := ((readPrompt e z x).mp r).1
  exact ⟨y,p.1.trans u b,l⟩

theorem stronger (k : KPRules M) (e : Extensional M) (i : Nat) (p : Full M) :
    Contest M i := by
  induction i with
  | zero => exact p
  | succ i ih =>
    intro n A h ρ t
    obtain ⟨d,r,m,z⟩ := p (prompt i A) (promptPure i h) ρ (together k e ih.spread t)
    obtain ⟨u,g⟩ := obtainBoth e r h m z
    exact ⟨d,u,m,g⟩

theorem equivalentTarget (k : KPRules M) (e : Extensional M) (i : Nat) :
    Contest M i ↔ Full M := by
  refine ⟨?_,stronger k e i⟩
  intro p n A h ρ t
  obtain ⟨d,l,q⟩ := p A h ρ t
  exact ⟨d,l.base,q⟩

end MahloDomains.Stages

/-!
# Lower admissible ordinals closed to any fixed finite depth

Depth 0 tests admissibility. At depth 1 the lower index must be an
admissible limit of admissibles. Each further step asks for a cofinal
set of predecessors satisfying the previous test.
-/
namespace MahloDomains.Stages
open SetLogic Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {i : Nat} {w α a b : D}

def Degrees (M : Model D) (w : D) : Nat → D → Prop
  | 0, α => ∃ a, Level M w α a
  | i+1, α => (∃ a, Level M w α a) ∧
      ∀ γ, M.mem γ α → ∃ β, M.mem β α ∧ M.mem γ β ∧ Degrees M w i β

def ReflectsAt (M : Model D) (w α a : D) (i : Nat) :=
  ∀ {n} (A : F (n+2)), Matrix A → ∀ ρ, Move.ForAll A (onDomain M a) ρ →
    ∃ β, M.mem β α ∧ Degrees M w i β ∧ ∃ b : {b // M.mem b a}, Level M w β b.val ∧
      ∃ m : Members (onDomain M a) b ρ,
        Move.ForAll A (onDomain (onDomain M a) b) (Slice.down m)

theorem Degrees.base (g : Degrees M w i α) : ∃ a, Level M w α a := by
  cases i with
  | zero => exact g
  | succ _ => exact g.1

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem tiers (i : Nat) (p : Level M w α a) :
    Tier M i a ↔ Degrees M w i α := by
  induction i generalizing α a with
  | zero => exact iff_of_true (marked k e o p) ⟨_,p⟩
  | succ i ih =>
    constructor
    · rintro ⟨_,g⟩
      refine ⟨⟨_,p⟩,?_⟩
      intro γ l
      obtain ⟨b,m,j,v⟩ := g γ ((levelHeight k e o p).1 γ l)
      obtain ⟨β,r,t⟩ := (inner k e o p).mpr ⟨m,v.base⟩
      exact ⟨β,r,((levelHeight k e o t).exact).mpr ⟨j,p.1.1.lower l⟩,(ih t).mp v⟩
    rintro ⟨_,g⟩
    refine ⟨marked k e o p,?_⟩
    intro x l
    obtain ⟨γ,r,c,s,h⟩ := p.1.2.origins e l
    obtain ⟨β,m,j,v⟩ := g γ r
    obtain ⟨b,t⟩ := v.base
    exact ⟨b,(t.1.less k e p.1).mp m,(t.1.2.below k e s j).elim e h,(ih t).mpr v⟩

theorem reflection (i : Nat) (p : Level M w α a) :
    ReflectsAt M w α a i ↔ Reflects M w α a := by
  constructor
  · intro t n A h ρ l
    obtain ⟨β,m,_,g⟩ := t A h ρ l
    exact ⟨β,m,g⟩
  intro t n A h ρ l
  obtain ⟨b,m,g⟩ := stronger ((kp_rules _).mp p.2.2) (ext_domain e p.2.1) i
    ((reflectMarked k e o p).mp t) A h ρ l
  have r : Tier M i b.val := (absolute (dTier i) e p.2.1 (cons b Fin.elim0)).mp m
  obtain ⟨β,v,z⟩ := (inner k e o p).mpr ⟨b.property,r.base⟩
  exact ⟨β,v,(tiers k e o i z).mp r,b,z,g⟩

theorem criteria (i : Nat) :
    Recursive M w α ↔ ∃ a, Level M w α a ∧ ReflectsAt M w α a i :=
  exists_congr fun _ => and_congr_right fun p => (reflection k e o i p).symm

theorem cofinally (i : Nat) (p : Recursive M w α) : Degrees M w (i+1) α := by
  obtain ⟨a,q,g⟩ := p
  have f : Contest (onDomain M a) i := stronger ((kp_rules _).mp q.2.2) (ext_domain e q.2.1) i
    ((reflectMarked k e o q).mp g)
  apply (tiers k e o _ q).mp
  refine ⟨marked k e o q,?_⟩
  intro x h
  obtain ⟨b,m,v⟩ := f.spread ⟨x,h⟩
  exact ⟨b.val,b.property,m,(absolute (dTier i) e q.2.1 (cons b Fin.elim0)).mp v⟩

end MahloDomains.Stages
