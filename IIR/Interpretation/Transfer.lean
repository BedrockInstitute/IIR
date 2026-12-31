module

public import IIR.Interpretation.Certificates

@[expose] public section

set_option autoImplicit false

namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}

section
/-! The closed goal is unchanged. The suffix length can depend on the
derivation, but all nonzero reflection costs remain charged to its distinct
data levels. -/
open GeneralIIR Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal

theorem fragmentOfBudget (h : budget b q) :
    ∃ n, Provable (UniverseLevels.finite b n) (PR.WF q) := by
  obtain ⟨t,u,L,l,c⟩ := h
  obtain ⟨m,p⟩ := Stratification.FiniteBounds.sound Builder.faithful u c
  refine ⟨m+1,Increment.in_theory (pureRequest b (m+1)) q ?_⟩
  intro D M w f t₀
  obtain ⟨T,s,a⟩ := tracksFor f t₀ l (A := fun i => i ∈ L) (k := m+1)
    (fun _ _ r => r) (.inl (Nat.le_refl _))
  have z := p _ (Nat.le_refl m) (laws s a)
  change (Stage.Ordinary.target s (exactMachine f)).trueAt
    (.tm [] t.erase t.erase (Annotated.AccAll q).erase) at z
  rw [Annotated.eraseAccAll q] at z
  intro X _ progress i
  obtain ⟨x,r⟩ := Counting.num_total f i
  obtain ⟨_,g⟩ := Descent.atNumbers z (Stage.Counting.has_numeral s r)
  have basic : Basic (actual f) (Lookup M X) := Seen.table (actual f) (Epoch.E.fixed X)
  exact Stage.Access.represented s q basic progress r g

theorem fragmentOfUses (h : Uses b q) :
    ∃ n, Provable (UniverseLevels.finite b n) (PR.WF q) := by
  obtain ⟨A,⟨L,l,c⟩,p⟩ := h
  obtain ⟨m,t⟩ := Thin.induction p
  refine ⟨m+1,Increment.in_theory (pureRequest b (m+1)) q ?_⟩
  intro D M w f t₀
  obtain ⟨T,s,a⟩ := tracksFor f t₀ l (A := A) (k := m+1)
    (fun i _ => c i) (.inl (Nat.le_refl _))
  exact t s (Nat.le_refl m) a

theorem includeFinite {l} {Γ : SetLogic.Seq l} (p : SetLogic.Deriv (UniverseLevels.finite b n) Γ) :
    SetLogic.Deriv (External b) Γ := by
  apply p.replace
  intro _ c
  cases c with
  | base a => exact ax_theorem (.base a)
  | step => exact ax_theorem (.step n)

theorem sameCode (h : budget b q) : Provable (External b) (PR.WF q) := by
  obtain ⟨_,p⟩ := fragmentOfBudget h
  exact includeFinite p

theorem rawSameCode (h : Uses b q) : Provable (External b) (PR.WF q) := by
  obtain ⟨_,p⟩ := fragmentOfUses h
  exact includeFinite p

theorem bound (b : Nat) : measured (budget b) ≤ o (External b) :=
  sup_le fun c => line_le ⟨c.property.1.1,sameCode c.property.1.2⟩ c.property.2

end

section
open SetLogic.Ordinal Stratification.FiniteBounds

section
/-! An ordinary member separates the external theory from every finite
admissible suffix. A second member certifies the exact line of the first
theory. Neither proof uses a uniform internal choice of all the levels. -/
variable {l : Nat} {Γ : SetLogic.Seq l}

theorem asOrdinaryBase (k : KPRules M) (e : Extensional M)
    (p : Interior M d Seven.table) :
    Within M d (Intervals.condition 1 b) ↔ Stack M b 0 d := by
  cases b with
  | zero =>
    have a : Within M d SetLogic.ext := (true_domain ..).mp (Seven.all_KP k e p .extAx)
    exact ⟨fun h => ⟨⟨p,h⟩,a⟩,fun h => h.1.2⟩
  | succ b => exact ⟨fun h => ⟨⟨p,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

theorem overEverySet (k : KPRules M) (e : Extensional M)
    (h : TrueIn M (requirement b)) (x : D) :
    ∃ y, M.mem x y ∧ Stack M b 0 y := by
  have t : TrueIn M (Intervals.condition 2 b) := by cases b <;> exact h
  obtain ⟨y,p,r,s⟩ := (Increment.read ..).mp (Intervals.above 1 b k t) x
  exact ⟨y,p,(asOrdinaryBase k e r).mp s⟩

theorem hasColumn (k : KPRules M) (e : Extensional M) (h : TrueIn M (requirement b))
    (n : Nat) : TrueIn M (request b n) := by
  apply (meaning ..).mpr
  induction n with
  | zero =>
    obtain ⟨x⟩ := k.nonempty
    obtain ⟨d,_,p⟩ := overEverySet k e h x
    exact ⟨d,p⟩
  | succ n ih =>
    obtain ⟨x,r⟩ := ih
    obtain ⟨d,m,p⟩ := overEverySet k e h x
    exact ⟨d,p.1,x,m,r⟩

theorem toCover (p : SetLogic.Deriv (External b) Γ) : SetLogic.Deriv (Thin.theory b) Γ := by
  apply p.replace
  intro C a
  cases a with
  | base r => exact ax_theorem (.base r)
  | step j =>
    apply complete_extensional (.base .extAx) (Increment.pure (Thin.pure b)) (pureRequest b j)
    intro D M e h
    exact hasColumn (Increment.base_kp h) e (h .step) j

theorem trusted (b n : Nat) : Reliable (UniverseLevels.finite b n) :=
  fun _ g => Ribbon.rel b _ ⟨g.1,toCover (includeFinite g.2)⟩

theorem firstLine (b : Nat) : Provable (UniverseLevels.finite b 0) (PR.WF (Scale.mesh 1 b)) := by
  apply Increment.in_theory (pureRequest b 0) _
  intro D M w f c
  obtain ⟨d,h⟩ := (meaning ..).mp c
  have u := h.ordinary
  obtain ⟨a,z,t⟩ : ∃ a, M.mem a d ∧ Interior M a Seven.table := by
    have p : Within M d (Increment.next SetLogic.ext) := u.2
    have h := (Table.inside f u.1).owner
    obtain ⟨a,z,r⟩ := (show ∀ x, M.mem x d →
      ∃ y, M.mem y d ∧ Scoped M d (cons y (one x)) (Increment.cell SetLogic.ext) from p) w h
    have v := (Increment.valid (Thin.pureAx 0)).absolute u.1.trans ((members_one h).extend z)
    have m : Sat M (cons a (one w)) (Increment.cell SetLogic.ext) := v.mp r
    simp only [Increment.cell,Sat,sat_inside,sat_restrict,scoped_embed] at m
    exact ⟨a,z,m.2.1⟩
  have v := (asOrdinaryBase f.kp f.ext u.1).mpr h
  exact Browse.realize f (Ribbon.certify f
    (Above.paid f z t u.1 (Intervals.pure 1 b) v))

theorem aboveOneCover (b : Nat) : o (Intervals.system 1 b) < o (UniverseLevels.finite b 0) := by
  unfold Intervals.system
  rw [← Scale.exactly (Intervals.pure 1 b) (Scale.well 1 b)]
  exact Scale.below (pureRequest b 0) (trusted b 0) (q := Scale.mesh 1 b)
    ⟨Scale.linear 1 b,firstLine b⟩

theorem aboveTails (i : Nat) : o (MahloDomains.Tails.Theory i) < o (External (i+1)) :=
  lt_of_le ((Above.location i).2.1) (le_trans
    (Increment.relation (fun _ => (Scale.asLimit (i+1)).mp))
    (le_trans (lt_le (aboveOneCover (i+1))) (Increment.relation (fun _ => includeFinite))))

end

section
/-! The fixed sentence is only an auxiliary bound. Its ground indices can
be nonstandard. In the external theory itself each proof uses finitely
many standard indices. -/
open SetLogic.Seven.Graph SetLogic.Seven.Recode
variable {S : D}

def checkRow (b : Nat) := Increment.cell (Intervals.condition 1 b)
theorem rowBounded (b : Nat) : Matrix (checkRow b) := Increment.valid (Intervals.pure 1 b)

theorem rowMeaning (k : KPRules M) (e : Extensional M) (d x : D) :
    Sat M (two d x) (checkRow b) ↔ M.mem x d ∧ Stack M b 0 d := by
  simp only [checkRow,Increment.cell,Sat,sat_inside,sat_restrict,scoped_embed]
  constructor
  · rintro ⟨p,h,q⟩
    exact ⟨p,(asOrdinaryBase k e h).mp q⟩
  · rintro ⟨p,h⟩
    exact ⟨p,h.1.1,(asOrdinaryBase k e h.1.1).mpr h⟩

def uniform (b : Nat) := Certificate.sentence (rowBounded b)
def internal (b : Nat) := Increment.theory (uniform b)
theorem pureUniform (b : Nat) : SetLogic.Pure (uniform b) := Certificate.pure _

theorem generate (k : KPRules M) (e : Extensional M) (h : TrueIn M (requirement b)) :
    TrueIn M (Increment.next (uniform b)) := by
  apply Certificate.capture (rowBounded b) k e
  · intro x
    obtain ⟨d,j,l⟩ := overEverySet k e h x
    exact ⟨d,j,l.1.1⟩
  intro x y
  obtain ⟨p,s,t⟩ := k.pair x y
  obtain ⟨d,j,l⟩ := overEverySet k e h p
  have u := l.1.1.trans
  exact ⟨d,u,(rowMeaning k e ..).mpr ⟨u j s,l⟩,fun _ _ => u j t⟩

theorem readGround (f : Frame M w) (g : Certificate.Chart (checkRow b) M S)
    (h : row M.mem S d (f.numeral n).val) : Stack M b n d := by
  induction n generalizing d with
  | zero =>
    exact ((rowMeaning f.kp f.ext ..).mp (Certificate.get g f.ext h).1).2
  | succ n ih =>
    obtain ⟨r,p⟩ := Certificate.get g f.ext h
    obtain ⟨y,z,t⟩ := p _ (f.correct.next (f.numeral n)).1
    exact ⟨((rowMeaning f.kp f.ext ..).mp r).2.1,y,z,ih t⟩

theorem extract (f : Frame M w) (p : TrueIn M (uniform b)) (n : Nat) :
    TrueIn M (request b n) := by
  obtain ⟨v,B,z,t⟩ := (Certificate.meaning (rowBounded b) f.ext).mp p
  obtain rfl := Origin.omega_unique f.kp f.ext z ((Origin.natural_iff f.kp f.ext).mp f.nat)
  obtain ⟨_,_,d,_,_,_,c,r⟩ := t _ (f.numeral n).property
  exact (meaning ..).mpr ⟨d,readGround f c r⟩

theorem pack {l : Nat} {Γ : SetLogic.Seq l} (p : SetLogic.Deriv (External b) Γ) :
    SetLogic.Deriv (internal b) Γ := by
  apply p.replace
  intro _ h
  cases h with
  | base a => exact ax_theorem (.base a)
  | step n =>
    apply complete_extensional (.base .extAx) (Increment.pure (pureUniform b)) (pureRequest b n)
    intro D M e t
    have k := Increment.base_kp t
    obtain ⟨w,j⟩ := Origin.has_natural k e
    exact extract ⟨k,e,j⟩ (t .step) n

def separator (b : Nat) := Increment.order (uniform b)

theorem accepted (b : Nat) : L (Thin.theory b) (separator b) := by
  refine ⟨Increment.ordered _,Increment.paid (Thin.pure b) _ _ ?_⟩
  intro D M w f h
  exact Increment.funds f (pureUniform b) (generate f.kp f.ext h)

theorem smaller (b : Nat) : o (internal b) < o (Thin.theory b) :=
  gap _ (accepted b) (Increment.top _) (Increment.includes (pureUniform b))
    (Ribbon.rel b _ (accepted b))

theorem strict (b : Nat) : o (External b) < o (Thin.theory b) :=
  le_lt (Increment.relation fun _ => pack) (smaller b)

theorem improves (b : Nat) : measured (budget b) < o (Thin.theory b) :=
  le_lt (bound b) (strict b)

end

section
/-! Separating the mixed finite chains by a single primitive recursive
test for each chain length. The allocation of witnesses is independent
of the program whose induction is checked inside the last domain. -/
variable {l : Nat} {Γ : SetLogic.Seq l}

theorem shorten (d : D) (h : Stack M b n d) (le : k ≤ n) :
    ∃ y, Stack M b k y := by
  induction le generalizing d with
  | refl => exact ⟨d,h⟩
  | step _ ih =>
    obtain ⟨_,a,_,s⟩ := h
    exact ih a s

theorem extend (a : k ≤ n) (p : SetLogic.Deriv (UniverseLevels.finite b k) Γ) :
    SetLogic.Deriv (UniverseLevels.finite b n) Γ := by
  apply p.replace
  intro _ c
  cases c with
  | base u => exact ax_theorem (.base u)
  | step =>
    apply complete
    intro M h
    obtain ⟨d,r⟩ := (meaning ..).mp (h .step)
    exact (meaning ..).mpr (shorten d r a)

theorem compact (p : SetLogic.Deriv (External b) Γ) :
    ∃ n, SetLogic.Deriv (UniverseLevels.finite b n) Γ := by
  induction p with
  | init a => exact ⟨0,.init a⟩
  | ax r =>
    cases r with
    | base a => exact ⟨0,.ax (.base a)⟩
    | step n => exact ⟨n,.ax .step⟩
  | sub e _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.sub e a⟩
  | cut A _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.cut A (extend (Nat.le_max_left ..) a) (extend (Nat.le_max_right ..) b)⟩
  | and _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.and (extend (Nat.le_max_left ..) a) (extend (Nat.le_max_right ..) b)⟩
  | or _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.or a⟩
  | all _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.all a⟩
  | ex A x _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.ex A x a⟩
  | fresh _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.fresh a⟩

theorem value (b : Nat) :
    o (External b) = sup (fun n => o (UniverseLevels.finite b n)) := by
  apply le_antisymm
  · apply o_le
    intro q g w
    obtain ⟨n,p⟩ := compact g.2
    exact le_trans (line_le ⟨g.1,p⟩ w) (le_sup (fun n => o (UniverseLevels.finite b n)) n)
  · exact sup_le fun _ => Increment.relation fun _ => includeFinite

def test (b n : Nat) := Scale.schedule (request b n)

theorem exactLine (b n : Nat) :
    lineType (test b n) (Scale.law _) (Scale.soundLine (pureRequest b n) (trusted b n)) =
    o (UniverseLevels.finite b n) := Scale.exactly (pureRequest b n) _

theorem atSuccessor (b n : Nat) :
    Provable (UniverseLevels.finite b (n+1)) (PR.WF (test b n)) := by
  apply Increment.in_theory (pureRequest b (n+1)) _
  intro D M w f c
  obtain ⟨d,u,a,z,h⟩ := (meaning ..).mp c
  have v : Within M d (request b n) :=
    ⟨a,z,(boundedColumn b n).absolute u.1.trans (members_one z) |>.mpr
      ((readColumn ..).mpr h)⟩
  exact Browse.realize f (Ribbon.certify f (Above.paid f z h.ordinary.1 u.1 (pureRequest b n) v))

theorem cutoff (b n k : Nat) :
    Provable (UniverseLevels.finite b k) (PR.WF (test b n)) ↔ n < k := by
  refine ⟨fun p => Nat.lt_of_not_ge (fun l => ?_),fun h => extend h (atSuccessor b n)⟩
  exact Scale.escapes (pureRequest b n) (trusted b n) (extend l p)

theorem grows (b n : Nat) : o (UniverseLevels.finite b n) < o (UniverseLevels.finite b (n+1)) := by
  rw [← exactLine b n]
  exact Scale.below (pureRequest b (n+1)) (trusted b (n+1)) (q := test b n)
    ⟨Scale.law _,atSuccessor b n⟩

theorem proper (b n : Nat) : o (UniverseLevels.finite b n) < o (External b) :=
  lt_of_le (grows b n) (Increment.relation fun _ => includeFinite)

theorem firstBoundary (i : Nat) :
    Provable (External (i+1)) (PR.WF (Scale.mesh 1 (i+1))) ∧
    ¬Provable (MahloDomains.Tails.Theory i) (PR.WF (Scale.mesh 1 (i+1))) := by
  refine ⟨includeFinite (firstLine _),?_⟩
  rw [Above.atTail]
  omega

theorem finalBoundary (b : Nat) :
    Provable (Thin.theory b) (PR.WF (separator b)) ∧
    ¬Provable (External b) (PR.WF (separator b)) ∧ ¬budget b (separator b) := by
  have w := Ribbon.rel b _ (accepted b)
  obtain ⟨l,a,_⟩ := bounds _ (accepted b) (Increment.top _) (Increment.includes (pureUniform b)) w
  have no : ¬Provable (External b) (PR.WF (separator b)) :=
    fun p => lt_not_ge.mp (le_lt l a) (line_le ⟨(accepted b).1,pack p⟩ w)
  exact ⟨(accepted b).2,no,fun p => no (sameCode p)⟩

end

end

end UniverseLevels

namespace GeneralIIR.LevelSemantics

section
/-! A free ultrafilter constructed in the external Lean metatheory.
The fixed point argument only uses choice on ordinary types. -/
abbrev Event := Nat → Prop
abbrev Family := Event → Prop

def Sub (P Q : Family) : Prop := ∀ {x}, P x → Q x
theorem Sub.refl (P : Family) : Sub P P := fun h => h
theorem Sub.trans {P Q R : Family} (h : Sub P Q) (g : Sub Q R) : Sub P R :=
  fun t => g (h t)
theorem Sub.antisymm {P Q : Family} (h : Sub P Q) (g : Sub Q P) : P = Q :=
  funext fun _ => propext ⟨fun x => h x,fun x => g x⟩

structure Filter (U : Family) : Prop where
  high (k : Nat) : U (fun i => k ≤ i)
  up {P Q} : U P → (∀ i, P i → Q i) → U Q
  inter {P Q} : U P → U Q → U (fun i => P i ∧ Q i)
  real {P} : U P → ∃ i, P i

def start : Family := fun P => ∃ n, ∀ i, n ≤ i → P i
theorem Filter.start : Filter LevelSemantics.start where
  high k := ⟨k,fun _ e => e⟩
  up := fun ⟨n,e⟩ f => ⟨n,fun i h => f i (e i h)⟩
  inter := fun ⟨m,e⟩ ⟨n,f⟩ => ⟨max m n,fun i h => ⟨e i (Nat.max_le.mp h).1,f i (Nat.max_le.mp h).2⟩⟩
  real := fun ⟨m,e⟩ => ⟨m,e _ (Nat.le_refl _)⟩

def cup (f : Family → Prop) : Family :=
  fun P => start P ∨ ∃ U, f U ∧ U P

variable (s : Family → Family)
inductive Reach : Family → Prop
  | join (f : Family → Prop) : (∀ U, f U → Reach U) → Reach (cup f)
  | step {U} : Reach U → Reach (s U)

variable {s} {U V : Family}
def Past (s : Family → Family) (U : Family) :=
  ∀ V, Reach s V → Sub V U → (Sub U V → False) → Sub (s V) U

variable (inc : ∀ U, Sub U (s U))
include inc

theorem base (p : Reach s U) : Sub start U := by
  induction p with
  | join => exact fun u => .inl u
  | step _ ih => exact ih.trans (inc _)

theorem compare (a : Reach s U) (h : Past s U) (v : Reach s V) :
    Sub V U ∨ Sub (s U) V := by
  induction v with
  | @step W p ih =>
    rcases ih with l|r
    · by_cases t : Sub U W
      · rw [l.antisymm t]; exact .inr (fun a => a)
      · exact .inl (h _ p l t)
    exact .inr (r.trans (inc _))
  | join f _ ih =>
    by_cases all : ∀ W, f W → Sub W U
    · left
      rintro _ (e|⟨W,w,q⟩)
      · exact base inc a e
      · exact all W w q
    obtain ⟨W,fail⟩ := Classical.not_forall.mp all
    obtain ⟨w,q⟩ := Classical.not_imp.mp fail
    exact .inr (fun y => .inr ⟨W,w,((ih W w).resolve_left q) y⟩)

theorem prior (p : Reach s U) : Past s U := by
  induction p with
  | @step W w ih =>
    intro V v l h
    have r : Sub V W := (compare inc w ih v).resolve_right h
    intro P y
    by_cases t : Sub W V
    · rw [r.antisymm t] at y; exact y
    exact inc W (ih V v r t y)
  | join f ok ih =>
    intro V v _ no
    have d : ¬ ∀ W, f W → Sub W V := by
      intro all
      apply no
      rintro _ (e|⟨W,w,q⟩)
      · exact base inc v e
      · exact all W w q
    obtain ⟨W,fail⟩ := Classical.not_forall.mp d
    obtain ⟨w,q⟩ := Classical.not_imp.mp fail
    have r : Sub V W := (compare inc (ok W w) (ih W w) v).resolve_right
      (fun t => q (fun y => t (inc W y)))
    intro _ y; exact .inr ⟨W,w,ih W w V v r q y⟩

theorem valid (good : ∀ U, Filter U → Filter (s U)) (p : Reach s U) : Filter U := by
  induction p with
  | step _ ih => exact good _ ih
  | join f ok ih =>
    constructor
    · exact fun k => .inl (Filter.start.high k)
    · rintro P Q (e|⟨W,w,q⟩) m
      · exact .inl (Filter.start.up e m)
      · exact .inr ⟨W,w,(ih W w).up q m⟩
    · rintro P Q (e|⟨W,w,q⟩) (g|⟨X,x,y⟩)
      · exact .inl (Filter.start.inter e g)
      · exact .inr ⟨X,x,(ih X x).inter (base inc (ok X x) e) y⟩
      · exact .inr ⟨W,w,(ih W w).inter q (base inc (ok W w) g)⟩
      rcases compare inc (ok W w) (prior inc (ok W w)) (ok X x) with t|t
      · exact .inr ⟨W,w,(ih W w).inter q (t y)⟩
      · exact .inr ⟨X,x,(ih X x).inter (t (inc W q)) y⟩
    rintro P (e|⟨W,w,q⟩)
    · exact Filter.start.real e
    · exact (ih W w).real q

theorem fixed (good : ∀ U, Filter U → Filter (s U)) :
    ∃ U, Filter U ∧ Sub (s U) U := by
  have t := Reach.join (s := s) (Reach s) (fun _ h => h)
  exact ⟨_,valid inc good t,fun a => .inr ⟨_,t.step,a⟩⟩

omit inc

structure Free (U : Family) : Prop extends Filter U where
  one (P : Event) : U P ∨ U (fun i => ¬P i)

def extra (U : Family) (P : Event) : Family :=
  fun Q => ∃ R, U R ∧ ∀ i, R i → P i → Q i

theorem branch (U : Family) : ∃ V, Sub U V ∧ (Filter U → Filter V) ∧
    (Sub V U → Filter U → Free U) := by
  by_cases t : ∀ P : Event, U P ∨ U (fun i => ¬P i)
  · exact ⟨U,fun a => a,id,fun _ u => ⟨u,t⟩⟩
  obtain ⟨P,h⟩ := Classical.not_forall.mp t
  refine ⟨extra U P,fun q => ⟨_,q,fun _ r _ => r⟩,?_,?_⟩
  · intro u
    constructor
    · exact fun k => ⟨_,u.high k,fun _ r _ => r⟩
    · rintro _ _ ⟨R,r,e⟩ b
      exact ⟨R,r,fun i d p => b i (e i d p)⟩
    · rintro _ _ ⟨R,r,e⟩ ⟨S,o,b⟩
      exact ⟨_,u.inter r o,fun i d p => ⟨e i d.1 p,b i d.2 p⟩⟩
    rintro Q ⟨R,r,e⟩
    apply Classical.byContradiction
    exact fun d => h (.inr (u.up r fun i v p => d ⟨_,e i v p⟩))
  · intro v u
    exact False.elim (h (.inl (v ⟨_,u.high 0, fun _ _ a => a⟩)))

theorem existsFree : ∃ U, Free U := by
  obtain ⟨s,h⟩ := Classical.axiomOfChoice branch
  obtain ⟨U,p,k⟩ := fixed (s := s) (fun V => (h V).1) (fun V => (h V).2.1)
  exact ⟨U,(h U).2.2 k p⟩

end

section
/-! Truth and external countable types on a product of arbitrary first-order
models. No internal coding of the countable family is required here. -/
open SetLogic
variable {D : Type} {U : Family}

def product (U : Family) (M : Model D) : Model (Nat → D) where
  mem x y := U fun i => M.mem (x i) (y i)
  ad x := U fun i => M.ad (x i)

theorem atCons {n : Nat} (v : Nat → D) (ρ : Fin n → Nat → D) (i : Nat) :
    (fun j => cons v ρ j i) = cons (v i) (fun j => ρ j i) := by
  funext j
  cases j using Fin.cases <;> rfl

namespace Free
variable (u : Free U)
include u

theorem agree {P Q : Event} (e : ∀ i, P i ↔ Q i) : U P ↔ U Q :=
  ⟨fun t => u.up t fun i => (e i).mp,fun t => u.up t fun i => (e i).mpr⟩

theorem both (P Q : Event) : U (fun i => P i ∧ Q i) ↔ U P ∧ U Q :=
  ⟨fun t => ⟨u.up t fun _ p => p.1,u.up t fun _ p => p.2⟩,
    fun t => u.inter t.1 t.2⟩

theorem neg (P : Event) : U (fun i => ¬ P i) ↔ ¬ U P := by
  constructor
  · intro t s
    obtain ⟨_,a,b⟩ := u.real (u.inter t s)
    exact a b
  exact (u.one P).resolve_left

theorem either (P Q : Event) : U (fun i => P i ∨ Q i) ↔ U P ∨ U Q := by
  constructor
  · intro t
    by_cases h : U P
    · exact .inl h
    exact .inr (u.up (u.inter t ((u.neg P).mpr h)) fun _ p => p.1.resolve_left p.2)
  · rintro (t|t)
    · exact u.up t fun _ p => .inl p
    exact u.up t fun _ p => .inr p

variable [Nonempty D]
theorem someIff (P : Nat → D → Prop) :
    (∃ x : Nat → D, U fun i => P i (x i)) ↔ U fun i => ∃ x, P i x := by
  constructor
  · rintro ⟨x,t⟩
    exact u.up t fun i h => ⟨x i,h⟩
  intro t
  have c (i : Nat) : ∃ x, (∃ y, P i y) → P i x := by
    by_cases h : ∃ y, P i y
    · exact ⟨_,fun _ => h.choose_spec⟩
    exact ⟨Classical.ofNonempty,fun p => False.elim (h p)⟩
  obtain ⟨x,h⟩ := Classical.axiomOfChoice c
  exact ⟨x,u.up t h⟩

theorem allIff (P : Nat → D → Prop) :
    (∀ x : Nat → D, U fun i => P i (x i)) ↔ U fun i => ∀ x, P i x := by
  constructor
  · intro t
    apply Classical.byContradiction
    intro h
    obtain ⟨x,f⟩ := (u.someIff (fun i x => ¬ P i x)).mpr
      (u.up ((u.neg _).mpr h) fun _ e => Classical.not_forall.mp e)
    exact (u.neg _).mp f (t x)
  · exact fun t x => u.up t fun i h => h (x i)

theorem los (M : Model D) {n : Nat} (A : SetLogic.F n) (ρ : Fin n → Nat → D) :
    Sat (product U M) ρ A ↔ U (fun i => Sat M (fun j => ρ j i) A) := by
  induction A with
  | mem | ad => exact Iff.rfl
  | nmem | nad => exact (u.neg _).symm
  | and A B a b => simp only [Sat,a,b,u.both]
  | or A B a b => simp only [Sat,a,b,u.either]
  | all A e =>
    simp only [Sat,e,atCons]
    exact u.allIff (fun i x => Sat M (cons x (fun j => ρ j i)) A)
  | ex A e =>
    simp only [Sat,e,atCons]
    exact u.someIff (fun i x => Sat M (cons x (fun j => ρ j i)) A)

theorem sentence (M : Model D) (C : SetLogic.F 0) :
    TrueIn (product U M) C ↔ TrueIn M C := by
  rw [TrueIn,u.los]
  have z (i : Nat) :
      (fun j : Fin 0 => (Fin.elim0 j : Nat → D) i) = (Fin.elim0 : Fin 0 → D) :=
    funext (fun j => Fin.elim0 j)
  simp only [z]
  exact ⟨fun t => (u.real t).choose_spec,fun t => u.up (u.high 0) fun _ _ => t⟩
end Free

end

section
/-! The type is countable externally. Its formulas can have different finite
supports and parameters. The realizing tuple need not be coded by the model. -/
open SetLogic SetLogic.PR

def keys (D J : Type) : Scope D (J → D) where
  available p := (∃ j, p = fun x => x j) ∨ ∃ d, p = fun _ => d
  const d := .inr ⟨d,rfl⟩

variable {D J : Type} {U : Family}
def Realizes (X : Type) (intern : (X → Prop) → Prop) :=
  ∀ P : Nat → X → Prop, (∀ n, intern (P n)) →
    (∀ n, ∃ x, ∀ k, k ≤ n → P k x) → ∃ x, ∀ k, P k x

def Saturated (M : Model D) :=
  ∀ J : Type, Realizes (J → D) (Express M .unbounded (keys D J))

def internal (U : Family) (P : (Nat → D) → Prop) :=
  ∃ E : Nat → D → Prop, ∀ x, P x ↔ U (fun i => E i (x i))

def pickStep (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | k+1 => if P (k+1) then k+1 else pickStep P k

theorem pickStep_spec (P : Nat → Prop) [DecidablePred P] {n k : Nat}
    (b : k ≤ n) (e : P k) : k ≤ pickStep P n ∧ P (pickStep P n) := by
  induction n with
  | zero =>
    have t : k = 0 := Nat.eq_zero_of_le_zero b
    subst k
    exact ⟨b,e⟩
  | succ n ih =>
    rw [pickStep]
    split
    · exact ⟨b,by assumption⟩
    · rename_i bad
      have v : k ≠ n+1 := fun w => bad (w ▸ e)
      exact ih (by omega)

namespace Free
variable (u : Free U)
include u

theorem block {P : Nat → Event} {n : Nat} (t : ∀ k, k ≤ n → U (P k)) :
    U (fun i => ∀ k, k ≤ n → P k i) := by
  induction n with
  | zero =>
    apply u.up (t 0 (Nat.le_refl 0))
    intro i e k l
    rwa [Nat.eq_zero_of_le_zero l]
  | succ n ih =>
    apply u.up (u.inter (ih fun k l => t k (Nat.le_succ_of_le l)) (t _ (Nat.le_refl _)))
    intro i e k l
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · exact e.2
    exact e.1 k (Nat.le_of_lt_succ l)

theorem diagonal (D : Type) : Realizes (Nat → D) (internal U) := by
  classical
  intro P h t
  obtain ⟨E,e⟩ := Classical.axiomOfChoice h
  obtain ⟨x,p⟩ := Classical.axiomOfChoice t
  let good (i n : Nat) := ∀ k, k ≤ n → E k i (x n i)
  have g (n : Nat) : U (fun i => good i n) :=
    u.block (P := fun k i => E k i (x n i)) fun k l => (e k (x n)).mp (p n k l)
  let m (i : Nat) := pickStep (good i) i
  refine ⟨fun i => x (m i) i,fun k => (e k _).mpr ?_⟩
  apply u.up (u.inter (u.high k) (g k))
  intro i a
  have r := pickStep_spec (good i) a.1 a.2
  exact r.2 k r.1

end Free

namespace Lifted
variable (M : Model D) (U : Family)
abbrev carrier := Collapse.Domain (product U M)
abbrev model := Collapse.model (product U M)
abbrev point := Collapse.proj (product U M)

def tuple (x : Nat → J → D) : J → carrier M U :=
  fun j => point M U (fun i => x i j)

theorem onto (y : J → carrier M U) : ∃ x, tuple M U x = y :=
  ⟨fun i j => Collapse.rep (product U M) (y j) i, funext fun j => Collapse.section_eq _ (y j)⟩

theorem get {f : (J → carrier M U) → carrier M U} (v : (keys _ _).available f) :
    ∃ g : Nat → (J → D) → D, ∀ x, f (tuple M U x) = point M U (fun i => g i (x i)) := by
  rcases v with ⟨j,rfl⟩|⟨d,rfl⟩
  · exact ⟨fun _ x => x j,fun _ => rfl⟩
  exact ⟨fun i _ => Collapse.rep _ d i,fun _ => (Collapse.section_eq _ d).symm⟩

variable [Nonempty D] (u : Free U) (m : BaseExt M)
include u m
theorem ext_base : BaseExt (product U M) :=
  (true_ext _).mp ((u.sentence M _).mpr ((true_ext _).mpr m))

theorem single {P : (J → carrier M U) → Prop}
    (h : Express (model M U) .unbounded (keys _ J) P) :
    internal U (fun x => P (tuple M U x)) := by
  obtain ⟨n,ρ,r,A,a,e⟩ := h
  obtain ⟨v,q⟩ := Classical.axiomOfChoice fun j => get M U (r j)
  refine ⟨fun i y => Sat M (fun j => v j i y) A, fun x => ?_⟩
  dsimp only
  rw [← e]
  let b (j : Fin n) (i : Nat) := v j i (x i)
  rw [show (fun j => ρ j (tuple M U x)) = point M U ∘ b from funext fun j => q j x]
  exact (pure_image _ (Collapse.proj_surj _) (Collapse.faithful _ (ext_base M U u m))
    b a).trans (u.los M A b)

theorem saturated : Saturated (model M U) := by
  intro J P h t
  have all (n : Nat) : ∃ x, ∀ k, k ≤ n → P k (tuple M U x) := by
    obtain ⟨y,e⟩ := t n
    obtain ⟨x,rfl⟩ := onto M U y
    exact ⟨x,e⟩
  obtain ⟨x,y⟩ := u.diagonal (J → D) _ (fun k => single M U u m (h k)) all
  exact ⟨_,y⟩

end Lifted

theorem saturate [Nonempty D] (M : Model D) (e : BaseExt M) :
    ∃ D' : Type, ∃ N : Model D', Nonempty D' ∧ Extensional N ∧ Saturated N ∧
      ∀ C : F 0, Pure C → (TrueIn N C ↔ TrueIn M C) := by
  obtain ⟨U,u⟩ := existsFree
  have h := Lifted.ext_base M U u e
  exact ⟨_, Lifted.model M U, ⟨Lifted.point M U fun _ => Classical.ofNonempty⟩,
    Collapse.ext _ h, Lifted.saturated _ _ u e, fun C p =>
    (Collapse.reads _ h p).trans (u.sentence M C)⟩

end

section
/-! Saturation chooses a single base with a coherent external sequence above
it. It never identifies first-order truth with truth on the standard numbers. -/
open SetLogic SetLogic.PR IIR IIR.RecursiveMahlo MahloDomains
variable {D : Type} {M : Model D} {i n : Nat}

def need (M : Model D) (i : Nat) : Nat → (Nat → D) → Prop
  | 0, d => chain M (mahlo M) i (d 0)
  | n+1, d => admissible M (d (n+1)) ∧ M.mem (d n) (d (n+1))

theorem testOne (n : Nat) {A : F 1} (p : SetLogic.Pure A) :
    Express M .unbounded (keys D Nat) (fun d => Sat M (one (d n)) A) := by
  refine ⟨1,fun _ d => d n,fun _ => .inl ⟨n,rfl⟩,A,p,fun d => ?_⟩
  have e : (fun _ : Fin 1 => d n) = one (d n) :=
    funext fun z => Fin.cases rfl (fun k => Fin.elim0 k) z
  exact iff_of_eq (congrArg (fun r => Sat M r A) e)

theorem testNeed (v : Models M KP) (i n : Nat) :
    Express M .unbounded (keys D Nat) (need M i n) := by
  cases n with
  | zero =>
    exact (testOne (M := M) 0 (Tails.matrix i 0).pure).transport
      (fun d => Tails.entry v i 0 (d 0))
  | succ n =>
    have u : Express M .unbounded (keys D Nat) (fun d => M.mem (d n) (d (n+1))) :=
      Express.mem (s := keys D Nat) (u := fun d => d n) (v := fun d => d (n+1))
        (.inl ⟨n,rfl⟩) (.inl ⟨n+1,rfl⟩)
    have s := testOne (M := M) (n+1) (matrix_inside (0 : Fin 1) Seven.table).pure
    refine (s.and u).transport fun d => and_congr ?_ Iff.rfl
    rw [sat_inside]
    exact admits v

theorem choosePrefix {a : D} (h : Tails.tall M i n a) :
    ∃ d : Nat → D, d n = a ∧ ∀ k, k ≤ n → need M i k d := by
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ => a,rfl,fun k u => ?_⟩
    rw [Nat.eq_zero_of_le_zero u]
    exact h
  | succ n ih =>
    obtain ⟨ad,b,e,t⟩ := h
    obtain ⟨d,r,h'⟩ := ih t
    let z (j : Nat) := if j ≤ n then d j else a
    have z₀ : z (n+1) = a := ite_eq_right (by omega)
    have q (j) (l : j ≤ n) : z j = d j := ite_eq_left l
    refine ⟨z,z₀,fun k l => ?_⟩
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · rw [need,z₀,q _ (Nat.le_refl _),r]; exact ⟨ad,e⟩
    have u := Nat.le_of_lt_succ l
    have v := h' k u
    cases k with
    | zero => rw [need,q 0 u]; exact v
    | succ k => rw [need,q _ u,q k (by omega)]; exact v

structure Layers (M : Model D) (i : Nat) (d : Nat → D) : Prop where
  ground : Heights.Nested M i (d 0)
  proper (n : Nat) : admissible M (d (n+1))
  climb (n : Nat) : M.mem (d n) (d (n+1))

theorem rows (s : Saturated M) (v : Extensional M) (t : Models M (Tails.Theory i)) :
    ∃ d, Layers M i d := by
  obtain ⟨r,h⟩ := (Tails.meaning i).mp t
  have b (n : Nat) : ∃ d, ∀ k, k ≤ n → need M i k d := by
    obtain ⟨_,t'⟩ := h n
    obtain ⟨d,_,u⟩ := choosePrefix t'
    exact ⟨d,u⟩
  obtain ⟨d,h⟩ := s Nat _ (testNeed r i) b
  exact ⟨d,(nested i).mp (chain.map (fun _ => (domain_iff ((kp_rules M).mp r) v).mpr)
    (h 0)),fun n => (h (n+1)).1,fun n => (h (n+1)).2⟩

theorem hasCountermodel {q : F 0} (p : SetLogic.Pure q) (z : ¬Provable (Tails.Theory i) q) :
    ∃ D' : Type, ∃ N : Model D', Nonempty D' ∧ Extensional N ∧ Saturated N ∧
      Models N KP ∧ (∃ d, Layers N i d) ∧ ¬TrueIn N q := by
  apply Classical.byContradiction
  intro h
  apply z
  apply complete
  intro M k
  obtain ⟨D',N,t,u,s,e⟩ := saturate M ((true_ext M).mp (k (.base .extAx)))
  have n : Models N (Tails.Theory i) := fun C c => (e C (Tails.pure c)).mpr (k c)
  apply (e q p).mp
  exact Classical.byContradiction fun bad =>
    h ⟨_,N,t,u,s,(Tails.meaning i).mp n |>.1,rows s u n,bad⟩

end

end GeneralIIR.LevelSemantics
