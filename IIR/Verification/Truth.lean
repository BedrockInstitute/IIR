module

public import IIR.Recursion.Execution

@[expose] public section

set_option autoImplicit false

/-! Take equality in the ambient domain via the extensional quotient. For h the
specified finite table suffices. -/
namespace SetLogic
open Seven Seven.Graph
variable {D : Type} {M : Model D} {h : D}

/-- The operations of the ambient theory used to check individual rules.
The rule for foundation also needs induction on a signed call.
Only the KP interpretation uses arbitrary pure formulas for this purpose. -/
class CheckingTheory (M : Model D) (assumptions : Prop) : Prop where
  table : assumptions → Seven.Valid M
  induction : assumptions → ∀ {n : Nat} (A : F (n+1)), Matrix A → ∀ ρ,
    SetInd M (fun x => Sat M (cons x ρ) A)
  sep : assumptions → ∀ {n : Nat} (A : F (n+1)), Matrix A → ∀ ρ,
    CanSeparate M (fun x => Sat M (cons x ρ) A)
  col : assumptions → ∀ {n : Nat} (A : F (n+2)), Matrix A → ∀ ρ,
    CanCollect M (fun x y => Sat M (cons y (cons x ρ)) A)

/-- The usual ambient model. The bounded interpretation supplies a second instance. -/
instance CheckingTheory.kp (M : Model D) : CheckingTheory M (KPRules M) where
  table k c _ := (kp_rules M).mpr k c.property
  induction k _ A b := k.induction A b.pure
  sep k := k.sep
  col k := k.col

/-- Keep the original three assumptions of a KP world by default.
The ambient assumptions are a proposition, so naming a world or using
extensionality alone adds no dependency on the proof of a checking rule. -/
structure World (M : Model D) (h : D) (assumptions : Prop := KPRules M) : Prop where
  base : assumptions
  ext : Extensional M
  part : Interior M h Seven.table

namespace World
open Formula Seven.Recode
noncomputable section
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem whole : Seven.Valid M := checking.table w.base

/-- Apply ambient induction only to nonmembership in h. -/
theorem local_zero : ∃ z, Graph.empty (onDomain M h).mem z := by
  apply Classical.byContradiction
  intro bad
  have g : SetInd M (fun x => ¬M.mem x h) :=
    checking.induction w.base (n := 1) (.nmem 0 1) .negated (one h)
  obtain ⟨x, hx⟩ := w.part.inhabited
  exact g (fun a ih ha => bad ⟨⟨a,ha⟩, fun y f => ih y.val f y.property⟩) x hx

theorem local_rules : LocalRules (onDomain M h) :=
  (domain_valid w.part).local_rules (domain_subst (fun _ _ _ e => w.ext _ _ e ▸ id)
    w.part.trans) w.local_zero (domain_inf w.part)

theorem add (x b : D) : ∃ c, ∀ y, M.mem y c ↔ M.mem y b ∨ y = x := by
  obtain ⟨t,l,r,a⟩ := Seven.Recode.add w.whole w.ext b x
  exact ⟨t,fun y => ⟨a y,fun z => z.elim (l y) (fun e => e.symm ▸ r)⟩⟩

theorem finite (xs : List D) :
    ∃ c, ∀ z, M.mem z c ↔ ∃ y ∈ xs, same M.mem z y := by
  induction xs with
  | nil =>
    obtain ⟨x,q⟩ := w.local_zero
    have t : Graph.empty M.mem x.val := fun y g => q ⟨y,w.part.trans x.property g⟩ g
    exact ⟨x.val, fun z => by simp [t z]⟩
  | cons x xs ih =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,v⟩ := w.add x a
    have eq (z : D) : z = x ↔ same M.mem z x :=
      ⟨fun e => e ▸ same.refl ..,rep w.ext⟩
    exact ⟨b,fun z => by rw [v, eq z]; simp [t, or_comm]⟩

/-- In full KP this is definitionally the same stock as Horn.modelStock:
the predicate supplied to Classical.choose is identical. -/
def stock : Horn.Stock M.mem where
  ext _ _ _ e := rep w.ext e ▸ id
  finite xs := Classical.choose (w.finite xs)
  contents xs := Classical.choose_spec (w.finite xs)

theorem merge (a b : D) : ∃ c, ∀ y, M.mem y c ↔ M.mem y a ∨ M.mem y b :=
  union_two w.whole w.ext a b

theorem separate {n : Nat} {Q : Rel (n+1)} (a : Defines .bounded Q)
    (ρ : Fin n → D) : CanSeparate M (fun x => Q D M (cons x ρ)) := by
  have s := checking.sep w.base a.form a.valid ρ
  simpa only [a.spec M w.ext] using s

theorem collect {n : Nat} {Q : Rel (n+2)} (a : Defines .bounded Q)
    (ρ : Fin n → D) : CanCollect M (fun x y => Q D M (cons y (cons x ρ))) := by
  have s := checking.col w.base a.form a.valid ρ
  simpa only [a.spec M w.ext] using s

def zero := w.stock.finite []
def pair (x y : D) := w.stock.mkPair x y
def next (i : D) := w.pair w.zero i
def num : Nat → D
  | 0 => w.zero
  | k+1 => w.next (num k)
def tag (k : Nat) (x y : D) := w.pair (w.num k) (w.pair x y)
def fact (k : Nat) (x : D) := w.pair (w.num k) x

theorem paired (x y : D) : ordered M.mem (w.pair x y) x y := w.stock.paired _ _
theorem empty_zero : Graph.empty M.mem w.zero := w.stock.void
theorem nonzero (x y : D) : w.pair x y ≠ w.zero := by
  intro e
  obtain ⟨z, hz, _⟩ := w.paired x y
  exact w.empty_zero z (e ▸ hz)

omit checking in
theorem eq {x y : D} (e : same M.mem x y) : x = y :=
  w.ext x y (fun _ => e.right)

omit checking in
theorem eq_iff {x y : D} : same M.mem x y ↔ x = y :=
  ⟨w.eq, fun e => e ▸ same.refl ..⟩

theorem zero_iff {x : D} : Graph.empty M.mem x ↔ x = w.zero :=
  ⟨fun a => w.eq (empty_same a w.empty_zero), fun a => a.symm ▸ w.empty_zero⟩

theorem pair_iff {p x y : D} : ordered M.mem p x y ↔ p = w.pair x y :=
  ⟨fun a => w.eq (ordered_same w.stock.ext a (w.paired x y) (.refl ..) (.refl ..)),
   fun a => a.symm ▸ w.paired x y⟩

theorem pair_inj {x y a b : D} : w.pair x y = w.pair a b ↔ x = a ∧ y = b := by
  constructor
  · intro e
    obtain ⟨p,q⟩ := ordered_unique (w.paired x y) (w.pair_iff.mpr e)
    exact ⟨w.eq p, w.eq q⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem unpair {x y a b : D} : ordered M.mem (w.pair x y) a b ↔ x = a ∧ y = b :=
  w.pair_iff.trans w.pair_inj

theorem pair_not_empty (x y : D) : ¬ Graph.empty M.mem (w.pair x y) :=
  fun e => w.nonzero x y (w.zero_iff.mp e)

theorem next_inj {x y : D} : w.next x = w.next y ↔ x = y := by
  simp [next, w.pair_inj]

theorem num_inj {k l : Nat} : w.num k = w.num l ↔ k = l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => simp
    | succ l => simp only [num, next, Ne.symm (w.nonzero _ _), Nat.zero_ne_add_one, iff_self]
  | succ k ih =>
    cases l with
    | zero => simp [num, next, w.nonzero]
    | succ l => rw [num, num, w.next_inj, ih, Nat.succ.injEq]

theorem tag_inj {k l : Nat} {x y a b : D} :
    w.tag k x y = w.tag l a b ↔ k = l ∧ x = a ∧ y = b := by
  simp only [tag, w.pair_inj, w.num_inj]

theorem zero_mem : M.mem w.zero h := by
  obtain ⟨z,hz⟩ := w.local_zero
  have ez : Graph.empty M.mem z.val := fun a ha => hz ⟨a, w.part.trans z.property ha⟩ ha
  exact (w.zero_iff.mp ez) ▸ z.property

theorem pair_mem {x y : D} (hx : M.mem x h) (hy : M.mem y h) : M.mem (w.pair x y) h := by
  obtain ⟨p,hp⟩ := (domain_valid w.part).make_ordered ⟨x,hx⟩ ⟨y,hy⟩
  have e := (ordered_domain w.part.trans _ _ _).mp hp
  exact (w.pair_iff.mp e) ▸ p.property

theorem pair_parts {x y : D} (a : M.mem (w.pair x y) h) : M.mem x h ∧ M.mem y h := by
  obtain ⟨_, _, q, hq, _, u, _⟩ := w.paired x y
  have m := w.part.trans a hq
  exact ⟨w.part.trans m u.1,w.part.trans m u.2.1⟩

end
end World
end SetLogic

/-! Formula values in a fixed domain h. The truth graph stores only established rows.
Negative atoms first undergo an independent lookup check. Universal premises range
over members of h, so one bounded collection suffices to combine the graphs for a
universal row. -/
namespace SetLogic.Truth
open Seven.Graph Seven.Recode
variable {D : Type} (m : D → D → Prop) (h : D)

/-- Return the empty set when lookup in an invalid environment fails. Valid
assignments and indices never use this case. -/
def read (i r x : D) : Prop :=
  m x h ∧ (RawRead m h i r x ∨ (Seven.Graph.empty m x ∧ ¬ ∃ y, m y h ∧ RawRead m h i r y))

def atom (i j r : D) : Prop :=
  ∃ x, m x h ∧ ∃ y, m y h ∧ read m h i r x ∧ read m h j r y ∧ m x y

def child (P : D → D → Prop) (a d x : D) :=
  ∃ v, m v h ∧ ordered m v x d ∧ P a v

def step (P : D → D → Prop) (x y d : D) : Nat → Prop
  | 0 => atom m h x y d
  | 1 => ¬ atom m h x y d
  | 2 => P x d ∧ P y d
  | 3 => P x d ∨ P y d
  | 6 => ∀ z, m z h → child m h P x d z
  | 7 => ∃ z, m z h ∧ child m h P x d z
  | 9 => True
  | _ => False

def select (P : D → D → Prop) (t x y d : D) : Prop :=
  (numeral m 0 t ∧ step m h P x y d 0) ∨
  (numeral m 1 t ∧ step m h P x y d 1) ∨
  (numeral m 2 t ∧ step m h P x y d 2) ∨
  (numeral m 3 t ∧ step m h P x y d 3) ∨
  (numeral m 6 t ∧ step m h P x y d 6) ∨
  (numeral m 7 t ∧ step m h P x y d 7) ∨
  numeral m 9 t

def recordOK (P : D → D → Prop) (a d : D) : Prop :=
  m d h ∧ ∃ t p, ordered m a t p ∧ ∃ x y, ordered m p x y ∧ select m h P t x y d

def graph (R : D) := Rows m R (recordOK m h (row m R))
def Eval (a d : D) : Prop := ∃ R, graph m h R ∧ row m R a d

theorem step_mono {P Q : D → D → Prop} {x y d : D}
    (u : ∀ a b, P a b → Q a b) {k : Nat} (s : step m h P x y d k) :
    step m h Q x y d k := by
  have g (z : D) (p : child m h P x d z) : child m h Q x d z := by
    obtain ⟨v, hv, e, r⟩ := p
    exact ⟨v, hv, e, u _ _ r⟩
  unfold step at *
  split at s <;> rename_i e <;> try contradiction
  all_goals first
    | exact s
    | exact ⟨u _ _ s.1, u _ _ s.2⟩
    | exact s.imp (u _ _) (u _ _)
    | exact fun z hz => g z (s z hz)
    | exact s.imp fun z ⟨a,b⟩ => ⟨a,g z b⟩

theorem record_mono {P Q : D → D → Prop} {a d : D}
    (u : ∀ x y, P x y → Q x y) (s : recordOK m h P a d) :
    recordOK m h Q a d := by
  obtain ⟨hd,t,p,op,x,y,e,r⟩ := s
  refine ⟨hd,t,p,op,x,y,e,?_⟩
  unfold select at *
  rcases r with f | f | f | f | f | f | f
  · exact .inl ⟨f.1, step_mono _ _ u f.2⟩
  · exact .inr (.inl ⟨f.1, step_mono _ _ u f.2⟩)
  · exact .inr (.inr (.inl ⟨f.1, step_mono _ _ u f.2⟩))
  · exact .inr (.inr (.inr (.inl ⟨f.1, step_mono _ _ u f.2⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨f.1, step_mono _ _ u f.2⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨f.1, step_mono _ _ u f.2⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr f)))))

end SetLogic.Truth

/-! Verify the truth graph in the bounded syntax of ambient KP. -/
namespace SetLogic.Truth
open Formula Seven.Recode
variable {n : Nat}

def onRawRead {x0 x1 x2 x3 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) :
    Defines .bounded (n := n) (fun D M ρ => RawRead M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ)) :=
  at4 (P := fun _ M => RawRead M.mem) dRawRead a0 a1 a2 a3

def dNumeral (k : Nat) :
    Defines .bounded (n := 1) (fun _ M ρ => numeral M.mem k (ρ 0)) := by
  induction k with
  | zero => exact Formula.dEmpty _
  | succ k ih =>
    let Q : Rel 1 := fun _ M ρ =>
      ∃ z i, Seven.Graph.ordered M.mem (ρ 0) z i ∧ Seven.Graph.empty M.mem z ∧ numeral M.mem k i
    have q : Defines .bounded Q := by
      unfold Q
      apply project (Formula.Index.var 0)
      apply Defines.conj
      · exact nil (.var 1)
      · exact at1 (P := fun _ M => numeral M.mem k) ih (.var 0)
    refine q.change ?_
    intro D M _ ρ
    rw [numeral]
    constructor
    · rintro ⟨z,i,p,e,s⟩
      exact ⟨i,⟨z,e,p⟩,s⟩
    · rintro ⟨i,⟨z,e,p⟩,s⟩
      exact ⟨z,i,p,e,s⟩

def onNumeral (k : Nat) {v : Val n} (i : Formula.Index v) :
    Defines .bounded (n := n) (fun D M ρ => numeral M.mem k (v D M ρ)) :=
  at1 (P := fun _ M => numeral M.mem k) (dNumeral k) i

def dRead : Defines .bounded (n := 4)
    (fun _ M ρ => read M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold read
  repeat' first | apply onRawRead | pair_step

def onRead {x0 x1 x2 x3 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) :
    Defines .bounded (n := n) (fun D M ρ => read M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ)) :=
  at4 (P := fun _ M => read M.mem) dRead a0 a1 a2 a3

def dAtom : Defines .bounded (n := 4)
    (fun _ M ρ => atom M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold atom
  repeat' first | apply onRead | pair_step

def onAtom {x0 x1 x2 x3 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) :
    Defines .bounded (n := n) (fun D M ρ => atom M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ)) :=
  at4 (P := fun _ M => atom M.mem) dAtom a0 a1 a2 a3

def dSelect : Defines .bounded (n := 6)
    (fun _ M ρ => select M.mem (ρ 0) (row M.mem (ρ 1)) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) := by
  simp only [select, step, child]
  repeat' first | apply onNumeral | apply onAtom | apply dRow | pair_step

def chooseTag {D : Type} (m : D → D → Prop) (h R : D) := select m h (row m R)
def onSelect {x0 x1 x2 x3 x4 x5 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) (a4 : Formula.Index x4) (a5 : Formula.Index x5) :
    Defines .bounded (n := n) (fun D M ρ => chooseTag M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ) (x4 D M ρ) (x5 D M ρ)) :=
  at6 (P := fun _ M => chooseTag M.mem) dSelect a0 a1 a2 a3 a4 a5

def dGraph : Defines .bounded (n := 2)
    (fun _ M ρ => graph M.mem (ρ 0) (ρ 1)) := by
  unfold graph Rows recordOK
  repeat' first | apply onSelect | pair_step

def onGraph {x0 x1 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) :
    Defines .bounded (n := n) (fun D M ρ => graph M.mem (x0 D M ρ) (x1 D M ρ)) :=
  at2 (P := fun _ M => graph M.mem) dGraph a0 a1

def dEval : Defines .unbounded (n := 3)
    (fun _ M ρ => Eval M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Eval
  apply Defines.ex
  unfold enter
  apply Defines.weaken
  apply Defines.conj
  · exact onGraph (.var 1) (.var 0)
  · exact dRow (.var 0) (.var 2) (.var 3)

def onEval {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => Eval M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => Eval M.mem) dEval a0 a1 a2

/-- For a new universal row, collect suitable earlier graphs indexed by x. -/
def dChildGraph : Defines .bounded (n := 5)
    (fun _ M ρ => graph M.mem (ρ 2) (ρ 0) ∧
      child M.mem (ρ 2) (row M.mem (ρ 0)) (ρ 3) (ρ 4) (ρ 1)) := by
  unfold child
  repeat' first | apply onGraph | apply dRow | pair_step

end SetLogic.Truth

/-! Combine pointwise witnesses from arbitrary internal certificates into one graph
using only bounded collection, separation and union in the ambient model. -/
namespace SetLogic
open Truth Seven Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {h : D}

namespace Truth
theorem sub_row {a b x y : D} (u : sub M.mem a b) (e : row M.mem a x y) :
    row M.mem b x y := by
  obtain ⟨r, hr, p⟩ := e
  exact ⟨r, u _ hr, p⟩

theorem enlarge {a b : D} (u : sub M.mem a b) (g : graph M.mem h a)
    {r} (hr : M.mem r a) :
    ∃ x y, ordered M.mem r x y ∧ recordOK M.mem h (row M.mem b) x y := by
  obtain ⟨x,y,p,j⟩ := g r hr
  exact ⟨x,y,p,record_mono _ _ (fun _ _ => sub_row u) j⟩

end Truth

namespace World
noncomputable section
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w
theorem row_iff {R a d : D} : row M.mem R a d ↔ M.mem (w.pair a d) R := by
  constructor
  · rintro ⟨r,rR,p⟩
    exact (w.pair_iff.mp p) ▸ rR
  · exact fun e => ⟨_,e,w.paired _ _⟩

theorem empty_graph : graph M.mem h w.zero := fun r hr => (w.empty_zero r hr).elim

theorem combine {A B : D} (a : graph M.mem h A) (b : graph M.mem h B) :
    ∃ R, graph M.mem h R ∧ sub M.mem A R ∧ sub M.mem B R := by
  obtain ⟨R, hr⟩ := w.merge A B
  have u : sub M.mem A R := fun x f => (hr x).mpr (.inl f)
  have v : sub M.mem B R := fun x f => (hr x).mpr (.inr f)
  refine ⟨R, ?_, u, v⟩
  intro r rr
  exact ((hr r).mp rr).elim (enlarge u a) (enlarge v b)

theorem collect_graphs {a d : D}
    (p : ∀ x, M.mem x h → child M.mem h (Eval M.mem h) a d x) :
    ∃ R, graph M.mem h R ∧ ∀ x, M.mem x h → child M.mem h (row M.mem R) a d x := by
  have g : CanCollect M (fun x Y => graph M.mem h Y ∧ child M.mem h (row M.mem Y) a d x) :=
    w.collect dChildGraph (three h a d)
  obtain ⟨W,hw⟩ := g h (fun x hx => by
    obtain ⟨v, hv, e, Y, y, r⟩ := p x hx
    exact ⟨Y, y, v, hv, e, r⟩)
  let swap : Ren 2 2 := cons 1 (cons 0 Fin.elim0)
  have f : CanSeparate M (graph M.mem h) :=
    w.separate (dGraph.place swap) (one h)
  obtain ⟨B, hb⟩ := f W
  obtain ⟨R, hr⟩ := w.whole.exact_union B
  have inward {Y} (hy : M.mem Y B) : sub M.mem Y R :=
    fun x hm => (hr x).mpr ⟨Y, hy, hm⟩
  refine ⟨R, ?_, ?_⟩
  · intro r rr
    obtain ⟨Y, yb, ry⟩ := (hr r).mp rr
    exact enlarge (inward yb) ((hb Y).mp yb).2 ry
  · intro x hx
    obtain ⟨Y, yw, good, v, hv, e, r⟩ := hw x hx
    exact ⟨v,hv,e,sub_row (inward ((hb Y).mpr ⟨yw,good⟩)) r⟩

theorem insert_record {a d R : D} (g : graph M.mem h R)
    (v : recordOK M.mem h (row M.mem R) a d) : Eval M.mem h a d := by
  obtain ⟨S, hs⟩ := w.add (w.pair a d) R
  have u : sub M.mem R S := fun i f => (hs i).mpr (.inl f)
  refine ⟨S, ?_, (w.row_iff.mpr ((hs _).mpr (.inr rfl)))⟩
  intro r hr
  rcases (hs r).mp hr with h' | rfl
  · exact enlarge u g h'
  · exact ⟨a,d,w.paired _ _, record_mono _ _ (fun _ _ => sub_row u) v⟩

theorem read_record {a d : D} (s : Eval M.mem h a d) :
    recordOK M.mem h (Eval M.mem h) a d := by
  obtain ⟨R, g, e⟩ := s
  obtain ⟨x,y,op,t⟩ := g _ (w.row_iff.mp e)
  obtain ⟨rfl,rfl⟩ := w.unpair.mp op
  exact record_mono _ _ (fun _ _ u => ⟨R,g,u⟩) t

theorem gather {x y d : D} {k : Nat} (e : step M.mem h (Eval M.mem h) x y d k) :
    ∃ R, graph M.mem h R ∧ step M.mem h (row M.mem R) x y d k := by
  unfold step at *
  split at e <;> try contradiction
  all_goals try exact ⟨w.zero, w.empty_graph, e⟩
  · obtain ⟨⟨A, a, p⟩, ⟨B, b, q⟩⟩ := e
    obtain ⟨R, g, u, v⟩ := w.combine a b
    exact ⟨R, g, sub_row u p, sub_row v q⟩
  · rcases e with ⟨A,a,p⟩ | ⟨B,b,q⟩
    · exact ⟨A,a,.inl p⟩
    · exact ⟨B,b,.inr q⟩
  · exact w.collect_graphs e
  · obtain ⟨z, hz, v, hv, p, R, g, e⟩ := e
    exact ⟨R,g,z,hz,v,hv,p,e⟩

end
end World
end SetLogic

/-! The eight original formula shapes satisfy their equations on arbitrary internal
graphs. Interpret the auxiliary predicate as empty. There is no external induction on
the codes, so formulas on the right may have nonstandard length. -/
namespace SetLogic.World
open Truth Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {h : D}
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
noncomputable section
include w

theorem numeral_iff {k : Nat} {x : D} : numeral M.mem k x ↔ x = w.num k := by
  induction k generalizing x with
  | zero => exact w.zero_iff
  | succ k ih =>
    simp only [numeral, succ, w.zero_iff, w.pair_iff, ih]
    rw [num, next]
    simp

theorem select_iff {k : Nat} {r x y : D} {P : D → D → Prop} :
    select M.mem h P (w.num k) x y r ↔ step M.mem h P x y r k := by
  simp only [select, w.numeral_iff, w.num_inj]
  unfold step
  split <;> simp_all <;> grind

theorem tagged_record {k : Nat} {r x y : D} {P : D → D → Prop} :
    recordOK M.mem h P (w.tag k x y) r ↔ M.mem r h ∧ step M.mem h P x y r k := by
  unfold recordOK tag
  constructor
  · rintro ⟨hr, t, p, u, a, b, v, e⟩
    obtain ⟨rfl, rfl⟩ := w.unpair.mp u
    obtain ⟨rfl, rfl⟩ := w.unpair.mp v
    exact ⟨hr, w.select_iff.mp e⟩
  · rintro ⟨hr, e⟩
    exact ⟨hr, _, _, w.paired _ _, x, y, w.paired _ _, w.select_iff.mpr e⟩

theorem eval_step {k : Nat} {r x y : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag k x y) r ↔ step M.mem h (Eval M.mem h) x y r k := by
  constructor
  · exact fun e => (w.tagged_record.mp (w.read_record e)).2
  · intro e
    obtain ⟨R,g,b⟩ := w.gather e
    exact w.insert_record g (w.tagged_record.mpr ⟨hr,b⟩)

theorem child_iff {r z a : D} (hr : M.mem r h) (hz : M.mem z h) :
    child M.mem h (Eval M.mem h) a r z ↔ Eval M.mem h a (w.pair z r) := by
  simp only [child, w.pair_iff]
  constructor
  · rintro ⟨v, _, rfl, q⟩
    exact q
  · exact fun q => ⟨_,w.pair_mem hz hr,rfl,q⟩

theorem eval_mem {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 0 x y) r ↔ atom M.mem h x y r := w.eval_step hr
theorem eval_nmem {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 1 x y) r ↔ ¬ atom M.mem h x y r := w.eval_step hr
theorem eval_and {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 2 x y) r ↔ Eval M.mem h x r ∧ Eval M.mem h y r := w.eval_step hr
theorem eval_or {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 3 x y) r ↔ Eval M.mem h x r ∨ Eval M.mem h y r := w.eval_step hr
theorem eval_ad {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 8 x y) r ↔ False := w.eval_step hr
theorem eval_nad {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 9 x y) r ↔ True := w.eval_step hr

theorem eval_all {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 6 x y) r ↔ ∀ z, M.mem z h → Eval M.mem h x (w.pair z r) := by
  rw [w.eval_step hr, step]
  exact ⟨fun f z hz => (w.child_iff hr hz).mp (f z hz),
         fun f z hz => (w.child_iff hr hz).mpr (f z hz)⟩

theorem eval_ex {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 7 x y) r ↔ ∃ z, M.mem z h ∧ Eval M.mem h x (w.pair z r) := by
  rw [w.eval_step hr, step]
  exact ⟨fun f => f.imp fun _ ⟨e,q⟩ => ⟨e,(w.child_iff hr e).mp q⟩,
         fun f => f.imp fun _ ⟨e,q⟩ => ⟨e,(w.child_iff hr e).mpr q⟩⟩

end
end SetLogic.World

/-! The environment may be any member of h. Returning the empty set on lookup failure
makes the renaming laws valid for every environment. The comparison of bounded
formulas with the verification table separately proves success of the original lookup. -/
/-! The two possible lookup results already lie in h. Induct on the stack
with both immediate membership levels in the bounded invariant, so that
the second component of a Kuratowski pair can be used at the next step. -/
namespace SetLogic.World
open Seven Seven.Recode Seven.Graph Formula
variable {D : Type} {M : Model D} {h g i r x y f a b : D}

theorem bare_zero (u₀ : LocalRules (onDomain M h)) (em : Extensional M) (s : Interior M h table)
    (hg : M.mem g h) (hr : M.mem r h)
    (z : Graph.empty M.mem g) (p : Graph.ordered M.mem r b a) :
    RawRead M.mem h g r x ↔ x = b := by
  refine ⟨fun w => w.zero em s.trans z p, ?_⟩
  rintro rfl
  let G : {x // M.mem x h} := ⟨g,hg⟩
  let R : {x // M.mem x h} := ⟨r,hr⟩
  let B : {x // M.mem x h} := ⟨x,left_part s.trans hr p⟩
  let A : {x // M.mem x h} := ⟨a,right_part s.trans hr p⟩
  have iz : Graph.empty (onDomain M h).mem G := fun w => z w.val
  have ui := index_zero_v (domain_valid s) (ext_domain em s.trans) iz iz
  have lr := u₀.read_zero (x := B) iz ((ordered_domain s.trans R B A).mpr p)
  exact (rawRead_in em s.trans G R B).mpr ⟨G, ui, lr.mpr (.refl _ _)⟩

theorem bare_succ (u₀ : LocalRules (onDomain M h)) (em : Extensional M) (s : Interior M h table)
    (hg : M.mem g h) (hr : M.mem r h)
    (u : succ M.mem g f) (p : Graph.ordered M.mem r b a) :
    RawRead M.mem h g r x ↔ RawRead M.mem h f a x := by
  refine ⟨fun w => w.down em s.trans u p, ?_⟩
  intro w
  obtain ⟨z,hz,o⟩ := u
  let G : {x // M.mem x h} := ⟨g,hg⟩
  let R : {x // M.mem x h} := ⟨r,hr⟩
  let B : {x // M.mem x h} := ⟨b,left_part s.trans hr p⟩
  let A : {x // M.mem x h} := ⟨a,right_part s.trans hr p⟩
  let F : {x // M.mem x h} := ⟨f,w.1⟩
  let X : {x // M.mem x h} := ⟨x,w.2.2.1⟩
  let Z : {x // M.mem x h} := ⟨z,left_part s.trans hg o⟩
  have sg : succ (onDomain M h).mem G F :=
    ⟨Z, fun w => hz w.val, (ordered_domain s.trans G Z F).mpr o⟩
  obtain ⟨i,t,l⟩ := (rawRead_in em s.trans F A X).mp w
  obtain ⟨j,j₁⟩ := (domain_valid s).singleton i
  have h₁ := index_succ_v (domain_valid s) (ext_domain em s.trans) sg j₁ t
  have h₂ := u₀.read_next (x := X) j₁ ((ordered_domain s.trans R B A).mpr p)
  exact (rawRead_in em s.trans G R X).mpr ⟨j,h₁,h₂.mpr l⟩

/-- The stack and both possible answers are supported by h. -/
def readOK (m : D → D → Prop) (h r : D) : Prop :=
  ∀ g, m g h → ∀ x, m x h → ∀ y, m y h →
    RawRead m h g r x → RawRead m h g r y → x = y

def dReadOK : Defines .bounded (n := 2)
    (fun _ M ρ => readOK M.mem (ρ 1) (ρ 0)) := by
  unfold readOK
  repeat' first | apply dReadVar | formula_step

def dReadBoth : Defines .bounded (n := 2)
    (fun _ M ρ => readOK M.mem (ρ 1) (ρ 0) ∧
      ∀ u, M.mem u (ρ 0) → readOK M.mem (ρ 1) u) :=
  dReadOK.conj (Defines.ball (Formula.Index.var 0) (dReadOK.place (cons 0 (one 2))))

theorem bounded_raw {assumptions : Prop} [checking : CheckingTheory M assumptions]
    (w : World M h assumptions) (p : RawRead M.mem h g r x) (q : RawRead M.mem h g r y) : x = y := by
  have a (t : D) : readOK M.mem h t ∧ ∀ u, M.mem u t → readOK M.mem h u := by
    have ind := checking.induction w.base dReadBoth.form dReadBoth.valid (one h)
    simp only [dReadBoth.spec M w.ext] at ind
    apply ind _ t
    intro z ih
    refine ⟨?_,fun u hu => (ih u hu).1⟩
    intro f _ v _ b _ s d
    rcases s.split w.ext w.part.trans with ⟨i,_,l⟩ | ⟨j,y,c,u,k,l⟩
    · exact (d.zero w.ext w.part.trans i l).symm
    · obtain ⟨m,mz,v',vm,e⟩ := right_path k
      change c = v' at e
      have cc : M.mem c m := e.symm ▸ vm
      have l' := d.down w.ext w.part.trans u k
      exact (ih m mz).2 c cc j l.1 v l.2.2.1 b l'.2.2.1 l l'
  exact (a r).1 g p.1 x p.2.2.1 y q.2.2.1 p q

end SetLogic.World

namespace SetLogic.World
open Seven Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
noncomputable section
include w

theorem read_exists (i r : D) : ∃ x, Truth.read M.mem h i r x := by
  by_cases p : ∃ x, RawRead M.mem h i r x
  · obtain ⟨x, e⟩ := p
    exact ⟨x,e.2.2.1,.inl e⟩
  · exact ⟨w.zero,w.zero_mem,.inr ⟨w.empty_zero, fun ⟨x,_,e⟩ => p ⟨x,e⟩⟩⟩

def get (i r : D) : D := (w.read_exists i r).choose
theorem reading (i r : D) : Truth.read M.mem h i r (w.get i r) := (w.read_exists i r).choose_spec
theorem get_mem (i r : D) : M.mem (w.get i r) h := (w.reading i r).1

theorem unique_read {i r x y : D} (a : Truth.read M.mem h i r x)
    (b : Truth.read M.mem h i r y) : x = y := by
  rcases a.2 with c | ⟨c,u⟩ <;> rcases b.2 with d | ⟨d,v⟩
  · exact w.bounded_raw c d
  · exact (v ⟨x,a.1,c⟩).elim
  · exact (u ⟨y,b.1,d⟩).elim
  · exact w.eq (empty_same c d)

theorem read_iff {i r x : D} : Truth.read M.mem h i r x ↔ w.get i r = x :=
  ⟨w.unique_read (w.reading i r), fun e => e ▸ w.reading i r⟩

theorem get_of_raw {i r x : D} (p : RawRead M.mem h i r x) : w.get i r = x :=
  w.read_iff.mp ⟨p.2.2.1,.inl p⟩

theorem raw_head {x r y : D} (hx : M.mem x h) (hr : M.mem r h) :
    RawRead M.mem h w.zero (w.pair x r) y ↔ y = x :=
  bare_zero w.local_rules w.ext w.part w.zero_mem (w.pair_mem hx hr) w.empty_zero (w.paired _ _)

theorem raw_tail (i : D) {x r y : D} (hx : M.mem x h) (hr : M.mem r h) :
    RawRead M.mem h (w.next i) (w.pair x r) y ↔ RawRead M.mem h i r y := by
  by_cases hi : M.mem i h
  · exact bare_succ w.local_rules w.ext w.part (w.pair_mem w.zero_mem hi) (w.pair_mem hx hr)
      ⟨w.zero,w.empty_zero,w.paired _ _⟩ (w.paired _ _)
  · exact ⟨fun e => (hi (w.pair_parts e.1).2).elim, fun e => (hi e.1).elim⟩

theorem get_zero {x r : D} (hx : M.mem x h) (hr : M.mem r h) :
    w.get w.zero (w.pair x r) = x :=
  w.get_of_raw ((w.raw_head hx hr).mpr rfl)

theorem get_next (i : D) {x r : D} (hx : M.mem x h) (hr : M.mem r h) :
    w.get (w.next i) (w.pair x r) = w.get i r := by
  apply w.read_iff.mp
  simp only [Truth.read, w.raw_tail i hx hr]
  exact w.reading _ _

theorem atom_iff {i j d : D} :
    atom M.mem h i j d ↔ M.mem (w.get i d) (w.get j d) := by
  constructor
  · rintro ⟨x,_,y,_,r,s,e⟩
    rw [w.read_iff.mp r, w.read_iff.mp s]
    exact e
  · exact fun e => ⟨_,w.get_mem _ _,_,w.get_mem _ _,w.reading _ _,w.reading _ _,e⟩

theorem mem_iff {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 0 x y) r ↔ M.mem (w.get x r) (w.get y r) :=
  (w.eval_mem hr).trans w.atom_iff
theorem nmem_iff {x y r : D} (hr : M.mem r h) :
    Eval M.mem h (w.tag 1 x y) r ↔ ¬ M.mem (w.get x r) (w.get y r) :=
  (w.eval_nmem hr).trans (not_congr w.atom_iff)

theorem eval_ball {x a d : D} (hd : M.mem d h) :
    Eval M.mem h (w.tag 6 (w.tag 3 (w.tag 1 w.zero (w.next x)) a) w.zero) d ↔
      ∀ z, M.mem z (w.get x d) → Eval M.mem h a (w.pair z d) := by
  rw [w.eval_all hd]
  have f (z) (hz : M.mem z h) :
      Eval M.mem h (w.tag 3 (w.tag 1 w.zero (w.next x)) a) (w.pair z d) ↔
      (M.mem z (w.get x d) → Eval M.mem h a (w.pair z d)) := by
    rw [w.eval_or (w.pair_mem hz hd), w.nmem_iff (w.pair_mem hz hd),
        w.get_zero hz hd, w.get_next _ hz hd]
    grind
  exact ⟨fun p z hz => (f z (w.part.trans (w.get_mem _ _) hz)).mp
    (p z (w.part.trans (w.get_mem _ _) hz)) hz, fun p z hz => (f z hz).mpr (p z)⟩

theorem eval_bex {x a d : D} (hd : M.mem d h) :
    Eval M.mem h (w.tag 7 (w.tag 2 (w.tag 0 w.zero (w.next x)) a) w.zero) d ↔
      ∃ z, M.mem z (w.get x d) ∧ Eval M.mem h a (w.pair z d) := by
  rw [w.eval_ex hd]
  constructor
  · rintro ⟨z,hz,e⟩
    rw [w.eval_and (w.pair_mem hz hd), w.mem_iff (w.pair_mem hz hd),
        w.get_zero hz hd, w.get_next _ hz hd] at e
    exact ⟨z,e⟩
  · rintro ⟨z,hz,e⟩
    have g := w.part.trans (w.get_mem _ _) hz
    refine ⟨z,g,?_⟩
    rw [w.eval_and (w.pair_mem g hd), w.mem_iff (w.pair_mem g hd),
        w.get_zero g hd, w.get_next _ g hd]
    exact ⟨hz,e⟩

end
end SetLogic.World

/-! Introduce a fixed number of local variables individually. Each rule has its own
name. -/
namespace SetLogic.Horn.Rules
open Raw Pat
def mk0 (f : Pat 0 × List (Pat 0)) : Clause :=
  let g := f
  ⟨0,g.1,g.2⟩
def mk1 (f : Pat 1 → Pat 1 × List (Pat 1)) : Clause :=
  let g := f (.var 0)
  ⟨1,g.1,g.2⟩
def mk2 (f : Pat 2 → Pat 2 → Pat 2 × List (Pat 2)) : Clause :=
  let g := f (.var 0) (.var 1)
  ⟨2,g.1,g.2⟩
def mk3 (f : Pat 3 → Pat 3 → Pat 3 → Pat 3 × List (Pat 3)) : Clause :=
  let g := f (.var 0) (.var 1) (.var 2)
  ⟨3,g.1,g.2⟩
def mk4 (f : Pat 4 → Pat 4 → Pat 4 → Pat 4 → Pat 4 × List (Pat 4)) : Clause :=
  let g := f (.var 0) (.var 1) (.var 2) (.var 3)
  ⟨4,g.1,g.2⟩
def mk5 (f : Pat 5 → Pat 5 → Pat 5 → Pat 5 → Pat 5 → Pat 5 × List (Pat 5)) : Clause :=
  let g := f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  ⟨5,g.1,g.2⟩
def mk6 (f : Pat 6 → Pat 6 → Pat 6 → Pat 6 → Pat 6 → Pat 6 → Pat 6 × List (Pat 6)) : Clause :=
  let g := f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  ⟨6,g.1,g.2⟩
def mk7 (f : Pat 7 → Pat 7 → Pat 7 → Pat 7 → Pat 7 → Pat 7 → Pat 7 → Pat 7 × List (Pat 7)) : Clause :=
  let g := f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
  ⟨7,g.1,g.2⟩
def mk8 (f : Pat 8 → Pat 8 → Pat 8 → Pat 8 → Pat 8 → Pat 8 → Pat 8 → Pat 8 → Pat 8 × List (Pat 8)) : Clause :=
  let g := f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
  ⟨8,g.1,g.2⟩
def mk9 (f : Pat 9 → Pat 9 → Pat 9 → Pat 9 → Pat 9 → Pat 9 → Pat 9 → Pat 9 → Pat 9 → Pat 9 × List (Pat 9)) : Clause :=
  let g := f (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
  ⟨9,g.1,g.2⟩

def zeroNat : Clause := mk0 
  (num z, [])
def succNat : Clause := mk1 fun n => 
  (num (s n), [num n])
def zeroVar : Clause := mk1 fun n => 
  (variableAt (s n) z, [num n])
def succVar : Clause := mk2 fun n i => 
  (variableAt (s n) (s i), [variableAt n i])

def numbers : Program := [zeroNat, succNat, zeroVar, succVar]

def formulaMem : Clause := mk3 fun n i j => 
  (formula n (mem i j), [variableAt n i, variableAt n j])
def formulaNmem : Clause := mk3 fun n i j => 
  (formula n (nmem i j), [variableAt n i, variableAt n j])
def formulaAd : Clause := mk2 fun n i => 
  (formula n (ad i), [variableAt n i])
def formulaNad : Clause := mk2 fun n i => 
  (formula n (nad i), [variableAt n i])
def formulaBoth : Clause := mk3 fun n a b => 
  (formula n (both a b), [formula n a, formula n b])
def formulaEither : Clause := mk3 fun n a b => 
  (formula n (either a b), [formula n a, formula n b])
def formulaEvery : Clause := mk2 fun n a => 
  (formula n (every a), [formula (s n) a])
def formulaExists₁ : Clause := mk2 fun n a => 
  (formula n (exists₁ a), [formula (s n) a])

def formulaRules : Program := [formulaMem, formulaNmem, formulaAd, formulaNad, formulaBoth, formulaEither, formulaEvery, formulaExists₁]

def pureFormMem : Clause := mk3 fun n i j => 
  (pureForm n (mem i j), [variableAt n i, variableAt n j])
def pureFormNmem : Clause := mk3 fun n i j => 
  (pureForm n (nmem i j), [variableAt n i, variableAt n j])
def pureFormBoth : Clause := mk3 fun n a b => 
  (pureForm n (both a b), [pureForm n a, pureForm n b])
def pureFormEither : Clause := mk3 fun n a b => 
  (pureForm n (either a b), [pureForm n a, pureForm n b])
def pureFormEvery : Clause := mk2 fun n a => 
  (pureForm n (every a), [pureForm (s n) a])
def pureFormExists₁ : Clause := mk2 fun n a => 
  (pureForm n (exists₁ a), [pureForm (s n) a])

def pureRules : Program := [pureFormMem, pureFormNmem, pureFormBoth, pureFormEither, pureFormEvery, pureFormExists₁]

def boundedMem : Clause := mk3 fun n i j => 
  (bounded n (mem i j) (mem i j) (nmem i j), [variableAt n i, variableAt n j])
def boundedNmem : Clause := mk3 fun n i j => 
  (bounded n (nmem i j) (nmem i j) (mem i j), [variableAt n i, variableAt n j])
def boundedBoth : Clause := mk7 fun n a b p q u v => 
  (bounded n (both a b) (both p u) (either q v), [bounded n a p q, bounded n b u v])
def boundedEither : Clause := mk7 fun n a b p q u v => 
  (bounded n (either a b) (either p u) (both q v), [bounded n a p q, bounded n b u v])
def boundedBall : Clause := mk5 fun n x a p q => 
  (bounded n (Raw.ball x a) (bany x p) (bone x q), [variableAt n x, bounded (s n) a p q])
def boundedBex : Clause := mk5 fun n x a p q => 
  (bounded n (Raw.bex x a) (bone x p) (bany x q), [variableAt n x, bounded (s n) a p q])

def boundedRules : Program := [boundedMem, boundedNmem, boundedBoth, boundedEither, boundedBall, boundedBex]

end SetLogic.Horn.Rules
