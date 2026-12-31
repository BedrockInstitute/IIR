module

public import IIR.SetTheory.FiniteFragments

@[expose] public section

set_option autoImplicit false

/-! Binary representations of the original formulas, auxiliary operations and proof
facts. Tags, variables and arities all use s(i) = ⟨∅,i⟩. Translation to the singleton
successor of the seven-clause table requires a separate proof. -/
namespace SetLogic.Horn.Raw
open Pat
variable {k n : Nat}

def z : Pat k := .nil
def s (x : Pat k) := join z x
def lit : Nat → Pat k
  | 0 => z
  | i+1 => s (lit i)

def tag (i : Nat) (x y : Pat k) := join (lit i) (join x y)

def mem (i j : Pat k) := tag 0 i j
def nmem (i j : Pat k) := tag 1 i j
def both (a b : Pat k) := tag 2 a b
def either (a b : Pat k) := tag 3 a b
def bany (x a : Pat k) := tag 4 x a
def bone (x a : Pat k) := tag 5 x a
def every (a : Pat k) := tag 6 a z
def exists₁ (a : Pat k) := tag 7 a z
def ad (i : Pat k) := tag 8 i z
def nad (i : Pat k) := tag 9 i z
def ball (x a : Pat k) := every (either (nmem z (s x)) a)
def bex (x a : Pat k) := exists₁ (both (mem z (s x)) a)

def form : {n : Nat} → F n → Pat k
  | _, .mem i j => mem (lit i.val) (lit j.val)
  | _, .nmem i j => nmem (lit i.val) (lit j.val)
  | _, .ad i => ad (lit i.val)
  | _, .nad i => nad (lit i.val)
  | _, .and a b => both (form a) (form b)
  | _, .or a b => either (form a) (form b)
  | _, .all a => every (form a)
  | _, .ex a => exists₁ (form a)

def seq : Seq n → Pat k
  | [] => z
  | a :: t => join (form a) (seq t)

def one (a : Pat k) := join a z

def shift : Pat k := z
def shift₂ : Pat k := s z
def assign (x : Pat k) := join (lit 1) x
def under (r : Pat k) := join (lit 2) r

def fact (i : Nat) (p : Pat k) := join (lit i) p
def num (n : Pat k) := fact 0 n
def variableAt (n x : Pat k) := fact 1 (join n x)
def formula (n a : Pat k) := fact 2 (join n a)
def pureForm (n a : Pat k) := fact 3 (join n a)
/-- A is the expanded formula. The bounded syntax supplies its positive and negative
codes p and q. -/
def bounded (n a p q : Pat k) := fact 4 (join n (join a (join p q)))
def dual (a b : Pat k) := fact 5 (join a b)
def move (r x y : Pat k) := fact 6 (join r (join x y))
def rename (r a b : Pat k) := fact 7 (join r (join a b))
def closure (n a b : Pat k) := fact 8 (join n (join a b))
def lifted (g d : Pat k) := fact 9 (join g d)
def present (a g : Pat k) := fact 10 (join a g)
def subset (g d : Pat k) := fact 11 (join g d)
def many (n g : Pat k) := fact 12 (join n g)
def base (a : Pat k) := fact 13 a
def axiomOf (a : Pat k) := fact 14 a
def derive (n g : Pat k) := fact 15 (join n g)
def scopeOut (d a b : Pat k) := fact 16 (join d (join a b))
def fragment (a : Pat k) := fact 17 a
def members (n i a b : Pat k) := fact 18 (join n (join i (join a b)))

def target (Γ : Seq n) : Word := derive (lit n) (seq Γ)
def refute : Word := target (n := 0) []

end SetLogic.Horn.Raw

/-! Match binary codes with singleton-successor codes row by row. The two kinds of
references in the translation have separate witnessing tables. -/

namespace SetLogic.Seven.Recode
open Graph
variable {D : Type} (m : D → D → Prop)

def succ (r g : D) : Prop := ∃ z, Graph.empty m z ∧ Graph.ordered m r z g
def numeral : Nat → D → Prop
  | 0, g => Graph.empty m g
  | n+1, r => ∃ g, succ m r g ∧ numeral n g

def binary (n : Nat) (r g h : D) : Prop :=
  ∃ t q, numeral m n t ∧ Graph.ordered m r t q ∧ Graph.ordered m q g h

def row (I g i : D) : Prop := ∃ r, m r I ∧ Graph.ordered m r g i
def Rows (I : D) (F : D → D → Prop) : Prop :=
  ∀ r, m r I → ∃ g i, Graph.ordered m r g i ∧ F g i

def indexAt (I g i : D) : Prop :=
  (Graph.empty m g ∧ Graph.empty m i) ∨
  ∃ f j, succ m g f ∧ Graph.single m i j ∧ row m I f j

def IndexRows (I : D) : Prop := Rows m I (indexAt m I)
def Index (g i : D) : Prop := ∃ I, IndexRows m I ∧ row m I g i

/-- Each of u and v specifies whether the corresponding argument is looked up in the
index table or the subformula table. -/
def matchAt (n : Nat) (u v g i : D) : Prop :=
  ∃ x y a b, binary m n g x y ∧ Graph.shape m n i a b ∧ row m u x a ∧ row m v y b

def codeAt (I R g i : D) : Prop :=
  matchAt m 0 I I g i ∨ matchAt m 1 I I g i ∨ matchAt m 2 R R g i ∨
  matchAt m 3 R R g i ∨ matchAt m 4 I R g i ∨ matchAt m 5 I R g i

def CodeRows (I R : D) : Prop := Rows m R (codeAt m I R)
def Code (g i : D) : Prop := ∃ I R, IndexRows m I ∧ CodeRows m I R ∧ row m R g i

end SetLogic.Seven.Recode

/-! Quantifier bounds for the decoding table. Both coordinates of an ordered pair are
found in its double union. -/

namespace SetLogic.Seven.Recode
open Graph Formula Expr
variable {n : Nat} {v x y : Val n}

def dEmpty (z : Formula.Index v) :
    Defines .bounded (n := n) (fun D M ρ => Graph.empty M.mem (v D M ρ)) :=
  ⟨_, (Seven.empty z.pos).cert, fun M _ ρ => by rw [z.read]; exact holds_empty M ρ z.pos⟩

def dSingle (a : Formula.Index v) (b : Formula.Index x) :
    Defines .bounded (n := n) (fun D M ρ => Graph.single M.mem (v D M ρ) (x D M ρ)) :=
  ⟨_, (Seven.single a.pos b.pos).cert, fun M _ ρ => by
    rw [a.read, b.read]; exact holds_single M ρ a.pos b.pos⟩

def dOrdered (a : Formula.Index v) (b : Formula.Index x) (d : Formula.Index y) :
    Defines .bounded (n := n)
      (fun D M ρ => Graph.ordered M.mem (v D M ρ) (x D M ρ) (y D M ρ)) :=
  ⟨_, (Seven.ordered a.pos b.pos d.pos).cert, fun M _ ρ => by
    rw [a.read, b.read, d.read]; exact holds_ordered M ρ a.pos b.pos d.pos⟩

abbrev Body₂ (n : Nat) := (D : Type) → Model D → (Fin n → D) → D → D → Prop

def parts {D : Type} (m : D → D → Prop) (r : D) (K : D → D → Prop) : Prop :=
  ∃ x y, Graph.ordered m r x y ∧ K x y

def unpacked (p : Body₂ n) : Rel (n+4) :=
  fun D M ρ => p D M (fun i => ρ i.succ.succ.succ.succ) (ρ 2) (ρ 0)

def dParts {p : Body₂ n} (a : Formula.Index v) (g : Defines .bounded (unpacked p)) :
    Defines .bounded (n := n) (fun D M ρ => parts M.mem (v D M ρ) (p D M ρ)) := by
  let body : Expr (n+4) := ⟨g.form, g.valid⟩
  let f := Seven.unpack a.pos (fun _ _ _ => body)
  refine ⟨f.form, f.cert, fun M e ρ => ?_⟩
  rw [a.read]
  have q : Holds M ρ f ↔ Graph.unpack M.mem (ρ a.pos) (p _ M ρ) := by
    have gi (σ : Fin (n+4) → _) : Holds M σ body ↔ unpacked p _ M σ := g.spec M e σ
    simp [f, Seven.unpack, exUnion, ex₁, gi, Graph.unpack, Graph.someIn, unpacked] <;> rfl
  refine q.trans ⟨?_, ?_⟩
  · rintro ⟨_, _, x, _, _, _, y, _, k⟩
    exact ⟨x, y, k⟩
  · rintro ⟨x, y, h, k⟩
    exact h.unpack_intro k

end SetLogic.Seven.Recode

/-! Compile a bounded check of the index correspondence table, retaining the outer
existential quantifier over the table. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {n : Nat} {v x y : Val n}

def dRow (a : Formula.Index v) (b : Formula.Index x) (d : Formula.Index y) :
    Defines .bounded (n := n)
      (fun D M ρ => row M.mem (v D M ρ) (x D M ρ) (y D M ρ)) := by
  unfold row
  apply Defines.bex a
  unfold enter
  apply dOrdered (Formula.Index.var 0)
  · exact ⟨b.pos.succ, fun D M ρ => b.read D M (fun i => ρ i.succ)⟩
  · exact ⟨d.pos.succ, fun D M ρ => d.read D M (fun i => ρ i.succ)⟩

def dIndexAt : Defines .bounded (n := 3)
    (fun _ M ρ => indexAt M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  let q : Rel 3 := fun _ M ρ =>
    (Graph.empty M.mem (ρ 1) ∧ Graph.empty M.mem (ρ 2)) ∨
    parts M.mem (ρ 1) fun z f => Graph.empty M.mem z ∧
      ∃ j, M.mem j (ρ 2) ∧ Graph.single M.mem (ρ 2) j ∧ row M.mem (ρ 0) f j
  have g : Defines .bounded q := by
    unfold q
    repeat' first | apply dParts | apply dEmpty | apply dSingle | apply dRow | unfold unpacked | formula_step
  refine g.change (fun M _ ρ => or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨z,f,hz,ze,j,_,s,r⟩
    exact ⟨f,j,⟨z,ze,hz⟩,s,r⟩
  · rintro ⟨f,j,⟨z,ze,hz⟩,s,r⟩
    exact ⟨z,f,hz,ze,j,s.1,s,r⟩

def dIndexRows : Defines .bounded (n := 1) (fun _ M ρ => IndexRows M.mem (ρ 0)) := by
  unfold IndexRows Rows
  apply Defines.ball (Formula.Index.var 0)
  unfold enter
  change Defines .bounded (fun _ M ρ => parts M.mem (ρ 0) (indexAt M.mem (ρ 1)))
  apply dParts (Formula.Index.var 0)
  exact dIndexAt.place (cons 5 (cons 2 (cons 0 Fin.elim0)))

def dIndex : Defines .unbounded (n := 2) (fun _ M ρ => Index M.mem (ρ 0) (ρ 1)) := by
  unfold Index
  apply Defines.ex
  unfold enter
  apply Defines.conj
  · exact (dIndexRows.place (fun _ => 0)).weaken
  · exact (dRow (.var 0) (.var 1) (.var 2)).weaken

end SetLogic.Seven.Recode

/-! Operations on the correspondence table. Ambient extensionality is needed only to
turn mutual inclusion into equality of representatives. -/

namespace SetLogic.Seven.Recode
open Graph
variable {D : Type} {M : Model D} {m : D → D → Prop}
variable {x y p q a b I R : D}

theorem rep (em : Extensional M) (h : same M.mem x y) : x = y :=
  em _ _ (fun t => h.right (z := t))

theorem unpair (em : Extensional M)
    (h : Graph.ordered M.mem p x y) (g : Graph.ordered M.mem p a b) :
    x = a ∧ y = b :=
  ⟨rep em (ordered_unique h g).1, rep em (ordered_unique h g).2⟩

theorem pair_unique (em : Extensional M)
    (h : Graph.ordered M.mem p x y) (g : Graph.ordered M.mem q x y) : p = q :=
  rep em (ordered_same (fun _ _ _ e => rep em e ▸ id) h g (.refl _ _) (.refl _ _))

theorem row.up (h : row m I x y) (e : sub m I R) : row m R x y := by
  obtain ⟨r, hr, p⟩ := h
  exact ⟨r, e _ hr, p⟩

theorem Rows.elim {F : D → D → Prop} (h : Rows M.mem R F) (em : Extensional M)
    (w : row M.mem R x y) : F x y := by
  obtain ⟨r, hr, p⟩ := w
  obtain ⟨_, _, q, f⟩ := h r hr
  obtain ⟨rfl, rfl⟩ := unpair em p q
  exact f

theorem kp_valid (k : KPRules M) : Valid M := valid_of_KP ((kp_rules M).mpr k)

theorem union_two (k : Valid M) (em : Extensional M) (I R : D) :
    ∃ T, ∀ z, M.mem z T ↔ M.mem z I ∨ M.mem z R := by
  obtain ⟨p, h, g, e⟩ := k.exact_pair I R
  obtain ⟨T, j⟩ := k.exact_union p
  refine ⟨T, fun z => (j z).trans ?_⟩
  constructor
  · rintro ⟨u, hu, hz⟩
    rcases e u hu with a | a
    · exact .inl (rep em a ▸ hz)
    · exact .inr (rep em a ▸ hz)
  · exact fun w => w.elim (fun f => ⟨I,h,f⟩) (fun f => ⟨R,g,f⟩)

theorem add (k : Valid M) (em : Extensional M) (I p : D) :
    ∃ T, sub M.mem I T ∧ M.mem p T ∧ ∀ r, M.mem r T → M.mem r I ∨ r = p := by
  obtain ⟨s, h, j⟩ := k.singleton p
  obtain ⟨T, t⟩ := union_two k em I s
  exact ⟨T, fun x w => (t x).mpr (.inl w), (t p).mpr (.inr h),
    fun r w => ((t r).mp w).imp_right (fun v => rep em (j _ v))⟩

end SetLogic.Seven.Recode

/-! An ordinal need only be transitive with transitive elements. Compare ordinals by
two applications of set induction and take least witnesses only for properties
definable in the original language. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

def closed (M : Model D) (a : D) :=
  ∀ x, M.mem x a → ∀ y, M.mem y x → M.mem y a

def Ordinal (M : Model D) (a : D) :=
  closed M a ∧ ∀ x, M.mem x a → closed M x

def Limit (M : Model D) (a : D) := Ordinal M a ∧ Infinite M a

def Omega (M : Model D) (a : D) := Limit M a ∧ ∀ b, M.mem b a → ¬ Limit M b

def dOrdinal (c : Formula.Class) : Defines c (n := 1)
    (fun _ M ρ => Ordinal M (ρ 0)) := by
  unfold Ordinal closed
  compile_formula

def atOrdinal {x : Val n} {c : Formula.Class} (u : Formula.Index x) :
    Defines c (n := n) (fun D M ρ => Ordinal M (x D M ρ)) :=
  at1 (P := fun _ => Ordinal) (dOrdinal c) u

def dWitness (c : Formula.Class) : Defines c (n := 1)
    (fun _ M ρ => ∃ x, M.mem x (ρ 0)) := by
  refine (Formula.dEmpty c).not.change ?_
  intro D M e ρ
  simp [Seven.Graph.empty]

def atWitness {x : Val n} {c : Formula.Class} (u : Formula.Index x) :
    Defines c (n := n) (fun D M ρ => ∃ y, M.mem y (x D M ρ)) :=
  at1 (P := fun _ M a => ∃ y, M.mem y a) (dWitness c) u

def dLimit (c : Formula.Class) : Defines c (n := 1)
    (fun _ M ρ => Limit M (ρ 0)) := by
  unfold Limit Infinite
  repeat' first | apply atOrdinal | apply atWitness | formula_step

def atLimit {x : Val n} {c : Formula.Class} (u : Formula.Index x) :
    Defines c (n := n) (fun D M ρ => Limit M (x D M ρ)) :=
  at1 (P := fun _ => Limit) (dLimit c) u

def dOmega (c : Formula.Class) : Defines c (n := 1)
    (fun _ M ρ => Omega M (ρ 0)) := by
  unfold Omega
  repeat' first | apply atLimit | formula_step

def dLinear : Defines .bounded (n := 2)
    (fun _ M ρ => Ordinal M (ρ 1) → Ordinal M (ρ 0) →
      M.mem (ρ 1) (ρ 0) ∨ ρ 1 = ρ 0 ∨ M.mem (ρ 0) (ρ 1)) := by
  repeat' first | apply atOrdinal | formula_step

def dCompare : Defines .unbounded (n := 1)
    (fun _ M ρ => ∀ y, Ordinal M (ρ 0) → Ordinal M y →
      M.mem (ρ 0) y ∨ ρ 0 = y ∨ M.mem y (ρ 0)) := by
  apply Defines.all
  exact dLinear.weaken

variable (K : KPRules M) (e : Extensional M)
include K e

theorem minimal {c : Formula.Class} {P : Rel (n+1)} (d : Defines c P) (ρ : Fin n → D)
    (h : ∃ x, P D M (cons x ρ)) :
    ∃ x, P D M (cons x ρ) ∧ ∀ y, M.mem y x → ¬ P D M (cons y ρ) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,t⟩ := h
  exact d.not.induction K e ρ (fun y ih p => bad ⟨y,p,ih⟩) x t

theorem no_self (x : D) : ¬M.mem x x := by
  have a : Defines .bounded (n := 1) (fun _ M ρ => ¬M.mem (ρ 0) (ρ 0)) := by compile_formula
  exact a.induction K e Fin.elim0 (fun y h p => h y p p) x

omit K e in
theorem Ordinal.lower {x y : D} (a : Ordinal M x) (h : M.mem y x) : Ordinal M y :=
  ⟨a.2 y h,fun z u => a.2 z (a.1 _ h _ u)⟩

theorem compare : ∀ x y, Ordinal M x → Ordinal M y → M.mem x y ∨ x = y ∨ M.mem y x := by
  apply dCompare.induction K e Fin.elim0
  intro x ix
  apply dLinear.induction K e (cons x Fin.elim0)
  intro y iy a b
  change Ordinal M x at a
  change Ordinal M y at b
  change M.mem x y ∨ x = y ∨ M.mem y x
  by_cases xy : M.mem x y
  · exact .inl xy
  by_cases yx : M.mem y x
  · exact .inr (.inr yx)
  refine .inr (.inl (e x y (fun z => ?_)))
  constructor
  · intro h
    rcases ix z h y (a.lower h) b with p|p|p
    · exact p
    · exact (yx (p ▸ h)).elim
    · exact (yx (a.1 z h y p)).elim
  · intro h
    rcases iy z h a (b.lower h) with p|p|p
    · exact (xy (b.1 z h x p)).elim
    · change x = z at p
      exact (xy (p.symm ▸ h)).elim
    · exact p

end SetLogic.Origin
