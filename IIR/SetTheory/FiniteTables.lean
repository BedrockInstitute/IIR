module

public import IIR.SetTheory.BoundedTruth

@[expose] public section

set_option autoImplicit false

/-! Separate the premise of three-block reflection, the witness and the same premise
inside the subdomain. The parameter list has arbitrary length. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

variable (A : F (n+3))

def Ask (M : Model D) (ρ : Fin n → D) :=
  ∀ x, ∃ y, ∀ t, Sat M (cons t (cons y (cons x ρ))) A

def Replies (M : Model D) (ρ : Fin n → D) (h : D) :=
  ∀ x, M.mem x h → ∃ y, M.mem y h ∧
    ∀ t, M.mem t h → Sat M (cons t (cons y (cons x ρ))) A

theorem reflects (M : Model D) (ρ : Fin n → D) (L : Fragment) :
    Sat M ρ (reflection L A) ↔
      (Ask A M ρ → ∃ h, Interior M h L ∧ Members M h ρ ∧ Replies A M ρ h) := by
  simp only [reflection, sat_imp, Sat, sat_inside,sat_parameters,sat_ball,sat_bex,sat_ren,
    cons_up, Ask, Replies]
  exact Iff.rfl

def down {ρ : Fin n → D} (a : Members M h ρ) (i : Fin n) :
    {x // M.mem x h} := ⟨ρ i,a i⟩

theorem relative (a : Matrix A) (th : Transitive M h) {ρ : Fin n → D}
    (v : Members M h ρ) :
    Ask A (onDomain M h) (down v) ↔ Replies A M ρ h := by
  simp only [Ask, Replies, Subtype.forall,Subtype.exists]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro p
  apply exists_congr
  intro y
  rw [← exists_prop]
  apply exists_congr
  intro q
  apply forall_congr'
  intro t
  apply forall_congr'
  intro r
  rw [sat_domain]
  have e : Subtype.val ∘ cons (⟨t,r⟩ : {x // M.mem x h})
       (cons ⟨y,q⟩ (cons ⟨x,p⟩ (down v))) = cons t (cons y (cons x ρ)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases <;> rfl
  rw [e]
  exact a.absolute th (((v.extend p).extend q).extend r)

theorem matched (r : Ren m n) (u : Fin n) {B : F n} (b : Matrix B) :
    Matrix (parameters r u B) := by
  induction m generalizing B with
  | zero => exact b
  | succ m ih => exact .both .pos (ih _ b)

theorem env (σ : Fin (n+1) → D) : cons (σ 0) (σ ∘ Fin.succ) = σ := by
  funext i
  cases i using Fin.cases <;> rfl

open OneMatrix

theorem joint (k : KPRules M) (hs : HasSix M) (σ : Fin n → D) :
    ∃ t, Interior M t six ∧ Members M t σ := by
  induction n with
  | zero =>
    obtain ⟨z,_⟩ := k.inf
    obtain ⟨t,_,i⟩ := hs z
    exact ⟨t,i,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨u,v,w⟩ := ih (σ ∘ Fin.succ)
    obtain ⟨p,g,r⟩ := k.pair (σ 0) u
    obtain ⟨t,j,i⟩ := hs p
    refine ⟨t,i,?_⟩
    rw [← env σ]
    exact Members.extend (fun l => i.trans (i.trans j r) (w l)) (i.trans j g)

end SetLogic.Slice

/-! Retain the original inputs from any specified set z and all their tests. Whenever
the current domain contains a domain satisfying the six clauses that has collected
those replies, require the universal test of the original matrix. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open OneMatrix (six)
variable (A : F (n+3))
/-- Variables in order are the final test, the reply, the question, the specified set
z and the parameters. -/
def old : F (n+4) := ren (up (up (up Fin.succ))) A

def part : F (n+3) := ball 2 (old A)

def ready : F (n+2) :=
  .and (inside 0 six) (parameters (n := n+1) Fin.succ 0
    (ball 1 (bex 1 (ren (up (up Fin.succ)) (part A)))))

def test : F (n+4) :=
  .and (imp (.mem 2 3) (wk (part A)))
    (imp (bex 0 (ren (up (fun i => i.succ.succ.succ)) (ready A)))
         (ball 0 (ren (up Fin.succ) (old A))))

theorem part_mat (a : Matrix A) : Matrix (part A) :=
  .every (a.rename _)

theorem ready_mat (a : Matrix A) : Matrix (ready A) :=
  .both (matrix_inside ..) (matched _ _ (.every (.some ((part_mat A a).rename _))))

theorem test_mat (a : Matrix A) : Matrix (test A) :=
  .both (.either Matrix.pos.dual ((part_mat A a).rename _))
    (.either (Matrix.some ((ready_mat A a).rename _)).dual
      (.every ((a.rename _).rename _)))

def Check (M : Model D) (σ : Fin (n+1) → D) (x y q : D) :=
  Sat M (cons q (cons y (cons x (σ ∘ Fin.succ)))) A

def Part (M : Model D) (σ : Fin (n+1) → D) (x y : D) :=
  ∀ q, M.mem q (σ 0) → Check A M σ x y q

def Ready (M : Model D) (σ : Fin (n+1) → D) (d : D) :=
  Interior M d six ∧ Members M d σ ∧
  ∀ x, M.mem x (σ 0) → ∃ y, M.mem y d ∧ Part A M σ x y

def Run (M : Model D) (σ : Fin (n+1) → D) (x y t : D) :=
  (M.mem x (σ 0) → Part A M σ x y) ∧
  ((∃ d, M.mem d t ∧ Ready A M σ d) → ∀ q, M.mem q t → Check A M σ x y q)

variable (M) (σ : Fin (n+1) → D)

theorem read_old (x y q : D) :
    Sat M (cons q (cons y (cons x σ))) (old A) ↔ Check A M σ x y q := by
  simp only [old,Check,sat_ren,cons_up]

theorem read_part (x y : D) :
    Sat M (cons y (cons x σ)) (part A) ↔ Part A M σ x y := by
  simp only [part,sat_ball,read_old,Part]
  exact Iff.rfl

theorem read_ready (d : D) :
    Sat M (cons d σ) (ready A) ↔ Ready A M σ d := by
  simp only [ready,sat_inside,sat_parameters,Sat,sat_ball,sat_bex,sat_ren,cons_up,Ready]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  exact forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y =>
    and_congr Iff.rfl (read_part M A σ x y)

theorem read_test (x y t : D) :
    Sat M (cons t (cons y (cons x σ))) (test A) ↔ Run A M σ x y t := by
  simp only [test,Sat,sat_imp,sat_wk,read_part,sat_bex,sat_ren,cons_up,sat_ball,Run]
  apply and_congr Iff.rfl
  exact imp_congr (exists_congr fun d => and_congr Iff.rfl (read_ready M A σ d))
    (forall_congr' fun q => imp_congr_right fun _ => read_old M A σ x y q)

end SetLogic.Slice

/-! Give row semantics independently of Fin, using mutual inclusion for an arbitrary
binary relation. -/

namespace SetLogic.Seven.Graph
variable {D : Type} (m : D → D → Prop)

def someIn (b : D) (P : D → Prop) : Prop := ∃ x, m x b ∧ P x
def allIn (b : D) (P : D → Prop) : Prop := ∀ x, m x b → P x
def sub (x y : D) : Prop := ∀ z, m z x → m z y
def same (x y : D) : Prop := sub m x y ∧ sub m y x
def empty (z : D) : Prop := ∀ w, ¬m w z
def single (z x : D) : Prop := m x z ∧ allIn m z (fun w => same m w x)
def exactPair (z x y : D) : Prop :=
  m x z ∧ m y z ∧ allIn m z (fun w => same m w x ∨ same m w y)
def ordered (z x y : D) : Prop :=
  someIn m z fun p => someIn m z fun q =>
    single m p x ∧ exactPair m q x y ∧ exactPair m z p q

def tag : Nat → D → D → Prop
  | 0, _, z => empty m z
  | k+1, A, z => someIn m A fun p => single m z p ∧ tag k A p

def tagged (k : Nat) (A r i j : D) : Prop :=
  someIn m A fun t => someIn m A fun q =>
    tag m k A t ∧ ordered m r t q ∧ ordered m q i j

def lookupRow (A r i d x : D) : Prop :=
  someIn m A fun t => someIn m A fun q => someIn m A fun s =>
    tag m 0 A t ∧ ordered m r t q ∧ ordered m q i s ∧ ordered m s d x

def truthRow (A r e d : D) : Prop := tagged m 1 A r e d
def lookup (A R i d x : D) : Prop := someIn m R fun r => lookupRow m A r i d x
def truth (A R e d : D) : Prop := someIn m R fun r => truthRow m A r e d

def here (A r : D) : Prop :=
  someIn m A fun i => someIn m A fun d => someIn m A fun x => someIn m A fun b =>
    lookupRow m A r i d x ∧ empty m i ∧ ordered m d x b

def there (A R r : D) : Prop :=
  someIn m A fun k => someIn m A fun i => someIn m A fun d => someIn m A fun x =>
    someIn m A fun y => someIn m A fun b =>
      lookupRow m A r k d x ∧ single m k i ∧ ordered m d y b ∧ lookup m A R i b x

def instruction (k : Nat) (A r : D) (K : D → D → D → Prop) : Prop :=
  someIn m A fun e => someIn m A fun i => someIn m A fun j => someIn m A fun d =>
    truthRow m A r e d ∧ tagged m k A e i j ∧ K i j d

def posRow (A R r : D) : Prop :=
  instruction m 0 A r fun i j d =>
    someIn m A fun x => someIn m A fun y =>
      lookup m A R i d x ∧ lookup m A R j d y ∧ m x y

def negRow (A R r : D) : Prop :=
  instruction m 1 A r fun i j d =>
    someIn m A fun x => someIn m A fun y =>
      lookup m A R i d x ∧ lookup m A R j d y ∧ ¬m x y

def andRow (A R r : D) : Prop :=
  instruction m 2 A r fun e f d => truth m A R e d ∧ truth m A R f d

def orRow (A R r : D) : Prop :=
  instruction m 3 A r fun e f d => truth m A R e d ∨ truth m A R f d

def pushed (A R e y d : D) : Prop :=
  someIn m A fun s => ordered m s y d ∧ truth m A R e s

def allRow (A R r : D) : Prop :=
  instruction m 4 A r fun i e d => someIn m A fun b =>
    lookup m A R i d b ∧ allIn m b (fun y => pushed m A R e y d)

def exRow (A R r : D) : Prop :=
  instruction m 5 A r fun i e d => someIn m A fun b =>
    lookup m A R i d b ∧ someIn m b (fun y => pushed m A R e y d)

def check (A R r : D) : Prop :=
  here m A r ∨ there m A R r ∨ posRow m A R r ∨ negRow m A R r ∨
  andRow m A R r ∨ orRow m A R r ∨ allRow m A R r ∨ exRow m A R r

def book (A R : D) : Prop := allIn m R (check m A R)

def unpack (p : D) (K : D → D → Prop) : Prop :=
  someIn m p fun u => someIn m u fun x =>
    someIn m p fun v => someIn m v fun y => ordered m p x y ∧ K x y

def pack (e x a Y : D) : Prop :=
  someIn m Y fun A => someIn m Y fun R => someIn m A fun v =>
    ordered m v x a ∧ book m A R ∧ truth m A R e v

def verify (q x Y : D) : Prop :=
  unpack m q fun e a =>
    someIn m Y fun y => someIn m Y fun A => someIn m Y fun R =>
      someIn m A fun v => someIn m A fun w =>
        ordered m v x a ∧ ordered m w y v ∧ book m A R ∧ truth m A R e w

def first (Y x p : D) : Prop :=
  unpack m p fun t q => empty m t ∧ verify m q x Y

def second (Y x p : D) : Prop :=
  unpack m p fun t q =>
    (someIn m t fun u => empty m u ∧ single m t u) ∧
    unpack m q fun e l => unpack m l fun f a => pack m e x a Y ∨ pack m f x a Y

def audit (Y x p : D) : Prop := first m Y x p ∨ second m Y x p

end SetLogic.Seven.Graph

namespace SetLogic.Seven
open Expr
variable {D : Type} (M : Model D) {n : Nat} (ρ : Fin n → D)

/-- Rewrite one formula at a time, keeping the environment for the next step available
before unfolding the outer formula. -/
def Holds (M : Model D) {n : Nat} (ρ : Fin n → D) (A : Expr n) : Prop := Sat M ρ A.form

@[simp] theorem holds_mem (x y : Fin n) :
    Holds M ρ (mem x y) ↔ M.mem (ρ x) (ρ y) := by
  simp only [Holds, mem, Sat]

@[simp] theorem holds_nmem (x y : Fin n) :
    Holds M ρ (nmem x y) ↔ ¬ M.mem (ρ x) (ρ y) := by
  simp only [Holds, nmem, Sat]

@[simp] theorem holds_conj (A B : Expr n) :
    Holds M ρ (conj A B) ↔ Holds M ρ A ∧ Holds M ρ B := by
  simp only [Holds, conj, Sat]

@[simp] theorem holds_disj (A B : Expr n) :
    Holds M ρ (disj A B) ↔ Holds M ρ A ∨ Holds M ρ B := by
  simp only [Holds, disj, Sat]

@[simp] theorem holds_each (x : Fin n) (A : Expr (n+1)) :
    Holds M ρ (each x A) ↔ ∀ z, M.mem z (ρ x) → Holds M (cons z ρ) A := by
  simp only [Holds, each, sat_ball]

@[simp] theorem holds_some (x : Fin n) (A : Expr (n+1)) :
    Holds M ρ (Expr.some x A) ↔ ∃ z, M.mem z (ρ x) ∧ Holds M (cons z ρ) A := by
  simp only [Holds, Expr.some, sat_bex]

@[simp] theorem holds_same (x y : Fin n) :
    Holds M ρ (same x y) ↔ Graph.same M.mem (ρ x) (ρ y) := by
  simp only [Holds, same, eqv, subeq, Graph.same, Graph.sub, sat_ball, Sat, cons_succ, cons_zero]

@[simp] theorem holds_empty (z : Fin n) :
    Holds M ρ (empty z) ↔ Graph.empty M.mem (ρ z) := by
  simp [empty, Graph.empty, all₁]

@[simp] theorem holds_single (z x : Fin n) :
    Holds M ρ (single z x) ↔ Graph.single M.mem (ρ z) (ρ x) := by
  simp [single, Graph.single, all₁, Graph.allIn]

@[simp] theorem holds_exactPair (z x y : Fin n) :
    Holds M ρ (exactPair z x y) ↔ Graph.exactPair M.mem (ρ z) (ρ x) (ρ y) := by
  simp [exactPair, Graph.exactPair, all₁, Graph.allIn]

@[simp] theorem holds_ordered (z x y : Fin n) :
    Holds M ρ (ordered z x y) ↔ Graph.ordered M.mem (ρ z) (ρ x) (ρ y) := by
  simp [ordered, Graph.ordered, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_tag (k : Nat) (A z : Fin n) :
    Holds M ρ (tag k A z) ↔ Graph.tag M.mem k (ρ A) (ρ z) := by
  induction k generalizing n with
  | zero => simp [tag, Graph.tag]
  | succ k ih => simp [tag, Graph.tag, ex₁, Graph.someIn, ih]

@[simp] theorem holds_tagged (k : Nat) (A r i j : Fin n) :
    Holds M ρ (tagged k A r i j) ↔ Graph.tagged M.mem k (ρ A) (ρ r) (ρ i) (ρ j) := by
  simp [tagged, Graph.tagged, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_lookupRow (A r i d x : Fin n) :
    Holds M ρ (lookupRow A r i d x) ↔ Graph.lookupRow M.mem (ρ A) (ρ r) (ρ i) (ρ d) (ρ x) := by
  simp [lookupRow, Graph.lookupRow, ex₃, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_truthRow (A r e d : Fin n) :
    Holds M ρ (truthRow A r e d) ↔ Graph.truthRow M.mem (ρ A) (ρ r) (ρ e) (ρ d) := by
  simp [truthRow, Graph.truthRow]

@[simp] theorem holds_lookup (A R i d x : Fin n) :
    Holds M ρ (lookup A R i d x) ↔ Graph.lookup M.mem (ρ A) (ρ R) (ρ i) (ρ d) (ρ x) := by
  simp [lookup, Graph.lookup, ex₁, Graph.someIn]

@[simp] theorem holds_truth (A R e d : Fin n) :
    Holds M ρ (truth A R e d) ↔ Graph.truth M.mem (ρ A) (ρ R) (ρ e) (ρ d) := by
  simp [truth, Graph.truth, ex₁, Graph.someIn]

@[simp] theorem holds_here (A r : Fin n) :
    Holds M ρ (here A r) ↔ Graph.here M.mem (ρ A) (ρ r) := by
  simp [here, Graph.here, ex₄, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_there (A R r : Fin n) :
    Holds M ρ (there A R r) ↔ Graph.there M.mem (ρ A) (ρ R) (ρ r) := by
  simp [there, Graph.there, ex₄, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_posRow (A R r : Fin n) :
    Holds M ρ (posRow A R r) ↔ Graph.posRow M.mem (ρ A) (ρ R) (ρ r) := by
  simp [posRow, Graph.posRow, instruction, Graph.instruction, ex₄, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_negRow (A R r : Fin n) :
    Holds M ρ (negRow A R r) ↔ Graph.negRow M.mem (ρ A) (ρ R) (ρ r) := by
  simp [negRow, Graph.negRow, instruction, Graph.instruction, ex₄, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_andRow (A R r : Fin n) :
    Holds M ρ (andRow A R r) ↔ Graph.andRow M.mem (ρ A) (ρ R) (ρ r) := by
  simp [andRow, Graph.andRow, instruction, Graph.instruction, ex₄, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_orRow (A R r : Fin n) :
    Holds M ρ (orRow A R r) ↔ Graph.orRow M.mem (ρ A) (ρ R) (ρ r) := by
  simp [orRow, Graph.orRow, instruction, Graph.instruction, ex₄, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_pushed (A R e y d : Fin n) :
    Holds M ρ (pushed A R e y d) ↔ Graph.pushed M.mem (ρ A) (ρ R) (ρ e) (ρ y) (ρ d) := by
  simp [pushed, Graph.pushed, ex₁, Graph.someIn]

@[simp] theorem holds_allRow (A R r : Fin n) :
    Holds M ρ (allRow A R r) ↔ Graph.allRow M.mem (ρ A) (ρ R) (ρ r) := by
  simp [allRow, Graph.allRow, instruction, Graph.instruction, ex₄, ex₂, ex₁, all₁, Graph.someIn, Graph.allIn] <;> rfl

@[simp] theorem holds_exRow (A R r : Fin n) :
    Holds M ρ (exRow A R r) ↔ Graph.exRow M.mem (ρ A) (ρ R) (ρ r) := by
  simp [exRow, Graph.exRow, instruction, Graph.instruction, ex₄, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_check (A R r : Fin n) :
    Holds M ρ (check A R r) ↔ Graph.check M.mem (ρ A) (ρ R) (ρ r) := by
  simp [check, Graph.check]

@[simp] theorem holds_book (A R : Fin n) :
    Holds M ρ (book A R) ↔ Graph.book M.mem (ρ A) (ρ R) := by
  simp [book, Graph.book, all₁, Graph.allIn]

@[simp] theorem holds_pack (e x a Y : Fin n) :
    Holds M ρ (pack e x a Y) ↔ Graph.pack M.mem (ρ e) (ρ x) (ρ a) (ρ Y) := by
  simp [pack, Graph.pack, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_verify (q x Y : Fin n) :
    Holds M ρ (verify q x Y) ↔ Graph.verify M.mem (ρ q) (ρ x) (ρ Y) := by
  simp [verify, Graph.verify, unpack, Graph.unpack, exUnion, ex₃, ex₂, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_first (Y x p : Fin n) :
    Holds M ρ (first Y x p) ↔ Graph.first M.mem (ρ Y) (ρ x) (ρ p) := by
  simp [first, Graph.first, unpack, Graph.unpack, exUnion, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_second (Y x p : Fin n) :
    Holds M ρ (second Y x p) ↔ Graph.second M.mem (ρ Y) (ρ x) (ρ p) := by
  simp [second, Graph.second, unpack, Graph.unpack, exUnion, ex₁, Graph.someIn] <;> rfl

@[simp] theorem holds_audit (Y x p : Fin n) :
    Holds M ρ (audit Y x p) ↔ Graph.audit M.mem (ρ Y) (ρ x) (ρ p) := by
  simp [audit, Graph.audit]

theorem sat_C (σ : Fin 3 → D) :
    Sat M σ C ↔ Graph.audit M.mem (σ 0) (σ 1) (σ 2) :=
  holds_audit M σ 0 1 2

theorem sat_sPair (σ : Fin 3 → D) :
    Sat M σ sPair.form ↔ Graph.same M.mem (σ 0) (σ 1) ∨ Graph.same M.mem (σ 0) (σ 2) := by
  change Holds M σ sPair ↔ _
  simp [sPair]

theorem sat_sUnion (σ : Fin 2 → D) :
    Sat M σ sUnion.form ↔ ∃ u, M.mem u (σ 1) ∧ M.mem (σ 0) u := by
  change Holds M σ sUnion ↔ _
  simp [sUnion, ex₁] <;> rfl

theorem sat_sRow (σ : Fin 2 → D) :
    Sat M σ sRow.form ↔ ∃ Y, M.mem Y (σ 1) ∧ ∃ A, M.mem A Y ∧ ∃ R, M.mem R Y ∧
      Graph.book M.mem A R ∧ M.mem (σ 0) R := by
  change Holds M σ sRow ↔ _
  simp [sRow, ex₂, ex₁] <;> rfl

theorem sat_sPack (σ : Fin 4 → D) :
    Sat M σ sPack.form ↔ ∃ Y, M.mem Y (σ 1) ∧ Graph.pack M.mem (σ 2) (σ 0) (σ 3) Y := by
  change Holds M σ sPack ↔ _
  simp [sPack, ex₁] <;> rfl

end SetLogic.Seven

/-! For any relation, ordered pairs decompose up to mutual inclusion. Congruence of
the constructor also uses the semantics of ext. Model equality need not coincide with
Lean equality. -/

namespace SetLogic.Seven.Graph
variable {D : Type} {m : D → D → Prop}
variable {x y z a b c p q r s : D}

/-- Substitution in the left argument as supplied by the axiom of extensionality. -/
def LeftSubst (m : D → D → Prop) : Prop :=
  ∀ ⦃x y z⦄, same m x y → m x z → m y z

theorem same.refl (m : D → D → Prop) (x : D) : same m x x :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem same.symm (h : same m x y) : same m y x := ⟨h.2, h.1⟩

theorem same.trans (h : same m x y) (g : same m y z) : same m x z :=
  ⟨fun u h' => g.1 u (h.1 u h'), fun u h' => h.2 u (g.2 u h')⟩

theorem same.right (h : same m x y) : m z x ↔ m z y := ⟨h.1 _, h.2 _⟩

theorem same.left (h : same m x y) (E : LeftSubst m) : m x z ↔ m y z :=
  ⟨E h, E h.symm⟩

theorem empty_same (h : empty m x) (k : empty m y) : same m x y :=
  ⟨fun u h' => (h u h').elim, fun u k' => (k u k').elim⟩

theorem single_congr (E : LeftSubst m) (h : single m z x)
    (hz : same m z c) (hx : same m x a) : single m c a :=
  ⟨hz.1 a (E hx h.1), fun w hw => (h.2 w (hz.2 _ hw)).trans hx⟩

theorem exactPair_congr (E : LeftSubst m) (h : exactPair m z x y)
    (hz : same m z c) (hx : same m x a) (hy : same m y b) : exactPair m c a b :=
  ⟨hz.1 a (E hx h.1), hz.1 b (E hy h.2.1), fun w hw =>
    (h.2.2 w (hz.2 _ hw)).imp (·.trans hx) (·.trans hy)⟩

theorem ordered_congr (E : LeftSubst m) (h : ordered m z x y)
    (hz : same m z c) (hx : same m x a) (hy : same m y b) : ordered m c a b := by
  obtain ⟨u, hu, v, hv, su, pv, pz⟩ := h
  exact ⟨u, hz.1 u hu, v, hz.1 v hv,
    single_congr E su (.refl _ _) hx, exactPair_congr E pv (.refl _ _) hx hy,
    exactPair_congr E pz hz (.refl _ _) (.refl _ _)⟩

theorem single_same (E : LeftSubst m) (h : single m z x) (g : single m c a)
    (hx : same m x a) : same m z c :=
  ⟨fun w hw => E (hx.symm.trans (h.2 w hw).symm) g.1,
   fun w hw => E (hx.trans (g.2 w hw).symm) h.1⟩

theorem exactPair_sub (E : LeftSubst m) (h : exactPair m z x y)
    (g : exactPair m c a b) (hx : same m x a) (hy : same m y b) : sub m z c := by
  intro w hw
  rcases h.2.2 w hw with xw | yw
  · exact E (xw.trans hx).symm g.1
  · exact E (yw.trans hy).symm g.2.1

theorem exactPair_same (E : LeftSubst m) (h : exactPair m z x y) (g : exactPair m c a b)
    (hx : same m x a) (hy : same m y b) : same m z c :=
  ⟨exactPair_sub E h g hx hy, exactPair_sub E g h hx.symm hy.symm⟩

theorem ordered_same (E : LeftSubst m) (h : ordered m z x y) (g : ordered m c a b)
    (hx : same m x a) (hy : same m y b) : same m z c := by
  obtain ⟨u, _, v, _, su, pv, pz⟩ := h
  obtain ⟨w, _, t, _, sw, pt, pc⟩ := g
  exact exactPair_same E pz pc (single_same E su sw hx) (exactPair_same E pv pt hx hy)

theorem ordered_common (h : ordered m z x y) (h₁ : m p z) : m x p := by
  obtain ⟨u, _, v, _, su, pv, pz⟩ := h
  rcases pz.2.2 p h₁ with e | e
  · exact e.2 x su.1
  · exact e.2 x pv.1

theorem ordered_mem (h : ordered m z x y) (h₁ : m p z) (h₂ : m q p) :
    same m q x ∨ same m q y := by
  obtain ⟨u, _, v, _, su, pv, pz⟩ := h
  rcases pz.2.2 p h₁ with e | e
  · exact .inl (su.2 q (e.1 q h₂))
  · exact pv.2.2 q (e.1 q h₂)

theorem ordered_injective (h : ordered m z x y) (g : ordered m c a b)
    (hz : same m z c) : same m x a ∧ same m y b := by
  have h' := h
  obtain ⟨u, hu, v, hv, su, pv, _⟩ := h'
  have hx := (su.2 _ (ordered_common g (hz.1 _ hu))).symm
  refine ⟨hx, ?_⟩
  rcases ordered_mem g (hz.1 _ hv) pv.2.1 with ya | yb
  · obtain ⟨_, _, t, ht, _, pt, _⟩ := g
    rcases ordered_mem h (hz.2 _ ht) pt.2.1 with bx | by'
    · exact (ya.trans hx.symm).trans bx.symm
    · exact by'.symm
  · exact yb

theorem ordered_unique (h : ordered m z x y) (g : ordered m z a b) :
    same m x a ∧ same m y b := ordered_injective h g (.refl _ _)

theorem ext_left {M : Model D} (h : TrueIn M ext) : LeftSubst M.mem := by
  simp only [TrueIn, ext, Sat, sat_imp, eqv, subeq, sat_ball] at h
  exact h

theorem model_left {M : Model D} (h : Models M KP) : LeftSubst M.mem :=
  ext_left (h .extAx)

end SetLogic.Seven.Graph
