import IIR.SetTheory.Part02

set_option autoImplicit false

section
/-! 只在纯语言中用扩张等价的商。Ad 没有同余公理，故不将此步用于任意句。 -/
namespace SetLogic
variable {D E : Type} {n : Nat}

theorem pure_image {M : Model D} {N : Model E}
    (f : D → E) (surj : ∀ y, ∃ x, f x = y) (rel : ∀ x y, N.mem (f x) (f y) ↔ M.mem x y)
    (ρ : Fin n → D) {A : F n} (a : Pure A) :
    Sat N (f ∘ ρ) A ↔ Sat M ρ A := by
  have coord {k : Nat} (σ : Fin k → D) (x : D) :
      cons (f x) (f ∘ σ) = f ∘ cons x σ := by
    funext i
    cases i using Fin.cases <;> rfl
  induction a with
  | pos => exact rel _ _
  | negative => exact not_congr (rel _ _)
  | both _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | join _ _ ih jh => exact or_congr (ih ρ) (jh ρ)
  | each _ ih =>
    rw [Sat, Sat]
    constructor
    · intro h x
      exact (ih _).mp (by rw [← coord]; exact h _)
    · intro h y
      obtain ⟨x, rfl⟩ := surj y
      rw [coord]
      exact (ih _).mpr (h x)
  | some _ ih =>
    rw [Sat, Sat]
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨x, rfl⟩ := surj y
      rw [coord] at h
      exact ⟨x, (ih _).mp h⟩
    · rintro ⟨x, h⟩
      exact ⟨f x, by rw [coord]; exact (ih _).mpr h⟩

namespace Collapse
variable (M : Model D)
def elements (x : D) (y : D) := M.mem y x
abbrev Domain := {r : D → Prop // ∃ x, elements M x = r}
def proj (x : D) : Domain M := ⟨_, x, rfl⟩
noncomputable def rep (x : Domain M) : D := x.property.choose
theorem section_eq (x : Domain M) : proj M (rep M x) = x :=
  Subtype.ext x.property.choose_spec
theorem proj_surj (x : Domain M) : ∃ a, proj M a = x := ⟨_, section_eq M x⟩
theorem same_rep (x : D) : Same M (rep M (proj M x)) x :=
  fun z => iff_of_eq (congrFun (proj M x).property.choose_spec z)

def model : Model (Domain M) where
  mem x y := y.val (rep M x)
  ad _ := False

theorem faithful (e : BaseExt M) (x y : D) :
    (model M).mem (proj M x) (proj M y) ↔ M.mem x y := by
  exact ⟨e _ _ _ (same_rep M x), e _ _ _ (fun z => (same_rep M x z).symm)⟩

theorem ext (e : BaseExt M) : Extensional (model M) := by
  intro u v h
  obtain ⟨x, rfl⟩ := proj_surj M u
  obtain ⟨y, rfl⟩ := proj_surj M v
  apply Subtype.ext
  funext z
  exact propext <| (faithful M e z x).symm.trans ((h (proj M z)).trans (faithful M e z y))

theorem reads (e : BaseExt M) {A : F 0} (a : Pure A) :
    TrueIn (model M) A ↔ TrueIn M A := by
  have r := pure_image _ (proj_surj M) (faithful M e) Fin.elim0 a
  have z : proj M ∘ (Fin.elim0 : Fin 0 → D) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [z] at r
  exact r
end Collapse

theorem complete_extensional {Ax : AxSet} (base : Ax ext)
    (pure : ∀ ⦃A⦄, Ax A → Pure A) {C : F 0} (c : Pure C)
    (h : ∀ {D : Type} (M : Model D), Extensional M → Models M Ax → TrueIn M C) :
    Provable Ax C := by
  apply complete
  intro M t
  have e := (true_ext M).mp (t base)
  apply (Collapse.reads M e c).mp
  apply h _ (Collapse.ext M e)
  exact fun _ a => (Collapse.reads M e (pure a)).mpr (t a)

theorem ext_domain {M : Model D} (em : Extensional M) {d : D} (tr : Transitive M d) :
    Extensional (onDomain M d) := by
  intro x y h
  apply Subtype.ext
  apply em
  intro z
  exact ⟨fun hx => (h ⟨z, tr x.property hx⟩).mp hx,
         fun hy => (h ⟨z, tr y.property hy⟩).mpr hy⟩

end SetLogic

end

section
/-! 有界式的构造器。每次嵌套都同时给出新变量及旧变量的改名。 -/

namespace SetLogic.Seven

structure Expr (n : Nat) where
  form : F n
  cert : Matrix form

namespace Expr

variable {n : Nat}

def mem (x y : Fin n) : Expr n := ⟨.mem x y, .pos⟩
def nmem (x y : Fin n) : Expr n := ⟨.nmem x y, .negated⟩
def conj (A B : Expr n) : Expr n := ⟨.and A.form B.form, .both A.cert B.cert⟩
def disj (A B : Expr n) : Expr n := ⟨.or A.form B.form, .either A.cert B.cert⟩
def each (x : Fin n) (A : Expr (n+1)) : Expr n := ⟨ball x A.form, .every A.cert⟩
def some (x : Fin n) (A : Expr (n+1)) : Expr n := ⟨bex x A.form, .some A.cert⟩
def same (x y : Fin n) : Expr n :=
  ⟨eqv x y, .both (.every .pos) (.every .pos)⟩

def all₁ (x : Fin n) (K : Fin (n+1) → Ren n (n+1) → Expr (n+1)) : Expr n :=
  each x (K 0 Fin.succ)

def ex₁ (x : Fin n) (K : Fin (n+1) → Ren n (n+1) → Expr (n+1)) : Expr n :=
  some x (K 0 Fin.succ)

def ex₂ (x : Fin n) (K : Fin (n+2) → Fin (n+2) → Ren n (n+2) → Expr (n+2)) : Expr n :=
  ex₁ x fun u f => ex₁ (f x) fun v g => K (g u) v (g ∘ f)

def ex₃ (x : Fin n)
    (K : Fin (n+3) → Fin (n+3) → Fin (n+3) → Ren n (n+3) → Expr (n+3)) : Expr n :=
  ex₂ x fun u v f => ex₁ (f x) fun w g => K (g u) (g v) w (g ∘ f)

def ex₄ (x : Fin n)
    (K : Fin (n+4) → Fin (n+4) → Fin (n+4) → Fin (n+4) → Ren n (n+4) → Expr (n+4)) : Expr n :=
  ex₂ x fun u v f => ex₂ (f x) fun w z g => K (g u) (g v) w z (g ∘ f)

def exUnion (x : Fin n)
    (K : Fin (n+2) → Ren n (n+2) → Expr (n+2)) : Expr n :=
  ex₁ x fun u f => ex₁ u fun v g => K v (g ∘ f)

end Expr

open Expr
variable {n : Nat}

/-- 标签零和所有变量的初始下标都取空集。 -/
def empty (z : Fin n) : Expr n := all₁ z fun w f => nmem w (f z)
def single (z x : Fin n) : Expr n :=
  conj (mem x z) (all₁ z fun w f => same w (f x))
def exactPair (z x y : Fin n) : Expr n :=
  conj (mem x z) (conj (mem y z)
    (all₁ z fun w f => disj (same w (f x)) (same w (f y))))

/-- z = ⟨x,y⟩，允许两个成员相同。 -/
def ordered (z x y : Fin n) : Expr n :=
  ex₂ z fun p q f =>
    conj (single p (f x)) (conj (exactPair q (f x) (f y)) (exactPair (f z) p q))

/-- 标签的后继是单元素集。标签本身由调用者绑定在 A 内。 -/
def tag : (k : Nat) → {n : Nat} → Fin n → Fin n → Expr n
  | 0, _, _, z => empty z
  | k+1, _, A, z => ex₁ A fun p f => conj (single (f z) p) (tag k (f A) p)

/-- 三元组 [k,i,j] 和记录 [1,e,d]，右结合。 -/
def tagged (k : Nat) (A r i j : Fin n) : Expr n :=
  ex₂ A fun t q f =>
    conj (tag k (f A) t) (conj (ordered (f r) t q) (ordered q (f i) (f j)))

def lookupRow (A r i d x : Fin n) : Expr n :=
  ex₃ A fun t q s f =>
    conj (tag 0 (f A) t) (conj (ordered (f r) t q)
      (conj (ordered q (f i) s) (ordered s (f d) (f x))))

def truthRow (A r e d : Fin n) : Expr n := tagged 1 A r e d

/-- 两个表内查询只见证一行，不在查询处递归验证整张表。 -/
def lookup (A R i d x : Fin n) : Expr n :=
  ex₁ R fun r f => lookupRow (f A) r (f i) (f d) (f x)

def truth (A R e d : Fin n) : Expr n :=
  ex₁ R fun r f => truthRow (f A) r (f e) (f d)

/-- 逐对读取 p=⟨x,y⟩。每个分量各取一次有限并界。 -/
def unpack (p : Fin n)
    (K : Fin (n+4) → Fin (n+4) → Ren n (n+4) → Expr (n+4)) : Expr n :=
  exUnion p fun x f => exUnion (f p) fun y g =>
    conj (ordered (g (f p)) (g x) y) (K (g x) y (g ∘ f))

end SetLogic.Seven

end

section
/-! 的八行。表名 R 和辅助名 A 各自受界。 -/

namespace SetLogic.Seven

open Expr
variable {n : Nat}

/-- 读首项，标签与变量下标均为零。 -/
def here (A r : Fin n) : Expr n :=
  ex₄ A fun i d x b f =>
    conj (lookupRow (f A) (f r) i d x) (conj (empty i) (ordered d x b))

/-- 读后继下标，递归引用仅从 R 中取行。 -/
def there (A R r : Fin n) : Expr n :=
  ex₄ A fun k i d x f => ex₂ (f A) fun y b g =>
    let w := g ∘ f
    conj (lookupRow (w A) (w r) (g k) (g d) (g x))
      (conj (single (g k) (g i))
        (conj (ordered (g d) y b) (lookup (w A) (w R) (g i) b (g x))))

/-- 其余六种记录先验 [1,e,d] 及 e=[k,i,j]，再用解出的 i、j 和 d。 -/
def instruction (k : Nat) (A r : Fin n)
    (K : Fin (n+4) → Fin (n+4) → Fin (n+4) → Ren n (n+4) → Expr (n+4)) : Expr n :=
  ex₄ A fun e i j d f =>
    conj (truthRow (f A) (f r) e d) (conj (tagged k (f A) e i j) (K i j d f))

def posRow (A R r : Fin n) : Expr n :=
  instruction 0 A r fun i j d f => ex₂ (f A) fun x y g =>
    let a := g (f A)
    let b := g (f R)
    conj (lookup a b (g i) (g d) x) (conj (lookup a b (g j) (g d) y) (mem x y))

def negRow (A R r : Fin n) : Expr n :=
  instruction 1 A r fun i j d f => ex₂ (f A) fun x y g =>
    let a := g (f A)
    let b := g (f R)
    conj (lookup a b (g i) (g d) x) (conj (lookup a b (g j) (g d) y) (nmem x y))

def andRow (A R r : Fin n) : Expr n :=
  instruction 2 A r fun c e d f =>
    conj (truth (f A) (f R) c d) (truth (f A) (f R) e d)

def orRow (A R r : Fin n) : Expr n :=
  instruction 3 A r fun c e d f =>
    disj (truth (f A) (f R) c d) (truth (f A) (f R) e d)

def pushed (A R c y d : Fin n) : Expr n :=
  ex₁ A fun s f => conj (ordered s (f y) (f d)) (truth (f A) (f R) (f c) s)

/-- 全称量词的界是从环境读到的实际 b，不是 A 或 R。 -/
def allRow (A R r : Fin n) : Expr n :=
  instruction 4 A r fun i c d f => ex₁ (f A) fun b g =>
    let a := g (f A)
    let t := g (f R)
    conj (lookup a t (g i) (g d) b)
      (all₁ b fun y h => pushed (h a) (h t) (h (g c)) y (h (g d)))

def exRow (A R r : Fin n) : Expr n :=
  instruction 5 A r fun i c d f => ex₁ (f A) fun b g =>
    let a := g (f A)
    let t := g (f R)
    conj (lookup a t (g i) (g d) b)
      (ex₁ b fun y h => pushed (h a) (h t) (h (g c)) y (h (g d)))

/-- 固定析取。没有额外要求记录在某棵有限语法树上。 -/
def check (A R r : Fin n) : Expr n :=
  disj (here A r) (disj (there A R r)
    (disj (posRow A R r) (disj (negRow A R r)
      (disj (andRow A R r) (disj (orRow A R r)
        (disj (allRow A R r) (exRow A R r)))))))

def book (A R : Fin n) : Expr n :=
  all₁ R fun r f => check (f A) (f R) r

/-- 中的 Pack(e,x,a,Y)。 -/
def pack (e x a Y : Fin n) : Expr n :=
  ex₂ Y fun A R f => ex₁ A fun v g =>
    conj (ordered v (g (f x)) (g (f a)))
      (conj (book (g A) (g R)) (truth (g A) (g R) (g (f e)) v))

/-- 中的 U(q,x,Y)，显式要求 y∈Y。 -/
def verify (q x Y : Fin n) : Expr n :=
  unpack q fun e a f => ex₃ (f Y) fun y A R g => ex₂ A fun v w h =>
    let s := h ∘ g
    conj (ordered v (s (f x)) (s a))
      (conj (ordered w (h y) v)
        (conj (book (h A) (h R)) (truth (h A) (h R) (s e) w)))

/-- p=⟨0,q⟩，解 q=(e,a)。 -/
def first (Y x p : Fin n) : Expr n :=
  unpack p fun t q f => conj (empty t) (verify q (f x) (f Y))

/-- p=⟨1,[e,f,a]⟩。外标签 1 是空集的单元素集。 -/
def second (Y x p : Fin n) : Expr n :=
  unpack p fun t q f =>
    conj (ex₁ t fun u g => conj (empty u) (single (g t) u))
      (unpack q fun e l g => unpack l fun r a h =>
        let s := h ∘ g ∘ f
        disj (pack (h e) (s x) a (s Y)) (pack r (s x) a (s Y)))

def audit (Y x p : Fin n) : Expr n := disj (first Y x p) (second Y x p)

end SetLogic.Seven

end

section
/-! 有限 KP 表与全域见证句。 -/

namespace SetLogic.Seven

open Expr

/-- 各矩阵均按最后绑定的变量在前编号。 -/
def sPair : Expr 3 := disj (same 0 1) (same 0 2)
def sUnion : Expr 2 := ex₁ 1 fun u f => mem (f 0) u
def sRow : Expr 2 :=
  ex₁ 1 fun Y f => ex₂ Y fun A R g =>
    conj (book A R) (mem (g (f 0)) R)
def sPack : Expr 4 :=
  ex₁ 1 fun Y f => pack (f 2) (f 0) (f 3) Y

def C : F 3 := (audit 0 1 2).form
theorem bounded : Matrix C := (audit 0 1 2).cert

def sepEntry {n : Nat} (A : Expr (n+1)) : {φ : F 0 // KP φ} :=
  ⟨close (separate A.form), .sep A.form A.cert⟩
def colEntry : {φ : F 0 // KP φ} := ⟨close (collect C), .col C bounded⟩

def table : Fragment :=
  [⟨pair, .pairAx⟩, ⟨unionAx, .union⟩,
   sepEntry sPair, sepEntry sUnion, sepEntry sRow, sepEntry sPack, colEntry]

end SetLogic.Seven

end

section
/-! 将原三段反射的前件、见证及子域内的同一前件分开。参数长度不受限制。 -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

variable (A : F (n+3))

def down {ρ : Fin n → D} (a : Members M h ρ) (i : Fin n) :
    {x // M.mem x h} := ⟨ρ i,a i⟩

end SetLogic.Slice

end

section
/-! 不依赖 Fin 的逐行语义。给任意二元关系，仍采用双向包含。 -/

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

end

section
namespace SetLogic.Seven
open Expr
variable {D : Type} (M : Model D) {n : Nat} (ρ : Fin n → D)

/-- 用于逐句改写，在未展开外层公式之前保留下一步所处的环境。 -/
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

end
