module

public import IIR.Arithmetization.Completeness

@[expose] public section

set_option autoImplicit false

/-! Consider all values admitting internal decomposition tables. These may include
nonstandard terms, since the model need not be externally well founded. The arguments
of any fixed Horn scheme share a common data table. -/
namespace SetLogic.Horn
open Seven.Graph

def Located {D : Type} (m : D → D → Prop) (x : D) :=
  ∃ A, Rel.data m A ∧ m x A

def Proved {D : Type} (m : D → D → Prop) (P : Program) (x : D) :=
  ∃ A R h, Rel.verify m A R P ∧ Rel.row m R x h

variable {D : Type} {m : D → D → Prop} {M : Model D} {x y A : D} {k : Nat}

theorem data_pair (K : KPRules M) (S : Stock M.mem)
    (d : Rel.data M.mem A) (a : M.mem x A) (b : M.mem y A) :
    ∃ B, sub M.mem A B ∧ Rel.data M.mem B ∧ M.mem (S.mkPair x y) B := by
  obtain ⟨B,u⟩ := insert_rule K (S.mkPair x y) A
  have e : sub M.mem A B := fun t h => (u _).mpr (.inl h)
  refine ⟨B,e,?_,(u _).mpr (.inr (.refl ..))⟩
  intro t ht
  rcases (u t).mp ht with f | f
  · rcases d _ f with g | ⟨w,mw,z,mz,o⟩
    · exact .inl g
    · exact .inr ⟨w,e _ mw,z,e _ mz,o⟩
  · exact .inr ⟨x,e _ a,y,e _ b,ordered_congr S.ext (S.paired _ _) f.symm (.refl ..) (.refl ..)⟩

namespace Stock
variable (S : Stock m)

def value (v : Fin k → D) : Pat k → D
  | .var i => v i
  | .nil => S.finite []
  | .join a b => S.mkPair (value v a) (value v b)

theorem located_zero : Located m (S.finite []) :=
  ⟨_,fun t h => .inl fun b hb => S.void b
    (((S.one (S.finite [])).2 t h).1 b hb),(S.one (S.finite [])).1⟩

theorem value_closed (w : Word) : S.value Fin.elim0 w = S.term w := by
  induction w with
  | nil => rfl
  | var i => exact Fin.elim0 i
  | join a b l r => rw [value,term,l,r]

end Stock

theorem Located.join (K : KPRules M) (S : Stock M.mem)
    (a : Located M.mem x) (b : Located M.mem y) : Located M.mem (S.mkPair x y) := by
  obtain ⟨A,d,u⟩ := a
  obtain ⟨B,e,v⟩ := b
  obtain ⟨C,z⟩ := unite K A B
  obtain ⟨W,_,g,r⟩ := data_pair K S (d.unite z e) (z.left _ u) (z.right _ v)
  exact ⟨W,g,r⟩

def Stock.filled (S : Stock m) (v : Fin k → D) (p : Pat k) (A : D) :=
  m (S.value v p) A ∧ fits m A v (S.value v p) p

theorem Stock.filled.up {S : Stock m} {v : Fin k → D} {p : Pat k} {B : D}
    (e : sub m A B) (h : S.filled v p A) : S.filled v p B :=
  ⟨e _ h.1,fit_up e h.2⟩

theorem Stock.fill (K : KPRules M) (S : Stock M.mem) {v : Fin k → D}
    (ok : ∀ i, Located M.mem (v i)) (p : Pat k) :
    ∃ A, Rel.data M.mem A ∧ S.filled v p A := by
  induction p with
  | var i =>
    obtain ⟨A,d,e⟩ := ok i
    exact ⟨A,d,e,.refl ..⟩
  | nil =>
    obtain ⟨A,d,e⟩ := S.located_zero
    exact ⟨A,d,e,S.void⟩
  | join a b l r =>
    obtain ⟨A,d,u⟩ := l
    obtain ⟨B,e,w⟩ := r
    obtain ⟨C,z⟩ := unite K A B
    obtain ⟨X,c,g,y⟩ := data_pair K S (d.unite z e) (z.left _ u.1) (z.right _ w.1)
    have qa := (u.up z.left).up c
    have qb := (w.up z.right).up c
    exact ⟨X,g,y,_,qa.1,_,qb.1,S.paired _ _,qa.2,qb.2⟩

theorem Stock.fillAll (K : KPRules M) (S : Stock M.mem) {v : Fin k → D}
    (ok : ∀ i, Located M.mem (v i)) (ts : List (Pat k)) :
    ∃ A, Rel.data M.mem A ∧ ∀ p ∈ ts, S.filled v p A := by
  induction ts with
  | nil => exact ⟨S.finite [],fun _ h => (S.void _ h).elim,by simp⟩
  | cons t ts ih =>
    obtain ⟨A,d,u⟩ := S.fill K ok t
    obtain ⟨B,e,w⟩ := ih
    obtain ⟨X,z⟩ := unite K A B
    refine ⟨X,d.unite z e,fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | h
    · exact u.up z.left
    · exact (w p h).up z.right

end SetLogic.Horn

/-! Apply one program rule to arbitrary internal parameters and proofs of its
premises. Each parameter need only admit its own value table. For standard values the
result is equivalent to the certificate interpretation for the fixed sentence. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {m : D → D → Prop} {M : Model D} {x y : D} {P : Program}

theorem Proved.congr (E : LeftSubst m) (g : Proved m P x) (e : same m x y) :
    Proved m P y := by
  obtain ⟨a,r,h,p,z,hz,o⟩ := g
  exact ⟨a,r,h,p,z,hz,ordered_congr E o (.refl ..) e (.refl ..)⟩

theorem standard_proved (K : KPRules M) (S : Stock M.mem) (t : Word) :
    Proved M.mem P (S.term t) ↔ TrueIn M (Form.success P t) := by
  constructor
  · rintro ⟨_,_,_,ok,g⟩
    exact success_of_row K ok g (S.represented t)
  · intro f
    obtain ⟨A,R,p,h⟩ := (true_success M P t).mp f
    obtain ⟨k,r⟩ := S.canonical h
    exact ⟨A,R,k,p,r⟩

theorem gather_internal (K : KPRules M) (xs : List D)
    (g : ∀ x ∈ xs, Proved M.mem P x) :
    ∃ A R h, Rel.verify M.mem A R P ∧
      ∀ x ∈ xs, ∃ b, M.mem b h ∧ Rel.row M.mem R x b := by
  induction xs with
  | nil =>
    let S := modelStock K
    exact ⟨S.finite [],S.finite [],S.finite [],
      ⟨fun _ h => (S.void _ h).elim,fun _ h => (S.void _ h).elim⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨A,R,h,p,t⟩ := g x List.mem_cons_self
    obtain ⟨B,U,k,q,f⟩ := ih fun y m => g y (List.mem_cons_of_mem _ m)
    obtain ⟨X,a⟩ := unite K A B
    obtain ⟨Z,u⟩ := unite K R U
    obtain ⟨b,hb⟩ := insert_rule K h k
    refine ⟨X,Z,b,p.unite a u q,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | e
    · exact ⟨h,(hb h).mpr (.inr (.refl ..)),t.up u.left⟩
    · obtain ⟨k,hk,r⟩ := f y e
      exact ⟨k,(hb k).mpr (.inl hk),r.up u.right⟩

theorem internal_rule (K : KPRules M) (S : Stock M.mem)
    (c : Clause) (hc : c ∈ P) (v : Fin c.arity → D)
    (located : ∀ i, Located M.mem (v i))
    (args : ∀ p ∈ c.args, Proved M.mem P (S.value v p)) :
    Proved M.mem P (S.value v c.out) := by
  obtain ⟨A,R,h,d,f⟩ := gather_internal (P := P) K (c.args.map (S.value v)) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact args p hp)
  obtain ⟨B,e,g⟩ := S.fillAll K located (c.out :: c.args ++ List.ofFn Pat.var)
  obtain ⟨X,z⟩ := unite K A B
  let x := S.value v c.out
  let t := S.mkPair x h
  obtain ⟨Z,hz⟩ := insert_rule K t R
  have r : sub M.mem R Z := fun _ h => (hz _).mpr (.inl h)
  have o : ordered M.mem t x h := S.paired _ _
  refine ⟨X,Z,h,⟨d.1.unite z e,?_⟩,t,(hz _).mpr (.inr (.refl ..)),o⟩
  intro w hw
  rcases (hz w).mp hw with old | u
  · exact (d.2 w old).up z.left r
  · have q := ordered_congr S.ext o u.symm (.refl ..) (.refl ..)
    obtain ⟨_,_,b,hb,_,pb,_⟩ := show ordered M.mem w x h from q
    have gx := (g _ (List.mem_append_left _ List.mem_cons_self)).up z.right
    refine ⟨b,hb,h,pb.2.1,x,gx.1,q,c,hc,v,?_,gx.2,?_⟩
    · intro i
      exact z.right _ (g (.var i)
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))).1
    · intro p hp
      obtain ⟨k,hk,j⟩ := f _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      have gp := (g p (List.mem_append_left _ (List.mem_cons_of_mem _ hp))).up z.right
      exact ⟨_,gp.1,k,hk,gp.2,j.up r⟩

end SetLogic.Horn

/-! Interpret the same binary coding operations with any designated empty element and
pairing operation. Inside the model take the elements with value tables as the
carrier. -/
namespace SetLogic.Horn

class Cells (α : Type) where
  nil : α
  pair : α → α → α

namespace Runtime
variable {α : Type} [Cells α] {n k : Nat}

def join (a b : α) := Cells.pair a b
def z : α := Cells.nil
def s (x : α) := join z x
def lit : Nat → α
  | 0 => z
  | i+1 => s (lit i)

def tag (i : Nat) (x y : α) := join (lit i) (join x y)

def mem (i j : α) := tag 0 i j
def nmem (i j : α) := tag 1 i j
def both (a b : α) := tag 2 a b
def either (a b : α) := tag 3 a b
def every (a : α) := tag 6 a z
def exists₁ (a : α) := tag 7 a z
def ad (i : α) := tag 8 i z
def nad (i : α) := tag 9 i z

def form : {n : Nat} → F n → α
  | _, .mem i j => mem (lit i.val) (lit j.val)
  | _, .nmem i j => nmem (lit i.val) (lit j.val)
  | _, .ad i => ad (lit i.val)
  | _, .nad i => nad (lit i.val)
  | _, .and a b => both (form a) (form b)
  | _, .or a b => either (form a) (form b)
  | _, .all a => every (form a)
  | _, .ex a => exists₁ (form a)

def singleton (a : α) := join a z

def shift : α := z
def shiftTwo : α := s z
def assign (x : α) := join (lit 1) x
def under (r : α) := join (lit 2) r

def fact (i : Nat) (p : α) := join (lit i) p
def num (n : α) := fact 0 n
def variableAt (n x : α) := fact 1 (join n x)
def formula (n a : α) := fact 2 (join n a)
def dual (a b : α) := fact 5 (join a b)
def move (r x y : α) := fact 6 (join r (join x y))
def rename (r a b : α) := fact 7 (join r (join a b))
def closure (n a b : α) := fact 8 (join n (join a b))
def lifted (g d : α) := fact 9 (join g d)
def present (a g : α) := fact 10 (join a g)
def subset (g d : α) := fact 11 (join g d)
def many (n g : α) := fact 12 (join n g)
def axiomOf (a : α) := fact 14 a
def derive (n g : α) := fact 15 (join n g)

def applyPat (σ : Fin k → α) : Pat k → α
  | .var i => σ i
  | .nil => z
  | .join a b => join (applyPat σ a) (applyPat σ b)

def literal (w : Word) : α := applyPat Fin.elim0 w

theorem inst_lit (σ : Fin k → α) (i : Nat) : applyPat σ (Raw.lit i) = lit i := by
  induction i with
  | zero => rfl
  | succ n ih => change s (applyPat σ (Raw.lit n)) = s (lit n); rw [ih]

theorem inst_form (σ : Fin k → α) (A : F n) : applyPat σ (Raw.form A) = form A := by
  induction A <;> simp only [Raw.form,Raw.mem,Raw.nmem,Raw.ad,Raw.nad,Raw.both,Raw.either,
    Raw.every,Raw.exists₁,Raw.tag,Raw.z,applyPat,inst_lit, *] <;> rfl

def fired (Q : α → Prop) (c : Clause) := ∀ v,
  (∀ p ∈ c.args, Q (applyPat v p)) → Q (applyPat v c.out)
def closed (Q : α → Prop) (P : Program) := ∀ c ∈ P, fired Q c

end Runtime
end SetLogic.Horn

/-! Interpret each rule of the given program with arbitrary internal codes as
parameters. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {Q : α → Prop}

structure NumbersSem (Q : α → Prop) : Prop where
  zeroNat : Q (num z)
  succNat : ∀ n, Q (num n) → Q (num (s n))
  zeroVar : ∀ n, Q (num n) → Q (variableAt (s n) z)
  succVar : ∀ n i, Q (variableAt n i) → Q (variableAt (s n) (s i))

theorem makeNumbersSem (h : closed Q Rules.numbers) : NumbersSem Q where
  zeroNat := by
    apply h Rules.zeroNat List.mem_cons_self Fin.elim0
    exact fun _ f => (List.not_mem_nil f).elim
  succNat n h0 := by
    apply h Rules.succNat (List.mem_cons_of_mem _ List.mem_cons_self) (cons n Fin.elim0)
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  zeroVar n h0 := by
    apply h Rules.zeroVar (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (cons n Fin.elim0)
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  succVar n i h0 := by
    apply h Rules.succVar (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (cons n (cons i Fin.elim0))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0

structure FormulaRulesSem (Q : α → Prop) : Prop where
  formulaMem : ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (formula n (mem i j))
  formulaNmem : ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (formula n (nmem i j))
  formulaAd : ∀ n i, Q (variableAt n i) → Q (formula n (ad i))
  formulaNad : ∀ n i, Q (variableAt n i) → Q (formula n (nad i))
  formulaBoth : ∀ n a b, Q (formula n a) → Q (formula n b) → Q (formula n (both a b))
  formulaEither : ∀ n a b, Q (formula n a) → Q (formula n b) → Q (formula n (either a b))
  formulaEvery : ∀ n a, Q (formula (s n) a) → Q (formula n (every a))
  formulaExists₁ : ∀ n a, Q (formula (s n) a) → Q (formula n (exists₁ a))

theorem makeFormulaRulesSem (h : closed Q Rules.formulaRules) : FormulaRulesSem Q where
  formulaMem n i j h0 h1 := by
    apply h Rules.formulaMem List.mem_cons_self (cons n (cons i (cons j Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  formulaNmem n i j h0 h1 := by
    apply h Rules.formulaNmem (List.mem_cons_of_mem _ List.mem_cons_self) (cons n (cons i (cons j Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  formulaAd n i h0 := by
    apply h Rules.formulaAd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (cons n (cons i Fin.elim0))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  formulaNad n i h0 := by
    apply h Rules.formulaNad (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (cons n (cons i Fin.elim0))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  formulaBoth n a b h0 h1 := by
    apply h Rules.formulaBoth (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (cons n (cons a (cons b Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  formulaEither n a b h0 h1 := by
    apply h Rules.formulaEither (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (cons n (cons a (cons b Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  formulaEvery n a h0 := by
    apply h Rules.formulaEvery (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) (cons n (cons a Fin.elim0))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  formulaExists₁ n a h0 := by
    apply h Rules.formulaExists₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) (cons n (cons a Fin.elim0))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0

end SetLogic.Horn.Runtime

/-! Interpret each rule of the given program with arbitrary internal codes as
parameters. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {Q : α → Prop}

structure DualRulesSem (Q : α → Prop) : Prop where
  dualMem : ∀ i j, Q (dual (mem i j) (nmem i j))
  dualNmem : ∀ i j, Q (dual (nmem i j) (mem i j))
  dualAd : ∀ i, Q (dual (ad i) (nad i))
  dualNad : ∀ i, Q (dual (nad i) (ad i))
  dualBoth : ∀ a b u v, Q (dual a u) → Q (dual b v) → Q (dual (both a b) (either u v))
  dualEither : ∀ a b u v, Q (dual a u) → Q (dual b v) → Q (dual (either a b) (both u v))
  dualEvery : ∀ a u, Q (dual a u) → Q (dual (every a) (exists₁ u))
  dualExists : ∀ a u, Q (dual a u) → Q (dual (exists₁ a) (every u))

theorem makeDualRulesSem (h : closed Q Rules.dualRules) : DualRulesSem Q where
  dualMem i j := by
    apply h Rules.dualMem List.mem_cons_self (cons i (cons j Fin.elim0))
    exact fun _ f => (List.not_mem_nil f).elim
  dualNmem i j := by
    apply h Rules.dualNmem (List.mem_cons_of_mem _ List.mem_cons_self) (cons i (cons j Fin.elim0))
    exact fun _ f => (List.not_mem_nil f).elim
  dualAd i := by
    apply h Rules.dualAd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (cons i Fin.elim0)
    exact fun _ f => (List.not_mem_nil f).elim
  dualNad i := by
    apply h Rules.dualNad (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (cons i Fin.elim0)
    exact fun _ f => (List.not_mem_nil f).elim
  dualBoth a b u v h0 h1 := by
    apply h Rules.dualBoth (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (cons a (cons b (cons u (cons v Fin.elim0))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  dualEither a b u v h0 h1 := by
    apply h Rules.dualEither (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (cons a (cons b (cons u (cons v Fin.elim0))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  dualEvery a u h0 := by
    apply h Rules.dualEvery (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) (cons a (cons u Fin.elim0))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  dualExists a u h0 := by
    apply h Rules.dualExists (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) (cons a (cons u Fin.elim0))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0

structure MoveRulesSem (Q : α → Prop) : Prop where
  moveShift : ∀ i, Q (move shift i (s i))
  moveShift₂ : ∀ i, Q (move shiftTwo i (s (s i)))
  moveHead : ∀ i, Q (move (assign i) z i)
  moveTail : ∀ i j, Q (move (assign i) (s j) j)
  moveBound : ∀ r, Q (move (under r) z z)
  moveStep : ∀ r i j, Q (move r i j) → Q (move (under r) (s i) (s j))

theorem makeMoveRulesSem (h : closed Q Rules.moveRules) : MoveRulesSem Q where
  moveShift i := by
    apply h Rules.moveShift List.mem_cons_self (cons i Fin.elim0)
    exact fun _ f => (List.not_mem_nil f).elim
  moveShift₂ i := by
    apply h Rules.moveShift₂ (List.mem_cons_of_mem _ List.mem_cons_self) (cons i Fin.elim0)
    exact fun _ f => (List.not_mem_nil f).elim
  moveHead i := by
    apply h Rules.moveHead (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (cons i Fin.elim0)
    exact fun _ f => (List.not_mem_nil f).elim
  moveTail i j := by
    apply h Rules.moveTail (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (cons i (cons j Fin.elim0))
    exact fun _ f => (List.not_mem_nil f).elim
  moveBound r := by
    apply h Rules.moveBound (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (cons r Fin.elim0)
    exact fun _ f => (List.not_mem_nil f).elim
  moveStep r i j h0 := by
    apply h Rules.moveStep (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (cons r (cons i (cons j Fin.elim0)))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0

structure RenameRulesSem (Q : α → Prop) : Prop where
  renameMem : ∀ r i j u v, Q (move r i u) → Q (move r j v) → Q (rename r (mem i j) (mem u v))
  renameNmem : ∀ r i j u v, Q (move r i u) → Q (move r j v) → Q (rename r (nmem i j) (nmem u v))
  renameAd : ∀ r i u, Q (move r i u) → Q (rename r (ad i) (ad u))
  renameNad : ∀ r i u, Q (move r i u) → Q (rename r (nad i) (nad u))
  renameBoth : ∀ r a b u v, Q (rename r a u) → Q (rename r b v) → Q (rename r (both a b) (both u v))
  renameEither : ∀ r a b u v, Q (rename r a u) → Q (rename r b v) → Q (rename r (either a b) (either u v))
  renameEvery : ∀ r a u, Q (rename (under r) a u) → Q (rename r (every a) (every u))
  renameExists₁ : ∀ r a u, Q (rename (under r) a u) → Q (rename r (exists₁ a) (exists₁ u))

theorem makeRenameRulesSem (h : closed Q Rules.renameRules) : RenameRulesSem Q where
  renameMem r i j u v h0 h1 := by
    apply h Rules.renameMem List.mem_cons_self (cons r (cons i (cons j (cons u (cons v Fin.elim0)))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  renameNmem r i j u v h0 h1 := by
    apply h Rules.renameNmem (List.mem_cons_of_mem _ List.mem_cons_self) (cons r (cons i (cons j (cons u (cons v Fin.elim0)))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  renameAd r i u h0 := by
    apply h Rules.renameAd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (cons r (cons i (cons u Fin.elim0)))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  renameNad r i u h0 := by
    apply h Rules.renameNad (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (cons r (cons i (cons u Fin.elim0)))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  renameBoth r a b u v h0 h1 := by
    apply h Rules.renameBoth (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (cons r (cons a (cons b (cons u (cons v Fin.elim0)))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  renameEither r a b u v h0 h1 := by
    apply h Rules.renameEither (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (cons r (cons a (cons b (cons u (cons v Fin.elim0)))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  renameEvery r a u h0 := by
    apply h Rules.renameEvery (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) (cons r (cons a (cons u Fin.elim0)))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  renameExists₁ r a u h0 := by
    apply h Rules.renameExists₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) (cons r (cons a (cons u Fin.elim0)))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0

end SetLogic.Horn.Runtime

/-! Interpret each rule of the given program with arbitrary internal codes as
parameters. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {Q : α → Prop}

structure ListsSem (Q : α → Prop) : Prop where
  closeZero : ∀ a, Q (closure z a a)
  closeSucc : ∀ n a b, Q (closure n (every a) b) → Q (closure (s n) a b)
  liftEmpty : Q (lifted z z)
  liftCons : ∀ a u g d, Q (rename shift a u) → Q (lifted g d) → Q (lifted (join a g) (join u d))
  first : ∀ a g, Q (present a (join a g))
  later : ∀ a b g, Q (present a g) → Q (present a (join b g))
  noItems : ∀ d, Q (subset z d)
  moreItems : ∀ a g d, Q (present a d) → Q (subset g d) → Q (subset (join a g) d)
  manyEmpty : ∀ n, Q (num n) → Q (many n z)
  manyCons : ∀ n a g, Q (formula n a) → Q (many n g) → Q (many n (join a g))

theorem makeListsSem (h : closed Q Rules.lists) : ListsSem Q where
  closeZero a := by
    apply h Rules.closeZero List.mem_cons_self (cons a Fin.elim0)
    exact fun _ f => (List.not_mem_nil f).elim
  closeSucc n a b h0 := by
    apply h Rules.closeSucc (List.mem_cons_of_mem _ List.mem_cons_self) (cons n (cons a (cons b Fin.elim0)))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  liftEmpty := by
    apply h Rules.liftEmpty (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) Fin.elim0
    exact fun _ f => (List.not_mem_nil f).elim
  liftCons a u g d h0 h1 := by
    apply h Rules.liftCons (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (cons a (cons u (cons g (cons d Fin.elim0))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  first a g := by
    apply h Rules.first (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (cons a (cons g Fin.elim0))
    exact fun _ f => (List.not_mem_nil f).elim
  later a b g h0 := by
    apply h Rules.later (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (cons a (cons b (cons g Fin.elim0)))
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  noItems d := by
    apply h Rules.noItems (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) (cons d Fin.elim0)
    exact fun _ f => (List.not_mem_nil f).elim
  moreItems a g d h0 h1 := by
    apply h Rules.moreItems (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) (cons a (cons g (cons d Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  manyEmpty n h0 := by
    apply h Rules.manyEmpty (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))) (cons n Fin.elim0)
    intro t ht
    have e := List.mem_singleton.mp ht
    subst t
    exact h0
  manyCons n a g h0 h1 := by
    apply h Rules.manyCons (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))) (cons n (cons a (cons g Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1

structure LogicSem (Q : α → Prop) : Prop where
  init : ∀ n a b, Q (many n (join a (singleton b))) → Q (dual a b) → Q (derive n (join a (singleton b)))
  axiomRule : ∀ n a, Q (many n (singleton a)) → Q (axiomOf a) → Q (derive n (singleton a))
  sub : ∀ n g d, Q (many n (d)) → Q (subset g d) → Q (derive n g) → Q (derive n (d))
  cut : ∀ n a b g, Q (many n (g)) → Q (dual a b) → Q (derive n (join a g)) → Q (derive n (join b g)) → Q (derive n (g))
  bothRule : ∀ n a b g, Q (many n (join (both a b) g)) → Q (derive n (join a g)) → Q (derive n (join b g)) → Q (derive n (join (both a b) g))
  eitherRule : ∀ n a b g, Q (many n (join (either a b) g)) → Q (derive n (join a (join b g))) → Q (derive n (join (either a b) g))
  allRule : ∀ n a g d, Q (many n (join (every a) g)) → Q (lifted g d) → Q (derive (s n) (join a d)) → Q (derive n (join (every a) g))
  existsRule : ∀ n a x u g, Q (many n (join (exists₁ a) g)) → Q (variableAt n x) → Q (rename (assign x) a u) → Q (derive n (join u g)) → Q (derive n (join (exists₁ a) g))
  fresh : ∀ n g d, Q (many n (g)) → Q (lifted g d) → Q (derive (s n) d) → Q (derive n (g))

theorem makeLogicSem (h : closed Q Rules.logic) : LogicSem Q where
  init n a b h0 h1 := by
    apply h Rules.init List.mem_cons_self (cons n (cons a (cons b Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  axiomRule n a h0 h1 := by
    apply h Rules.axiomRule (List.mem_cons_of_mem _ List.mem_cons_self) (cons n (cons a Fin.elim0))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  sub n g d h0 h1 h2 := by
    apply h Rules.sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (cons n (cons g (cons d Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h1
    have e := List.mem_singleton.mp ht
    subst t
    exact h2
  cut n a b g h0 h1 h2 h3 := by
    apply h Rules.cut (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (cons n (cons a (cons b (cons g Fin.elim0))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h1
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h2
    have e := List.mem_singleton.mp ht
    subst t
    exact h3
  bothRule n a b g h0 h1 h2 := by
    apply h Rules.bothRule (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (cons n (cons a (cons b (cons g Fin.elim0))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h1
    have e := List.mem_singleton.mp ht
    subst t
    exact h2
  eitherRule n a b g h0 h1 := by
    apply h Rules.eitherRule (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (cons n (cons a (cons b (cons g Fin.elim0))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    have e := List.mem_singleton.mp ht
    subst t
    exact h1
  allRule n a g d h0 h1 h2 := by
    apply h Rules.allRule (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) (cons n (cons a (cons g (cons d Fin.elim0))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h1
    have e := List.mem_singleton.mp ht
    subst t
    exact h2
  existsRule n a x u g h0 h1 h2 h3 := by
    apply h Rules.existsRule (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) (cons n (cons a (cons x (cons u (cons g Fin.elim0)))))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h1
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h2
    have e := List.mem_singleton.mp ht
    subst t
    exact h3
  fresh n g d h0 h1 h2 := by
    apply h Rules.fresh (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))) (cons n (cons g (cons d Fin.elim0)))
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h0
    rcases List.mem_cons.mp ht with e | ht
    · subst t
      exact h1
    have e := List.mem_singleton.mp ht
    subst t
    exact h2

end SetLogic.Horn.Runtime

/-! An extensional model gives a unique empty set and unique ordered pairs. Equality
of elements is then mutual inclusion. Internal codes need neither standard heights nor
external decodings. -/
namespace SetLogic.Horn
open Seven.Graph SetLogic.Horn.Runtime
noncomputable section

structure Site where
  D : Type
  M : Model D
  K : KPRules M
  E : Extensional M

structure Element (s : Site) where
  val : s.D
  present : Located s.M.mem val

variable {s₀ : Site}

namespace Site
def S (u : Site) := modelStock u.K

theorem equal {a b : s₀.D} (e : same s₀.M.mem a b) : a = b :=
  s₀.E _ _ ((same_iff _ _).mp e)
end Site

namespace Element

@[ext] theorem ext {a b : Element s₀} (e : a.val = b.val) : a = b := by
  cases a; cases b; cases e; rfl

instance (u : Site) : Cells (Element u) where
  nil := ⟨_,u.S.located_zero⟩
  pair a b := ⟨_,a.present.join u.K u.S b.present⟩

theorem empty : Seven.Graph.empty s₀.M.mem (z : Element s₀).val := s₀.S.void

theorem paired (a b : Element s₀) :
    ordered s₀.M.mem (join a b).val a.val b.val := s₀.S.paired _ _

theorem pair_inj {a b x y : Element s₀} (h : join a b = join x y) : a = x ∧ b = y := by
  obtain ⟨l,r⟩ := ordered_injective (paired a b) (paired x y)
    (by rw [h]; exact .refl ..)
  exact ⟨ext (Site.equal l),ext (Site.equal r)⟩

theorem pair_ne (a b : Element s₀) : join a b ≠ z := by
  intro h
  obtain ⟨p,hp,_⟩ := paired a b
  rw [h] at hp
  exact empty p hp

theorem value {k : Nat} (σ : Fin k → Element s₀) (p : Pat k) :
    (applyPat σ p).val = s₀.S.value (val ∘ σ) p := by
  induction p with
  | var | nil => rfl
  | join a b l r =>
    change s₀.S.mkPair (applyPat σ a).val (applyPat σ b).val = _
    rw [l,r]
    rfl

theorem concrete (u : Site) (w : Word) : (literal w : Element u).val = u.S.term w := by
  rw [literal,value,show val ∘ (Fin.elim0 : Fin 0 → Element u) = Fin.elim0 from
    funext fun i => Fin.elim0 i,Stock.value_closed]

def accepted (u : Site) (P : Program) (x : Element u) := Proved u.M.mem P x.val

theorem accepts (u : Site) (P : Program) : closed (accepted u P) P := by
  intro c hc v g
  unfold accepted
  rw [value]
  apply internal_rule u.K u.S c hc _ (fun i => (v i).present)
  intro p hp
  change Proved _ _ (u.S.value (val ∘ v) p)
  rw [← value]
  exact g p hp

theorem standard (u : Site) (P : Program) (t : Word) :
    accepted u P (literal t) ↔ TrueIn u.M (Form.success P t) := by
  rw [accepted,concrete]
  exact standard_proved u.K u.S _

end Element
end
end SetLogic.Horn
