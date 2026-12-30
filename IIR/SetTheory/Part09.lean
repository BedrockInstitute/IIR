import IIR.SetTheory.Part08

set_option autoImplicit false

section
/-! 由成员链归纳逐行重建六式译表，连同二叉原码和单元码一起放回内域。 -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i j r x y : D} {n : Nat}

theorem shape_abs (em : Extensional M) (tr : Transitive M h) (i x y : {z // M.mem z h}) :
    shape (onDomain M h).mem n i x y ↔ shape M.mem n i.val x.val y.val := by
  have read (t : {z // M.mem z h}) :
      glyph (onDomain M h).mem n t ↔ glyph M.mem n t.val :=
    absolute (dGlyph n) em tr (cons t Fin.elim0)
  constructor
  · rintro ⟨t,q,l,p,w⟩
    exact ⟨t.val,q.val,(read _).mp l,(ordered_domain tr _ _ _).mp p,(ordered_domain tr _ _ _).mp w⟩
  · rintro ⟨t,q,l,p,w⟩
    exact ⟨⟨t,left_part tr i.property p⟩,⟨q,right_part tr i.property p⟩,
      (read _).mpr l,(ordered_domain tr _ _ _).mpr p,(ordered_domain tr _ _ _).mpr w⟩

end SetLogic.Seven.Recode

end

section
/-! 对每个真正的有限 Matrix 给模型内 H 码。这里还不涉及 Horn 证明码。
    编码关系没有真值谓词，以便从已在内域的码直接取出子码。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

inductive Encoded (m : D → D → Prop) : {n : Nat} → F n → D → Prop where
  | pos {n : Nat} (i j : Fin n) {a b e : D} : glyph m i.val a → glyph m j.val b →
      shape m 0 e a b → Encoded m (.mem i j) e
  | neg {n : Nat} (i j : Fin n) {a b e : D} : glyph m i.val a → glyph m j.val b →
      shape m 1 e a b → Encoded m (.nmem i j) e
  | both {n : Nat} {A B : F n} {a b e : D} : Encoded m A a → Encoded m B b →
      shape m 2 e a b → Encoded m (.and A B) e
  | either {n : Nat} {A B : F n} {a b e : D} : Encoded m A a → Encoded m B b →
      shape m 3 e a b → Encoded m (.or A B) e
  | every {n : Nat} (i : Fin n) {B : F (n+1)} {a b e : D} : glyph m i.val a → Encoded m B b →
      shape m 4 e a b → Encoded m (ball i B) e
  | some {n : Nat} (i : Fin n) {B : F (n+1)} {a b e : D} : glyph m i.val a → Encoded m B b →
      shape m 5 e a b → Encoded m (bex i B) e

inductive Listed (m : D → D → Prop) : {n : Nat} → (Fin n → D) → D → Prop where
  | zero (d : D) : Listed m Fin.elim0 d
  | push {n : Nat} {ρ : Fin n → D} {a b x : D} : Listed m ρ a →
      Graph.ordered m b x a → Listed m (cons x ρ) b

namespace LocalRules
variable (u : LocalRules M)
include u

theorem singleton (x : D) : ∃ z, Graph.single M.mem z x := by
  obtain ⟨z,a,_,g⟩ := u.pair x x
  exact ⟨z,a,fun y hy => (g y hy).elim id id⟩

theorem link (x y : D) : ∃ z, Graph.ordered M.mem z x y := by
  obtain ⟨p,i⟩ := u.singleton x
  obtain ⟨q,j⟩ := u.pair x y
  obtain ⟨r,k⟩ := u.pair p q
  exact ⟨r,p,k.1,q,k.2.1,i,j,k⟩

theorem digit (n : Nat) : ∃ z, glyph M.mem n z := by
  induction n with
  | zero => exact u.zero
  | succ n ih =>
    obtain ⟨i,a⟩ := ih
    obtain ⟨z,b⟩ := u.singleton i
    exact ⟨z,i,b,a⟩

theorem opcode (n : Nat) (a b : D) : ∃ z, shape M.mem n z a b := by
  obtain ⟨t,c⟩ := u.digit n
  obtain ⟨q,f⟩ := u.link a b
  obtain ⟨z,e⟩ := u.link t q
  exact ⟨z,t,q,c,e,f⟩

theorem environment (ρ : Fin n → D) : ∃ d, Listed M.mem ρ d := by
  induction n with
  | zero =>
    have e : ρ = Fin.elim0 := funext fun i => Fin.elim0 i
    obtain ⟨z,_⟩ := u.zero
    exact e.symm ▸ (show ∃ d, Listed M.mem (Fin.elim0 : Fin 0 → D) d from ⟨z,.zero z⟩)
  | succ n ih =>
    obtain ⟨d,t⟩ := ih (ρ ∘ Fin.succ)
    obtain ⟨s,p⟩ := u.link (ρ 0) d
    exact ⟨s, Horn.cons_eta ρ ▸ Listed.push t p⟩

theorem encode (r : Matrix A) : ∃ e, Encoded M.mem A e := by
  induction r with
  | @pos n i j =>
    obtain ⟨a,ai⟩ := u.digit i
    obtain ⟨b,bj⟩ := u.digit j
    obtain ⟨e,p⟩ := u.opcode 0 a b
    exact ⟨e,.pos i j ai bj p⟩
  | @negated n i j =>
    obtain ⟨a,ai⟩ := u.digit i
    obtain ⟨b,bj⟩ := u.digit j
    obtain ⟨e,p⟩ := u.opcode 1 a b
    exact ⟨e,.neg i j ai bj p⟩
  | both _ _ x y =>
    obtain ⟨a,f⟩ := x
    obtain ⟨b,g⟩ := y
    obtain ⟨e,p⟩ := u.opcode 2 a b
    exact ⟨e,.both f g p⟩
  | either _ _ x y =>
    obtain ⟨a,f⟩ := x
    obtain ⟨b,g⟩ := y
    obtain ⟨e,p⟩ := u.opcode 3 a b
    exact ⟨e,.either f g p⟩
  | @every n i B _ y =>
    obtain ⟨a,f⟩ := u.digit i
    obtain ⟨b,g⟩ := y
    obtain ⟨e,p⟩ := u.opcode 4 a b
    exact ⟨e,.every i f g p⟩
  | @some n i B _ y =>
    obtain ⟨a,f⟩ := u.digit i
    obtain ⟨b,g⟩ := y
    obtain ⟨e,p⟩ := u.opcode 5 a b
    exact ⟨e,.some i f g p⟩

end LocalRules
end SetLogic.Seven

end

section
/-! 固定原式所用的有限赋值，以实序对从左逐步取出。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

namespace LocalRules
variable (s : LocalRules M) (em : Extensional M) {d a b : D}
include em

theorem as_eq {x y : D} : same M.mem x y ↔ x = y :=
  ⟨fun p => em _ _ (fun _ => p.right),
    fun p => p ▸ same.refl M.mem _⟩

include s
theorem access (data : Listed M.mem ρ d) (i : Fin n) (v : glyph M.mem i.val a) :
    readAt M.mem a d b ↔ ρ i = b := by
  induction data generalizing a with
  | zero => exact Fin.elim0 i
  | @push n ρ d u x env p ih =>
    cases i using Fin.cases with
    | zero => exact (s.read_zero v p).trans ((as_eq em).trans eq_comm)
    | succ j =>
      obtain ⟨k,hk,g⟩ := v
      exact (s.read_next hk p).trans (ih j g)

omit em in
theorem push_value {B : F (n+1)} (data : Listed M.mem ρ d) (x : D)
    (u : ∀ {ρ d}, Listed M.mem ρ d → (proved M.mem a d ↔ Sat M ρ B)) :
    answer M.mem a x d ↔ Sat M (cons x ρ) B := by
  constructor
  · rintro ⟨_,p,r⟩
    exact (u (data.push p)).mp r
  · intro r
    obtain ⟨_,p⟩ := s.link x d
    exact ⟨_,p,(u (data.push p)).mpr r⟩

theorem correct (code : Encoded M.mem A a) (data : Listed M.mem ρ d) :
    proved M.mem a d ↔ Sat M ρ A := by
  induction code generalizing d with
  | pos i j l r p =>
    rw [s.eval p,Sat]
    simp only [effect,s.access em data i l,s.access em data j r,exists_eq_left',exists_and_left]
  | neg i j l r p =>
    rw [s.eval p,Sat]
    simp only [effect,s.access em data i l,s.access em data j r,exists_eq_left',exists_and_left]
  | both _ _ p f g =>
    rw [s.eval p,Sat,effect,f data,g data]
  | either _ _ p f g =>
    rw [s.eval p,Sat,effect,f data,g data]
  | every i t _ p ih =>
    rw [s.eval p,sat_ball]
    simp only [effect,s.access em data i t,exists_eq_left',s.push_value data _ (fun h => ih h)]
  | some i t _ p ih =>
    rw [s.eval p,sat_bex]
    simp only [effect,s.access em data i t,exists_eq_left',s.push_value data _ (fun h => ih h)]

end LocalRules
end SetLogic.Seven

end

section
/-! 从八式和两条统一条件获得每份外部 Matrix 的原分离与收集。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

namespace LocalRules
variable (s : LocalRules M) (em : Extensional M)
include s em

theorem reply_value {d a : D} {B : F (n+2)} (p : Encoded M.mem B a)
    (r : Listed M.mem ρ d) (x y : D) :
    reply M.mem a y x d ↔ Sat M (cons y (cons x ρ)) B := by
  constructor
  · rintro ⟨_,_,k,l,g⟩
    exact (s.correct em p ((r.push k).push l)).mp g
  · intro t
    obtain ⟨u,k⟩ := s.link x d
    obtain ⟨v,l⟩ := s.link y u
    exact ⟨u,v,k,l,(s.correct em p ((r.push k).push l)).mpr t⟩

theorem can_separate {B : F (n+1)} (v : Matrix B) (ρ : Fin n → D) :
    CanSeparate M (fun x => Sat M (cons x ρ) B) := by
  obtain ⟨p,P⟩ := s.encode v
  obtain ⟨q,Q⟩ := s.encode v.dual
  obtain ⟨a,E⟩ := s.environment ρ
  have pos (x : D) : answer M.mem p x a ↔ Sat M (cons x ρ) B :=
    s.push_value E x fun g => s.correct em P g
  have neg (x : D) : answer M.mem q x a ↔ ¬ Sat M (cons x ρ) B :=
    (s.push_value E x fun g => s.correct em Q g).trans (sat_neg ..)
  intro X
  obtain ⟨Z,sub₀,f⟩ := s.separate X p q a (by
    intro x _
    rw [pos,neg]
    exact ⟨fun t nt => nt t,Classical.byContradiction⟩)
  exact ⟨Z,fun x => ⟨fun hx => ⟨sub₀ x hx,(pos x).mp ((f x (sub₀ x hx)).mp hx)⟩,
    fun ⟨hx,t⟩ => (f x hx).mpr ((pos x).mpr t)⟩⟩

theorem can_collect {B : F (n+2)} (v : Matrix B) (ρ : Fin n → D) :
    CanCollect M (fun x y => Sat M (cons y (cons x ρ)) B) := by
  obtain ⟨p,P⟩ := s.encode v
  obtain ⟨a,E⟩ := s.environment ρ
  intro X g
  obtain ⟨Y,t⟩ := s.collect X p a (by
    intro x hx
    obtain ⟨y,b⟩ := g x hx
    exact ⟨y,(s.reply_value em P E x y).mpr b⟩)
  refine ⟨Y,fun x hx => ?_⟩
  obtain ⟨y,hy,k⟩ := t x hx
  exact ⟨y,hy,(s.reply_value em P E x y).mp k⟩

end LocalRules
end SetLogic.Seven

end

section
/-! 若传递域满足指定七项和 inside 的尾项，母域 KP 给出该域的全部外部 KP 公式实例。
    归纳只利用母域内固定的相对公式。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

theorem inherit_induction (k : KPRules M) (t : Transitive M h)
    {B : F (n+1)} (p : Pure B) (ρ : Fin n → {x // M.mem x h}) :
    SetInd (onDomain M h) (fun x => Sat (onDomain M h) (cons x ρ) B) := by
  let f : Ren (n+1) (n+2) := up Fin.succ
  let Q : F (n+2) := imp (.mem 0 1) (restrict 1 (ren f B))
  have q : Pure Q := .imp .pos ((p.rename f).within _).pure
  let σ := cons h (Subtype.val ∘ ρ)
  have eq (x : D) : Sat M (cons x σ) Q ↔
      ∀ hx : M.mem x h, Sat (onDomain M h) (cons ⟨x,hx⟩ ρ) B := by
    have comp (hx : M.mem x h) :
        Subtype.val ∘ cons (⟨x,hx⟩ : {x // M.mem x h}) ρ = cons x (Subtype.val ∘ ρ) :=
      Horn.cons_map Subtype.val ⟨x,hx⟩ ρ
    simp only [Q,f,sat_imp,Sat,sat_restrict,scoped_ren,cons_up,sat_domain,comp]
    rfl
  intro step x
  refine (eq x.val).mp (k.induction Q q σ ?_ x.val) x.property
  intro y earlier
  apply (eq y).mpr
  exact fun hy => step ⟨y,hy⟩ fun z hz => (eq z.val).mp (earlier z.val hz) (t hy hz)

theorem internal_KP (k : KPRules M) (em : Extensional M) (t : Transitive M h)
    (s : LocalRules (onDomain M h)) : KPRules (onDomain M h) := by
  have e := ext_domain em t
  refine ⟨fun x y _ eq => e x y eq ▸ id,?_,?_,s.inf,fun _ => inherit_induction k t,
    fun _ => s.can_separate e,fun _ => s.can_collect e⟩
  · intro x y
    obtain ⟨z,p,q,_⟩ := s.pair x y
    exact ⟨z,p,q⟩
  · intro x
    obtain ⟨u,su⟩ := s.union x
    exact ⟨u,fun y hy z hz => (su z).mpr ⟨y,hy,hz⟩⟩

theorem all_KP (k : KPRules M) (em : Extensional M) (t : Interior M h table) :
    Models (onDomain M h) KP :=
  (kp_rules _).mpr (internal_KP k em t.trans (domain_rules k t))

theorem all_fragments (k : KPRules M) (em : Extensional M) (t : Interior M h table)
    (L : Fragment) : Interior M h L :=
  ⟨t.trans,t.2.1,fun e _ => (true_domain M h e.val).mp (all_KP k em t e.property)⟩

end SetLogic.Seven

end

section
/-! 统一序的有限数值核验。语法只允许向下有界搜索，不引入通用的程序求值器。 -/
namespace SetLogic.Test
variable {N : Type} {n m : Nat}

structure Ops (N : Type) where
  zero : N
  succ : N → N
  join : N → N → N
  less : N → N → Prop
  mark : N → N → Prop

inductive Tm (n : Nat)
  | zero
  | var (i : Fin n)
  | succ (x : Tm n)
  | join (x y : Tm n)

def Tm.eval (a : Ops N) (v : Fin n → N) : Tm n → N
  | .zero => a.zero
  | .var i => v i
  | .succ x => a.succ (x.eval a v)
  | .join x y => a.join (x.eval a v) (y.eval a v)

structure Rule where
  arity : Nat
  out : Tm arity
  args : List (Tm arity)

abbrev Program := List Rule

def Closed (a : Ops N) (P : Program) (Q : N → Prop) :=
  ∀ c ∈ P, ∀ v, (∀ t ∈ c.args, Q (t.eval a v)) → Q (c.out.eval a v)

end SetLogic.Test

end

section
/-! KPi.Reduction.Arithmetic.Coding。输入向量用 Fin 函数。末位直接放输出。 -/
namespace SetLogic.PR.Arith
variable {k m n : Nat}

abbrev Args (k n : Nat) := Fin k → Fin n
abbrev up₂ (i : Fin n) : Fin (n+2) := i.succ.succ
abbrev up₃ (i : Fin n) : Fin (n+3) := i.succ.succ.succ
abbrev up₄ (i : Fin n) : Fin (n+4) := i.succ.succ.succ.succ
abbrev v₁ : Fin (n+2) := Fin.succ 0
abbrev v₂ : Fin (n+3) := up₂ 0
abbrev v₃ : Fin (n+4) := up₃ 0

def Empty (x : Fin n) := ball x (.nmem 0 x.succ)

def Next (x y : Fin n) : F n :=
  .and (.mem x y) (.and (subeq x y) (ball y (.or (.mem 0 x.succ) (eqv 0 x.succ))))

def Ordinal (w : Fin n) : F n :=
  .and (tran w) (.and (ball w (tran 0))
    (ball w (ball w.succ (.or (.mem v₁ 0) (.or (eqv v₁ 0) (.mem 0 v₁))))))

def NatSet (w : Fin n) : F n :=
  .and (Ordinal w) (.and (bex w (Empty 0))
    (.and (ball w (bex w.succ (Next v₁ 0))) (ball w (.or (Empty 0) (bex 0 (Next 0 v₁))))))

def Unordered (a b p : Fin n) : F n :=
  .and (.mem a p) (.and (.mem b p) (ball p (.or (eqv 0 a.succ) (eqv 0 b.succ))))

def PairOf (a b p : Fin n) : F n :=
  bex p (.and (Unordered a.succ a.succ 0) (bex p.succ
    (.and (Unordered (up₂ a) (up₂ b) 0) (Unordered v₁ 0 (up₂ p)))))

def Tuple : {k n : Nat} → Args k n → Fin n → Fin n → F n
  | 0, _, _, y, t => eqv t y
  | _+1, _, xs, y, t => bex t (bex 0
      (.and (PairOf (up₂ (xs 0)) 0 (up₂ t))
        (Tuple (fun i => up₂ (xs i.succ)) (up₂ y) 0)))

def At (g : Fin n) (xs : Args k n) (y : Fin n) : F n :=
  bex g (Tuple (fun i => (xs i).succ) y.succ 0)

def Holds (w g x y : Fin n) : F n :=
  bex w (.and (Empty 0) (At g.succ (args x.succ y.succ) 0))

end SetLogic.PR.Arith

end

section
/-! 对应 Graphs 的 block 与图等式。源语言的 k+n 上下文在 Lean 写作 n+k，首 k 位仍为新绑定变量。 -/
namespace SetLogic.PR.Arith
variable {k l m n : Nat}

def skip : (k : Nat) → Ren n (n+k)
  | 0, i => i
  | k+1, i => (skip k i).succ

def front : (k n : Nat) → Args k (n+k)
  | 0, _ => Fin.elim0
  | k+1, n => cons 0 (fun i => (front k n i).succ)

def block : (k : Nat) → Fin n → F (n+k) → F n
  | 0, _, A => A
  | k+1, w, A => block k w (ball (skip k w) A)

def first (k : Nat) {m : Nat} (ρ : Ren (m+k) n) : Ren k n :=
  fun i => ρ (front k m i)

def rest (k : Nat) {m : Nat} (ρ : Ren (m+k) n) : Ren m n :=
  fun i => ρ (skip k i)

def Total (w g : Fin n) (xs : Args k n) : F n :=
  bex w (At g.succ (fun i => (xs i).succ) 0)

def Single (w g : Fin n) (xs : Args k n) : F n :=
  ball w (ball w.succ (imp (At (up₂ g) (fun i => up₂ (xs i)) v₁)
    (imp (At (up₂ g) (fun i => up₂ (xs i)) 0) (eqv v₁ 0))))

def Function (k : Nat) (w g : Fin n) : F n :=
  block k w (.and (Total (skip k w) (skip k g) (front k n))
    (Single (skip k w) (skip k g) (front k n)))

def Together : {l : Nat} → Fin n → Args l n → Args k n → Args l n → F n
  | 0, w, _, _, _ => eqv w w
  | _+1, w, gs, xs, ys =>
    .and (At (gs 0) xs (ys 0)) (Together w (fun i => gs i.succ) xs (fun i => ys i.succ))

def NullLaw (k : Nat) (w g : Fin n) : F n :=
  block k w (ball (skip k w)
    (imp (At (skip k g).succ (fun i => (front k n i).succ) 0) (Empty 0)))

def NextLaw (w g : Fin n) : F n :=
  ball w (ball w.succ (imp (At (up₂ g) (cons v₁ Fin.elim0) 0) (Next v₁ 0)))

def VarLaw (i : Fin k) (w g : Fin n) : F n :=
  block k w (ball (skip k w)
    (imp (At (skip k g).succ (fun j => (front k n j).succ) 0) (eqv 0 (front k n i).succ)))

def CompBody (w g f : Fin n) (hs : Args l n) (xs : Args k n) (ys : Args l n) : F n :=
  imp (Together w hs xs ys) (ball w (imp (At f.succ (fun i => (ys i).succ) 0)
    (At g.succ (fun i => (xs i).succ) 0)))

def CompLaw (k : Nat) (w g f : Fin n) (hs : Args l n) : F n :=
  let j := fun i => skip l (skip k i)
  block k w (block l (skip k w)
    (CompBody (j w) (j g) (j f) (fun i => j (hs i))
      (fun i => skip l (front k n i)) (front l (n+k))))

def Base (w g z : Fin n) (xs : Args k n) : F n :=
  ball w (imp (Empty 0) (ball w.succ
    (imp (At (up₂ z) (fun i => up₂ (xs i)) 0)
      (At (up₂ g) (cons v₁ (fun i => up₂ (xs i))) 0))))

def Step (w g h : Fin n) (xs : Args k n) : F n :=
  ball w (ball w.succ (imp (Next v₁ 0)
    (ball (up₂ w) (imp (At (up₃ g) (cons v₂ (fun i => up₃ (xs i))) 0)
      (ball (up₃ w)
        (imp (At (up₄ h) (cons v₃ (cons v₁ (fun i => up₄ (xs i)))) 0)
          (At (up₄ g) (cons v₂ (fun i => up₄ (xs i))) 0)))))))

def RecLaw (k : Nat) (w g z h : Fin n) : F n :=
  block k w (.and (Base (skip k w) (skip k g) (skip k z) (front k n))
    (Step (skip k w) (skip k g) (skip k h) (front k n)))

end SetLogic.PR.Arith

end

section
/-! 每个连续子块占根加其下所有结点。组合结点先放外函数再从头到尾放内函数。 -/
namespace SetLogic.PR
namespace Arith
variable {k l m n : Nat}

def width : {l : Nat} → (Fin l → Nat) → Nat
  | 0, _ => 0
  | _+1, h => width (fun i => h i.succ) + (h 0 + 1)

def count : {k : Nat} → PR k → Nat
  | _, .null => 0
  | _, .next => 0
  | _, .var _ => 0
  | _, .comp f gs => width (fun i => count (gs i)) + (count f + 1)
  | _, .prec z h => (count h + 1) + (count z + 1)

def counts (gs : Fin l → PR k) := width (fun i => count (gs i))

abbrev Table (q : PR k) (n : Nat) := Ren (count q + 1) n

def roots : {l : Nat} → (gs : Fin l → PR k) → Ren (counts gs) n → Args l n
  | 0, _, _ => Fin.elim0
  | _+1, gs, ρ => cons (first (count (gs 0)+1) ρ 0) (roots (fun i => gs i.succ) (rest (count (gs 0)+1) ρ))

def Equation : {k : Nat} → (q : PR k) → Fin n → Table q n → F n
  | k, .null, w, G => NullLaw k w (G 0)
  | _, .next, w, G => NextLaw w (G 0)
  | _, .var i, w, G => VarLaw i w (G 0)
  | k, .comp f gs, w, G => CompLaw k w (G 0) (G v₁)
      (roots gs (rest (count f+1) (fun i => G i.succ)))
  | k+1, .prec z _, w, G => RecLaw k w (G 0) (G v₁)
      (rest (count z+1) (fun i => G i.succ) 0)

def siblings : {l : Nat} → (gs : Fin l → PR k) → ((i : Fin l) → Table (gs i) n → F n) →
    Fin n → Ren (counts gs) n → F n
  | 0, _, _, w, _ => eqv w w
  | _+1, gs, ds, w, ρ =>
    .and (ds 0 (first (count (gs 0)+1) ρ))
      (siblings (fun i => gs i.succ) (fun i => ds i.succ) w (rest (count (gs 0)+1) ρ))

def node (q : PR k) (w : Fin n) (G : Table q n) (kids : F n) : F n :=
  .and (Function k w (G 0)) (.and (Equation q w G) kids)

def Children : {k : Nat} → (q : PR k) → Fin n → Ren (count q) n → F n
  | _, .null, w, _ => eqv w w
  | _, .next, w, _ => eqv w w
  | _, .var _, w, _ => eqv w w
  | _, .comp f gs, w, ρ =>
    .and (let G := first (count f+1) ρ
          node f w G (Children f w (fun i => G i.succ)))
      (siblings gs (fun i G => node (gs i) w G (Children (gs i) w (fun j => G j.succ)))
         w (rest (count f+1) ρ))
  | _, .prec z h, w, ρ =>
    .and (let G := first (count z+1) ρ
          node z w G (Children z w (fun i => G i.succ)))
      (let G := rest (count z+1) ρ
       node h w G (Children h w (fun i => G i.succ)))

def Def (q : PR k) (w : Fin n) (G : Table q n) : F n :=
  node q w G (Children q w (fun i => G i.succ))

def Defs (gs : Fin l → PR k) (w : Fin n) (ρ : Ren (counts gs) n) : F n :=
  siblings gs (fun i => Def (gs i) w) w ρ

end Arith
open Arith
def Good {k : Nat} (q : PR k) : F (count q + 2) := .and (NatSet 0) (Def q 0 Fin.succ)

end SetLogic.PR

end

section
/-! 全称封闭覆盖整个图列。进步句先绑定 x，再绑定 y，最内的 0 因而交给程序的首参 y。 -/
namespace SetLogic.PR
namespace Arith
variable {n : Nat}

def Progress (w g X : Fin n) : F n :=
  ball w (imp (ball w.succ
    (imp (Holds (up₂ w) (up₂ g) 0 v₁) (.mem 0 (up₂ X)))) (.mem 0 X.succ))

def TI (w g X : Fin n) : F n :=
  imp (subeq X w) (imp (Progress w g X) (ball w (.mem 0 X.succ)))

def SetTI (w g : Fin n) : F n := .all (TI w.succ g.succ 0)

end Arith
open Arith

def WF (q : PR 2) : F 0 := close (imp (Good q) (SetTI 0 v₁))

end SetLogic.PR

end

section
/-! Good 及全称集归纳的矩阵均为有界式。 -/
namespace SetLogic.PR.Arith
variable {k l m n : Nat} {A B : F n}

theorem mImp (a : Matrix A) (b : Matrix B) : Matrix (imp A B) := .either a.dual b
theorem mEq {x y : Fin n} : Matrix (eqv x y) := .both (matrix_subeq _ _) (matrix_subeq _ _)
theorem mEmpty {x : Fin n} : Matrix (Empty x) := .every .negated
theorem mNext {x y : Fin n} : Matrix (Next x y) :=
  .both .pos (.both (matrix_subeq _ _) (.every (.either .pos mEq)))
theorem mNatSet {w : Fin n} : Matrix (NatSet w) :=
  .both (.both (matrix_tran _) (.both (.every (matrix_tran _))
    (.every (.every (.either .pos (.either mEq .pos))))))
    (.both (.some mEmpty)
      (.both (.every (.some mNext)) (.every (.either mEmpty (.some mNext)))))
theorem mUnordered {a b t : Fin n} : Matrix (Unordered a b t) :=
  .both .pos (.both .pos (.every (.either mEq mEq)))
theorem mPairOf {a b t : Fin n} : Matrix (PairOf a b t) :=
  .some (.both mUnordered (.some (.both mUnordered mUnordered)))

theorem mTuple {xs : Args k n} {y t : Fin n} : Matrix (Tuple xs y t) := by
  induction k generalizing n with
  | zero => exact mEq
  | succ k ih => exact .some (.some (.both mPairOf ih))

theorem mAt {xs : Args k n} {g y : Fin n} : Matrix (At g xs y) := .some mTuple
theorem mHolds {w g x y : Fin n} : Matrix (Holds w g x y) := .some (.both mEmpty mAt)

theorem mBlock {w : Fin n} {A : F (n+k)} (a : Matrix A) : Matrix (block k w A) := by
  induction k with
  | zero => exact a
  | succ k ih => exact ih (.every a)

theorem mFunction {w g : Fin n} : Matrix (Function k w g) :=
  mBlock (.both (.some mAt) (.every (.every (mImp mAt (mImp mAt mEq)))))

theorem mTogether {w : Fin n} {hs ys : Args l n} {xs : Args k n} :
    Matrix (Together w hs xs ys) := by
  induction l with
  | zero => exact mEq
  | succ l ih => exact .both mAt ih

theorem mEquation {q : PR k} {w : Fin n} {G : Table q n} : Matrix (Equation q w G) := by
  cases q with
  | null => exact mBlock (.every (mImp mAt mEmpty))
  | next => exact .every (.every (mImp mAt mNext))
  | var i => exact mBlock (.every (mImp mAt mEq))
  | comp f gs => exact mBlock (mBlock (mImp mTogether (.every (mImp mAt mAt))))
  | prec z s =>
    exact mBlock (.both (.every (mImp mEmpty (.every (mImp mAt mAt))))
      (.every (.every (mImp mNext (.every (mImp mAt (.every (mImp mAt mAt))))))))

theorem mDefs {gs : Fin l → PR k} (w : Fin n) (ρ : Ren (counts gs) n)
    (hit : ∀ i G, Matrix (Def (gs i) w G)) : Matrix (Defs gs w ρ) := by
  induction l with
  | zero => exact mEq
  | succ l ih =>
    exact .both (hit 0 _) (ih (gs := fun i => gs i.succ) _ (fun i => hit i.succ))

theorem mDef {q : PR k} (w : Fin n) (G : Table q n) : Matrix (Def q w G) := by
  induction q with
  | null | next | var _ => exact .both mFunction (.both mEquation mEq)
  | comp f gs hf hs =>
    exact .both mFunction (.both mEquation (.both (hf _) (mDefs (gs := gs) w _ hs)))
  | prec z h hz hh =>
    exact .both mFunction (.both mEquation (.both (hz _) (hh _)))

theorem mTI {w g X : Fin n} : Matrix (TI w g X) :=
  mImp (matrix_subeq _ _) (mImp (.every (mImp (.every (mImp mHolds .pos)) .pos)) (.every .pos))

end SetLogic.PR.Arith
namespace SetLogic.PR
open Arith

theorem matrix_good {k : Nat} (q : PR k) : Matrix (Good q) := .both mNatSet (mDef _ _)
theorem pure_wf (q : PR 2) : Pure (WF q) :=
  .closed (.imp (matrix_good q).pure (.each mTI.pure))

end SetLogic.PR

end
