module

public import IIR.SetTheory.RecodingLaws

@[expose] public section

set_option autoImplicit false

/-! Assign an internal H-code to each actual finite Matrix, independently of Horn
proof codes. The encoding relation uses no truth predicate, so subcodes can be
recovered directly from a code already in the inner domain. -/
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

/-! Read the finite assignment of the given formula from the left, using actual
ordered pairs. -/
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

/-! Derive the original separation and collection instances for each external Matrix
from the eight formulas and the two uniform conditions. -/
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

/-! For a transitive domain satisfying the seven specified clauses and the remaining
clauses of inside, ambient KP supplies every external KP instance. Induction uses only
a fixed relativised formula in the ambient model. -/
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

/-! Transform the finite table for the three-block premise by adding just one set
parameter. The very domain supplied by reflection witnesses the original requirement. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open OneMatrix (six)
variable {A : F (n+3)} {σ : Fin (n+1) → D}

theorem recover (k : KPRules M) (e : Extensional M) (a : Matrix A)
    (i : Interior M h Seven.table) (v : Members M h σ)
    (p : Replies (test A) M σ h) :
    Replies A M (σ ∘ Fin.succ) h := by
  have m := (relative (test A) (test_mat A a) i.trans v).mpr p
  have o := resume ((kp_rules _).mp (Seven.all_KP k e i)) (ext_domain e i.trans) a m
  exact (relative A a i.trans (ρ := σ ∘ Fin.succ) (fun j => v j.succ)).mp o

end SetLogic.Slice

/-! Finite numerical checks for the uniform order. The syntax permits only bounded
downward search and introduces no universal program evaluator. -/
namespace SetLogic.Test
variable {N : Type} {n m : Nat}

def triangle : Nat → Nat
  | 0 => 0
  | i+1 => triangle i + (i+1)
def joinNat (i j : Nat) : Nat := triangle (i+j) + j + 1

structure Ops (N : Type) where
  zero : N
  succ : N → N
  join : N → N → N
  less : N → N → Prop
  mark : N → N → Prop

def usual : Ops Nat := ⟨0,Nat.succ,joinNat, (· < ·),fun v i => v.testBit i = true⟩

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

inductive B : Nat → Type
  | eq {n : Nat} (x y : Tm n) : B n
  | lt {n : Nat} (x y : Tm n) : B n
  | bit {n : Nat} (x y : Tm n) : B n
  | both {n : Nat} (p q : B n) : B n
  | disj {n : Nat} (p q : B n) : B n
  | neg {n : Nat} (p : B n) : B n
  | some {n : Nat} (x : Tm n) (p : B (n+1)) : B n

def B.eval (a : Ops N) : {n : Nat} → (Fin n → N) → B n → Prop
  | _,v,.eq x y => x.eval a v = y.eval a v
  | _,v,.lt x y => a.less (x.eval a v) (y.eval a v)
  | _,v,.bit x y => a.mark (x.eval a v) (y.eval a v)
  | _,v,.both p q => p.eval a v ∧ q.eval a v
  | _,v,.disj p q => p.eval a v ∨ q.eval a v
  | _,v,.neg p => ¬p.eval a v
  | _,v,.some x p => ∃ i, a.less i (x.eval a v) ∧ p.eval a (cons i v)

structure Rule where
  arity : Nat
  out : Tm arity
  args : List (Tm arity)

abbrev Program := List Rule

def Closed (a : Ops N) (P : Program) (Q : N → Prop) :=
  ∀ c ∈ P, ∀ v, (∀ t ∈ c.args, Q (t.eval a v)) → Q (c.out.eval a v)

inductive Produces (P : Program) : Nat → Prop
  | step (c : Rule) (mem : c ∈ P) (v : Fin c.arity → Nat)
      (premises : ∀ t ∈ c.args, Produces P (t.eval usual v)) : Produces P (c.out.eval usual v)

end SetLogic.Test
