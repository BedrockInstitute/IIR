module

public import IIR.Verification.Recovery

@[expose] public section

set_option autoImplicit false

/-! The two bounded formulas take two and four arguments respectively. The three new
positions for the nested search are numbered 2, 1 and 0 from outside in. -/
namespace SetLogic.Line
open Test
variable {N : Type} {n m : Nat} (H : B 2) (E : B 4)

def Head (k t : Tm n) : B n := H.sub (PR.args k t)
def Edge (k b y x : Tm n) : B n := E.sub (args4 k b y x)

def p0 : Tm (n+1) := .var 0
def p1 : Tm (n+2) := .var (Fin.succ 0)
def p2 : Tm (n+3) := .var (Fin.succ (Fin.succ 0))

def all2 (u : Tm n) (q : B (n+2)) : B n := .every u (.every u.wk q)
def all3 (u : Tm n) (q : B (n+3)) : B n := .every u (all2 u.wk q)
def ex3 (u : Tm n) (q : B (n+3)) : B n := .some u (.some u.wk (.some u.wk.wk q))

variable (a : Ops N) (v : Fin n → N)

theorem cons_eval (x : Tm n) (σ : Fin m → Tm n) :
    (fun i => (cons x σ i).eval a v) = cons (x.eval a v) (fun i => (σ i).eval a v) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem nil_eval : (fun i : Fin 0 => (Fin.elim0 i : Tm n).eval a v) = Fin.elim0 :=
  funext fun i => Fin.elim0 i

theorem eval_Head (k t : Tm n) :
    (Head H k t).eval a v ↔ header H a (k.eval a v) (t.eval a v) := by
  simp only [Head,header,B.eval_sub,PR.args,cons_eval,nil_eval]

theorem eval_Edge (k b y x : Tm n) :
    (Edge E k b y x).eval a v ↔ edge E a (k.eval a v) (b.eval a v) (y.eval a v) (x.eval a v) := by
  simp only [Edge,edge,B.eval_sub,args4,PR.args,cons_eval,nil_eval]

theorem eval_all2 (u : Tm n) (q : B (n+2)) :
    (all2 u q).eval a v ↔ ∀ x, a.less x (u.eval a v) →
      ∀ y, a.less y (u.eval a v) → q.eval a (cons y (cons x v)) := by
  simp only [all2,B.eval_every,Tm.eval_wk]

theorem eval_all3 (u : Tm n) (q : B (n+3)) :
    (all3 u q).eval a v ↔ ∀ x, a.less x (u.eval a v) →
      ∀ y, a.less y (u.eval a v) → ∀ z, a.less z (u.eval a v) →
        q.eval a (cons z (cons y (cons x v))) := by
  simp only [all3,B.eval_every,eval_all2,Tm.eval_wk]

theorem eval_ex3 (u : Tm n) (q : B (n+3)) :
    (ex3 u q).eval a v ↔ ∃ x, a.less x (u.eval a v) ∧
      ∃ y, a.less y (u.eval a v) ∧ ∃ z, a.less z (u.eval a v) ∧
        q.eval a (cons z (cons y (cons x v))) := by
  simp only [ex3,B.eval,Tm.eval_wk]

end SetLogic.Line

/-! Once a direction wins, the reverse direction cannot win at any later time bound.
Here each finite grid is checked only for comparability and transitivity within that
grid. -/
namespace SetLogic.Line
open Test
variable {N : Type} {m : Nat} (E : B 4)

def Wins (k b y x : Tm m) : B m :=
  .both (.neg (.eq y x))
    (.both (Edge E k b y x)
      (.both (.disj (.lt y x) (.neg (Edge E k b x y)))
        (.every b (.neg (Edge E k.wk p0 x.wk y.wk)))))

def Seen (k t y x : Tm m) : B m := .some t (Wins E k.wk p0 y.wk x.wk)

def Square (k n t : Tm m) : B m :=
  .both
    (all2 (.succ n) (.imply (.neg (.eq p1 p0))
      (.disj (Seen E k.wk.wk t.wk.wk p1 p0) (Seen E k.wk.wk t.wk.wk p0 p1))))
    (all3 (.succ n) (.imply (Seen E k.wk.wk.wk t.wk.wk.wk p2 p1)
      (.imply (Seen E k.wk.wk.wk t.wk.wk.wk p1 p0)
        (Seen E k.wk.wk.wk t.wk.wk.wk p2 p0))))

variable (a : Ops N) (v : Fin m → N)

theorem eval_Wins (k b y x : Tm m) :
    (Wins E k b y x).eval a v ↔ wins E a (k.eval a v) (b.eval a v) (y.eval a v) (x.eval a v) := by
  simp only [Wins,wins,Ne,B.eval,eval_Edge,B.eval_every,p0,Tm.eval_wk,Tm.eval,cons_zero]

theorem eval_Seen (k t y x : Tm m) :
    (Seen E k t y x).eval a v ↔ seen E a (k.eval a v) (t.eval a v) (y.eval a v) (x.eval a v) := by
  simp only [Seen,seen,B.eval,eval_Wins,p0,Tm.eval_wk,Tm.eval,cons_zero]

theorem eval_Square (k n t : Tm m) :
    (Square E k n t).eval a v ↔ square E a (k.eval a v) (n.eval a v) (t.eval a v) := by
  simp only [Square,square,Ne,B.eval,eval_all2,eval_all3,B.eval_imply,eval_Seen,p0,p1,p2,
    Tm.eval_wk,Tm.eval,cons_zero,cons_succ]

end SetLogic.Line

/-! A valid point carries its arguments, approval and a closed grid. Its defining
condition includes all three search bounds. -/
namespace SetLogic.Line
open Test
variable {N : Type} {m : Nat} (H : B 2) (E : B 4)

def Unique (k n t u : Tm m) : B m :=
  all3 u (.imply (.eq u.wk.wk.wk (.join p2 (.join p1 p0)))
    (.both (.eq p2 k.wk.wk.wk) (.both (.eq p1 n.wk.wk.wk) (.eq p0 t.wk.wk.wk))))

def G (k n t u : Tm m) : B m :=
  .both (.neg (.eq u .zero))
    (.both (.eq u (.join k (.join n t)))
      (.both (.lt k u) (.both (.lt n u) (.both (.lt t u)
        (.both (Unique k n t u) (.both (Head H k t) (Square E k n t)))))))

def Good : B 4 := G H E (.var 0) (.var 1) (.var 2) (.var 3)

def someGood (u : Tm m) (q : B (m+3)) : B m :=
  ex3 u (.both (G H E p2 p1 p0 u.wk.wk.wk) q)

def Valid (u : Tm m) : B m := someGood H E u (.eq .zero .zero)

variable (a : Ops N) (v : Fin m → N)

theorem eval_Unique (k n t u : Tm m) :
    (Unique k n t u).eval a v ↔ unique a (k.eval a v) (n.eval a v) (t.eval a v) (u.eval a v) := by
  simp only [Unique,unique,eval_all3,B.eval,B.eval_imply,p0,p1,p2,Tm.eval_wk,Tm.eval,
    cons_zero,cons_succ]

theorem eval_G (k n t u : Tm m) :
    (G H E k n t u).eval a v ↔
      g H E a (k.eval a v) (n.eval a v) (t.eval a v) (u.eval a v) := by
  simp only [G,eval_Unique,eval_Head,eval_Square,B.eval,Tm.eval]
  exact ⟨fun ⟨z,h,r,s,l,w,p,b⟩ => ⟨z,h,r,s,l,w,p,b⟩,
    fun ⟨z,h,r,s,l,w,p,b⟩ => ⟨z,h,r,s,l,w,p,b⟩⟩

theorem eval_Good (k n t u : N) :
    (Good H E).eval a (args4 k n t u) ↔ g H E a k n t u :=
  eval_G H E a (args4 k n t u) (.var 0) (.var 1) (.var 2) (.var 3)

theorem eval_someGood (u : Tm m) (q : B (m+3)) :
    (someGood H E u q).eval a v ↔
      ∃ k n t, g H E a k n t (u.eval a v) ∧ q.eval a (cons t (cons n (cons k v))) := by
  simp only [someGood,eval_ex3,B.eval,eval_G,p0,p1,p2,Tm.eval_wk,Tm.eval,cons_zero,cons_succ]
  exact ⟨fun ⟨k,_,n,_,t,_,p,h⟩ => ⟨k,n,t,p,h⟩,
    fun ⟨k,n,t,p,h⟩ => ⟨k,p.key,n,p.pos,t,p.cost,p,h⟩⟩

theorem eval_Valid (u : Tm m) :
    (Valid H E u).eval a v ↔ valid H E a (u.eval a v) := by
  simp only [Valid,eval_someGood,B.eval,Tm.eval,and_true,valid]

end SetLogic.Line

/-! Under any interpretation, an incoming edge gives an actual bounded hit for the
original code. This requires neither full arithmetic nor a total order. -/
namespace SetLogic.Line
open Test
variable {N : Type} {H : B 2} {E : B 4} {a : Ops N}
variable {k m s u l n t v : N}

theorem g.same (p : g H E a k m s u) (q : g H E a l n t u) :
    k = l ∧ m = n ∧ s = t :=
  q.only k p.key m p.pos s p.cost p.code

theorem good_step (p : g H E a k n t u) (h : r H E a v u) :
    ∃ l m s, g H E a l m s v ∧
      (a.less l k ∨ l = k ∧ ((m = n ∧ a.less v u) ∨ ∃ b, edge E a k b m n)) := by
  rcases h.2 with e | q | ⟨l,m,s,i,j,z,f,d,before⟩
  · exact False.elim (p.nonzero e)
  · exact False.elim (q.1.2 ⟨k,n,t,p⟩)
  · obtain ⟨rfl,rfl,rfl⟩ := d.same p
    refine ⟨l,m,s,f,?_⟩
    rcases before with e | ⟨rfl,w⟩
    · exact .inl e
    · refine .inr ⟨rfl,?_⟩
      rcases w with e | ⟨b,_,x⟩ | ⟨b,_,x⟩
      · exact .inl e
      · exact .inr ⟨b,x.2.1⟩
      · exact .inr ⟨b,x.2.1⟩

theorem bad_step (p : ¬ valid H E a u) (nz : u ≠ a.zero) (h : r H E a v u) :
    v ≠ a.zero ∧ (valid H E a v ∨ a.less v u) := by
  refine ⟨h.1,?_⟩
  rcases h.2 with e | q | ⟨_,_,_,i,j,z,_,d,_⟩
  · exact False.elim (nz e)
  · exact q.2
  · exact False.elim (p ⟨i,j,z,d⟩)

theorem top_step (h : r H E a v a.zero) : v ≠ a.zero := h.1

theorem below_top (H : B 2) (E : B 4) (a : Ops N) (p : v ≠ a.zero) :
    r H E a v a.zero := ⟨p,.inl rfl⟩

end SetLogic.Line

/-! The bounded formula for the uniform order has zero as its greatest point. For
valid points with different coordinates a direction established by either point
suffices. -/
namespace SetLogic.Line
open Test
variable {N : Type} {d : Nat} (H : B 2) (E : B 4)

def Before (k m s u l n t v : Tm d) : B d :=
  .disj (.lt k l) (.both (.eq k l)
    (.disj (.both (.eq m n) (.lt u v)) (.disj (Seen E k s m n) (Seen E k t m n))))

def Against (k m s u v : Tm d) : B d :=
  someGood H E v (Before E k.wk.wk.wk m.wk.wk.wk s.wk.wk.wk u.wk.wk.wk p2 p1 p0 v.wk.wk.wk)

def Together (u v : Tm d) : B d :=
  someGood H E u (Against H E p2 p1 p0 u.wk.wk.wk v.wk.wk.wk)

def Rel (u v : Tm d) : B d :=
  .both (.neg (.eq u .zero)) (.disj (.eq v .zero)
    (.disj (.both (.both (.neg (.eq v .zero)) (.neg (Valid H E v)))
      (.disj (Valid H E u) (.lt u v))) (Together H E u v)))

def U : B 2 := Rel H E (.var 0) (.var 1)

variable (a : Ops N) (ρ : Fin d → N)

theorem eval_Before (k m s u l n t v : Tm d) :
    (Before E k m s u l n t v).eval a ρ ↔ before E a
      (k.eval a ρ) (m.eval a ρ) (s.eval a ρ) (u.eval a ρ)
      (l.eval a ρ) (n.eval a ρ) (t.eval a ρ) (v.eval a ρ) := by
  simp only [Before,before,B.eval,eval_Seen]

theorem eval_Against (k m s u v : Tm d) :
    (Against H E k m s u v).eval a ρ ↔
      ∃ l n t, g H E a l n t (v.eval a ρ) ∧ before E a (k.eval a ρ)
        (m.eval a ρ) (s.eval a ρ) (u.eval a ρ) l n t (v.eval a ρ) := by
  simp only [Against,eval_someGood,eval_Before,p0,p1,p2,Tm.eval_wk,Tm.eval,
    cons_zero,cons_succ]

theorem eval_Together (u v : Tm d) :
    (Together H E u v).eval a ρ ↔ ∃ k m s l n t,
      g H E a k m s (u.eval a ρ) ∧ g H E a l n t (v.eval a ρ) ∧
        before E a k m s (u.eval a ρ) l n t (v.eval a ρ) := by
  simp only [Together,eval_someGood,eval_Against,p0,p1,p2,Tm.eval_wk,Tm.eval,
    cons_zero,cons_succ]
  exact ⟨fun ⟨k,m,s,p,l,n,t,q,h⟩ => ⟨k,m,s,l,n,t,p,q,h⟩,
    fun ⟨k,m,s,l,n,t,p,q,h⟩ => ⟨k,m,s,p,l,n,t,q,h⟩⟩

theorem eval_Rel (u v : Tm d) :
    (Rel H E u v).eval a ρ ↔ r H E a (u.eval a ρ) (v.eval a ρ) := by
  simp only [Rel,r,Ne,B.eval,Tm.eval,eval_Valid,eval_Together]

theorem eval_U (u v : N) : (U H E).eval a (PR.args u v) ↔ r H E a u v :=
  eval_Rel H E a (PR.args u v) (.var 0) (.var 1)

end SetLogic.Line

/-! Opposite directions cannot win at different bounds. On a finite grid carrying a
strict order, removing the time bound preserves exactly the results of that grid. -/
namespace SetLogic.Line
open Test
variable {H : B 2} {E : B 4} {i j k n t m s x y z : Nat}

def leads (E : B 4) (k y x : Nat) := ∃ b, wins E usual k b y x

theorem wins.opposite (p : wins E usual k i x y) (q : wins E usual k j y x) : False := by
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact q.2.2.2 i h p.2.1
  · have xy : x < y := p.2.2.1.resolve_right (fun n => n q.2.1)
    have yx : y < x := q.2.2.1.resolve_right (fun n => n p.2.1)
    omega
  · exact p.2.2.2 j h q.2.1

theorem leads.ne (p : leads E k x y) : x ≠ y := by
  obtain ⟨_,f⟩ := p
  exact f.1

theorem leads.opposite (p : leads E k x y) (q : leads E k y x) : False := by
  obtain ⟨_,f⟩ := p
  obtain ⟨_,g⟩ := q
  exact f.opposite g

theorem seen.forget (p : seen E usual k t x y) : leads E k x y := by
  obtain ⟨b,_,f⟩ := p
  exact ⟨b,f⟩

theorem square.agree (p : square E usual k n t) (hx : x ≤ n) (hy : y ≤ n) :
    seen E usual k t x y ↔ leads E k x y := by
  refine ⟨seen.forget,?_⟩
  intro q
  rcases p.1 x (Nat.lt_succ_of_le hx) y (Nat.lt_succ_of_le hy) q.ne with f | f
  · exact f
  · exact False.elim (q.opposite f.forget)

theorem square.chain (p : square E usual k n t) (hx : x ≤ n) (hy : y ≤ n) (hz : z ≤ n)
    (h : leads E k x y) (f : leads E k y z) : leads E k x z :=
  (p.2 x (Nat.lt_succ_of_le hx) y (Nat.lt_succ_of_le hy) z (Nat.lt_succ_of_le hz)
    ((p.agree hx hy).mpr h) ((p.agree hy hz).mpr f)).forget

theorem square.cmp (p : square E usual k n t) (q : square E usual k m s) (e : n ≠ m) :
    leads E k n m ∨ leads E k m n := by
  rcases Nat.le_total n m with h | h
  · exact (q.1 n (Nat.lt_succ_of_le h) m (Nat.lt_succ_self _) e).imp seen.forget seen.forget
  · exact (p.1 n (Nat.lt_succ_self _) m (Nat.lt_succ_of_le h) e).imp seen.forget seen.forget

theorem square.either (p : square E usual k n t) (q : square E usual k m s) :
    seen E usual k t n m ∨ seen E usual k s n m ↔ leads E k n m := by
  refine ⟨Or.rec seen.forget seen.forget,?_⟩
  intro h
  rcases Nat.le_total n m with e | e
  · exact .inr ((q.agree e (Nat.le_refl _)).mpr h)
  · exact .inl ((p.agree (Nat.le_refl _) e).mpr h)

theorem square.three (p : square E usual k x i) (q : square E usual k y j)
    (d : square E usual k z t) (f : leads E k x y) (e : leads E k y z) :
    leads E k x z := by
  by_cases xbig : y ≤ x ∧ z ≤ x
  · exact p.chain (Nat.le_refl _) xbig.1 xbig.2 f e
  by_cases ybig : x ≤ y ∧ z ≤ y
  · exact q.chain ybig.1 (Nat.le_refl _) ybig.2 f e
  exact d.chain (by omega) (by omega) (Nat.le_refl _) f e

end SetLogic.Line
