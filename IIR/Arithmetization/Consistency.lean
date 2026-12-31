module

public import IIR.Arithmetization.Sequences

@[expose] public section

set_option autoImplicit false

/-! Read the entire certified tree and its conclusion as unary preorder strings.
Printing the parse again checks the full input, even for nonstandard lengths in a
model. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

open Horn Preorder
variable (P : Horn.Program)

def serial : PR 2 :=
  switch (unary legal (.var 0))
    (switch (unary legal (.var 1))
      (binary (checker P) (unary parseTree (.var 0)) (unary parseTree (.var 1)))
      Algebra.one)
    Algebra.one

theorem scan_iff (u : Tools a lt) (s t : N) :
    a.rel (serial P) s t ↔ a.app legal s = a.zero ∧ a.app legal t = a.zero ∧
      a.rel (checker P) (a.app parseTree s) (a.app parseTree t) := by
  simp only [Algebra.rel,serial,u.switch_correct,u.one_ne,and_false,or_false,
    a.run_binary,a.run_unary,a.var]
  rfl

theorem serial_iff (u : Tools a lt)
    (r : ∀ x, a.app parseTree (a.app printTree x) = x) (s t : N) :
    a.rel (serial P) s t ↔ ∃ d p, a.app printTree d = s ∧ a.app printTree p = t ∧
      a.rel (checker P) d p := by
  rw [scan_iff P u,legal_iff u r,legal_iff u r]
  constructor
  · rintro ⟨⟨d,rfl⟩,⟨p,rfl⟩,h⟩
    rw [r,r] at h
    exact ⟨d,p,rfl,rfl,h⟩
  · rintro ⟨d,p,rfl,rfl,h⟩
    rw [r,r]
    exact ⟨⟨d,rfl⟩,⟨p,rfl⟩,h⟩

theorem serial_at (u : Tools a lt)
    (r : ∀ x, a.app parseTree (a.app printTree x) = x) (p : N) :
    (∃ s, a.rel (serial P) s (a.app printTree p)) ↔ ∃ d, a.rel (checker P) d p := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨_,_,t⟩ := (scan_iff P u _ _).mp h
    rw [r] at t
    exact ⟨_,t⟩
  · rintro ⟨d,h⟩
    exact ⟨_,(serial_iff P u r _ _).mpr ⟨d,p,rfl,rfl,h⟩⟩

theorem nonstandard_string (f : Frame M w) (p : Digits M w) :
    (∃ s, f.arithmetic.rel (serial P) s (f.arithmetic.app printTree p)) ↔
      Proved M.mem P (f.expand p) :=
  (serial_at P f.tools (frame f) _).trans (nonstandard P f p)

theorem standard_string (p : Word) :
    (∃ s, PR.holds (serial P) s (write standard (wire p).bits)) ↔ Generated P p := by
  rw [← print_word]
  exact (serial_at P actual Preorder.external _).trans (Cert.external _ p)

end SetLogic.Cert

/-! Express the absence of any number passing the check by a universally closed
formula. The matrix quantifies only over the number domain and specified sets. -/
namespace SetLogic.Cert
open Seven.Graph
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

open PR.Arith

def excludeCode (u g : Fin n) : F n :=
  ball u (neg (Holds u.succ g.succ 0 0))

def matrix (q : PR 2) : F (PR.Arith.count q + 2) :=
  imp (Good q) (excludeCode 0 v₁)

def forbid (q : PR 2) : F 0 := close (matrix q)

theorem bounded (q : PR 2) : Matrix (matrix q) :=
  mImp (matrix_good q) (.every mHolds.dual)

theorem pure_forbid (q : PR 2) : Pure (forbid q) := .closed (bounded q).pure

theorem read_exclusion {ρ : Fin n → D} {i g : Fin n}
    {q : PR 2} (f : Frame M w) (u : ρ i = w) (d : f.Displays (ρ g) (f.arithmetic.run q)) :
    Sat M ρ (excludeCode i g) ↔ ∀ x, ¬f.arithmetic.rel q x x := by
  simp only [excludeCode,sat_ball,sat_neg,u,allDigits f]
  refine forall_congr' fun x => not_congr ?_
  exact (holdsAt f f.correct (ρ := cons x.val ρ) (i := i.succ) (g := g.succ)
    (x := 0) (y := 0) (u := x) (v := x) u rfl rfl).trans (d _ _)

theorem read_forbid (k : KPRules M) (e : Extensional M) (q : PR 2) :
    TrueIn M (forbid q) ↔ ∀ w, ∀ f : Frame M w, ∀ x, ¬f.arithmetic.rel q x x := by
  rw [forbid,sat_close]
  constructor
  · intro h w f
    obtain ⟨ρ,hg,t⟩ := good_realized f.correct q
    exact (read_exclusion f hg (good_root f.correct hg t)).mp ((sat_imp ..).mp (h ρ) t)
  · intro h ρ
    rw [matrix,sat_imp]
    intro t
    let f : Frame M (ρ 0) := ⟨k,e,good_natural e t⟩
    exact (read_exclusion f rfl (good_root f.correct rfl t)).mpr (h _ f)

end SetLogic.Cert

/-! For each fixed scheme a closed sentence quantifies over numeric certificates. Its
binary primitive recursive program ignores the second input and also prints the
prescribed conclusion in preorder. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

open Horn Raw Rules

def position (o : Ops N) (x : Word) := (ofPat x).eval o Fin.elim0

def aim (x : Word) : PR 2 := code ((ofPat x).sub Fin.elim0)

theorem aim_val (a : Algebra N) (lt : N → N → Prop) (x : Word) (v : Fin 2 → N) :
    a.run (aim x) v = position (inputs a lt) x := by
  rw [aim,a.code_ok lt,Tm.eval_sub,position]
  exact congrArg (fun u => (ofPat x).eval (inputs a lt) u) (funext fun i => Fin.elim0 i)

theorem std_pos (x : Word) : position usual x = encode x := by
  induction x with
  | nil => rfl
  | var i => exact Fin.elim0 i
  | join u v h g => rw [encode,← h,← g]; rfl

theorem env_pos (f : Frame M w) (x : Word) :
    f.expand (position f.ops x) = (modelStock f.kp).term x := by
  rw [position,expanded,← Stock.value_closed]
  exact congrArg (fun v => (modelStock f.kp).value v x)
    (funext fun i => Fin.elim0 i)

def witness (P : Horn.Program) (x : Word) : PR 2 :=
  binary (serial P) (.var 0) (unary Preorder.printTree (aim x))

def deny (P : Horn.Program) (x : Word) := forbid (witness P x)
def consistency (P : Horn.Program) := deny P refute

variable (P : Horn.Program) (x : Word)

theorem witness_eq (a : Algebra N) (lt : N → N → Prop) (s t : N) :
    a.rel (witness P x) s t ↔
      a.rel (serial P) s (a.app Preorder.printTree (position (inputs a lt) x)) := by
  rw [Algebra.rel,witness,a.run_binary,a.var,a.run_unary,aim_val a lt]
  rfl

theorem standard_witness :
    (∃ s, PR.holds (witness P x) s s) ↔ Generated P x := by
  change (∃ s, standard.rel (witness P x) s s) ↔ _
  simp only [witness_eq P x standard (· < ·),inputs_nat,std_pos,Preorder.print_word]
  exact standard_string P x

theorem any_witness (f : Frame M w) :
    (∃ s, f.arithmetic.rel (witness P x) s s) ↔ TrueIn M (Form.success P x) := by
  simp only [witness_eq P x f.arithmetic Frame.smaller]
  rw [nonstandard_string]
  change Proved M.mem P (f.expand (position f.ops x)) ↔ _
  rw [env_pos,standard_proved f.kp]

theorem read_deny (k : KPRules M) (e : Extensional M) :
    TrueIn M (deny P x) ↔ TrueIn M (neg (Form.success P x)) := by
  rw [deny,read_forbid k e,TrueIn,sat_neg]
  constructor
  · intro h z
    obtain ⟨w,r⟩ := Origin.has_natural k e
    let f : Frame M w := ⟨k,e,r⟩
    obtain ⟨s,v⟩ := (any_witness P x f).mpr z
    exact h w f s v
  · exact fun h _ f s p => h ((any_witness P x f).mp ⟨s,p⟩)

end SetLogic.Cert

/-! KP proves that excluding accepted preorder strings is equivalent to excluding the
corresponding proof tables. We also interpret the program on the standard natural
numbers. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

open Horn Raw Rules
variable (P : Horn.Program) (x : Word)

def sameSentence (A B : F 0) :=
  F.and (imp A B) (imp B A)

theorem same_true (M : Model D) (A B : F 0) :
    TrueIn M (sameSentence A B) ↔ (TrueIn M A ↔ TrueIn M B) := by
  simp only [TrueIn,sameSentence,Sat,sat_imp]
  exact ⟨fun ⟨h,k⟩ => ⟨h,k⟩,fun e => ⟨e.mp,e.mpr⟩⟩

theorem equiv (P : Horn.Program) (x : Word) :
    Provable KP (sameSentence (deny P x) (neg (Form.success P x))) := by
  have p : Pure (deny P x) := pure_forbid _
  have q : Pure (neg (Form.success P x)) := (Form.pure_success ..).dual
  apply completeKP (.both (.imp p q) (.imp q p))
  exact fun M e k => (same_true ..).mpr (read_deny P x k e)

theorem in_KP (k : KPRules M) :
    TrueIn M (consistency P) ↔ TrueIn M (neg (Form.success P refute)) := by
  letI := k.nonempty
  exact (same_true ..).mp (sound ((kp_rules M).mpr k) (equiv P refute))

end SetLogic.Cert
