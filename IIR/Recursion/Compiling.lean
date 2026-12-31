module

public import IIR.Recursion.Calculations

@[expose] public section

set_option autoImplicit false

/-! Read each rule term in an arbitrary number domain w using only zero, variables,
successor and pairing given by G. No higher-order quantification occurs. -/
namespace SetLogic.Action
open PR Test PR.Arith
variable {D : Type} {M : Model D} {m n : Nat} {w G : D}
    {f : Frame M w} {a : Ops (Digits M w)}

structure Given (f : Frame M w) (a : Ops (Digits M w)) (G : D) : Prop where
  zero : a.zero = f.zero
  succ : a.succ = f.succ
  represents : ∀ i r v, f.At G (PR.args i r) v ↔ a.join i r = v

namespace Object

def term : {n : Nat} → Fin n → Fin n → Ren m n → Tm m → Fin n → F n
  | _, _, _, _, .zero, z => Empty z
  | _, _, _, v, .var i, z => eqv (v i) z
  | _, W, g, v, .succ t, z =>
    bex W (.and (term W.succ g.succ (fun i => (v i).succ) t 0) (Next 0 z.succ))
  | _, W, g, v, .join t r, z =>
    bex W (bex W.succ (.and (term (up₂ W) (up₂ g) (fun i => up₂ (v i)) t v₁)
      (.and (term (up₂ W) (up₂ g) (fun i => up₂ (v i)) r 0)
        (At (up₂ g) (PR.args v₁ 0) (up₂ z)))))

theorem mTerm {W g z : Fin n} {v : Ren m n} {t : Tm m} : Matrix (term W g v t z) := by
  induction t generalizing n with
  | zero => exact mEmpty
  | var _ => exact mEq
  | succ t ih => exact .some (.both ih mNext)
  | join t r h j => exact .some (.some (.both h (.both j mAt)))

theorem pair_at (d : Given f a G) {ρ : Fin n → D} {g z : Fin n} {y : Digits M w}
    (hg : ρ g = G) (hy : ρ z = y.val) (x r : Digits M w) :
    Sat M (cons r.val (cons x.val ρ)) (At (up₂ g) (PR.args v₁ 0) (up₂ z)) ↔ a.join x r = y := by
  rw [satAt f]
  have eq : (fun j => cons r.val (cons x.val ρ) (PR.args v₁ 0 j)) = values (PR.args x r) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  rw [eq]
  simp only [up₂, cons_succ, hg, hy]
  exact d.represents x r y

theorem satTerm (d : Given f a G) {ρ : Fin n → D} {W g z : Fin n}
    {v : Ren m n} {x : Fin m → Digits M w} {y : Digits M w}
    (hw : ρ W = w) (hg : ρ g = G) (hx : ∀ i, ρ (v i) = (x i).val) (hy : ρ z = y.val)
    (t : Tm m) : Sat M ρ (term W g v t z) ↔ t.eval a x = y := by
  induction t generalizing n y with
  | zero =>
    rw [term, satEmpty, hy, Tm.eval, d.zero]
    exact ⟨fun h => (f.eq_zero h).symm, fun h => h ▸ f.nat.first.choose_spec.2⟩
  | var i =>
    rw [term, satEq f.ext, hx, hy, Tm.eval]
    exact Subtype.ext_iff.symm
  | succ t ih =>
    rw [term, sat_bex, hw, someDigits f, Tm.eval]
    have step (s : Digits M w) :=
      ih (ρ := cons s.val ρ) (W := W.succ) (g := g.succ) (v := fun i => (v i).succ)
        (z := 0) (y := s) hw hg hx rfl
    simp only [Sat, step, satNext f.ext, cons_zero, cons_succ, hy]
    rw [d.succ]
    constructor
    · rintro ⟨s, rfl, h⟩
      exact (f.eq_succ h).symm
    · intro h
      exact ⟨_, rfl, h ▸ f.follows _⟩
  | join t r p q =>
    rw [term, sat_bex, hw, someDigits f, Tm.eval]
    have left (i j : Digits M w) :=
      p (ρ := cons j.val (cons i.val ρ)) (W := up₂ W) (g := up₂ g) (v := fun a => up₂ (v a))
        (z := v₁) (y := i) hw hg hx rfl
    have right (i j : Digits M w) :=
      q (ρ := cons j.val (cons i.val ρ)) (W := up₂ W) (g := up₂ g) (v := fun a => up₂ (v a))
        (z := 0) (y := j) hw hg hx rfl
    simp only [sat_bex, cons_succ, hw, someDigits f, Sat, left, right, pair_at d hg hy]
    simp

end Object
end SetLogic.Action

/-! Check all instances of the finite rules uniformly on finite powers of w. Reuse the
bounded formulas for pairing and induction. -/
namespace SetLogic.Action.Object
open PR Test PR.Arith
variable {D : Type} {M : Model D} {m n : Nat} {w G B : D}
    {f : Frame M w} {a : Ops (Digits M w)}

def equal (W g : Fin n) (v : Ren m n) (t r : Tm m) : F n :=
  bex W (.and (term W.succ g.succ (fun i => (v i).succ) t 0)
    (term W.succ g.succ (fun i => (v i).succ) r 0))

def fact (W g b : Fin n) (v : Ren m n) (t : Tm m) : F n :=
  bex W (.and (term W.succ g.succ (fun i => (v i).succ) t 0) (.mem 0 b.succ))

def facts (W g b : Fin n) (v : Ren m n) : List (Tm m) → F n
  | [] => eqv W W
  | t :: ts => .and (fact W g b v t) (facts W g b v ts)

def clause (W g b : Fin n) (c : Rule) : F n :=
  let r := skip (n := n) c.arity
  let v := front c.arity n
  block c.arity W (imp (facts (r W) (r g) (r b) v c.args) (fact (r W) (r g) (r b) v c.out))

def program (W g b : Fin n) : Test.Program → F n
  | [] => eqv W W
  | c :: cs => .and (clause W g b c) (program W g b cs)

theorem mEqual {W g : Fin n} {v : Ren m n} {t r : Tm m} : Matrix (equal W g v t r) :=
  .some (.both mTerm mTerm)

theorem mFact {W g b : Fin n} {v : Ren m n} {t : Tm m} : Matrix (fact W g b v t) :=
  .some (.both mTerm .pos)

theorem mFacts {W g b : Fin n} {v : Ren m n} {ts : List (Tm m)} : Matrix (facts W g b v ts) := by
  induction ts with
  | nil => exact mEq
  | cons t ts h => exact .both mFact h

theorem mClause {W g b : Fin n} {c : Rule} : Matrix (clause W g b c) :=
  mBlock (mImp mFacts mFact)

theorem mProgram {W g b : Fin n} {P : Test.Program} : Matrix (program W g b P) := by
  induction P with
  | nil => exact mEq
  | cons _ _ h => exact .both mClause h

variable (d : Given f a G) {ρ : Fin n → D} {W g b : Fin n}
    {v : Ren m n} {x : Fin m → Digits M w}
    (hw : ρ W = w) (hg : ρ g = G) (hb : ρ b = B) (hx : ∀ i, ρ (v i) = (x i).val)
include d hw hg hx

theorem satEqual (t r : Tm m) :
    Sat M ρ (equal W g v t r) ↔ t.eval a x = r.eval a x := by
  have v' (y : Digits M w) :=
    satTerm d (ρ := cons y.val ρ) (W := W.succ) (g := g.succ) (v := fun i => (v i).succ)
      (z := 0) (x := x) (y := y) hw hg hx rfl
  simp only [equal, sat_bex, hw, someDigits f, Sat, v']
  grind

include hb

theorem satFact (t : Tm m) :
    Sat M ρ (fact W g b v t) ↔ M.mem (t.eval a x).val B := by
  have v' (y : Digits M w) :=
    satTerm d (ρ := cons y.val ρ) (W := W.succ) (g := g.succ) (v := fun i => (v i).succ)
      (z := 0) (x := x) (y := y) hw hg hx rfl
  simp [fact, hw, someDigits f, Sat, v', hb]

theorem satFacts (ts : List (Tm m)) :
    Sat M ρ (facts W g b v ts) ↔ ∀ t ∈ ts, M.mem (t.eval a x).val B := by
  induction ts with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => (satEq f.ext _ _ _).mpr rfl⟩
  | cons t ts ih =>
    rw [facts, Sat, satFact d hw hg hb hx, ih]
    simp

omit hx in
theorem satClause (c : Rule) : Sat M ρ (clause W g b c) ↔
    ∀ x, (∀ t ∈ c.args, M.mem (t.eval a x).val B) → M.mem (c.out.eval a x).val B := by
  rw [clause, satBlock f hw]
  refine forall_congr' (fun x => ?_)
  rw [sat_imp]
  let σ := push (values x) ρ
  have w' : σ (skip c.arity W) = w := (push_skip ..).trans hw
  have g' : σ (skip c.arity g) = G := (push_skip ..).trans hg
  have b' : σ (skip c.arity b) = B := (push_skip ..).trans hb
  have x' : ∀ i, σ (front c.arity n i) = (x i).val := push_front _ _
  exact imp_congr (satFacts d w' g' b' x' _) (satFact d w' g' b' x' _)

omit hx in
theorem satProgram (P : Test.Program) : Sat M ρ (program W g b P) ↔
    Closed a P (fun x => M.mem x.val B) := by
  induction P with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => (satEq f.ext _ _ _).mpr rfl⟩
  | cons c cs ih =>
    rw [program, Sat, satClause d hw hg hb, ih]
    constructor
    · rintro ⟨h, s⟩ r hr
      rcases List.mem_cons.mp hr with rfl | t
      · exact h
      · exact s r t
    · exact fun h => ⟨h _ (.head _), fun r hr => h r (.tail _ hr)⟩

end SetLogic.Action.Object

/-! Require positivity, injectivity and the three pairing equations. The pairing need
not be onto the number domain. -/
namespace SetLogic.Action.Object
open PR Test PR.Arith
variable {D : Type} {M : Model D} {m n : Nat} {w G : D}
    {f : Frame M w} {a : Ops (Digits M w)}

def agrees (W g : Fin n) (t r : Tm m) : F n :=
  block m W (equal (skip m W) (skip m g) (front m n) t r)

def positive (W g : Fin n) : F n :=
  block 2 W (neg (equal (skip 2 W) (skip 2 g) (front 2 n) (.join (.var 0) (.var 1)) .zero))

def inject (W g : Fin n) : F n :=
  let e := equal (skip 4 W) (skip 4 g) (front 4 n)
  block 4 W (imp (e (.join (.var 0) (.var 1)) (.join (.var 2) (.var 3)))
    (.and (e (.var 0) (.var 2)) (e (.var 1) (.var 3))))

def laws (W g : Fin n) : F n :=
  .and (positive W g) (.and (inject W g)
    (.and (agrees (m := 0) W g (.join .zero .zero) (.succ .zero))
      (.and (agrees (m := 1) W g (.join (.succ (.var 0)) .zero)
                 (.succ (.join .zero (.var 0))))
        (agrees (m := 2) W g (.join (.var 0) (.succ (.var 1)))
                 (.succ (.join (.succ (.var 0)) (.var 1)))))))

theorem mAgree {W g : Fin n} {t r : Tm m} : Matrix (agrees W g t r) := mBlock mEqual
theorem mLaws {W g : Fin n} : Matrix (laws W g) :=
  .both (mBlock mEqual.dual) (.both (mBlock (mImp mEqual (.both mEqual mEqual)))
    (.both mAgree (.both mAgree mAgree)))

variable (d : Given f a G) {ρ : Fin n → D} {W g : Fin n} (hw : ρ W = w) (hg : ρ g = G)
include d hw hg

theorem packed_eq (v : Fin m → Digits M w) (t r : Tm m) :
    Sat M (push (values v) ρ) (equal (skip m W) (skip m g) (front m n) t r) ↔
      t.eval a v = r.eval a v :=
  satEqual d ((push_skip ..).trans hw) ((push_skip ..).trans hg) (push_front _ _) _ _

theorem satAgrees (t r : Tm m) : Sat M ρ (agrees W g t r) ↔ ∀ v, t.eval a v = r.eval a v := by
  rw [agrees, satBlock f hw]
  exact forall_congr' (fun v => packed_eq d hw hg v t r)

theorem satPositive : Sat M ρ (positive W g) ↔ ∀ x y, a.join x y ≠ a.zero := by
  rw [positive, satBlock f hw]
  simp only [sat_neg, packed_eq d hw hg, Tm.eval]
  exact ⟨fun h x y => h (PR.args x y), fun h v => h (v 0) (v 1)⟩

theorem satInject : Sat M ρ (inject W g) ↔
    ∀ x y r t, a.join x y = a.join r t → x = r ∧ y = t := by
  rw [inject, satBlock f hw]
  simp only [sat_imp, Sat, packed_eq d hw hg, Tm.eval]
  exact ⟨fun h x y r t => h (cons x (cons y (PR.args r t))), fun h v => h (v 0) (v 1) (v 2) (v 3)⟩

theorem satLaws : Sat M ρ (laws W g) ↔ Law a := by
  simp only [laws, Sat, satPositive d hw hg, satInject d hw hg, satAgrees d hw hg, Tm.eval]
  constructor
  · rintro ⟨p, i, s, l, r⟩
    exact ⟨p, fun {_ _ _ _} => i _ _ _ _, s Fin.elim0, fun x => l (fun _ => x),
      fun x y => r (PR.args x y)⟩
  · exact fun h => ⟨h.positive, fun _ _ _ _ => h.inject, fun _ => h.start,
      fun x => h.left (x 0), fun x => h.right (x 0) (x 1)⟩

end SetLogic.Action.Object

/-! Use the zero-output rows of table B at the same fixed program number k to define
the predecessor relation. -/
namespace SetLogic.Action
open PR Test PR.Arith
variable {D : Type} {M : Model D} {n : Nat} {w G B : D}
    {f : Frame M w} {a : Ops (Digits M w)}

def Edge (a : Ops (Digits M w)) (B : D) (k y x : Digits M w) :=
  M.mem (cell a k (pack a (PR.args y x)) a.zero).val B

def Serves (a : Ops (Digits M w)) (k : Digits M w) :=
  ∃ B, Closed a action (fun x => M.mem x.val B) ∧ SetInduction M w (Edge a B k)

namespace Object

def edge (W g b k y x : Fin n) : F n :=
  fact W g b (cons k (PR.args y x))
    (Rules.out (.var 0) (.join (.var 1) (.join (.var 2) .zero)) .zero)

def progress (W g b k X : Fin n) : F n :=
  ball W (imp (ball W.succ (imp (edge (up₂ W) (up₂ g) (up₂ b) (up₂ k) 0 v₁)
                                     (.mem 0 (up₂ X)))) (.mem 0 X.succ))

def induction (W g b k : Fin n) : F n :=
  .all (imp (subeq 0 W.succ) (imp (progress W.succ g.succ b.succ k.succ 0)
    (ball W.succ (.mem 0 v₁))))

def answer (W g k : Fin n) : F n :=
  .ex (.and (program W.succ g.succ 0 action) (induction W.succ g.succ 0 k.succ))

theorem mProgress {W g b k X : Fin n} : Matrix (progress W g b k X) :=
  .every (mImp (.every (mImp mFact .pos)) .pos)

theorem pureAnswer {W g k : Fin n} : Pure (answer W g k) :=
  .some (.both mProgram.pure
    (.each (mImp (matrix_subeq _ _) (mImp mProgress (.every .pos))).pure))

variable (d : Given f a G) {ρ : Fin n → D} {W g b k : Fin n} {c : Digits M w}
    (hw : ρ W = w) (hg : ρ g = G) (hb : ρ b = B) (hc : ρ k = c.val)
include d hw hg hb hc

theorem satEdge {y x : Fin n} {r t : Digits M w}
    (hr : ρ y = r.val) (ht : ρ x = t.val) :
    Sat M ρ (edge W g b k y x) ↔ Edge a B c r t := by
  have h : ∀ i, ρ (cons k (PR.args y x) i) = (cons c (PR.args r t) i).val := by
    intro i
    cases i using Fin.cases with
    | zero => exact hc
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hr
      | succ l =>
        cases l using Fin.cases with
        | zero => exact ht
        | succ s => exact Fin.elim0 s
  exact satFact d hw hg hb h _

theorem satProgress (X : Fin n) :
    Sat M ρ (progress W g b k X) ↔
      ∀ x : Digits M w, (∀ y : Digits M w, Edge a B c y x → M.mem y.val (ρ X)) → M.mem x.val (ρ X) := by
  simp only [progress, sat_ball, sat_imp, Sat, cons_zero, cons_succ, hw, allDigits f]
  refine forall_congr' (fun x => imp_congr (forall_congr' (fun y => imp_congr ?_ Iff.rfl)) Iff.rfl)
  exact satEdge d (ρ := cons y.val (cons x.val ρ))
    (W := up₂ W) (g := up₂ g) (b := up₂ b) (k := up₂ k) (y := 0) (x := v₁) hw hg hb hc rfl rfl

theorem satInduction : Sat M ρ (induction W g b k) ↔ SetInduction M w (Edge a B c) := by
  rw [induction, Sat, SetInduction]
  refine forall_congr' (fun X => ?_)
  have p := satProgress d (ρ := cons X ρ) (W := W.succ) (g := g.succ) (b := b.succ)
    (k := k.succ) hw hg hb hc 0
  simp only [sat_imp, sat_subeq, p, sat_ball, Sat, cons_zero, cons_succ, hw, allDigits f, Seven.Graph.sub]

omit hb in
theorem satAnswer : Sat M ρ (answer W g k) ↔ Serves a c := by
  rw [answer, Sat, Serves]
  refine exists_congr (fun B => ?_)
  rw [Sat]
  exact and_congr
    (satProgram d (ρ := cons B ρ) (W := W.succ) (g := g.succ) (b := 0) hw hg rfl action)
    (satInduction d (ρ := cons B ρ) (W := W.succ) (g := g.succ) (b := 0) (k := k.succ) hw hg rfl hc)

end Object
end SetLogic.Action

/-! L quantifies only over sets. Its function parameter for pairing is used in the
metalanguage to read the graph G. -/
namespace SetLogic.Action
open PR Test PR.Arith
variable {D : Type} {M : Model D} {w G : D} {ρ : Fin 1 → D}
    {f : Frame M w} {a : Ops (Digits M w)}

theorem args_eta {N : Type} (v : Fin 2 → N) : PR.args (v 0) (v 1) = v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ l => exact Fin.elim0 l

theorem Given.total (d : Given f a G) : f.TotalSingle 2 G := by
  intro v
  rw [← args_eta v]
  exact ⟨⟨_, (d.represents _ _ _).mpr rfl⟩, fun y z hy hz =>
    ((d.represents _ _ _).mp hy).symm.trans ((d.represents _ _ _).mp hz)⟩

theorem given_of_total (h : f.TotalSingle 2 G) : ∃ a, Given f a G := by
  let j := fun x y => (h (PR.args x y)).1.choose
  have hit (x y : Digits M w) : f.At G (PR.args x y) (j x y) := (h _).1.choose_spec
  refine ⟨⟨f.zero, f.succ, j, fun _ _ => False, fun _ _ => False⟩, rfl, rfl, ?_⟩
  intro x y z
  exact ⟨(h _).2 _ _ (hit x y), fun e => e ▸ hit x y⟩

def L : F 1 :=
  .all (imp (NatSet 0) (imp (.mem v₁ 0)
    (.all (imp (PR.Arith.Function 2 v₁ 0)
      (imp (Object.laws v₁ 0) (Object.answer v₁ 0 v₂))))))

theorem pure_L : Pure L :=
  .each (.imp mNatSet.pure (.imp .pos (.each (.imp mFunction.pure
    (.imp Object.mLaws.pure Object.pureAnswer)))))

theorem use_L (h : Sat M ρ L) (f : Frame M w) (a : Ops (Digits M w))
    (z : a.zero = f.zero) (s : a.succ = f.succ) (j : Law a)
    (G : D) (g : ∀ i r v, f.At G (PR.args i r) v ↔ a.join i r = v) (m : M.mem (ρ 0) w) :
    ∃ B, Closed a action (fun d => M.mem d.val B) ∧
      SetInduction M w (fun y x => M.mem (cell a ⟨ρ 0,m⟩ (pack a (PR.args y x)) a.zero).val B) := by
  let d : Given f a G := ⟨z, s, g⟩
  let σ := cons G (cons w ρ)
  rw [L, Sat] at h
  have r := h w
  simp only [sat_imp, Sat, satNatSet f.ext, cons_zero, v₁, cons_succ] at r
  have t := r f.nat m G ((satFunction (ρ := σ) (u := v₁) f rfl 0).mpr d.total)
    ((Object.satLaws d (ρ := σ) (W := v₁) (g := 0) rfl rfl).mpr j)
  exact (Object.satAnswer d (ρ := σ) (W := v₁) (g := 0) (k := v₂)
    (c := ⟨ρ 0,m⟩) rfl rfl rfl).mp t

theorem make_L (k : KPRules M) (e : Extensional M)
    (b : ∀ w, ∀ f : Frame M w, ∀ a G, Given f a G → Law a →
      ∀ m : M.mem (ρ 0) w, Serves a ⟨ρ 0,m⟩) : Sat M ρ L := by
  simp only [L, Sat, sat_imp, satNatSet e, cons_zero, v₁, cons_succ]
  intro w t m G hg l
  let f : Frame M w := ⟨k, e, t⟩
  let σ := cons G (cons w ρ)
  obtain ⟨a, d⟩ := given_of_total ((satFunction (ρ := σ) (u := v₁) f rfl 0).mp hg)
  have j := (Object.satLaws d (ρ := σ) (W := v₁) (g := 0) rfl rfl).mp l
  exact (Object.satAnswer d (ρ := σ) (W := v₁) (g := 0) (k := v₂)
    (c := ⟨ρ 0,m⟩) rfl rfl rfl).mpr (b _ f a G d j m)

end SetLogic.Action

/-! To invert an external tag locally, decompose just the numbers produced by that
rule. At nonstandard inputs, the predecessor and the old value of a recursive step
remain internal numbers. -/
namespace SetLogic.Action
open PR Test

variable {N D : Type} {M : Model D} {w G : D} {f : Frame M w}
    {a : Ops (Digits M w)} {m n : Nat}

theorem digit_numeral (h : Given f a G) (i : Nat) : digit a i = f.numeral i := by
  induction i with
  | zero => exact h.zero
  | succ i ih => rw [digit, ih, h.succ, Frame.numeral]

theorem digit_inj (h : Given f a G) (e : digit a m = digit a n) : m = n := by
  rw [digit_numeral h, digit_numeral h] at e
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ j => exact (f.succ_ne_zero _ e.symm).elim
  | succ i ih =>
    cases n with
    | zero => exact (f.succ_ne_zero _ e).elim
    | succ j => exact congrArg Nat.succ (ih (f.succ_inj e))

theorem cell_inj {b : Ops N} (h : Law b) {p x y p' x' y' : N}
    (e : cell b p x y = cell b p' x' y') : p = p' ∧ x = x' ∧ y = y' :=
  ⟨(h.inject e).1, h.inject (h.inject e).2⟩

def Part (b : Ops N) (Q : N → Prop) (i : Nat) (p q x y : N) : Prop :=
  match i with
  | 0 => y = b.zero
  | 1 => y = x
  | 2 => y = b.succ x
  | 3 => ∃ z, x = b.join y z
  | 4 => ∃ z, x = b.join z y
  | 5 => ∃ u v, y = b.join u v ∧ Q (cell b p x u) ∧ Q (cell b q x v)
  | 6 => ∃ z, Q (cell b q x z) ∧ Q (cell b p z y)
  | 7 => (∃ z, x = b.join b.zero z ∧ Q (cell b p z y)) ∨
          (∃ i z u, x = b.join (b.succ i) z ∧
             Q (cell b (tag b 7 p q) (b.join i z) u) ∧ Q (cell b q (b.join i (b.join u z)) y))
  | _ => False

theorem Fire.part {b : Ops N} {Q : N → Prop} {v : N} (h : Fire b Q v) :
    ∃ i p q x y, v = cell b (tag b i p q) x y ∧ Part b Q i p q x y := by
  cases h with
  | nil x => exact ⟨0, _, _, _, _, rfl, rfl⟩
  | ident x => exact ⟨1, _, _, _, _, rfl, rfl⟩
  | next x => exact ⟨2, _, _, _, _, rfl, rfl⟩
  | left x y => exact ⟨3, _, _, _, _, rfl, y, rfl⟩
  | right x y => exact ⟨4, _, _, _, _, rfl, x, rfl⟩
  | pair u v => exact ⟨5, _, _, _, _, rfl, _, _, rfl, u, v⟩
  | apply u v => exact ⟨6, _, _, _, _, rfl, _, u, v⟩
  | base u => exact ⟨7, _, _, _, _, rfl, .inl ⟨_, rfl, u⟩⟩
  | step u v => exact ⟨7, _, _, _, _, rfl, .inr ⟨_, _, _, rfl, u, v⟩⟩

theorem view (h : Given f a G) (j : Law a) {Q : Digits M w → Prop} {p q x y : Digits M w}
    (r : Fire a Q (cell a (tag a n p q) x y)) : Part a Q n p q x y := by
  obtain ⟨i, u, v, z, t, e, k⟩ := r.part
  obtain ⟨tags, rfl, rfl⟩ := cell_inj j e
  obtain ⟨d, rfl, rfl⟩ := cell_inj j tags
  obtain rfl := digit_inj h d
  exact k

end SetLogic.Action
