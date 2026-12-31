module

public import IIR.Arithmetization.Inside

@[expose] public section

set_option autoImplicit false

/-! For each binary formula with one of the six tags and both child rows available,
construct the output code and verify its interpretation. Negative atoms need both
lookups to succeed. Defaults on malformed environments are handled separately. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i j x y r : D} {n : Nat}

def Installed (m : D → D → Prop) (b : Bool) (g : D) : Prop := ∃ i, link m b g i

def RunWith (m : D → D → Prop) (h g r x : D) : Prop :=
  ∃ u, Graph.ordered m u x r ∧ Run m h g u

def RunStep (m : D → D → Prop) (h x y r : D) : Nat → Prop
  | 0 => ∃ u v, RawRead m h x r u ∧ RawRead m h y r v ∧ m u v
  | 1 => ∃ u v, RawRead m h x r u ∧ RawRead m h y r v ∧ ¬m u v
  | 2 => Run m h x r ∧ Run m h y r
  | 3 => Run m h x r ∨ Run m h y r
  | 4 => ∃ b, RawRead m h x r b ∧ ∀ z, m z b → RunWith m h y r z
  | 5 => ∃ b, RawRead m h x r b ∧ ∃ z, m z b ∧ RunWith m h y r z
  | _ + 6 => False

variable (k : KPRules M) (em : Extensional M) (s : Interior M h table)
include k em s

theorem effect_run (a b r : {t // M.mem t h})
    (l : link M.mem (fstCode n) x a.val) (g : link M.mem (sndCode n) y b.val) :
    effect (onDomain M h).mem a b r n ↔ RunStep M.mem h x y r.val n := by
  match n with
  | 0 | 1 =>
    constructor
    · rintro ⟨u,v,q,p,t⟩
      exact ⟨u.val,v.val,(read_iff k em s a r u l).mpr q,(read_iff k em s b r v g).mpr p,t⟩
    · rintro ⟨u,v,q,p,t⟩
      exact ⟨⟨u,q.2.2.1⟩,⟨v,p.2.2.1⟩,(read_iff k em s a r _ l).mp q,
        (read_iff k em s b r _ g).mp p,t⟩
  | 2 => exact and_congr (run_iff k em s a r l).symm (run_iff k em s b r g).symm
  | 3 => exact or_congr (run_iff k em s a r l).symm (run_iff k em s b r g).symm
  | 4 =>
    constructor
    · rintro ⟨u,q,p⟩
      exact ⟨u.val,(read_iff k em s a r u l).mpr q,fun z hz =>
        let w := (⟨z,s.trans u.property hz⟩ : {t // M.mem t h})
        (run_pair k em s b r w g).mpr (p w hz)⟩
    · rintro ⟨u,q,p⟩
      exact ⟨⟨u,q.2.2.1⟩,(read_iff k em s a r _ l).mp q,
        fun z hz => (run_pair k em s b r z g).mp (p z.val hz)⟩
  | 5 =>
    constructor
    · rintro ⟨u,q,z,hz,t⟩
      exact ⟨u.val,(read_iff k em s a r u l).mpr q,z.val,hz,(run_pair k em s b r z g).mpr t⟩
    · rintro ⟨u,q,z,hz,t⟩
      exact ⟨⟨u,q.2.2.1⟩,(read_iff k em s a r _ l).mp q,
        ⟨z,s.trans q.2.2.1 hz⟩,hz,(run_pair k em s b r _ g).mp t⟩
  | _ + 6 => exact Iff.rfl

omit em s in
theorem glyph_exists (n : Nat) : ∃ z, glyph M.mem n z := by
  induction n with
  | zero =>
    obtain ⟨d,_,_⟩ := k.inf
    obtain ⟨z,u⟩ := k.sep (.nmem 0 1) .negated (cons d Fin.elim0) d
    exact ⟨z, fun t ht => ((u t).mp ht).2 ((u t).mp ht).1⟩
  | succ n ih =>
    obtain ⟨t,p⟩ := ih
    obtain ⟨z,u⟩ := (kp_valid k).singleton t
    exact ⟨z,t,u,p⟩

omit em s in
theorem shape_exists (n : Nat) (i j : D) : ∃ t, shape M.mem n t i j := by
  obtain ⟨z,v⟩ := glyph_exists k n
  obtain ⟨p,u⟩ := (kp_valid k).make_ordered i j
  obtain ⟨t,w⟩ := (kp_valid k).make_ordered z p
  exact ⟨t,z,p,v,w,u⟩

omit s in
theorem install (n₀ : n < 6) (p : binary M.mem n g x y)
    (l : Installed M.mem (fstCode n) x) (u : Installed M.mem (sndCode n) y) :
    ∃ i, Code M.mem g i := by
  obtain ⟨a,la⟩ := l
  obtain ⟨b,ub⟩ := u
  obtain ⟨i,j⟩ := shape_exists k n a b
  exact ⟨i,code_step (kp_valid k) em n₀ p j la ub⟩

theorem run_step (hr : M.mem r h) (p : binary M.mem n g x y)
    (c : Code M.mem g i) : Run M.mem h g r ↔ RunStep M.mem h x y r n := by
  obtain ⟨a,b,w,l,u⟩ := c.parts em p
  let I := (⟨i,code_in_domain k em s c⟩ : {t // M.mem t h})
  let d := (⟨r,hr⟩ : {t // M.mem t h})
  obtain ⟨_,_,_,o,q⟩ := show shape M.mem n i a b from id w
  have v := right_part s.trans I.property o
  let A := (⟨a,left_part s.trans v q⟩ : {t // M.mem t h})
  let B := (⟨b,right_part s.trans v q⟩ : {t // M.mem t h})
  exact (run_iff k em s I d c).trans
    (((domain_rules k s).eval ((shape_abs em s.trans I A B).mpr w)).trans
      (effect_run k em s A B d l u))

end SetLogic.Seven.Recode

section
/-! Fix the prescribed positive and negative binary codes and check their values on
every environment of sufficient length. -/
namespace SetLogic.Truth
open Seven.Recode
variable {D : Type}

def Slot (m : D → D → Prop) (h n i : D) : Prop :=
  Installed m false i ∧ ∀ d, m d h → Enough m h n d → ∃ x, RawRead m h i d x

def Matched (m : D → D → Prop) (h n a p q : D) : Prop :=
  Installed m true p ∧ Installed m true q ∧ ∀ d, m d h → Enough m h n d →
    (Run m h p d ↔ Eval m h a d) ∧ (Run m h q d ↔ ¬ Eval m h a d)

end SetLogic.Truth

namespace SetLogic.World
open Seven.Graph Truth Seven.Recode
variable {D : Type} {M : Model D} {h : D} (w : World M h)
noncomputable section
include w

theorem binary_tag (n : Nat) (i j : D) :
    binary M.mem n (w.tag n i j) i j :=
  ⟨_,_,w.numeral_iff.mpr rfl,w.paired _ _,w.paired _ _⟩

theorem inst_tag {n : Nat} {i j : D} (lt : n < 6) (l : Installed M.mem (fstCode n) i)
    (r : Installed M.mem (sndCode n) j) : Installed M.mem true (w.tag n i j) :=
  install w.base w.ext lt (w.binary_tag n i j) l r

theorem run_tag {n : Nat} {i j r : D} (p : Installed M.mem true (w.tag n i j))
    (hr : M.mem r h) :
    Run M.mem h (w.tag n i j) r ↔ RunStep M.mem h i j r n := by
  obtain ⟨t,c⟩ := p
  exact run_step w.base w.ext w.part hr (w.binary_tag n i j) (i := t) c

theorem run_with {y d z : D} : RunWith M.mem h y d z ↔ Run M.mem h y (w.pair z d) := by
  constructor
  · rintro ⟨x,p,q⟩
    exact w.pair_iff.mp p ▸ q
  · exact fun p => ⟨_,w.paired _ _,p⟩

theorem slot_zero (n : D) : Slot M.mem h (w.next n) w.zero := by
  refine ⟨⟨w.zero,index_zero w.base w.ext w.empty_zero w.empty_zero⟩,fun d _ en => ?_⟩
  obtain ⟨x,r,hx,hr,rfl,_⟩ := w.enough_pop en
  exact ⟨x,(w.raw_head hx hr).mpr rfl⟩

theorem slot_next {n i : D} (u : Slot M.mem h n i) :
    Slot M.mem h (w.next n) (w.next i) := by
  obtain ⟨j,hj⟩ := u.1
  obtain ⟨t,ht⟩ := w.whole.singleton j
  refine ⟨⟨t,index_succ w.base w.ext (g := i) (i := j)
    ⟨_,w.empty_zero,w.paired _ _⟩ ht hj⟩,fun d _ en => ?_⟩
  obtain ⟨x,r,hx,hr,rfl,er⟩ := w.enough_pop en
  obtain ⟨y,hy⟩ := u.2 r hr er
  exact ⟨y,(w.raw_tail i hx hr).mpr hy⟩

theorem slot_iff {n i d x : D} (u : Slot M.mem h n i) (hd : M.mem d h)
    (en : Enough M.mem h n d) : RawRead M.mem h i d x ↔ w.get i d = x := by
  refine ⟨w.get_of_raw,fun eq => ?_⟩
  obtain ⟨y,v⟩ := u.2 d hd en
  exact (w.get_of_raw v).symm.trans eq ▸ v

end
end SetLogic.World

end

/-! Match the specified outputs of the first four Horn rules for bounded formulas. A
negative atom also requires two successful address lookups. -/

namespace SetLogic.World
open Seven.Graph Truth Seven.Recode
variable {D : Type} {M : Model D} {h : D} (w : World M h)
noncomputable section
include w

theorem matched_mem {n i j : D} (u : Slot M.mem h n i) (v : Slot M.mem h n j) :
    Matched M.mem h n (w.tag 0 i j) (w.tag 0 i j) (w.tag 1 i j) := by
  have pos := w.inst_tag (n := 0) (by decide) u.1 v.1
  have neg := w.inst_tag (n := 1) (by decide) u.1 v.1
  refine ⟨pos,neg,fun d hd en => ?_⟩
  rw [w.run_tag pos hd,w.run_tag neg hd,w.mem_iff hd]
  simp only [RunStep,w.slot_iff u hd en,w.slot_iff v hd en,exists_eq_left',exists_and_left]
  exact ⟨.intro,.intro⟩

theorem matched_nmem {n i j : D} (u : Slot M.mem h n i) (v : Slot M.mem h n j) :
    Matched M.mem h n (w.tag 1 i j) (w.tag 1 i j) (w.tag 0 i j) := by
  obtain ⟨pos,neg,r⟩ := w.matched_mem u v
  refine ⟨neg,pos,fun d hd en => ?_⟩
  obtain ⟨l,t⟩ := r d hd en
  rw [w.mem_iff hd] at l t
  rw [w.nmem_iff hd]
  exact ⟨t,l.trans ⟨fun e h => h e,Classical.byContradiction⟩⟩

theorem matched_and {n a b p q u v : D} (L : Matched M.mem h n a p q)
    (R : Matched M.mem h n b u v) :
    Matched M.mem h n (w.tag 2 a b) (w.tag 2 p u) (w.tag 3 q v) := by
  have pos := w.inst_tag (n := 2) (by decide) L.1 R.1
  have neg := w.inst_tag (n := 3) (by decide) L.2.1 R.2.1
  refine ⟨pos,neg,fun d hd en => ?_⟩
  obtain ⟨lp,ln⟩ := L.2.2 d hd en
  obtain ⟨rp,rn⟩ := R.2.2 d hd en
  rw [w.run_tag pos hd,w.run_tag neg hd,w.eval_and hd]
  simp only [RunStep,lp,ln,rp,rn]
  grind

theorem matched_or {n a b p q u v : D} (L : Matched M.mem h n a p q)
    (R : Matched M.mem h n b u v) :
    Matched M.mem h n (w.tag 3 a b) (w.tag 3 p u) (w.tag 2 q v) := by
  have pos := w.inst_tag (n := 3) (by decide) L.1 R.1
  have neg := w.inst_tag (n := 2) (by decide) L.2.1 R.2.1
  refine ⟨pos,neg,fun d hd en => ?_⟩
  obtain ⟨lp,ln⟩ := L.2.2 d hd en
  obtain ⟨rp,rn⟩ := R.2.2 d hd en
  rw [w.run_tag pos hd,w.run_tag neg hd,w.eval_or hd]
  simp only [RunStep,lp,ln,rp,rn]
  grind

end
end SetLogic.World

/-! Expand a bounded universal in the original domain using a disjunction with a
negative atom. Its positive and negative output codes have tags 4 and 5 respectively.
Bounded existence interchanges the tags. -/

namespace SetLogic.World
open Seven.Graph Truth Seven.Recode
variable {D : Type} {M : Model D} {h : D} (w : World M h)
noncomputable section
include w

theorem matched_ball {n i a p q : D} (u : Slot M.mem h n i)
    (L : Matched M.mem h (w.next n) a p q) :
    Matched M.mem h n (w.tag 6 (w.tag 3 (w.tag 1 w.zero (w.next i)) a) w.zero)
      (w.tag 4 i p) (w.tag 5 i q) := by
  have pos := w.inst_tag (n := 4) (by decide) u.1 L.1
  have neg := w.inst_tag (n := 5) (by decide) u.1 L.2.1
  refine ⟨pos,neg,fun d hd en => ?_⟩
  have both (z : D) (hz : M.mem z (w.get i d)) :=
    let h' := w.part.trans (w.get_mem i d) hz
    L.2.2 _ (w.pair_mem h' hd) (w.enough_push en h' hd)
  rw [w.run_tag pos hd,w.run_tag neg hd,w.eval_ball hd]
  simp only [RunStep,w.slot_iff u hd en,exists_eq_left',w.run_with]
  grind

theorem matched_bex {n i a p q : D} (u : Slot M.mem h n i)
    (L : Matched M.mem h (w.next n) a p q) :
    Matched M.mem h n (w.tag 7 (w.tag 2 (w.tag 0 w.zero (w.next i)) a) w.zero)
      (w.tag 5 i p) (w.tag 4 i q) := by
  have pos := w.inst_tag (n := 5) (by decide) u.1 L.1
  have neg := w.inst_tag (n := 4) (by decide) u.1 L.2.1
  refine ⟨pos,neg,fun d hd en => ?_⟩
  have both (z : D) (hz : M.mem z (w.get i d)) :=
    let h' := w.part.trans (w.get_mem i d) hz
    L.2.2 _ (w.pair_mem h' hd) (w.enough_push en h' hd)
  rw [w.run_tag pos hd,w.run_tag neg hd,w.eval_bex hd]
  simp only [RunStep,w.slot_iff u hd en,exists_eq_left',w.run_with]
  grind

end
end SetLogic.World

/-! Construct a pure formula for Horn rows whose descent is witnessed by membership in
the model. It constrains only the outputs for indices and for the positive and
negative codes of bounded formulas. -/
namespace SetLogic.Seven.Trace81
open Graph Truth Formula Recode
variable {D : Type} {M : Model D} {h : D} {n : Nat}

def assigns (m : D → D → Prop) (h x : D) : Prop :=
  (∀ n i, binary m 1 x n i → Slot m h n i) ∧
  (∀ n u a t p q, binary m 4 x n u → Graph.ordered m u a t →
    Graph.ordered m t p q → Matched m h n a p q)

def stack : Defines .unbounded (n := 3)
    (fun _ M ρ => Enough M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Enough StackLine Rows row Recode.succ
  repeat' first | apply op | apply nil | formula_step

def onStack {x y z : Val n} (a : Formula.Index x) (b : Formula.Index y) (c : Formula.Index z) :
    Defines .unbounded (n := n) (fun D M ρ => Enough M.mem (x D M ρ) (y D M ρ) (z D M ρ)) :=
  at3 (P := fun _ M => Enough M.mem) stack a b c

def onIndex {x y : Val n} (a : Formula.Index x) (b : Formula.Index y) :
    Defines .unbounded (n := n) (fun D M ρ => Recode.Index M.mem (x D M ρ) (y D M ρ)) :=
  at2 (P := fun _ M => Recode.Index M.mem) dIndex a b

def onCode {x y : Val n} (a : Formula.Index x) (b : Formula.Index y) :
    Defines .unbounded (n := n) (fun D M ρ => Code M.mem (x D M ρ) (y D M ρ)) :=
  at2 (P := fun _ M => Code M.mem) dCode a b

def bySlot : Defines .unbounded (n := 3)
    (fun _ M ρ => Slot M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Slot Installed link
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' first | apply onIndex | apply onStack | (apply Defines.weaken; apply onRawRead) |
    formula_step

def byMatch : Defines .unbounded (n := 5)
    (fun _ M ρ => Matched M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  unfold Matched Installed link
  simp only [↓reduceIte]
  repeat' first | apply onCode | apply onStack | apply onEval |
    (apply Defines.weaken; apply dRunVar) | formula_step

def onSlot {x y z : Val n} (a : Formula.Index x) (b : Formula.Index y) (c : Formula.Index z) :
    Defines .unbounded (n := n) (fun D M ρ => Slot M.mem (x D M ρ) (y D M ρ) (z D M ρ)) :=
  at3 (P := fun _ M => Slot M.mem) bySlot a b c

def onMatch {x y z p q : Val n} (a : Formula.Index x) (b : Formula.Index y) (c : Formula.Index z)
    (u : Formula.Index p) (v : Formula.Index q) : Defines .unbounded (n := n)
    (fun D M ρ => Matched M.mem (x D M ρ) (y D M ρ) (z D M ρ) (p D M ρ) (q D M ρ)) :=
  at5 (P := fun _ M => Matched M.mem) byMatch a b c u v

def traceFormula : Defines .unbounded (n := 2)
    (fun _ M ρ => assigns M.mem (ρ 1) (ρ 0)) := by
  unfold assigns binary
  repeat' first | apply onSlot | apply onMatch | apply op |
    (apply Defines.weaken; apply onNumeral) | formula_step

theorem internal (em : Extensional M) (h : D) :
    Horn.Defines M (assigns M.mem h) :=
  ⟨1,cons h Fin.elim0,traceFormula.form,traceFormula.valid.isPure,
    fun x => traceFormula.spec M em (cons x (cons h Fin.elim0))⟩

end SetLogic.Seven.Trace81

/-! Filter by the output tag of each rule to isolate the two kinds of results that
need comparison. All other rules satisfy this invariant vacuously. -/
namespace SetLogic.Seven.Trace81
open Horn
variable {k : Nat}

def readLit : Pat k → Option Nat
  | .nil => some 0
  | .join .nil t => (readLit t).map Nat.succ
  | _ => none

def bypass (c : Clause) : Bool :=
  match c.out with
  | .join u _ => match readLit u with
    | some n => n != 1 && n != 4
    | none => false
  | _ => false

end SetLogic.Seven.Trace81

namespace SetLogic.World
open Seven.Graph Seven.Recode Seven.Trace81 Truth Horn
variable {D : Type} {M : Model D} {h : D} (w : World M h)
noncomputable section
include w

variable {k : Nat}

def fill (v : Fin k → D) : Pat k → D
  | .var i => v i
  | .nil => w.zero
  | .join u t => w.pair (fill v u) (fill v t)

theorem fill_correct {A x : D} {v : Fin k → D} {t : Pat k}
    (f : fits M.mem A v x t) : x = w.fill v t := by
  induction t generalizing x with
  | var i => exact w.eq f
  | nil => exact w.zero_iff.mp f
  | join a b l r =>
    obtain ⟨y,_,z,_,p,g,q⟩ := f
    rw [w.pair_iff.mp p,l g,r q,fill]

theorem fill_lit {a : Nat} {t : Pat k} (v : Fin k → D) (p : readLit t = some a) :
    w.fill v t = w.num a := by
  induction t generalizing a with
  | nil => cases p; rfl
  | var => cases p
  | join s t l r =>
    cases s with
    | var => cases p
    | join => cases p
    | nil =>
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp p
      rw [fill,r hb]
      rfl

theorem binary_at {a b c : D} {n : Nat} :
    binary M.mem n a b c ↔ a = w.tag n b c := by
  refine ⟨?_,fun e => e.symm ▸ w.binary_tag n b c⟩
  rintro ⟨t,q,i,p,r⟩
  rw [w.pair_iff.mp p,w.numeral_iff.mp i,w.pair_iff.mp r]
  rfl

theorem assign_var {n i : D} :
    assigns M.mem h (w.tag 1 n i) ↔ Slot M.mem h n i := by
  constructor
  · exact fun r => r.1 n i (w.binary_tag 1 n i)
  intro u
  constructor
  · intro m j p
    obtain ⟨_,rfl,rfl⟩ := w.tag_inj.mp (w.binary_at.mp p)
    exact u
  · intro m r a t g f p
    cases (w.tag_inj.mp (w.binary_at.mp p)).1

theorem assign_bound {n a p q : D} :
    assigns M.mem h (w.tag 4 n (w.pair a (w.pair p q))) ↔ Matched M.mem h n a p q := by
  constructor
  · exact fun r => r.2 n _ a _ p q (w.binary_tag 4 _ _) (w.paired _ _) (w.paired _ _)
  intro u
  constructor
  · intro m j f
    cases (w.tag_inj.mp (w.binary_at.mp f)).1
  · intro m r b t g f j v e
    obtain ⟨_,rfl,rfl⟩ := w.tag_inj.mp (w.binary_at.mp j)
    obtain ⟨rfl,rfl⟩ := w.unpair.mp v
    obtain ⟨rfl,rfl⟩ := w.unpair.mp e
    exact u

def keeps (c : Clause) : Prop :=
  ∀ v, (∀ p ∈ c.args, assigns M.mem h (w.fill v p)) → assigns M.mem h (w.fill v c.out)

theorem keeps_bypass (c : Clause) (p : bypass c) : w.keeps c := by
  intro v _
  unfold bypass at p
  split at p
  · rename_i a b he
    split at p
    · rename_i n hn
      rw [he,fill,w.fill_lit v hn]
      have e : n ≠ 1 ∧ n ≠ 4 := by simpa only [Bool.and_eq_true,bne_iff_ne] using p
      exact ⟨fun _ _ q => (e.1 (w.num_inj.mp (w.pair_inj.mp (w.binary_at.mp q)).1)).elim,
        fun _ _ _ _ _ _ q => (e.2 (w.num_inj.mp (w.pair_inj.mp (w.binary_at.mp q)).1)).elim⟩
    · contradiction
  · contradiction

theorem keeps_respects {A : D} {P : Program} (k : ∀ c ∈ P,w.keeps c) :
    Respects M.mem A P (assigns M.mem h) := by
  intro c hc v _ x _ fx l
  rw [w.fill_correct fx]
  apply k c hc
  intro p hp
  obtain ⟨y,_,fy,q⟩ := l p hp
  exact w.fill_correct fy ▸ q

end
end SetLogic.World
