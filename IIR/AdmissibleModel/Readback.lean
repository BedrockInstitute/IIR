module

public import IIR.AdmissibleModel.BaseRules

@[expose] public section

set_option autoImplicit false

namespace GeneralIIR.Bottom

section
/-! Only the clauses requested by Certified are needed on the original
machine. Every other clause is ordinary or follows from the type
formation premise by the empty interpretation. -/
open IIR IIR.Table GeneralIIR.Joint SetLogic SetLogic.PR

noncomputable section

variable {D : Type} {M : Model D} {w : D}
  {m : Machine (Digits M w)} {p : Rules (Digits M w)} {T : (Digits M w) → Prop}
  {n : Nat}
variable (s : Spine m p (n+2) T) (e : m.Exact)

theorem evalCommon (t : Expr) (h : cleanExp t = true) (r : Digits M w) :
    (variant s e).eval t r = (Base.target s e).eval t r := eval m t h r

theorem unchanged {t u a : Expr}
    (g : cleanExp t = true) (h : cleanExp u = true) (b : cleanExp a = true) :
    (variant s e).Equal [] t u a ↔ (Base.target s e).Equal [] t u a := by
  simp only [Space.Equal, Space.Rel, evalCommon s e t g, evalCommon s e u h, evalCommon s e a b]
  rfl

theorem kernel (c : Certified (Base.target s e)) : Kernel (variant s e) n where
  levels _ h := s.level (Nat.lt_succ_of_le h)
  products _ _ h := s.piForm e (revised m) (Nat.lt_succ_of_le h)
  functions i _ := s.piIntro e (revised m) i
  symbols u h z l _ k := by
    by_cases b : Keep u
    · obtain ⟨f,g⟩ := retained u z b
      apply (unchanged s e (t := .const u) (u := .const u) f f g).mpr
      by_cases o : LevelSemantics.ordinaryHead (.inl u)
      · exact Base.symbols s e u o l []
      exact c.symbols u o h z b
    cases u <;> first | exact (b True.intro).elim | skip
    case fam r | out r =>
      have h₀ : Tight.Outer r := z
      have a := h₀.1
      have g := h₀.2.2.resolve_left (fun q => b q.1)
      rcases r with ⟨v,i,j⟩
      change i = 0 at a
      change v = _ at g
      subst i v
      first | exact family s e k | exact decoder s e k
  equations r h z l := by
    obtain ⟨f,g,k⟩ := untouched r z
    apply (unchanged s e f g k).mpr
    by_cases o : LevelSemantics.ordinaryHead (.inr r)
    · exact Base.equations s e r o l []
    exact c.laws r o h z

end

end

section
open IIR IIR.Write IIR.Counting SetLogic
namespace Numerals

section
/-! The declared natural numbers, arbitrary primitive recursive
expressions and the closed accessibility target retain their exact
machine programs. -/
def Safe (f : Write.Term) := ∀ d, cleanExp (f d) = true
variable {f g : Write.Term}

theorem variableOK (i : Nat) : cleanExp (Expr.var i) = true := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Expr.var,Expr.wk,cleanExp,cleanSub,ih,Bool.and_self]

theorem boundOK (i : Nat) : Safe (bound i) := fun _ => variableOK _

theorem apply (u : Safe f) (w : Safe g) : Safe (f ⬝ g) :=
  fun d => (Bool.and_eq_true _ _).mpr ⟨u d,w d⟩

theorem abstract {F : Write.Term → Write.Term} (t : ∀ d, Safe (F (bound d))) : Safe (lam F) :=
  fun d => t d (d+1)

theorem numbers : Safe ℕᵢ := by
  intro d
  simp only [ℕᵢ,Counting.signature,either,plain,branch,Counting.done,Params.family,
    Params.arg, Params.tag, Params.atIndex, Params.sig, Params.recField, Params.stop,
    app,lam,C,Write.bool,Write.star,Write.unit,bound,variableOK,cleanExp,cleanHead,Bool.and_self]

theorem choicesAt : Safe choices.A ∧ Safe choices.B := by
  refine ⟨fun _ => rfl,?_⟩
  intro d
  simp only [choices,entry,Params.shapeType,Params.E,Params.atIndex,Params.fold,
    Params.bindIx,Params.lamIx,Params.lastTy,Params.lamMap,Params.field,Params.values,
    SumTy.ty,Params.tag,plain,either,branch,Counting.done,Params.sig,Params.recField,
    Params.stop,v,Params.out,Counting.signature,Params.arg,ℕᵢ,Params.family,app,pi,lam,C,U,
    Write.bool,Write.unit,Write.star,bound,variableOK,cleanExp,cleanHead,Bool.and_self]

theorem signatureAt : Safe Counting.signature := by
  intro d
  simp only [Counting.signature,either,plain,branch,Counting.done,Params.arg, Params.tag,
    Params.atIndex, Params.sig,Params.recField, Params.stop,
    app,lam,C,Write.bool,Write.star,Write.unit,bound,variableOK,cleanExp,cleanHead,Bool.and_self]

theorem enter : Safe (plain.tag (.intro plain.r) ⬝ Counting.signature) :=
  apply (fun _ => rfl) signatureAt

theorem pairAt {s : SumTy} (a : Safe s.A ∧ Safe s.B) {x y : Write.Term}
    (u : Safe x) (v : Safe y) : Safe (s.pair x y) :=
  apply (apply (apply (apply (fun _ => rfl) a.1) a.2) u) v

theorem zeroAt : Safe Counting.zero :=
  apply enter (pairAt (s := choices) choicesAt (fun _ => rfl) (fun _ => rfl))

theorem stepAt : Safe Counting.step.A ∧ Safe Counting.step.B :=
  ⟨fun d => (Bool.and_eq_true _ _).mpr ⟨rfl,numbers (d+1)⟩,fun _ => rfl⟩

theorem nextAt {x : Write.Term} (r : Safe x) : Safe (Counting.next x) :=
  apply enter (pairAt (s := choices) choicesAt (fun _ => rfl)
    (pairAt (s := Counting.step) stepAt (abstract fun _ => r) (fun _ => rfl)))

theorem resultAt : Safe (lam result) := by
  intro d
  simp only [result,rest,entry,Params.hypotheses,Params.IH,Params.branchIH,Params.normalPair,
    Params.recPair,Params.shapeType,Params.E,Params.atIndex,Params.fold,Params.bindIx,
    Params.lamIx,Params.lastTy,Params.lamMap,Params.field,Params.values,
    SumTy.ty,SumTy.fst,SumTy.snd,Params.tag,plain,either,branch,Counting.done,Params.sig,
    Params.recField,Params.stop,v,Params.out,Counting.signature,Params.arg,ℕᵢ,Params.family,
    app,arrow,times,Counting.motive,pi,lam,C,U,Write.bool,Write.unit,Write.star,bound,variableOK,
    cleanExp,cleanHead,Bool.and_self]

end

section
/-! The original PR parameter and its argument order remain unchanged. -/
theorem takeFst {s : SumTy} (a : Safe s.A ∧ Safe s.B) {x : Write.Term} (u : Safe x) :
    Safe (s.fst x) := apply (apply (apply (fun _ => rfl) a.1) a.2) u

theorem takeSnd {s : SumTy} (a : Safe s.A ∧ Safe s.B) {x : Write.Term} (u : Safe x) :
    Safe (s.snd x) := apply (apply (apply (fun _ => rfl) a.1) a.2) u

theorem recursive {z v : Write.Term} {s : Write.Term → Write.Term → Write.Term}
    (b : Safe z) (step : ∀ x y, Safe x → Safe y → Safe (s x y)) (last : Safe v) :
    Safe (Counting.recurse z s v) := by
  have start : Safe (Counting.first z) := abstract fun _ => abstract fun _ => b
  have more : Safe (Counting.more s) := by
    refine abstract fun i => abstract fun j => step _ _ ?_ ?_
    · exact apply (takeFst (s := Counting.step) stepAt (boundOK i)) (fun _ => rfl)
    exact apply (takeFst (s := Counting.step) stepAt (boundOK j)) (fun _ => rfl)
  have method : Safe (alg z s) := by
    refine abstract fun d => ?_
    exact apply (apply (apply (apply (apply (fun _ => rfl) resultAt) start) more)
      (takeFst (s := choices) choicesAt (boundOK d))) (takeSnd (s := choices) choicesAt (boundOK d))
  have a : Safe Counting.motive := abstract fun _ => numbers
  exact apply (apply (apply (apply (fun _ => rfl) signatureAt) a) method) last

theorem insert {n : Nat} {x : Write.Term} {v : Fin n → Write.Term}
    (h : Safe x) (k : ∀ i, Safe (v i)) : ∀ i, Safe (cons x v i) := by
  intro i
  cases i using Fin.cases
  · exact h
  exact k _

theorem interpretOK {n : Nat} (q : PR n) (v : Fin n → Write.Term) (k : ∀ i, Safe (v i)) :
    Safe (Counting.interpret q v) := by
  induction q with
  | null => exact zeroAt
  | next => exact nextAt (k _)
  | var i => exact k i
  | comp f g p r => exact p _ fun i => r i _ k
  | prec z s p r =>
    rw [Counting.interpret]
    apply recursive (p _ fun i => k i.succ) _ (k 0)
    intro x y a b
    exact r _ (insert a (insert b (fun i => k i.succ)))

theorem earlierAt (q : PR 2) {x : Write.Term} (h : Safe x) :
    Safe (earlier q x).A ∧ Safe (earlier q x).B := by
  refine ⟨numbers,?_⟩
  change Safe (lam (fun y => edge q y x))
  refine abstract fun i => ?_
  have j : ∀ u, Safe (PR.args (bound i) x u) :=
    insert (boundOK i) (insert h (fun v => Fin.elim0 v))
  exact apply (apply (apply (fun _ => rfl) numbers)
    (interpretOK q _ j)) zeroAt

theorem accTag (u : Symbol) (h : cleanHead u = true) : Safe (acc.tag u) :=
  apply (apply (fun _ => h) numbers) (fun _ => rfl)

theorem nodeAt (q : PR 2) {x : Write.Term} (h : Safe x) : Safe (node q x) := by
  have e := earlierAt q h
  have a : Safe (earlier q x).ty := apply (apply (fun _ => rfl) e.1) e.2
  have i : Safe (lam (earlier q x).fst) :=
    abstract fun j => takeFst (s := earlier q x) e (boundOK j)
  have z : Safe (acc.stop x (star 0)) :=
    apply (apply (accTag _ rfl) h) (fun _ => rfl)
  exact apply (apply (apply (accTag _ rfl) a) i) (abstract fun _ => z)

theorem treeAt (q : PR 2) : Safe (tree q) :=
  apply (apply (accTag _ rfl) numbers) (abstract fun i => nodeAt q (boundOK i))

theorem target (q : PR 2) : cleanExp (IIR.AccAll q) = true := by
  have p : Safe (atPoint q (bound 0)) :=
    apply (apply (accTag _ rfl) (treeAt q)) (boundOK 0)
  exact (Bool.and_eq_true _ _).mpr ⟨numbers 0,p 1⟩

end

end Numerals

end

section
/-! The witness term need not be compiled to the same number after
replacement. The *formula* is unchanged, and its interpretation and
a realizer descend together to the original table. -/
open Stratification.FiniteBounds IIR IIR.Table GeneralIIR.Joint SetLogic SetLogic.PR

noncomputable section
variable {D : Type} {M : Model D} {w : D} {n j : Nat} {q : PR 2}
  {m : Machine (Digits M w)} {p : Rules (Digits M w)}
  {T S : (Digits M w) → Prop}
  (s : Spine m p (n+2) T) (r : Spine m p (j+2) S) (inc : Extends m T S) (e : m.Exact)

include inc in
theorem transport (c : Certified (Base.target s e)) : Certified (Base.target r e) where
  symbols u a b z y := s.liftClosed r inc e (c.symbols u a b z y)
  laws u a b z := s.liftClosed r inc e (c.laws u a b z)

def Reached {A : Type} (V : Space A) (t : IIR.Expr) : Prop :=
    V.Equal [] t t (.U 0) ∧ ∃ x, V.has (V.eval t V.zero) (some x) (some x)

include inc in
theorem reflect {u t : IIR.Expr} (clean : cleanExp t = true)
    (a : (variant r e).Equal [] t t (.U 0))
    (b : (variant r e).Equal [] u u t) :
    Reached (Base.target s e) t := by
  have g := (unchanged r e clean clean (a := .U 0) rfl).mp a
  obtain ⟨i,o,x,y,h,k,l⟩ := g.1 (r := m.zero) (s := m.zero) ⟨rfl,rfl⟩
  rw [Language.level] at o
  have eq : some (tower m 0) = some i := o
  obtain rfl := Option.some.inj eq
  change Q m S (tower m 0) x y at l
  rw [← (inc.stable ((s.checks.below 0).mpr (by omega))).2] at l
  constructor
  · apply Space.unit
    rintro _ _ ⟨rfl,rfl⟩
    rw [Language.level]
    exact ⟨_,rfl,x,y,h,k,l⟩
  obtain ⟨z,d,v,v',i,i',j'⟩ := b.1 (r := m.zero) (s := m.zero) ⟨rfl,rfl⟩
  rw [evalCommon r e t clean] at d
  obtain rfl := Option.some.inj (h.symm.trans d)
  obtain rfl := Option.some.inj (i.symm.trans i')
  obtain ⟨_,_,u',p'⟩ := s.lower 0 (by omega)
  rw [p'] at l
  change Q m S x v v at j'
  rw [← (inc.stable (u'.stable l.1).1).2] at j'
  exact ⟨v,x,h,v,v,rfl,rfl,j'⟩

theorem read (z : _root_.UniverseLevels.Mixed.boundedIIR 2 0 q)
    (c : Certified (Base.target s e)) : Reached (Base.target s e) (IIR.AccAll q) := by
  obtain ⟨A,h,t,L,l,b⟩ := z
  have u : L = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst L
  have v : LevelSemantics.Within (fun _ => False) 3 (heads A.formed ++ heads t.formed) := by
    simpa only [List.not_mem_nil] using b
  obtain ⟨N,u,v'⟩ : ∃ N, annotation A.formed ≤ N ∧ annotation t.formed ≤ N :=
    ⟨_,Nat.le_max_left ..,Nat.le_max_right ..⟩
  obtain ⟨_,r,inc⟩ := s.further (N+1)
  have c' := transport s r inc e c
  have w' := kernel (n := n+2+N) r e c'
  have y := localAt Builder.faithful w' A.formed v.left (by omega)
  have x := localAt Builder.faithful w' t.formed v.right (by omega)
  change (variant r e).Equal [] A.code.erase A.code.erase (.U 0) at y
  change (variant r e).Equal [] t.code.erase t.code.erase A.code.erase at x
  rw [h,Annotated.eraseAccAll] at y x
  exact reflect s r inc e (Numerals.target q) y x

end

end

end GeneralIIR.Bottom

namespace UniverseLevels.Bottom

section
/-! At the minimum height, a derivation with no active data level
is interpreted in KP with externally many finite admissible chains.
The conclusion covers arbitrary heights of ordinary constants. -/
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint

noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

open IIR.Thin IIR.Heights IIR.Ordinary GeneralIIR.LevelSemantics
open Stratification.FiniteBounds SetLogic.Ordinal

theorem lowPart {r : Levels} (h : Outer r) (a : r.data = 0) : OnlyLow r := by
  rcases h.2.2 with e|e
  · exact e
  · simp [Levels.data,e] at a

theorem Slot.certified (s : Slot (machine f) (rules (machine f)) 2 T) :
    GeneralIIR.Bottom.Certified (Visible.target s (exactMachine f)) where
  symbols b a h p d := by
    have l : b.cut ≤ 2+1 := h.resolve_left a
    by_cases e : isSymbol b
    · exact Read.symbols s (Table.supports ..) b e l []
    change ¬ Ordinary.standard b at a
    cases b <;> simp only [Ordinary.standard,isSymbol,not_true_eq_false] at a e <;> try contradiction
    all_goals simp only [Symbol.cut] at l
    case fam r => exact fam_validAdCap s (lowPart p d) (by omega) []
    case intro r => exact intro_validAdCap s p (by omega) []
    case out r => exact out_validAdCap s (lowPart p d) (by omega) []
    case elim r k =>
      obtain ⟨v,rfl⟩ := p
      exact elim_validAdCap s v (by omega) (by decide) []
  laws b a h p := by
    have l : b.cut ≤ 2+1 := h.resolve_left a
    by_cases e : isRule b
    · exact Read.equations s (Table.supports ..) b e l []
    change ¬ computational b at a
    cases b <;> simp only [computational,isRule,not_true_eq_false] at a e <;> try contradiction
    all_goals simp only [Rule.cut] at l
    case out r => exact out_betaAdCap s p (by omega) []
    case elim r k =>
      obtain ⟨v,rfl⟩ := p
      exact elim_betaAdCap s v (by omega) (by decide) []

variable {q : PR 2}

theorem freeBase (z : Mixed.boundedIIR 2 0 q) : Provable theory (PR.WF q) := by
  apply atChain (pure_wf q)
  intro D M w f d c e
  obtain ⟨S⟩ := build f c e
  obtain ⟨H,T,t⟩ := S.window
  let s := t.slot
  obtain ⟨y,x,v⟩ := GeneralIIR.Bottom.read s.built (exactMachine f) z s.certified
  apply (wf_arithmetic f.kp f.ext q).mpr
  intro w' f'
  obtain rfl := Origin.omega_unique f.kp f.ext
    ((Origin.natural_iff f.kp f.ext).mp f.nat) ((Origin.natural_iff f.kp f.ext).mp f'.nat)
  have u : f' = f := Subsingleton.elim _ _
  rw [u]
  exact S.readOut s.built (t.across.chain s.kept)
    ((s.kept.stable ((s.checks.below _).mpr (show 0 < 2 by decide))).2.symm.trans t.small) y v

theorem sameProgram (z : joint 2 0 q) : Provable theory (PR.WF q) :=
  freeBase (Mixed.allowExtra z)

theorem freeBound : measured (Mixed.boundedIIR 2 0) ≤ o theory :=
  sup_le fun c => line_le ⟨c.property.1.1,freeBase c.property.1.2⟩ c.property.2

theorem jointBound : measured (joint 2 0) ≤ o theory :=
  sup_le fun c => line_le ⟨c.property.1.1,sameProgram c.property.1.2⟩ c.property.2

theorem belowFirst : measured (joint 2 0) < o (UniverseLevels.finite 0 0) :=
  le_lt jointBound smaller

end

end

section
/-! The least viable height has no room for another universe.
Ordinary small W-types suffice for any externally fixed admissible tail. -/
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds
open Annotated.Layered Annotated.Layered.Ground

section
local instance account : Book := ledger 0 0
attribute [local instance] Canopy.smallTrees Canopy.fromOrdinaryW

theorem realize {q : PR 2} (p : Provable theory (PR.WF q)) : Obtained 0 0 q :=
  (Primer.origin q).answer p

end

theorem same (q : PR 2) :
    joint 2 0 q ↔ Provable theory (PR.WF q) :=
  ⟨sameProgram, fun p => Annotated.Layered.result (realize p)⟩

theorem noActiveLevel (q : PR 2) :
    front 2 0 q ↔ Provable theory (PR.WF q) :=
  ⟨fun t => sameProgram t.joint, fun p => Annotated.Layered.finish (realize p)⟩

theorem value : measured (joint 2 0) = o theory :=
  congrArg measured (funext fun q => propext (same q))

end

end UniverseLevels.Bottom
