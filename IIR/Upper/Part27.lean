import IIR.Upper.Part26

set_option autoImplicit false

section
/-! 把每一个对象可及性证交给同一个 PR 关系的秩图，适用于模型内部全部数字。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Counting Write Table
variable {T G : Predicate (Digits M w)} {n d₀ : Nat}
variable {e x y z i j : Digits M w} {f : Frame M w}
variable (s : Series (machine f) (rules (machine f)) n T)

include s

theorem represented (q : PR 2) (v : Basic (actual f) G)
    (u : Settled (f.arithmetic.rel q) G) (p : Num f i x)
    (a : (Ordinary.target s (exactMachine f)).has
      ((Ordinary.target s (exactMachine f)).eval (Descent.target q)
        ((machine f).pair (machine f).zero x)) (some z) (some z)) : G i := by
  obtain ⟨c,k,l⟩ := a
  let e := (machine f).pair (machine f).zero x
  let t := origin (machine f) 1 e q
  have g : Ordinary.Eval (machine f) 1 e (atPoint q (bound 0)) = some c := k
  have j : c = t.type (machine f) x :=
    Option.some.inj (g.symm.trans
      (eval_point (exactMachine f) q (Ordinary.eval_bound _ _ _)))
  obtain rfl := j
  have a₀ : Q (machine f) T (t.type (machine f) x) z z := lifted.mp l
  rw [readCarrier s (s.checks.clean a₀)] at a₀
  exact cover s q v u p a₀

theorem reading (l : Heights.Domain M d) (q : PR 2) :
    Nonempty (Descent.Reading f (Ordinary.target s (exactMachine f)) q) := by
  have e := l.kp f.kp f.ext
  obtain ⟨h,_⟩ := holdsDigits f l.1.trans e
  obtain ⟨p,v,u⟩ := available f q l.1.trans h e
  let num := fun x => Classical.choose (num_total f x)
  have n : ∀ x, Num f x (num x) := fun x => Classical.choose_spec (num_total f x)
  exact ⟨p.reading num (fun x => has_numeral s (n x))
    (fun x _ => represented s q v u (n x))⟩

end
end Access

end IIR

end

section
/-! 标准 IIR 同码良序保持和严格上界。结论以深嵌入的规则、指定的 PR 码及可及性陈述为准。 -/
namespace IIR

open SetLogic SetLogic.PR Ordinal

theorem realization : Descent.Build := by
  intro n
  refine ⟨n+1,?_⟩
  intro D M w d f l
  obtain ⟨T,s,a⟩ := hasInterpretation f l
  exact ⟨_,a,Access.reading s l.1⟩

end IIR

end

section
/-! 直接取各标准靶的公理并。证明中的切和合取只取两个已选标号的最大值，
故这座理论的全部证明分别落在某一标准靶内。 -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Ordinal

def bundle : AxSet := fun C => ∃ i, theory i C

theorem install {i : Nat} {Γ : Seq n} (p : SetLogic.Deriv (theory i) Γ) :
    SetLogic.Deriv bundle Γ :=
  p.replace fun _ a => ax_theorem (show bundle _ from ⟨i,a⟩)

theorem finite {Γ : Seq n} (p : SetLogic.Deriv bundle Γ) :
    ∃ i, SetLogic.Deriv (theory i) Γ := by
  induction p with
  | init A => exact ⟨0,.init A⟩
  | ax r =>
    obtain ⟨i,a⟩ := r
    exact ⟨i,.ax a⟩
  | sub e _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.sub e a⟩
  | cut A _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.cut A (step (Nat.le_max_left ..) a) (step (Nat.le_max_right ..) b)⟩
  | and _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.and (step (Nat.le_max_left ..) a) (step (Nat.le_max_right ..) b)⟩
  | or _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.or a⟩
  | all _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.all a⟩
  | ex A x _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.ex A x a⟩
  | fresh _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.fresh a⟩

theorem toBundle {q : PR 2} (b : Local) (g : Proves q) : Provable bundle (PR.WF q) := by
  obtain ⟨i,p⟩ := same b g
  exact install p

theorem scale : o bundle = ceiling := by
  apply Ordinal.le_antisymm
  · apply o_le
    intro q h w
    obtain ⟨i,p⟩ := finite h.2
    exact Ordinal.le_trans (line_le ⟨h.1,p⟩ w) (le_sup stage i)
  · apply sup_le
    intro i
    exact o_le fun _ h w => line_le ⟨h.1,install h.2⟩ w

end
end IIR.FiniteTarget

end

section
/-! 在所有标准有限靶的公理并里完成同码转移，给出一条可在 Heights 证明而在 IIR 不能证明的具体线序。 -/
namespace IIR

open SetLogic SetLogic.PR Ordinal Table Numeric Ordinary FiniteTarget

theorem bundleProof {q : PR 2} (p : Proves q) : Provable bundle (PR.WF q) :=
  toBundle (weaken realization) p

end IIR

end

section
/-! 每个标准高度和外部并都逐推导等价。得到同一程序码的上界，并与内部统一层列严格区分。 -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

variable {k : Nat} {Γ : Seq n}

theorem build {a : F 0} (v : stage k a) :
    Provable (FiniteTarget.theory k) a := by
  cases v with
  | base h => exact ax_theorem (.base h)
  | levels L =>
    apply complete_extensional (.base .extAx) (Increment.pure (FiniteTarget.pure k)) (pure_demand k L)
    intro D M e t
    exact to_list k (Increment.base_kp t) e (t .step) L

theorem expose {a : F 0} (v : FiniteTarget.theory k a) : Provable (stage k) a := by
  cases v with
  | base h => exact ax_theorem (.base h)
  | step => exact complete fun _ t => to_old k (t (.levels fixedPart))

theorem same_stage (k : Nat) (Γ : Seq n) :
    SetLogic.Deriv (stage k) Γ ↔ SetLogic.Deriv (FiniteTarget.theory k) Γ :=
  ⟨fun d => d.replace fun _ a => build a,fun d => d.replace fun _ a => expose a⟩

theorem lift_stage (d : SetLogic.Deriv (stage k) Γ) : SetLogic.Deriv external Γ :=
  d.replace fun _ a => ax_theorem (show external _ from ⟨k,a⟩)

theorem in_bundle (d : SetLogic.Deriv external Γ) : SetLogic.Deriv FiniteTarget.bundle Γ :=
  d.replace fun _ ⟨_,a⟩ => FiniteTarget.install (build a)

theorem from_bundle (d : SetLogic.Deriv FiniteTarget.bundle Γ) : SetLogic.Deriv external Γ :=
  d.replace fun _ ⟨_,a⟩ => lift_stage (expose a)

theorem finite (Γ : Seq n) :
    SetLogic.Deriv external Γ ↔ ∃ k, SetLogic.Deriv (stage k) Γ := by
  constructor
  · intro d
    obtain ⟨i,r⟩ := FiniteTarget.finite (in_bundle d)
    exact ⟨i,(same_stage i _).mpr r⟩
  · rintro ⟨_,d⟩
    exact lift_stage d

open Ordinal

theorem compare {A B : AxSet} (v : ∀ {n : Nat} (Γ : Seq n), SetLogic.Deriv A Γ ↔ SetLogic.Deriv B Γ) :
    o A = o B := by
  apply le_antisymm
  · exact o_le fun _ h w => line_le ⟨h.1,(v _).mp h.2⟩ w
  · exact o_le fun _ h w => line_le ⟨h.1,(v _).mpr h.2⟩ w

theorem value : o external = o FiniteTarget.bundle :=
  compare fun _ => ⟨in_bundle,from_bundle⟩

theorem stages : o external = sup (fun k => o (stage k)) := by
  rw [value,FiniteTarget.scale]
  exact congrArg (sup (I := Nat)) (funext fun k => (compare (same_stage k)).symm)

end RecursiveMahlo

end IIR

end
