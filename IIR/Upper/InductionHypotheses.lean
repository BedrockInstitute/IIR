module

public import IIR.Upper.OutputEquations

@[expose] public section

set_option autoImplicit false

/-! An ordinary field passes both projections to the delayed program. A recursive
field first computes a family of decoded values. -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

open Schema (Present Later)
variable {H J R L D₀ A₀ : Term}

theorem arg_out (h : m.Exact) (e : Eval m d r (argOut p X O) = some u) (i w a b z x y t : A)
    (l : m.ap b x = some t) :
    let F := foldAt m p.r.shape i u w
    runAt m p.r.shape F (argAt m a b) z (m.pair x y) = runAt m p.r.shape F t z y := by
  simp only [argOut,lam_code,Option.some.injEq] at e
  subst u
  rcases p with ⟨⟨_ | k,n,g⟩,I,O'⟩ <;>
    simp only [runAt,fetch,Write.Params.lamIx,fold_arg h,eval_close h,lam_code,give_some]
  · exact argBody h (z := z) _ X O _ ((((Present.last h).next _).next _).next _) (Present.last h) ((Present.last h).next _) (by simp) l
  exact argBody h (z := z) _ X O _ (((((Present.last h).next _).next _).next _).next _) (Present.last h) (((Present.last h).next _).next _)
    (fun _ => ((Present.last h).next _)) l

theorem rec_out (h : m.Exact) (ev : Present m d r O (decoder m p.r.shape k))
    (e : Eval m d r (recOut p X O) = some u) (i w a j b z g y : A) :
    let F := foldAt m p.r.shape i w u
    ∃ v, Version m k j g v ∧ ∀ t, m.ap b v = some t →
      runAt m p.r.shape F (recAt m a j b) z (m.pair g y) = runAt m p.r.shape F t z y := by
  simp only [recOut,lam_code,Option.some.injEq] at e
  subst u
  rcases p with ⟨⟨_ | l,n,o⟩,I,O'⟩ <;>
    simp only [runAt,fetch,Write.Params.lamMap,Write.Params.lamIx,fold_plain_rec h,
      fold_indexed_rec h,eval_close h,lam_code,give_some]
  · exact recBody h (z := z) (j := j) X _ ((((Present.last h).next _).next _).next _) (Present.last h) ((((ev.next _).next _).next _).next _) (by simp)
      ((Present.last h).next _) (by simp)
  exact recBody h (z := z) (j := j) X _ ((((((Present.last h).next _).next _).next _).next _).next _) (Present.last h) ((((((ev.next _).next _).next _).next _).next _).next _)
    (fun _ => (((((Present.last h).next _).next _).next _).next _)) (((Present.last h).next _).next _) (fun _ => ((Present.last h).next _))
end Evaluate

end IIR

/-! The indexed branch projects the lifted path before carrying out transport by J. -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

open Schema (Present Later)
variable {H J R L D₀ A₀ : Term}

def baseF (p : Write.Params) :=
  p.lamIx fun z => lam fun o => p.lamIx fun y => lam fun t => p.lastValue z o y t

theorem beginF (p : Write.Params) (m : Machine A) (d : Nat) (r : A) :
    ∃ u, Eval m d r (baseF p) = some u := by
  rcases p with ⟨⟨_ | l,n,g⟩,I,O'⟩ <;>
    simp only [baseF,Write.Params.lamIx,lam_code] <;> exact ⟨_,rfl⟩

theorem base_out (h : m.Exact) (l : Labelled m p.r.shape key)
    (ii : Present m d r p.I key.index)
    (e : Eval m d r (baseF p) = some u) (s f i o z x : A) (t : Last m key x x) :
    runAt m p.r.shape (foldAt m p.r.shape u s f) (stopAt m i o) z x = some o := by
  rcases p with ⟨⟨_ | k,n,g⟩,I,O'⟩ <;>
    simp only [baseF,Write.Params.lamIx,lam_code,Option.some.injEq] at e <;> subst u
  · simp (disch := omega) only [runAt,fetch,fold_plain_stop h,eval_close h,lam_code,
      give_some,Write.Params.lastValue,eval_older h,eval_bound]
  have h₀ : key.flag = m.succ m.zero := l
  obtain ⟨rfl,_⟩ := (pairLast h₀).mp t
  have c := ((((ii.next i).next o).next z).next (m.pair m.zero m.zero)).now
  simp only at c
  simp (disch := omega) only [runAt,fetch,fold_indexed_stop h,eval_close h,lam_code,
    give_some,Write.Params.lastValue,SumTy.fst,Write.lift,times,ident,transport,
    Ordinary.eval_app h,eval_const,code,eval_older h,eval_bound,c,
    call_first,eq_at,eq_next,eq_end h,fst_at,fst_end,path_at,path_given,m.kxy]
end Evaluate

end IIR

/-! Evaluation of the original F satisfies the computation conditions field by field. -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

open Schema (Present Later)
variable {H J R L D₀ A₀ : Term}

theorem applicationIx (h : m.Exact) (e : Eval m d r X = m.ap x y)
    (g : p.r.shape ≠ .plain → Eval m d r Z = some z) (f : Eval m d r B = some b) :
    Eval m d r (p.atIndex X Z ⬝ B) = runAt m p.r.shape x y z b := by
  rw [Ordinary.eval_app h,evaluateIx h e g,f]
  rfl

theorem extractF (h : m.Exact) (e : Parameters m d r p X O key)
    (l : Labelled m p.r.shape key)
    (t : Eval m d r S = some x) :
    ∃ F, Eval m d r (p.F X O S) = m.ap F x ∧ OutCode m p.r.shape key F := by
  obtain ⟨⟨o,q⟩,_,v⟩ := e
  obtain ⟨a,g⟩ := beginF p m d r
  obtain ⟨j,u⟩ : ∃ j, Eval m d r (argOut p X O) = some j := from_lambda ..
  obtain ⟨k,b⟩ : ∃ k, Eval m d r (recOut p X O) = some k := from_lambda ..
  let P := fun R => p.bindIx fun z => p.shapeType X O R z ⟶ p.output z
  have w := runFold h q (n := max p.r.data p.r.j) (lam_code P) g u b
  exact ⟨_,eval_call h w t,base_out h l q.1 g _ _,arg_out h u _ _,rec_out h v b _ _⟩

end Evaluate

end IIR

/-! The λ-terms for the motive and recursive elimination have the prescribed action at
every defined index and child. -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

open Schema (Present Later)
variable {H J R L D₀ A₀ : Term}

theorem value_result (h : m.Exact) (q : Present m d r P P₀)
    (idx : p.r.shape ≠ .plain → Present m d r Y j) (t : Present m d r B a) :
    ResultMap m j a (handler m p.r.shape P₀) (objectValues m p P Y B d r) := by
  intro u i x l s
  have w : NextIndex m p.r.shape d r u Y j := by
    cases hp : p.r.shape
    · trivial
    exact ((idx (by simp [hp])).next u).now
  rw [objectValues_run h (q.next u).now w (t.next u).now]
  cases p.r.shape <;> simp only [actValue,handler,l,s,Option.bind_some,m.kxy,
    call_first,give_some] <;> rfl

theorem eval_branch (h : m.Exact) (q : Present m d r P P₀)
    (idx : p.r.shape ≠ .plain → Present m d r Y j)
    (l : Present m d r A₀ x) (t : Present m d r B a) :
    ∃ u, Eval m d r (p.branchIH P A₀ Y B) = some (Table.arrow m x u) ∧
      ResultMap m j a (handler m p.r.shape P₀) u :=
  ⟨_,pi_code h _ l.now,value_result h q idx t⟩

theorem mapped_value (h : m.Exact)
    (q : Present m d r P (eliminator m p.r.shape k (handler m p.r.shape b)))
    (idx : p.r.shape ≠ .plain → Present m d r Y j) (t : Present m d r B a) :
    ∃ u, Eval m d r (p.values P Y B) = some u ∧
      ResultMap m j a (G m k (handler m p.r.shape b)) u := by
  refine ⟨_,objectValues_at ..,?_⟩
  intro u i x l s
  rw [value_result h q idx t u i x l s]
  cases p.r.shape
  · rw [handler,handler,eliminator,m.kxy,give_some,G_at h,give_some,G_run h,G_run h,
        m.kxy,m.kxy]
  rfl

end Evaluate

end IIR

/-! The induction hypothesis for a recursive field is a dependent sum of a dependent
product and the remaining induction hypotheses. -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

open Schema (Present Later)
variable {H J R L D₀ A₀ : Term}

def recHyp (p : Write.Params) (L : Nat) (X O P : Term) :=
  lam fun A => p.lamMap fun idx => lam fun R => lam fun h =>
    p.lamIx fun z => lam fun t =>
      let u := p.recPair X O A idx R z
      let f := u.fst t
      let more := p.atIndex (h ⬝ p.values O idx f) z ⬝ u.snd t
      (times L L (p.branchIH P A idx f) more).ty

theorem hyp_body (h : m.Exact) (L : Nat) (X R : Term)
    (ea : Present m d r B a) (et : Present m d r S (m.pair x y))
    (ev : Present m d r O (decoder m p.r.shape k))
    (ej : p.r.shape ≠ .plain → Present m d r Y j)
    (eg : Present m d r H (delay m F₀ b))
    (ez : p.r.shape ≠ .plain → Present m d r Z z)
    (ep : Present m d r P P₀) :
    let u := p.recPair X O B Y R Z
    let f := u.fst S
    let more := p.atIndex (H ⬝ p.values O Y f) Z ⬝ u.snd S
    ∃ q w, Eval m d r (times L L (p.branchIH P B Y f) more).ty =
        some (sum m (Table.arrow m a q) w) ∧
      ResultMap m j x (handler m p.r.shape P₀) q ∧
      ∀ c, ∃ v, Version m k j x v ∧
        ∀ t, m.ap b v = some t → m.ap w c = runAt m p.r.shape F₀ t z y := by
  obtain ⟨f,_⟩ := projRec h p X O Y R Z ea et
  obtain ⟨q,i,l⟩ := eval_branch h ep ej ea f
  refine ⟨_,_,eval_family h i,l,?_⟩
  intro c
  obtain ⟨v,w,t⟩ := recBody h X R (ea.next c) (et.next c) (ev.next c)
    (fun u => (ej u).next c) (eg.next c) (fun u => (ez u).next c)
  refine ⟨_,w,?_⟩
  intro x l
  rw [eval_close h]
  exact t x l

end Evaluate

end IIR

/-! The argument order of the induction hypothesis fold agrees with the judgemental
rules. Both folds share the same constant terminal clause. -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

open Schema (Present Later)
variable {H J R L D₀ A₀ : Term}

def fixedLast (p : Write.Params) (c : Symbol) :=
  p.lamIx fun _ => lam fun _ => p.lamIx fun _ => lam fun _ => C c

theorem fixed_eval (p : Write.Params) (m : Machine A) (d : Nat) (r : A) (c : Symbol) :
    ∃ u, Eval m d r (fixedLast p c) = some u := by
  rcases p with ⟨⟨_ | l,n,g⟩,I,O'⟩ <;>
    simp only [fixedLast,Write.Params.lamIx,lam_code] <;> exact ⟨_,rfl⟩

theorem fixed_stop (h : m.Exact) {c : Symbol}
    (e : Eval m d r (fixedLast p c) = some u) (s f i o z x : A) :
    runAt m p.r.shape (foldAt m p.r.shape u s f) (stopAt m i o) z x = some (code m c) := by
  rcases p with ⟨⟨_ | k,n,g⟩,I,O'⟩ <;>
    simp only [fixedLast,Write.Params.lamIx,lam_code,Option.some.injEq] at e <;> subst u <;>
    simp only [runAt,fetch,fold_plain_stop h,fold_indexed_stop h,eval_close h,lam_code,
      give_some,eval_const]

theorem rec_hyp (h : m.Exact) {L : Nat} (ev : Present m d r O (decoder m p.r.shape k))
    (ep : Present m d r P P₀)
    (e : Eval m d r (recHyp p L X O P) = some u) (i w a j b z g y : A) :
    let F := foldAt m p.r.shape i w u
    ∃ q c, runAt m p.r.shape F (recAt m a j b) z (m.pair g y) =
        some (sum m (Table.arrow m a q) c) ∧
      ResultMap m j g (handler m p.r.shape P₀) q ∧
      ∀ o, ∃ v, Version m k j g v ∧
        ∀ t, m.ap b v = some t → m.ap c o = runAt m p.r.shape F t z y := by
  simp only [recHyp,lam_code,Option.some.injEq] at e
  subst u
  rcases p with ⟨⟨_ | l,n,o⟩,I,O'⟩ <;>
    simp only [runAt,fetch,Write.Params.lamMap,Write.Params.lamIx,fold_plain_rec h,
      fold_indexed_rec h,eval_close h,lam_code,give_some]
  · exact hyp_body h (z := z) (j := j) L X _ ((((Present.last h).next _).next _).next _) (Present.last h)
      ((((ev.next _).next _).next _).next _) (by simp)
      ((Present.last h).next _) (by simp) ((((ep.next _).next _).next _).next _)
  exact hyp_body h (z := z) (j := j) L X _ ((((((Present.last h).next _).next _).next _).next _).next _) (Present.last h)
    ((((((ev.next _).next _).next _).next _).next _).next _) (fun _ => (((((Present.last h).next _).next _).next _).next _))
    (((Present.last h).next _).next _) (fun _ => ((Present.last h).next _)) ((((((ep.next _).next _).next _).next _).next _).next _)

end Evaluate

end IIR

/-! Obtain the IH fold program from the original signature, motive and decoder. The
signature may contain free variables. -/
namespace IIR

namespace Evaluate
open Table Ordinary Write
variable {A : Type} {m : Machine A} {d e : Nat}
variable {a b c x y z r t u v w k i j l o X₀ S₀ V₀ P₀ : A}
variable {p : Write.Params} {X S O P B Y Z : Term}

open Realize
variable {key : Key A} {F₀ : A}

open Schema (Present Later)
variable {H J R L D₀ A₀ : Term}

theorem extractH (h : m.Exact) (e : ParamEval m d r p i o)
    (v : Present m d r O (decoder m p.r.shape key.root))
    (u : Present m d r P P₀) (l : Nat) (X : Term)
    (t : Eval m d r S = some x) :
    ∃ F, Eval m d r (p.IH l X O S P) = m.ap F x ∧
       HypCode m p.r.shape key (handler m p.r.shape P₀) F := by
  let L := p.r.ih l
  obtain ⟨a,g⟩ := fixed_eval p m d r (.unit L)
  obtain ⟨j,z⟩ : ∃ j, Eval m d r (argOut p X O) = some j := from_lambda ..
  obtain ⟨k,b⟩ : ∃ k, Eval m d r (recHyp p L X O P) = some k := from_lambda ..
  let Q := fun R => p.bindIx fun z => p.shapeType X O R z ⟶ U L
  have w := runFold h e (n := max p.r.data (L+1)) (lam_code Q) g z b
  exact ⟨_,eval_call h w t,fixed_stop h g _ _,arg_out h z _ _,rec_hyp h v u b _ _⟩

theorem has_hyp (h : m.Exact) (sh : Shape) (p : Key A) (x : A) :
    ∃ H, HypCode m sh p (handler m sh x) H := by
  let w : Write.Params := ⟨⟨sh,0,0⟩,star 0,star 0⟩
  let r := m.pair (m.pair m.zero (decoder m sh p.root)) x
  have g : Present m 2 r (star 0) m.zero := ⟨fun _ => eval_const _⟩
  obtain ⟨H,_,v⟩ := extractH h (p := w) (key := p) ⟨g,g⟩
    ((Present.last h).next x) (Present.last h) 0 (star 0) g.now
  exact ⟨_,v⟩

noncomputable def canonical (h : m.Exact) (sh : Shape) (p : Key A) (x : A) :=
  Classical.choose (has_hyp h sh p x)

theorem canonical_ok (h : m.Exact) (sh : Shape) (p : Key A) (x : A) :
    HypCode m sh p (handler m sh x) (canonical h sh p x) :=
  Classical.choose_spec (has_hyp h sh p x)

end Evaluate

end IIR
