import IIR.Upper.Part20

set_option autoImplicit false

section
/-! 引入与解码的原对象类型。 -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

def Introduce (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  All m (Codes m T r I O) fun x _ => Indexed m T r I fun z =>
    Maps m (Clan m T r I x z) (Clan m T r I x z)

def Decode (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  All m (Codes m T r I O) fun x _ => Indexed m T r I fun z =>
    Maps m (Clan m T r I x z) (Out m T r O z)

def introduceType (p : Write.Params) :=
  pi p.sig fun S => p.bindIx fun z => p.input S z ⟶ p.atIndex (p.family S) z

def decodeType (p : Write.Params) :=
  pi p.sig fun S => p.bindIx fun z => p.atIndex (p.family S) z ⟶ p.output z

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

include s
theorem intro_form (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (introduceType p) (Introduce (machine f) T p.r I O) := by
  unfold Introduce introduceType
  apply Form.prod (exactMachine f) s.checks (sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.input s l k a a')
  intro w w' _
  exact (j.next w w').family s l k (a.next _) (a'.next _)

theorem out_form (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (decodeType p) (Decode (machine f) T p.r I O) := by
  unfold Decode decodeType
  apply Form.prod (exactMachine f) s.checks (sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.family s l k a a')
  intro w w' _
  exact output_form s (j.data.next w w') k (a.next _) (a'.next _)

end Carrier

end IIR

end

section
/-! 实参列已满时，构造子原样交还载荷，解码读取同一根的输出。 -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

open Realize
include s

theorem intro_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.intro r)) (.const (.intro r))
      (Symbol.intro r).type := by
  apply constant s (exactMachine f) (b := .intro r)
    (R := Parameters (machine f) T r (Introduce (machine f) T r))
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := introduceType)
    intro I I' O O' z
    have k := intro_form s (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' _ x y _
  cases sh : r.shape with
  | plain =>
    simp only [sh,intro_plain,lifted,Schema.Indexed]
    intro x y t
    rw [intro_end,intro_end,lifted]
    exact t
  | indexed k =>
    simp only [sh,intro_signature,lifted,Schema.Indexed]
    intro z z' _
    rw [intro_index,intro_index,lifted]
    intro x y t
    rw [intro_end,intro_end,lifted]
    exact t

theorem outputs (l : r.top < n) (g : Inputs (machine f) T r I I' O O')
    (d : Codes (machine f) T r I O x y) (t : Clan (machine f) T r I x z a b) :
    LiftRel (Out (machine f) T r O z)
      ((machine f).ap (Realize.D (machine f) x) a) ((machine f).ap (Realize.D (machine f) y) b) := by
  have e := related s l g d
  exact (decodeNode s e.first t).2 _ _ e.first.root d

theorem out_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.out r)) (.const (.out r))
      (Symbol.out r).type := by
  apply constant s (exactMachine f) (b := .out r)
    (R := Parameters (machine f) T r (Decode (machine f) T r))
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := decodeType)
    intro I I' O O' z
    have k := out_form s (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' g x y d
  cases sh : r.shape with
  | plain =>
    simp only [sh,out_plain,lifted,Schema.Indexed]
    exact fun _ _ => outputs s l g d
  | indexed k =>
    simp only [sh,out_index,lifted,Schema.Indexed]
    intro z z' _
    rw [out_end,out_end,lifted]
    exact fun _ _ => outputs s l g d

end Carrier

end IIR

end

section
/-! 以实际机器解码为左侧，以原 F 折叠为右侧。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

def OutputMatch (m : Machine A) (T : Predicate A) (c : Params A)
    (p : Key A) (sh : Shape) (E : A) : Relation A :=
  fun s t => Sig m T c s t ∧ ∀ z z' x y, Q m T c.index z z' → Pay m T p s z x y →
    LiftRel (Fiber m T c.output z) (m.ap (Realize.F m p.root s) x) (runAt m sh E t z' y)

theorem Last.change (t : p.flag = q.flag) (h : Last m p x y) :
    Last m q y y := by
  unfold Last
  rw [← t]
  exact (Last.per m p).right h

include r₀
theorem Bridge.outputStep (r : OutCode m sh q E)
    (w : Roll m T c (OutputMatch m T c p sh E) s t)
    (k : Q m T c.index z z') (v : Pay m T p s z x y) :
    LiftRel (Fiber m T c.output z) (m.ap (Realize.F m p.root s) x) (runAt m sh E t z' y) := by
  have e : m.Exact := r₀.first.exactApp
  rcases w with ⟨i,o,i',o',rfl,rfl,g⟩|⟨a,b,a',b',rfl,rfl,h,d⟩|
    ⟨a,j,b,a',j',b',rfl,rfl,h,u,d⟩
  · rw [r₀.arrangement.stop] at v
    rw [F_stop e,r.stop _ _ _ _ (v.2.change r₀.pair.flag),lifted,
      ← r₀.first.based.2.2.fiber (r₀.first.position v.1)]
    exact g.2
  · rw [r₀.arrangement.argument (r₀.inPlace h).1] at v
    obtain ⟨f,g,v,w,rfl,rfl,a₁,t,k',l⟩ := v
    obtain ⟨t₀,t₁,o,o',_,hs⟩ := d _ _ a₁
    obtain rfl := Option.some.inj (k'.symm.trans o)
    rw [F_arg e _ _ _ o,r.arg _ _ _ _ _ _ o']
    exact hs _ _ _ _ k l
  rw [r₀.arrangement.recursion (r₀.inPlace h).1] at v
  obtain ⟨f,g,v,w,rfl,rfl,a₁,t,k',l⟩ := v
  obtain ⟨y,o,step⟩ := r.recField a' j' b' z' g w
  obtain ⟨t₀,t₁,o,o',_,hs⟩ := d _ _ (r₀.standardV h u a₁ o)
  obtain rfl := Option.some.inj (k'.symm.trans o)
  rw [F_rec e _ _ _ _ o,step _ o']
  exact hs _ _ _ _ k l

end Table

end IIR

end

section
/-! 输出等式的动机只读取实际求值图。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

open Realize IIR.Ordinary
variable {o b₀ : X → Option A} {E F : X → A} {p : X → Key A}
variable {sh : Shape} {D₀ : X → Relation A}

theorem Basic.matchOut {T : Predicate A} (q : Basic v T) (c : Params A) (p : Key A)
    (sh : Shape) (E : A) : Basic v (OutputMatch m T c p sh E) := by
  apply seen2
  intro X s a b h l
  have u := q.any s
  unfold OutputMatch LiftRel
  repeat' eval_fact

end
end Arithmetic

end IIR

end

section
/-! 任意签名处解码与 F 的一致性。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic Numeric
variable {T S H : Predicate (Digits M w)} {n : Nat} {p q : Key (Digits M w)}
variable {f : Frame M w} {B : Motive (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)

variable {c : Params (Digits M w)} {j l : Nat}
variable (ctx : Authorized (machine f) T c p)

variable (al : Allied (machine f) T c p q)

open IIR.Ordinary
variable {sh : Shape} {E F x' y' z' t t' u v : Digits M w}
variable (h : Bridge (machine f) T c p q sh)

include s h
theorem outputAgreement (e : OutCode (machine f) sh q E)
    (g : Q (machine f) T c.index z z') (d : Node (machine f) T p z x y) :
    LiftRel (Fiber (machine f) T c.output z)
      ((machine f).ap (Realize.D (machine f) p.root) x)
      (runAt (machine f) sh E q.root z' y) := by
  have k := supports (machine f) (payloads (machine f))
  rw [unpack s h.first] at d
  refine (deriveSig s k (s.basic.matchOut c p sh E) ?_ h.pair.roots).2 _ _ _ _ g d
  intro x y t w
  exact ⟨(completeSig s k t).2 _ _ (w.map fun _ _ => And.left),
    fun _ _ _ _ a b => h.outputStep e w a b⟩

end
end Table

end IIR

end

section
/-! 投影的两个隐式类型实参也必须求值。第二项为 λ，第一项在递归字段中是依赖积。 -/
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

theorem parts (h : m.Exact) {l k : Nat} {body : Term → Term}
    (a : Eval m d r B = some b) (s : Eval m d r S = some (m.pair x y)) :
    let u := SumTy.mk l k B (lam body)
    Eval m d r (u.fst S) = some x ∧ Eval m d r (u.snd S) = some y := by
  simp only [SumTy.fst,SumTy.snd,Ordinary.eval_app h,lam_code,eval_const,a,s,call_first,
    code,fst_at,fst_next,fst_end,snd_at,snd_next,snd_end,and_self]

theorem presentParts (h : m.Exact) {l k : Nat} {body : Term → Term}
    (a : ∀ {e t}, Later m d r e t → ∃ b, Eval m e t B = some b)
    (s : Present m d r S (m.pair x y)) :
    let u := SumTy.mk l k B (lam body)
    Present m d r (u.fst S) x ∧ Present m d r (u.snd S) y := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩ <;> intro e t z <;> obtain ⟨b,u⟩ := a z
  · exact (parts h (l := l) (k := k) (body := body) u (s.get z)).1
  exact (parts h (l := l) (k := k) (body := body) u (s.get z)).2

theorem projArg (h : m.Exact) (p : Write.Params) (X O H Z : Term)
    (ea : Present m d r B a) (et : Present m d r S (m.pair x y)) :
    let u := p.normalPair X O B H Z
    Present m d r (u.fst S) x ∧ Present m d r (u.snd S) y := by
  unfold Write.Params.normalPair
  apply presentParts h _ et
  exact fun l => ⟨_,ea.get l⟩

theorem projRec (h : m.Exact) (p : Write.Params) (X O Y H Z : Term)
    (ea : Present m d r B a) (et : Present m d r S (m.pair x y)) :
    let u := p.recPair X O B Y H Z
    Present m d r (u.fst S) x ∧ Present m d r (u.snd S) y := by
  unfold Write.Params.recPair Write.Params.field
  apply presentParts h _ et
  exact fun l => ⟨_,pi_code h _ (ea.get l)⟩
end Evaluate

end IIR

end

section
/-! 三种折叠均用同一普通字段。对延迟后的作用先求子签名。 -/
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

def argOut (p : Write.Params) (X O : Term) :=
  lam fun A => lam fun R => lam fun h => p.lamIx fun z => lam fun t =>
    let u := p.normalPair X O A R z
    p.atIndex (h ⬝ u.fst t) z ⬝ u.snd t

def recOut (p : Write.Params) (X O : Term) :=
  lam fun A => p.lamMap fun idx => lam fun R => lam fun h =>
    p.lamIx fun z => lam fun t =>
      let u := p.recPair X O A idx R z
      p.atIndex (h ⬝ p.values O idx (u.fst t)) z ⬝ u.snd t

theorem bodyCall (h : m.Exact)
    (g : Eval m d r H = some (delay m F₀ b)) (u : Eval m d r X = some x)
    (v : Eval m d r Y = some y) (l : p.r.shape ≠ .plain → Eval m d r Z = some z)
    (e : m.ap b x = some t) :
    Eval m d r (p.atIndex (H ⬝ X) Z ⬝ Y) = runAt m p.r.shape F₀ t z y := by
  have k := eval_call h g u
  rw [delay_at h,e,Option.bind_some] at k
  rw [Ordinary.eval_app h,evaluateIx h k l,v]
  rfl

theorem argBody (h : m.Exact) (p : Write.Params) (X O R : Term)
    (ea : Present m d r B a) (et : Present m d r S (m.pair x y))
    (eg : Present m d r H (delay m F₀ b))
    (ez : p.r.shape ≠ .plain → Present m d r Z z) (e : m.ap b x = some t) :
    let u := p.normalPair X O B R Z
    Eval m d r (p.atIndex (H ⬝ u.fst S) Z ⬝ u.snd S) = runAt m p.r.shape F₀ t z y := by
  obtain ⟨l,r⟩ := projArg h p X O R Z ea et
  exact bodyCall h eg.now l.now r.now (fun k => (ez k).now) e

theorem recBody (h : m.Exact) (X R : Term)
    (ea : Present m d r B a) (et : Present m d r S (m.pair x y))
    (ev : Present m d r O (decoder m p.r.shape k))
    (ej : p.r.shape ≠ .plain → Present m d r Y j)
    (eg : Present m d r H (delay m F₀ b))
    (ez : p.r.shape ≠ .plain → Present m d r Z z) :
    let u := p.recPair X O B Y R Z
    ∃ w, Version m k j x w ∧ ∀ t, m.ap b w = some t →
      Eval m d r (p.atIndex (H ⬝ p.values O Y (u.fst S)) Z ⬝ u.snd S) =
        runAt m p.r.shape F₀ t z y := by
  obtain ⟨l,r⟩ := projRec h p X O Y R Z ea et
  obtain ⟨w,i,o⟩ := version h ev ej l
  exact ⟨_,o,fun t g => bodyCall h eg.now i r.now (fun a => (ez a).now) g⟩
end Evaluate

end IIR

end

section
/-! 普通字段把两个投影交给延迟程序。递归字段先求一批解码。 -/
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

end

section
/-! 带指标分支对提升路径做真实投影，再执行 J 的运输。 -/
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

end

section
/-! 原 F 的实际求值满足逐字段的计算条件。 -/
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

end

section
/-! 动机和递归消去的 λ 在每个有定义的指标和实子上给出规定的应用。 -/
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

end

section
/-! 递归字段的归纳假设是依赖积与后续归纳假设组成的和。 -/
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

end

section
/-! 归纳假设折叠的实参次序与判断规则一致。两种折叠共享恒值终结子句。 -/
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

end
