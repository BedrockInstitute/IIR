module

public import IIR.Upper.Inputs

@[expose] public section

set_option autoImplicit false

/-! With a full argument list the constructor returns the payload unchanged and the
decoder reads the output at the same root. -/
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

/-! Put the machine decoder on the left and the original F fold on the right. -/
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

/-! The motive for the output equation refers only to the graph of actual evaluations. -/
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

/-! Decoding agrees with F at any signature. -/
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

/-! Both implicit type arguments of the projection must evaluate. The second is a
λ-term, and in a recursive field the first is a dependent product. -/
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

/-! All three folds use the same ordinary field. A delayed application first computes
the child signature. -/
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
