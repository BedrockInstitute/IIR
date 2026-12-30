import IIR.Upper.Part21

set_option autoImplicit false

section
/-! 按原签名、动机及解码器取出 IH 折叠程序。允许签名含自由变量。 -/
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

end

section
/-! 在原 mapIH 中先求成对的头部，再对余下部分的部分计算取像。 -/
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

def recMap (p : Write.Params) (l : Nat) (X O P g : Term) :=
  let L := p.r.ih l
  lam fun A => p.lamMap fun idx => lam fun R => lam fun h =>
    p.lamIx fun z => lam fun t =>
      let u := p.recPair X O A idx R z
      let f := u.fst t
      let os := p.values O idx f
      let rest := p.hypotheses l X O (R ⬝ os) P z (u.snd t)
      let both := times L L (p.branchIH P A idx f) rest
      both.pair (p.values g idx f) (p.atIndex (h ⬝ os) z ⬝ u.snd t)

theorem make_pair (h : m.Exact) (i j : Nat) (R : Term) (w : Eval m d r X = some x)
    (l : Eval m d r B = some b) :
    Eval m d r ((times i j X R).pair B Z) = (Eval m d r Z).map (m.pair b) := by
  simp only [times,SumTy.pair,lam_code,Ordinary.eval_app h,eval_const,code,w,l,call_first,
    pair_at,pair_next,pair_left]
  cases Eval m d r Z <;> simp [Machine.call,m.mkxy]

theorem map_body (h : m.Exact) (l : Nat) (X R : Term)
    (ea : Present m d r B a) (et : Present m d r S (m.pair x y))
    (ev : Present m d r O (decoder m p.r.shape k))
    (ej : p.r.shape ≠ .plain → Present m d r Y j)
    (eg : Present m d r H (delay m F₀ b))
    (ez : p.r.shape ≠ .plain → Present m d r Z z)
    (ep : Present m d r P P₀)
    (eq : Present m d r D₀ (eliminator m p.r.shape k (handler m p.r.shape i))) :
    let u := p.recPair X O B Y R Z
    let f := u.fst S
    let os := p.values O Y f
    let rest := p.hypotheses l X O (R ⬝ os) P Z (u.snd S)
    let both := times (p.r.ih l) (p.r.ih l) (p.branchIH P B Y f) rest
    ∃ q v, ResultMap m j x (G m k (handler m p.r.shape i)) q ∧
      Version m k j x v ∧ ∀ t, m.ap b v = some t →
        Eval m d r (both.pair (p.values D₀ Y f) (p.atIndex (H ⬝ os) Z ⬝ u.snd S)) =
          (runAt m p.r.shape F₀ t z y).map (m.pair q) := by
  obtain ⟨f,_⟩ := projRec h p X O Y R Z ea et
  obtain ⟨_,w,_⟩ := eval_branch h ep ej ea f
  obtain ⟨q,i,t⟩ := mapped_value h eq ej f
  obtain ⟨v,g,j⟩ := recBody h X R ea et ev ej eg ez
  refine ⟨_,_,t,g,?_⟩
  intro c e
  exact (make_pair h _ _ _ w i).trans (congrArg (Option.map (m.pair q)) (j c e))

end Evaluate

end IIR

end

section
/-! 由原 mapIH 取出递归程序的逐字段等式。 -/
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

theorem rec_map (h : m.Exact) {L : Nat} (ev : Present m d r O (decoder m p.r.shape k))
    (ep : Present m d r P P₀)
    (eq : Present m d r D₀ (eliminator m p.r.shape k (handler m p.r.shape i)))
    (e : Eval m d r (recMap p L X O P D₀) = some u) (u₀ w a j b z g y : A) :
    let F := foldAt m p.r.shape u₀ w u
    ∃ q v, ResultMap m j g (G m k (handler m p.r.shape i)) q ∧ Version m k j g v ∧
      ∀ t, m.ap b v = some t → runAt m p.r.shape F (recAt m a j b) z (m.pair g y) =
        (runAt m p.r.shape F t z y).map (m.pair q) := by
  simp only [recMap,lam_code,Option.some.injEq] at e
  subst u
  rcases p with ⟨⟨_ | l,n,o⟩,I,O'⟩ <;>
    simp only [runAt,fetch,Write.Params.lamMap,Write.Params.lamIx,fold_plain_rec h,
      fold_indexed_rec h,eval_close h,lam_code,give_some]
  · exact map_body h (z := z) (j := j) L X _ ((((Present.last h).next _).next _).next _) (Present.last h)
      ((((ev.next _).next _).next _).next _) (by simp)
      ((Present.last h).next _) (by simp) ((((ep.next _).next _).next _).next _) ((((eq.next _).next _).next _).next _)
  exact map_body h (z := z) (j := j) L X _ ((((((Present.last h).next _).next _).next _).next _).next _) (Present.last h)
    ((((((ev.next _).next _).next _).next _).next _).next _) (fun _ => (((((Present.last h).next _).next _).next _).next _))
    (((Present.last h).next _).next _) (fun _ => ((Present.last h).next _)) ((((((ep.next _).next _).next _).next _).next _).next _) ((((((eq.next _).next _).next _).next _).next _).next _)

theorem extractMap (h : m.Exact) (e : ParamEval m d r p i o)
    (v : Present m d r O (decoder m p.r.shape key.root))
    (u : Present m d r P P₀) (l : Nat) (X : Term)
    (eq : Present m d r D₀ (eliminator m p.r.shape key.root (handler m p.r.shape b)))
    (t : Eval m d r S = some x) :
    ∃ F, Eval m d r (p.mapIH l X O S P D₀) = m.ap F x ∧
      MapCode m p.r.shape key (G m key.root (handler m p.r.shape b)) F := by
  let L := p.r.ih l
  obtain ⟨a,g⟩ := fixed_eval p m d r (.star L)
  obtain ⟨j,z⟩ : ∃ j, Eval m d r (argOut p X O) = some j := from_lambda ..
  obtain ⟨k,c⟩ : ∃ k, Eval m d r (recMap p l X O P D₀) = some k := by
    simp only [recMap,lam_code]
    exact ⟨_,rfl⟩
  let Q := fun R => p.bindIx fun z => pi (p.shapeType X O R z) fun t =>
    p.hypotheses l X O R P z t
  have w := runFold h e (n := max p.r.data L) (lam_code Q) g z c
  exact ⟨_,eval_call h w t,fixed_stop h g _ _,arg_out h z _ _,rec_map h v u eq c _ _⟩

end Evaluate

end IIR

end

section
/-! 消去程序内部的递归遍历与原 mapIH 满足同一组部分计算式。 -/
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

variable {P P' W W' H₁ H₂ : A}
variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

def wrap (m : Machine A) (sh : Shape) (r g : A) :=
  let f := m.curry (pW m) (m.pair r g)
  match sh with
  | .plain => f
  | .indexed _ => m.thenRun f m.k

theorem wrap_run (h : m.Exact) :
    runAt m sh (wrap m sh r g) t z x = m.ap (Realize.W m r g t) x := by
  cases sh <;> simp only [runAt,fetch,wrap,h.seq,h.curried,pW_at,Option.bind_some,
    give_some,m.kx,m.kxy]

theorem wrap_code (h : m.Exact) (p : Key A) (sh : Shape) (g : A) :
    MapCode m sh p g (wrap m sh p.root g) where
  stop := by intros; rw [wrap_run h,W_stop h]
  arg := by
    intro a b z x y t e
    rw [wrap_run h,wrap_run h,W_arg h _ _ _ _ e]
  recField := by
    intro a j b z f y
    refine ⟨J m g j f,V m p.root f,?_,fun _ _ _ => rfl,?_⟩
    · intro u i v e l
      rw [J_run h,e,l,Option.bind_some]
      rfl
    intro t w
    rw [wrap_run h,wrap_run h,W_rec h _ _ _ _ _ w]

end Table

end IIR

end

section
/-! 原判断方程的引入侧不查看签名。 -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

def outputBody (p : Write.Params) (S z x : Term) : Law :=
  let out := p.atIndex (p.out S) z
  let F := p.F (p.family S) (p.out S) S
  ⟨p.output z,out ⬝ p.intro S z x,p.atIndex F z ⬝ x⟩

def outputTail (p : Write.Params) := Write.bind p.sig fun S =>
  p.ixLaw fun z => Write.bind (p.input S z) fun x => outputBody p S z x

def outputType (p : Write.Params) :=
  pi p.sig fun S => p.bindIx fun z => p.input S z ⟶ p.output z

theorem output_ty (p : Write.Params) : (outputTail p).ty = outputType p := by
  rcases p with ⟨⟨_ | k,i,j⟩,U,O⟩ <;> rfl

open Realize

theorem introduce (h : m.Exact) (g : Names m d e p I O)
    (r : Present m d e S x) (a : Present m d e Z z) (u : Present m d e X y) :
    Present m d e (p.intro S Z X) y := by
  have b := g.tag h (b := .intro p.r) (u := introCore m p.r.shape) rfl
  rcases p with ⟨⟨_ | k,i,j⟩,U,O⟩
  · exact (b.call h r (intro_plain ..)).call h u (m.identical _)
  exact ((b.call h r (intro_signature m k _)).call h a (intro_index ..)).call h u (m.identical _)

theorem decoderHere (h : m.Exact) (g : Names m d e p I O)
    (r : Present m d e S x) (a : Present m d e Z z) :
    Present m d e (p.atIndex (p.out S) Z) (Realize.D m x) := by
  have b := g.tag h (b := .out p.r) (u := outCore m p.r.shape) rfl
  rcases p with ⟨⟨_ | k,i,j⟩,U,O⟩
  · exact b.call h r (out_plain ..)
  exact (b.call h r (out_index m k _)).call h a (out_end ..)

theorem left_output (h : m.Exact) (g : Names m d e p I O)
    (r : Present m d e S x) (a : Present m d e Z z) (u : Present m d e X y) :
    Eval m d e (outputBody p S Z X).lhs = m.ap (Realize.D m x) y :=
  eval_call h (decoderHere h g r a).now (introduce h g r a u).now
end Carrier

end IIR

end

section
/-! 对象右式从原 F 计算。两端在两个相关环境分别求值。 -/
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

variable (l₀ : p.r.top < n) (a₀ : Root (machine f) T d e e' p I I' O O' S x y)
variable (k : Q (machine f) T I z z')
variable (t : Present (machine f) d e Z z) (t' : Present (machine f) d e' Z z')

theorem combine {l l' r r' : Option A} {R : Relation A}
    (e : l = l') (t : r = r') (k : LiftRel R l' r') : LiftRel R l r := by rwa [e,t]

include s
theorem output_form (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (outputTail p).ty (Decode (machine f) T p.r I O) := by
  rw [output_ty]
  unfold Decode outputType
  apply Form.prod (exactMachine f) s.checks (sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.input s l k a a')
  intro w w' _
  exact Schema.output_form s (j.data.next w w') k (a.next _) (a'.next _)

include l₀ a₀ k t t'
theorem Root.beta (u : Present (machine f) d e X a) (v : Present (machine f) d e' X b)
    (j : Clan (machine f) T p.r I x z a b) :
    LiftRel (Out (machine f) T p.r O z)
      (Eval (machine f) d e (outputBody p S Z X).lhs)
      (Eval (machine f) d e' (outputBody p S Z X).rhs) := by
  have h : (machine f).Exact := exactMachine f
  have r := basis s l₀ a₀.data.args a₀.valid
  have w := ready h a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right
  obtain ⟨F,l,q⟩ := Evaluate.extractF h w r.other a₀.right.now
  have j₀ := left_output h a₀.data.left a₀.left t u
  have i : Eval (machine f) d e' (outputBody p S Z X).rhs =
      runAt (machine f) p.r.shape F y z' b :=
    Evaluate.applicationIx h (p := p) (Z := Z) (z := z') l (fun _ => t'.now) v.now
  have g₀ := outputAgreement s r (z := z) (z' := z') q k j
  have g₁ : LiftRel (Out (machine f) T p.r O z)
      ((machine f).ap (Realize.D (machine f) x) a)
      (runAt (machine f) p.r.shape F y z' b) := g₀
  exact combine j₀ i g₁

end Carrier

end IIR

end

section
/-! 从参数列到任意语境的解码判断式。 -/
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

include s
theorem output_related (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    LiftRel (Decode (machine f) T p.r I O)
      (Eval (machine f) d e (outputTail p).lhs) (Eval (machine f) d e' (outputTail p).rhs) := by
  unfold Decode outputTail
  simp only [Write.bind]
  apply relate_lam (exactMachine f)
  intro x y b
  have a := root (exactMachine f) g b
  apply index_related s a.data
  intro i u v t z z' k k' l₁ l₂ w
  dsimp only
  apply relate_lam (exactMachine f)
  intro r r' j
  exact ((a.later k k').next r r').beta s l w (l₁.next _) (l₂.next _)
    (Present.last (exactMachine f)) (Present.last (exactMachine f)) j

theorem out_beta (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).trueAt ((Rule.out r).law.goal Γ) := by
  apply equation s (exactMachine f) (r := .out r)
    (R := Parameters (machine f) T r (Decode (machine f) T r))
  · intro e e'
    apply over_form s (exactMachine f) l (k := outputTail)
    intro I I' O O' t
    have v := output_form s (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) t)
    rw [fields_levels] at v
    exact v
  intro e e'
  apply over_related (exactMachine f) (r := r) (k := outputTail)
  intro I I' O O' t
  have v := output_related s (by rw [fields_levels]; exact l)
    (data (e := e) (f := e') (exactMachine f) t)
  rw [fields_levels] at v
  exact v

end Carrier

end IIR

end

section
/-! 终止签名的对象常项。普通形状实际只消耗一个输出值。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Stop (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  Indexed m T r I fun x => Maps m (Out m T r O x) (Codes m T r I O)

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem stop_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' q.stopType (Stop (machine f) T q.r I O) := by
  unfold Write.Params.stopType Stop
  apply bind_index s z
  intro i u v t x y p₀ p₁ a b h
  have k := z.later p₀ p₁
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks (output_form s k h a b)
  exact fun _ _ _ => sig_form s g l (k.next _ _)

theorem stop_head (l : r.top < n) (z : Inputs (machine f) T r I I' O O')
    {x y u v} (h : Q (machine f) T I x y) (b : Out (machine f) T r O x u v) :
    Codes (machine f) T r I O (stopAt (machine f) x u) (stopAt (machine f) y v) :=
  (solid s g l z).2 _ _ (.inl ⟨x,u,y,v,rfl,rfl,h,b⟩)

theorem stop_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.stop r)) (.const (.stop r)) (Symbol.stop r).type := by
  apply constant s (exactMachine f) (b := .stop r) (R := Parameters (machine f) T r (Stop (machine f) T r))
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := Write.Params.stopType)
    intro I I' O O' z
    have k := stop_form s g (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' z
  cases sh : r.shape with
  | plain =>
    simp only [sh,Stop,Indexed]
    intro u v t
    rw [Realize.stop_plain (exactMachine f),Realize.stop_plain (exactMachine f),lifted]
    exact stop_head s g l z (index_zero s z sh) t
  | indexed k =>
    simp only [sh,Stop,Indexed]
    intro x y h
    rw [Realize.stop_index,Realize.stop_index,lifted]
    intro u v t
    rw [Realize.stop_end (exactMachine f),Realize.stop_end (exactMachine f),lifted]
    exact stop_head s g l z h t

end IIR.Schema

end

section
/-! 普通字段的参数域与续项，记录实际参数以供依赖分枝使用。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

abbrev Arg (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  All m (Univ m T r.i) fun a _ =>
    Maps m (Maps m (Q m T a) (Codes m T r I O)) (Codes m T r I O)

theorem lower {r : Levels} (l : r.top < n) : r.i < n := by
  rcases r with ⟨_ | _,_,_⟩ <;>
    simp only [Levels.top,Levels.sig,Levels.data] at l ⊢ <;> omega

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {a a' b b' : Digits M w} {α : Term}
include s

theorem form_at (u : Univ (machine f) T i a a') (L : Present (machine f) d e α a)
    (R : Present (machine f) d e' α a') : Form (machine f) T d e e' α (Q (machine f) T a) := by
  apply Form.intro
  rw [L.now,R.now]
  exact Describes.known (decode s u)

include g

theorem ordinary_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O')
    (u : Univ (machine f) T i a a') (L : Present (machine f) d e α a)
    (R : Present (machine f) d e' α a') :
    Form (machine f) T d e e' (α ⟶ q.sig) (Maps (machine f) (Q (machine f) T a) (Codes (machine f) T q.r I O)) := by
  unfold Write.arrow Maps
  apply Form.prod (exactMachine f) s.checks (form_at s u L R)
  exact fun _ _ _ => sig_form s g l (z.next _ _)

theorem arg_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O') :
    Form (machine f) T d e e' q.argType (Arg (machine f) T q.r I O) := by
  unfold Write.Params.argType Arg
  apply Form.prod (exactMachine f) s.checks (Form.level s.checks (lower l))
  intro a a' u
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks (ordinary_form s g l (z.next a a') u (Present.last (exactMachine f)) (Present.last (exactMachine f)))
  exact fun _ _ _ => sig_form s g l ((z.next _ _).next _ _)

theorem arg_head (l : r.top < n) (z : Inputs (machine f) T r I I' O O')
    (u : Univ (machine f) T r.i a a') (v : Calls (machine f) (Q (machine f) T a) (Codes (machine f) T r I O) b b') :
    Codes (machine f) T r I O (argAt (machine f) a b) (argAt (machine f) a' b') :=
  (solid s g l z).2 _ _ (.inr (.inl ⟨a,b,a',b',rfl,rfl,u,v⟩))

theorem arg_valid (l : r.top < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.arg r)) (.const (.arg r)) (Symbol.arg r).type := by
  apply constant s (exactMachine f) (b := .arg r) (R := Parameters (machine f) T r (Arg (machine f) T r))
  · intro e e'
    apply parameters_form s (exactMachine f) l (k := Write.Params.argType)
    intro I I' O O' z
    have k := arg_form s g (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' z a a' u
  rw [Realize.arg_at,Realize.arg_at,lifted]
  intro b b' v
  rw [Realize.arg_end (exactMachine f),Realize.arg_end (exactMachine f),lifted]
  exact arg_head s g l z u v

end IIR.Schema

end

section
/-! 递归字段的指标图。在普通语法中，该图只由输出的单位指标指定。
在有指标语法中，图是实际参数，必须保存实参的读数。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def Mapped (m : Machine A) (T : Predicate A) (r : Levels) (I a : A)
    (R : A → Relation A) : Relation A :=
  match r.shape with
  | .plain => R (m.k₁ m.zero)
  | .indexed _ => All m (Maps m (Q m T a) (Q m T I)) fun z _ => R z

def MapName (m : Machine A) (d : Nat) (e : A) (r : Levels) (t : Term) (j : A) :=
  match r.shape with
  | .plain => j = m.k₁ m.zero
  | .indexed _ => Present m d e t j

theorem MapName.present {d : Nat} {e a : A} {r : Levels} {t : Term}
    (z : MapName m d e r t a) (c : r.shape = .indexed i) :
    Present m d e t a := by
  unfold MapName at z
  rwa [c] at z

theorem MapName.later {d : Nat} {e a u : A} {r : Levels} {t : Term}
    (z : MapName m d e r t a) (c : Later m d e i u) :
    MapName m i u r t a := by
  cases h : r.shape <;> simp only [MapName,h] at z ⊢
  · exact z
  exact z.later c

theorem MapName.next {d : Nat} {e a : A} {r : Levels} {t : Term}
    (z : MapName m d e r t a) (v : A) :
    MapName m (d+1) (m.pair e v) r t a := z.later (.more .here v)

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {a a' : Digits M w} {α : Term}
include s

theorem default_map (z : Inputs (machine f) T r I I' O O') (u : r.shape = .plain)
    (a : Digits M w) : Pairs (machine f) T (packet (machine f) r I O) a ((machine f).k₁ (machine f).zero) ((machine f).k₁ (machine f).zero) := by
  intro x y _
  exact ⟨_,_,(machine f).kxy ..,(machine f).kxy ..,index_zero s z u⟩

theorem map_form (z : Data (machine f) T d e e' q I I' O O') (t : Univ (machine f) T q.r.i a a')
    (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a') :
    Form (machine f) T d e e' (α ⟶ q.I) (Maps (machine f) (Q (machine f) T a) (Q (machine f) T I)) := by
  unfold Write.arrow Maps
  apply Form.prod (exactMachine f) s.checks (form_at s t L R)
  exact fun _ _ _ => index_form s (z.next _ _)

theorem bind_map (z : Data (machine f) T d e e' q I I' O O') (t : Univ (machine f) T q.r.i a a')
    (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a')
    {S : Digits M w → Relation (Digits M w)}
    {k : Term → Term}
    (body : ∀ {i u v b x y}, Later (machine f) d e i u → Later (machine f) d e' i v →
      MapName (machine f) i u q.r b x → MapName (machine f) i v q.r b y →
      Pairs (machine f) T (packet (machine f) q.r I O) a x y →
      Form (machine f) T i u v (k b) (S x)) :
    Form (machine f) T d e e' (q.bindMap α k) (Mapped (machine f) T q.r I a S) := by
  cases sh : q.r.shape with
  | plain =>
    simp only [Write.Params.bindMap,Mapped,sh]
    exact body .here .here (by simp only [MapName,sh]) (by simp only [MapName,sh])
      (default_map s z.args sh a)
  | indexed _ =>
    simp only [Write.Params.bindMap,Mapped,sh]
    apply Form.prod (exactMachine f) s.checks (map_form s z t L R)
    intro x y g
    apply body (.more .here _) (.more .here _) _ _ g
    all_goals simp only [MapName,sh]; exact Present.last (exactMachine f)

theorem map_related (z : Data (machine f) T d e e' q I I' O O')
    {S : Digits M w → Relation (Digits M w)} {k : Term → Law}
    (body : ∀ {i u v b x y}, Later (machine f) d e i u → Later (machine f) d e' i v →
      MapName (machine f) i u q.r b x → MapName (machine f) i v q.r b y →
      Pairs (machine f) T (packet (machine f) q.r I O) a x y →
      LiftRel (S x) (Eval (machine f) i u (k b).lhs) (Eval (machine f) i v (k b).rhs)) :
    LiftRel (Mapped (machine f) T q.r I a S) (Eval (machine f) d e (q.mapLaw α k).lhs)
      (Eval (machine f) d e' (q.mapLaw α k).rhs) := by
  cases sh : q.r.shape with
  | plain =>
    simp only [Write.Params.mapLaw,Mapped,sh]
    exact body .here .here (by simp only [MapName,sh]) (by simp only [MapName,sh])
      (default_map s z.args sh a)
  | indexed _ =>
    simp only [Write.Params.mapLaw,Mapped,sh,Write.bind]
    apply relate_lam (exactMachine f)
    intro x y g
    apply body (.more .here _) (.more .here _) _ _ g
    all_goals simp only [MapName,sh]; exact Present.last (exactMachine f)

end IIR.Schema

end

section
/-! 结果函数必须对每一对相关实参工作。逐点实取指标，
把对象 Π 的读法换成登记表的 Vals。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def AtMap (m : Machine A) (T : Predicate A) (r : Levels) (O j x : A) :=
  Through m T (m.call (some (packet m r (pt m) O).output) (m.ap j x))

theorem at_arg {j x z : A} (T : Predicate A) (r : Levels) (O : A) (h : m.ap j x = some z) :
    AtMap m T r O j x = Out m T r O z := by
  unfold AtMap
  rw [h,Realize.call_first]
  rfl

theorem vals {r : Levels} {I O a b b' : A} (k : Pairs m T (packet m r I O) a b b') :
    Vals m T (packet m r I O) a b = All m (Q m T a) fun x _ => AtMap m T r O b x := by
  funext u v
  unfold Vals All
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun q => ?_
  obtain ⟨z,z',g,_,_⟩ := k _ _ q
  simp only [at_arg T r O g]
  constructor
  · rintro ⟨i,h,p⟩
    obtain rfl := Option.some.inj (g.symm.trans h)
    exact p
  exact fun p => ⟨z,g,p⟩

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Series (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

variable {a a' b b' : Digits M w} {α β : Term}
include s

theorem results_form (z : Data (machine f) T d e e' q I I' O O') (t : Univ (machine f) T q.r.i a a')
    (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a')
    (B : MapName (machine f) d e q.r β b) (B' : MapName (machine f) d e' q.r β b')
    (u : Pairs (machine f) T (packet (machine f) q.r I O) a b b') :
    Form (machine f) T d e e' (q.results α β) (Vals (machine f) T (packet (machine f) q.r I O) a b) := by
  rw [vals u]
  unfold Write.Params.results
  apply Form.prod (exactMachine f) s.checks (form_at s t L R)
  intro x y g
  obtain ⟨v,v',e₀,e₁,h⟩ := u x y g
  rw [at_arg T q.r O e₀]
  cases sh : q.r.shape with
  | plain =>
    apply Form.intro
    simp only [Write.Params.output,Write.Params.atIndex,sh]
    rw [(z.left.output.next _).now,(z.right.output.next _).now,plain_out _ _ _ sh]
    exact Describes.known (decode s (z.args.plain sh).2.2)
  | indexed _ =>
    apply output_form s (z.next x y) h
    · exact ((B.present sh).next x).call (exactMachine f) (Present.last (exactMachine f)) e₀
    · exact ((B'.present sh).next y).call (exactMachine f) (Present.last (exactMachine f)) e₁

include g
theorem later_form (l : q.r.top < n) (z : Data (machine f) T d e e' q I I' O O')
    (t : Univ (machine f) T q.r.i a a') (L : Present (machine f) d e α a) (R : Present (machine f) d e' α a')
    (B : MapName (machine f) d e q.r β b) (B' : MapName (machine f) d e' q.r β b')
    (u : Pairs (machine f) T (packet (machine f) q.r I O) a b b') :
    Form (machine f) T d e e' (q.results α β ⟶ q.sig)
      (Maps (machine f) (Vals (machine f) T (packet (machine f) q.r I O) a b) (Codes (machine f) T q.r I O)) := by
  unfold Maps Write.arrow
  apply Form.prod (exactMachine f) s.checks (results_form s z t L R B B' u)
  exact fun _ _ _ => sig_form s g l (z.next _ _)

end IIR.Schema

end
