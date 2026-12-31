module

public import IIR.Upper.InductionHypotheses

@[expose] public section

set_option autoImplicit false

/-! In the original mapIH, first evaluate the head of the pair and then map over the
partial computation for the rest. -/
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

/-! Derive the equations of the recursive program field by field from the original
mapIH. -/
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

/-! The recursive traversal inside the eliminator satisfies the same partial
computation equations as the original mapIH. -/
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

/-! The introduction side of the original judgemental equation does not inspect the
signature. -/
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

/-! Evaluate the right side of the object equation using the original F. The two sides
run in related environments. -/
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

/-! Extend the judgemental decoding equation from argument lists to arbitrary
contexts. -/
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
