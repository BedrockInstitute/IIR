module

public import IIR.Upper.Eliminators

@[expose] public section

set_option autoImplicit false

/-! The declaration applies its conclusion to a family member, while the judgemental
computation rule applies it to an introduction term. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

def elimBody (p : Write.Params) (l : Nat) (S P h z x : Term) : Law :=
  let t := p.intro S z x
  let g := p.elim l S P h
  let m := p.mapIH l (p.family S) (p.out S) S P g
  ⟨p.atIndex P z ⬝ t,p.atIndex g z ⬝ t,p.atIndex h z ⬝ x ⬝ (p.atIndex m z ⬝ x)⟩

def elimTail (l : Nat) (p : Write.Params) : Law :=
  Write.bind p.sig fun S => Write.bind (p.predType l (p.family S)) fun P =>
    Write.bind (p.algebra l S P) fun h => p.ixLaw fun z =>
      Write.bind (p.input S z) fun x => elimBody p l S P h z x

def elimInput (p : Write.Params) (l : Nat) :=
  pi p.sig fun S => pi (p.predType l (p.family S)) fun P =>
    p.algebra l S P ⟶ p.bindIx fun z => pi (p.input S z) fun x =>
      p.atIndex P z ⬝ p.intro S z x

theorem elim_ty (p : Write.Params) (l : Nat) : (elimTail l p).ty = elimInput p l := by
  rcases p with ⟨⟨_ | k,i,j⟩,U,O⟩ <;> rfl

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

variable (h : p.r.top < n) (hi : l < n) (z₀ : Data (machine f) T d e e' p I I' O O')
include s h hi z₀

theorem both_forms :
    let E := Eliminates (exactMachine f) T p.r l I O
    Form (machine f) T d e e' (p.elimType l) E ∧
      Form (machine f) T d e e' (elimTail l p).ty E := by
  rw [elim_ty]
  unfold Eliminates Write.Params.elimType elimInput
  constructor <;> apply Form.prod (exactMachine f) s.checks (sig_form s (supports ..) h z₀) <;>
    intro x y g <;> have q := root (exactMachine f) z₀ g <;>
    apply Form.prod (exactMachine f) s.checks (q.predicate s h hi) <;>
    intro u u' o <;> have t := focus (exactMachine f) q o <;>
    apply Form.prod (exactMachine f) s.checks (t.algebra s h) <;> intro b b' _
  · exact (t.next b b').sectionType s h
  exact (t.next b b').sectionAtInput s h

end Carrier

end IIR

/-! Once the elimination constant receives the motive and algebra it yields the
recursive program. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open Realize
variable {u u' w w' B B' : A} {D₀ : Term}

theorem actAt (h : m.Exact) (sh : Shape) (x b : A) :
    m.ap (elimAt m sh x) b = some (eliminator m sh x (handler m sh b)) := by
  cases sh
  · exact elim_plain h _ _
  exact elim_indexed h _ _ _

theorem elims (h : m.Exact) (g : Names m d e p I O) (l : Nat)
    (r : Present m d e S x) (q : Present m d e P u) (t : Present m d e D₀ B) :
    Present m d e (p.elim l S P D₀) (eliminator m p.r.shape x (handler m p.r.shape B)) := by
  have c := g.tag h (b := .elim p.r l) (u := elimCore m p.r.shape) rfl
  exact ((c.call h r (elim_signature ..)).call h q (elim_motive ..)).call h t (actAt h ..)

theorem apply_elim (h : m.Exact)
    (q : Present m d e S (eliminator m p.r.shape x (handler m p.r.shape B)))
    (t : Present m d e Z z) (v : Present m d e X a) :
    Eval m d e (p.atIndex S Z ⬝ X) = image m (G m x (handler m p.r.shape B)) z a := by
  rw [applied h q t v]
  cases p.r.shape
  · simp only [image,handler,eliminator,m.kxy,give_some,G_at h,G_run h]
  rfl

end Carrier

end IIR

/-! Applying the eliminator gives a section of the original motive. The right side may
use a different related algebra. -/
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
variable {u u' B B' : Digits M w} {D₀ : Term}

variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')

include s l₀ t

theorem Focus.methods (b₀ : Algebras (exactMachine f) T p.r I x u B B') :
    Sections (machine f) T p.r I x u
      (eliminator (machine f) p.r.shape x (handler (machine f) p.r.shape B))
      (eliminator (machine f) p.r.shape y (handler (machine f) p.r.shape B')) := by
  have h := basis s l₀ t.atRoot.data.args t.atRoot.valid
  have ht := together s h ((t.algebra s l₀).per s.checks) b₀
  have step (i j a b : Digits M w) (k : Q (machine f) T I i j)
      (v : Clan (machine f) T p.r I x i a b) :
      LiftRel (inst (machine f) T p.r u i a)
        (image (machine f) (G (machine f) x (handler (machine f) p.r.shape B)) i a)
        (image (machine f) (G (machine f) y (handler (machine f) p.r.shape B')) j b) :=
    sections s h (respects s h t.pred) (Evaluate.canonical_ok (exactMachine f) ..)
      ht (z := i) (z' := j) k v
  have ex : (machine f).Exact := exactMachine f
  cases sh : p.r.shape with
  | plain =>
    simp only [Sections,Schema.Indexed,sh,eliminator]
    intro a b v
    have w := step _ _ _ _ (index_zero s t.atRoot.data.args sh) v
    simp only [sh,image,G_at ex,give_some] at w
    exact w
  | indexed l =>
    simp only [Sections,Schema.Indexed,sh,eliminator]
    intro i j k
    rw [G_at ex,G_at ex,lifted]
    intro a b v
    have w := step _ _ _ _ k v
    simp only [sh,image,G_at ex,give_some] at w
    exact w

end Carrier

end IIR

/-! The dependent elimination constant has the declared type in every context. -/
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
variable {u u' B B' : Digits M w} {D₀ : Term}

include s
theorem elim_relation (q : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Eliminates (exactMachine f) T p.r l I O
      (elimCore (machine f) p.r.shape) (elimCore (machine f) p.r.shape) := by
  intro x y v
  rw [elim_signature,elim_signature,lifted]
  intro u u' h
  rw [elim_motive,elim_motive,lifted]
  intro b b' k
  rw [actAt (exactMachine f),actAt (exactMachine f),lifted]
  exact (focus (exactMachine f) (root (exactMachine f) g v) h).methods s q k

theorem elim_valid (h : r.top < n) (k : l < n) (Γ : Ctx) :
    (target s (exactMachine f)).Equal Γ (.const (.elim r l)) (.const (.elim r l))
      (Symbol.elim r l).type := by
  apply constant s (exactMachine f) (b := .elim r l)
    (R := Parameters (machine f) T r (Eliminates (exactMachine f) T r l))
  · intro e e'
    apply parameters_form s (exactMachine f) h (k := fun p => p.elimType l)
    intro I I' O O' z
    have v := (both_forms s (by rw [fields_levels]; exact h) k
      (data (e := e) (f := e') (exactMachine f) z)).1
    rw [fields_levels] at v
    exact v
  apply dropped (r := r)
  intro I I' O O' g
  have v := elim_relation s (l := l) (by rw [fields_levels]; exact h)
    (data (e := (machine f).zero) (f := (machine f).zero) (exactMachine f) g)
  rw [fields_levels] at v
  exact v

end Carrier

end IIR

/-! The right side evaluates the object term expanded with the original mapIH in the
second environment. The left side eliminates the actual introduction term. -/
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
variable {u u' B B' : Digits M w} {D₀ : Term}

variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
variable (k : Q (machine f) T I z z')
variable (h : Present (machine f) d e Z z) (h' : Present (machine f) d e' Z z')
variable (q : Present (machine f) d e X a) (q' : Present (machine f) d e' X b)
variable (v₀ : Clan (machine f) T p.r I x z a b)

include s l₀ t k h h' q q' v₀

theorem Focus.beta (a₀ : Present (machine f) d e D₀ B)
    (a₁ : Present (machine f) d e' D₀ B')
    (g : Algebras (exactMachine f) T p.r I x u B B') :
    LiftRel (inst (machine f) T p.r u z a)
      (Eval (machine f) d e (elimBody p l S P D₀ Z X).lhs)
      (Eval (machine f) d e' (elimBody p l S P D₀ Z X).rhs) := by
  have ex : (machine f).Exact := exactMachine f
  have r := t.atRoot
  have w := basis s l₀ r.data.args r.valid
  have ht := together s w ((t.algebra s l₀).per s.checks) g
  have l₁ := elims ex r.data.left l r.left t.left a₀
  have r₁ := elims ex r.data.right l r.right t.right a₁
  have y₁ := ready ex r.data.right (fun a => (r.data.args.plain a).2.1) r.right
  obtain ⟨_,inp⟩ := y₁.input
  obtain ⟨W,mw,code⟩ := Evaluate.extractMap ex inp y₁.decoder t.right l (p.family S)
    r₁ r.right.now
  have l₂ := apply_elim (p := p) ex l₁ h (introduce ex r.data.left r.left h q)
  have r₂ : Eval (machine f) d e' (elimBody p l S P D₀ Z X).rhs =
      (machine f).call (image (machine f) (handler (machine f) p.r.shape B') z' b)
        (runAt (machine f) p.r.shape W y z' b) := by
    simp only [elimBody]
    rw [Ordinary.eval_app ex,applied ex a₁ h' q',
      Evaluate.applicationIx ex mw (fun _ => h'.now) q'.now]
  have v := computation s w (respects s w t.pred)
    (Evaluate.canonical_ok ex ..) ht code (z := z) (z' := z') k v₀
  exact combine l₂ r₂ v

end Carrier

end IIR

/-! Judgemental computation for dependent elimination holds in every context. This
accounts for all constants and judgemental equations required by the finite-level
object rules. -/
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
variable {u u' B B' : Digits M w} {D₀ : Term}

include s
theorem elim_related (q : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    LiftRel (Eliminates (exactMachine f) T p.r l I O)
      (Eval (machine f) d e (elimTail l p).lhs) (Eval (machine f) d e' (elimTail l p).rhs) := by
  have ex : (machine f).Exact := exactMachine f
  unfold Eliminates elimTail
  simp only [Write.bind]
  apply relate_lam ex
  intro x y v
  apply relate_lam ex
  intro u u' h
  have t := focus ex (root ex g v) h
  apply relate_lam ex
  intro b b' k
  have r := t.next b b'
  unfold Sections
  apply index_related s r.atRoot.data
  intro i e e' Z z z' a a' c c' w
  dsimp only
  apply relate_lam ex
  intro j j' o
  exact ((r.later a a').next j j').beta s q w (c.next _) (c'.next _)
    (Present.last ex) (Present.last ex) o
    (((Present.last ex).later a).next j) (((Present.last ex).later a').next j') k

theorem elim_beta (h : r.top < n) (k : l < n) (Γ : Ctx) :
    (target s (exactMachine f)).trueAt ((Rule.elim r l).law.goal Γ) := by
  apply equation s (exactMachine f) (r := .elim r l)
    (R := Parameters (machine f) T r (Eliminates (exactMachine f) T r l))
  · intro e e'
    apply over_form s (exactMachine f) h (k := elimTail l)
    intro I I' O O' t
    have v := (both_forms s (by rw [fields_levels]; exact h) k
      (data (e := e) (f := e') (exactMachine f) t)).2
    rw [fields_levels] at v
    exact v
  intro e e'
  apply over_related (exactMachine f) (r := r) (k := elimTail l)
  intro I I' O O' t
  have v := elim_related s (l := l) (by rw [fields_levels]; exact h)
    (data (e := e) (f := e') (exactMachine f) t)
  rw [fields_levels] at v
  exact v

omit s in
theorem laws (v : Series (machine f) (rules (machine f)) (n+1) T) :
    (target v (exactMachine f)).Laws n := by
  apply assemble v
  · intro r l h Γ
    simp only [Symbol.cut] at h
    exact elim_valid v (by omega) (by omega) Γ
  intro r l h Γ
  simp only [Rule.cut] at h
  exact elim_beta v (by omega) (by omega) Γ

end Carrier

end IIR
