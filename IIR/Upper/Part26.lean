import IIR.Upper.Part25

set_option autoImplicit false

section
/-! 把依赖消去的动机、代数及截面逐一读成关系。 -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open Realize
variable {u u' w w' B B' : A} {D₀ : Term}

def Predicates (m : Machine A) (T : Predicate A) (r : Levels) (l : Nat) (I x : A) :=
  Indexed m T r I fun z => Maps m (Clan m T r I x z) (Univ m T l)

noncomputable def auxHyp (h : m.Exact) (r : Levels) (I x u : A) :=
  Evaluate.canonical h r.shape (key m r I x) u

abbrev inst (m : Machine A) (T : Predicate A) (r : Levels) (u : A) :=
  At m T (handler m r.shape u)

noncomputable def Algebras (h : m.Exact) (T : Predicate A) (r : Levels) (I x u : A) :=
  Indexed m T r I fun z => All m (Clan m T r I x z) fun a _ =>
    Maps m (Hyp m T r.shape (auxHyp h r I x u) x z a) (inst m T r u z a)

def Sections (m : Machine A) (T : Predicate A) (r : Levels) (I x u : A) :=
  Indexed m T r I fun z => All m (Clan m T r I x z) fun a _ => inst m T r u z a

noncomputable def Eliminates (h : m.Exact) (T : Predicate A) (r : Levels) (l : Nat)
    (I O : A) := All m (Codes m T r I O) fun x _ =>
  All m (Predicates m T r l I x) fun u _ =>
    Maps m (Algebras h T r I x u) (Sections m T r I x u)

theorem readIndexed (R : A → A → A → Relation A)
    (k : Q m T I z z') (n : Clan m T r I x z a b)
    (l : r.shape = .plain → z = m.zero)
    (t : Indexed m T r I (fun z => All m (Clan m T r I x z) (R z)) u u') :
    LiftRel (R z a b) (image m (handler m r.shape u) z a)
      (image m (handler m r.shape u') z' b) := by
  cases c : r.shape with
  | plain =>
    simp only [Schema.Indexed,c,handler,image,m.kxy,give_some] at t ⊢
    obtain rfl := l c
    exact t _ _ n
  | indexed i =>
    simp only [Schema.Indexed,c,handler,image] at t ⊢
    obtain ⟨_,_,h,g,d⟩ := t _ _ k
    rw [h,g,give_some,give_some]
    exact d _ _ n

end Carrier

end IIR

end

section
/-! 把普通动机和代数沿单位指标常值提升，带指标的版本保持原码。 -/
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

variable (t : Basis (machine f) T r I I' O x y)
include s t

theorem plain_zero (k : Q (machine f) T I z z') (g : r.shape = .plain) :
    z = (machine f).zero := by
  have h := (t.indexOf_eq s.checks (z := z) (z' := z') k).1
  rw [g] at h
  exact h.symm

theorem respects (u₀ : Predicates (machine f) T r l I x u u') :
    Respects (machine f) T (packet (machine f) r I O) (key (machine f) r I x)
      (handler (machine f) r.shape u) (handler (machine f) r.shape u') := by
  intro i j a b k v
  have h := readIndexed (r := r) (x := x)
    (fun _ _ _ => Univ (machine f) T l) (z := i) (z' := j) (I := I)
    k v (plain_zero s t k) u₀
  exact (decode_lift s h).imp fun _ g => by
    obtain ⟨_,a,b,c,_⟩ := g
    exact ⟨_,a,b,c⟩

theorem admissible (k : Algebras (exactMachine f) T r I x u B B') :
    Admissible (machine f) T (packet (machine f) r I O) (key (machine f) r I x)
      r.shape (handler (machine f) r.shape u) (auxHyp (exactMachine f) r I x u)
      (handler (machine f) r.shape B) (handler (machine f) r.shape B') := by
  intro i j a b q v
  exact readIndexed (r := r) (x := x) (z := i) (z' := j) (I := I)
    (fun z a _ => Maps (machine f)
      (Hyp (machine f) T r.shape (auxHyp (exactMachine f) r I x u) x z a)
      (inst (machine f) T r u z a)) q v (plain_zero s t q) k

theorem together (b₀ : Per (Algebras (exactMachine f) T r I x u))
    (k : Algebras (exactMachine f) T r I x u B B') :
    Together (machine f) T (packet (machine f) r I O) (key (machine f) r I x)
      r.shape (handler (machine f) r.shape u) (auxHyp (exactMachine f) r I x u)
      (handler (machine f) r.shape B) (handler (machine f) r.shape B') :=
  ⟨admissible s t (b₀.left k),admissible s t k,admissible s t (b₀.rev k),
    admissible s t (b₀.right k)⟩

end Carrier

end IIR

end

section
/-! 保留动机在环境延伸后的实际代码。 -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open Realize
variable {u u' B B' : A} {D₀ : Term}

variable {r₀ r₁ : A}
structure Focus (m : Machine A) (T : Predicate A) (d : Nat) (e e' : A)
    (p : Write.Params) (I I' O O' : A) (S : Term) (x y : A)
    (l : Nat) (P : Term) (u u' : A) : Prop where
  atRoot : Root m T d e e' p I I' O O' S x y
  left : Present m d e P u
  right : Present m d e' P u'
  pred : Predicates m T p.r l I x u u'

section
variable (t : Focus m T d e e' p I I' O O' S x y l P u u')
include t
theorem Focus.later {j : Nat} (k : Later m d e j r₀) (w : Later m d e' j r₁) :
    Focus m T j r₀ r₁ p I I' O O' S x y l P u u' :=
  ⟨t.atRoot.later k w,t.left.later k,t.right.later w,t.pred⟩

theorem Focus.next (v w : A) :
    Focus m T (d+1) (m.pair e v) (m.pair e' w) p I I' O O' S x y l P u u' :=
  t.later (.more .here _) (.more .here _)
end

theorem focus (h : m.Exact) (t : Root m T d e e' p I I' O O' S x y)
    (w : Predicates m T p.r l I x u u') :
    Focus m T (d+1) (m.pair e u) (m.pair e' u') p I I' O O' S x y l (bound d) u u' :=
  ⟨t.next u u',Present.last h,Present.last h,w⟩

theorem applied (h : m.Exact) (k : Present m d e P u) (l : Present m d e Z z)
    (v : Present m d e X a) :
    Eval m d e (p.atIndex P Z ⬝ X) = image m (handler m p.r.shape u) z a := by
  rw [Ordinary.eval_app h,v.now]
  rcases p with ⟨⟨_ | n,i,j⟩,I,O⟩
  · simp only [Write.Params.atIndex,k.now,handler,image,m.kxy,call_first,give_some]
  rw [Write.Params.atIndex,eval_call h k.now l.now]
  rfl

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

include s
theorem Root.predicate (h : p.r.top < n) (i : l < n)
    (t : Root (machine f) T d e e' p I I' O O' S x y) :
    Form (machine f) T d e e' (p.predType l (p.family S)) (Predicates (machine f) T p.r l I x) := by
  unfold Predicates Write.Params.predType
  apply bind_index s t.data
  intro j u v Z z z' k k' a a' q
  apply Form.prod (exactMachine f) s.checks ((t.later k k').family s h q a a')
  exact fun _ _ _ => Form.level s.checks i

end Carrier

end IIR

end

section
/-! 实例动机与原始归纳假设的形成及解释。 -/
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

theorem Focus.result :
    Form (machine f) T d e e' (p.atIndex P Z ⬝ X) (inst (machine f) T p.r u z a) := by
  have w := basis s l₀ t.atRoot.data.args t.atRoot.valid
  apply Form.intro
  rw [applied (exactMachine f) t.left h q,applied (exactMachine f) t.right h' q']
  exact interpreted (respects s w t.pred z z' a b k v₀)

theorem Focus.hypotheses :
    Form (machine f) T d e e' (p.hypotheses l (p.family S) (p.out S) S P Z X)
      (Hyp (machine f) T p.r.shape (auxHyp (exactMachine f) p.r I x u) x z a) := by
  have ex : (machine f).Exact := exactMachine f
  have g := t.atRoot.data
  have w := basis s l₀ g.args t.atRoot.valid
  have e := ready ex g.left (fun r => (g.args.plain r).1) t.atRoot.left
  have e' := ready ex g.right (fun r => (g.args.plain r).2.1) t.atRoot.right
  obtain ⟨_,d₀⟩ := e.input
  obtain ⟨_,d₁⟩ := e'.input
  obtain ⟨H,i,l'⟩ := Evaluate.extractH ex d₀ e.decoder t.left l (p.family S) t.atRoot.left.now
  obtain ⟨H',i',r'⟩ := Evaluate.extractH ex d₁ e'.decoder t.right l (p.family S) t.atRoot.right.now
  apply Form.intro
  unfold Write.Params.hypotheses
  rw [Evaluate.applicationIx ex i (fun _ => h.now) q.now,
    Evaluate.applicationIx ex i' (fun _ => h'.now) q'.now]
  exact hypDescribes s w (respects s w t.pred) l' r'
    (Evaluate.canonical_ok ex ..) (z := z) (z' := z') k v₀

end Carrier

end IIR

end

section
/-! 消去方法先收载荷再收整套归纳假设。结论对引入项应用原动机。 -/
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

theorem Focus.algebra :
    Form (machine f) T d e e' (p.algebra l S P) (Algebras (exactMachine f) T p.r I x u) := by
  unfold Algebras Write.Params.algebra
  apply bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.input s l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  apply Form.prod ex s.checks (c.hypotheses s l₀ h (a.next _) (a'.next _)
    (Present.last ex) (Present.last ex) l)
  intro v v' _
  have q := introduce ex c.atRoot.data.left c.atRoot.left (a.next w) (Present.last ex)
  have q' := introduce ex c.atRoot.data.right c.atRoot.right (a'.next w') (Present.last ex)
  exact (c.next v v').result s l₀ h ((a.next _).next _) ((a'.next _).next _)
    (q.next _) (q'.next _) l

theorem Focus.sectionType :
    Form (machine f) T d e e' (p.sectionType (p.family S) P) (Sections (machine f) T p.r I x u) := by
  unfold Sections Write.Params.sectionType
  apply bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.family s l₀ h a a')
  intro w w' l
  exact (b.next w w').result s l₀ h (a.next _) (a'.next _) (Present.last (exactMachine f))
    (Present.last (exactMachine f)) l

theorem Focus.sectionAtInput :
    Form (machine f) T d e e' (p.bindIx fun z => pi (p.input S z) fun x =>
      p.atIndex P z ⬝ p.intro S z x) (Sections (machine f) T p.r I x u) := by
  unfold Sections
  apply bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.input s l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  exact c.result s l₀ h (a.next _) (a'.next _)
    (introduce ex c.atRoot.data.left c.atRoot.left (a.next _) (Present.last ex))
    (introduce ex c.atRoot.data.right c.atRoot.right (a'.next _) (Present.last ex)) l

end Carrier

end IIR

end

section
/-! 声明的结论作用于族成员，判断计算的结论作用于引入项。 -/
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

end

section
/-! 消去常项收齐动机与代数后即得到递归程序。 -/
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

end

section
/-! 应用消去程序得到原动机上的截面，允许右侧使用另一份相关的代数。 -/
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

end

section
/-! 任意语境下依赖消去常项具有给定的类型。 -/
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

end

section
/-! 右项在第二份环境中以原 mapIH 展开的对象项求值。左项消去实际的引入项。 -/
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

end

section
/-! 依赖消去的判断计算在所有语境成立。有限层的对象规则不再要求任何未实现的常项或判断等式。 -/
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

end

section
/-! 对任一推导，在固定理论每个模型中按有限需要构造解释。不要求模型在外部良基。 -/
namespace IIR

open SetLogic SetLogic.PR Table Numeric Ordinary
variable {D : Type} {M : Model D} {w d : D} {n : Nat} {g : Goal}

theorem hasInterpretation (f : Frame M w) (a : Heights.Nested M (n+1) d) :
    ∃ T, ∃ s : Series (machine f) (rules (machine f)) (n+1) T,
      (Ordinary.target s (exactMachine f)).Laws n := by
  obtain ⟨T,s⟩ := makeLayers f a
  exact ⟨T,s,Carrier.laws s⟩

end IIR

end
